/**
 * OGMR Live-World Adapter Specialization Audit Suite
 * (`examples/ts/test/adapter-specialization.test.ts`).
 *
 * Verifies the specialized Adapter API and production domain adapters on real
 * OGMR example worlds (`SocialWorld`, `OccultWorld`, `RpgWorld`), compiled
 * presets (`fixture:social-rumor-debate`, `fixture:firebolt`), Studio
 * pre-flight (`inspectGraphForWorld`, `SessionManager`, `recordTrace`), and
 * typed binary loci (`kits/locus.ts`):
 *
 * - S1: Strict specialized `Adapter` construction & `validateGraph()` matrix
 * - S2: Live `SocialWorld` specialized vs global parity + Theorem-2 conservation
 * - S3: Live `RpgWorld` `setMergeLociForLocus` vs global `mergeLoci`
 * - S4: Live `SocialWorld` `UnhandledLocusPolicy.REST` vs `OUT_NONE`
 * - S5: Production `classify{Spatial,Social,Occult}Locus` strict codec parity
 * - S6: Live single-channel pinned social continuous refills (`mobilize` + `forge_pact`)
 * - S7: Production social & occult LIF merge order-independence & metadata
 * - S8: Unknown/prototype concept & prototype measure rejection across all 3 factories
 * - S9: Partial strict adapter 3-way agreement (inspect / session / trace)
 * - S10: Zero-measure `createSpatialAdapter(ctx, registry.core)` safety
 *
 * Run via:
 *   node test/adapter-specialization.test.ts
 */
import assert from "node:assert/strict";
import {
  Adapter,
  AdapterBuilder,
  AdapterStrictFlags,
  CONCEPT_ID_NONE,
  Context,
  DiagnosticCode,
  Execution,
  ExecutionState,
  LOCUS_TAG_ANY,
  LexiconBuilder,
  MEASURE_ID_NONE,
  OgmrError,
  Status,
  StepMode,
  UnhandledLocusPolicy,
  VERSION,
  ValidationErrorCode,
  type DiagnosticInfo,
  type InHandler,
  type LocusTag,
  type MeasureId,
  type OutConceptHandler,
  type OutNoneHandler,
} from "@ogmr/node";
import {
  OCCULT_LOCUS_TAG,
  SOCIAL_LOCUS_TAG,
  SPATIAL_LOCUS_TAG,
  classifyOccultLocus,
  classifySocialLocus,
  classifySpatialLocus,
  decodeLocus,
  encodeLocus,
  isOccultLocus,
  isSocialLocus,
  isSpatialLocus,
  makeOccultLocusData,
  makeSocialLocusData,
  makeSpatialLocusData,
  mergeSpatialLociWeighted,
  type OccultLocusData,
  type OccultScope,
  type SocialLocusData,
  type SocialScope,
  type SpatialLocusData,
  type SpatialShape,
} from "../kits/locus.ts";
import {
  directGraph,
  makeChannel,
  makeConceptNode,
  makeEntryNode,
  makeLifNode,
} from "../presets/builders.ts";
import {
  ALCHEMY_LEXICON_ID,
  OCCULT_LEXICON_ID,
  PHYSICAL_LEXICON_ID,
  PRESET_BY_ID,
  SOCIAL_LEXICON_ID,
  buildLexiconRegistry,
  compileGraphDoc,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
} from "../presets/index.ts";
import { inspectGraphForWorld } from "../viz/lexicons-api.ts";
import { SessionManager } from "../viz/session.ts";
import { recordTrace, toTraceSummary } from "../viz/trace.ts";
import {
  createOccultAdapter,
  createOccultSession,
} from "../worlds/occult/adapter.ts";
import { OccultWorld } from "../worlds/occult/world.ts";
import { RpgWorld } from "../worlds/rpg/world.ts";
import {
  createSocialAdapter,
  createSocialSession,
  type SocialSession,
} from "../worlds/social/adapter.ts";
import {
  SOCIAL_MEASURE_NAMES,
  SocialWorld,
  type Faction,
} from "../worlds/social/world.ts";
import { createSpatialAdapter } from "../worlds/spatial-adapter.ts";

const DT = 1 / 30;
const EPS = 1e-9;

function approxEqual(actual: number, expected: number, tol = EPS, msg?: string): void {
  assert.ok(
    Math.abs(actual - expected) <= tol,
    `${msg ?? "numeric mismatch"}: actual=${actual}, expected=${expected}, diff=${Math.abs(actual - expected)}`,
  );
}

function requireMeasure(lex: CompiledLexicon, name: string): MeasureId {
  const id = lex.measures[name];
  assert.ok(id !== undefined && id > 0, `Missing measure "${name}" in ${lex.id}`);
  return id;
}

function requireConcept(lex: CompiledLexicon, name: string): number {
  const id = lex.concepts[name];
  assert.ok(id !== undefined && id > 0, `Missing concept "${name}" in ${lex.id}`);
  return id;
}

function assertExecutionValidationFailure(
  graph: Parameters<Adapter<unknown>["validateGraph"]>[0],
  adapter: Adapter<unknown>,
  expectedCode: ValidationErrorCode,
  label: string,
): void {
  const err = adapter.validateGraph(graph);
  assert.ok(err !== null, `${label}: validateGraph() must return ValidationError`);
  assert.equal(err.code, expectedCode, `${label}: validateGraph() code mismatch`);

  assert.throws(
    () => {
      using _exec = new Execution(graph, adapter);
    },
    (thrown: unknown) =>
      thrown instanceof OgmrError &&
      thrown.status === Status.VALIDATION_FAILED &&
      thrown.validationError?.code === expectedCode,
    `${label}: new Execution() must fail with VALIDATION_FAILED (${expectedCode})`,
  );
}

/* ========================================================================= */
/* 1. Strict Specialized Adapter & Static validateGraph() Matrix             */
/* ========================================================================= */

function testStrictValidateGraphMatrix(
  ctx: Context,
  socialLex: CompiledLexicon,
): string {
  assert.equal(VERSION.major, 1, "Expected OGMR major version 1");
  assert.ok(
    Number.isInteger(VERSION.minor) && VERSION.minor >= 0,
    `Expected non-negative OGMR minor version, got ${VERSION.minor}`,
  );

  const preset = PRESET_BY_ID.get("fixture:social-rumor-debate");
  assert.ok(preset, "Preset fixture:social-rumor-debate must exist");
  using graph = compileGraphDoc(socialLex.lexicon, preset.graph());

  const mAttention = requireMeasure(socialLex, "attention");
  const mRumor = requireMeasure(socialLex, "rumor");
  const mScandal = requireMeasure(socialLex, "scandal");
  const mReputation = requireMeasure(socialLex, "reputation");
  const mLegitimacy = requireMeasure(socialLex, "legitimacy");

  const cPropagate = requireConcept(socialLex, "propagate");
  const cLeak = requireConcept(socialLex, "leak");
  const cExpress = requireConcept(socialLex, "express");
  const cScopeFaction = requireConcept(socialLex, "scope_faction");
  const cDebate = requireConcept(socialLex, "debate");

  const allGraphMeasures: readonly MeasureId[] = [
    mAttention,
    mRumor,
    mScandal,
    mReputation,
    mLegitimacy,
  ];

  const noopIn: InHandler<unknown> = {
    open: () => {},
    step: (_w, _info, inCtx) => {
      inCtx.close();
    },
    close: () => {},
  };
  const noopConcept: OutConceptHandler<unknown> = {
    open: () => {},
    pulse: () => {},
    stream: () => {},
    close: () => {},
  };
  const noopOutNone: OutNoneHandler<unknown> = {
    pulse: () => {},
    stream: () => {},
  };

  const classifySocialScope = (_w: unknown, bytes: Uint8Array): LocusTag => {
    const dec = decodeLocus(bytes);
    if (!dec || !isSocialLocus(dec)) return LOCUS_TAG_ANY;
    if (dec.scope === "actor") return 1;
    if (dec.scope === "faction") return 2;
    return 3;
  };

  // 1a. Missing IN handler for graph entry `attention` -> UNHANDLED_IN_MEASURE under DEFAULT
  //     (register IN handler for a different measure `rumor` so build() succeeds with 0 global fallbacks)
  {
    using ab = new AdapterBuilder<unknown>(ctx);
    ab.setStrictFlags(AdapterStrictFlags.DEFAULT)
      .setInHandler(LOCUS_TAG_ANY, mRumor, noopIn)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cPropagate, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mScandal, cLeak, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cExpress, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mReputation, cScopeFaction, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mLegitimacy, cDebate, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, CONCEPT_ID_NONE, noopOutNone);
    using adapter = ab.build();
    const err = adapter.validateGraph(graph);
    assert.ok(err !== null);
    assert.equal(err.code, ValidationErrorCode.UNHANDLED_IN_MEASURE);
    assert.equal(err.measureId, mAttention);
    assertExecutionValidationFailure(
      graph,
      adapter,
      ValidationErrorCode.UNHANDLED_IN_MEASURE,
      "missing IN handler",
    );
  }

  // 1b. Missing OUT(concept) handler -> UNHANDLED_OUT_CONCEPT under DEFAULT
  {
    using ab = new AdapterBuilder<unknown>(ctx);
    ab.setStrictFlags(AdapterStrictFlags.DEFAULT)
      .setInHandler(LOCUS_TAG_ANY, mAttention, noopIn)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cPropagate, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mScandal, cLeak, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cExpress, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mReputation, cScopeFaction, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, CONCEPT_ID_NONE, noopOutNone);
    // Intentionally omit `debate`
    using adapter = ab.build();
    const err = adapter.validateGraph(graph);
    assert.ok(err !== null);
    assert.equal(err.code, ValidationErrorCode.UNHANDLED_OUT_CONCEPT);
    assert.equal(err.conceptId, cDebate);
    assert.equal(err.measureId, mLegitimacy);
    assertExecutionValidationFailure(
      graph,
      adapter,
      ValidationErrorCode.UNHANDLED_OUT_CONCEPT,
      "missing OUT(debate)",
    );
  }

  // 1c. Wildcard (0, 0, debate) passes DEFAULT, fails OUT_CONCEPT_EXACT, then passes when exact
  {
    using ab = new AdapterBuilder<unknown>(ctx);
    ab.setStrictFlags(AdapterStrictFlags.DEFAULT)
      .setInHandler(LOCUS_TAG_ANY, mAttention, noopIn)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cPropagate, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mScandal, cLeak, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cExpress, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mReputation, cScopeFaction, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, cDebate, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, CONCEPT_ID_NONE, noopOutNone);
    using defaultOk = ab.build();
    assert.equal(defaultOk.validateGraph(graph), null);

    ab.setStrictFlags(AdapterStrictFlags.DEFAULT | AdapterStrictFlags.OUT_CONCEPT_EXACT);
    using exactFail = ab.build();
    const err = exactFail.validateGraph(graph);
    assert.ok(err !== null);
    assert.equal(err.code, ValidationErrorCode.UNHANDLED_OUT_CONCEPT);
    assert.equal(err.conceptId, cDebate);
    assert.equal(err.measureId, mLegitimacy);

    ab.setOutHandler(LOCUS_TAG_ANY, mLegitimacy, cDebate, noopConcept);
    using exactOk = ab.build();
    assert.equal(exactOk.validateGraph(graph), null);
  }

  // 1d. OUT_NONE requires per-measure (L, m, 0) handlers even when (0, 0, 0) fallback exists
  {
    using ab = new AdapterBuilder<unknown>(ctx);
    ab.setStrictFlags(AdapterStrictFlags.DEFAULT | AdapterStrictFlags.OUT_NONE)
      .setInHandler(LOCUS_TAG_ANY, mAttention, noopIn)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cPropagate, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mScandal, cLeak, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cExpress, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mReputation, cScopeFaction, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mLegitimacy, cDebate, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, CONCEPT_ID_NONE, noopOutNone);
    using missingOutNone = ab.build();
    assertExecutionValidationFailure(
      graph,
      missingOutNone,
      ValidationErrorCode.UNHANDLED_OUT_NONE,
      "missing per-measure OUT(NONE)",
    );

    for (const m of allGraphMeasures) {
      ab.setOutHandler(LOCUS_TAG_ANY, m, CONCEPT_ID_NONE, noopOutNone);
    }
    using coveredOutNone = ab.build();
    assert.equal(coveredOutNone.validateGraph(graph), null);
  }

  // 1e. Tagged-only handlers pass DEFAULT with classifyLocus, fail LOCUS_TOTAL, and full ALL passes
  {
    using ab = new AdapterBuilder<unknown>(ctx);
    ab.setStrictFlags(AdapterStrictFlags.DEFAULT)
      .setClassifyLocus(classifySocialScope)
      .setInHandler(1, mAttention, noopIn)
      .setOutHandler(1, mRumor, cPropagate, noopConcept)
      .setOutHandler(1, mScandal, cLeak, noopConcept)
      .setOutHandler(1, mRumor, cExpress, noopConcept)
      .setOutHandler(1, mReputation, cScopeFaction, noopConcept)
      .setOutHandler(2, mLegitimacy, cDebate, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, CONCEPT_ID_NONE, noopOutNone)
      .setMergeLociForLocus(1, () => false)
      .setMergeLociForLocus(2, () => false);
    using taggedDefaultOk = ab.build();
    assert.equal(taggedDefaultOk.validateGraph(graph), null);

    ab.setStrictFlags(AdapterStrictFlags.DEFAULT | AdapterStrictFlags.LOCUS_TOTAL);
    using locusTotalFail = ab.build();
    assertExecutionValidationFailure(
      graph,
      locusTotalFail,
      ValidationErrorCode.UNHANDLED_IN_MEASURE,
      "tagged-only under LOCUS_TOTAL",
    );

    // Register locus-wildcard coverage for every IN, OUT(concept), and OUT(NONE) -> ALL passes
    ab.setStrictFlags(AdapterStrictFlags.ALL)
      .setInHandler(LOCUS_TAG_ANY, mAttention, noopIn)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cPropagate, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mScandal, cLeak, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cExpress, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mReputation, cScopeFaction, noopConcept)
      .setOutHandler(LOCUS_TAG_ANY, mLegitimacy, cDebate, noopConcept);
    for (const m of allGraphMeasures) {
      ab.setOutHandler(LOCUS_TAG_ANY, m, CONCEPT_ID_NONE, noopOutNone);
    }
    using allOk = ab.build();
    assert.equal(allOk.validateGraph(graph), null);
  }

  return "validateGraph() verified across DEFAULT, OUT_CONCEPT_EXACT, OUT_NONE, LOCUS_TOTAL, and ALL (0 global fallbacks)";
}

/* ========================================================================= */
/* 2. Live SocialWorld Execution Parity (Specialized ALL vs Global Adapter)  */
/* ========================================================================= */

interface LiveSocialRunState {
  readonly world: SocialWorld;
  readonly initialBudget: number;
  supplied: boolean;
  readonly inflowByMeasure: Map<MeasureId, number>;
  readonly absorbedByMeasure: Map<MeasureId, number>;
  readonly unhandledByMeasure: Map<MeasureId, number>;
  readonly diagnostics: DiagnosticInfo[];
  readonly propagateNextByChannel: Map<bigint, string | null>;
  handlerCounts: {
    inOpen: number;
    inStep: number;
    propagateOpen: number;
    scopeFactionOpen: number;
    leakDeliver: number;
    expressDeliver: number;
    debateDeliver: number;
    outNone: number;
  };
}

function addMap(map: Map<MeasureId, number>, key: MeasureId, delta: number): void {
  map.set(key, (map.get(key) ?? 0) + delta);
}

function decodeSocialOrDefault(world: SocialWorld, bytes: Uint8Array, fallbackActor: string): SocialLocusData {
  const dec = decodeLocus(bytes);
  if (dec && isSocialLocus(dec)) return dec;
  const actor = world.actors.get(fallbackActor);
  return makeSocialLocusData(fallbackActor, {
    scope: "actor",
    ...(actor ? { factionId: actor.faction } : {}),
  });
}

function testSocialWorldSpecializedParity(
  ctx: Context,
  socialLex: CompiledLexicon,
): string {
  const preset = PRESET_BY_ID.get("fixture:social-rumor-debate");
  assert.ok(preset, "Preset fixture:social-rumor-debate must exist");
  using graph = compileGraphDoc(socialLex.lexicon, preset.graph());

  const mAttention = requireMeasure(socialLex, "attention");
  const mRumor = requireMeasure(socialLex, "rumor");
  const mScandal = requireMeasure(socialLex, "scandal");
  const mReputation = requireMeasure(socialLex, "reputation");
  const mLegitimacy = requireMeasure(socialLex, "legitimacy");

  const cPropagate = requireConcept(socialLex, "propagate");
  const cLeak = requireConcept(socialLex, "leak");
  const cExpress = requireConcept(socialLex, "express");
  const cScopeFaction = requireConcept(socialLex, "scope_faction");
  const cDebate = requireConcept(socialLex, "debate");

  const startActorId = "guildmaster";
  const budget = 120;

  const makeState = (): LiveSocialRunState => ({
    world: new SocialWorld(true),
    initialBudget: budget,
    supplied: false,
    inflowByMeasure: new Map(),
    absorbedByMeasure: new Map(),
    unhandledByMeasure: new Map(),
    diagnostics: [],
    propagateNextByChannel: new Map(),
    handlerCounts: {
      inOpen: 0,
      inStep: 0,
      propagateOpen: 0,
      scopeFactionOpen: 0,
      leakDeliver: 0,
      expressDeliver: 0,
      debateDeliver: 0,
      outNone: 0,
    },
  });

  // Shared pure domain mechanics used identically by both the global and specialized adapters.
  const handleInOpen = (
    st: LiveSocialRunState,
    inLocus: Uint8Array,
    setOutLocus: (b: Uint8Array) => void,
  ): void => {
    st.handlerCounts.inOpen++;
    const loc = decodeSocialOrDefault(st.world, inLocus, startActorId);
    setOutLocus(encodeLocus(loc));
  };

  const handleInStep = (
    st: LiveSocialRunState,
    measureId: MeasureId,
    stepBudget: number,
    supply: (x: number) => void,
    close: () => void,
  ): void => {
    st.handlerCounts.inStep++;
    if (!st.supplied) {
      const amount = Math.min(st.initialBudget, stepBudget);
      st.supplied = true;
      if (amount > 0) {
        supply(amount);
        addMap(st.inflowByMeasure, measureId, amount);
      }
    }
    close();
  };

  const handlePropagateOpen = (
    st: LiveSocialRunState,
    channelId: bigint,
    inLocus: Uint8Array,
    minTrust: number,
    setOutLocus: (b: Uint8Array) => void,
  ): void => {
    st.handlerCounts.propagateOpen++;
    const loc = decodeSocialOrDefault(st.world, inLocus, startActorId);
    const preview = st.world.stepPropagation(loc.actorId, minTrust, new Set([loc.actorId]), {
      hostile: true,
    });
    st.propagateNextByChannel.set(channelId, preview.nextId);
    setOutLocus(encodeLocus(loc));
  };

  const handlePropagateDeliver = (
    st: LiveSocialRunState,
    channelId: bigint,
    inLocus: Uint8Array,
    addMatch: (hitLocus: Uint8Array, gain: number) => void,
    close: () => void,
  ): void => {
    const nextId = st.propagateNextByChannel.get(channelId) ?? null;
    if (nextId !== null) {
      const target = st.world.actors.get(nextId);
      const hitLoc = makeSocialLocusData(nextId, {
        scope: "actor",
        ...(target ? { factionId: target.faction } : {}),
        fromActor: decodeSocialOrDefault(st.world, inLocus, startActorId).actorId,
      });
      addMatch(encodeLocus(hitLoc), 1.0);
    }
    close();
  };

  const handleScopeFactionOpen = (
    st: LiveSocialRunState,
    inLocus: Uint8Array,
    setOutLocus: (b: Uint8Array) => void,
  ): void => {
    st.handlerCounts.scopeFactionOpen++;
    const loc = decodeSocialOrDefault(st.world, inLocus, startActorId);
    const actor = st.world.actors.get(loc.actorId);
    setOutLocus(
      encodeLocus(
        makeSocialLocusData(loc.actorId, {
          scope: "faction",
          ...(actor ? { factionId: actor.faction } : {}),
        }),
      ),
    );
  };

  const handleLeakDeliver = (
    st: LiveSocialRunState,
    measureId: MeasureId,
    inLocus: Uint8Array,
    virality: number,
    amount: number,
    consume: (x: number) => void,
  ): void => {
    st.handlerCounts.leakDeliver++;
    const loc = decodeSocialOrDefault(st.world, inLocus, startActorId);
    const targets = st.world.resolveScope(loc.scope, loc.actorId, loc.factionId);
    const res = st.world.leak(targets, "scandal", amount, virality);
    if (res.absorbed > 0) {
      consume(res.absorbed);
      addMap(st.absorbedByMeasure, measureId, res.absorbed);
    }
  };

  const handleExpressDeliver = (
    st: LiveSocialRunState,
    measureId: MeasureId,
    inLocus: Uint8Array,
    amount: number,
    consume: (x: number) => void,
  ): void => {
    st.handlerCounts.expressDeliver++;
    const loc = decodeSocialOrDefault(st.world, inLocus, startActorId);
    const targets = st.world.resolveScope(loc.scope, loc.actorId, loc.factionId);
    const res = st.world.express(targets, "rumor", amount);
    if (res.absorbed > 0) {
      consume(res.absorbed);
      addMap(st.absorbedByMeasure, measureId, res.absorbed);
    }
  };

  const handleDebateDeliver = (
    st: LiveSocialRunState,
    measureId: MeasureId,
    inLocus: Uint8Array,
    pressure: number,
    amount: number,
    consume: (x: number) => void,
  ): void => {
    st.handlerCounts.debateDeliver++;
    const loc = decodeSocialOrDefault(st.world, inLocus, startActorId);
    const targets = st.world.resolveScope(loc.scope, loc.actorId, loc.factionId);
    const res = st.world.debate(targets, "legitimacy", amount, Math.min(4, pressure / 10));
    if (res.absorbed > 0) {
      consume(res.absorbed);
      addMap(st.absorbedByMeasure, measureId, res.absorbed);
    }
  };

  const handleOutNone = (
    st: LiveSocialRunState,
    measureId: MeasureId,
    amount: number,
  ): void => {
    st.handlerCounts.outNone++;
    if (amount > 0) {
      addMap(st.unhandledByMeasure, measureId, amount);
    }
  };

  // Run A: Classic global-callback adapter (AdapterStrictFlags.NONE)
  const buildGlobalAdapter = (): Adapter<LiveSocialRunState> => {
    using ab = new AdapterBuilder<LiveSocialRunState>(ctx);
    ab.setDiagnostic((st, d) => {
      st.diagnostics.push(d);
    })
      .setInChannelOpen((st, info, openCtx) => {
        handleInOpen(st, info.inLocus, (b) => openCtx.setOutLocus(b));
      })
      .setInChannelStep((st, info, inCtx) => {
        handleInStep(
          st,
          info.measureId,
          info.budget,
          (x) => inCtx.supply(x),
          () => inCtx.close(),
        );
      })
      .setInChannelClose(() => {})
      .setOutChannelOpen((st, info, openCtx) => {
        if (info.conceptId === cPropagate) {
          handlePropagateOpen(
            st,
            info.channelId,
            info.inLocus,
            info.params[1] ?? 0.2,
            (b) => openCtx.setOutLocus(b),
          );
        } else if (info.conceptId === cScopeFaction) {
          handleScopeFactionOpen(st, info.inLocus, (b) => openCtx.setOutLocus(b));
        } else {
          openCtx.setOutLocus(info.inLocus);
        }
      })
      .setOutChannelPulse((st, info, outCtx) => {
        if (info.conceptId === CONCEPT_ID_NONE) {
          handleOutNone(st, info.measureId, info.budget);
          return;
        }
        if (!outCtx) return;
        if (info.conceptId === cPropagate) {
          handlePropagateDeliver(
            st,
            info.channelId,
            info.inLocus,
            (h, g) => outCtx.addMatch(h, g),
            () => outCtx.close(),
          );
        } else if (info.conceptId === cLeak) {
          handleLeakDeliver(st, info.measureId, info.inLocus, info.params[0] ?? 2.2, info.budget, (x) =>
            outCtx.consume(x),
          );
        } else if (info.conceptId === cExpress) {
          handleExpressDeliver(st, info.measureId, info.inLocus, info.budget, (x) => outCtx.consume(x));
        } else if (info.conceptId === cDebate) {
          handleDebateDeliver(st, info.measureId, info.inLocus, info.params[0] ?? 18, info.budget, (x) =>
            outCtx.consume(x),
          );
        }
      })
      .setOutChannelStream((st, info, outCtx) => {
        if (info.conceptId === CONCEPT_ID_NONE) {
          handleOutNone(st, info.measureId, info.budget);
          return;
        }
        if (!outCtx) return;
        if (info.conceptId === cPropagate) {
          handlePropagateDeliver(
            st,
            info.channelId,
            info.inLocus,
            (h, g) => outCtx.addMatch(h, g),
            () => outCtx.close(),
          );
        } else if (info.conceptId === cLeak) {
          handleLeakDeliver(st, info.measureId, info.inLocus, info.params[0] ?? 2.2, info.budget, (x) =>
            outCtx.consume(x),
          );
        } else if (info.conceptId === cExpress) {
          handleExpressDeliver(st, info.measureId, info.inLocus, info.budget, (x) => outCtx.consume(x));
        } else if (info.conceptId === cDebate) {
          handleDebateDeliver(st, info.measureId, info.inLocus, info.params[0] ?? 18, info.budget, (x) =>
            outCtx.consume(x),
          );
        }
      })
      .setOutChannelClose((st, info) => {
        st.propagateNextByChannel.delete(info.channelId);
      });
    return ab.build();
  };

  // Run B: Strict specialized AdapterStrictFlags.ALL with ZERO global IN/OUT fallbacks
  const buildSpecializedAdapter = (): Adapter<LiveSocialRunState> => {
    const TAG_ACTOR = 1;
    const TAG_FACTION = 2;

    const propagateHandler: OutConceptHandler<LiveSocialRunState> = {
      open: (st, info, openCtx) => {
        handlePropagateOpen(
          st,
          info.channelId,
          info.inLocus,
          info.params[1] ?? 0.2,
          (b) => openCtx.setOutLocus(b),
        );
      },
      pulse: (st, info, outCtx) => {
        if (!outCtx) return;
        handlePropagateDeliver(
          st,
          info.channelId,
          info.inLocus,
          (h, g) => outCtx.addMatch(h, g),
          () => outCtx.close(),
        );
      },
      stream: (st, info, outCtx) => {
        if (!outCtx) return;
        handlePropagateDeliver(
          st,
          info.channelId,
          info.inLocus,
          (h, g) => outCtx.addMatch(h, g),
          () => outCtx.close(),
        );
      },
      close: (st, info) => {
        st.propagateNextByChannel.delete(info.channelId);
      },
    };

    const leakHandler: OutConceptHandler<LiveSocialRunState> = {
      open: (_st, info, openCtx) => {
        openCtx.setOutLocus(info.inLocus);
      },
      pulse: (st, info, outCtx) => {
        if (!outCtx) return;
        handleLeakDeliver(st, info.measureId, info.inLocus, info.params[0] ?? 2.2, info.budget, (x) =>
          outCtx.consume(x),
        );
      },
      stream: (st, info, outCtx) => {
        if (!outCtx) return;
        handleLeakDeliver(st, info.measureId, info.inLocus, info.params[0] ?? 2.2, info.budget, (x) =>
          outCtx.consume(x),
        );
      },
      close: () => {},
    };

    const expressHandler: OutConceptHandler<LiveSocialRunState> = {
      open: (_st, info, openCtx) => {
        openCtx.setOutLocus(info.inLocus);
      },
      pulse: (st, info, outCtx) => {
        if (!outCtx) return;
        handleExpressDeliver(st, info.measureId, info.inLocus, info.budget, (x) => outCtx.consume(x));
      },
      stream: (st, info, outCtx) => {
        if (!outCtx) return;
        handleExpressDeliver(st, info.measureId, info.inLocus, info.budget, (x) => outCtx.consume(x));
      },
      close: () => {},
    };

    const scopeFactionHandler: OutConceptHandler<LiveSocialRunState> = {
      open: (st, info, openCtx) => {
        handleScopeFactionOpen(st, info.inLocus, (b) => openCtx.setOutLocus(b));
      },
      pulse: () => {},
      stream: () => {},
      close: () => {},
    };

    const debateHandler: OutConceptHandler<LiveSocialRunState> = {
      open: (_st, info, openCtx) => {
        openCtx.setOutLocus(info.inLocus);
      },
      pulse: (st, info, outCtx) => {
        if (!outCtx) return;
        handleDebateDeliver(st, info.measureId, info.inLocus, info.params[0] ?? 18, info.budget, (x) =>
          outCtx.consume(x),
        );
      },
      stream: (st, info, outCtx) => {
        if (!outCtx) return;
        handleDebateDeliver(st, info.measureId, info.inLocus, info.params[0] ?? 18, info.budget, (x) =>
          outCtx.consume(x),
        );
      },
      close: () => {},
    };

    const outNoneHandler: OutNoneHandler<LiveSocialRunState> = {
      pulse: (st, info) => {
        handleOutNone(st, info.measureId, info.budget);
      },
      stream: (st, info) => {
        handleOutNone(st, info.measureId, info.budget);
      },
    };

    using ab = new AdapterBuilder<LiveSocialRunState>(ctx);
    ab.setStrictFlags(AdapterStrictFlags.ALL)
      .setClassifyLocus((_st, bytes) => {
        const dec = decodeLocus(bytes);
        if (!dec || !isSocialLocus(dec)) return LOCUS_TAG_ANY;
        return dec.scope === "faction" ? TAG_FACTION : TAG_ACTOR;
      })
      .setDiagnostic((st, d) => {
        st.diagnostics.push(d);
      })
      .setInHandler(LOCUS_TAG_ANY, mAttention, {
        open: (st, info, openCtx) => {
          handleInOpen(st, info.inLocus, (b) => openCtx.setOutLocus(b));
        },
        step: (st, info, inCtx) => {
          handleInStep(
            st,
            info.measureId,
            info.budget,
            (x) => inCtx.supply(x),
            () => inCtx.close(),
          );
        },
        close: () => {},
      })
      // Tagged specialized handlers + locus-wildcard handlers satisfying STRICT_ALL
      .setOutHandler(TAG_ACTOR, mRumor, cPropagate, propagateHandler)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cPropagate, propagateHandler)
      .setOutHandler(TAG_ACTOR, mScandal, cLeak, leakHandler)
      .setOutHandler(LOCUS_TAG_ANY, mScandal, cLeak, leakHandler)
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cExpress, expressHandler)
      .setOutHandler(TAG_ACTOR, mReputation, cScopeFaction, scopeFactionHandler)
      .setOutHandler(LOCUS_TAG_ANY, mReputation, cScopeFaction, scopeFactionHandler)
      .setOutHandler(TAG_FACTION, mLegitimacy, cDebate, debateHandler)
      .setOutHandler(LOCUS_TAG_ANY, mLegitimacy, cDebate, debateHandler)
      .setMergeLociForLocus(TAG_ACTOR, (_st, entries, sink) => {
        const first = entries[0];
        if (!first) return false;
        sink.write(first.locus);
        return true;
      })
      .setMergeLociForLocus(TAG_FACTION, (_st, entries, sink) => {
        const first = entries[0];
        if (!first) return false;
        sink.write(first.locus);
        return true;
      });

    for (const m of [mAttention, mRumor, mScandal, mReputation, mLegitimacy]) {
      ab.setOutHandler(LOCUS_TAG_ANY, m, CONCEPT_ID_NONE, outNoneHandler);
    }

    return ab.build();
  };

  const runLive = (adapter: Adapter<LiveSocialRunState>): LiveSocialRunState => {
    assert.equal(adapter.validateGraph(graph), null);
    const st = makeState();
    const startActor = st.world.actors.get(startActorId)!;
    const initLocus = encodeLocus(
      makeSocialLocusData(startActorId, {
        scope: "actor",
        factionId: startActor.faction,
      }),
    );
    using exec = new Execution(graph, adapter, { initialLocus: initLocus });
    for (let tick = 0; tick < 20 && exec.getState() === ExecutionState.ACTIVE; tick++) {
      exec.step(DT, st);
    }
    assert.equal(exec.getState(), ExecutionState.FINISHED);
    return st;
  };

  using globalAdapter = buildGlobalAdapter();
  using specializedAdapter = buildSpecializedAdapter();

  const globalRes = runLive(globalAdapter);
  const specRes = runLive(specializedAdapter);

  assert.equal(globalRes.diagnostics.length, 0);
  assert.equal(specRes.diagnostics.length, 0);
  assert.deepEqual(specRes.handlerCounts, globalRes.handlerCounts);
  assert.ok(specRes.handlerCounts.inStep === 1);
  assert.ok(specRes.handlerCounts.propagateOpen === 1);
  assert.ok(specRes.handlerCounts.scopeFactionOpen === 1);
  assert.ok(specRes.handlerCounts.debateDeliver > 0);
  assert.ok(specRes.handlerCounts.leakDeliver + specRes.handlerCounts.expressDeliver > 0);

  // Exact world-state parity across all 12 actors and all 12 social measures
  for (const [actorId, actorA] of globalRes.world.actors.entries()) {
    const actorB = specRes.world.actors.get(actorId);
    assert.ok(actorB, `Missing actor ${actorId}`);
    for (const m of SOCIAL_MEASURE_NAMES) {
      approxEqual(
        actorB.stats[m],
        actorA.stats[m],
        1e-12,
        `parity actor=${actorId} stat=${m}`,
      );
    }
  }

  // Exact ledger parity and conversion-exact open-system conservation back to attention inflow
  for (const m of [mAttention, mRumor, mScandal, mReputation, mLegitimacy]) {
    approxEqual(
      specRes.inflowByMeasure.get(m) ?? 0,
      globalRes.inflowByMeasure.get(m) ?? 0,
      1e-12,
      `inflow parity measure=${m}`,
    );
    approxEqual(
      specRes.absorbedByMeasure.get(m) ?? 0,
      globalRes.absorbedByMeasure.get(m) ?? 0,
      1e-12,
      `absorbed parity measure=${m}`,
    );
    approxEqual(
      specRes.unhandledByMeasure.get(m) ?? 0,
      globalRes.unhandledByMeasure.get(m) ?? 0,
      1e-12,
      `unhandled parity measure=${m}`,
    );
  }

  const rAttToRumor = socialLex.lexicon.getConversionRoute(mAttention, mRumor);
  const rRumorToScandal = socialLex.lexicon.getConversionRoute(mRumor, mScandal);
  const rAttToRep = socialLex.lexicon.getConversionRoute(mAttention, mReputation);
  const rRepToLeg = socialLex.lexicon.getConversionRoute(mReputation, mLegitimacy);

  const totalOut = (m: MeasureId): number =>
    (specRes.absorbedByMeasure.get(m) ?? 0) +
    (specRes.unhandledByMeasure.get(m) ?? 0);

  // Exact Theorem-2 conversion conservation: each converted output unit consumes
  // `retention / rate` net source units, while `1 - retention` exits as source OUT(NONE).
  const totalRumorEquiv =
    totalOut(mScandal) * (rRumorToScandal.retention / rRumorToScandal.rate) +
    totalOut(mRumor);
  const totalReputationEquiv =
    totalOut(mLegitimacy) * (rRepToLeg.retention / rRepToLeg.rate) +
    totalOut(mReputation);
  const attentionAccounted =
    totalRumorEquiv * (rAttToRumor.retention / rAttToRumor.rate) +
    totalReputationEquiv * (rAttToRep.retention / rAttToRep.rate) +
    totalOut(mAttention);
  const attentionInflow = specRes.inflowByMeasure.get(mAttention) ?? 0;
  approxEqual(attentionInflow, budget, 1e-12, "attention inflow");
  approxEqual(
    attentionAccounted,
    attentionInflow,
    1e-12,
    "exact conversion-aware conservation on fixture:social-rumor-debate",
  );

  return `fixture:social-rumor-debate parity exact across 12 actors x 12 measures (inflow=${attentionInflow.toFixed(1)}, accounted=${attentionAccounted.toFixed(6)}, diag=0)`;
}

/* ========================================================================= */
/* 3. Live RpgWorld Spatial Merge Dispatch (setMergeLociForLocus vs Global)  */
/* ========================================================================= */

function testRpgSpatialMergeForLocus(
  ctx: Context,
  physLex: CompiledLexicon,
): string {
  const mHeat = requireMeasure(physLex, "heat");
  const cManifest = requireConcept(physLex, "manifest");

  // Two distinct heat entry channels merging into one thresholded LIF node -> manifest(heat)
  const doc = directGraph(
    PHYSICAL_LEXICON_ID,
    [
      makeEntryNode("in_a", "heat"),
      makeEntryNode("in_b", "heat"),
      makeLifNode("merge_lif", "heat", 40, 0),
      makeConceptNode("burn", "manifest", undefined, "heat"),
    ],
    [
      makeChannel("in_a", "merge_lif", { weight: 1 }),
      makeChannel("in_b", "merge_lif", { weight: 1 }),
      makeChannel("merge_lif", "burn", { weight: 1 }),
    ],
    "test:rpg-spatial-merge",
  );
  using graph = compileGraphDoc(physLex.lexicon, doc);

  const TAG_POINT = 1;
  const TAG_POLYGON = 2;

  interface RpgMergeWorld {
    readonly rpg: RpgWorld;
    readonly lociByEntry: readonly SpatialLocusData[];
    readonly suppliedEntries: Set<number>;
    specMergeCalls: number;
    globalMergeCalls: number;
    mergedPos: [number, number] | null;
    inflow: number;
    absorbed: number;
    unhandled: number;
    diagnostics: number;
  }

  const mergeSpatialEntries = (
    entries: readonly { readonly locus: Uint8Array; readonly weight: number }[],
  ): Uint8Array | null => {
    const decoded: Array<{ locus: SpatialLocusData; weight: number }> = [];
    for (const entry of entries) {
      const dec = decodeLocus(entry.locus);
      if (dec && isSpatialLocus(dec)) {
        decoded.push({ locus: dec, weight: entry.weight });
      }
    }
    if (decoded.length === 0) return null;
    return encodeLocus(mergeSpatialLociWeighted(decoded));
  };

  using ab = new AdapterBuilder<RpgMergeWorld>(ctx);
  ab.setStrictFlags(AdapterStrictFlags.ALL)
    .setClassifyLocus((_w, bytes) => {
      const dec = decodeLocus(bytes);
      if (!dec || !isSpatialLocus(dec)) return LOCUS_TAG_ANY;
      return dec.shape?.kind === "polygon" ? TAG_POLYGON : TAG_POINT;
    })
    .setDiagnostic((w) => {
      w.diagnostics++;
    })
    .setInHandler(LOCUS_TAG_ANY, mHeat, {
      open: (w, info, openCtx) => {
        const loc = w.lociByEntry[info.entryIndex] ?? w.lociByEntry[0]!;
        openCtx.setOutLocus(encodeLocus(loc));
      },
      step: (w, info, inCtx) => {
        const idx = Number(info.channelId);
        if (!w.suppliedEntries.has(idx)) {
          w.suppliedEntries.add(idx);
          const amt = Math.min(25, info.budget);
          inCtx.supply(amt);
          w.inflow += amt;
        }
        inCtx.close();
      },
      close: () => {},
    })
    .setOutHandler(LOCUS_TAG_ANY, mHeat, cManifest, {
      open: (w, info, openCtx) => {
        const dec = decodeLocus(info.inLocus);
        if (dec && isSpatialLocus(dec)) {
          w.mergedPos = [dec.pos[0], dec.pos[1]];
        }
        openCtx.setOutLocus(info.inLocus);
      },
      pulse: (w, info, outCtx) => {
        if (!outCtx) return;
        const dec = decodeLocus(info.inLocus);
        const pos = dec && isSpatialLocus(dec) ? dec.pos : ([12, 8, 0] as const);
        const res = w.rpg.applyMeasureAt(pos[0], pos[1], "heat", info.budget, { radius: 2.5 });
        if (res.absorbed > 0) {
          outCtx.consume(res.absorbed);
          w.absorbed += res.absorbed;
        }
      },
      stream: (w, info, outCtx) => {
        if (!outCtx) return;
        const dec = decodeLocus(info.inLocus);
        const pos = dec && isSpatialLocus(dec) ? dec.pos : ([12, 8, 0] as const);
        const res = w.rpg.applyMeasureAt(pos[0], pos[1], "heat", info.budget, { radius: 2.5 });
        if (res.absorbed > 0) {
          outCtx.consume(res.absorbed);
          w.absorbed += res.absorbed;
        }
      },
      close: () => {},
    })
    .setOutHandler(LOCUS_TAG_ANY, mHeat, CONCEPT_ID_NONE, {
      pulse: (w, info) => {
        w.unhandled += info.budget;
      },
      stream: (w, info) => {
        w.unhandled += info.budget;
      },
    })
    .setMergeLociForLocus(TAG_POINT, (w, entries, sink) => {
      w.specMergeCalls++;
      const merged = mergeSpatialEntries(entries);
      if (!merged) return false;
      sink.write(merged);
      return true;
    })
    .setMergeLoci((w, entries, sink) => {
      w.globalMergeCalls++;
      const merged = mergeSpatialEntries(entries);
      if (!merged) return false;
      sink.write(merged);
      return true;
    });

  using adapter = ab.build();
  assert.equal(adapter.validateGraph(graph), null);

  const runMergeCase = (lociByEntry: readonly SpatialLocusData[]): RpgMergeWorld => {
    const rpg = new RpgWorld();
    const target = rpg.spawnGoblin(12, 8, 180);
    const hpBefore = target.hp;
    const state: RpgMergeWorld = {
      rpg,
      lociByEntry,
      suppliedEntries: new Set(),
      specMergeCalls: 0,
      globalMergeCalls: 0,
      mergedPos: null,
      inflow: 0,
      absorbed: 0,
      unhandled: 0,
      diagnostics: 0,
    };
    using exec = new Execution(graph, adapter);
    for (let i = 0; i < 10 && exec.getState() === ExecutionState.ACTIVE; i++) {
      exec.step(DT, state);
    }
    assert.equal(exec.getState(), ExecutionState.FINISHED);
    assert.equal(state.diagnostics, 0);
    approxEqual(state.inflow, 50, 1e-12, "two-entry heat inflow");
    approxEqual(state.absorbed + state.unhandled, state.inflow, 1e-12, "exact heat conservation");
    assert.ok(state.absorbed > 0 && target.hp < hpBefore, "merged heat must honestly damage live goblin");
    return state;
  };

  // Homogeneous TAG_POINT -> invokes setMergeLociForLocus(TAG_POINT), never global mergeLoci
  const hom = runMergeCase([
    makeSpatialLocusData([11, 8, 0], [1, 0, 0]),
    makeSpatialLocusData([13, 8, 0], [1, 0, 0]),
  ]);
  assert.ok(hom.specMergeCalls >= 1, "homogeneous TAG_POINT must invoke mergeLociForLocus");
  assert.equal(hom.globalMergeCalls, 0, "homogeneous TAG_POINT must not fall back to global mergeLoci");
  assert.ok(hom.mergedPos !== null);
  approxEqual(hom.mergedPos[0], 12, 1e-9, "merged spatial X midpoint");
  approxEqual(hom.mergedPos[1], 8, 1e-9, "merged spatial Y midpoint");

  // Heterogeneous TAG_POINT + TAG_POLYGON -> falls back to global mergeLoci
  const het = runMergeCase([
    makeSpatialLocusData([11, 8, 0], [1, 0, 0]),
    makeSpatialLocusData([13, 8, 0], [1, 0, 0], [0, 0, 1], {
      shape: { kind: "polygon", sides: 6, radius: 2.0 },
    }),
  ]);
  assert.equal(het.specMergeCalls, 0, "heterogeneous tags must not invoke single-tag mergeLociForLocus");
  assert.ok(het.globalMergeCalls >= 1, "heterogeneous tags must fall back to global mergeLoci");

  return `RpgWorld LIF merge verified (hom spec=${hom.specMergeCalls}/global=0 at [${hom.mergedPos[0]},${hom.mergedPos[1]}], het spec=0/global=${het.globalMergeCalls}, conservation exact)`;
}

/* ========================================================================= */
/* 4. UnhandledLocusPolicy.REST vs OUT_NONE & DiagnosticCode.UNHANDLED_LOCUS */
/* ========================================================================= */

function testUnhandledLocusPoliciesOnSocialWorld(
  ctx: Context,
  socialLex: CompiledLexicon,
): string {
  const mRumor = requireMeasure(socialLex, "rumor");
  const cPropagate = requireConcept(socialLex, "propagate");
  const cExpress = requireConcept(socialLex, "express");

  // Single-measure rumor graph: in(rumor) -> propagate(rumor) --REST--> express(rumor)
  const doc = directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "rumor"),
      makeConceptNode("spread", "propagate", { maxHops: 2, minTrust: 0.2, hopDelay: 0.1 }, "rumor"),
      makeConceptNode("fallback_expr", "express", undefined, "rumor"),
    ],
    [
      makeChannel("in", "spread", { weight: 1 }),
      makeChannel("spread", "fallback_expr", { exit: "rest", weight: 1 }),
    ],
    "test:social-unhandled-locus-policy",
  );
  using graph = compileGraphDoc(socialLex.lexicon, doc);

  const TAG_CIVIC = 1;
  const TAG_SHADOW_UNHANDLED = 99;
  const BUDGET = 40;

  interface PolicyRunState {
    readonly world: SocialWorld;
    supplied: boolean;
    inflow: number;
    absorbed: number;
    outNoneAmount: number;
    propagateOpens: number;
    expressOpens: number;
    expressBudgetSeen: number;
    readonly diagnostics: DiagnosticInfo[];
  }

  const runScenario = (
    actorId: string,
    expectedFaction: Faction,
    policy: UnhandledLocusPolicy,
  ): {
    state: PolicyRunState;
    rumorBefore: number;
    rumorAfter: number;
  } => {
    const world = new SocialWorld(false);
    const actor = world.actors.get(actorId);
    assert.ok(actor && actor.faction === expectedFaction, `Expected ${actorId} in faction ${expectedFaction}`);
    const rumorBefore = actor.stats.rumor;

    using ab = new AdapterBuilder<PolicyRunState>(ctx);
    ab.setStrictFlags(AdapterStrictFlags.DEFAULT)
      .setUnhandledLocusPolicy(policy)
      .setClassifyLocus((st, bytes) => {
        const dec = decodeLocus(bytes);
        if (!dec || !isSocialLocus(dec)) return LOCUS_TAG_ANY;
        const a = st.world.actors.get(dec.actorId);
        return a?.faction === "shadow" ? TAG_SHADOW_UNHANDLED : TAG_CIVIC;
      })
      .setDiagnostic((st, d) => {
        st.diagnostics.push(d);
      })
      .setInHandler(LOCUS_TAG_ANY, mRumor, {
        open: (_st, info, openCtx) => {
          openCtx.setOutLocus(info.inLocus);
        },
        step: (st, info, inCtx) => {
          if (!st.supplied) {
            st.supplied = true;
            const amt = Math.min(BUDGET, info.budget);
            inCtx.supply(amt);
            st.inflow += amt;
          }
          inCtx.close();
        },
        close: () => {},
      })
      // Intentionally register `propagate` ONLY for TAG_CIVIC (not TAG_SHADOW_UNHANDLED!)
      .setOutHandler(TAG_CIVIC, mRumor, cPropagate, {
        open: (st, info, openCtx) => {
          st.propagateOpens++;
          openCtx.setOutLocus(info.inLocus);
        },
        pulse: (_st, _info, outCtx) => {
          // Leave unconsumed and close so rumor routes cleanly to REST -> express
          outCtx?.close();
        },
        stream: (_st, _info, outCtx) => {
          outCtx?.close();
        },
        close: () => {},
      })
      .setOutHandler(LOCUS_TAG_ANY, mRumor, cExpress, {
        open: (st, info, openCtx) => {
          st.expressOpens++;
          openCtx.setOutLocus(info.inLocus);
        },
        pulse: (st, info, outCtx) => {
          st.expressBudgetSeen += info.budget;
          if (!outCtx) return;
          const loc = decodeSocialOrDefault(st.world, info.inLocus, actorId);
          const res = st.world.express([loc.actorId], "rumor", info.budget);
          if (res.absorbed > 0) {
            outCtx.consume(res.absorbed);
            st.absorbed += res.absorbed;
          }
        },
        stream: (st, info, outCtx) => {
          st.expressBudgetSeen += info.budget;
          if (!outCtx) return;
          const loc = decodeSocialOrDefault(st.world, info.inLocus, actorId);
          const res = st.world.express([loc.actorId], "rumor", info.budget);
          if (res.absorbed > 0) {
            outCtx.consume(res.absorbed);
            st.absorbed += res.absorbed;
          }
        },
        close: () => {},
      })
      .setOutHandler(LOCUS_TAG_ANY, mRumor, CONCEPT_ID_NONE, {
        pulse: (st, info) => {
          st.outNoneAmount += info.budget;
        },
        stream: (st, info) => {
          st.outNoneAmount += info.budget;
        },
      });

    using adapter = ab.build();
    assert.equal(adapter.validateGraph(graph), null);

    const state: PolicyRunState = {
      world,
      supplied: false,
      inflow: 0,
      absorbed: 0,
      outNoneAmount: 0,
      propagateOpens: 0,
      expressOpens: 0,
      expressBudgetSeen: 0,
      diagnostics: [],
    };

    const initLocus = encodeLocus(
      makeSocialLocusData(actorId, { scope: "actor", factionId: actor.faction }),
    );
    using exec = new Execution(graph, adapter, { initialLocus: initLocus });
    for (let i = 0; i < 10 && exec.getState() === ExecutionState.ACTIVE; i++) {
      exec.step(DT, state);
    }
    assert.equal(exec.getState(), ExecutionState.FINISHED);
    approxEqual(state.inflow, BUDGET, 1e-12, "policy scenario inflow");
    approxEqual(
      state.absorbed + state.outNoneAmount,
      state.inflow,
      1e-12,
      `policy scenario exact conservation (${actorId}, policy=${policy})`,
    );

    return { state, rumorBefore, rumorAfter: actor.stats.rumor };
  };

  // A. Handled civic locus (guildmaster -> TAG_CIVIC): propagate runs, 0 diagnostics
  const civic = runScenario("guildmaster", "guild", UnhandledLocusPolicy.REST);
  assert.equal(civic.state.propagateOpens, 1);
  assert.equal(civic.state.diagnostics.length, 0);
  approxEqual(civic.state.expressBudgetSeen, BUDGET, 1e-12);
  assert.ok(civic.rumorAfter > civic.rumorBefore, "handled civic actor rumor must increase");

  // B. Unhandled shadow locus (whisper -> TAG_SHADOW_UNHANDLED) under UnhandledLocusPolicy.REST
  const restCase = runScenario("whisper", "shadow", UnhandledLocusPolicy.REST);
  assert.equal(restCase.state.propagateOpens, 0, "REST policy must not open unhandled propagate");
  assert.equal(restCase.state.expressOpens, 1, "REST policy must route budget to REST express");
  approxEqual(restCase.state.expressBudgetSeen, BUDGET, 1e-12);
  approxEqual(restCase.state.absorbed, BUDGET, 1e-12);
  approxEqual(restCase.state.outNoneAmount, 0, 1e-12);
  approxEqual(restCase.rumorAfter - restCase.rumorBefore, BUDGET, 1e-9);
  const dRest = restCase.state.diagnostics.find(
    (d) => d.code === DiagnosticCode.UNHANDLED_LOCUS,
  );
  assert.ok(dRest !== undefined, "REST policy must emit DiagnosticCode.UNHANDLED_LOCUS");
  assert.equal(dRest.reported, TAG_SHADOW_UNHANDLED);
  assert.equal(dRest.clamped, 0);
  assert.ok(dRest.channelId > 0n);

  // C. Unhandled shadow locus (whisper -> TAG_SHADOW_UNHANDLED) under UnhandledLocusPolicy.OUT_NONE
  const noneCase = runScenario("whisper", "shadow", UnhandledLocusPolicy.OUT_NONE);
  assert.equal(noneCase.state.propagateOpens, 0, "OUT_NONE policy must not open unhandled propagate");
  assert.equal(noneCase.state.expressOpens, 0, "OUT_NONE policy must bypass REST express");
  approxEqual(noneCase.state.expressBudgetSeen, 0, 1e-12);
  approxEqual(noneCase.state.absorbed, 0, 1e-12);
  approxEqual(noneCase.state.outNoneAmount, BUDGET, 1e-12);
  approxEqual(noneCase.rumorAfter, noneCase.rumorBefore, 1e-12, "OUT_NONE must leave actor rumor unchanged");
  const dNone = noneCase.state.diagnostics.find(
    (d) => d.code === DiagnosticCode.UNHANDLED_LOCUS,
  );
  assert.ok(dNone !== undefined, "OUT_NONE policy must emit DiagnosticCode.UNHANDLED_LOCUS");
  assert.equal(dNone.reported, TAG_SHADOW_UNHANDLED);
  assert.equal(dNone.clamped, 0);
  assert.ok(dNone.channelId > 0n);

  return `UnhandledLocusPolicy verified on live SocialWorld (REST absorbed=${restCase.state.absorbed}/outNone=${restCase.state.outNoneAmount}, OUT_NONE absorbed=${noneCase.state.absorbed}/outNone=${noneCase.state.outNoneAmount}, UNHANDLED_LOCUS reported=${TAG_SHADOW_UNHANDLED})`;
}

/* ========================================================================= */
/* 5. Production Locus Classifiers (Strict Codec Consistency)                */
/* ========================================================================= */

function testProductionLocusClassifiers(): string {
  // 5a. All 5 valid spatial shapes (with full optional fields)
  const spatialCases: ReadonlyArray<readonly [SpatialShape | undefined, LocusTag]> = [
    [undefined, SPATIAL_LOCUS_TAG.POINT],
    [{ kind: "point" }, SPATIAL_LOCUS_TAG.POINT],
    [{ kind: "polygon", sides: 6, radius: 2.5 }, SPATIAL_LOCUS_TAG.POLYGON],
    [{ kind: "cone", angle: 1.1, range: 6.0 }, SPATIAL_LOCUS_TAG.CONE],
    [{ kind: "wall", width: 4.0, thickness: 0.6 }, SPATIAL_LOCUS_TAG.WALL],
    [{ kind: "ring", innerRadius: 1.2, outerRadius: 3.4 }, SPATIAL_LOCUS_TAG.RING],
  ];
  for (const [shape, expectedTag] of spatialCases) {
    const buf = encodeLocus(
      makeSpatialLocusData([1, 2, 3], [1, 0, 0], [0, 0, 1], {
        ...(shape ? { shape } : {}),
        entityId: "goblin_1",
        sourceId: "caster",
        pairPos: [4, 5, 6],
        pairEntityId: "goblin_2",
        tag: "burn",
      }),
    );
    assert.equal(classifySpatialLocus(buf), expectedTag);
    assert.equal(classifySocialLocus(buf), LOCUS_TAG_ANY);
    assert.equal(classifyOccultLocus(buf), LOCUS_TAG_ANY);
  }

  // 5b. All 6 valid social scopes
  const socialCases: ReadonlyArray<readonly [SocialScope, LocusTag]> = [
    ["actor", SOCIAL_LOCUS_TAG.ACTOR],
    ["neighbors", SOCIAL_LOCUS_TAG.NEIGHBORS],
    ["faction", SOCIAL_LOCUS_TAG.FACTION],
    ["rivals", SOCIAL_LOCUS_TAG.RIVALS],
    ["city", SOCIAL_LOCUS_TAG.CITY],
    ["edge", SOCIAL_LOCUS_TAG.EDGE],
  ];
  for (const [scope, expectedTag] of socialCases) {
    const buf = encodeLocus(
      makeSocialLocusData("tavern", {
        scope,
        targetActorId: "herald",
        factionId: "guild",
        depth: 2,
        fromActor: "guildmaster",
        topic: "tariff",
      }),
    );
    assert.equal(classifySocialLocus(buf), expectedTag);
    assert.equal(classifySpatialLocus(buf), LOCUS_TAG_ANY);
    assert.equal(classifyOccultLocus(buf), LOCUS_TAG_ANY);
  }

  // 5c. All 6 valid occult scopes
  const occultCases: ReadonlyArray<readonly [OccultScope, LocusTag]> = [
    ["entity", OCCULT_LOCUS_TAG.ENTITY],
    ["bloodline", OCCULT_LOCUS_TAG.BLOODLINE],
    ["covenant", OCCULT_LOCUS_TAG.COVENANT],
    ["sanctum", OCCULT_LOCUS_TAG.SANCTUM],
    ["relic", OCCULT_LOCUS_TAG.RELIC],
    ["pair", OCCULT_LOCUS_TAG.PAIR],
  ];
  for (const [scope, expectedTag] of occultCases) {
    const buf = encodeLocus(
      makeOccultLocusData("chalice", {
        scope,
        targetEntityId: "mirror",
        groupId: "ashford",
        fromEntity: "matriarch",
        rite: "oath",
      }),
    );
    assert.equal(classifyOccultLocus(buf), expectedTag);
    assert.equal(classifySpatialLocus(buf), LOCUS_TAG_ANY);
    assert.equal(classifySocialLocus(buf), LOCUS_TAG_ANY);
  }

  // 5d. Every strictly shorter truncated prefix of fully populated buffers
  const fullSpatial = encodeLocus(
    makeSpatialLocusData([1, 2, 3], [1, 0, 0], [0, 0, 1], {
      shape: { kind: "polygon", sides: 6, radius: 2.5 },
      entityId: "goblin_1",
      sourceId: "caster",
      pairPos: [4, 5, 6],
      pairEntityId: "goblin_2",
      tag: "burn",
    }),
  );
  const fullSocial = encodeLocus(
    makeSocialLocusData("tavern", {
      scope: "edge",
      targetActorId: "herald",
      factionId: "guild",
      depth: 2,
      fromActor: "guildmaster",
      topic: "tariff",
    }),
  );
  const fullOccult = encodeLocus(
    makeOccultLocusData("chalice", {
      scope: "pair",
      targetEntityId: "mirror",
      groupId: "ashford",
      fromEntity: "matriarch",
      rite: "oath",
    }),
  );

  let prefixChecks = 0;
  for (const fullBuf of [fullSpatial, fullSocial, fullOccult]) {
    for (let len = 0; len < fullBuf.byteLength; len++) {
      const prefix = fullBuf.subarray(0, len);
      assert.equal(decodeLocus(prefix), null, `prefix len=${len} must not decode`);
      assert.equal(classifySpatialLocus(prefix), LOCUS_TAG_ANY);
      assert.equal(classifySocialLocus(prefix), LOCUS_TAG_ANY);
      assert.equal(classifyOccultLocus(prefix), LOCUS_TAG_ANY);
      prefixChecks++;
    }
  }

  // 5e. Corrupted payloads: non-finite floats, negative shape extents, bad flags, bad UTF-8, trailing bytes
  const corruptBuffers: Uint8Array[] = [];

  for (const badFloat of [Number.NaN, Number.POSITIVE_INFINITY, Number.NEGATIVE_INFINITY]) {
    const bPos = new Uint8Array(fullSpatial);
    new DataView(bPos.buffer).setFloat64(2, badFloat, true);
    corruptBuffers.push(bPos);

    const bPair = new Uint8Array(fullSpatial);
    // pairPos starts immediately after 74 fixed bytes + 17 polygon bytes = offset 91
    new DataView(bPair.buffer).setFloat64(91, badFloat, true);
    corruptBuffers.push(bPair);
  }

  // Negative polygon radius (offset 74 + 9 = 83) and negative polygon sides (offset 74 + 1 = 75)
  for (const shapeOff of [75, 83]) {
    const bNeg = new Uint8Array(fullSpatial);
    new DataView(bNeg.buffer).setFloat64(shapeOff, -1.0, true);
    corruptBuffers.push(bNeg);
  }

  // Unknown flag bits
  for (const base of [fullSpatial, fullSocial, fullOccult]) {
    const bFlag = new Uint8Array(base);
    bFlag[1] = bFlag[1]! | 0x80;
    corruptBuffers.push(bFlag);

    // Trailing garbage byte
    corruptBuffers.push(new Uint8Array([...base, 0x00]));
  }

  // Invalid UTF-8 (0xff and overlong 0xc0 0xaf) in social & occult mandatory string payloads (offset 7)
  for (const base of [fullSocial, fullOccult]) {
    const bFF = new Uint8Array(base);
    bFF[7] = 0xff;
    corruptBuffers.push(bFF);

    const bOverlong = new Uint8Array(base);
    bOverlong[7] = 0xc0;
    bOverlong[8] = 0xaf;
    corruptBuffers.push(bOverlong);
  }

  // Invalid UTF-8 in spatial entityId string payload (starts at 74 + 17 + 24 + 4 = 119)
  const bSpatialUtf8 = new Uint8Array(fullSpatial);
  bSpatialUtf8[119] = 0xff;
  corruptBuffers.push(bSpatialUtf8);

  for (const buf of corruptBuffers) {
    const dec = decodeLocus(buf);
    assert.equal(dec, null, "corrupt buffer must be rejected by decodeLocus");
    assert.equal(classifySpatialLocus(buf), LOCUS_TAG_ANY);
    assert.equal(classifySocialLocus(buf), LOCUS_TAG_ANY);
    assert.equal(classifyOccultLocus(buf), LOCUS_TAG_ANY);
  }

  return `5 spatial + 6 social + 6 occult valid tags, ${prefixChecks} truncated prefixes, and ${corruptBuffers.length} corrupt payloads verified 1:1 with decodeLocus`;
}

/* ========================================================================= */
/* 6. Live Single-Channel Pinned Social Continuous Refills                   */
/*    (6a: `mobilize` rivals -> faction; 6b: `forge_pact` edge -> faction)   */
/* ========================================================================= */

function testPinnedSocialMobilizeRefill(
  ctx: Context,
  socialLex: CompiledLexicon,
): string {
  using adapter = createSocialAdapter(ctx, socialLex);

  // ---- 6a. Pinned `(SOCIAL_LOCUS_TAG.RIVALS, 0, mobilize)` single-channel continuous refill ----
  // Both branches converge on `bus`, which feeds `rally_or_flip` through a SINGLE finite-bandwidth
  // internal edge (`IntEdge(bus->rally_or_flip)`). Because every token emitted by that internal
  // edge is CONTINUOUS with the exact same `StreamKey`, tick 2's `scope_faction` delivery refills
  // the STILL-OPEN pinned `mobilize` channel in place on the exact same `channelId` (zero second
  // channel, zero PULSE channel openings).
  const mobDoc = directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "solidarity"),
      makeConceptNode("delay", "hold", { duration: 0.05 }, "solidarity"),
      makeConceptNode("court_bloc", "scope_faction", undefined, "solidarity"),
      makeEntryNode("bus", "solidarity"),
      makeConceptNode("rally_or_flip", "mobilize", { threshold: 50 }, "solidarity"),
    ],
    [
      makeChannel("in", "bus", { weight: 0.04 }),
      makeChannel("in", "delay", { weight: 0.96 }),
      makeChannel("delay", "court_bloc", { exit: "rest", weight: 1 }),
      makeChannel("court_bloc", "bus", { exit: "flow", weight: 1 }),
      makeChannel("bus", "rally_or_flip", { weight: 1, bandwidth: 10_000 }),
    ],
    "test:pinned-social-mobilize-refill",
  );

  using mobGraph = compileGraphDoc(socialLex.lexicon, mobDoc);
  assert.equal(adapter.validateGraph(mobGraph), null);

  const mobWorld = new SocialWorld(false);
  const mobHerald = mobWorld.actor("herald");
  const mobGuildmaster = mobWorld.actor("guildmaster");
  assert.ok(mobHerald && mobHerald.faction === "court", "herald must start in court");
  assert.ok(
    mobGuildmaster && mobGuildmaster.faction === "guild",
    "guildmaster must start in guild",
  );

  const mobScopeCalls: Array<{
    readonly scope: string;
    readonly actorId: string;
    readonly factionOrTargetId: string | undefined;
  }> = [];
  const origMobResolveScope = mobWorld.resolveScope.bind(mobWorld);
  mobWorld.resolveScope = (scope, actorId, factionOrTargetId, depth) => {
    mobScopeCalls.push({ scope, actorId, factionOrTargetId });
    return origMobResolveScope(scope, actorId, factionOrTargetId, depth);
  };

  const mobInvokeLog: Array<{
    readonly actorCount: number;
    readonly amount: number;
    readonly sourceFaction: Faction | undefined;
  }> = [];
  const origMobMobilize = mobWorld.mobilize.bind(mobWorld);
  mobWorld.mobilize = (actorIds, measure, amount, threshold, sourceFaction) => {
    mobInvokeLog.push({ actorCount: actorIds.length, amount, sourceFaction });
    return origMobMobilize(actorIds, measure, amount, threshold, sourceFaction);
  };

  const mobSession = createSocialSession(mobWorld, socialLex);
  const mobInitLoc = makeSocialLocusData("herald", {
    scope: "rivals",
    factionId: "guild",
    fromActor: "guildmaster",
  });
  const MOB_BUDGET = 250;
  mobSession.registerRun(1, MOB_BUDGET, mobInitLoc, 1);

  const allMobPulses: Array<{ readonly kind: string; readonly channelId: number; readonly amount: number }> = [];
  const collectMobPulses = () => {
    for (const p of mobSession.drainPulses()) {
      if (p.concept === "mobilize") {
        allMobPulses.push({ kind: p.kind, channelId: p.channelId, amount: p.amount });
      }
    }
  };

  using mobExec = new Execution(mobGraph, adapter, {
    initialLocus: encodeLocus(mobInitLoc),
    sourceTag: 1n,
    stepMode: StepMode.FIXED,
  });

  // Tick 1: Branch A opens & pins `(SOCIAL_LOCUS_TAG.RIVALS, 0, mobilize)` with trickle `10`.
  mobExec.step(DT, mobSession);
  mobSession.stepVisuals(DT);
  collectMobPulses();
  assert.equal(mobExec.getState(), ExecutionState.ACTIVE, "execution must stay active while hold is armed");
  assert.equal(mobHerald.faction, "court", "tick 1 trickle (10) must not flip herald yet");
  assert.equal(mobInvokeLog.length, 1, "tick 1 must invoke mobilize exactly once");
  assert.equal(mobInvokeLog[0]!.sourceFaction, "guild");
  assert.equal(mobScopeCalls[0]?.scope, "rivals");
  assert.equal(mobScopeCalls[0]?.factionOrTargetId, "guild");
  assert.equal(
    allMobPulses.filter((p) => p.kind === "out-open").length,
    1,
    "tick 1 must emit exactly 1 out-open on mobilize",
  );
  assert.equal(
    allMobPulses.filter((p) => p.kind === "stream").length,
    1,
    "tick 1 must emit exactly 1 stream delivery on mobilize",
  );
  assert.equal(
    allMobPulses.filter((p) => p.kind === "pulse").length,
    0,
    "tick 1 must emit 0 pulse deliveries on mobilize",
  );
  assert.equal(
    allMobPulses.filter((p) => p.kind === "close").length,
    0,
    "mobilize channel must remain open across tick 1 -> tick 2",
  );

  // Remaining ticks: Branch B unseals `240` with `scope='faction', factionId='court', fromActor='guildmaster'`
  // and refills the EXACT SAME pinned `mobilize` channel.
  for (let i = 0; i < 15 && mobExec.getState() === ExecutionState.ACTIVE; i++) {
    mobExec.step(DT, mobSession);
    mobSession.stepVisuals(DT);
    collectMobPulses();
  }
  assert.equal(mobExec.getState(), ExecutionState.FINISHED);
  mobSession.unregisterRun(1, false, false);

  const mobChannelIds = new Set(allMobPulses.map((p) => p.channelId));
  const mobOpenCount = allMobPulses.filter((p) => p.kind === "out-open").length;
  const mobStreamCount = allMobPulses.filter((p) => p.kind === "stream").length;
  const mobPulseCount = allMobPulses.filter((p) => p.kind === "pulse").length;
  const mobCloseCount = allMobPulses.filter((p) => p.kind === "close").length;

  assert.equal(mobOpenCount, 1, `only ONE mobilize channel may open, got ${mobOpenCount} out-opens`);
  assert.equal(
    mobPulseCount,
    0,
    `mobilize must receive 0 PULSE deliveries (no separate pulse channel), got ${mobPulseCount}`,
  );
  assert.equal(
    mobChannelIds.size,
    1,
    `continuous refill must reuse a SINGLE mobilize channelId across all events, saw [${[...mobChannelIds].join(",")}]`,
  );
  assert.equal(mobCloseCount, 1, `only ONE mobilize channel may open & close, got ${mobCloseCount} closes`);
  assert.equal(mobStreamCount, 2, `expected exactly 2 mobilize stream deliveries (tick 1 rivals + tick 2 faction), got ${mobStreamCount}`);
  assert.equal(mobScopeCalls.length, 2, `expected 2 resolveScope calls on mobilize, got ${mobScopeCalls.length}`);
  assert.equal(mobScopeCalls[0]!.scope, "rivals");
  assert.equal(mobScopeCalls[0]!.actorId, "herald");
  assert.equal(mobScopeCalls[0]!.factionOrTargetId, "guild");
  assert.equal(mobScopeCalls[1]!.scope, "faction");
  assert.equal(mobScopeCalls[1]!.actorId, "herald");
  assert.equal(mobScopeCalls[1]!.factionOrTargetId, "court");
  assert.equal(mobInvokeLog.length, 2);
  assert.equal(mobInvokeLog[0]!.actorCount, 9, "rivals of guild must resolve 9 actors");
  approxEqual(mobInvokeLog[0]!.amount, 10, 1e-6, "tick 1 trickle amount must be 10");
  assert.equal(mobInvokeLog[1]!.actorCount, 3, "faction court refill must resolve 3 court actors");
  approxEqual(mobInvokeLog[1]!.amount, 240, 1e-6, "tick 2 faction refill amount must be 240");
  assert.equal(
    mobInvokeLog[1]!.sourceFaction,
    "guild",
    "faction refill on pinned rivals mobilize handler must fall back to origin actor guildmaster's faction ('guild'), NOT 'court'",
  );
  assert.equal(
    mobHerald.faction,
    "guild",
    "single-channel faction refill must flip herald from court -> guild",
  );

  const mobLedger = mobSession.getLedger();
  assert.equal(mobLedger.diagnostics, 0);
  assert.ok(mobLedger.maxImbalance <= 1e-6 * MOB_BUDGET, `mob imbalance=${mobLedger.maxImbalance}`);
  const mobInflow = mobLedger.inflow["solidarity"] ?? 0;
  const mobOutflow =
    (mobLedger.absorbed["solidarity"] ?? 0) +
    (mobLedger.unhandled["solidarity"] ?? 0) +
    mobLedger.cancelled;
  approxEqual(mobInflow, MOB_BUDGET, 1e-6, "mobilize inflow must equal budget");
  approxEqual(mobOutflow, MOB_BUDGET, 1e-6, "mobilize outflow must conserve budget");

  // ---- 6b. Pinned `(SOCIAL_LOCUS_TAG.EDGE, 0, forge_pact)` single-channel continuous refill ----
  // Branch A opens `forge_pact` on tick 1 with `scope='edge'` (`herald <-> guildmaster`),
  // pinning `(SOCIAL_LOCUS_TAG.EDGE, 0, forge_pact)` on one channelId.
  // Branch B unseals on tick 2 with `scope='faction', factionId='court'` (`herald`, `magistrate`,
  // `duchess`) through the SAME finite-bandwidth edge `bus -> pact`, refilling the exact same
  // `channelId`, replacing the temporary pact edges cleanly, and rolling back all pact state on cancel.
  const pactDoc = directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "trust"),
      makeConceptNode("delay", "hold", { duration: 0.05 }, "trust"),
      makeConceptNode("court_bloc", "scope_faction", undefined, "trust"),
      makeEntryNode("bus", "trust"),
      makeConceptNode("pact", "forge_pact", { strength: 0.4, upkeep: 120 }, "trust"),
    ],
    [
      makeChannel("in", "bus", { weight: 0.04 }),
      makeChannel("in", "delay", { weight: 0.96 }),
      makeChannel("delay", "court_bloc", { exit: "rest", weight: 1 }),
      makeChannel("court_bloc", "bus", { exit: "flow", weight: 1 }),
      makeChannel("bus", "pact", { weight: 1, bandwidth: 10_000 }),
    ],
    "test:pinned-social-forge-pact-refill",
  );

  using pactGraph = compileGraphDoc(socialLex.lexicon, pactDoc);
  assert.equal(adapter.validateGraph(pactGraph), null);

  const pactWorld = new SocialWorld(false);
  const baselineEdgeCount = pactWorld.edges.length;
  assert.equal(
    pactWorld.edges.filter((e) => e.kind === "pact").length,
    0,
    "world must start with zero pact edges",
  );
  const baseHeraldMagEdge = pactWorld.edges.find(
    (e) => e.from === "herald" && e.to === "magistrate" && e.kind !== "pact",
  );
  assert.ok(baseHeraldMagEdge, "baseline herald->magistrate edge must exist");
  const baselineHeraldMagTrust = baseHeraldMagEdge.trust;

  const pactSession = createSocialSession(pactWorld, socialLex);
  const pactInitLoc = makeSocialLocusData("herald", {
    scope: "edge",
    targetActorId: "guildmaster",
    fromActor: "guildmaster",
  });
  const PACT_BUDGET = 100;
  pactSession.registerRun(1, PACT_BUDGET, pactInitLoc, 1);

  const allPactPulses: Array<{ readonly kind: string; readonly channelId: number; readonly amount: number }> = [];
  const collectPactPulses = () => {
    for (const p of pactSession.drainPulses()) {
      if (p.concept === "forge_pact") {
        allPactPulses.push({ kind: p.kind, channelId: p.channelId, amount: p.amount });
      }
    }
  };

  using pactExec = new Execution(pactGraph, adapter, {
    initialLocus: encodeLocus(pactInitLoc),
    sourceTag: 1n,
    stepMode: StepMode.FIXED,
  });

  // Tick 1: opens ONE `forge_pact` channel with `scope='edge'` (`herald <-> guildmaster`).
  pactExec.step(DT, pactSession);
  pactSession.stepVisuals(DT);
  collectPactPulses();
  assert.equal(pactExec.getState(), ExecutionState.ACTIVE);
  assert.equal(allPactPulses.filter((p) => p.kind === "out-open").length, 1);
  assert.equal(allPactPulses.filter((p) => p.kind === "stream").length, 1);
  assert.equal(allPactPulses.filter((p) => p.kind === "pulse").length, 0);
  assert.equal(allPactPulses.filter((p) => p.kind === "close").length, 0);
  const pactChannelId = allPactPulses[0]!.channelId;

  assert.equal(pactSession.institutions.size, 1);
  assert.equal(pactWorld.institutions.size, 1);
  const instTick1 = [...pactSession.institutions.values()][0]!;
  assert.equal(Number(instTick1.channelId), pactChannelId);
  assert.equal(instTick1.locus.scope, "edge");
  assert.deepEqual(instTick1.actorIds, ["herald", "guildmaster"]);
  const pactEdgesTick1 = pactWorld.edges.filter((e) => e.kind === "pact");
  assert.equal(pactEdgesTick1.length, 2, "tick 1 edge pact must create bidirectional herald<->guildmaster bond");
  assert.ok(
    pactEdgesTick1.some((e) => e.from === "herald" && e.to === "guildmaster") &&
      pactEdgesTick1.some((e) => e.from === "guildmaster" && e.to === "herald"),
    "tick 1 pact edges must connect herald <-> guildmaster",
  );

  // Tick 2: `hold` unseals `96` through `scope_faction` -> `bus` -> `pact`, refilling the SAME
  // pinned `forge_pact` channelId with `scope='faction', factionId='court'`.
  pactExec.step(DT, pactSession);
  pactSession.stepVisuals(DT);
  collectPactPulses();
  assert.equal(pactExec.getState(), ExecutionState.ACTIVE, "forge_pact must stay active with ~92 upkeep remaining");
  assert.equal(allPactPulses.filter((p) => p.kind === "out-open").length, 1, "still only ONE out-open on forge_pact");
  assert.equal(allPactPulses.filter((p) => p.kind === "stream").length, 2, "tick 2 must deliver 2nd stream on same channel");
  assert.equal(allPactPulses.filter((p) => p.kind === "pulse").length, 0);
  assert.equal(allPactPulses.filter((p) => p.kind === "close").length, 0);

  assert.equal(pactSession.institutions.size, 1);
  assert.equal(pactWorld.institutions.size, 1);
  const instTick2 = [...pactSession.institutions.values()][0]!;
  assert.equal(Number(instTick2.channelId), pactChannelId);
  assert.equal(instTick2.locus.scope, "faction");
  assert.deepEqual(
    instTick2.actorIds,
    ["herald", "magistrate", "duchess"],
    "single-channel forge_pact refill must update institution targets to court faction members",
  );
  const pactEdgesTick2 = pactWorld.edges.filter((e) => e.kind === "pact");
  assert.equal(pactEdgesTick2.length, 2, "tick 2 court pact must replace prior pact bond cleanly");
  assert.ok(
    !pactEdgesTick2.some((e) => e.from === "guildmaster" || e.to === "guildmaster"),
    "prior herald<->guildmaster pact edges must be rolled back on refill",
  );
  assert.ok(
    pactEdgesTick2.every((e) => ["herald", "magistrate", "duchess"].includes(e.from) && ["herald", "magistrate", "duchess"].includes(e.to)),
    "refilled pact edges must belong strictly to court faction targets",
  );
  assert.ok(
    baseHeraldMagEdge.trust > baselineHeraldMagTrust + 0.05,
    `tick 2 court pact must boost herald->magistrate trust above baseline (${baseHeraldMagEdge.trust} vs ${baselineHeraldMagTrust})`,
  );

  // Cancel active execution mid-stream and verify exact institution + pact edge rollback & conservation.
  pactExec.cancel(pactSession);
  collectPactPulses();
  assert.equal(pactExec.getState(), ExecutionState.CANCELLED);
  pactSession.unregisterRun(1, true, false);

  const pactChannelIds = new Set(allPactPulses.map((p) => p.channelId));
  assert.equal(
    pactChannelIds.size,
    1,
    `forge_pact must use ONLY ONE channelId across open/stream/close, saw [${[...pactChannelIds].join(",")}]`,
  );
  assert.equal(allPactPulses.filter((p) => p.kind === "out-open").length, 1);
  assert.equal(allPactPulses.filter((p) => p.kind === "stream").length, 2);
  assert.equal(allPactPulses.filter((p) => p.kind === "pulse").length, 0);
  assert.equal(allPactPulses.filter((p) => p.kind === "close").length, 1);

  assert.equal(pactSession.institutions.size, 0, "cancel must remove session institution");
  assert.equal(pactWorld.institutions.size, 0, "cancel must remove world institution");
  assert.equal(pactWorld.edges.length, baselineEdgeCount, "cancel must restore exact baseline edge count");
  assert.equal(
    pactWorld.edges.filter((e) => e.kind === "pact").length,
    0,
    "cancel must remove all temporary pact edges",
  );
  approxEqual(
    baseHeraldMagEdge.trust,
    baselineHeraldMagTrust,
    1e-12,
    "cancel must restore baseline trust on modified edges",
  );

  const pactLedger = pactSession.getLedger();
  assert.equal(pactLedger.diagnostics, 0);
  assert.ok(pactLedger.cancelled > 90, `expected cancelled residual ~92, got ${pactLedger.cancelled}`);
  assert.ok(pactLedger.maxImbalance <= 1e-6 * PACT_BUDGET, `pact imbalance=${pactLedger.maxImbalance}`);
  const pactInflow = pactLedger.inflow["trust"] ?? 0;
  const pactOutflow =
    (pactLedger.absorbed["trust"] ?? 0) +
    (pactLedger.unhandled["trust"] ?? 0) +
    pactLedger.cancelled;
  approxEqual(pactInflow, PACT_BUDGET, 1e-6, "forge_pact inflow must equal budget");
  approxEqual(pactOutflow, PACT_BUDGET, 1e-6, "forge_pact outflow+cancelled must conserve budget");

  return `mobilize ch=${[...mobChannelIds][0]} (1 open, 2 streams, 0 pulses, 1 close, rivals->faction flipped herald->guild); forge_pact ch=${pactChannelId} (1 open, 2 streams, 0 pulses, 1 close, edge->faction updated targets + clean cancel rollback)`;
}

/* ========================================================================= */
/* 7. Production Social & Occult Merge Symmetry and Metadata Aggregation     */
/* ========================================================================= */

function testProductionMergeSymmetryAndMetadata(
  ctx: Context,
  socialLex: CompiledLexicon,
  occultLex: CompiledLexicon,
): string {
  // Helper: execute a live N-entry LIF merge on production `createSocialAdapter` and capture
  // the exact merged `(scope, actorId, targetActorId)` observed by `forge_pact`.
  using socialAdapter = createSocialAdapter(ctx, socialLex);
  const runSocialEdgeMerge = (
    entrySpecs: ReadonlyArray<{ readonly loc: SocialLocusData; readonly weight: number }>,
  ): { fromId: string | undefined; toId: string | undefined; scopeCall: readonly [string, string, string | undefined] } => {
    const entryNames = entrySpecs.map((_, idx) => `in_${idx}`);
    const totalW = entrySpecs.reduce((s, e) => s + e.weight, 0);
    // Every entry uses channel weight 1 and supplies `100 * (w_i / totalW) < 90` directly
    // from its own paired `runConfigs` record so locus & weight stay atomically paired and
    // LIF accumulates all entries into one single N-ary mergeLociForLocus call (`sum = 100 >= 90`).
    const doc = directGraph(
      SOCIAL_LEXICON_ID,
      [
        ...entryNames.map((n) => makeEntryNode(n, "trust")),
        makeLifNode("join", "trust", 90, 0),
        makeConceptNode("pact", "forge_pact", { strength: 0.4, upkeep: 10 }, "trust"),
      ],
      [
        ...entryNames.map((n) => makeChannel(n, "join", { weight: 1 })),
        makeChannel("join", "pact", { weight: 1 }),
      ],
      "test:social-merge-symmetry",
    );
    using graph = compileGraphDoc(socialLex.lexicon, doc);
    assert.equal(socialAdapter.validateGraph(graph), null);

    const world = new SocialWorld(false);
    let capturedScope: [string, string, string | undefined] | null = null;
    let capturedFrom: string | undefined;
    let capturedTo: string | undefined;

    const origResolve = world.resolveScope.bind(world);
    world.resolveScope = (scope, actorId, factionOrTargetId, depth) => {
      if (capturedScope === null) {
        capturedScope = [scope, actorId, factionOrTargetId];
      }
      return origResolve(scope, actorId, factionOrTargetId, depth);
    };
    const origSetInst = world.setInstitution.bind(world);
    world.setInstitution = (handle, kind, spec) => {
      if (kind === "forge_pact" && capturedFrom === undefined) {
        capturedFrom = spec?.fromId;
        capturedTo = spec?.toId;
      }
      return origSetInst(handle, kind, spec);
    };

    const session = createSocialSession(world, socialLex);
    // Atomically pair each open's locus and exact normalized budget via runConfigs.get
    let openIdx = 0;
    const origGet = session.runConfigs.get.bind(session.runConfigs);
    session.runConfigs.get = (tag: bigint) => {
      if (tag === 1n && openIdx < entrySpecs.length) {
        const entry = entrySpecs[openIdx++]!;
        const perEntryBudget = 100 * (entry.weight / totalW);
        return {
          runId: 1,
          totalBudget: perEntryBudget * entrySpecs.length,
          streamTicks: 1,
          initialLocus: entry.loc,
        };
      }
      return origGet(tag);
    };

    using exec = new Execution(graph, socialAdapter, {
      sourceTag: 1n,
      stepMode: StepMode.FIXED,
    });
    for (let i = 0; i < 4 && exec.getState() === ExecutionState.ACTIVE; i++) {
      exec.step(DT, session);
    }
    if (exec.getState() === ExecutionState.ACTIVE) {
      exec.cancel(session);
    }
    assert.equal(session.getLedger().diagnostics, 0);
    assert.ok(capturedScope !== null, "merged social locus must reach forge_pact");
    return { fromId: capturedFrom, toId: capturedTo, scopeCall: capturedScope };
  };

  // 7a. Social EDGE equal-weight order independence
  const edgeTavernGuild = makeSocialLocusData("tavern", {
    scope: "edge",
    targetActorId: "guildmaster",
    fromActor: "tavern",
  });
  const edgeTavernHerald = makeSocialLocusData("tavern", {
    scope: "edge",
    targetActorId: "herald",
    fromActor: "tavern",
  });
  const socOrder1 = runSocialEdgeMerge([
    { loc: edgeTavernGuild, weight: 1 },
    { loc: edgeTavernHerald, weight: 1 },
  ]);
  const socOrder2 = runSocialEdgeMerge([
    { loc: edgeTavernHerald, weight: 1 },
    { loc: edgeTavernGuild, weight: 1 },
  ]);
  assert.deepEqual(
    socOrder1,
    socOrder2,
    "social EDGE equal-weight merge must be permutation-invariant",
  );
  assert.equal(socOrder1.scopeCall[0], "edge");

  // 7b. Social EDGE explicit target preservation across distinct anchors sharing target 'herald'
  const socSharedTarget = runSocialEdgeMerge([
    {
      loc: makeSocialLocusData("tavern", { scope: "edge", targetActorId: "herald", fromActor: "tavern" }),
      weight: 1,
    },
    {
      loc: makeSocialLocusData("broker", { scope: "edge", targetActorId: "herald", fromActor: "broker" }),
      weight: 1,
    },
  ]);
  assert.equal(socSharedTarget.scopeCall[0], "edge");
  assert.equal(
    socSharedTarget.scopeCall[2],
    "herald",
    `social EDGE merge must preserve explicit targetActorId='herald', got ${JSON.stringify(socSharedTarget)}`,
  );
  assert.equal(socSharedTarget.toId, "herald");

  // Helper: execute a live N-entry LIF merge on production `createOccultAdapter` and capture
  // the exact merged `(scope, entityId, targetOrGroup)` observed by `channel`.
  using occultAdapter = createOccultAdapter(ctx, occultLex);
  const runOccultMerge = (
    entrySpecs: ReadonlyArray<{ readonly loc: OccultLocusData; readonly weight: number }>,
  ): readonly [string, string, string | undefined] => {
    const entryNames = entrySpecs.map((_, idx) => `in_${idx}`);
    const totalW = entrySpecs.reduce((s, e) => s + e.weight, 0);
    // Every entry uses channel weight 1 and supplies `100 * (w_i / totalW) < 95` directly
    // from its own paired `runConfigs` record so `(locus, weight)` stays atomically paired
    // in every permutation and LIF accumulates all entries into one single N-ary merge.
    const doc = directGraph(
      OCCULT_LEXICON_ID,
      [
        ...entryNames.map((n) => makeEntryNode(n, "spirit")),
        makeLifNode("join", "spirit", 95, 0),
        makeConceptNode("chan", "channel", undefined, "spirit"),
      ],
      [
        ...entryNames.map((n) => makeChannel(n, "join", { weight: 1 })),
        makeChannel("join", "chan", { weight: 1 }),
      ],
      "test:occult-merge-symmetry",
    );
    using graph = compileGraphDoc(occultLex.lexicon, doc);
    assert.equal(occultAdapter.validateGraph(graph), null);

    const world = new OccultWorld(false);
    let capturedScope: [string, string, string | undefined] | null = null;
    const origResolve = world.resolveScope.bind(world);
    world.resolveScope = (scope, entityId, groupOrTargetId) => {
      if (capturedScope === null) {
        capturedScope = [scope, entityId, groupOrTargetId];
      }
      return origResolve(scope, entityId, groupOrTargetId);
    };

    const session = createOccultSession(world, occultLex);
    let openIdx = 0;
    const origGet = session.runConfigs.get.bind(session.runConfigs);
    session.runConfigs.get = (tag: bigint) => {
      if (tag === 1n && openIdx < entrySpecs.length) {
        const entry = entrySpecs[openIdx++]!;
        const perEntryBudget = 100 * (entry.weight / totalW);
        return {
          runId: 1,
          totalBudget: perEntryBudget * entrySpecs.length,
          streamTicks: 1,
          initialLocus: entry.loc,
        };
      }
      return origGet(tag);
    };

    using exec = new Execution(graph, occultAdapter, {
      sourceTag: 1n,
      stepMode: StepMode.FIXED,
    });
    for (let i = 0; i < 4 && exec.getState() === ExecutionState.ACTIVE; i++) {
      exec.step(DT, session);
    }
    if (exec.getState() === ExecutionState.ACTIVE) {
      exec.cancel(session);
    }
    assert.equal(session.getLedger().diagnostics, 0);
    assert.ok(capturedScope !== null, "merged occult locus must reach channel");
    return capturedScope;
  };

  // 7c. Occult 3-way non-transitive near-equal weights across all 6 permutations
  //     (verifying both 1e-12 gap and MERGE_TIE_EPS=1e-14 boundary!)
  const perms: ReadonlyArray<readonly [number, number, number]> = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
  ];
  let permWinner = "";
  for (const epsGap of [1.5e-12, 1.5e-14]) {
    const occItems = [
      {
        loc: makeOccultLocusData("altar", { scope: "pair", targetEntityId: "chalice", fromEntity: "altar" }),
        weight: 1 - epsGap,
      },
      {
        loc: makeOccultLocusData("altar", { scope: "pair", targetEntityId: "mirror", fromEntity: "altar" }),
        weight: 1 - epsGap * 0.5,
      },
      {
        loc: makeOccultLocusData("altar", { scope: "pair", targetEntityId: "seal", fromEntity: "altar" }),
        weight: 1.0,
      },
    ] as const;

    const permResults = perms.map(([a, b, c]) =>
      runOccultMerge([occItems[a]!, occItems[b]!, occItems[c]!]),
    );
    for (let i = 1; i < permResults.length; i++) {
      assert.deepEqual(
        permResults[i],
        permResults[0],
        `occult 3-way near-equal (gap=${epsGap}) permutation #${i} diverged: ${JSON.stringify(permResults[i])} !== ${JSON.stringify(permResults[0])}`,
      );
    }
    permWinner = String(permResults[0]![2]);
  }

  // 7d. Occult single-anchor additive weighted metadata aggregation: [chalice:4, mirror:3, mirror:3] === [chalice:4, mirror:6] -> mirror
  const pairChalice = makeOccultLocusData("altar", {
    scope: "pair",
    targetEntityId: "chalice",
    fromEntity: "altar",
  });
  const pairMirror = makeOccultLocusData("altar", {
    scope: "pair",
    targetEntityId: "mirror",
    fromEntity: "altar",
  });
  const occSplit = runOccultMerge([
    { loc: pairChalice, weight: 4 },
    { loc: pairMirror, weight: 3 },
    { loc: pairMirror, weight: 3 },
  ]);
  const occCombined = runOccultMerge([
    { loc: pairChalice, weight: 4 },
    { loc: pairMirror, weight: 6 },
  ]);
  assert.deepEqual(occSplit, occCombined, "split additive metadata weights must match combined weight");
  assert.equal(occSplit[0], "pair");
  assert.equal(occSplit[2], "mirror", `expected aggregated winner 'mirror', got ${JSON.stringify(occSplit)}`);

  return `social EDGE order-invariant + target='${socSharedTarget.toId}' preserved; occult 12/12 near-equal perms identical (tie-band winner='${permWinner}') + additive metadata winner='${occSplit[2]}'`;
}

/* ========================================================================= */
/* 8. Unknown/Prototype Concept & Prototype Measure Rejection (3 Factories)  */
/* ========================================================================= */

function testUnknownAndPrototypeConceptRejection(
  ctx: Context,
  registry: CompiledLexiconRegistry,
): string {
  const badConceptNames = [
    "unknown_x",
    "constructor",
    "toString",
    "valueOf",
    "hasOwnProperty",
    "__proto__",
  ] as const;
  const badMeasureNames = [
    "constructor",
    "toString",
    "valueOf",
    "hasOwnProperty",
    "__proto__",
  ] as const;
  const factories: ReadonlyArray<{
    readonly label: string;
    readonly base: CompiledLexicon;
    readonly build: (lex: CompiledLexicon) => Adapter<never>;
  }> = [
    {
      label: "spatial",
      base: registry.alchemy,
      build: (lex) => createSpatialAdapter(ctx, lex) as unknown as Adapter<never>,
    },
    {
      label: "social",
      base: registry.social,
      build: (lex) => createSocialAdapter(ctx, lex) as unknown as Adapter<never>,
    },
    {
      label: "occult",
      base: registry.occult,
      build: (lex) => createOccultAdapter(ctx, lex) as unknown as Adapter<never>,
    },
  ];

  let conceptRejections = 0;
  let measureRejections = 0;
  for (const factory of factories) {
    for (const badName of badConceptNames) {
      using lb = new LexiconBuilder(ctx);
      lb.import(factory.base.lexicon);
      const badId = lb.addConcept({ name: badName });
      using extendedNative = lb.build();

      const concepts: Record<string, number> = { ...factory.base.concepts };
      Object.defineProperty(concepts, badName, {
        value: badId,
        enumerable: true,
        configurable: true,
        writable: true,
      });
      const conceptNames = new Map(factory.base.conceptNames);
      conceptNames.set(badId, badName);

      const extendedCompiled: CompiledLexicon = {
        ...factory.base,
        lexicon: extendedNative,
        concepts,
        conceptNames,
      };

      assert.throws(
        () => {
          using _adp = factory.build(extendedCompiled);
        },
        Error,
        `${factory.label} adapter factory must reject concept "${badName}"`,
      );
      conceptRejections++;
    }

    for (const badMeasure of badMeasureNames) {
      using lb = new LexiconBuilder(ctx);
      lb.import(factory.base.lexicon);
      const badMeasureId = lb.addMeasure(badMeasure);
      using extendedNative = lb.build();

      const measures: Record<string, MeasureId> = { ...factory.base.measures };
      Object.defineProperty(measures, badMeasure, {
        value: badMeasureId,
        enumerable: true,
        configurable: true,
        writable: true,
      });
      const measureNames = new Map(factory.base.measureNames);
      measureNames.set(badMeasureId, badMeasure);

      const extendedCompiled: CompiledLexicon = {
        ...factory.base,
        lexicon: extendedNative,
        measures,
        measureNames,
      };

      assert.throws(
        () => {
          using _adp = factory.build(extendedCompiled);
        },
        Error,
        `${factory.label} adapter factory must reject prototype-key measure "${badMeasure}"`,
      );
      measureRejections++;
    }
  }

  return `${conceptRejections}/${factories.length * badConceptNames.length} concepts + ${measureRejections}/${factories.length * badMeasureNames.length} prototype-key measures rejected across spatial, social, and occult factories`;
}

/* ========================================================================= */
/* 9. Partial Strict Adapter Agreement (inspect / session / trace)           */
/* ========================================================================= */

function testPartialAdapterThreeWayAgreement(
  ctx: Context,
  registry: CompiledLexiconRegistry,
): string {
  const strictUnhandledCodes = new Set<ValidationErrorCode>([
    ValidationErrorCode.UNHANDLED_IN_MEASURE,
    ValidationErrorCode.UNHANDLED_OUT_CONCEPT,
    ValidationErrorCode.UNHANDLED_OUT_NONE,
  ]);

  using fullSocialAdapter = createSocialAdapter(ctx, registry.social);
  using fullOccultAdapter = createOccultAdapter(ctx, registry.occult);
  using physSpatialAdapter = createSpatialAdapter(ctx, registry.physical);

  // Part A: physical-only spatial adapter rejecting alchemy oil/transmute graph
  const oilDoc = directGraph(
    ALCHEMY_LEXICON_ID,
    [
      makeEntryNode("in", "oil"),
      makeConceptNode("tx", "transmute", undefined, "oil"),
    ],
    [makeChannel("in", "tx", { weight: 1 })],
    "test:partial-spatial-oil",
  );

  const inspA = inspectGraphForWorld(registry, "rpg", oilDoc, { adapter: physSpatialAdapter });
  assert.equal(inspA.ok, true);
  assert.equal(inspA.compatible, false);
  assert.ok(
    inspA.adapterValidationError !== null &&
      inspA.adapterValidationError !== undefined &&
      strictUnhandledCodes.has(inspA.adapterValidationError.code as ValidationErrorCode),
    `inspectGraphForWorld must report UNHANDLED_* for oil on physical spatial adapter, got ${JSON.stringify(inspA.adapterValidationError)}`,
  );

  const smA = new SessionManager(ctx, registry, {
    spatialAdapter: physSpatialAdapter,
    socialAdapter: fullSocialAdapter,
    occultAdapter: fullOccultAdapter,
  });
  try {
    const sess = smA.create("rpg");
    const castA = sess.cast(oilDoc);
    assert.equal(castA.ok, false);
    assert.ok(
      castA.validationError !== null &&
        castA.validationError !== undefined &&
        strictUnhandledCodes.has(castA.validationError.code as ValidationErrorCode),
      `LiveSession.cast must return UNHANDLED_* for oil on physical spatial adapter, got ${JSON.stringify(castA)}`,
    );
  } finally {
    smA.disposeAll();
  }

  const trA = recordTrace(ctx, registry, "rpg", oilDoc, {
    spatialAdapter: physSpatialAdapter,
    socialAdapter: fullSocialAdapter,
    occultAdapter: fullOccultAdapter,
  });
  const sumA = toTraceSummary(trA);
  assert.equal(trA.compatible, false);
  assert.equal(sumA.compatible, false);
  assert.equal(trA.result.done, false);
  assert.ok(
    trA.result.validationError !== null &&
      trA.result.validationError !== undefined &&
      strictUnhandledCodes.has(trA.result.validationError.code as ValidationErrorCode),
    `recordTrace must report UNHANDLED_* for oil on physical spatial adapter, got ${JSON.stringify(trA.result)}`,
  );

  // Part B: partial strict social adapter missing `propagate` rejecting fixture:social-rumor-debate
  using partialAb = new AdapterBuilder<SocialSession>(ctx);
  partialAb
    .setStrictFlags(AdapterStrictFlags.DEFAULT)
    .setInHandler(LOCUS_TAG_ANY, requireMeasure(registry.social, "attention"), {
      step: (_w, _info, inCtx) => inCtx.close(),
    })
    .setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, CONCEPT_ID_NONE, {
      pulse: () => {},
      stream: () => {},
    });
  using partialSocialAdapter = partialAb.build();

  const socDoc = PRESET_BY_ID.get("fixture:social-rumor-debate")!.graph();
  const inspB = inspectGraphForWorld(registry, "social", socDoc, { adapter: partialSocialAdapter });
  assert.equal(inspB.ok, true);
  assert.equal(inspB.compatible, false);
  assert.equal(inspB.adapterValidationError?.code, ValidationErrorCode.UNHANDLED_OUT_CONCEPT);

  using fullSpatialAdapter = createSpatialAdapter(ctx, registry.alchemy);
  const smB = new SessionManager(ctx, registry, {
    spatialAdapter: fullSpatialAdapter,
    socialAdapter: partialSocialAdapter,
    occultAdapter: fullOccultAdapter,
  });
  try {
    const sess = smB.create("social");
    const castB = sess.cast(socDoc);
    assert.equal(castB.ok, false);
    assert.equal(castB.validationError?.code, ValidationErrorCode.UNHANDLED_OUT_CONCEPT);
  } finally {
    smB.disposeAll();
  }

  const trB = recordTrace(ctx, registry, "social", socDoc, {
    spatialAdapter: fullSpatialAdapter,
    socialAdapter: partialSocialAdapter,
    occultAdapter: fullOccultAdapter,
  });
  const sumB = toTraceSummary(trB);
  assert.equal(trB.compatible, false);
  assert.equal(sumB.compatible, false);
  assert.equal(trB.result.done, false);
  assert.equal(trB.result.validationError?.code, ValidationErrorCode.UNHANDLED_OUT_CONCEPT);

  // Part C: 0-entry reusable subgraph retains compatible: true across inspect & trace
  const zeroEntryDoc = directGraph(
    SOCIAL_LEXICON_ID,
    [makeConceptNode("solo_expr", "express", undefined, "rumor")],
    [],
    "test:reusable-zero-entry",
  );
  const inspZero = inspectGraphForWorld(registry, "social", zeroEntryDoc, {
    adapter: fullSocialAdapter,
  });
  assert.equal(inspZero.ok, true);
  assert.equal(inspZero.compatible, true);
  assert.equal(inspZero.adapterValidationError, null);

  const trZero = recordTrace(ctx, registry, "social", zeroEntryDoc, {
    socialAdapter: fullSocialAdapter,
  });
  const sumZero = toTraceSummary(trZero);
  assert.equal(trZero.compatible, true);
  assert.equal(sumZero.compatible, true);
  assert.equal(trZero.result.done, false);
  assert.equal(trZero.result.validationError?.code, ValidationErrorCode.EMPTY_GRAPH);

  return `inspect/session/trace agreed on partial spatial (${inspA.adapterValidationError.name}) + partial social (${inspB.adapterValidationError.name}) and kept compatible=true on 0-entry reusable graph`;
}

/* ========================================================================= */
/* 10. Zero-Measure Spatial Core Adapter Safety                              */
/* ========================================================================= */

function testSpatialCoreZeroMeasureAdapter(
  ctx: Context,
  registry: CompiledLexiconRegistry,
): string {
  assert.equal(registry.core.measureNames.size, 0, "ogmr.core.v1 must have 0 measures");
  using coreSpatialAdapter = createSpatialAdapter(ctx, registry.core);

  const fireboltDoc = PRESET_BY_ID.get("fixture:firebolt")!.graph();
  using gPhys = compileGraphDoc(registry.physical.lexicon, fireboltDoc);

  const verr = coreSpatialAdapter.validateGraph(gPhys);
  assert.ok(verr !== null, "zero-measure core spatial adapter must reject executable physical graph");
  assert.equal(verr.code, ValidationErrorCode.UNHANDLED_IN_MEASURE);

  assert.throws(
    () => {
      using _exec = new Execution(gPhys, coreSpatialAdapter);
    },
    (err: unknown) =>
      err instanceof OgmrError &&
      err.status === Status.VALIDATION_FAILED &&
      err.validationError?.code === ValidationErrorCode.UNHANDLED_IN_MEASURE,
  );

  return `createSpatialAdapter(ctx, registry.core) built cleanly (0 measures) and rejected fixture:firebolt via validateGraph/Execution (UNHANDLED_IN_MEASURE)`;
}

/* ========================================================================= */
/* Main Entrypoint                                                           */
/* ========================================================================= */

function main(): void {
  using ctx = new Context({ maxActivationsPerStep: 50_000 });
  const registry = buildLexiconRegistry(ctx);
  try {
    const checks: ReadonlyArray<{ readonly id: string; readonly run: () => string }> = [
      {
        id: "S1-strict-validateGraph-matrix",
        run: () => testStrictValidateGraphMatrix(ctx, registry.social),
      },
      {
        id: "S2-live-social-specialized-parity",
        run: () => testSocialWorldSpecializedParity(ctx, registry.social),
      },
      {
        id: "S3-live-rpg-mergeLociForLocus",
        run: () => testRpgSpatialMergeForLocus(ctx, registry.physical),
      },
      {
        id: "S4-live-social-unhandled-locus-policies",
        run: () => testUnhandledLocusPoliciesOnSocialWorld(ctx, registry.social),
      },
      {
        id: "S5-production-locus-classifiers",
        run: () => testProductionLocusClassifiers(),
      },
      {
        id: "S6-pinned-social-mobilize-refill",
        run: () => testPinnedSocialMobilizeRefill(ctx, registry.social),
      },
      {
        id: "S7-production-merge-symmetry-and-metadata",
        run: () => testProductionMergeSymmetryAndMetadata(ctx, registry.social, registry.occult),
      },
      {
        id: "S8-unknown-and-prototype-concept-rejection",
        run: () => testUnknownAndPrototypeConceptRejection(ctx, registry),
      },
      {
        id: "S9-partial-adapter-inspect-session-trace-agreement",
        run: () => testPartialAdapterThreeWayAgreement(ctx, registry),
      },
      {
        id: "S10-spatial-core-zero-measure-adapter",
        run: () => testSpatialCoreZeroMeasureAdapter(ctx, registry),
      },
    ];

    console.log(
      `=== OGMR v${VERSION.major}.${VERSION.minor}.${VERSION.patch} Live-World Adapter Specialization Audit ===`,
    );
    for (const check of checks) {
      const detail = check.run();
      console.log(`  PASS ${check.id}: ${detail}`);
    }
    console.log(
      `PASS specialization audit: ${checks.length}/${checks.length} checks passed`,
    );
  } finally {
    registry.dispose();
  }
}

main();
