import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";

import {
  AdapterBuilder,
  CloseReason,
  CONCEPT_ID_NONE,
  Context,
  decodeJsonLocus,
  DiagnosticCode,
  encodeJsonLocus,
  Execution,
  ExecutionState,
  ExitKind,
  FlowKind,
  GraphBuilder,
  JsonErrorCode,
  LexiconBuilder,
  MEASURE_ID_NONE,
  OgmrError,
  PatternBuilder,
  Status,
  StepMode,
  VERSION,
} from "../src/index.ts";
import type {
  ChannelOpenContext,
  DiagnosticInfo,
  InChannelCloseInfo,
  InChannelContext,
  InChannelOpenInfo,
  InChannelStepInfo,
  Lexicon,
  LocusSink,
  OutChannelCloseInfo,
  OutChannelContext,
  OutChannelOpenInfo,
  OutChannelPulseInfo,
  OutChannelStreamInfo,
} from "../src/index.ts";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "../../..");

function approxEqual(actual: number, expected: number, eps = 1e-9): void {
  if (!Number.isFinite(expected)) {
    assert.equal(actual, expected);
    return;
  }
  assert.ok(
    Math.abs(actual - expected) <= eps,
    `expected ${actual} to be within ${eps} of ${expected}`,
  );
}

/* ========================================================================= */
/* 1. Version, Context Lifecycle, AddRef/Release & Symbol.dispose            */
/* ========================================================================= */

describe("OGMR Node-API Binding: Version & Context", () => {
  it("exposes VERSION 1.0.0 matching OGMR_VERSION", () => {
    assert.equal(VERSION.major, 1);
    assert.equal(VERSION.minor, 0);
    assert.equal(VERSION.patch, 0);
    assert.equal(VERSION.packed, (1 << 22) | (0 << 12) | 0);
  });

  it("supports Context creation, addRef/release, idempotent release, and using dispose", () => {
    const ctx = new Context({ maxActivationsPerStep: 2048, quantumEpsilon: 1e-10 });
    ctx.addRef();
    ctx.release(); // 2 -> 1: still alive

    // Still usable while owned refcount > 0
    using lb = new LexiconBuilder(ctx);
    const m = lb.addMeasure("mana");
    assert.ok(m > MEASURE_ID_NONE);

    ctx.release(); // 1 -> 0: released
    ctx.release(); // idempotent no-op

    assert.throws(
      () => new LexiconBuilder(ctx),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );

    // Invalid ContextDesc rejected by Core
    assert.throws(
      () => new Context({ quantumEpsilon: -1 }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );

    // Automatic disposal via `using`
    {
      using scopedCtx = new Context();
      using scopedLb = new LexiconBuilder(scopedCtx);
      assert.equal(scopedLb.addMeasure("aether"), 1);
    }
  });
});

/* ========================================================================= */
/* 2. LexiconBuilder, Lexicon Queries, Import, Clear & DumpJson Round-Trip   */
/* ========================================================================= */

describe("OGMR Node-API Binding: Lexicon Authoring & Queries", () => {
  it("supports allowedMeasures, named params, clear, diamond import, all queries, and dumpJson round-trip", () => {
    using ctx = new Context();

    // Base lexicon
    using lb = new LexiconBuilder(ctx);
    const manaId = lb.addMeasure("mana");
    const fireId = lb.addMeasure("fire");
    const iceId = lb.addMeasure("ice");
    lb.addConversion(manaId, fireId, 0.8, 0.1);
    lb.addConversion(fireId, iceId, 0.5); // default loss = 0.0

    const burstId = lb.addConcept({
      name: "elemental_burst",
      allowedMeasures: [fireId, iceId],
      params: [
        { name: "radius", min: 0, max: 10 },
        { min: -Infinity, max: Infinity },
      ],
    });
    const freeId = lb.addConcept({ name: "open_gate" });

    using lexA = lb.build();
    lexA.addRef();
    lexA.release();

    // Verify all Lexicon read-only queries
    assert.equal(lexA.findMeasure("mana"), manaId);
    assert.equal(lexA.findMeasure("fire"), fireId);
    assert.equal(lexA.findConcept("elemental_burst"), burstId);
    assert.equal(lexA.findConcept("open_gate"), freeId);

    assert.throws(
      () => lexA.findMeasure("unknown"),
      (err: unknown) => err instanceof OgmrError && err.status === Status.NOT_FOUND,
    );
    assert.throws(
      () => lexA.findConcept("unknown"),
      (err: unknown) => err instanceof OgmrError && err.status === Status.NOT_FOUND,
    );

    assert.equal(lexA.getMeasureCount(), 3);
    assert.deepEqual(lexA.getMeasureAt(0), { id: manaId, name: "mana" });
    assert.deepEqual(lexA.getMeasureInfo(iceId), { id: iceId, name: "ice" });

    assert.equal(lexA.getConceptCount(), 2);
    const cInfoAt = lexA.getConceptAt(0);
    assert.deepEqual(cInfoAt, {
      id: burstId,
      name: "elemental_burst",
      allowedMeasures: [fireId, iceId],
      params: [
        { name: "radius", min: 0, max: 10 },
        { name: "", min: -Infinity, max: Infinity },
      ],
    });
    assert.deepEqual(lexA.getConceptInfo(freeId), {
      id: freeId,
      name: "open_gate",
      allowedMeasures: [],
      params: [],
    });

    assert.equal(lexA.getConversionCount(), 2);
    assert.deepEqual(lexA.getConversionAt(0), {
      fromMeasureId: manaId,
      toMeasureId: fireId,
      rate: 0.8,
      loss: 0.1,
    });
    assert.deepEqual(lexA.getConversionAt(1), {
      fromMeasureId: fireId,
      toMeasureId: iceId,
      rate: 0.5,
      loss: 0.0,
    });

    const route = lexA.getConversionRoute(manaId, iceId);
    assert.equal(route.reachable, true);
    assert.equal(route.hops, 2);
    approxEqual(route.rate, 0.4);
    approxEqual(route.retention, 0.9);

    const noRoute = lexA.getConversionRoute(iceId, manaId);
    assert.equal(noRoute.reachable, false);

    // Clear builder, diamond import lexA twice (idempotent), add new measure
    lb.clear();
    lb.import(lexA);
    lb.import(lexA);
    const sparkId = lb.addMeasure("spark");
    assert.ok(sparkId > iceId);
    using lexMerged = lb.build();
    assert.equal(lexMerged.getMeasureCount(), 4);
    assert.equal(lexMerged.findMeasure("mana"), manaId);

    // Lossless dumpJson -> loadJson round-trip
    const dumped = lexA.dumpJson();
    using lbRoundTrip = new LexiconBuilder(ctx);
    lbRoundTrip.loadJson(dumped);
    using lexRT = lbRoundTrip.build();

    assert.equal(lexRT.getMeasureCount(), lexA.getMeasureCount());
    assert.equal(lexRT.getConceptCount(), lexA.getConceptCount());
    assert.equal(lexRT.getConversionCount(), lexA.getConversionCount());
    const rtBurst = lexRT.getConceptInfo(lexRT.findConcept("elemental_burst"));
    assert.deepEqual(rtBurst.params, cInfoAt.params);
    const rtRoute = lexRT.getConversionRoute(
      lexRT.findMeasure("mana"),
      lexRT.findMeasure("ice"),
    );
    assert.equal(rtRoute.reachable, true);
    assert.equal(rtRoute.hops, 2);
    approxEqual(rtRoute.rate, 0.4);
    approxEqual(rtRoute.retention, 0.9);
  });
});

/* ========================================================================= */
/* 3. PatternBuilder, Pattern, GraphBuilder & Graph Queries                  */
/* ========================================================================= */

describe("OGMR Node-API Binding: Pattern & Graph Authoring", () => {
  it("supports PatternBuilder/GraphBuilder clear, loadJson, external named patterns, dumpJson, and all queries", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const fire = lb.addMeasure("fire");
    const frost = lb.addMeasure("frost");
    lb.addConversion(fire, frost, 0.8, 0.1);
    const burst = lb.addConcept({
      name: "burst",
      allowedMeasures: [fire, frost],
      params: [{ name: "radius", min: 0, max: 10 }],
    });
    using lex = lb.build();

    // PatternBuilder imperative + clear + dumpJson round-trip
    using pb = new PatternBuilder(lex);
    pb.addNode({ measureId: fire });
    pb.clear();

    const n1 = pb.addNode({ measureId: fire, threshold: 0, leak: 0 });
    const n2 = pb.addNode({
      measureId: frost,
      conceptId: burst,
      threshold: 2.5,
      leak: 0.25,
      params: new Float64Array([4.5]),
    });
    pb.addChannel({
      fromNodeId: n1,
      toNodeId: n2,
      exitKind: ExitKind.NONE,
      weight: 1.0,
      bandwidth: 20,
    });

    using pat = pb.build();
    pat.addRef();
    pat.release();

    assert.equal(pat.getNodeCount(), 2);
    assert.deepEqual(pat.getNodeAt(0), {
      id: 1,
      measureId: fire,
      conceptId: CONCEPT_ID_NONE,
      threshold: 0,
      leak: 0,
      params: [],
    });
    assert.deepEqual(pat.getNodeInfo(2), {
      id: 2,
      measureId: frost,
      conceptId: burst,
      threshold: 2.5,
      leak: 0.25,
      params: [4.5],
    });
    assert.equal(pat.getChannelCount(), 1);
    assert.deepEqual(pat.getChannelAt(0), {
      fromNodeId: 1,
      toNodeId: 2,
      exitKind: ExitKind.NONE,
      weight: 1.0,
      bandwidth: 20,
    });

    // Pattern dumpJson -> loadJson round-trip
    const patJson = pat.dumpJson();
    using pb2 = new PatternBuilder(lex);
    pb2.loadJson(patJson);
    using pat2 = pb2.build();
    assert.equal(pat2.getNodeCount(), 2);
    assert.deepEqual(pat2.getNodeInfo(2), pat.getNodeInfo(2));
    assert.deepEqual(pat2.getChannelAt(0), pat.getChannelAt(0));

    // Direct buildGraph
    using directGraph = pb.buildGraph();
    directGraph.addRef();
    directGraph.release();
    assert.equal(directGraph.getEntryCount(), 1);
    assert.deepEqual(directGraph.getEntryAt(0), {
      measureId: fire,
      topologyBandwidth: 20,
    });

    // GraphBuilder imperative + clear + loadJson with external named Pattern
    using pbSrc = new PatternBuilder(lex);
    pbSrc.addNode({ measureId: fire });
    using patSrc = pbSrc.build();

    using pbSink = new PatternBuilder(lex);
    pbSink.addNode({ measureId: frost, conceptId: burst, params: [3] });
    using patSink = pbSink.build();

    using gb = new GraphBuilder(lex);
    const i1 = gb.addInstance(patSrc);
    const i2 = gb.addInstance(patSink);
    gb.addChannel({
      fromInstanceId: i1,
      fromNodeId: 1,
      exitKind: ExitKind.NONE,
      toInstanceId: i2,
      toNodeId: 1,
      weight: 1,
      bandwidth: 15,
    });
    using gImperative = gb.build();
    assert.equal(gImperative.getEntryCount(), 1);
    assert.deepEqual(gImperative.getEntryAt(0), {
      measureId: fire,
      topologyBandwidth: 15,
    });

    gb.clear();
    const graphJson = JSON.stringify({
      format: "ogmr-graph/1.0.0",
      lexicon: "test.lex",
      instances: [
        { pattern: "ext.src", name: "emitter" },
        { pattern: "ext.sink", name: "actuator" },
      ],
      channels: [
        {
          fromInstance: "emitter",
          fromNode: 1,
          toInstance: "actuator",
          toNode: 1,
          weight: 1,
          bandwidth: 12,
        },
      ],
    });
    gb.loadJson(graphJson, [
      { name: "ext.src", pattern: patSrc },
      { name: "ext.sink", pattern: patSink },
    ]);
    using gJson = gb.build();
    assert.equal(gJson.getEntryCount(), 1);
    assert.deepEqual(gJson.getEntryAt(0), {
      measureId: fire,
      topologyBandwidth: 12,
    });
  });

  it("lowers internal channel bandwidth 0 to +Infinity and rejects negative bandwidth on PatternBuilder and GraphBuilder", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [mana] });
    using lex = lb.build();

    // PatternBuilder: bandwidth 0 -> +Infinity; negative / NaN -> INVALID_ARGUMENT
    using pb = new PatternBuilder(lex);
    const n1 = pb.addNode({ measureId: mana });
    const n2 = pb.addNode({ conceptId: sink });
    pb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: 0 });
    using pat = pb.build();
    assert.equal(pat.getChannelAt(0).bandwidth, Infinity);

    using directGraph = pb.buildGraph();
    assert.equal(directGraph.getEntryAt(0).topologyBandwidth, Infinity);

    assert.throws(
      () => pb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: -1 }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );
    assert.throws(
      () => pb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: Number.NaN }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );

    // GraphBuilder: bandwidth 0 -> +Infinity; negative -> INVALID_ARGUMENT
    using pbA = new PatternBuilder(lex);
    pbA.addNode({ measureId: mana });
    using patA = pbA.build();

    using pbB = new PatternBuilder(lex);
    pbB.addNode({ conceptId: sink });
    using patB = pbB.build();

    using gb = new GraphBuilder(lex);
    const i1 = gb.addInstance(patA);
    const i2 = gb.addInstance(patB);
    gb.addChannel({
      fromInstanceId: i1,
      fromNodeId: 1,
      toInstanceId: i2,
      toNodeId: 1,
      weight: 1,
      bandwidth: 0,
    });
    using composedGraph = gb.build();
    assert.equal(composedGraph.getEntryAt(0).topologyBandwidth, Infinity);

    assert.throws(
      () =>
        gb.addChannel({
          fromInstanceId: i1,
          fromNodeId: 1,
          toInstanceId: i2,
          toNodeId: 1,
          weight: 1,
          bandwidth: -0.5,
        }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );
  });
});

/* ========================================================================= */
/* 4. Stateless Adapter, Split Callbacks, Scoped Contexts & Safety           */
/* ========================================================================= */

describe("OGMR Node-API Binding: Execution, Adapter, Scoped Contexts & Safety", () => {
  interface SimWorld {
    readonly name: string;
    supplyLeft: number;
    inOpens: InChannelOpenInfo[];
    inSteps: InChannelStepInfo[];
    inCloses: InChannelCloseInfo[];
    outOpens: OutChannelOpenInfo[];
    outPulses: OutChannelPulseInfo[];
    outStreams: OutChannelStreamInfo[];
    outCloses: OutChannelCloseInfo[];
    diagnostics: DiagnosticInfo[];
    outNoneStreamNullCtx: boolean;
    capturedInChannelOpenCtx: ChannelOpenContext | null;
    capturedOutChannelOpenCtx: ChannelOpenContext | null;
    capturedInChannelCtx: InChannelContext | null;
    capturedOutChannelStreamCtx: OutChannelContext | null;
    throwInStep: Error | null;
    reentrantExec: Execution<SimWorld> | null;
    reentrantStatus: Status | null;
  }

  function makeWorld(name: string, supplyLeft = 10): SimWorld {
    return {
      name,
      supplyLeft,
      inOpens: [],
      inSteps: [],
      inCloses: [],
      outOpens: [],
      outPulses: [],
      outStreams: [],
      outCloses: [],
      diagnostics: [],
      outNoneStreamNullCtx: false,
      capturedInChannelOpenCtx: null,
      capturedOutChannelOpenCtx: null,
      capturedInChannelCtx: null,
      capturedOutChannelStreamCtx: null,
      throwInStep: null,
      reentrantExec: null,
      reentrantStatus: null,
    };
  }

  it("shares one stateless 9-callback Adapter across worlds, supports dynamic world swap, x_in _|_ x_out isolation, step(0), cancel, reentrancy, and exception safety", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const beam = lb.addConcept({ name: "beam", allowedMeasures: [mana] });
    const hitFx = lb.addConcept({ name: "hit_fx", allowedMeasures: [mana] });
    const flowFx = lb.addConcept({ name: "flow_fx", allowedMeasures: [mana] });
    using lex = lb.build();

    // Graph:
    //   n1 (IN mana) --(B=10)--> n2 (OUT beam)
    //     n2 --FLOW(w=0.4)--> n3 (OUT flow_fx)
    //     n2 --MATCH(w=1.0)--> n4 (OUT hit_fx)
    //     (remaining unconsumed residual -> continuous OUT(NONE) spill)
    using pb = new PatternBuilder(lex);
    const n1 = pb.addNode({ measureId: mana });
    const n2 = pb.addNode({ conceptId: beam }); // auto-inherits mana
    const n3 = pb.addNode({ conceptId: flowFx });
    const n4 = pb.addNode({ conceptId: hitFx });
    pb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: 10 });
    pb.addChannel({ fromNodeId: n2, toNodeId: n3, exitKind: ExitKind.FLOW, weight: 0.4, bandwidth: 10 });
    pb.addChannel({ fromNodeId: n2, toNodeId: n4, exitKind: ExitKind.MATCH, weight: 1.0, bandwidth: Infinity });
    using graph = pb.buildGraph();

    // AdapterBuilder: missing required callbacks must fail build() with VALIDATION_FAILED
    using ab = new AdapterBuilder<SimWorld>(ctx);
    assert.throws(
      () => ab.build(),
      (err: unknown) => err instanceof OgmrError && err.status === Status.VALIDATION_FAILED,
    );

    ab.setInChannelOpen((world, info, channelOpenCtx) => {
      world.inOpens.push(info);
      world.capturedInChannelOpenCtx = channelOpenCtx;
    })
      .setInChannelStep((world, info, inChannelCtx) => {
        world.inSteps.push(info);
        world.capturedInChannelCtx = inChannelCtx;

        if (world.reentrantExec) {
          const target = world.reentrantExec;
          world.reentrantExec = null;
          try {
            target.step(0.1, world);
          } catch (e) {
            if (e instanceof OgmrError) {
              world.reentrantStatus = e.status;
            }
          }
        }

        if (world.throwInStep) {
          const err = world.throwInStep;
          world.throwInStep = null;
          throw err;
        }

        if (info.dTau > 0 && world.supplyLeft > 0) {
          const amt = Math.min(world.supplyLeft, 5);
          world.supplyLeft -= amt;
          inChannelCtx.supply(amt);
        } else if (world.supplyLeft <= 0 && info.dTau > 0) {
          inChannelCtx.close();
        }
      })
      .setInChannelClose((world, info) => {
        world.inCloses.push(info);
      })
      .setOutChannelOpen((world, info, channelOpenCtx) => {
        assert.notEqual(info.conceptId, CONCEPT_ID_NONE, "outChannelOpen must never be called for OUT(NONE)");
        world.outOpens.push(info);
        if (info.conceptId === beam) {
          assert.equal(info.flowKind, FlowKind.CONTINUOUS);
          channelOpenCtx.setOutLocus(encodeJsonLocus({ fiber: "beam-out-open", world: world.name }));
          world.capturedOutChannelOpenCtx = channelOpenCtx;
        }
      })
      .setOutChannelPulse((world, info, outChannelCtx) => {
        world.outPulses.push(info);
        if (info.conceptId === CONCEPT_ID_NONE) {
          assert.equal(outChannelCtx, null);
          return;
        }
        assert.notEqual(outChannelCtx, null);
        outChannelCtx!.consume(info.budget);
      })
      .setOutChannelStream((world, info, outChannelCtx) => {
        world.outStreams.push(info);
        if (info.conceptId === CONCEPT_ID_NONE) {
          assert.equal(outChannelCtx, null, "continuous OUT(NONE) must pass null OutChannelContext");
          world.outNoneStreamNullCtx = true;
          return;
        }
        assert.notEqual(outChannelCtx, null);
        world.capturedOutChannelStreamCtx = outChannelCtx;

        if (info.conceptId === beam) {
          // Verify x_in _|_ x_out isolation
          const inLoc = decodeJsonLocus<{ tag: string }>(info.inLocus);
          assert.equal(inLoc?.tag, "initial-cast");
          const outLoc = decodeJsonLocus<{ fiber: string }>(info.outLocus);
          assert.ok(
            outLoc?.fiber === "beam-out-open" || outLoc?.fiber === "beam-out-step",
          );

          outChannelCtx!.setOutLocus(encodeJsonLocus({ fiber: "beam-out-step", world: world.name }));
          if (info.budget > 0) {
            // Consume 20% of budget, send 50% of unconsumed residual to MATCH, leaving 50% to OUT(NONE) REST spill
            outChannelCtx!.consume(0.2 * info.budget);
            outChannelCtx!.addMatch(encodeJsonLocus({ hit: "target-1" }), 0.5);
          }
        } else if (info.conceptId === flowFx || info.conceptId === hitFx) {
          outChannelCtx!.consume(info.budget);
        }
      })
      .setOutChannelClose((world, info) => {
        assert.notEqual(info.conceptId, CONCEPT_ID_NONE, "outChannelClose must never be called for OUT(NONE)");
        world.outCloses.push(info);
      })
      .setDiagnostic((world, diag) => {
        world.diagnostics.push(diag);
      });

    using adapter = ab.build();
    adapter.addRef();
    adapter.release();

    // Clear builder after build() must NOT affect already-built Adapter
    ab.clear();

    // --- Test A: Shared Adapter across TWO independent Worlds + dynamic world swap ---
    const worldA = makeWorld("WorldA", 10);
    const worldB = makeWorld("WorldB", 10);
    const worldSwapped = makeWorld("WorldSwapped", 5);

    const initLocus = encodeJsonLocus({ tag: "initial-cast" });
    using execA = new Execution(graph, adapter, {
      initialLocus: initLocus,
      sourceTag: 42n,
      stepMode: StepMode.FIXED,
    });
    using execB = new Execution(graph, adapter, {
      initialLocus: initLocus,
      sourceTag: 99,
      stepMode: StepMode.EXACT_SUBSTEP,
    });

    assert.equal(execA.getState(), ExecutionState.ACTIVE);
    assert.equal(execB.getState(), ExecutionState.ACTIVE);

    // Release adapter early while executions still run (Execution retains callbacks!)
    adapter.release();

    // Step 1 on both independent worlds
    execA.step(0.5, worldA);
    execB.step(0.5, worldB);

    assert.ok(worldA.inOpens.some((o) => o.sourceTag === 42n));
    assert.ok(worldB.inOpens.some((o) => o.sourceTag === 99n));
    assert.equal(worldA.outNoneStreamNullCtx, true);

    // Verify flow_fx received beam's outLocus and hit_fx received addMatch's hitLocus!
    const flowOpen = worldA.outOpens.find((o) => o.conceptId === flowFx);
    assert.ok(flowOpen);
    assert.deepEqual(decodeJsonLocus(flowOpen.inLocus), {
      fiber: "beam-out-step",
      world: "WorldA",
    });

    const hitOpen = worldA.outOpens.find((o) => o.conceptId === hitFx);
    assert.ok(hitOpen);
    assert.deepEqual(decodeJsonLocus(hitOpen.inLocus), { hit: "target-1" });

    // Verify expired scoped tokens throw OgmrError(INVALID_STATE) with zero UAF
    assert.ok(worldA.capturedInChannelOpenCtx);
    assert.throws(
      () => worldA.capturedInChannelOpenCtx!.setBandwidth(5),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_STATE,
    );
    assert.ok(worldA.capturedOutChannelOpenCtx);
    assert.throws(
      () => worldA.capturedOutChannelOpenCtx!.setOutLocus(new Uint8Array([1, 2])),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_STATE,
    );
    assert.ok(worldA.capturedInChannelCtx);
    assert.throws(
      () => worldA.capturedInChannelCtx!.supply(1),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_STATE,
    );
    assert.ok(worldA.capturedOutChannelStreamCtx);
    assert.throws(
      () => worldA.capturedOutChannelStreamCtx!.consume(1),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_STATE,
    );
    assert.throws(
      () => worldA.capturedOutChannelStreamCtx!.addMatch(new Uint8Array([1]), 0.5),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_STATE,
    );
    assert.throws(
      () => worldA.capturedOutChannelStreamCtx!.setOutLocus(new Uint8Array([1])),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_STATE,
    );
    assert.throws(
      () => worldA.capturedOutChannelStreamCtx!.close(),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_STATE,
    );

    // step(0.0) continuous preservation: continuous channels remain open on dTau == 0
    const closesBeforeZero = worldA.inCloses.length + worldA.outCloses.length;
    execA.step(0.0, worldA);
    assert.equal(execA.getState(), ExecutionState.ACTIVE);
    assert.equal(worldA.inCloses.length + worldA.outCloses.length, closesBeforeZero);

    // Reentrancy guard inside inChannelStep
    worldA.reentrantExec = execA;
    execA.step(0.5, worldA);
    assert.equal(worldA.reentrantStatus, Status.REENTRANT_CALL);

    // Dynamic world replacement on the SAME Execution!
    execA.step(0.5, worldSwapped);
    assert.ok(worldSwapped.inSteps.length > 0);
    // Cancel execA with worldSwapped
    execA.cancel(worldSwapped);
    assert.equal(execA.getState(), ExecutionState.CANCELLED);
    assert.ok(
      worldSwapped.inCloses.some((c) => c.reason === CloseReason.CANCELLED) ||
        worldSwapped.outCloses.some((c) => c.reason === CloseReason.CANCELLED),
    );

    // Exception safety across C callback on execB
    const customErr = new Error("world callback exploded");
    worldB.throwInStep = customErr;
    assert.throws(
      () => execB.step(0.5, worldB),
      (err: unknown) => err === customErr,
    );
    // Execution remains valid & cancellable after exception unwind
    execB.cancel(worldB);
    assert.equal(execB.getState(), ExecutionState.CANCELLED);
  });

  it("supports FlowKind.PULSE vs FlowKind.CONTINUOUS, outChannelPulse close no-op vs outChannelStream close unsealing, and OUT(NONE) null context", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const fire = lb.addMeasure("fire");
    const carrier = lb.addConcept({ name: "carrier", allowedMeasures: [fire] });
    const burst = lb.addConcept({ name: "burst", allowedMeasures: [fire] });
    using lex = lb.build();

    // Graph A (PULSE): IN(LIF threshold=100) -> carrier --REST--> burst
    using pbPulse = new PatternBuilder(lex);
    const pIn = pbPulse.addNode({ measureId: fire, threshold: 100 });
    const pCar = pbPulse.addNode({ conceptId: carrier });
    const pBurst = pbPulse.addNode({ conceptId: burst });
    pbPulse.addChannel({ fromNodeId: pIn, toNodeId: pCar, weight: 1 });
    pbPulse.addChannel({ fromNodeId: pCar, toNodeId: pBurst, exitKind: ExitKind.REST, weight: 0.75 });
    using graphPulse = pbPulse.buildGraph();

    // Graph B (CONTINUOUS): IN -> carrier (no LIF!) --REST(w=0.75)--> burst
    using pbCont = new PatternBuilder(lex);
    const cIn = pbCont.addNode({ measureId: fire });
    const cCar = pbCont.addNode({ conceptId: carrier });
    const cBurst = pbCont.addNode({ conceptId: burst });
    pbCont.addChannel({ fromNodeId: cIn, toNodeId: cCar, weight: 1 });
    pbCont.addChannel({ fromNodeId: cCar, toNodeId: cBurst, exitKind: ExitKind.REST, weight: 0.75 });
    using graphCont = pbCont.buildGraph();

    interface FlowWorld {
      mode: "instant-pulse" | "throttled-pulse" | "continuous";
      supplied: boolean;
      carrierFlowKinds: FlowKind[];
      pulseSawNoDTau: boolean;
      pulseCloseReasons: CloseReason[];
      streamCloseReasons: CloseReason[];
      burstPulseBudget: number;
      burstStreamBudget: number;
      discreteOutNoneBudget: number;
      continuousOutNoneBudget: number;
      outChannelOpenSawNone: boolean;
      outChannelCloseSawNone: boolean;
    }

    function makeFlowWorld(mode: FlowWorld["mode"]): FlowWorld {
      return {
        mode,
        supplied: false,
        carrierFlowKinds: [],
        pulseSawNoDTau: false,
        pulseCloseReasons: [],
        streamCloseReasons: [],
        burstPulseBudget: 0,
        burstStreamBudget: 0,
        discreteOutNoneBudget: 0,
        continuousOutNoneBudget: 0,
        outChannelOpenSawNone: false,
        outChannelCloseSawNone: false,
      };
    }

    using ab = new AdapterBuilder<FlowWorld>(ctx);
    ab.setInChannelStep((world, _info, inChannelCtx) => {
      if (!world.supplied) {
        world.supplied = true;
        inChannelCtx.supply(100);
        inChannelCtx.close();
      }
    })
      .setOutChannelOpen((world, info, channelOpenCtx) => {
        if (info.conceptId === CONCEPT_ID_NONE) world.outChannelOpenSawNone = true;
        if (info.conceptId === carrier) {
          world.carrierFlowKinds.push(info.flowKind);
          if (world.mode === "throttled-pulse") {
            channelOpenCtx.setBandwidth(10); // PULSE + finite B_eff -> dispatches to outChannelStream!
          }
        }
      })
      .setOutChannelPulse((world, info, outChannelCtx) => {
        assert.equal("dTau" in info, false, "OutChannelPulseInfo must have no dTau property");
        world.pulseSawNoDTau = true;
        if (info.conceptId === CONCEPT_ID_NONE) {
          assert.equal(outChannelCtx, null);
          world.discreteOutNoneBudget += info.budget;
          return;
        }
        assert.notEqual(outChannelCtx, null);
        if (info.conceptId === carrier) {
          // Calling close() inside outChannelPulse is a pure no-op returning OK (still closes DEPLETED!)
          outChannelCtx!.consume(20);
          outChannelCtx!.close();
        } else if (info.conceptId === burst) {
          world.burstPulseBudget += info.budget;
          outChannelCtx!.consume(info.budget);
        }
      })
      .setOutChannelStream((world, info, outChannelCtx) => {
        if (info.conceptId === CONCEPT_ID_NONE) {
          assert.equal(outChannelCtx, null);
          world.continuousOutNoneBudget += info.budget;
          return;
        }
        assert.notEqual(outChannelCtx, null);
        if (info.conceptId === carrier) {
          if (world.mode === "throttled-pulse") {
            // B_eff = 10, dTau = 1 -> budget = 10, q_after = 90; close() unseals 90 as PULSE!
            approxEqual(info.budget, 10);
            outChannelCtx!.consume(10);
            outChannelCtx!.close();
          } else {
            // Continuous mode: consume 20, leave 80 unconsumed -> routes continuously to REST
            outChannelCtx!.consume(20);
          }
        } else if (info.conceptId === burst) {
          world.burstStreamBudget += info.budget;
          outChannelCtx!.consume(info.budget);
        }
      })
      .setOutChannelClose((world, info) => {
        if (info.conceptId === CONCEPT_ID_NONE) world.outChannelCloseSawNone = true;
        if (info.conceptId === carrier) {
          if (world.mode === "instant-pulse") world.pulseCloseReasons.push(info.reason);
          else world.streamCloseReasons.push(info.reason);
        }
      });

    using adapter = ab.build();

    // 1. Instant PULSE (B_eff = +Infinity): outChannelPulse close() is no-op -> closes DEPLETED; 80 unconsumed splits 60 burst + 20 discrete OUT(NONE)
    const wInstant = makeFlowWorld("instant-pulse");
    using exInstant = new Execution(graphPulse, adapter);
    exInstant.step(1.0, wInstant);
    assert.equal(exInstant.getState(), ExecutionState.FINISHED);
    assert.deepEqual(wInstant.carrierFlowKinds, [FlowKind.PULSE]);
    assert.equal(wInstant.pulseSawNoDTau, true);
    assert.deepEqual(wInstant.pulseCloseReasons, [CloseReason.DEPLETED]);
    approxEqual(wInstant.burstPulseBudget, 60);
    approxEqual(wInstant.discreteOutNoneBudget, 20);
    assert.equal(wInstant.outChannelOpenSawNone, false);
    assert.equal(wInstant.outChannelCloseSawNone, false);

    // 2. Throttled PULSE (B_eff = 10): steps in outChannelStream, close() unseals 90 as PULSE -> closes BY_WORLD; 90 splits 67.5 burst + 22.5 discrete OUT(NONE)
    const wThrottled = makeFlowWorld("throttled-pulse");
    using exThrottled = new Execution(graphPulse, adapter);
    exThrottled.step(1.0, wThrottled);
    assert.equal(exThrottled.getState(), ExecutionState.FINISHED);
    assert.deepEqual(wThrottled.carrierFlowKinds, [FlowKind.PULSE]);
    assert.deepEqual(wThrottled.streamCloseReasons, [CloseReason.BY_WORLD]);
    approxEqual(wThrottled.burstPulseBudget, 67.5);
    approxEqual(wThrottled.discreteOutNoneBudget, 22.5);
    assert.equal(wThrottled.outChannelOpenSawNone, false);
    assert.equal(wThrottled.outChannelCloseSawNone, false);

    // 3. CONTINUOUS (no LIF): steps in outChannelStream -> 80 splits 60 continuous burst + 20 continuous OUT(NONE)
    const wCont = makeFlowWorld("continuous");
    using exCont = new Execution(graphCont, adapter);
    exCont.step(1.0, wCont);
    assert.equal(exCont.getState(), ExecutionState.FINISHED);
    assert.deepEqual(wCont.carrierFlowKinds, [FlowKind.CONTINUOUS]);
    assert.deepEqual(wCont.streamCloseReasons, [CloseReason.DEPLETED]);
    approxEqual(wCont.burstStreamBudget, 60);
    approxEqual(wCont.continuousOutNoneBudget, 20);
    assert.equal(wCont.outChannelOpenSawNone, false);
    assert.equal(wCont.outChannelCloseSawNone, false);
  });

  it("supports optional inChannelOpen/inChannelClose omitted vs provided, outChannelOpen setBandwidth (0 hold & negative clamp) and outChannelOpen close() routing to REST", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const gate = lb.addConcept({ name: "gate", allowedMeasures: [mana] });
    const restSink = lb.addConcept({ name: "rest_sink", allowedMeasures: [mana] });
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    const nIn = pb.addNode({ measureId: mana });
    const nGate = pb.addNode({ conceptId: gate });
    const nRest = pb.addNode({ conceptId: restSink });
    pb.addChannel({ fromNodeId: nIn, toNodeId: nGate, weight: 1 });
    pb.addChannel({ fromNodeId: nGate, toNodeId: nRest, exitKind: ExitKind.REST, weight: 1 });
    using graph = pb.buildGraph();

    // Part A: Optional inChannelOpen & inChannelClose OMITTED -> builds and runs with default B_eff = +Infinity
    {
      let received = 0;
      using abMin = new AdapterBuilder<undefined>(ctx);
      abMin
        .setInChannelStep((_w, info, inChannelCtx) => {
          assert.equal(info.budget, Infinity);
          inChannelCtx.supply(25);
          inChannelCtx.close();
        })
        .setOutChannelOpen(() => {})
        .setOutChannelPulse((_w, info, outChannelCtx) => {
          if (outChannelCtx) outChannelCtx.consume(info.budget);
        })
        .setOutChannelStream((_w, info, outChannelCtx) => {
          if (info.conceptId === gate && outChannelCtx) {
            received += info.budget;
            outChannelCtx.consume(info.budget);
          }
        })
        .setOutChannelClose(() => {});
      using minAdapter = abMin.build();
      using exec = new Execution(graph, minAdapter);
      exec.step(1.0);
      assert.equal(exec.getState(), ExecutionState.FINISHED);
      approxEqual(received, 25);

      // Missing each required callback fails build() with VALIDATION_FAILED
      abMin.setOutChannelPulse(null);
      assert.throws(
        () => abMin.build(),
        (err: unknown) => err instanceof OgmrError && err.status === Status.VALIDATION_FAILED,
      );
    }

    // Part B: inChannelOpen provided with close() skips inChannelStep and delivers inChannelClose(BY_WORLD)
    {
      let inChannelStepCalls = 0;
      let inChannelCloseReason: CloseReason | null = null;
      using abCloseIn = new AdapterBuilder<undefined>(ctx);
      abCloseIn
        .setInChannelOpen((_w, _info, channelOpenCtx) => {
          channelOpenCtx.close();
        })
        .setInChannelStep(() => {
          inChannelStepCalls++;
        })
        .setInChannelClose((_w, info) => {
          inChannelCloseReason = info.reason;
        })
        .setOutChannelOpen(() => {})
        .setOutChannelPulse(() => {})
        .setOutChannelStream(() => {})
        .setOutChannelClose(() => {});
      using adpCloseIn = abCloseIn.build();
      using exec = new Execution(graph, adpCloseIn);
      exec.step(1.0);
      assert.equal(exec.getState(), ExecutionState.FINISHED);
      assert.equal(inChannelStepCalls, 0);
      assert.equal(inChannelCloseReason, CloseReason.BY_WORLD);
    }

    // Part C: inChannelOpen setBandwidth caps inChannelStep budget; outChannelOpen setBandwidth(0), negative -> BANDWIDTH_CLAMPED, and outChannelOpen close() -> REST
    interface OpenModeWorld {
      mode: "hold-zero" | "negative-bw" | "close-at-open";
      tick: number;
      gateSteps: number;
      gateCloseReasons: CloseReason[];
      restFlowKinds: FlowKind[];
      restReceived: number;
      diags: DiagnosticInfo[];
    }

    using abModes = new AdapterBuilder<OpenModeWorld>(ctx);
    abModes
      .setInChannelOpen((_w, _info, channelOpenCtx) => {
        channelOpenCtx.setBandwidth(40);
      })
      .setInChannelStep((w, info, inChannelCtx) => {
        if (w.tick === 1) {
          approxEqual(info.budget, 40);
          inChannelCtx.supply(30);
          inChannelCtx.close();
        }
      })
      .setOutChannelOpen((w, info, channelOpenCtx) => {
        if (info.conceptId === gate) {
          if (w.mode === "hold-zero") {
            channelOpenCtx.setBandwidth(0);
          } else if (w.mode === "negative-bw") {
            channelOpenCtx.setBandwidth(-7); // clamps to 0 with BANDWIDTH_CLAMPED
          } else {
            channelOpenCtx.close(); // skips stepping, routes 30 to REST preserving CONTINUOUS flowKind!
          }
        } else if (info.conceptId === restSink) {
          w.restFlowKinds.push(info.flowKind);
        }
      })
      .setOutChannelPulse((w, info, outChannelCtx) => {
        if (info.conceptId === restSink && outChannelCtx) {
          w.restReceived += info.budget;
          outChannelCtx.consume(info.budget);
        }
      })
      .setOutChannelStream((w, info, outChannelCtx) => {
        if (info.conceptId === gate && outChannelCtx) {
          w.gateSteps++;
          approxEqual(info.budget, 0); // sealed hold (B_eff == 0)
          if (w.tick >= 2) {
            outChannelCtx.close(); // unseal 30 as PULSE into REST!
          }
        } else if (info.conceptId === restSink && outChannelCtx) {
          w.restReceived += info.budget;
          outChannelCtx.consume(info.budget);
        }
      })
      .setOutChannelClose((w, info) => {
        if (info.conceptId === gate) w.gateCloseReasons.push(info.reason);
      })
      .setDiagnostic((w, d) => {
        w.diags.push(d);
      });

    using adpModes = abModes.build();

    // 1. Explicit B_eff = 0 sealed hold
    {
      const w: OpenModeWorld = {
        mode: "hold-zero",
        tick: 1,
        gateSteps: 0,
        gateCloseReasons: [],
        restFlowKinds: [],
        restReceived: 0,
        diags: [],
      };
      using exec = new Execution(graph, adpModes);
      exec.step(1.0, w);
      assert.equal(exec.getState(), ExecutionState.ACTIVE);
      assert.equal(w.restReceived, 0);
      assert.equal(w.diags.length, 0);
      w.tick = 2;
      exec.step(0.0, w); // zero-dt unseal!
      assert.equal(exec.getState(), ExecutionState.FINISHED);
      approxEqual(w.restReceived, 30);
      assert.deepEqual(w.restFlowKinds, [FlowKind.PULSE]);
      assert.deepEqual(w.gateCloseReasons, [CloseReason.BY_WORLD]);
    }

    // 2. Negative bandwidth -> BANDWIDTH_CLAMPED (clamped to 0 sealed hold)
    {
      const w: OpenModeWorld = {
        mode: "negative-bw",
        tick: 1,
        gateSteps: 0,
        gateCloseReasons: [],
        restFlowKinds: [],
        restReceived: 0,
        diags: [],
      };
      using exec = new Execution(graph, adpModes);
      exec.step(1.0, w);
      assert.equal(exec.getState(), ExecutionState.ACTIVE);
      assert.equal(w.diags.length, 1);
      assert.equal(w.diags[0]!.code, DiagnosticCode.BANDWIDTH_CLAMPED);
      approxEqual(w.diags[0]!.reported, -7);
      approxEqual(w.diags[0]!.clamped, 0);
      w.tick = 2;
      exec.step(0.0, w);
      assert.equal(exec.getState(), ExecutionState.FINISHED);
      approxEqual(w.restReceived, 30);
    }

    // 3. outChannelOpen close() -> skips stepping, routes to REST preserving CONTINUOUS flowKind, delivers outChannelClose(BY_WORLD)
    {
      const w: OpenModeWorld = {
        mode: "close-at-open",
        tick: 1,
        gateSteps: 0,
        gateCloseReasons: [],
        restFlowKinds: [],
        restReceived: 0,
        diags: [],
      };
      using exec = new Execution(graph, adpModes);
      exec.step(1.0, w);
      assert.equal(exec.getState(), ExecutionState.FINISHED);
      assert.equal(w.gateSteps, 0);
      approxEqual(w.restReceived, 30);
      assert.deepEqual(w.restFlowKinds, [FlowKind.CONTINUOUS]);
      assert.deepEqual(w.gateCloseReasons, [CloseReason.BY_WORLD]);
    }
  });

  it("rejects stale/retained ChannelOpenContext, InChannelContext, OutChannelContext, and LocusSink on every method after callback exit", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const fire = lb.addMeasure("fire");
    lb.addConversion(mana, fire, 1, 0);
    const sinkConcept = lb.addConcept({ name: "sink", allowedMeasures: [fire] });
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    const in1 = pb.addNode({ measureId: mana });
    const in2 = pb.addNode({ measureId: fire });
    const lif = pb.addNode({ measureId: fire, threshold: 10 });
    const out = pb.addNode({ conceptId: sinkConcept });
    pb.addChannel({ fromNodeId: in1, toNodeId: lif, weight: 1 });
    pb.addChannel({ fromNodeId: in2, toNodeId: lif, weight: 1 });
    pb.addChannel({ fromNodeId: lif, toNodeId: out, weight: 1 });
    using graph = pb.buildGraph();

    let savedInChannelOpen: ChannelOpenContext | null = null;
    let savedOutChannelOpen: ChannelOpenContext | null = null;
    let savedInChannel: InChannelContext | null = null;
    let savedOutChannelPulse: OutChannelContext | null = null;
    let savedSink: LocusSink | null = null;
    let staleRejectedInsideLaterCallback = false;

    using ab = new AdapterBuilder<undefined>(ctx);
    ab.setInChannelOpen((_w, info, channelOpenCtx) => {
      savedInChannelOpen = channelOpenCtx;
      channelOpenCtx.setOutLocus(encodeJsonLocus({ src: info.measureId === mana ? "a" : "b" }));
    })
      .setInChannelStep((_w, _info, inChannelCtx) => {
        if (savedInChannelOpen) {
          assert.throws(
            () => savedInChannelOpen!.close(),
            (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_STATE,
          );
          staleRejectedInsideLaterCallback = true;
        }
        savedInChannel = inChannelCtx;
        inChannelCtx.supply(6);
        inChannelCtx.close();
      })
      .setOutChannelOpen((_w, _info, channelOpenCtx) => {
        savedOutChannelOpen = channelOpenCtx;
      })
      .setOutChannelPulse((_w, info, outChannelCtx) => {
        if (info.conceptId === sinkConcept && outChannelCtx) {
          savedOutChannelPulse = outChannelCtx;
          outChannelCtx.consume(info.budget);
        }
      })
      .setOutChannelStream(() => {})
      .setOutChannelClose(() => {})
      .setMergeLoci((_w, _entries, sink) => {
        savedSink = sink;
        sink.write(encodeJsonLocus({ merged: true }));
        return true;
      });

    using adapter = ab.build();
    using exec = new Execution(graph, adapter);
    exec.step(1.0);
    assert.equal(exec.getState(), ExecutionState.FINISHED);
    assert.equal(staleRejectedInsideLaterCallback, true);

    const bytes = new Uint8Array([1, 2, 3]);
    const isInvalidState = (err: unknown): boolean =>
      err instanceof OgmrError && err.status === Status.INVALID_STATE;

    assert.ok(savedInChannelOpen);
    assert.throws(() => savedInChannelOpen!.setBandwidth(1), isInvalidState);
    assert.throws(() => savedInChannelOpen!.setOutLocus(bytes), isInvalidState);
    assert.throws(() => savedInChannelOpen!.close(), isInvalidState);

    assert.ok(savedOutChannelOpen);
    assert.throws(() => savedOutChannelOpen!.setBandwidth(1), isInvalidState);
    assert.throws(() => savedOutChannelOpen!.setOutLocus(bytes), isInvalidState);
    assert.throws(() => savedOutChannelOpen!.close(), isInvalidState);

    assert.ok(savedInChannel);
    assert.throws(() => savedInChannel!.supply(1), isInvalidState);
    assert.throws(() => savedInChannel!.setOutLocus(bytes), isInvalidState);
    assert.throws(() => savedInChannel!.close(), isInvalidState);

    assert.ok(savedOutChannelPulse);
    assert.throws(() => savedOutChannelPulse!.consume(1), isInvalidState);
    assert.throws(() => savedOutChannelPulse!.addMatch(bytes, 0.5), isInvalidState);
    assert.throws(() => savedOutChannelPulse!.setOutLocus(bytes), isInvalidState);
    assert.throws(() => savedOutChannelPulse!.close(), isInvalidState);

    assert.ok(savedSink);
    assert.throws(() => savedSink!.write(bytes), isInvalidState);
  });

  it("invokes custom mergeLoci callback on multi-input LIF scalar merge", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const fire = lb.addMeasure("fire");
    lb.addConversion(mana, fire, 1, 0);
    const sinkConcept = lb.addConcept({ name: "sink", allowedMeasures: [fire] });
    using lex = lb.build();

    // Two auto-IN nodes feeding one LIF threshold node -> triggers mergeLoci!
    using pb = new PatternBuilder(lex);
    const in1 = pb.addNode({ measureId: mana });
    const in2 = pb.addNode({ measureId: fire });
    const lif = pb.addNode({ measureId: fire, threshold: 10 });
    const out = pb.addNode({ conceptId: sinkConcept });
    pb.addChannel({ fromNodeId: in1, toNodeId: lif, weight: 1, bandwidth: Infinity });
    pb.addChannel({ fromNodeId: in2, toNodeId: lif, weight: 1, bandwidth: Infinity });
    pb.addChannel({ fromNodeId: lif, toNodeId: out, weight: 1, bandwidth: Infinity });
    using graph = pb.buildGraph();

    interface MergeWorld {
      mergeCalls: number;
      mergedResult: Uint8Array | null;
      supplied: boolean;
    }

    using ab = new AdapterBuilder<MergeWorld>(ctx);
    ab.setInChannelOpen((_world, info, channelOpenCtx) => {
      const tag = info.measureId === mana ? "from-mana" : "from-fire";
      channelOpenCtx.setOutLocus(encodeJsonLocus({ src: tag }));
    })
      .setInChannelStep((world, _info, inChannelCtx) => {
        if (!world.supplied) {
          inChannelCtx.supply(6);
        } else {
          inChannelCtx.close();
        }
      })
      .setOutChannelOpen((world, info) => {
        if (info.conceptId === sinkConcept) {
          world.mergedResult = info.inLocus;
        }
      })
      .setOutChannelPulse((_world, info, outChannelCtx) => {
        if (info.conceptId === sinkConcept && outChannelCtx) {
          outChannelCtx.consume(info.budget);
        }
      })
      .setOutChannelStream(() => {})
      .setOutChannelClose(() => {})
      .setMergeLoci((world, entries, sink) => {
        world.mergeCalls++;
        assert.ok(entries.length >= 2);
        const sources = entries
          .map((e) => decodeJsonLocus<{ src: string }>(e.locus)?.src ?? "")
          .sort();
        sink.write(encodeJsonLocus({ merged: sources }));
        return true;
      });

    using adapter = ab.build();
    using exec = new Execution(graph, adapter);
    const world: MergeWorld = { mergeCalls: 0, mergedResult: null, supplied: false };

    exec.step(0.1, world);
    world.supplied = true;
    exec.step(0.1, world);

    assert.ok(world.mergeCalls >= 1);
    assert.ok(world.mergedResult);
    assert.deepEqual(decodeJsonLocus(world.mergedResult), {
      merged: ["from-fire", "from-mana"],
    });
  });

  it("reports all clamping diagnostics, natural FINISHED state, mergeLoci false fallback, null callback clearing, and cancel exception safety", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const fire = lb.addMeasure("fire");
    lb.addConversion(mana, fire, 1, 0);
    const act = lb.addConcept({ name: "act", allowedMeasures: [fire] });
    const hit = lb.addConcept({ name: "hit", allowedMeasures: [fire] });
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    const in1 = pb.addNode({ measureId: mana });
    const in2 = pb.addNode({ measureId: fire });
    const lif = pb.addNode({ measureId: fire, threshold: 10 });
    const nAct = pb.addNode({ conceptId: act });
    const nHit = pb.addNode({ conceptId: hit });
    pb.addChannel({ fromNodeId: in1, toNodeId: lif, weight: 1, bandwidth: Infinity });
    pb.addChannel({ fromNodeId: in2, toNodeId: lif, weight: 1, bandwidth: Infinity });
    pb.addChannel({ fromNodeId: lif, toNodeId: nAct, weight: 1, bandwidth: Infinity });
    pb.addChannel({ fromNodeId: nAct, toNodeId: nHit, exitKind: ExitKind.MATCH, weight: 1, bandwidth: Infinity });
    using graph = pb.buildGraph();

    interface DiagWorld {
      phase: number;
      diagCodes: Set<DiagnosticCode>;
      actInLocus: Uint8Array | null;
      throwOnCancel: Error | null;
    }

    using ab = new AdapterBuilder<DiagWorld>(ctx);
    ab.setInChannelOpen((_world, info, channelOpenCtx) => {
      channelOpenCtx.setOutLocus(encodeJsonLocus({ src: info.measureId === mana ? "heavy" : "light" }));
    })
      .setInChannelStep((world, info, inChannelCtx) => {
        if (world.phase === 0) {
          if (info.measureId === mana) {
            inChannelCtx.supply(-5); // triggers SUPPLIED_CLAMPED -> clamped to 0
          }
        } else if (world.phase === 1) {
          if (info.measureId === mana) {
            inChannelCtx.supply(8); // heavier weight -> max-weight fallback picks "heavy"
          } else {
            inChannelCtx.supply(4); // total = 12 >= threshold 10
          }
        } else {
          inChannelCtx.close();
        }
      })
      .setInChannelClose((world, info) => {
        if (info.reason === CloseReason.CANCELLED && world.throwOnCancel) {
          const err = world.throwOnCancel;
          world.throwOnCancel = null;
          throw err;
        }
      })
      .setOutChannelOpen((world, info, channelOpenCtx) => {
        if (info.conceptId === act) {
          world.actInLocus = info.inLocus;
        } else if (info.conceptId === hit) {
          // Negative bandwidth -> BANDWIDTH_CLAMPED (clamps to 0 sealed hold; closed in outChannelStream)
          channelOpenCtx.setBandwidth(-2);
        }
      })
      .setOutChannelPulse((_world, info, outChannelCtx) => {
        if (info.conceptId === act && outChannelCtx) {
          // Triggers CONSUMED_CLAMPED (negative -> 0) and MATCH_GAIN_CLAMPED (sum > 1 -> normalized)
          outChannelCtx.consume(-3);
          outChannelCtx.addMatch(encodeJsonLocus({ k: 1 }), 0.8);
          outChannelCtx.addMatch(encodeJsonLocus({ k: 2 }), 0.8);
        }
      })
      .setOutChannelStream((_world, info, outChannelCtx) => {
        if (info.conceptId === hit && outChannelCtx) {
          outChannelCtx.close();
        }
      })
      .setOutChannelClose(() => {})
      .setMergeLoci((_world, _entries, sink) => {
        // Write to sink but return false -> Core must ignore sink write and pick max-weight ("heavy")
        sink.write(encodeJsonLocus({ src: "ignored" }));
        return false;
      })
      .setDiagnostic((world, diag) => {
        world.diagCodes.add(diag.code);
      });

    using adapter = ab.build();

    // Clearing a required callback with null must cause subsequent build() to fail
    ab.setOutChannelClose(null);
    assert.throws(
      () => ab.build(),
      (err: unknown) => err instanceof OgmrError && err.status === Status.VALIDATION_FAILED,
    );

    // Run to natural FINISHED state and verify diagnostics + mergeLoci false fallback
    const world: DiagWorld = {
      phase: 0,
      diagCodes: new Set(),
      actInLocus: null,
      throwOnCancel: null,
    };
    using exec = new Execution(graph, adapter);
    exec.step(0.1, world); // phase 0: supply(-5) -> SUPPLIED_CLAMPED
    world.phase = 1;
    exec.step(0.1, world); // phase 1: supply 8 + 4 -> LIF fires -> mergeLoci(false) + consume/match/bw clamps
    world.phase = 2;
    exec.step(0.1, world); // phase 2: close IN channels -> drains to FINISHED
    assert.equal(exec.getState(), ExecutionState.FINISHED);

    assert.ok(world.actInLocus);
    assert.deepEqual(decodeJsonLocus(world.actInLocus), { src: "heavy" });
    assert.ok(world.diagCodes.has(DiagnosticCode.BANDWIDTH_CLAMPED));
    assert.ok(world.diagCodes.has(DiagnosticCode.SUPPLIED_CLAMPED));
    assert.ok(world.diagCodes.has(DiagnosticCode.CONSUMED_CLAMPED));
    assert.ok(world.diagCodes.has(DiagnosticCode.MATCH_GAIN_CLAMPED));

    // Verify exception safety during cancel()
    const cancelErr = new Error("cancel callback exploded");
    const world2: DiagWorld = {
      phase: 0,
      diagCodes: new Set(),
      actInLocus: null,
      throwOnCancel: cancelErr,
    };
    using exec2 = new Execution(graph, adapter);
    exec2.step(0.0, world2); // opens automatic IN channels without draining
    assert.throws(
      () => exec2.cancel(world2),
      (err: unknown) => err === cancelErr,
    );
    assert.equal(exec2.getState(), ExecutionState.CANCELLED);
  });

  it("reports structured JsonError diagnostics and supports encodeJsonLocus/decodeJsonLocus helpers", () => {
    assert.equal(encodeJsonLocus(undefined).byteLength, 0);
    assert.equal(decodeJsonLocus(new Uint8Array(0)), undefined);
    const encoded = encodeJsonLocus({ x: 1, y: "ok" });
    assert.deepEqual(decodeJsonLocus<{ x: number; y: string }>(encoded), { x: 1, y: "ok" });

    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);

    // Syntax error
    assert.throws(
      () => lb.loadJson("{ invalid json"),
      (err: unknown) =>
        err instanceof OgmrError &&
        err.jsonError !== undefined &&
        err.jsonError.code === JsonErrorCode.SYNTAX &&
        err.jsonError.line >= 1 &&
        err.jsonError.column >= 1,
    );

    // Missing required field
    assert.throws(
      () => lb.loadJson(JSON.stringify({ format: "ogmr-lexicon/1.0.0" })),
      (err: unknown) =>
        err instanceof OgmrError &&
        err.jsonError !== undefined &&
        err.jsonError.code === JsonErrorCode.MISSING_FIELD,
    );

    // Unknown field
    assert.throws(
      () =>
        lb.loadJson(
          JSON.stringify({ format: "ogmr-lexicon/1.0.0", id: "x", bogusField: 123 }),
        ),
      (err: unknown) =>
        err instanceof OgmrError &&
        err.jsonError !== undefined &&
        err.jsonError.code === JsonErrorCode.UNKNOWN_FIELD,
    );
  });
});

/* ========================================================================= */
/* 5. Full Spec Conformance Vectors: 17 Lexicon + 21 Graph                   */
/* ========================================================================= */

interface LexiconDoc {
  id: string;
  imports?: string[];
  [key: string]: unknown;
}

interface LexiconExpectedRoute {
  from: string;
  to: string;
  reachable: boolean;
  rate?: number;
  totalLoss?: number;
  hops?: number;
}

interface LexiconValidVector {
  name: string;
  prereqLexicons?: LexiconDoc[];
  lexicon: LexiconDoc;
  expectedMeasures?: string[];
  expectedConcepts?: string[];
  expectedRoutes?: LexiconExpectedRoute[];
}

interface LexiconInvalidVector {
  name: string;
  expectedStatus: string;
  prereqLexicons?: LexiconDoc[];
  lexicon: LexiconDoc;
}

interface LexiconVectorsFile {
  valid: LexiconValidVector[];
  invalid: LexiconInvalidVector[];
}

interface GraphExpectedEntry {
  measure: string;
  topologyBandwidth: number | null;
}

interface GraphValidVector {
  name: string;
  target: "PATTERN_ONLY" | "DIRECT_GRAPH" | "GRAPH";
  expectedInEntries: GraphExpectedEntry[];
  pattern?: { lexicon: string; [key: string]: unknown };
  graph?: { lexicon: string; [key: string]: unknown };
}

interface GraphInvalidVector {
  name: string;
  target: "PATTERN_ONLY" | "DIRECT_GRAPH" | "GRAPH";
  expectedStatus: string;
  pattern?: { lexicon: string; [key: string]: unknown };
  graph?: { lexicon: string; [key: string]: unknown };
}

interface GraphVectorsFile {
  lexicons: LexiconDoc[];
  valid: GraphValidVector[];
  invalid: GraphInvalidVector[];
}

function buildPrereqLexicons(
  ctx: Context,
  docs: readonly LexiconDoc[] | undefined,
): Map<string, Lexicon> {
  const map = new Map<string, Lexicon>();
  if (!docs) return map;
  using lb = new LexiconBuilder(ctx);
  for (const doc of docs) {
    const imports = (doc.imports ?? []).map((id) => {
      const found = map.get(id);
      assert.ok(found, `Missing prerequisite lexicon '${id}'`);
      return found;
    });
    lb.loadJson(JSON.stringify(doc), imports);
    map.set(doc.id, lb.build());
  }
  return map;
}

describe("OGMR Node-API Binding: Spec Conformance Vectors", () => {
  const lexVectors = JSON.parse(
    fs.readFileSync(path.join(REPO_ROOT, "spec/vectors/lexicon.json"), "utf8"),
  ) as LexiconVectorsFile;

  const graphVectors = JSON.parse(
    fs.readFileSync(path.join(REPO_ROOT, "spec/vectors/graph.json"), "utf8"),
  ) as GraphVectorsFile;

  it("loads and verifies all 17 Lexicon vectors (7 valid + 10 invalid)", () => {
    assert.equal(lexVectors.valid.length, 7);
    assert.equal(lexVectors.invalid.length, 10);

    for (const vec of lexVectors.valid) {
      using ctx = new Context();
      const prereqs = buildPrereqLexicons(ctx, vec.prereqLexicons);
      try {
        const imports = (vec.lexicon.imports ?? []).map((id) => {
          const found = prereqs.get(id);
          assert.ok(found, `${vec.name}: missing import '${id}'`);
          return found;
        });

        using lb = new LexiconBuilder(ctx);
        lb.loadJson(JSON.stringify(vec.lexicon), imports);
        using lex = lb.build();

        if (vec.expectedMeasures) {
          assert.equal(lex.getMeasureCount(), vec.expectedMeasures.length, vec.name);
          for (const mName of vec.expectedMeasures) {
            assert.ok(lex.findMeasure(mName) > MEASURE_ID_NONE, `${vec.name}: ${mName}`);
          }
        }
        if (vec.expectedConcepts) {
          assert.equal(lex.getConceptCount(), vec.expectedConcepts.length, vec.name);
          for (const cName of vec.expectedConcepts) {
            assert.ok(lex.findConcept(cName) > CONCEPT_ID_NONE, `${vec.name}: ${cName}`);
          }
        }
        if (vec.expectedRoutes) {
          for (const exp of vec.expectedRoutes) {
            const route = lex.getConversionRoute(
              lex.findMeasure(exp.from),
              lex.findMeasure(exp.to),
            );
            assert.equal(route.reachable, exp.reachable, `${vec.name}: ${exp.from}->${exp.to}`);
            if (exp.reachable) {
              assert.equal(route.hops, exp.hops, `${vec.name}: hops`);
              approxEqual(route.rate, exp.rate!);
              approxEqual(route.retention, 1 - exp.totalLoss!);
            }
          }
        }

        // Lossless dumpJson round-trip
        const dumped = lex.dumpJson();
        using lbRt = new LexiconBuilder(ctx);
        lbRt.loadJson(dumped);
        using lexRt = lbRt.build();
        assert.equal(lexRt.getMeasureCount(), lex.getMeasureCount(), `${vec.name}: RT measures`);
        assert.equal(lexRt.getConceptCount(), lex.getConceptCount(), `${vec.name}: RT concepts`);
      } finally {
        for (const l of prereqs.values()) l.release();
      }
    }

    for (const vec of lexVectors.invalid) {
      using ctx = new Context();
      const prereqs = buildPrereqLexicons(ctx, vec.prereqLexicons);
      try {
        const imports = (vec.lexicon.imports ?? []).map((id) => {
          const found = prereqs.get(id);
          assert.ok(found, `${vec.name}: missing import '${id}'`);
          return found;
        });

        assert.throws(
          () => {
            using lb = new LexiconBuilder(ctx);
            lb.loadJson(JSON.stringify(vec.lexicon), imports);
            using _lex = lb.build();
          },
          (err: unknown) => err instanceof OgmrError && err.status !== Status.OK,
          `Expected invalid lexicon vector '${vec.name}' to fail`,
        );
      } finally {
        for (const l of prereqs.values()) l.release();
      }
    }
  });

  it("loads and verifies all 21 Graph vectors (8 valid + 13 invalid)", () => {
    assert.equal(graphVectors.valid.length, 8);
    assert.equal(graphVectors.invalid.length, 13);

    using ctx = new Context();
    const lexMap = buildPrereqLexicons(ctx, graphVectors.lexicons);

    try {
      for (const vec of graphVectors.valid) {
        const lexId = vec.pattern?.lexicon ?? vec.graph?.lexicon;
        assert.ok(lexId, `${vec.name}: missing lexicon ref`);
        const lex = lexMap.get(lexId);
        assert.ok(lex, `${vec.name}: unknown lexicon '${lexId}'`);

        if (vec.target === "PATTERN_ONLY") {
          using pb = new PatternBuilder(lex);
          pb.loadJson(JSON.stringify(vec.pattern));
          using pat = pb.build();
          assert.ok(pat.getNodeCount() >= 1, vec.name);
          // Verify lossless pattern dumpJson round-trip
          using pbRt = new PatternBuilder(lex);
          pbRt.loadJson(pat.dumpJson());
          using patRt = pbRt.build();
          assert.equal(patRt.getNodeCount(), pat.getNodeCount(), `${vec.name}: RT nodes`);
          assert.equal(patRt.getChannelCount(), pat.getChannelCount(), `${vec.name}: RT channels`);
        } else if (vec.target === "DIRECT_GRAPH") {
          using pb = new PatternBuilder(lex);
          pb.loadJson(JSON.stringify(vec.pattern));
          using graph = pb.buildGraph();
          assert.equal(graph.getEntryCount(), vec.expectedInEntries.length, vec.name);
          for (let i = 0; i < vec.expectedInEntries.length; i++) {
            const exp = vec.expectedInEntries[i];
            const got = graph.getEntryAt(i);
            assert.equal(got.measureId, lex.findMeasure(exp.measure), `${vec.name}: entry[${i}] measure`);
            approxEqual(
              got.topologyBandwidth,
              exp.topologyBandwidth === null ? Infinity : exp.topologyBandwidth,
            );
          }
        } else {
          using gb = new GraphBuilder(lex);
          gb.loadJson(JSON.stringify(vec.graph));
          using graph = gb.build();
          assert.equal(graph.getEntryCount(), vec.expectedInEntries.length, vec.name);
          for (let i = 0; i < vec.expectedInEntries.length; i++) {
            const exp = vec.expectedInEntries[i];
            const got = graph.getEntryAt(i);
            assert.equal(got.measureId, lex.findMeasure(exp.measure), `${vec.name}: entry[${i}] measure`);
            approxEqual(
              got.topologyBandwidth,
              exp.topologyBandwidth === null ? Infinity : exp.topologyBandwidth,
            );
          }
        }
      }

      for (const vec of graphVectors.invalid) {
        const lexId = vec.pattern?.lexicon ?? vec.graph?.lexicon;
        assert.ok(lexId, `${vec.name}: missing lexicon ref`);
        const lex = lexMap.get(lexId);
        assert.ok(lex, `${vec.name}: unknown lexicon '${lexId}'`);

        assert.throws(
          () => {
            if (vec.target === "GRAPH") {
              using gb = new GraphBuilder(lex);
              gb.loadJson(JSON.stringify(vec.graph));
              using _graph = gb.build();
            } else if (vec.target === "PATTERN_ONLY") {
              using pb = new PatternBuilder(lex);
              pb.loadJson(JSON.stringify(vec.pattern));
              using _pat = pb.build();
            } else {
              using pb = new PatternBuilder(lex);
              pb.loadJson(JSON.stringify(vec.pattern));
              using _graph = pb.buildGraph();
            }
          },
          (err: unknown) => err instanceof OgmrError && err.status !== Status.OK,
          `Expected invalid graph vector '${vec.name}' to fail`,
        );
      }
    } finally {
      for (const l of lexMap.values()) l.release();
    }
  });
});

/* ========================================================================= */
/* 6. Ownership, Exception, Reentrancy & Safety Regressions                  */
/* ========================================================================= */

describe("OGMR Node-API Binding: Ownership, Exception & Reentrancy Regressions", () => {
  it("collects self-capturing Adapter/Execution callback cycles with zero native leaks under GC", async (t) => {
    if (typeof globalThis.gc !== "function") {
      t.skip("requires node --expose-gc");
      return;
    }

    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [mana] });
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    const n1 = pb.addNode({ measureId: mana });
    const n2 = pb.addNode({ conceptId: sink });
    pb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: Infinity });
    using graph = pb.buildGraph();

    const execRefs: WeakRef<Execution<unknown>>[] = [];
    const adapterRefs: WeakRef<object>[] = [];
    const builderRefs: WeakRef<object>[] = [];
    let callbackRuns = 0;

    function spawnSelfCapturingCycle(releaseBuilderAndAdapter: boolean): void {
      let exec!: Execution<unknown>;
      const ab = new AdapterBuilder<unknown>(ctx);
      let adapter!: ReturnType<typeof ab.build>;

      ab.setInChannelOpen(() => {
        callbackRuns++;
        void exec.getState();
        void adapter;
        void ab;
      })
        .setInChannelStep((_world, _info, inChannelCtx) => {
          callbackRuns++;
          void exec.getState();
          // Also exercise active GC while weak napi_ref callbacks are live during step()
          globalThis.gc!();
          inChannelCtx.supply(2);
          inChannelCtx.close();
        })
        .setInChannelClose(() => {
          callbackRuns++;
          void exec.getState();
        })
        .setOutChannelOpen(() => {
          callbackRuns++;
          void exec.getState();
        })
        .setOutChannelPulse((_world, info, outChannelCtx) => {
          callbackRuns++;
          void exec.getState();
          if (outChannelCtx) outChannelCtx.consume(info.budget);
        })
        .setOutChannelStream((_world, info, outChannelCtx) => {
          callbackRuns++;
          void exec.getState();
          if (outChannelCtx) outChannelCtx.consume(info.budget);
        })
        .setOutChannelClose(() => {
          callbackRuns++;
          void exec.getState();
        })
        .setMergeLoci(() => {
          void exec.getState();
          return false;
        })
        .setDiagnostic(() => {
          void exec.getState();
        });

      adapter = ab.build();
      exec = new Execution(graph, adapter);
      if (releaseBuilderAndAdapter) {
        ab.release();
        adapter.release();
      }
      exec.step(0.1);
      assert.equal(exec.getState(), ExecutionState.FINISHED);

      execRefs.push(new WeakRef(exec));
      if (!releaseBuilderAndAdapter) {
        adapterRefs.push(new WeakRef(adapter));
        builderRefs.push(new WeakRef(ab));
      }
    }

    for (let i = 0; i < 12; i++) {
      spawnSelfCapturingCycle(i < 6);
    }
    assert.ok(callbackRuns >= 12 * 3, "callbacks must have executed before GC");

    // Yield to event loop so V8 clears WeakRef KeptObjects across turns, then collect cycles.
    for (let round = 0; round < 6; round++) {
      await new Promise<void>((resolve) => setImmediate(resolve));
      globalThis.gc();
    }

    const retainedExecs = execRefs.filter((r) => r.deref() !== undefined).length;
    const retainedAdapters = adapterRefs.filter((r) => r.deref() !== undefined).length;
    const retainedBuilders = builderRefs.filter((r) => r.deref() !== undefined).length;

    assert.equal(
      retainedExecs,
      0,
      `expected 0/12 self-capturing executions retained after GC, got ${retainedExecs}/12`,
    );
    assert.equal(
      retainedAdapters,
      0,
      `expected 0 self-capturing adapters retained after GC, got ${retainedAdapters}`,
    );
    assert.equal(
      retainedBuilders,
      0,
      `expected 0 self-capturing adapter builders retained after GC, got ${retainedBuilders}`,
    );
  });

  it("preserves arbitrary primitive and Error exception identity across step() and cancel()", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [mana] });
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    const n1 = pb.addNode({ measureId: mana });
    const n2 = pb.addNode({ conceptId: sink });
    pb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: Infinity });
    using graph = pb.buildGraph();

    interface ThrowWorld {
      hasStepThrow: boolean;
      stepThrowVal: unknown;
      hasCancelThrow: boolean;
      cancelThrowVal: unknown;
    }

    using ab = new AdapterBuilder<ThrowWorld>(ctx);
    ab.setInChannelStep((world, _info, _inChannelCtx) => {
      if (world.hasStepThrow) {
        world.hasStepThrow = false;
        throw world.stepThrowVal;
      }
    })
      .setInChannelClose((world, info) => {
        if (info.reason === CloseReason.CANCELLED && world.hasCancelThrow) {
          world.hasCancelThrow = false;
          throw world.cancelThrowVal;
        }
      })
      .setOutChannelOpen(() => {})
      .setOutChannelPulse(() => {})
      .setOutChannelStream(() => {})
      .setOutChannelClose(() => {});
    using adapter = ab.build();

    const NOT_THROWN = Symbol("not-thrown");
    const testValues: unknown[] = [
      "abort",
      42,
      null,
      undefined,
      Symbol("ogmr-primitive-exc"),
      new Error("boom"),
    ];

    for (const expected of testValues) {
      // 1. Throw inside step()
      {
        const world: ThrowWorld = {
          hasStepThrow: true,
          stepThrowVal: expected,
          hasCancelThrow: false,
          cancelThrowVal: undefined,
        };
        using exec = new Execution(graph, adapter);
        let caught: unknown = NOT_THROWN;
        try {
          exec.step(0.1, world);
        } catch (e) {
          caught = e;
        }
        assert.equal(Object.is(caught, expected), true, `step() exception mismatch for ${String(expected)}`);
        // Execution remains valid and cancellable after primitive exception unwind
        exec.cancel(world);
        assert.equal(exec.getState(), ExecutionState.CANCELLED);
      }

      // 2. Throw inside cancel()
      {
        const world: ThrowWorld = {
          hasStepThrow: false,
          stepThrowVal: undefined,
          hasCancelThrow: true,
          cancelThrowVal: expected,
        };
        using exec = new Execution(graph, adapter);
        exec.step(0.0, world); // open IN channel without draining
        let caught: unknown = NOT_THROWN;
        try {
          exec.cancel(world);
        } catch (e) {
          caught = e;
        }
        assert.equal(Object.is(caught, expected), true, `cancel() exception mismatch for ${String(expected)}`);
        assert.equal(exec.getState(), ExecutionState.CANCELLED);
      }
    }
  });

  it("defends Execution creation against reentrant JS getters detaching or resizing initialLocus ArrayBuffer", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    pb.addNode({ measureId: mana });
    using graph = pb.buildGraph();

    interface CaptureWorld {
      openedTag: bigint | null;
      openedLocus: number[] | null;
    }

    using ab = new AdapterBuilder<CaptureWorld>(ctx);
    ab.setInChannelOpen((world, info) => {
      world.openedTag = info.sourceTag;
      world.openedLocus = Array.from(info.inLocus);
    })
      .setInChannelStep((_w, _s, inChannelCtx) => {
        inChannelCtx.close();
      })
      .setOutChannelOpen(() => {})
      .setOutChannelPulse(() => {})
      .setOutChannelStream(() => {})
      .setOutChannelClose(() => {});
    using adapter = ab.build();

    // Case A: sourceTag getter detaches initialLocus backing ArrayBuffer via transfer
    {
      const abuf = new ArrayBuffer(4);
      const initialLocus = new Uint8Array(abuf);
      initialLocus.set([0x41, 0x42, 0x43, 0x44]);
      let detached = false;

      const desc = {
        initialLocus,
        get sourceTag(): bigint {
          structuredClone(abuf, { transfer: [abuf] });
          detached = true;
          return 777n;
        },
        stepMode: StepMode.FIXED,
      };

      using exec = new Execution(graph, adapter, desc);
      assert.equal(detached, true);
      assert.equal(abuf.byteLength, 0);

      const world: CaptureWorld = { openedTag: null, openedLocus: null };
      exec.step(0.1, world);
      assert.equal(world.openedTag, 777n);
      assert.deepEqual(world.openedLocus, [0x41, 0x42, 0x43, 0x44]);
    }

    // Case B: stepMode getter shrinks resizable ArrayBuffer to 0 bytes
    {
      const rab = new ArrayBuffer(4, { maxByteLength: 16 });
      const initialLocus = new Uint8Array(rab);
      initialLocus.set([10, 20, 30, 40]);

      const desc = {
        initialLocus,
        sourceTag: 888n,
        get stepMode(): StepMode {
          rab.resize(0);
          return StepMode.EXACT_SUBSTEP;
        },
      };

      using exec = new Execution(graph, adapter, desc);
      assert.equal(rab.byteLength, 0);

      const world: CaptureWorld = { openedTag: null, openedLocus: null };
      exec.step(0.1, world);
      assert.equal(world.openedTag, 888n);
      assert.deepEqual(world.openedLocus, [10, 20, 30, 40]);
    }
  });

  it("defends loadJson and borrowed query conversions against reentrant Proxy/prototype release", () => {
    using ctx = new Context();

    // 1. Reentrant Proxy releasing imports[0] during lexiconBuilder.loadJson
    {
      using lbA = new LexiconBuilder(ctx);
      lbA.addMeasure("alpha");
      const lexA = lbA.build();

      using lbB = new LexiconBuilder(ctx);
      lbB.addMeasure("beta");
      using lexB = lbB.build();

      const lexJson = JSON.stringify({
        format: "ogmr-lexicon/1.0.0",
        id: "combined.lex",
        imports: ["lex.a", "lex.b"],
        measures: ["gamma"],
      });

      const importsProxy = new Proxy([lexA, lexB], {
        get(target, prop, receiver) {
          if (prop === "1") {
            lexA.release();
          }
          return Reflect.get(target, prop, receiver);
        },
      });

      using lbTarget = new LexiconBuilder(ctx);
      try {
        assert.throws(
          () => lbTarget.loadJson(lexJson, importsProxy),
          (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
        );
      } finally {
        lexA.release();
      }
    }

    // 2. Reentrant getter releasing patterns[0].pattern during graphBuilder.loadJson
    {
      using lb = new LexiconBuilder(ctx);
      const fire = lb.addMeasure("fire");
      using lex = lb.build();

      using pbA = new PatternBuilder(lex);
      pbA.addNode({ measureId: fire });
      const patA = pbA.build();

      using pbB = new PatternBuilder(lex);
      pbB.addNode({ measureId: fire });
      using patB = pbB.build();

      const graphJson = JSON.stringify({
        format: "ogmr-graph/1.0.0",
        lexicon: "test.lex",
        instances: [
          { pattern: "p.a", name: "a" },
          { pattern: "p.b", name: "b" },
        ],
        channels: [
          { fromInstance: "a", fromNode: 1, toInstance: "b", toNode: 1, weight: 1 },
        ],
      });

      const reentrantPatterns = [
        { name: "p.a", pattern: patA },
        {
          get name(): string {
            patA.release();
            return "p.b";
          },
          pattern: patB,
        },
      ];

      using gb = new GraphBuilder(lex);
      try {
        assert.throws(
          () => gb.loadJson(graphJson, reentrantPatterns),
          (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
        );
      } finally {
        patA.release();
      }
    }

    // 3. Reentrant Object.prototype setter calling lex.release() mid-createConceptInfoObject
    {
      using lb = new LexiconBuilder(ctx);
      const fire = lb.addMeasure("fire");
      const ice = lb.addMeasure("ice");
      const cid = lb.addConcept({
        name: "combo",
        allowedMeasures: [fire, ice],
        params: [
          { name: "first_param", min: 0, max: 10 },
          { name: "second_param", min: -5, max: 5 },
        ],
      });
      const lex = lb.build();

      let armed = true;
      Object.defineProperty(Object.prototype, "name", {
        configurable: true,
        set(val: unknown) {
          if (armed) {
            armed = false;
            lex.release();
          }
          Object.defineProperty(this, "name", {
            value: val,
            writable: true,
            enumerable: true,
            configurable: true,
          });
        },
      });
      try {
        const info = lex.getConceptInfo(cid);
        assert.equal(armed, false, "setter must have fired mid-conversion");
        assert.equal(info.name, "combo");
        assert.deepEqual(info.allowedMeasures, [fire, ice]);
        assert.deepEqual(info.params, [
          { name: "first_param", min: 0, max: 10 },
          { name: "second_param", min: -5, max: 5 },
        ]);
      } finally {
        delete (Object.prototype as Record<string, unknown>).name;
        lex.release();
      }
    }

    // 4. Reentrant Array.prototype[0] setter calling pat.release() mid-createNodeInfoObject
    {
      using lb = new LexiconBuilder(ctx);
      const fire = lb.addMeasure("fire");
      const cid = lb.addConcept({
        name: "multi_param",
        allowedMeasures: [fire],
        params: [
          { name: "p0", min: 0, max: 100 },
          { name: "p1", min: 0, max: 100 },
        ],
      });
      using lex = lb.build();

      using pb = new PatternBuilder(lex);
      pb.addNode({ measureId: fire, conceptId: cid, params: [12.5, 37.5] });
      const pat = pb.build();

      let armed = true;
      Object.defineProperty(Array.prototype, "0", {
        configurable: true,
        set(val: unknown) {
          if (armed) {
            armed = false;
            pat.release();
          }
          Object.defineProperty(this, "0", {
            value: val,
            writable: true,
            enumerable: true,
            configurable: true,
          });
        },
      });
      try {
        const info = pat.getNodeAt(0);
        assert.equal(armed, false, "setter must have fired mid-conversion");
        assert.equal(info.id, 1);
        assert.deepEqual(info.params, [12.5, 37.5]);
      } finally {
        delete (Array.prototype as unknown as Record<string, unknown>)["0"];
        pat.release();
      }
    }
  });

  it("rejects out-of-range exitKind and stepMode (0xFFFFFFFF) cleanly with INVALID_ARGUMENT", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    const n1 = pb.addNode({ measureId: mana });
    const n2 = pb.addNode({ measureId: mana });

    assert.throws(
      () =>
        pb.addChannel({
          fromNodeId: n1,
          toNodeId: n2,
          exitKind: 0xffffffff as ExitKind,
          weight: 1,
        }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );

    using pbSingle = new PatternBuilder(lex);
    pbSingle.addNode({ measureId: mana });
    using pat = pbSingle.build();

    using gb = new GraphBuilder(lex);
    const i1 = gb.addInstance(pat);
    const i2 = gb.addInstance(pat);
    assert.throws(
      () =>
        gb.addChannel({
          fromInstanceId: i1,
          fromNodeId: 1,
          toInstanceId: i2,
          toNodeId: 1,
          exitKind: 0xffffffff as ExitKind,
          weight: 1,
        }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );

    using graph = pbSingle.buildGraph();
    using ab = new AdapterBuilder(ctx);
    ab.setInChannelStep(() => {})
      .setOutChannelOpen(() => {})
      .setOutChannelPulse(() => {})
      .setOutChannelStream(() => {})
      .setOutChannelClose(() => {});
    using adapter = ab.build();

    assert.throws(
      () => new Execution(graph, adapter, { stepMode: 0xffffffff as StepMode }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );
  });

  it("preserves DBL_MAX + 128 on zero-consumption close-unsealing and preserves Context IDs on rejected Lexicon JSON", () => {
    const M = Number.MAX_VALUE;
    for (const stepMode of [StepMode.FIXED, StepMode.EXACT_SUBSTEP]) {
      for (const wiredRest of [true, false]) {
        using ctx = new Context();
        using lb = new LexiconBuilder(ctx);
        const m = lb.addMeasure("e");
        const cHold = lb.addConcept({ name: "hold", allowedMeasures: [m] });
        const cRest = lb.addConcept({ name: "rest", allowedMeasures: [m] });
        using lex = lb.build();

        using pb = new PatternBuilder(lex);
        const nIn = pb.addNode({ measureId: m });
        const nHold = pb.addNode({ measureId: m, conceptId: cHold });
        pb.addChannel({ fromNodeId: nIn, toNodeId: nHold, exitKind: ExitKind.NONE, weight: 1 });
        if (wiredRest) {
          const nRest = pb.addNode({ measureId: m, conceptId: cRest });
          pb.addChannel({ fromNodeId: nHold, toNodeId: nRest, exitKind: ExitKind.REST, weight: 1 });
        }
        using graph = pb.buildGraph();

        interface SparseWorld {
          tick: number;
          received: number[];
          diags: number;
        }
        using ab = new AdapterBuilder<SparseWorld>(ctx);
        ab.setInChannelStep((w, _info, inChannelCtx) => {
          if (w.tick === 1) inChannelCtx.supply(M);
          else if (w.tick === 2) inChannelCtx.supply(128);
          else inChannelCtx.close();
        })
          .setOutChannelOpen((_w, info, channelOpenCtx) => {
            if (info.conceptId === cHold) {
              channelOpenCtx.setBandwidth(0); // sealed hold!
            }
          })
          .setOutChannelPulse((w, info, outChannelCtx) => {
            w.received.push(info.budget);
            if (info.conceptId === cRest && outChannelCtx) {
              outChannelCtx.consume(info.budget);
            }
          })
          .setOutChannelStream((w, info, outChannelCtx) => {
            if (info.conceptId === cHold && outChannelCtx) {
              if (w.tick >= 2) {
                outChannelCtx.close(); // unseals M + 128 as PULSE!
              }
            } else if (info.conceptId === cRest && outChannelCtx) {
              w.received.push(info.budget);
              outChannelCtx.consume(info.budget);
            } else if (info.conceptId === CONCEPT_ID_NONE) {
              w.received.push(info.budget);
            }
          })
          .setOutChannelClose(() => {})
          .setDiagnostic((w) => {
            w.diags += 1;
          });
        using adapter = ab.build();
        using exec = new Execution(graph, adapter, { stepMode });
        const world: SparseWorld = { tick: 0, received: [], diags: 0 };
        for (let t = 1; t <= 3; ++t) {
          world.tick = t;
          exec.step(1, world);
        }
        assert.equal(exec.getState(), ExecutionState.FINISHED);
        assert.equal(world.diags, 0);
        assert.deepEqual([...world.received].sort((a, b) => a - b), [128, M]);
      }
    }

    // Rejected arbitrage Lexicon JSON must leave Context symbol ID counters untouched.
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    assert.equal(lb.addMeasure("m0"), 1);
    assert.equal(lb.addConcept({ name: "c0", allowedMeasures: [1] }), 1);
    const badJson = JSON.stringify({
      format: "ogmr-lexicon/1.0.0",
      id: "arb.bad",
      measures: [{ name: "a" }, { name: "b" }],
      conversions: [
        { from: "a", to: "b", rate: 2 },
        { from: "b", to: "a", rate: 1 },
      ],
      concepts: [{ name: "c_bad", allowedMeasures: ["a"] }],
    });
    assert.throws(
      () => lb.loadJson(badJson),
      (err: unknown) =>
        err instanceof OgmrError &&
        err.status === Status.VALIDATION_FAILED &&
        err.jsonError?.code === JsonErrorCode.VALIDATION_FAILED,
    );
    assert.equal(lb.addMeasure("m1"), 2);
    assert.equal(lb.addConcept({ name: "c1", allowedMeasures: [2] }), 2);
  });

  it("delivers outChannelClose(DEPLETED) and preserves sentinel exception when outChannelStream throws", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [mana] });
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    const nIn = pb.addNode({ measureId: mana });
    const nSink = pb.addNode({ conceptId: sink });
    pb.addChannel({ fromNodeId: nIn, toNodeId: nSink, weight: 1 });
    using graph = pb.buildGraph();

    const sentinels: unknown[] = [
      new Error("out-channel-stream-boom"),
      Symbol("out-channel-stream-primitive-boom"),
    ];

    for (const sentinel of sentinels) {
      const closedIn: Array<{ id: bigint; reason: CloseReason }> = [];
      const openedOut: bigint[] = [];
      const closedOut: Array<{ id: bigint; reason: CloseReason }> = [];

      // Deliberately omit optional inChannelOpen while supplying inChannelClose to verify IN tracking
      using ab = new AdapterBuilder<undefined>(ctx);
      ab.setInChannelStep((_w, _info, inChannelCtx) => {
        inChannelCtx.supply(10);
        inChannelCtx.close();
      })
        .setInChannelClose((_w, info) => {
          closedIn.push({ id: info.channelId, reason: info.reason });
        })
        .setOutChannelOpen((_w, info) => {
          openedOut.push(info.channelId);
        })
        .setOutChannelPulse(() => {})
        .setOutChannelStream((_w, info) => {
          if (info.conceptId === sink) {
            throw sentinel;
          }
        })
        .setOutChannelClose((_w, info) => {
          closedOut.push({ id: info.channelId, reason: info.reason });
        });

      using adapter = ab.build();
      using exec = new Execution(graph, adapter);

      let caught: unknown;
      let threw = false;
      try {
        exec.step(1.0);
      } catch (e) {
        threw = true;
        caught = e;
      }

      assert.equal(threw, true);
      assert.equal(Object.is(caught, sentinel), true);
      assert.equal(exec.getState(), ExecutionState.FINISHED);
      assert.equal(closedIn.length, 1);
      assert.equal(closedIn[0]!.reason, CloseReason.BY_WORLD);
      assert.equal(openedOut.length, 1);
      assert.deepEqual(closedOut, [{ id: openedOut[0]!, reason: CloseReason.DEPLETED }]);
    }
  });

  it("delivers all remaining outChannelClose callbacks on cancel() when an earlier outChannelClose throws, preserving the first exception", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const holdA = lb.addConcept({ name: "hold_a", allowedMeasures: [mana] });
    const holdB = lb.addConcept({ name: "hold_b", allowedMeasures: [mana] });
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    const nIn = pb.addNode({ measureId: mana });
    const nA = pb.addNode({ conceptId: holdA });
    const nB = pb.addNode({ conceptId: holdB });
    pb.addChannel({ fromNodeId: nIn, toNodeId: nA, weight: 0.5 });
    pb.addChannel({ fromNodeId: nIn, toNodeId: nB, weight: 0.5 });
    using graph = pb.buildGraph();

    const err1 = new Error("first-out-channel-close-boom");
    const err2 = new Error("second-out-channel-close-boom");
    const openedOut: bigint[] = [];
    const closedOut: Array<{ id: bigint; reason: CloseReason }> = [];

    using ab = new AdapterBuilder<undefined>(ctx);
    ab.setInChannelStep((_w, _info, inChannelCtx) => {
      inChannelCtx.supply(10);
      inChannelCtx.close();
    })
      .setOutChannelOpen((_w, info, channelOpenCtx) => {
        openedOut.push(info.channelId);
        channelOpenCtx.setBandwidth(0); // hold both channels open & sealed
      })
      .setOutChannelPulse(() => {})
      .setOutChannelStream(() => {})
      .setOutChannelClose((_w, info) => {
        closedOut.push({ id: info.channelId, reason: info.reason });
        if (closedOut.length === 1) {
          throw err1;
        }
        throw err2;
      });

    using adapter = ab.build();
    using exec = new Execution(graph, adapter);

    exec.step(1.0);
    assert.equal(exec.getState(), ExecutionState.ACTIVE);
    assert.equal(openedOut.length, 2);
    assert.equal(closedOut.length, 0);

    let caught: unknown;
    let threw = false;
    try {
      exec.cancel();
    } catch (e) {
      threw = true;
      caught = e;
    }

    assert.equal(threw, true);
    assert.equal(Object.is(caught, err1), true, "first thrown exception must be preserved over secondary teardown exception");
    assert.equal(exec.getState(), ExecutionState.CANCELLED);
    assert.equal(closedOut.length, 2, "second open channel must still receive outChannelClose(CANCELLED)");
    assert.deepEqual(
      closedOut.map((c) => c.id).sort((a, b) => (a < b ? -1 : a > b ? 1 : 0)),
      [...openedOut].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0)),
    );
    assert.ok(closedOut.every((c) => c.reason === CloseReason.CANCELLED));
  });

  it("suppresses outChannelClose for a channel whose outChannelOpen threw while preserving outChannelClose for previously opened channels", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const first = lb.addConcept({ name: "first", allowedMeasures: [mana] });
    const second = lb.addConcept({ name: "second", allowedMeasures: [mana] });
    using lex = lb.build();

    using pb = new PatternBuilder(lex);
    const nIn = pb.addNode({ measureId: mana });
    const nFirst = pb.addNode({ conceptId: first });
    const nSecond = pb.addNode({ conceptId: second });
    pb.addChannel({ fromNodeId: nIn, toNodeId: nFirst, weight: 0.5 });
    pb.addChannel({ fromNodeId: nIn, toNodeId: nSecond, weight: 0.5 });
    using graph = pb.buildGraph();

    const errOpen = new Error("out-channel-open-failed");
    const openedOut: bigint[] = [];
    const failedOpenOut: bigint[] = [];
    const closedOut: Array<{ id: bigint; reason: CloseReason }> = [];

    using ab = new AdapterBuilder<undefined>(ctx);
    ab.setInChannelStep((_w, _info, inChannelCtx) => {
      inChannelCtx.supply(10);
      inChannelCtx.close();
    })
      .setOutChannelOpen((_w, info, channelOpenCtx) => {
        if (openedOut.length === 1) {
          failedOpenOut.push(info.channelId);
          throw errOpen;
        }
        openedOut.push(info.channelId);
        channelOpenCtx.setBandwidth(0); // keep the successfully opened channel alive
      })
      .setOutChannelPulse(() => {})
      .setOutChannelStream(() => {})
      .setOutChannelClose((_w, info) => {
        closedOut.push({ id: info.channelId, reason: info.reason });
      });

    using adapter = ab.build();
    using exec = new Execution(graph, adapter);

    let caught: unknown;
    let threw = false;
    try {
      exec.step(1.0);
    } catch (e) {
      threw = true;
      caught = e;
    }

    assert.equal(threw, true);
    assert.equal(Object.is(caught, errOpen), true);
    assert.equal(openedOut.length, 1);
    assert.equal(failedOpenOut.length, 1);
    assert.equal(closedOut.length, 0, "failed outChannelOpen must not spuriously invoke outChannelClose");
    assert.equal(exec.getState(), ExecutionState.ACTIVE);

    // Subsequent cancel() must cleanly deliver outChannelClose(CANCELLED) for the previously opened channel only
    exec.cancel();
    assert.equal(exec.getState(), ExecutionState.CANCELLED);
    assert.deepEqual(closedOut, [{ id: openedOut[0]!, reason: CloseReason.CANCELLED }]);
  });
});
