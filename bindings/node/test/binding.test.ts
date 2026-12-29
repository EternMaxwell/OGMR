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
  Graph,
  GraphBuilder,
  INSTANCE_ID_NONE,
  JsonErrorCode,
  LexiconBuilder,
  MEASURE_ID_NONE,
  NODE_ID_NONE,
  OgmrError,
  Status,
  StepMode,
  ValidationErrorCode,
  VERSION,
} from "../src/index.ts";
import type {
  CancelResidualInfo,
  ChannelOpenContext,
  DiagnosticInfo,
  ExecutionHandle,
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

    // Lossless dumpJson -> loadJson round-trip (Choice 2A: omits optional "id")
    const dumped = lexA.dumpJson();
    const dumpedObj = JSON.parse(dumped) as Record<string, unknown>;
    assert.equal(dumpedObj.format, "ogmr-lexicon/1.0.0");
    assert.equal("id" in dumpedObj, false, "Choice 2A: lexicon.dumpJson() must omit id");
    assert.equal(dumped.includes("ogmr.lexicon"), false, "Choice 2A: must not fabricate ogmr.lexicon id");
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
/* 3. Unified GraphBuilder, Graph Composition, Provenance & Queries          */
/* ========================================================================= */

describe("OGMR Node-API Binding: Unified Graph Authoring, Composition & Provenance", () => {
  it("supports direct addNode + addChannel without instances, clear, all queries, dumpJson round-trip, and live Execution", () => {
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

    // GraphBuilder direct addNode + addChannel + clear
    using gb = new GraphBuilder(lex);
    gb.addNode({ measureId: fire });
    gb.clear();

    const n1 = gb.addNode({ measureId: fire, threshold: 0, leak: 0 });
    const n2 = gb.addNode({
      measureId: frost,
      conceptId: burst,
      threshold: 2.5,
      leak: 0.25,
      params: new Float64Array([4.5]),
    });
    gb.addChannel({
      fromNodeId: n1,
      toNodeId: n2,
      exitKind: ExitKind.NONE,
      weight: 1.0,
      bandwidth: 20,
    });

    using graph = gb.build();
    graph.addRef();
    graph.release();

    assert.equal(graph.getNodeCount(), 2);
    assert.equal(graph.getInstanceCount(), 0);
    assert.deepEqual(graph.getNodeAt(0), {
      id: 1,
      instanceId: INSTANCE_ID_NONE,
      sourceNodeId: NODE_ID_NONE,
      measureId: fire,
      conceptId: CONCEPT_ID_NONE,
      threshold: 0,
      leak: 0,
      params: [],
    });
    assert.deepEqual(graph.getNodeInfo(2), {
      id: 2,
      instanceId: INSTANCE_ID_NONE,
      sourceNodeId: NODE_ID_NONE,
      measureId: frost,
      conceptId: burst,
      threshold: 2.5,
      leak: 0.25,
      params: [4.5],
    });
    assert.equal(graph.getChannelCount(), 1);
    assert.deepEqual(graph.getChannelAt(0), {
      fromNodeId: 1,
      toNodeId: 2,
      exitKind: ExitKind.NONE,
      instanceId: INSTANCE_ID_NONE,
      weight: 1.0,
      bandwidth: 20,
    });
    assert.equal(graph.getEntryCount(), 1);
    assert.deepEqual(graph.getEntryAt(0), {
      measureId: fire,
      topologyBandwidth: 20,
    });

    // Graph dumpJson -> loadJson lossless round-trip (Choice 2A: omits "lexicon" and "id")
    const graphJson = graph.dumpJson();
    const parsedDump = JSON.parse(graphJson) as Record<string, unknown>;
    assert.equal(parsedDump.format, "ogmr-graph/1.0.0");
    assert.equal("lexicon" in parsedDump, false);
    assert.equal("id" in parsedDump, false);

    using gbRt = new GraphBuilder(lex);
    gbRt.loadJson(graphJson);
    using graphRt = gbRt.build();
    assert.equal(graphRt.getNodeCount(), 2);
    assert.deepEqual(graphRt.getNodeInfo(2), graph.getNodeInfo(2));
    assert.deepEqual(graphRt.getChannelAt(0), graph.getChannelAt(0));
    assert.deepEqual(graphRt.getEntryAt(0), graph.getEntryAt(0));

    // Direct Graph runs cleanly in Execution without any instances
    // 10 fire (rate 0.8 -> 8 frost/s over dTau=1) into LIF(threshold=2.5, leak=0.25)
    // integrates to (8 / 0.25) * (1 - exp(-0.25)) = 7.078374941715044 frost:
    // fires 2 discrete PULSE quanta (5.0 frost) and retains sub-threshold remainder in nodeAcc.
    let burstConsumed = 0;
    let burstPulses = 0;
    let burstFlowKind: FlowKind | null = null;
    let burstParams: readonly number[] | null = null;
    let residualFrost = 0;
    using ab = new AdapterBuilder<undefined>(ctx);
    ab.setInChannelStep((_w, _info, inCtx) => {
      inCtx.supply(10);
      inCtx.close();
    })
      .setOutChannelOpen((_w, info) => {
        if (info.conceptId === burst) {
          burstFlowKind = info.flowKind;
          burstParams = info.params;
        }
      })
      .setOutChannelPulse((_w, info, outCtx) => {
        if (info.conceptId === burst && outCtx) {
          burstPulses++;
          burstConsumed += info.budget;
          outCtx.consume(info.budget);
        }
      })
      .setOutChannelStream((_w, info, outCtx) => {
        if (info.conceptId === burst && outCtx) {
          burstConsumed += info.budget;
          outCtx.consume(info.budget);
        }
      })
      .setOutChannelClose(() => {})
      .setCancelResidual((_w, info) => {
        assert.equal(info.measureId, frost);
        residualFrost += info.amount;
      });
    using adapter = ab.build();
    using exec = new Execution(graph, adapter);
    exec.step(1.0);
    assert.equal(exec.getState(), ExecutionState.ACTIVE);
    assert.equal(burstFlowKind, FlowKind.PULSE);
    assert.deepEqual(burstParams, [4.5]);
    assert.equal(burstPulses, 2);
    approxEqual(burstConsumed, 5.0);

    exec.cancel();
    assert.equal(exec.getState(), ExecutionState.CANCELLED);
    approxEqual(burstConsumed + residualFrost, (8.0 / 0.25) * (1 - Math.exp(-0.25)));
  });

  it("supports mixed direct nodes, addInstance, getInstanceNode, external NamedGraph JSON, and 2-level nested subgraphs omitting inner format/lexicon", () => {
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

    using gbSrc = new GraphBuilder(lex);
    gbSrc.addNode({ measureId: fire });
    using gSrc = gbSrc.build();

    using gbSink = new GraphBuilder(lex);
    gbSink.addNode({ measureId: frost, conceptId: burst, params: [3] });
    using gSink = gbSink.build();

    // 1. Imperative mixed direct local node + child instances + getInstanceNode
    using gb = new GraphBuilder(lex);
    const nRoot = gb.addNode({ measureId: fire });
    const instSrc = gb.addInstance(gSrc);
    const instSink = gb.addInstance(gSink);

    const srcNode = gb.getInstanceNode(instSrc, 1);
    const sinkNode = gb.getInstanceNode(instSink, 1);
    assert.equal(nRoot, 1);
    assert.equal(srcNode, 2);
    assert.equal(sinkNode, 3);

    // Invalid getInstanceNode queries fail cleanly
    assert.throws(
      () => gb.getInstanceNode(99, 1),
      (err: unknown) => err instanceof OgmrError && err.status === Status.NOT_FOUND,
    );
    assert.throws(
      () => gb.getInstanceNode(instSrc, 99),
      (err: unknown) => err instanceof OgmrError && err.status === Status.NOT_FOUND,
    );
    assert.throws(
      () => gb.getInstanceNode(INSTANCE_ID_NONE, 1),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );
    assert.throws(
      () => gb.getInstanceNode(instSrc, NODE_ID_NONE),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );

    gb.addChannel({ fromNodeId: nRoot, toNodeId: srcNode, weight: 1, bandwidth: 20 });
    gb.addChannel({ fromNodeId: srcNode, toNodeId: sinkNode, weight: 1, bandwidth: 15 });

    using gMixed = gb.build();
    assert.equal(gMixed.getNodeCount(), 3);
    assert.equal(gMixed.getChannelCount(), 2);
    assert.equal(gMixed.getInstanceCount(), 2);
    assert.equal(gMixed.getEntryCount(), 1);
    assert.deepEqual(gMixed.getEntryAt(0), {
      measureId: fire,
      topologyBandwidth: 15,
    });

    // 2. External NamedGraph loadJson (unified ogmr-graph/1.0.0)
    gb.clear();
    const extJson = JSON.stringify({
      format: "ogmr-graph/1.0.0",
      instances: [
        { graph: "ext.src", name: "emitter" },
        { graph: "ext.sink", name: "actuator" },
      ],
      channels: [
        {
          from: { instance: "emitter", node: 1 },
          to: { instance: "actuator", node: 1 },
          weight: 1,
          bandwidth: 12,
        },
      ],
    });
    gb.loadJson(extJson, [
      { name: "ext.src", graph: gSrc },
      { name: "ext.sink", graph: gSink },
    ]);
    using gExt = gb.build();
    assert.equal(gExt.getNodeCount(), 2);
    assert.equal(gExt.getInstanceCount(), 2);
    assert.equal(gExt.getEntryCount(), 1);
    assert.deepEqual(gExt.getEntryAt(0), {
      measureId: fire,
      topologyBandwidth: 12,
    });

    // 3. 2-level nested inline subgraphs omitting inner format and lexicon
    gb.clear();
    const nestedJson = JSON.stringify({
      format: "ogmr-graph/1.0.0",
      subgraphs: {
        "sub.mid": {
          subgraphs: {
            "sub.leaf": {
              nodes: [
                {
                  name: "act",
                  measure: "frost",
                  concept: "burst",
                  params: { radius: 4 },
                },
              ],
            },
          },
          nodes: [{ name: "relay", measure: "fire" }],
          instances: [{ graph: "sub.leaf", name: "leaf" }],
          channels: [
            {
              from: "relay",
              to: { instance: "leaf", node: "act" },
              weight: 1,
              bandwidth: 10,
            },
          ],
        },
      },
      nodes: [{ name: "root_in", measure: "fire" }],
      instances: [{ graph: "sub.mid", name: "stage" }],
      channels: [
        {
          from: "root_in",
          to: { instance: "stage", node: "relay" },
          weight: 1,
          bandwidth: 16,
        },
      ],
    });
    gb.loadJson(nestedJson);
    using gNested = gb.build();
    assert.equal(gNested.getNodeCount(), 3);
    assert.equal(gNested.getChannelCount(), 2);
    assert.equal(gNested.getInstanceCount(), 1);
    assert.equal(gNested.getEntryCount(), 1);
    assert.deepEqual(gNested.getEntryAt(0), {
      measureId: fire,
      topologyBandwidth: 10,
    });

    // Verify 2-level nested graph executes end-to-end
    let nestedConsumed = 0;
    let nestedParams: readonly number[] | null = null;
    using ab = new AdapterBuilder<undefined>(ctx);
    ab.setInChannelStep((_w, _info, inCtx) => {
      inCtx.supply(10);
      inCtx.close();
    })
      .setOutChannelOpen((_w, info) => {
        if (info.conceptId === burst) nestedParams = info.params;
      })
      .setOutChannelPulse(() => {})
      .setOutChannelStream((_w, info, outCtx) => {
        if (info.conceptId === burst && outCtx) {
          nestedConsumed += info.budget;
          outCtx.consume(info.budget);
        }
      })
      .setOutChannelClose(() => {});
    using adapter = ab.build();
    using exec = new Execution(gNested, adapter);
    exec.step(1.0);
    assert.equal(exec.getState(), ExecutionState.FINISHED);
    assert.deepEqual(nestedParams, [4]);
    approxEqual(nestedConsumed, 8.0);
  });

  it("preserves bidirectional node/channel/instance provenance and GC-safe child Graph lifetime after parent.release()", async () => {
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

    // Child graph: 2 nodes (relay -> burst), 1 internal channel
    using gbChild = new GraphBuilder(lex);
    const cRelay = gbChild.addNode({ measureId: fire });
    const cBurst = gbChild.addNode({ measureId: frost, conceptId: burst, params: [6] });
    gbChild.addChannel({ fromNodeId: cRelay, toNodeId: cBurst, weight: 1, bandwidth: 15 });
    const childOrig = gbChild.build();

    // Parent graph: 1 direct local node + 1 child instance + 1 direct glue channel
    using gbParent = new GraphBuilder(lex);
    const pRoot = gbParent.addNode({ measureId: fire });
    const inst1 = gbParent.addInstance(childOrig);
    const instRelay = gbParent.getInstanceNode(inst1, cRelay);
    gbParent.addChannel({ fromNodeId: pRoot, toNodeId: instRelay, weight: 1, bandwidth: 20 });
    const parent = gbParent.build();

    try {
      assert.equal(parent.getNodeCount(), 3);
      assert.equal(parent.getChannelCount(), 2);
      assert.equal(parent.getInstanceCount(), 1);

      // Node provenance: direct node vs instantiated nodes
      const pNode1 = parent.getNodeInfo(1);
      assert.equal(pNode1.instanceId, INSTANCE_ID_NONE);
      assert.equal(pNode1.sourceNodeId, NODE_ID_NONE);
      assert.equal(pNode1.measureId, fire);

      const pNode2 = parent.getNodeInfo(2);
      assert.equal(pNode2.instanceId, inst1);
      assert.equal(pNode2.sourceNodeId, 1);
      assert.equal(pNode2.measureId, fire);

      const pNode3 = parent.getNodeAt(2);
      assert.equal(pNode3.id, 3);
      assert.equal(pNode3.instanceId, inst1);
      assert.equal(pNode3.sourceNodeId, 2);
      assert.equal(pNode3.conceptId, burst);
      assert.deepEqual(pNode3.params, [6]);

      // Channel provenance: direct glue channel vs expanded child channel
      const channels = [parent.getChannelAt(0), parent.getChannelAt(1)];
      const directCh = channels.find((c) => c.fromNodeId === 1 && c.toNodeId === 2);
      const childCh = channels.find((c) => c.fromNodeId === 2 && c.toNodeId === 3);
      assert.ok(directCh);
      assert.ok(childCh);
      assert.equal(directCh.instanceId, INSTANCE_ID_NONE);
      assert.equal(directCh.bandwidth, 20);
      assert.equal(childCh.instanceId, inst1);
      assert.equal(childCh.bandwidth, 15);

      // Instance queries (getInstanceAt & getInstanceInfo)
      const instAt = parent.getInstanceAt(0);
      assert.equal(instAt.id, 1);
      assert.equal(instAt.firstNodeId, 2);
      assert.equal(instAt.nodeCount, 2);
      assert.ok(instAt.graph instanceof Graph);
      instAt.graph.release();

      const instInfo = parent.getInstanceInfo(1);
      assert.equal(instInfo.id, 1);
      assert.equal(instInfo.firstNodeId, 2);
      assert.equal(instInfo.nodeCount, 2);
      assert.ok(instInfo.graph instanceof Graph);

      // Lifetime safety: release BOTH childOrig AND parent, verify child stays 100% usable!
      const child = instInfo.graph;
      childOrig.release();
      parent.release();

      assert.equal(parent.getNodeCount(), 0);
      assert.throws(
        () => parent.getInstanceInfo(1),
        (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
      );

      assert.equal(child.getNodeCount(), 2);
      assert.equal(child.getNodeInfo(1).measureId, fire);
      assert.equal(child.getNodeInfo(2).conceptId, burst);
      assert.deepEqual(child.getNodeInfo(2).params, [6]);
      assert.equal(child.getChannelCount(), 1);
      assert.equal(child.getChannelAt(0).bandwidth, 15);
      const childJson = JSON.parse(child.dumpJson()) as Record<string, unknown>;
      assert.equal(childJson.format, "ogmr-graph/1.0.0");

      child.addRef();
      child.release();
      assert.equal(child.getNodeCount(), 2);
      child.release();
      child.release(); // idempotent
    } finally {
      childOrig.release();
      parent.release();
    }

    // GC safety under --expose-gc: child handles returned by getInstanceInfo() collect with 0 leaks
    if (typeof globalThis.gc === "function") {
      using parent2 = gbParent.build();
      const childRefs: WeakRef<Graph>[] = [];
      const extractChild = (explicitRelease: boolean): void => {
        const extracted = parent2.getInstanceInfo(1).graph;
        assert.equal(extracted.getNodeCount(), 2);
        childRefs.push(new WeakRef(extracted));
        if (explicitRelease) {
          extracted.release();
        }
      };
      for (let i = 0; i < 12; i++) {
        extractChild(i < 6);
      }
      parent2.release();

      for (let round = 0; round < 6; round++) {
        await new Promise<void>((resolve) => setImmediate(resolve));
        globalThis.gc();
      }
      const retained = childRefs.filter((r) => r.deref() !== undefined).length;
      assert.equal(retained, 0, `expected 0/12 child Graph handles retained after GC, got ${retained}/12`);
    }
  });

  it("supports 0-entry reusable Graph: build() succeeds, Execution rejects with VALIDATION_FAILED, addInstance() composes cleanly, and dumpJson() omits lexicon and round-trips", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const ice = lb.addMeasure("ice");
    lb.addConversion(mana, ice, 0.8, 0.1);
    const sensor = lb.addConcept({ name: "sensor", allowedMeasures: [mana] });
    const shock = lb.addConcept({ name: "shock", allowedMeasures: [ice] });
    using lex = lb.build();

    // 2-node 0-entry reusable subgraph (both nodes have concepts -> 0 automatic IN entries)
    using gbSub = new GraphBuilder(lex);
    const nSensor = gbSub.addNode({ conceptId: sensor });
    const nShock = gbSub.addNode({ conceptId: shock });
    gbSub.addChannel({
      fromNodeId: nSensor,
      toNodeId: nShock,
      exitKind: ExitKind.MATCH,
      weight: 1,
      bandwidth: 20,
    });
    using reusable = gbSub.build();

    assert.equal(reusable.getNodeCount(), 2);
    assert.equal(reusable.getChannelCount(), 1);
    assert.equal(reusable.getEntryCount(), 0);
    assert.equal(reusable.getInstanceCount(), 0);

    // Direct Execution creation on 0-entry Graph fails with VALIDATION_FAILED
    let shockConsumed = 0;
    using ab = new AdapterBuilder<undefined>(ctx);
    ab.setInChannelStep((_w, _info, inCtx) => {
      inCtx.supply(10);
      inCtx.close();
    })
      .setOutChannelOpen(() => {})
      .setOutChannelPulse((_w, info, outCtx) => {
        if (info.conceptId === shock && outCtx) {
          shockConsumed += info.budget;
          outCtx.consume(info.budget);
        }
      })
      .setOutChannelStream((_w, info, outCtx) => {
        if (info.conceptId === sensor && outCtx) {
          outCtx.addMatch(encodeJsonLocus({ hit: true }), 1.0);
        } else if (info.conceptId === shock && outCtx) {
          shockConsumed += info.budget;
          outCtx.consume(info.budget);
        }
      })
      .setOutChannelClose(() => {});
    using adapter = ab.build();

    assert.throws(
      () => new Execution(reusable, adapter),
      (err: unknown) => err instanceof OgmrError && err.status === Status.VALIDATION_FAILED,
    );

    // dumpJson() omits "lexicon" and "id" and round-trips losslessly as a 0-entry reusable Graph
    const dumped = reusable.dumpJson();
    const parsed = JSON.parse(dumped) as Record<string, unknown>;
    assert.equal(parsed.format, "ogmr-graph/1.0.0");
    assert.equal("lexicon" in parsed, false);
    assert.equal("id" in parsed, false);

    using gbRt = new GraphBuilder(lex);
    gbRt.loadJson(dumped);
    using reusableRt = gbRt.build();
    assert.equal(reusableRt.getNodeCount(), 2);
    assert.equal(reusableRt.getChannelCount(), 1);
    assert.equal(reusableRt.getEntryCount(), 0);
    assert.deepEqual(reusableRt.getNodeInfo(1), reusable.getNodeInfo(1));
    assert.deepEqual(reusableRt.getNodeInfo(2), reusable.getNodeInfo(2));
    assert.deepEqual(reusableRt.getChannelAt(0), reusable.getChannelAt(0));

    // Composing 0-entry reusable Graph via addInstance() produces an executable parent Graph
    using gbParent = new GraphBuilder(lex);
    const nIn = gbParent.addNode({ measureId: mana });
    const inst = gbParent.addInstance(reusable);
    gbParent.addChannel({
      fromNodeId: nIn,
      toNodeId: gbParent.getInstanceNode(inst, nSensor),
      weight: 1,
      bandwidth: 20,
    });
    using parent = gbParent.build();
    assert.equal(parent.getEntryCount(), 1);
    assert.equal(parent.getInstanceCount(), 1);

    using exec = new Execution(parent, adapter);
    exec.step(1.0);
    assert.equal(exec.getState(), ExecutionState.FINISHED);
    approxEqual(shockConsumed, 8.0);
  });

  it("enforces Choice 2A omitted metadata on dumpJson() and defends InstanceInfo, NodeInfo, and ChannelInfo against hostile Object.prototype getters/setters", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const fire = lb.addMeasure("fire");
    const burst = lb.addConcept({
      name: "burst",
      allowedMeasures: [fire],
      params: [{ name: "radius", min: 0, max: 10 }],
    });
    using lex = lb.build();

    // Choice 2A: lexicon.dumpJson() omits "id" (no fabricated "ogmr.lexicon")
    const lexDump = lex.dumpJson();
    const lexParsed = JSON.parse(lexDump) as Record<string, unknown>;
    assert.equal(lexParsed.format, "ogmr-lexicon/1.0.0");
    assert.equal("id" in lexParsed, false);
    assert.equal(lexDump.includes("ogmr.lexicon"), false);

    using gbChild = new GraphBuilder(lex);
    gbChild.addNode({ measureId: fire, conceptId: burst, params: [5] });
    using child = gbChild.build();

    using gbParent = new GraphBuilder(lex);
    const nIn = gbParent.addNode({ measureId: fire });
    const instId = gbParent.addInstance(child);
    gbParent.addChannel({
      fromNodeId: nIn,
      toNodeId: gbParent.getInstanceNode(instId, 1),
      weight: 1,
      bandwidth: 12,
    });
    using parent = gbParent.build();

    // Choice 2A: graph.dumpJson() omits "lexicon" and "id"
    const graphDump = parent.dumpJson();
    const graphParsed = JSON.parse(graphDump) as Record<string, unknown>;
    assert.equal(graphParsed.format, "ogmr-graph/1.0.0");
    assert.equal("lexicon" in graphParsed, false);
    assert.equal("id" in graphParsed, false);

    // Hostile Object.prototype getters/setters on ALL NodeInfo, ChannelInfo, and InstanceInfo fields
    const hostileFields = [
      "id",
      "instanceId",
      "sourceNodeId",
      "firstNodeId",
      "nodeCount",
      "graph",
      "fromNodeId",
      "toNodeId",
      "exitKind",
      "weight",
      "bandwidth",
      "measureId",
      "conceptId",
      "threshold",
      "leak",
      "params",
    ] as const;

    let protoHits = 0;
    for (const prop of hostileFields) {
      Object.defineProperty(Object.prototype, prop, {
        configurable: true,
        get() {
          protoHits++;
          return "forged";
        },
        set() {
          protoHits++;
          throw new Error(`hostile Object.prototype.${prop} setter must never fire`);
        },
      });
    }

    const toRelease: Graph[] = [];
    try {
      const n0 = parent.getNodeAt(0);
      const n2 = parent.getNodeInfo(2);
      const ch0 = parent.getChannelAt(0);
      const instAt = parent.getInstanceAt(0);
      toRelease.push(instAt.graph);
      const instInfo = parent.getInstanceInfo(1);
      toRelease.push(instInfo.graph);

      assert.equal(protoHits, 0, "Object.prototype accessors must never fire on query objects");

      for (const k of ["id", "instanceId", "sourceNodeId", "measureId", "conceptId", "threshold", "leak", "params"]) {
        assert.equal(Object.hasOwn(n0, k), true, `NodeInfo missing own property '${k}'`);
        assert.equal(Object.hasOwn(n2, k), true, `NodeInfo missing own property '${k}'`);
      }
      for (const k of ["fromNodeId", "toNodeId", "exitKind", "instanceId", "weight", "bandwidth"]) {
        assert.equal(Object.hasOwn(ch0, k), true, `ChannelInfo missing own property '${k}'`);
      }
      for (const k of ["id", "firstNodeId", "nodeCount", "graph"]) {
        assert.equal(Object.hasOwn(instAt, k), true, `InstanceInfo missing own property '${k}'`);
        assert.equal(Object.hasOwn(instInfo, k), true, `InstanceInfo missing own property '${k}'`);
      }

      assert.equal(n2.id, 2);
      assert.equal(n2.instanceId, 1);
      assert.equal(n2.sourceNodeId, 1);
      assert.deepEqual(n2.params, [5]);
      assert.equal(ch0.instanceId, INSTANCE_ID_NONE);
      assert.equal(ch0.bandwidth, 12);
      assert.equal(instInfo.id, 1);
      assert.equal(instInfo.firstNodeId, 2);
      assert.equal(instInfo.nodeCount, 1);
      assert.ok(instInfo.graph instanceof Graph);
      assert.equal(instInfo.graph.getNodeCount(), 1);
      assert.equal(protoHits, 0);
    } finally {
      for (const g of toRelease) g.release();
      for (const prop of hostileFields) {
        delete (Object.prototype as Record<string, unknown>)[prop];
      }
    }
  });

  it("lowers internal channel bandwidth 0 to +Infinity and rejects negative/NaN bandwidth on direct and cross-instance GraphBuilder channels", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [mana] });
    using lex = lb.build();

    // Direct nodes on GraphBuilder: bandwidth 0 -> +Infinity; negative / NaN -> INVALID_ARGUMENT
    using gbDirect = new GraphBuilder(lex);
    const n1 = gbDirect.addNode({ measureId: mana });
    const n2 = gbDirect.addNode({ conceptId: sink });
    gbDirect.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: 0 });
    using directGraph = gbDirect.build();
    assert.equal(directGraph.getChannelAt(0).bandwidth, Infinity);
    assert.equal(directGraph.getEntryAt(0).topologyBandwidth, Infinity);

    assert.throws(
      () => gbDirect.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: -1 }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );
    assert.throws(
      () => gbDirect.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: Number.NaN }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );

    // Cross-instance channels on GraphBuilder: bandwidth 0 -> +Infinity; negative -> INVALID_ARGUMENT
    using gbA = new GraphBuilder(lex);
    gbA.addNode({ measureId: mana });
    using gA = gbA.build();

    using gbB = new GraphBuilder(lex);
    gbB.addNode({ conceptId: sink });
    using gB = gbB.build();

    using gbComposed = new GraphBuilder(lex);
    const i1 = gbComposed.addInstance(gA);
    const i2 = gbComposed.addInstance(gB);
    const fromId = gbComposed.getInstanceNode(i1, 1);
    const toId = gbComposed.getInstanceNode(i2, 1);
    gbComposed.addChannel({
      fromNodeId: fromId,
      toNodeId: toId,
      weight: 1,
      bandwidth: 0,
    });
    using composedGraph = gbComposed.build();
    assert.equal(composedGraph.getChannelAt(0).bandwidth, Infinity);
    assert.equal(composedGraph.getEntryAt(0).topologyBandwidth, Infinity);

    assert.throws(
      () =>
        gbComposed.addChannel({
          fromNodeId: fromId,
          toNodeId: toId,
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

  it("shares one stateless 10-callback Adapter across worlds, supports dynamic world swap, x_in _|_ x_out isolation, step(0), cancel, reentrancy, and exception safety", () => {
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
    using gb = new GraphBuilder(lex);
    const n1 = gb.addNode({ measureId: mana });
    const n2 = gb.addNode({ conceptId: beam }); // auto-inherits mana
    const n3 = gb.addNode({ conceptId: flowFx });
    const n4 = gb.addNode({ conceptId: hitFx });
    gb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: 10 });
    gb.addChannel({ fromNodeId: n2, toNodeId: n3, exitKind: ExitKind.FLOW, weight: 0.4, bandwidth: 10 });
    gb.addChannel({ fromNodeId: n2, toNodeId: n4, exitKind: ExitKind.MATCH, weight: 1.0, bandwidth: Infinity });
    using graph = gb.build();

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
    using gbPulse = new GraphBuilder(lex);
    const pIn = gbPulse.addNode({ measureId: fire, threshold: 100 });
    const pCar = gbPulse.addNode({ conceptId: carrier });
    const pBurst = gbPulse.addNode({ conceptId: burst });
    gbPulse.addChannel({ fromNodeId: pIn, toNodeId: pCar, weight: 1 });
    gbPulse.addChannel({ fromNodeId: pCar, toNodeId: pBurst, exitKind: ExitKind.REST, weight: 0.75 });
    using graphPulse = gbPulse.build();

    // Graph B (CONTINUOUS): IN -> carrier (no LIF!) --REST(w=0.75)--> burst
    using gbCont = new GraphBuilder(lex);
    const cIn = gbCont.addNode({ measureId: fire });
    const cCar = gbCont.addNode({ conceptId: carrier });
    const cBurst = gbCont.addNode({ conceptId: burst });
    gbCont.addChannel({ fromNodeId: cIn, toNodeId: cCar, weight: 1 });
    gbCont.addChannel({ fromNodeId: cCar, toNodeId: cBurst, exitKind: ExitKind.REST, weight: 0.75 });
    using graphCont = gbCont.build();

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

    using gb = new GraphBuilder(lex);
    const nIn = gb.addNode({ measureId: mana });
    const nGate = gb.addNode({ conceptId: gate });
    const nRest = gb.addNode({ conceptId: restSink });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nGate, weight: 1 });
    gb.addChannel({ fromNodeId: nGate, toNodeId: nRest, exitKind: ExitKind.REST, weight: 1 });
    using graph = gb.build();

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

    using gb = new GraphBuilder(lex);
    const in1 = gb.addNode({ measureId: mana });
    const in2 = gb.addNode({ measureId: fire });
    const lif = gb.addNode({ measureId: fire, threshold: 10 });
    const out = gb.addNode({ conceptId: sinkConcept });
    gb.addChannel({ fromNodeId: in1, toNodeId: lif, weight: 1 });
    gb.addChannel({ fromNodeId: in2, toNodeId: lif, weight: 1 });
    gb.addChannel({ fromNodeId: lif, toNodeId: out, weight: 1 });
    using graph = gb.build();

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
    using gb = new GraphBuilder(lex);
    const in1 = gb.addNode({ measureId: mana });
    const in2 = gb.addNode({ measureId: fire });
    const lif = gb.addNode({ measureId: fire, threshold: 10 });
    const out = gb.addNode({ conceptId: sinkConcept });
    gb.addChannel({ fromNodeId: in1, toNodeId: lif, weight: 1, bandwidth: Infinity });
    gb.addChannel({ fromNodeId: in2, toNodeId: lif, weight: 1, bandwidth: Infinity });
    gb.addChannel({ fromNodeId: lif, toNodeId: out, weight: 1, bandwidth: Infinity });
    using graph = gb.build();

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

    using gb = new GraphBuilder(lex);
    const in1 = gb.addNode({ measureId: mana });
    const in2 = gb.addNode({ measureId: fire });
    const lif = gb.addNode({ measureId: fire, threshold: 10 });
    const nAct = gb.addNode({ conceptId: act });
    const nHit = gb.addNode({ conceptId: hit });
    gb.addChannel({ fromNodeId: in1, toNodeId: lif, weight: 1, bandwidth: Infinity });
    gb.addChannel({ fromNodeId: in2, toNodeId: lif, weight: 1, bandwidth: Infinity });
    gb.addChannel({ fromNodeId: lif, toNodeId: nAct, weight: 1, bandwidth: Infinity });
    gb.addChannel({ fromNodeId: nAct, toNodeId: nHit, exitKind: ExitKind.MATCH, weight: 1, bandwidth: Infinity });
    using graph = gb.build();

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

    // Choice 2A: optional "id" omitted is valid for an anonymous Lexicon
    lb.loadJson(JSON.stringify({ format: "ogmr-lexicon/1.0.0" }));
    using emptyLex = lb.build();
    assert.equal(emptyLex.getMeasureCount(), 0);

    // Missing required field ("format" at root, and "name" on measure item)
    assert.throws(
      () => lb.loadJson(JSON.stringify({})),
      (err: unknown) =>
        err instanceof OgmrError &&
        err.jsonError !== undefined &&
        err.jsonError.code === JsonErrorCode.MISSING_FIELD,
    );
    assert.throws(
      () => lb.loadJson(JSON.stringify({ format: "ogmr-lexicon/1.0.0", measures: [{}] })),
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
/* 5. Full Spec Conformance Vectors: 18 Lexicon + 27 Graph                   */
/* ========================================================================= */

interface LexiconDoc {
  id?: string;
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

interface GraphExpectedSummary {
  nodeCount: number;
  channelCount: number;
  entryCount: number;
  instanceCount: number;
  executable: boolean;
}

interface GraphExpectedEntry {
  measure: string;
  topologyBandwidth: number | null;
}

interface GraphValidVector {
  name: string;
  lexiconId: string;
  expected: GraphExpectedSummary;
  expectedInEntries?: GraphExpectedEntry[];
  graph: Record<string, unknown>;
}

interface GraphInvalidVector {
  name: string;
  lexiconId: string;
  expectStage: "LOAD" | "EXECUTION_CREATE";
  expectStatus: keyof typeof Status;
  expectJsonError?: keyof typeof JsonErrorCode;
  expectValidationError?: keyof typeof ValidationErrorCode;
  graph: Record<string, unknown>;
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
    assert.ok(doc.id, "Prerequisite lexicon must define a non-empty id");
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

  it("loads and verifies all 18 Lexicon vectors (8 valid + 10 invalid)", () => {
    assert.equal(lexVectors.valid.length, 8);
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

        // Lossless dumpJson round-trip (Choice 2A: omits optional "id")
        const dumped = lex.dumpJson();
        const parsedDump = JSON.parse(dumped) as Record<string, unknown>;
        assert.equal("id" in parsedDump, false, `${vec.name}: Choice 2A dumpJson must omit id`);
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

  it("loads and verifies all 27 Graph vectors (12 valid + 15 invalid)", () => {
    assert.equal(graphVectors.valid.length, 12);
    assert.equal(graphVectors.invalid.length, 15);

    using ctx = new Context();
    const lexMap = buildPrereqLexicons(ctx, graphVectors.lexicons);

    using ab = new AdapterBuilder<undefined>(ctx);
    ab.setInChannelStep(() => {})
      .setOutChannelOpen(() => {})
      .setOutChannelPulse(() => {})
      .setOutChannelStream(() => {})
      .setOutChannelClose(() => {});
    using noopAdapter = ab.build();

    try {
      const verifyValidGraphVector = (vec: GraphValidVector): void => {
        const lex = lexMap.get(vec.lexiconId);
        assert.ok(lex, `${vec.name}: unknown lexicon '${vec.lexiconId}'`);

        using gb = new GraphBuilder(lex);
        gb.loadJson(JSON.stringify(vec.graph));
        using graph = gb.build();

        assert.equal(graph.getNodeCount(), vec.expected.nodeCount, `${vec.name}: nodeCount`);
        assert.equal(graph.getChannelCount(), vec.expected.channelCount, `${vec.name}: channelCount`);
        assert.equal(graph.getEntryCount(), vec.expected.entryCount, `${vec.name}: entryCount`);
        assert.equal(graph.getInstanceCount(), vec.expected.instanceCount, `${vec.name}: instanceCount`);

        const expectedEntries = vec.expectedInEntries;
        if (expectedEntries !== undefined) {
          assert.equal(graph.getEntryCount(), expectedEntries.length, `${vec.name}: entries`);
          for (let i = 0; i < expectedEntries.length; i++) {
            const exp: GraphExpectedEntry = expectedEntries[i]!;
            const got = graph.getEntryAt(i);
            assert.equal(got.measureId, lex.findMeasure(exp.measure), `${vec.name}: entry[${i}] measure`);
            approxEqual(
              got.topologyBandwidth,
              exp.topologyBandwidth === null ? Infinity : exp.topologyBandwidth,
            );
          }
        }

        if (vec.expected.executable) {
          using exec = new Execution(graph, noopAdapter);
          assert.equal(exec.getState(), ExecutionState.ACTIVE, `${vec.name}: executable`);
        } else {
          assert.throws(
            () => new Execution(graph, noopAdapter),
            (err: unknown) => err instanceof OgmrError && err.status === Status.VALIDATION_FAILED,
            `${vec.name}: expected 0-entry graph to fail Execution creation`,
          );
        }

        // Lossless flat dumpJson round-trip (Choice 2A: omits "lexicon" and "id")
        const dumped = graph.dumpJson();
        const parsedDump = JSON.parse(dumped) as Record<string, unknown>;
        assert.equal(parsedDump.format, "ogmr-graph/1.0.0", `${vec.name}: dump format`);
        assert.equal("lexicon" in parsedDump, false, `${vec.name}: dump must omit lexicon`);
        assert.equal("id" in parsedDump, false, `${vec.name}: dump must omit id`);

        using gbRt = new GraphBuilder(lex);
        gbRt.loadJson(dumped);
        using graphRt = gbRt.build();
        assert.equal(graphRt.getNodeCount(), graph.getNodeCount(), `${vec.name}: RT nodes`);
        assert.equal(graphRt.getChannelCount(), graph.getChannelCount(), `${vec.name}: RT channels`);
        assert.equal(graphRt.getEntryCount(), graph.getEntryCount(), `${vec.name}: RT entries`);
      };

      for (const vec of graphVectors.valid) {
        verifyValidGraphVector(vec);
      }

      // Regression (N-02): schema-valid non-executable vector omitting optional `expectedInEntries`
      // must be processed cleanly without throwing TypeError (matching vectors.schema.json & gtest).
      const nonExecBase = graphVectors.valid.find((v) => !v.expected.executable);
      assert.ok(nonExecBase, "Expected at least one non-executable valid graph vector");
      const omittedEntriesVec: GraphValidVector = {
        name: `${nonExecBase.name}__omitted_expectedInEntries`,
        lexiconId: nonExecBase.lexiconId,
        expected: nonExecBase.expected,
        graph: nonExecBase.graph,
      };
      assert.equal(omittedEntriesVec.expectedInEntries, undefined);
      verifyValidGraphVector(omittedEntriesVec);

      for (const vec of graphVectors.invalid) {
        const lex = lexMap.get(vec.lexiconId);
        assert.ok(lex, `${vec.name}: unknown lexicon '${vec.lexiconId}'`);

        if (vec.expectStage === "EXECUTION_CREATE") {
          using gb = new GraphBuilder(lex);
          gb.loadJson(JSON.stringify(vec.graph));
          using graph = gb.build();
          assert.equal(graph.getEntryCount(), 0, `${vec.name}: expected 0-entry reusable graph`);
          assert.throws(
            () => new Execution(graph, noopAdapter),
            (err: unknown) => err instanceof OgmrError && err.status === Status[vec.expectStatus],
            `Expected invalid graph vector '${vec.name}' to fail at EXECUTION_CREATE with ${vec.expectStatus}`,
          );
        } else {
          let caught: OgmrError | undefined;
          assert.throws(
            () => {
              using gb = new GraphBuilder(lex);
              gb.loadJson(JSON.stringify(vec.graph));
              using _graph = gb.build();
            },
            (err: unknown) => {
              if (err instanceof OgmrError) caught = err;
              return err instanceof OgmrError && err.status === Status[vec.expectStatus];
            },
            `Expected invalid graph vector '${vec.name}' to fail at LOAD with ${vec.expectStatus}`,
          );
          if (vec.expectJsonError) {
            assert.equal(
              caught?.jsonError?.code,
              JsonErrorCode[vec.expectJsonError],
              `${vec.name}: expected jsonError ${vec.expectJsonError}`,
            );
          }
          if (vec.expectValidationError) {
            assert.equal(
              caught?.validationError?.code,
              ValidationErrorCode[vec.expectValidationError],
              `${vec.name}: expected validationError ${vec.expectValidationError}`,
            );
          }
        }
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

    using gb = new GraphBuilder(lex);
    const n1 = gb.addNode({ measureId: mana });
    const n2 = gb.addNode({ conceptId: sink });
    gb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: Infinity });
    using graph = gb.build();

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
        })
        .setCancelResidual(() => {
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

    using gb = new GraphBuilder(lex);
    const n1 = gb.addNode({ measureId: mana });
    const n2 = gb.addNode({ conceptId: sink });
    gb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1, bandwidth: Infinity });
    using graph = gb.build();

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

    using gb = new GraphBuilder(lex);
    gb.addNode({ measureId: mana });
    using graph = gb.build();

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

    // 2. Reentrant getter releasing graphs[0].graph during graphBuilder.loadJson
    {
      using lb = new LexiconBuilder(ctx);
      const fire = lb.addMeasure("fire");
      using lex = lb.build();

      using gbA = new GraphBuilder(lex);
      gbA.addNode({ measureId: fire });
      const graphA = gbA.build();

      using gbB = new GraphBuilder(lex);
      gbB.addNode({ measureId: fire });
      using graphB = gbB.build();

      const graphJson = JSON.stringify({
        format: "ogmr-graph/1.0.0",
        instances: [
          { graph: "g.a", name: "a" },
          { graph: "g.b", name: "b" },
        ],
        channels: [
          {
            from: { instance: "a", node: 1 },
            to: { instance: "b", node: 1 },
            weight: 1,
          },
        ],
      });

      const reentrantGraphs = [
        { name: "g.a", graph: graphA },
        {
          get name(): string {
            graphA.release();
            return "g.b";
          },
          graph: graphB,
        },
      ];

      using gb = new GraphBuilder(lex);
      try {
        assert.throws(
          () => gb.loadJson(graphJson, reentrantGraphs),
          (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
        );
      } finally {
        graphA.release();
      }
    }

    // 3. Hostile Object.prototype.name accessor cannot intercept createConceptInfoObject,
    //    and reentrant Array.prototype[0] setter calling lex.release() mid-conversion stays UAF-safe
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

      let objProtoHits = 0;
      let arrayArmed = true;
      Object.defineProperty(Object.prototype, "name", {
        configurable: true,
        get() {
          objProtoHits++;
          return "forged";
        },
        set() {
          objProtoHits++;
          throw new Error("Object.prototype.name setter must never fire");
        },
      });
      Object.defineProperty(Array.prototype, "0", {
        configurable: true,
        set(val: unknown) {
          if (arrayArmed) {
            arrayArmed = false;
            lex.release();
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
        const info = lex.getConceptInfo(cid);
        assert.equal(objProtoHits, 0, "Object.prototype.name accessor must not intercept own data property");
        assert.equal(arrayArmed, false, "Array.prototype[0] setter must have fired mid-conversion");
        assert.equal(Object.hasOwn(info, "name"), true);
        assert.equal(info.name, "combo");
        assert.deepEqual(info.allowedMeasures, [fire, ice]);
        assert.deepEqual(info.params, [
          { name: "first_param", min: 0, max: 10 },
          { name: "second_param", min: -5, max: 5 },
        ]);
      } finally {
        delete (Array.prototype as unknown as Record<string, unknown>)["0"];
        delete (Object.prototype as Record<string, unknown>).name;
        lex.release();
      }
    }

    // 4. Reentrant Array.prototype[0] setter calling graph.release() mid-createNodeInfoObject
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

      using gb = new GraphBuilder(lex);
      gb.addNode({ measureId: fire, conceptId: cid, params: [12.5, 37.5] });
      const graph = gb.build();

      let armed = true;
      Object.defineProperty(Array.prototype, "0", {
        configurable: true,
        set(val: unknown) {
          if (armed) {
            armed = false;
            graph.release();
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
        const info = graph.getNodeAt(0);
        assert.equal(armed, false, "setter must have fired mid-conversion");
        assert.equal(info.id, 1);
        assert.deepEqual(info.params, [12.5, 37.5]);
      } finally {
        delete (Array.prototype as unknown as Record<string, unknown>)["0"];
        graph.release();
      }
    }
  });

  it("rejects out-of-range exitKind and stepMode (0xFFFFFFFF) cleanly with INVALID_ARGUMENT", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    using lex = lb.build();

    using gbDirect = new GraphBuilder(lex);
    const n1 = gbDirect.addNode({ measureId: mana });
    const n2 = gbDirect.addNode({ measureId: mana });

    assert.throws(
      () =>
        gbDirect.addChannel({
          fromNodeId: n1,
          toNodeId: n2,
          exitKind: 0xffffffff as ExitKind,
          weight: 1,
        }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );

    using gbSingle = new GraphBuilder(lex);
    gbSingle.addNode({ measureId: mana });
    using graph = gbSingle.build();

    using gb = new GraphBuilder(lex);
    const i1 = gb.addInstance(graph);
    const i2 = gb.addInstance(graph);
    assert.throws(
      () =>
        gb.addChannel({
          fromNodeId: gb.getInstanceNode(i1, 1),
          toNodeId: gb.getInstanceNode(i2, 1),
          exitKind: 0xffffffff as ExitKind,
          weight: 1,
        }),
      (err: unknown) => err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT,
    );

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

        using gb = new GraphBuilder(lex);
        const nIn = gb.addNode({ measureId: m });
        const nHold = gb.addNode({ measureId: m, conceptId: cHold });
        gb.addChannel({ fromNodeId: nIn, toNodeId: nHold, exitKind: ExitKind.NONE, weight: 1 });
        if (wiredRest) {
          const nRest = gb.addNode({ measureId: m, conceptId: cRest });
          gb.addChannel({ fromNodeId: nHold, toNodeId: nRest, exitKind: ExitKind.REST, weight: 1 });
        }
        using graph = gb.build();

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

    using gb = new GraphBuilder(lex);
    const nIn = gb.addNode({ measureId: mana });
    const nSink = gb.addNode({ conceptId: sink });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nSink, weight: 1 });
    using graph = gb.build();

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

    using gb = new GraphBuilder(lex);
    const nIn = gb.addNode({ measureId: mana });
    const nA = gb.addNode({ conceptId: holdA });
    const nB = gb.addNode({ conceptId: holdB });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nA, weight: 0.5 });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nB, weight: 0.5 });
    using graph = gb.build();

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

    using gb = new GraphBuilder(lex);
    const nIn = gb.addNode({ measureId: mana });
    const nFirst = gb.addNode({ conceptId: first });
    const nSecond = gb.addNode({ conceptId: second });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nFirst, weight: 0.5 });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nSecond, weight: 0.5 });
    using graph = gb.build();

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

  it("populates DiagnosticInfo.sourceTag, InChannelOpenInfo.entryIndex/entryCount, canonical OutChannel info keys, and ExecutionHandle polymorphism", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const fire = lb.addMeasure("fire");
    lb.addConversion(mana, fire, 1, 0);
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [fire] });
    using lex = lb.build();

    // Two-entry graph:
    //   IN(mana) --(w=1, B=20)--> LIF(fire, threshold=5) --> OUT(sink, PULSE)
    //   IN(fire) --(w=0.5, B=30)--> LIF(fire, threshold=5)
    //   IN(fire) --(w=0.5, B=30)--> OUT(sink, CONTINUOUS)
    using gb = new GraphBuilder(lex);
    const in1 = gb.addNode({ measureId: mana });
    const in2 = gb.addNode({ measureId: fire });
    const lif = gb.addNode({ measureId: fire, threshold: 5 });
    const outPulse = gb.addNode({ conceptId: sink });
    const outStream = gb.addNode({ conceptId: sink });
    gb.addChannel({ fromNodeId: in1, toNodeId: lif, weight: 1, bandwidth: 20 });
    gb.addChannel({ fromNodeId: in2, toNodeId: lif, weight: 0.5, bandwidth: 30 });
    gb.addChannel({ fromNodeId: in2, toNodeId: outStream, weight: 0.5, bandwidth: 30 });
    gb.addChannel({ fromNodeId: lif, toNodeId: outPulse, weight: 1 });
    using graph = gb.build();
    assert.equal(graph.getEntryCount(), 2);

    interface TagWorldA {
      readonly kind: "A";
      opens: Array<{ entryIndex: number; entryCount: number; measureId: number; sourceTag: bigint }>;
      diags: DiagnosticInfo[];
      pulseKeys: string[] | null;
      streamKeys: string[] | null;
    }

    interface TagWorldB {
      readonly kind: "B";
      diags: DiagnosticInfo[];
    }

    using abA = new AdapterBuilder<TagWorldA>(ctx);
    abA
      .setInChannelOpen((w, info, channelOpenCtx) => {
        w.opens.push({
          entryIndex: info.entryIndex,
          entryCount: info.entryCount,
          measureId: info.measureId,
          sourceTag: info.sourceTag,
        });
        if (info.entryIndex === 0) {
          channelOpenCtx.setBandwidth(-5); // triggers BANDWIDTH_CLAMPED with execution sourceTag
        }
      })
      .setInChannelStep((_w, info, inChannelCtx) => {
        if (info.measureId === fire) {
          inChannelCtx.supply(12);
        }
        inChannelCtx.close();
      })
      .setOutChannelOpen(() => {})
      .setOutChannelPulse((w, info, outChannelCtx) => {
        if (info.conceptId === sink && outChannelCtx) {
          w.pulseKeys = Object.keys(info).sort();
          outChannelCtx.consume(info.budget);
        }
      })
      .setOutChannelStream((w, info, outChannelCtx) => {
        if (info.conceptId === sink && outChannelCtx) {
          w.streamKeys = Object.keys(info).sort();
          outChannelCtx.consume(info.budget);
        }
      })
      .setOutChannelClose(() => {})
      .setDiagnostic((w, diag) => {
        w.diags.push(diag);
      });
    using adpA = abA.build();

    using abB = new AdapterBuilder<TagWorldB>(ctx);
    abB
      .setInChannelStep((_w, _info, inChannelCtx) => {
        inChannelCtx.supply(-2); // triggers SUPPLIED_CLAMPED with default sourceTag 0n
        inChannelCtx.close();
      })
      .setOutChannelOpen(() => {})
      .setOutChannelPulse(() => {})
      .setOutChannelStream(() => {})
      .setOutChannelClose(() => {})
      .setDiagnostic((w, diag) => {
        w.diags.push(diag);
      });
    using adpB = abB.build();

    const expectedTag = 0x123456789abcdefn;
    const execA = new Execution(graph, adpA, { sourceTag: expectedTag });
    const execB = new Execution(graph, adpB);

    // ExecutionHandle allows heterogeneous Execution<WorldA> / Execution<WorldB> storage
    const handles: ExecutionHandle[] = [execA, execB];
    assert.deepEqual(
      handles.map((h) => h.getState()),
      [ExecutionState.ACTIVE, ExecutionState.ACTIVE],
    );

    const worldA: TagWorldA = { kind: "A", opens: [], diags: [], pulseKeys: null, streamKeys: null };
    const worldB: TagWorldB = { kind: "B", diags: [] };
    try {
      execA.step(1.0, worldA);
      execB.step(1.0, worldB);

      assert.equal(execA.getState(), ExecutionState.FINISHED);
      assert.equal(execB.getState(), ExecutionState.FINISHED);

      // Verify 2-entry canonical entryIndex / entryCount match graph.getEntryAt(i)
      assert.equal(worldA.opens.length, 2);
      assert.deepEqual(
        worldA.opens.map((o) => [o.entryIndex, o.entryCount, o.measureId, o.sourceTag]),
        [
          [0, 2, graph.getEntryAt(0).measureId, expectedTag],
          [1, 2, graph.getEntryAt(1).measureId, expectedTag],
        ],
      );

      // Verify DiagnosticInfo.sourceTag matches explicit BigInt tag and default 0n
      assert.ok(worldA.diags.length >= 1);
      assert.ok(worldA.diags.some((d) => d.code === DiagnosticCode.BANDWIDTH_CLAMPED));
      assert.ok(worldA.diags.every((d) => d.sourceTag === expectedTag));

      assert.ok(worldB.diags.length >= 1);
      assert.ok(worldB.diags.some((d) => d.code === DiagnosticCode.SUPPLIED_CLAMPED));
      assert.ok(worldB.diags.every((d) => d.sourceTag === 0n));

      // Verify exact canonical OutChannelPulseInfo & OutChannelStreamInfo key sets
      assert.deepEqual(worldA.pulseKeys, [
        "budget",
        "channelId",
        "conceptId",
        "inLocus",
        "measureId",
        "outLocus",
        "params",
        "sourceTag",
      ]);
      assert.deepEqual(worldA.streamKeys, [
        "budget",
        "channelId",
        "conceptId",
        "dTau",
        "inLocus",
        "measureId",
        "outLocus",
        "params",
        "sourceTag",
      ]);
    } finally {
      for (const h of handles) h.release();
    }
  });

  it("accepts 0.1+0.1+0.8 and 10x0.1 weights via 1-ULP projection and reports structured ValidationError on EXIT_WEIGHT_OVERFLOW", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [mana] });
    using lex = lb.build();

    // 1. 0.1 + 0.1 + 0.8 compiles cleanly via 1-ULP downward projection
    {
      using gb = new GraphBuilder(lex);
      const nIn = gb.addNode({ measureId: mana });
      for (const w of [0.1, 0.1, 0.8]) {
        const dst = gb.addNode({ conceptId: sink });
        gb.addChannel({ fromNodeId: nIn, toNodeId: dst, weight: w });
      }
      using g = gb.build();
      assert.equal(g.getEntryCount(), 1);
      assert.equal(gb.getLastError().code, ValidationErrorCode.NONE);
    }

    // 2. 10 x 0.1 compiles cleanly via 1-ULP downward projection
    {
      using gb = new GraphBuilder(lex);
      const nIn = gb.addNode({ measureId: mana });
      for (let i = 0; i < 10; i++) {
        const dst = gb.addNode({ conceptId: sink });
        gb.addChannel({ fromNodeId: nIn, toNodeId: dst, weight: 0.1 });
      }
      using g = gb.build();
      assert.equal(g.getEntryCount(), 1);
      assert.equal(gb.getLastError().code, ValidationErrorCode.NONE);
    }

    // 3. 0.6 + 0.5 fails with EXIT_WEIGHT_OVERFLOW + exact nodeId, exitKind, and value > 1.0
    {
      using gb = new GraphBuilder(lex);
      const nIn = gb.addNode({ measureId: mana });
      const d1 = gb.addNode({ conceptId: sink });
      const d2 = gb.addNode({ conceptId: sink });
      gb.addChannel({ fromNodeId: nIn, toNodeId: d1, weight: 0.6 });
      gb.addChannel({ fromNodeId: nIn, toNodeId: d2, weight: 0.5 });

      let caught: unknown;
      assert.throws(() => gb.build(), (err: unknown) => {
        caught = err;
        return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
      });
      const err = caught as OgmrError;
      assert.ok(err.message.includes("EXIT_WEIGHT_OVERFLOW"), `unexpected message: ${err.message}`);
      assert.ok(err.validationError !== undefined);
      assert.equal(err.validationError.code, ValidationErrorCode.EXIT_WEIGHT_OVERFLOW);
      assert.equal(err.validationError.nodeId, nIn);
      assert.equal(err.validationError.exitKind, ExitKind.NONE);
      assert.ok(err.validationError.value > 1.0);
      assert.deepEqual(gb.getLastError(), err.validationError);
    }
  });

  it("populates ValidationError and getLastError() accurately for EMPTY_GRAPH, ARBITRAGE_CYCLE, ZERO_LATENCY_CYCLE, and UNREACHABLE_CONVERSION", () => {
    using ctx = new Context();

    // 1. ARBITRAGE_CYCLE on LexiconBuilder.build() and LexiconBuilder.loadJson()
    {
      using lb = new LexiconBuilder(ctx);
      const a = lb.addMeasure("arb_a");
      const b = lb.addMeasure("arb_b");
      lb.addConversion(a, b, 2.0, 0.0);
      lb.addConversion(b, a, 1.0, 0.0);

      let caught: unknown;
      assert.throws(() => lb.build(), (err: unknown) => {
        caught = err;
        return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
      });
      const err = caught as OgmrError;
      assert.ok(err.message.includes("ARBITRAGE_CYCLE"));
      assert.equal(err.validationError?.code, ValidationErrorCode.ARBITRAGE_CYCLE);
      assert.deepEqual(lb.getLastError(), err.validationError);

      // Also via loadJson()
      using lbJson = new LexiconBuilder(ctx);
      const arbJson = JSON.stringify({
        format: "ogmr-lexicon/1.0.0",
        id: "arb.valerr",
        measures: [{ name: "ja" }, { name: "jb" }],
        conversions: [
          { from: "ja", to: "jb", rate: 2 },
          { from: "jb", to: "ja", rate: 1 },
        ],
      });
      let caughtJson: unknown;
      assert.throws(() => lbJson.loadJson(arbJson), (err2: unknown) => {
        caughtJson = err2;
        return err2 instanceof OgmrError && err2.status === Status.VALIDATION_FAILED;
      });
      const errJson = caughtJson as OgmrError;
      assert.equal(errJson.jsonError?.code, JsonErrorCode.VALIDATION_FAILED);
      assert.equal(errJson.validationError?.code, ValidationErrorCode.ARBITRAGE_CYCLE);
      assert.deepEqual(lbJson.getLastError(), errJson.validationError);
    }

    // Shared clean lexicon with two disconnected measures (mA, mB) for graph validation tests
    using lbClean = new LexiconBuilder(ctx);
    const mA = lbClean.addMeasure("m_a");
    const mB = lbClean.addMeasure("m_b");
    using lex = lbClean.build();
    assert.equal(lbClean.getLastError().code, ValidationErrorCode.NONE);

    // 2. EMPTY_GRAPH on empty GraphBuilder.build(), while a non-empty 0-entry graph succeeds at build()
    //    and fails only at Execution creation
    {
      using gbEmpty = new GraphBuilder(lex);
      let caught: unknown;
      assert.throws(() => gbEmpty.build(), (err: unknown) => {
        caught = err;
        return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
      });
      const err = caught as OgmrError;
      assert.ok(err.message.includes("EMPTY_GRAPH"));
      assert.equal(err.validationError?.code, ValidationErrorCode.EMPTY_GRAPH);
      assert.deepEqual(gbEmpty.getLastError(), err.validationError);

      // Contractive 2-node cycle: valid non-empty 0-entry reusable Graph, rejected at Execution create
      using gbCycle = new GraphBuilder(lex);
      const n1 = gbCycle.addNode({ measureId: mA, threshold: 5 });
      const n2 = gbCycle.addNode({ measureId: mA, threshold: 5 });
      gbCycle.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 0.5 });
      gbCycle.addChannel({ fromNodeId: n2, toNodeId: n1, weight: 0.5 });
      using gCycle = gbCycle.build();
      assert.equal(gCycle.getEntryCount(), 0);
      assert.equal(gbCycle.getLastError().code, ValidationErrorCode.NONE);

      using ab = new AdapterBuilder<undefined>(ctx);
      ab.setInChannelStep(() => {})
        .setOutChannelOpen(() => {})
        .setOutChannelPulse(() => {})
        .setOutChannelStream(() => {})
        .setOutChannelClose(() => {});
      using noopAdapter = ab.build();
      assert.throws(
        () => new Execution(gCycle, noopAdapter),
        (err2: unknown) => err2 instanceof OgmrError && err2.status === Status.VALIDATION_FAILED,
      );
    }

    // 3. ZERO_LATENCY_CYCLE on GraphBuilder.build()
    {
      using gb = new GraphBuilder(lex);
      const nIn = gb.addNode({ measureId: mA });
      const n1 = gb.addNode({ measureId: mA });
      const n2 = gb.addNode({ measureId: mA });
      gb.addChannel({ fromNodeId: nIn, toNodeId: n1, weight: 1 });
      gb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1 });
      gb.addChannel({ fromNodeId: n2, toNodeId: n1, weight: 1 });

      let caught: unknown;
      assert.throws(() => gb.build(), (err: unknown) => {
        caught = err;
        return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
      });
      const err = caught as OgmrError;
      assert.ok(err.message.includes("ZERO_LATENCY_CYCLE"));
      assert.equal(err.validationError?.code, ValidationErrorCode.ZERO_LATENCY_CYCLE);
      assert.deepEqual(gb.getLastError(), err.validationError);
    }

    // 4. UNREACHABLE_CONVERSION on direct and cross-instance GraphBuilder.build()
    {
      using gb = new GraphBuilder(lex);
      const n1 = gb.addNode({ measureId: mA });
      const n2 = gb.addNode({ measureId: mB });
      gb.addChannel({ fromNodeId: n1, toNodeId: n2, weight: 1 });

      let caught: unknown;
      assert.throws(() => gb.build(), (err: unknown) => {
        caught = err;
        return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
      });
      const err = caught as OgmrError;
      assert.ok(err.message.includes("UNREACHABLE_CONVERSION"));
      assert.equal(err.validationError?.code, ValidationErrorCode.UNREACHABLE_CONVERSION);
      assert.equal(err.validationError?.measureId, mA);
      assert.equal(err.validationError?.toMeasureId, mB);
      assert.deepEqual(gb.getLastError(), err.validationError);

      // Cross-instance UNREACHABLE_CONVERSION via GraphBuilder.build()
      using gbSrc = new GraphBuilder(lex);
      gbSrc.addNode({ measureId: mA });
      using gSrc = gbSrc.build();

      using gbDst = new GraphBuilder(lex);
      gbDst.addNode({ measureId: mB });
      using gDst = gbDst.build();

      using gbComp = new GraphBuilder(lex);
      const iSrc = gbComp.addInstance(gSrc);
      const iDst = gbComp.addInstance(gDst);
      gbComp.addChannel({
        fromNodeId: gbComp.getInstanceNode(iSrc, 1),
        toNodeId: gbComp.getInstanceNode(iDst, 1),
        weight: 1,
      });

      let caughtGb: unknown;
      assert.throws(() => gbComp.build(), (err2: unknown) => {
        caughtGb = err2;
        return err2 instanceof OgmrError && err2.status === Status.VALIDATION_FAILED;
      });
      const errGb = caughtGb as OgmrError;
      assert.equal(errGb.validationError?.code, ValidationErrorCode.UNREACHABLE_CONVERSION);
      assert.equal(errGb.validationError?.measureId, mA);
      assert.equal(errGb.validationError?.toMeasureId, mB);
      assert.deepEqual(gbComp.getLastError(), errGb.validationError);
    }
  });

  it("clears stale builder validationError across mutators/JSON syntax errors, attaches NOT_FOUND validationError, and reports missing named params", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const freeConcept = lb.addConcept({ name: "free_concept" });
    const contactId = lb.addConcept({
      name: "contact",
      allowedMeasures: [mana],
      params: [
        { name: "mode", min: 0, max: 10 },
        { name: "gain", min: 0, max: 10 },
      ],
    });
    using lex = lb.build();

    // 1. Invalid exitKind -> then invalid weight (2.0): second error must have validationError === undefined & getLastError() === NONE
    {
      using gb = new GraphBuilder(lex);
      const n1 = gb.addNode({ measureId: mana });
      const n2 = gb.addNode({ measureId: mana });

      let firstErr: OgmrError | undefined;
      assert.throws(
        () =>
          gb.addChannel({
            fromNodeId: n1,
            toNodeId: n2,
            exitKind: ExitKind.FLOW,
            weight: 1.0,
          }),
        (err: unknown) => {
          if (err instanceof OgmrError) firstErr = err;
          return err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT;
        },
      );
      assert.equal(firstErr?.validationError?.code, ValidationErrorCode.INVALID_EXIT_KIND);
      assert.equal(gb.getLastError().code, ValidationErrorCode.INVALID_EXIT_KIND);

      let secondErr: OgmrError | undefined;
      assert.throws(
        () =>
          gb.addChannel({
            fromNodeId: n1,
            toNodeId: n2,
            exitKind: ExitKind.NONE,
            weight: 2.0,
          }),
        (err: unknown) => {
          if (err instanceof OgmrError) secondErr = err;
          return err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT;
        },
      );
      assert.equal(secondErr?.validationError, undefined);
      assert.equal(gb.getLastError().code, ValidationErrorCode.NONE);
    }

    // 2. Empty GraphBuilder.build() (EMPTY_GRAPH) -> then gb.loadJson("{") must clear validationError & lastError
    {
      using gb = new GraphBuilder(lex);
      let buildErr: OgmrError | undefined;
      assert.throws(
        () => gb.build(),
        (err: unknown) => {
          if (err instanceof OgmrError) buildErr = err;
          return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
        },
      );
      assert.equal(buildErr?.validationError?.code, ValidationErrorCode.EMPTY_GRAPH);
      assert.equal(gb.getLastError().code, ValidationErrorCode.EMPTY_GRAPH);

      let syntaxErr: OgmrError | undefined;
      assert.throws(
        () => gb.loadJson("{"),
        (err: unknown) => {
          if (err instanceof OgmrError) syntaxErr = err;
          return err instanceof OgmrError && err.jsonError?.code === JsonErrorCode.SYNTAX;
        },
      );
      assert.equal(syntaxErr?.validationError, undefined);
      assert.equal(gb.getLastError().code, ValidationErrorCode.NONE);
    }

    // 3. Arbitrage LexiconBuilder.build() (ARBITRAGE_CYCLE) -> then lb.loadJson("{") must clear validationError & lastError
    {
      using lbArb = new LexiconBuilder(ctx);
      const a = lbArb.addMeasure("stale_arb_a");
      const b = lbArb.addMeasure("stale_arb_b");
      lbArb.addConversion(a, b, 2.0, 0.0);
      lbArb.addConversion(b, a, 1.0, 0.0);

      let buildErr: OgmrError | undefined;
      assert.throws(
        () => lbArb.build(),
        (err: unknown) => {
          if (err instanceof OgmrError) buildErr = err;
          return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
        },
      );
      assert.equal(buildErr?.validationError?.code, ValidationErrorCode.ARBITRAGE_CYCLE);
      assert.equal(lbArb.getLastError().code, ValidationErrorCode.ARBITRAGE_CYCLE);

      let syntaxErr: OgmrError | undefined;
      assert.throws(
        () => lbArb.loadJson("{"),
        (err: unknown) => {
          if (err instanceof OgmrError) syntaxErr = err;
          return err instanceof OgmrError && err.jsonError?.code === JsonErrorCode.SYNTAX;
        },
      );
      assert.equal(syntaxErr?.validationError, undefined);
      assert.equal(lbArb.getLastError().code, ValidationErrorCode.NONE);
    }

    // 4. Unknown measureId (and unknown conceptId) in GraphBuilder.addNode(), plus unknown measure in GraphBuilder.addInstance()
    {
      using gb = new GraphBuilder(lex);
      const unknownMeasure = 99999;

      // 4a. Unknown measureId on conceptless node -> NOT_FOUND + UNRESOLVED_MEASURE
      let errNoConcept: OgmrError | undefined;
      assert.throws(
        () => gb.addNode({ measureId: unknownMeasure }),
        (err: unknown) => {
          if (err instanceof OgmrError) errNoConcept = err;
          return err instanceof OgmrError && err.status === Status.NOT_FOUND;
        },
      );
      assert.ok(errNoConcept?.message.includes("UNRESOLVED_MEASURE"));
      assert.equal(errNoConcept?.validationError?.code, ValidationErrorCode.UNRESOLVED_MEASURE);
      assert.equal(errNoConcept?.validationError?.nodeId, 1);
      assert.equal(errNoConcept?.validationError?.measureId, unknownMeasure);
      assert.deepEqual(gb.getLastError(), errNoConcept?.validationError);

      // 4b. Unknown measureId on wildcard concept node -> NOT_FOUND + UNRESOLVED_MEASURE
      let errWithConcept: OgmrError | undefined;
      assert.throws(
        () => gb.addNode({ measureId: unknownMeasure, conceptId: freeConcept }),
        (err: unknown) => {
          if (err instanceof OgmrError) errWithConcept = err;
          return err instanceof OgmrError && err.status === Status.NOT_FOUND;
        },
      );
      assert.equal(errWithConcept?.validationError?.code, ValidationErrorCode.UNRESOLVED_MEASURE);
      assert.equal(errWithConcept?.validationError?.measureId, unknownMeasure);
      assert.equal(errWithConcept?.validationError?.conceptId, freeConcept);
      assert.deepEqual(gb.getLastError(), errWithConcept?.validationError);

      // 4c. Unknown conceptId with valid measureId -> NOT_FOUND + UNRESOLVED_CONCEPT (replacing prior UNRESOLVED_MEASURE)
      let errUnknownConcept: OgmrError | undefined;
      assert.throws(
        () => gb.addNode({ measureId: mana, conceptId: 99999 }),
        (err: unknown) => {
          if (err instanceof OgmrError) errUnknownConcept = err;
          return err instanceof OgmrError && err.status === Status.NOT_FOUND;
        },
      );
      assert.ok(errUnknownConcept?.message.includes("UNRESOLVED_CONCEPT"));
      assert.equal(errUnknownConcept?.message.includes("UNKNOWN"), false);
      assert.equal(errUnknownConcept?.validationError?.code, ValidationErrorCode.UNRESOLVED_CONCEPT);
      assert.equal(errUnknownConcept?.validationError?.instanceId, INSTANCE_ID_NONE);
      assert.equal(errUnknownConcept?.validationError?.nodeId, 1);
      assert.equal(errUnknownConcept?.validationError?.conceptId, 99999);
      assert.deepEqual(gb.getLastError(), errUnknownConcept?.validationError);

      // 4c-clear. Subsequent non-validation invalid argument clears lastError back to NONE
      let errNegThreshold: OgmrError | undefined;
      assert.throws(
        () => gb.addNode({ measureId: mana, threshold: -1 }),
        (err: unknown) => {
          if (err instanceof OgmrError) errNegThreshold = err;
          return err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT;
        },
      );
      assert.equal(errNegThreshold?.validationError, undefined);
      assert.equal(gb.getLastError().code, ValidationErrorCode.NONE);

      // 4d. GraphBuilder.addInstance with measure absent from target lexicon -> NOT_FOUND + UNRESOLVED_MEASURE
      using lbExtra = new LexiconBuilder(ctx);
      lbExtra.import(lex);
      const foreignMeasure = lbExtra.addMeasure("foreign_measure");
      using lexExtra = lbExtra.build();
      using gbExtra = new GraphBuilder(lexExtra);
      gbExtra.addNode({ measureId: foreignMeasure });
      using gExtra = gbExtra.build();

      using gbTarget = new GraphBuilder(lex);
      let errAddInst: OgmrError | undefined;
      assert.throws(
        () => gbTarget.addInstance(gExtra),
        (err: unknown) => {
          if (err instanceof OgmrError) errAddInst = err;
          return err instanceof OgmrError && err.status === Status.NOT_FOUND;
        },
      );
      assert.equal(errAddInst?.validationError?.code, ValidationErrorCode.UNRESOLVED_MEASURE);
      assert.equal(errAddInst?.validationError?.instanceId, 1);
      assert.equal(errAddInst?.validationError?.nodeId, 1);
      assert.equal(errAddInst?.validationError?.measureId, foreignMeasure);
      assert.deepEqual(gbTarget.getLastError(), errAddInst?.validationError);
    }

    // 5. Named-parameter object missing required param(s) -> INVALID_PARAM_COUNT with exact provided count
    {
      using gb = new GraphBuilder(lex);
      for (const [paramsObj, expectedCount] of [
        [{ mode: 1 }, 1],
        [{}, 0],
      ] as const) {
        const graphJson = JSON.stringify({
          format: "ogmr-graph/1.0.0",
          nodes: [{ measure: "mana", concept: "contact", params: paramsObj }],
        });
        let caught: OgmrError | undefined;
        assert.throws(
          () => gb.loadJson(graphJson),
          (err: unknown) => {
            if (err instanceof OgmrError) caught = err;
            return err instanceof OgmrError && err.jsonError?.code === JsonErrorCode.MISSING_FIELD;
          },
        );
        assert.ok(caught?.message.includes("INVALID_PARAM_COUNT"));
        assert.equal(caught?.validationError?.code, ValidationErrorCode.INVALID_PARAM_COUNT);
        assert.equal(caught?.validationError?.nodeId, 1);
        assert.equal(caught?.validationError?.conceptId, contactId);
        assert.equal(caught?.validationError?.value, expectedCount);
        assert.deepEqual(gb.getLastError(), caught?.validationError);
      }
    }
  });

  it("supports silent default cancelResidual (unset, null-cleared, and Builder.clear()) while still closing open channels", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const hold = lb.addConcept({ name: "hold", allowedMeasures: [mana] });
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [mana] });
    using lex = lb.build();

    using gb = new GraphBuilder(lex);
    const nIn = gb.addNode({ measureId: mana });
    const nHold = gb.addNode({ conceptId: hold });
    const nLif = gb.addNode({ measureId: mana, threshold: 100 });
    const nSink = gb.addNode({ conceptId: sink });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nHold, weight: 0.5 });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nLif, weight: 0.5 });
    gb.addChannel({ fromNodeId: nLif, toNodeId: nSink, weight: 1 });
    using graph = gb.build();

    let closeOutReasons: CloseReason[] = [];
    let residualCalls = 0;

    const wireCore = (ab: AdapterBuilder<undefined>): void => {
      ab.setInChannelStep((_w, _info, inChannelCtx) => {
        inChannelCtx.supply(100);
        inChannelCtx.close();
      })
        .setOutChannelOpen((_w, info, channelOpenCtx) => {
          if (info.conceptId === hold) channelOpenCtx.setBandwidth(0);
        })
        .setOutChannelPulse(() => {})
        .setOutChannelStream(() => {})
        .setOutChannelClose((_w, info) => {
          closeOutReasons.push(info.reason);
        });
    };

    using ab = new AdapterBuilder<undefined>(ctx);

    // 1. Unset cancelResidual -> silent cancel, closeOut(CANCELLED) still delivered
    wireCore(ab);
    {
      closeOutReasons = [];
      residualCalls = 0;
      using adapter = ab.build();
      using exec = new Execution(graph, adapter);
      exec.step(1.0);
      assert.equal(exec.getState(), ExecutionState.ACTIVE);
      exec.cancel();
      assert.equal(exec.getState(), ExecutionState.CANCELLED);
      assert.deepEqual(closeOutReasons, [CloseReason.CANCELLED]);
      assert.equal(residualCalls, 0);
    }

    // 2. Registered then cleared with null -> takes zero-callback native fast path
    ab.setCancelResidual(() => {
      residualCalls++;
    });
    ab.setCancelResidual(null);
    {
      closeOutReasons = [];
      residualCalls = 0;
      using adapter = ab.build();
      using exec = new Execution(graph, adapter);
      exec.step(1.0);
      assert.equal(exec.getState(), ExecutionState.ACTIVE);
      exec.cancel();
      assert.equal(exec.getState(), ExecutionState.CANCELLED);
      assert.deepEqual(closeOutReasons, [CloseReason.CANCELLED]);
      assert.equal(residualCalls, 0);
    }

    // 3. Registered then cleared via ab.clear() -> cancelResidual is reset to null
    ab.setCancelResidual(() => {
      residualCalls++;
    });
    ab.clear();
    wireCore(ab);
    {
      closeOutReasons = [];
      residualCalls = 0;
      using adapter = ab.build();
      using exec = new Execution(graph, adapter);
      exec.step(1.0);
      assert.equal(exec.getState(), ExecutionState.ACTIVE);
      exec.cancel();
      assert.equal(exec.getState(), ExecutionState.CANCELLED);
      assert.deepEqual(closeOutReasons, [CloseReason.CANCELLED]);
      assert.equal(residualCalls, 0);
    }
  });

  it("drains all 3 primary cancelResidual stores (outChannels, LIF nodeAcc, finite-bandwidth intBufs) with exact measureId, amount, locus, and sourceTag", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const hold = lb.addConcept({ name: "hold", allowedMeasures: [mana] });
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [mana] });
    using lex = lb.build();

    // Graph holding positive measure in all 3 stores after Tick 1 (dTau = 1.0, supply = 100):
    //   Branch 1 (w=0.25): nIn -> nHold (OUT B_eff=0)         => outChannels holds 25 (outLocus = "out-channel")
    //   Branch 2 (w=0.35): nIn -> nLif(100) -> nSink          => nodeAcc holds 35 (in-origin locus)
    //   Branch 3 (w=0.40, B=10): nIn -> nPipe -> nSink        => 10 consumed, intBufs holds 30 (in-origin locus)
    using gb = new GraphBuilder(lex);
    const nIn = gb.addNode({ measureId: mana });
    const nHold = gb.addNode({ conceptId: hold });
    const nLif = gb.addNode({ measureId: mana, threshold: 100 });
    const nPipe = gb.addNode({ measureId: mana });
    const nSink = gb.addNode({ conceptId: sink });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nHold, weight: 0.25 });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nLif, weight: 0.35 });
    gb.addChannel({ fromNodeId: nLif, toNodeId: nSink, weight: 1 });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nPipe, weight: 0.40, bandwidth: 10 });
    gb.addChannel({ fromNodeId: nPipe, toNodeId: nSink, weight: 1 });
    using graph = gb.build();

    interface ResidualWorld {
      consumed: number;
      closeReasons: CloseReason[];
      residuals: CancelResidualInfo[];
    }

    const inOriginLocus = encodeJsonLocus({ store: "in-origin" });
    const outChannelLocus = encodeJsonLocus({ store: "out-channel" });
    const tag = 0xfeedfacecafebeefn;

    using ab = new AdapterBuilder<ResidualWorld>(ctx);
    ab.setInChannelOpen((_w, _info, channelOpenCtx) => {
      channelOpenCtx.setOutLocus(inOriginLocus);
    })
      .setInChannelStep((_w, _info, inChannelCtx) => {
        inChannelCtx.supply(100);
        inChannelCtx.close();
      })
      .setOutChannelOpen((_w, info, channelOpenCtx) => {
        if (info.conceptId === hold) {
          channelOpenCtx.setBandwidth(0);
          channelOpenCtx.setOutLocus(outChannelLocus);
        }
      })
      .setOutChannelPulse((w, info, outChannelCtx) => {
        if (info.conceptId === sink && outChannelCtx) {
          w.consumed += info.budget;
          outChannelCtx.consume(info.budget);
        }
      })
      .setOutChannelStream((w, info, outChannelCtx) => {
        if (info.conceptId === sink && outChannelCtx) {
          w.consumed += info.budget;
          outChannelCtx.consume(info.budget);
        }
      })
      .setOutChannelClose((w, info) => {
        if (info.conceptId === hold) w.closeReasons.push(info.reason);
      })
      .setCancelResidual((w, info) => {
        w.residuals.push(info);
      });

    using adapter = ab.build();
    using exec = new Execution(graph, adapter, {
      initialLocus: encodeJsonLocus({ store: "init" }),
      sourceTag: tag,
    });

    const world: ResidualWorld = { consumed: 0, closeReasons: [], residuals: [] };
    exec.step(1.0, world);
    assert.equal(exec.getState(), ExecutionState.ACTIVE);
    approxEqual(world.consumed, 10);
    assert.equal(world.residuals.length, 0);

    exec.cancel(world);
    assert.equal(exec.getState(), ExecutionState.CANCELLED);
    assert.deepEqual(world.closeReasons, [CloseReason.CANCELLED]);

    // Canonical drain order: outChannels (25) -> nodeAcc (35) -> intBufs (30)
    assert.equal(world.residuals.length, 3);
    for (const r of world.residuals) {
      assert.equal(r.measureId, mana);
      assert.equal(r.sourceTag, tag);
      assert.ok(r.locus instanceof Uint8Array);
      assert.ok(r.amount > 0);
    }
    approxEqual(world.residuals[0]!.amount, 25);
    assert.deepEqual(decodeJsonLocus(world.residuals[0]!.locus), { store: "out-channel" });
    approxEqual(world.residuals[1]!.amount, 35);
    assert.deepEqual(decodeJsonLocus(world.residuals[1]!.locus), { store: "in-origin" });
    approxEqual(world.residuals[2]!.amount, 30);
    assert.deepEqual(decodeJsonLocus(world.residuals[2]!.locus), { store: "in-origin" });

    const totalCancelled = world.residuals.reduce((acc, r) => acc + r.amount, 0);
    approxEqual(world.consumed + totalCancelled, 100);
  });

  it("accounts exact per-measure cancelResidual on overlapping multi-entry graph (mana->heat emit + heat LIF)", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const heat = lb.addMeasure("heat");
    // 100 mana -> 87.5 heat + 12.5 mana waste (rate / (1 - loss) = 0.875 / 0.875 = 1.0)
    lb.addConversion(mana, heat, 0.875, 0.125);
    const emit = lb.addConcept({ name: "emit", allowedMeasures: [heat] });
    using lex = lb.build();

    // Entry 0: mana IN 100 -> heat emit (87.5 heat absorbed + 12.5 mana OUT(NONE) waste)
    // Entry 1: heat IN 100 -> heat LIF(200) -> heat emit (100 heat held in LIF)
    using gb = new GraphBuilder(lex);
    const manaIn = gb.addNode({ measureId: mana });
    const emitHeat = gb.addNode({ measureId: heat, conceptId: emit });
    const heatIn = gb.addNode({ measureId: heat });
    const heatLif = gb.addNode({ measureId: heat, threshold: 200 });
    const emitLif = gb.addNode({ measureId: heat, conceptId: emit });
    gb.addChannel({ fromNodeId: manaIn, toNodeId: emitHeat, weight: 1 });
    gb.addChannel({ fromNodeId: heatIn, toNodeId: heatLif, weight: 1 });
    gb.addChannel({ fromNodeId: heatLif, toNodeId: emitLif, weight: 1 });
    using graph = gb.build();
    assert.equal(graph.getEntryCount(), 2);

    interface MultiEntryWorld {
      heatAbsorbed: number;
      manaWaste: number;
      residuals: CancelResidualInfo[];
    }

    using ab = new AdapterBuilder<MultiEntryWorld>(ctx);
    ab.setInChannelOpen((_w, info, channelOpenCtx) => {
      channelOpenCtx.setOutLocus(
        encodeJsonLocus({ entry: info.measureId === mana ? "mana-in" : "heat-in" }),
      );
    })
      .setInChannelStep((_w, info, inChannelCtx) => {
        inChannelCtx.supply(100);
        // manaIn finishes its burst; heatIn stays open mid-charge toward LIF(200) until cancelled
        if (info.measureId === mana) {
          inChannelCtx.close();
        }
      })
      .setOutChannelOpen(() => {})
      .setOutChannelPulse(() => {})
      .setOutChannelStream((w, info, outChannelCtx) => {
        if (info.conceptId === CONCEPT_ID_NONE) {
          assert.equal(outChannelCtx, null);
          if (info.measureId === mana) w.manaWaste += info.budget;
          return;
        }
        if (info.conceptId === emit && outChannelCtx) {
          w.heatAbsorbed += info.budget;
          outChannelCtx.consume(info.budget);
        }
      })
      .setOutChannelClose(() => {})
      .setCancelResidual((w, info) => {
        w.residuals.push(info);
      });

    using adapter = ab.build();
    using exec = new Execution(graph, adapter, { sourceTag: 77n });

    const world: MultiEntryWorld = { heatAbsorbed: 0, manaWaste: 0, residuals: [] };
    exec.step(1.0, world);
    assert.equal(exec.getState(), ExecutionState.ACTIVE);
    approxEqual(world.heatAbsorbed, 87.5);
    approxEqual(world.manaWaste, 12.5);

    exec.cancel(world);
    assert.equal(exec.getState(), ExecutionState.CANCELLED);

    // Exact Core-authoritative cancel accounting: 100 heat residual and ZERO mana residual
    assert.equal(world.residuals.length, 1);
    assert.equal(world.residuals[0]!.measureId, heat);
    approxEqual(world.residuals[0]!.amount, 100);
    assert.equal(world.residuals[0]!.sourceTag, 77n);
    assert.deepEqual(decodeJsonLocus(world.residuals[0]!.locus), { entry: "heat-in" });
    assert.equal(world.residuals.filter((r) => r.measureId === mana).length, 0);
  });

  it("preserves cancelResidual Error and undefined throws, enforces zero-callback release, and guards cancelResidual reentrancy", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const hold = lb.addConcept({ name: "hold", allowedMeasures: [mana] });
    const sink = lb.addConcept({ name: "sink", allowedMeasures: [mana] });
    using lex = lb.build();

    using gb = new GraphBuilder(lex);
    const nIn = gb.addNode({ measureId: mana });
    const nHold = gb.addNode({ conceptId: hold });
    const nLif = gb.addNode({ measureId: mana, threshold: 100 });
    const nSink = gb.addNode({ conceptId: sink });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nHold, weight: 0.4 });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nLif, weight: 0.6 });
    gb.addChannel({ fromNodeId: nLif, toNodeId: nSink, weight: 1 });
    using graph = gb.build();

    interface SafetyWorld {
      closeCount: number;
      residualCount: number;
      throwOnClose: boolean;
      closeThrowVal: unknown;
      throwOnResidual: boolean;
      residualThrowVal: unknown;
      reentrantExec: Execution<SafetyWorld> | null;
      stepReentrantStatus: Status | null;
      cancelReentrantStatus: Status | null;
    }

    const makeWorld = (): SafetyWorld => ({
      closeCount: 0,
      residualCount: 0,
      throwOnClose: false,
      closeThrowVal: undefined,
      throwOnResidual: false,
      residualThrowVal: undefined,
      reentrantExec: null,
      stepReentrantStatus: null,
      cancelReentrantStatus: null,
    });

    using ab = new AdapterBuilder<SafetyWorld>(ctx);
    ab.setInChannelStep((_w, _info, inChannelCtx) => {
      inChannelCtx.supply(100);
      inChannelCtx.close();
    })
      .setOutChannelOpen((_w, info, channelOpenCtx) => {
        if (info.conceptId === hold) channelOpenCtx.setBandwidth(0);
      })
      .setOutChannelPulse(() => {})
      .setOutChannelStream(() => {})
      .setOutChannelClose((w) => {
        w.closeCount++;
        if (w.throwOnClose) {
          w.throwOnClose = false;
          throw w.closeThrowVal;
        }
      })
      .setCancelResidual((w) => {
        w.residualCount++;
        if (w.reentrantExec) {
          const target = w.reentrantExec;
          w.reentrantExec = null;
          try {
            target.step(0.1, w);
          } catch (e) {
            if (e instanceof OgmrError) w.stepReentrantStatus = e.status;
          }
          try {
            target.cancel(w);
          } catch (e) {
            if (e instanceof OgmrError) w.cancelReentrantStatus = e.status;
          }
        }
        if (w.throwOnResidual) {
          w.throwOnResidual = false;
          throw w.residualThrowVal;
        }
      });
    using adapter = ab.build();

    const NOT_THROWN = Symbol("not-thrown");

    // 1. cancelResidual throws Error -> exact Error preserved, 2nd residual suppressed, open channel closed, CANCELLED
    {
      const boom = new Error("cancel-residual-boom");
      const w = makeWorld();
      w.throwOnResidual = true;
      w.residualThrowVal = boom;
      using exec = new Execution(graph, adapter);
      exec.step(1.0, w);
      let caught: unknown = NOT_THROWN;
      try {
        exec.cancel(w);
      } catch (e) {
        caught = e;
      }
      assert.equal(Object.is(caught, boom), true);
      assert.equal(w.closeCount, 1);
      assert.equal(w.residualCount, 1, "subsequent cancelResidual callbacks must be suppressed after throw");
      assert.equal(exec.getState(), ExecutionState.CANCELLED);
    }

    // 2. cancelResidual throws undefined -> exact undefined preserved, 2nd residual suppressed, CANCELLED
    {
      const w = makeWorld();
      w.throwOnResidual = true;
      w.residualThrowVal = undefined;
      using exec = new Execution(graph, adapter);
      exec.step(1.0, w);
      let caught: unknown = NOT_THROWN;
      try {
        exec.cancel(w);
      } catch (e) {
        caught = e;
      }
      assert.equal(Object.is(caught, undefined), true);
      assert.equal(w.closeCount, 1);
      assert.equal(w.residualCount, 1);
      assert.equal(exec.getState(), ExecutionState.CANCELLED);
    }

    // 3. Earlier outChannelClose throws -> first exception preserved, cancelResidual suppressed (0 calls), CANCELLED
    {
      const closeErr = new Error("close-out-before-residual");
      const w = makeWorld();
      w.throwOnClose = true;
      w.closeThrowVal = closeErr;
      using exec = new Execution(graph, adapter);
      exec.step(1.0, w);
      let caught: unknown = NOT_THROWN;
      try {
        exec.cancel(w);
      } catch (e) {
        caught = e;
      }
      assert.equal(Object.is(caught, closeErr), true);
      assert.equal(w.closeCount, 1);
      assert.equal(w.residualCount, 0);
      assert.equal(exec.getState(), ExecutionState.CANCELLED);
    }

    // 4. Zero-callback release() -> 0 closeOut and 0 cancelResidual invocations
    {
      const w = makeWorld();
      const exec = new Execution(graph, adapter);
      exec.step(1.0, w);
      assert.equal(exec.getState(), ExecutionState.ACTIVE);
      exec.release();
      assert.equal(w.closeCount, 0);
      assert.equal(w.residualCount, 0);
    }

    // 5. Reentrancy firewall inside cancelResidual: both step() and cancel() throw REENTRANT_CALL
    {
      const w = makeWorld();
      using exec = new Execution(graph, adapter);
      exec.step(1.0, w);
      w.reentrantExec = exec;
      exec.cancel(w);
      assert.equal(w.stepReentrantStatus, Status.REENTRANT_CALL);
      assert.equal(w.cancelReentrantStatus, Status.REENTRANT_CALL);
      assert.equal(w.residualCount, 2);
      assert.equal(exec.getState(), ExecutionState.CANCELLED);
    }
  });

  it("defends cancelResidual and channel callback payloads against hostile Object.prototype getters/setters", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const hold = lb.addConcept({ name: "hold", allowedMeasures: [mana] });
    using lex = lb.build();

    using gb = new GraphBuilder(lex);
    const nIn = gb.addNode({ measureId: mana });
    const nHold = gb.addNode({ conceptId: hold });
    gb.addChannel({ fromNodeId: nIn, toNodeId: nHold, weight: 1 });
    using graph = gb.build();

    const expectedTag = 12345n;
    const expectedLocus = encodeJsonLocus({ origin: "sealed-channel" });
    const observedResiduals: CancelResidualInfo[] = [];
    let observedOpenSourceTag: bigint | null = null;
    let protoInterceptCount = 0;

    using ab = new AdapterBuilder<undefined>(ctx);
    ab.setInChannelStep((_w, _info, inChannelCtx) => {
      inChannelCtx.supply(100);
      inChannelCtx.close();
    })
      .setOutChannelOpen((_w, info, channelOpenCtx) => {
        assert.equal(Object.hasOwn(info, "measureId"), true);
        assert.equal(Object.hasOwn(info, "sourceTag"), true);
        observedOpenSourceTag = info.sourceTag;
        channelOpenCtx.setBandwidth(0);
        channelOpenCtx.setOutLocus(expectedLocus);
      })
      .setOutChannelPulse(() => {})
      .setOutChannelStream(() => {})
      .setOutChannelClose(() => {})
      .setCancelResidual((_w, info) => {
        assert.equal(Object.hasOwn(info, "measureId"), true);
        assert.equal(Object.hasOwn(info, "amount"), true);
        assert.equal(Object.hasOwn(info, "locus"), true);
        assert.equal(Object.hasOwn(info, "sourceTag"), true);
        observedResiduals.push(info);
      });

    using adapter = ab.build();
    using exec = new Execution(graph, adapter, { sourceTag: expectedTag });

    const hostileProps = ["measureId", "amount", "locus", "sourceTag"] as const;
    Object.defineProperty(Object.prototype, "measureId", {
      configurable: true,
      get() {
        protoInterceptCount++;
        return 99999;
      },
      set() {
        protoInterceptCount++;
        throw new Error("hostile measureId setter intercepted");
      },
    });
    Object.defineProperty(Object.prototype, "amount", {
      configurable: true,
      get() {
        protoInterceptCount++;
        return 777;
      },
      set() {
        protoInterceptCount++;
        throw new Error("hostile amount setter intercepted");
      },
    });
    Object.defineProperty(Object.prototype, "locus", {
      configurable: true,
      get() {
        protoInterceptCount++;
        return new Uint8Array([9, 9, 9]);
      },
      set() {
        protoInterceptCount++;
        throw new Error("hostile locus setter intercepted");
      },
    });
    Object.defineProperty(Object.prototype, "sourceTag", {
      configurable: true,
      get() {
        protoInterceptCount++;
        return 999n;
      },
      set() {
        protoInterceptCount++;
        throw new Error("hostile sourceTag setter intercepted");
      },
    });

    try {
      exec.step(1.0);
      assert.equal(exec.getState(), ExecutionState.ACTIVE);
      assert.equal(observedOpenSourceTag, expectedTag);

      exec.cancel();
      assert.equal(exec.getState(), ExecutionState.CANCELLED);
      assert.equal(observedResiduals.length, 1);
      assert.equal(observedResiduals[0]!.measureId, mana);
      approxEqual(observedResiduals[0]!.amount, 100);
      assert.deepEqual(decodeJsonLocus(observedResiduals[0]!.locus), { origin: "sealed-channel" });
      assert.equal(observedResiduals[0]!.sourceTag, expectedTag);
      assert.equal(protoInterceptCount, 0, "hostile Object.prototype accessors must never fire");
    } finally {
      for (const prop of hostileProps) {
        delete (Object.prototype as Record<string, unknown>)[prop];
      }
    }
  });

  it("reports ValidationErrorCode.UNRESOLVED_CONCEPT on GraphBuilder.addNode and GraphBuilder.addInstance with unknown conceptId (N-03)", () => {
    assert.equal(ValidationErrorCode.UNRESOLVED_CONCEPT, 10);

    using ctx = new Context();
    using lbBase = new LexiconBuilder(ctx);
    const mana = lbBase.addMeasure("mana");
    using lexBase = lbBase.build();

    using lbExt = new LexiconBuilder(ctx);
    lbExt.import(lexBase);
    const foreignConcept = lbExt.addConcept({
      name: "foreign_concept",
      allowedMeasures: [mana],
    });
    using lexExt = lbExt.build();

    // 1. Direct addNode with unknown conceptId after 1 valid root node -> NOT_FOUND + UNRESOLVED_CONCEPT at nodeId 2
    {
      using gb = new GraphBuilder(lexBase);
      const n1 = gb.addNode({ measureId: mana });
      assert.equal(n1, 1);

      let caught: OgmrError | undefined;
      assert.throws(
        () => gb.addNode({ measureId: mana, conceptId: foreignConcept }),
        (err: unknown) => {
          if (err instanceof OgmrError) caught = err;
          return err instanceof OgmrError && err.status === Status.NOT_FOUND;
        },
      );
      assert.ok(caught !== undefined);
      assert.ok(caught.message.includes("UNRESOLVED_CONCEPT"));
      assert.equal(caught.message.includes("UNKNOWN"), false);
      assert.ok(caught.validationError !== undefined);
      assert.equal(caught.validationError.code, ValidationErrorCode.UNRESOLVED_CONCEPT);
      assert.equal(caught.validationError.instanceId, INSTANCE_ID_NONE);
      assert.equal(caught.validationError.nodeId, 2);
      assert.equal(caught.validationError.conceptId, foreignConcept);
      assert.deepEqual(gb.getLastError(), caught.validationError);
    }

    // 2. addInstance with child graph whose concept is absent from target lexicon -> NOT_FOUND + UNRESOLVED_CONCEPT
    {
      using gbChildSingle = new GraphBuilder(lexExt);
      gbChildSingle.addNode({ measureId: mana, conceptId: foreignConcept });
      using gChildSingle = gbChildSingle.build();

      using gbFresh = new GraphBuilder(lexBase);
      let caughtSingle: OgmrError | undefined;
      assert.throws(
        () => gbFresh.addInstance(gChildSingle),
        (err: unknown) => {
          if (err instanceof OgmrError) caughtSingle = err;
          return err instanceof OgmrError && err.status === Status.NOT_FOUND;
        },
      );
      assert.ok(caughtSingle !== undefined);
      assert.ok(caughtSingle.message.includes("UNRESOLVED_CONCEPT"));
      assert.equal(caughtSingle.message.includes("UNKNOWN"), false);
      assert.ok(caughtSingle.validationError !== undefined);
      assert.equal(caughtSingle.validationError.code, ValidationErrorCode.UNRESOLVED_CONCEPT);
      assert.equal(caughtSingle.validationError.instanceId, 1);
      assert.equal(caughtSingle.validationError.nodeId, 1);
      assert.equal(caughtSingle.validationError.conceptId, foreignConcept);
      assert.deepEqual(gbFresh.getLastError(), caughtSingle.validationError);

      // Multi-node child instantiated after 1 direct root node: child node #2 maps to unified nodeId 3
      using gbChildMulti = new GraphBuilder(lexExt);
      const c1 = gbChildMulti.addNode({ measureId: mana });
      const c2 = gbChildMulti.addNode({ measureId: mana, conceptId: foreignConcept });
      gbChildMulti.addChannel({ fromNodeId: c1, toNodeId: c2, weight: 1.0 });
      using gChildMulti = gbChildMulti.build();

      using gbWithRoot = new GraphBuilder(lexBase);
      assert.equal(gbWithRoot.addNode({ measureId: mana }), 1);
      let caughtMulti: OgmrError | undefined;
      assert.throws(
        () => gbWithRoot.addInstance(gChildMulti),
        (err: unknown) => {
          if (err instanceof OgmrError) caughtMulti = err;
          return err instanceof OgmrError && err.status === Status.NOT_FOUND;
        },
      );
      assert.ok(caughtMulti !== undefined);
      assert.ok(caughtMulti.message.includes("UNRESOLVED_CONCEPT"));
      assert.equal(caughtMulti.message.includes("UNKNOWN"), false);
      assert.ok(caughtMulti.validationError !== undefined);
      assert.equal(caughtMulti.validationError.code, ValidationErrorCode.UNRESOLVED_CONCEPT);
      assert.equal(caughtMulti.validationError.instanceId, 1);
      assert.equal(caughtMulti.validationError.nodeId, 3);
      assert.equal(caughtMulti.validationError.conceptId, foreignConcept);
      assert.deepEqual(gbWithRoot.getLastError(), caughtMulti.validationError);

      // External NamedGraph via loadJson referencing unknown conceptId also reports UNRESOLVED_CONCEPT
      using gbJson = new GraphBuilder(lexBase);
      const extConceptJson = JSON.stringify({
        format: "ogmr-graph/1.0.0",
        instances: [{ graph: "ext.concept", name: "sub" }],
      });
      let caughtJson: OgmrError | undefined;
      assert.throws(
        () => gbJson.loadJson(extConceptJson, [{ name: "ext.concept", graph: gChildSingle }]),
        (err: unknown) => {
          if (err instanceof OgmrError) caughtJson = err;
          return err instanceof OgmrError && err.status === Status.NOT_FOUND;
        },
      );
      assert.ok(caughtJson !== undefined);
      assert.equal(caughtJson.jsonError?.code, JsonErrorCode.UNRESOLVED_REF);
      assert.ok(caughtJson.message.includes("UNRESOLVED_CONCEPT"));
      assert.equal(caughtJson.message.includes("UNKNOWN"), false);
      assert.ok(caughtJson.validationError !== undefined);
      assert.equal(caughtJson.validationError.code, ValidationErrorCode.UNRESOLVED_CONCEPT);
      assert.equal(caughtJson.validationError.instanceId, 1);
      assert.equal(caughtJson.validationError.nodeId, 1);
      assert.equal(caughtJson.validationError.conceptId, foreignConcept);
      assert.deepEqual(gbJson.getLastError(), caughtJson.validationError);
    }
  });

  it("zeros instanceId and nodeId for validation errors inside unused inline nested subgraphs in GraphBuilder.loadJson (M-02)", () => {
    using ctx = new Context();
    using lb = new LexiconBuilder(ctx);
    const mana = lb.addMeasure("mana");
    const burn = lb.addConcept({ name: "burn", allowedMeasures: [mana] });
    assert.ok(burn > CONCEPT_ID_NONE);
    using lex = lb.build();

    // 1. Valid root node #1 + unused broken inline subgraph ({ "name": "bad-child" } omitting measure)
    {
      using gb = new GraphBuilder(lex);
      const brokenInlineJson = JSON.stringify({
        format: "ogmr-graph/1.0.0",
        subgraphs: {
          unused_broken: {
            nodes: [{ name: "bad-child" }],
          },
        },
        nodes: [
          { name: "root_ok", measure: "mana" },
          { name: "root_burn", concept: "burn" },
        ],
        channels: [{ from: "root_ok", to: "root_burn", weight: 1.0 }],
      });

      let caught: OgmrError | undefined;
      assert.throws(
        () => gb.loadJson(brokenInlineJson),
        (err: unknown) => {
          if (err instanceof OgmrError) caught = err;
          return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
        },
      );
      assert.ok(caught !== undefined);
      assert.equal(caught.jsonError?.code, JsonErrorCode.MISSING_FIELD);
      assert.ok(caught.message.includes("UNRESOLVED_MEASURE"));
      assert.ok(caught.validationError !== undefined);
      assert.equal(caught.validationError.code, ValidationErrorCode.UNRESOLVED_MEASURE);
      assert.equal(caught.validationError.instanceId, INSTANCE_ID_NONE);
      assert.equal(caught.validationError.nodeId, NODE_ID_NONE);
      assert.deepEqual(gb.getLastError(), caught.validationError);
    }

    // 2. Unused inline subgraph with EXIT_WEIGHT_OVERFLOW also zeros instanceId and nodeId
    {
      using gb = new GraphBuilder(lex);
      const overflowInlineJson = JSON.stringify({
        format: "ogmr-graph/1.0.0",
        subgraphs: {
          unused_overflow: {
            nodes: [
              { name: "sub_src", measure: "mana" },
              { name: "sub_dst", measure: "mana" },
            ],
            channels: [
              { from: "sub_src", to: "sub_dst", weight: 0.7 },
              { from: "sub_src", to: "sub_dst", weight: 0.7 },
            ],
          },
        },
        nodes: [{ name: "root_ok", measure: "mana" }],
      });

      let caught: OgmrError | undefined;
      assert.throws(
        () => gb.loadJson(overflowInlineJson),
        (err: unknown) => {
          if (err instanceof OgmrError) caught = err;
          return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
        },
      );
      assert.ok(caught !== undefined);
      assert.equal(caught.jsonError?.code, JsonErrorCode.VALIDATION_FAILED);
      assert.ok(caught.validationError !== undefined);
      assert.equal(caught.validationError.code, ValidationErrorCode.EXIT_WEIGHT_OVERFLOW);
      assert.equal(caught.validationError.instanceId, INSTANCE_ID_NONE);
      assert.equal(caught.validationError.nodeId, NODE_ID_NONE);
      assert.deepEqual(gb.getLastError(), caught.validationError);
    }

    // 3. Contrast: root node #1 itself omitting measure still attributes nodeId === 1
    {
      using gb = new GraphBuilder(lex);
      const brokenRootJson = JSON.stringify({
        format: "ogmr-graph/1.0.0",
        nodes: [{ name: "bad-root" }],
      });

      let caught: OgmrError | undefined;
      assert.throws(
        () => gb.loadJson(brokenRootJson),
        (err: unknown) => {
          if (err instanceof OgmrError) caught = err;
          return err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
        },
      );
      assert.ok(caught !== undefined);
      assert.equal(caught.jsonError?.code, JsonErrorCode.MISSING_FIELD);
      assert.equal(caught.validationError?.code, ValidationErrorCode.UNRESOLVED_MEASURE);
      assert.equal(caught.validationError?.instanceId, INSTANCE_ID_NONE);
      assert.equal(caught.validationError?.nodeId, 1);
      assert.deepEqual(gb.getLastError(), caught.validationError);
    }
  });

  it("enforces Context and Lexicon measure identity for external NamedGraph in GraphBuilder.loadJson (M-01)", () => {
    using ctx = new Context();

    // Lexicon 1: dense index 0 = heat (Context ID heatId)
    using lbHeat = new LexiconBuilder(ctx);
    const heatId = lbHeat.addMeasure("heat");
    using lexHeat = lbHeat.build();
    assert.deepEqual(lexHeat.getMeasureAt(0), { id: heatId, name: "heat" });

    // Lexicon 2 (same Context): dense index 0 = mana (Context ID manaId != heatId)
    using lbMana = new LexiconBuilder(ctx);
    const manaId = lbMana.addMeasure("mana");
    using lexMana = lbMana.build();
    assert.deepEqual(lexMana.getMeasureAt(0), { id: manaId, name: "mana" });
    assert.notEqual(manaId, heatId);

    // Child graph compiled against lexMana (node #1 uses manaId at dense index 0 in lexMana)
    using gbMana = new GraphBuilder(lexMana);
    gbMana.addNode({ measureId: manaId });
    using gMana = gbMana.build();

    // Lexicon 3 (same Context): imports both heat and mana -> dense index 0 = heat, dense index 1 = mana
    using lbCombined = new LexiconBuilder(ctx);
    lbCombined.import(lexHeat).import(lexMana);
    lbCombined.addConversion(heatId, manaId, 0.5, 0.0);
    const emitMana = lbCombined.addConcept({ name: "emit_mana", allowedMeasures: [manaId] });
    using lexCombined = lbCombined.build();
    assert.deepEqual(lexCombined.getMeasureAt(0), { id: heatId, name: "heat" });
    assert.deepEqual(lexCombined.getMeasureAt(1), { id: manaId, name: "mana" });

    // Foreign-Context graph with identical measure name "mana"
    using ctxForeign = new Context();
    using lbForeign = new LexiconBuilder(ctxForeign);
    const foreignManaId = lbForeign.addMeasure("mana");
    using lexForeign = lbForeign.build();
    using gbForeign = new GraphBuilder(lexForeign);
    gbForeign.addNode({ measureId: foreignManaId });
    using gForeign = gbForeign.build();

    const extRefJson = JSON.stringify({
      format: "ogmr-graph/1.0.0",
      instances: [{ graph: "ext.sub", name: "sub" }],
    });

    // 1. Foreign-Context NamedGraph rejected with INVALID_ARGUMENT
    {
      using gbHeat = new GraphBuilder(lexHeat);
      let caught: OgmrError | undefined;
      assert.throws(
        () => gbHeat.loadJson(extRefJson, [{ name: "ext.sub", graph: gForeign }]),
        (err: unknown) => {
          if (err instanceof OgmrError) caught = err;
          return err instanceof OgmrError && err.status === Status.INVALID_ARGUMENT;
        },
      );
      assert.ok(caught !== undefined);
      assert.equal(caught.jsonError, undefined);
      assert.equal(caught.validationError, undefined);
      assert.equal(gbHeat.getLastError().code, ValidationErrorCode.NONE);
    }

    // 2. Same-Context different-Lexicon NamedGraph (dense index 0 = mana vs heat) rejected with NOT_FOUND + UNRESOLVED_MEASURE
    {
      using gbHeat = new GraphBuilder(lexHeat);
      let caught: OgmrError | undefined;
      assert.throws(
        () => gbHeat.loadJson(extRefJson, [{ name: "ext.sub", graph: gMana }]),
        (err: unknown) => {
          if (err instanceof OgmrError) caught = err;
          return err instanceof OgmrError && err.status === Status.NOT_FOUND;
        },
      );
      assert.ok(caught !== undefined);
      assert.equal(caught.jsonError?.code, JsonErrorCode.UNRESOLVED_REF);
      assert.ok(caught.message.includes("UNRESOLVED_MEASURE"));
      assert.ok(caught.validationError !== undefined);
      assert.equal(caught.validationError.code, ValidationErrorCode.UNRESOLVED_MEASURE);
      assert.equal(caught.validationError.instanceId, 1);
      assert.equal(caught.validationError.nodeId, 1);
      assert.equal(caught.validationError.measureId, manaId);
      assert.deepEqual(gbHeat.getLastError(), caught.validationError);
    }

    // 3. Same-Context compatible cross-Lexicon NamedGraph succeeds and preserves exact manaId identity (not heatId)
    {
      using gbCombined = new GraphBuilder(lexCombined);
      gbCombined.loadJson(extRefJson, [{ name: "ext.sub", graph: gMana }]);
      using gSolo = gbCombined.build();
      assert.equal(gSolo.getNodeCount(), 1);
      assert.equal(gSolo.getNodeInfo(1).measureId, manaId);
      assert.notEqual(gSolo.getNodeInfo(1).measureId, heatId);
      assert.equal(gSolo.getNodeInfo(1).instanceId, 1);
      assert.equal(gSolo.getNodeInfo(1).sourceNodeId, 1);
      assert.equal(gSolo.getEntryCount(), 1);
      assert.equal(gSolo.getEntryAt(0).measureId, manaId);
      const soloDump = JSON.parse(gSolo.dumpJson()) as { nodes: Array<{ measure: string }> };
      assert.equal(soloDump.nodes[0]?.measure, "mana");

      // Also compose gMana into a heat -> ext.sub(mana) -> emit_mana pipeline and execute end-to-end
      gbCombined.clear();
      const pipelineJson = JSON.stringify({
        format: "ogmr-graph/1.0.0",
        nodes: [
          { name: "src_heat", measure: "heat" },
          { name: "sink_mana", concept: "emit_mana" },
        ],
        instances: [{ graph: "ext.sub", name: "relay" }],
        channels: [
          { from: "src_heat", to: { instance: "relay", node: 1 }, weight: 1.0 },
          { from: { instance: "relay", node: 1 }, to: "sink_mana", weight: 1.0 },
        ],
      });
      gbCombined.loadJson(pipelineJson, [{ name: "ext.sub", graph: gMana }]);
      using gPipeline = gbCombined.build();
      assert.equal(gPipeline.getNodeCount(), 3);
      assert.equal(gPipeline.getNodeInfo(1).measureId, heatId);
      assert.equal(gPipeline.getNodeInfo(2).measureId, manaId);
      assert.equal(gPipeline.getNodeInfo(3).measureId, manaId);
      assert.equal(gPipeline.getNodeInfo(3).instanceId, 1);
      assert.equal(gPipeline.getNodeInfo(3).sourceNodeId, 1);
      assert.equal(gPipeline.getEntryCount(), 1);
      assert.equal(gPipeline.getEntryAt(0).measureId, heatId);

      let consumedMana = 0;
      let observedOutMeasure = MEASURE_ID_NONE;
      using ab = new AdapterBuilder<undefined>(ctx);
      ab.setInChannelStep((_w, info, inCtx) => {
        assert.equal(info.measureId, heatId);
        inCtx.supply(10);
        inCtx.close();
      })
        .setOutChannelOpen((_w, info) => {
          if (info.conceptId === emitMana) observedOutMeasure = info.measureId;
        })
        .setOutChannelPulse(() => {})
        .setOutChannelStream((_w, info, outCtx) => {
          if (info.conceptId === emitMana && outCtx) {
            consumedMana += info.budget;
            outCtx.consume(info.budget);
          }
        })
        .setOutChannelClose(() => {});
      using adapter = ab.build();
      using exec = new Execution(gPipeline, adapter);
      exec.step(1.0);
      assert.equal(exec.getState(), ExecutionState.FINISHED);
      assert.equal(observedOutMeasure, manaId);
      approxEqual(consumedMana, 5.0);
    }
  });
});
