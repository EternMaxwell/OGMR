/**
 * OGMR v1.0.0 Studio Semantic-Preservation & Security-Hygiene Regression Suite (`examples/ts/viz/studio-audit.ts`).
 *
 * Fail-closed automated regression suite exercising ALL Codex Round-1, Round-2, and Final
 * Sign-Off Studio audit findings (`B-01`, `B-02`, `M-02`, `M-03`, `M-04`, `M-06`, `N-03`,
 * `N-07`, `MAJOR-01`, `MAJOR-03`, `MAJOR-04`, `MINOR-01`) against the live native `ogmr.dll`
 * kernel, `viz/lexicons-api.ts`, `viz/session.ts`, `viz/server.ts`, `viz/trace.ts`,
 * `viz/public/app.js`, and `viz/public/blueprint.js`.
 *
 * Run via:
 *   node examples/ts/viz/studio-audit.ts
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import type { AddressInfo } from 'node:net';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  AdapterBuilder,
  Context,
  Execution,
  Graph,
  GraphBuilder,
  Lexicon,
  LexiconBuilder,
  OgmrError,
  Status,
  VERSION,
} from '../../../bindings/node/src/index.ts';
import {
  buildSandboxLexicon,
  emitParams,
  projectileParams,
} from '../presets/lexicon.ts';
import type { V1GraphDoc } from '../presets/types.ts';
import {
  CATALOGUE_METADATA,
  resolveCatalogueEntry,
} from './catalogue.ts';
import {
  extractRawSubgraphKeyOrders,
  flattenGraphDoc,
  inspectGraphForWorld,
  isAutoInNode as apiIsAutoInNode,
  makeInstCardKey as apiMakeInstCardKey,
  makeNodeDefKey as apiMakeNodeDefKey,
  makeWireKey as apiMakeWireKey,
  serializeSandboxLexicon,
} from './lexicons-api.ts';
import { createStudioServer } from './server.ts';
import { buildRunGraphMeta, LiveSession } from './session.ts';
import {
  extractMeasureSigns,
  hasContinuousJet,
  recordTrace,
} from './trace.ts';

/* ========================================================================= */
/* 1. Typed Dynamic Bridge to `viz/public/blueprint.js`                      */
/* ========================================================================= */

interface StubElement {
  innerHTML: string;
  value: string;
  textContent: string;
  options: Array<{ value: string }>;
  style: Record<string, string>;
  dataset: Record<string, string>;
  classList: {
    toggle: (...args: unknown[]) => void;
    add: (...args: unknown[]) => void;
    remove: (...args: unknown[]) => void;
    contains: () => boolean;
  };
  querySelectorAll: () => StubElement[];
  querySelector: (selector?: string) => StubElement | null;
  addEventListener: () => void;
  getBoundingClientRect: () => { left: number; top: number; width: number; height: number };
  onchange?: (ev?: { target: { value: string } }) => void;
  onclick?: () => void;
}

interface BlueprintEndpoint {
  epIdx: number;
  isDirect: boolean;
  ref: string | number;
  label: string;
  node: Record<string, unknown>;
  internalInDeg: number;
  isZeroIn: boolean;
  isAutoIn: boolean;
}

interface BlueprintEditorInstance {
  viewport: StubElement;
  worldEl: StubElement;
  wiresSvg: StubElement;
  nodesEl: StubElement;
  inspectorEl: StubElement;
  addbarEl: StubElement;
  scopeNavEl: StubElement;
  defPillsEl: StubElement;
  lexSelectEl: StubElement;
  ctxMenuEl: StubElement;
  onChange?: (doc: V1GraphDoc) => void;
  onScopeChange: (path: string[]) => void;
  onNotify: (msg: string) => void;
  onOpenPresetPicker: (opts?: unknown) => void;
  lexicon: unknown;
  measureList: Array<{ id: string | number; name: string }>;
  conceptList: Array<{
    id: string | number;
    name: string;
    allowedMeasures: string[];
    params: Array<{ name: string; min: number; max: number; defaultValue?: number }>;
  }>;
  conceptMap: Map<string, {
    id: string | number;
    name: string;
    allowedMeasures: string[];
    params: Array<{ name: string; min: number; max: number; defaultValue?: number }>;
  }>;
  routes: Record<string, unknown>;
  graph: V1GraphDoc | null;
  inspection: unknown;
  scopePath: string[];
  selection: unknown;
  views: Map<string, { tx: number; ty: number; scale: number }>;
  positions: Map<string, { x: number; y: number }>;
  undoStack: unknown[];
  draggingCard: unknown;
  panning: unknown;
  wireDrag: unknown;

  setLexicon(lexData: unknown): void;
  addSubgraph(
    baseName?: string,
    opts?: { openAfter?: boolean; instantiate?: boolean; atPos?: { x: number; y: number } | null },
  ): string | null;
  renameSubgraph(parentPath: string[], oldKey: string, rawNewKey: string): boolean;
  insertPresetIntoGraph(
    incomingDoc: unknown,
    opts?: { title?: string; atPos?: { x: number; y: number } | null },
  ): boolean;
  replaceActiveScopeWithPreset(incomingDoc: unknown, opts?: { title?: string }): boolean;
  addDirectNode(kind: string, atPos?: { x: number; y: number } | null): void;
  deleteDirectNode(idx: number): void;
  renderNodeInspector(el: StubElement, idx: number): void;
  getOffendingLocation(): {
    targetKey: string | null;
    targetAncestors: Set<string>;
    exit: string | null;
    label: string;
  } | null;
  computeScopeInDegrees(scopePath?: string[]): {
    internalIn: number[];
    externalFed: boolean[];
    autoIn: boolean[];
  };
  getInstanceEndpoints(
    scope: unknown,
    scopePath: string[],
    instIdx: number,
  ): BlueprintEndpoint[];
  buildEndpointOptionsHtml(
    scope: unknown,
    scopePath: string[],
    selectedKey: string,
  ): string;
  ensurePositions(): void;
  renderScopeCards(): void;
  render(): void;
}

interface BlueprintModule {
  BlueprintEditor: { prototype: BlueprintEditorInstance };
  canonicalizeGraphDoc: (doc: unknown) => { graph: V1GraphDoc; removedSubgraphs: number };
  normalizeGraphDoc: (raw: unknown, fallbackLexicon?: string) => V1GraphDoc;
  toSchemaCleanGraph: (doc: unknown) => V1GraphDoc;
  isAutoInNode: (node: unknown, totalIncomingEdgeCount: number) => boolean;
  scopePathKey: (scopePath: readonly string[]) => string;
  makeNodeDefKey: (scopePath: readonly string[], nodeIdx0: number) => string;
  makeInstCardKey: (scopePath: readonly string[], instIdx0: number) => string;
  makeWireKey: (scopePath: readonly string[], chIdx0: number) => string;
}

function makeStubElement(): StubElement {
  return {
    innerHTML: '',
    value: '',
    textContent: '',
    options: [],
    style: {},
    dataset: {},
    classList: {
      toggle: () => {},
      add: () => {},
      remove: () => {},
      contains: () => false,
    },
    querySelectorAll: () => [],
    querySelector: () => null,
    addEventListener: () => {},
    getBoundingClientRect: () => ({ left: 0, top: 0, width: 800, height: 600 }),
  };
}

function makeInteractiveInspectorStub(): {
  el: StubElement;
  controls: Map<string, StubElement>;
} {
  const controls = new Map<string, StubElement>();
  const el = makeStubElement();
  el.querySelector = (selector?: string): StubElement | null => {
    if (!selector) return null;
    if (
      selector.startsWith('[data-bind=') ||
      selector.startsWith('[data-enum-param=') ||
      selector.startsWith('[data-num-for=')
    ) {
      return null;
    }
    let child = controls.get(selector);
    if (!child) {
      child = makeStubElement();
      controls.set(selector, child);
    }
    return child;
  };
  return { el, controls };
}

function createHeadlessEditor(
  bp: BlueprintModule,
  rawDoc: unknown,
  serializedLexicon: unknown,
): { editor: BlueprintEditorInstance; notifications: string[]; lastEmitted: () => V1GraphDoc | null } {
  const notifications: string[] = [];
  let emitted: V1GraphDoc | null = null;
  const editor = Object.create(bp.BlueprintEditor.prototype) as BlueprintEditorInstance;
  editor.viewport = makeStubElement();
  editor.worldEl = makeStubElement();
  editor.wiresSvg = makeStubElement();
  editor.nodesEl = makeStubElement();
  editor.inspectorEl = makeStubElement();
  editor.addbarEl = makeStubElement();
  editor.scopeNavEl = makeStubElement();
  editor.defPillsEl = makeStubElement();
  editor.lexSelectEl = makeStubElement();
  editor.ctxMenuEl = makeStubElement();
  editor.onChange = (g) => { emitted = g; };
  editor.onScopeChange = () => {};
  editor.onNotify = (msg) => { notifications.push(msg); };
  editor.onOpenPresetPicker = () => {};
  editor.lexicon = null;
  editor.measureList = [];
  editor.conceptList = [];
  editor.conceptMap = new Map();
  editor.routes = {};
  editor.graph = null;
  editor.inspection = null;
  editor.scopePath = [];
  editor.selection = null;
  editor.views = new Map();
  editor.positions = new Map();
  editor.undoStack = [];
  editor.draggingCard = null;
  editor.panning = null;
  editor.wireDrag = null;

  // Render cards into stub `nodesEl.innerHTML` without requiring browser `window`/`document`.
  editor.render = () => {
    editor.ensurePositions();
    editor.renderScopeCards();
  };

  editor.setLexicon(serializedLexicon);
  editor.graph = bp.normalizeGraphDoc(rawDoc);
  editor.render();
  return { editor, notifications, lastEmitted: () => emitted };
}

/* ========================================================================= */
/* 2. Native `ogmr.dll` Compilation Helpers                                  */
/* ========================================================================= */

function compileNativeGraph(lexicon: Lexicon, doc: unknown): Graph {
  using gb = new GraphBuilder(lexicon);
  gb.loadJson(JSON.stringify(doc));
  return gb.build();
}

function getFlattenedMeasureNames(lexicon: Lexicon, graph: Graph): string[] {
  const names: string[] = [];
  const count = graph.getNodeCount();
  for (let id = 1; id <= count; id++) {
    const info = graph.getNodeInfo(id);
    names.push(lexicon.getMeasureInfo(info.measureId).name);
  }
  return names;
}

function buildMinimalLexicon(ctx: Context): {
  lexicon: Lexicon;
  mId: number;
  kId: number;
  pId: number;
  zapConceptId: number;
} {
  using lb = new LexiconBuilder(ctx);
  const mId = lb.addMeasure('m');
  const kId = lb.addMeasure('k');
  const pId = lb.addMeasure('p');
  lb.addConversion(mId, kId, 1, 0);
  lb.addConversion(kId, mId, 1, 0);
  lb.addConversion(mId, pId, 1, 0);
  const zapConceptId = lb.addConcept({
    name: 'zap',
    allowedMeasures: [mId],
  });
  return {
    lexicon: lb.build(),
    mId,
    kId,
    pId,
    zapConceptId,
  };
}

/* ========================================================================= */
/* 3. Suite Runner                                                           */
/* ========================================================================= */

interface AuditResult {
  readonly id: string;
  readonly passed: boolean;
  readonly detail: string;
}

async function main(): Promise<void> {
  const t0 = performance.now();
  const __dirname = path.dirname(fileURLToPath(import.meta.url));
  const blueprintUrl = new URL('./public/blueprint.js', import.meta.url).href;
  const bp = (await import(blueprintUrl)) as BlueprintModule;

  console.log('================================================================================');
  console.log(
    `OGMR v${VERSION.major}.${VERSION.minor}.${VERSION.patch} STUDIO SEMANTIC-PRESERVATION REGRESSION SUITE`,
  );
  console.log('================================================================================');

  using ctx = new Context({ maxActivationsPerStep: 4096, quantumEpsilon: 1e-10 });
  const sandbox = buildSandboxLexicon(ctx);
  const serializedSandboxLex = serializeSandboxLexicon(sandbox);
  const minimal = buildMinimalLexicon(ctx);

  const results: AuditResult[] = [];
  const runCheck = (id: string, fn: () => string): void => {
    try {
      const detail = fn();
      results.push({ id, passed: true, detail });
      console.log(`  [PASS] ${id}: ${detail}`);
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      results.push({ id, passed: false, detail: msg });
      console.log(`  [FAIL] ${id}: ${msg}`);
    }
  };
  const runCheckAsync = async (id: string, fn: () => Promise<string>): Promise<void> => {
    try {
      const detail = await fn();
      results.push({ id, passed: true, detail });
      console.log(`  [PASS] ${id}: ${detail}`);
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      results.push({ id, passed: false, detail: msg });
      console.log(`  [FAIL] ${id}: ${msg}`);
    }
  };

  try {
    // -----------------------------------------------------------------------
    // 1. B-01: Lexical capture in `canonicalizeGraphDoc`
    // -----------------------------------------------------------------------
    runCheck('B-01:canonicalize-lexical-capture-safety', () => {
      // 1a. Exact Codex 2-level shadow repro:
      //     A(m), B(m), H defines local A(k) with instances [A, B], root instances [A, H]
      const shadow2Doc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          A: { nodes: [{ measure: 'm' }] },
          B: { nodes: [{ measure: 'm' }] },
          H: {
            subgraphs: {
              A: { nodes: [{ measure: 'k' }] },
            },
            instances: [{ graph: 'A' }, { graph: 'B' }],
          },
        },
        instances: [{ graph: 'A' }, { graph: 'H' }],
      };

      const canon2 = bp.canonicalizeGraphDoc(shadow2Doc);
      using gOrig2 = compileNativeGraph(minimal.lexicon, shadow2Doc);
      using gCanon2 = compileNativeGraph(minimal.lexicon, canon2.graph);

      assert.equal(gCanon2.dumpJson(), gOrig2.dumpJson(), '2-level shadow dumpJson diverged');
      assert.deepEqual(
        getFlattenedMeasureNames(minimal.lexicon, gOrig2),
        ['m', 'k', 'm'],
        'original 2-level flattened measures should be [m, k, m]',
      );
      assert.deepEqual(
        getFlattenedMeasureNames(minimal.lexicon, gCanon2),
        ['m', 'k', 'm'],
        'canonicalized 2-level flattened measures must remain [m, k, m]',
      );
      assert.equal(gCanon2.getEntryCount(), gOrig2.getEntryCount());
      assert.equal(gCanon2.getEntryCount(), 3);
      assert.equal(gCanon2.getInstanceCount(), 2);
      const hOrigInfo = gOrig2.getInstanceInfo(2);
      const hCanonInfo = gCanon2.getInstanceInfo(2);
      using hOrigGraph = hOrigInfo.graph;
      using hCanonGraph = hCanonInfo.graph;
      assert.deepEqual(
        getFlattenedMeasureNames(minimal.lexicon, hCanonGraph),
        ['k', 'm'],
        'H instance must preserve [k, m] without lexical capture',
      );
      assert.equal(hCanonGraph.dumpJson(), hOrigGraph.dumpJson());

      // 1b. 3-level nested shadowing repro:
      //     Root X(m), Y(m); L1 defines local X(k) + L2(Z(p)) with instances [X, Y, Z]
      const shadow3Doc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          X: { nodes: [{ measure: 'm' }] },
          Y: { nodes: [{ measure: 'm' }] },
          L1: {
            subgraphs: {
              X: { nodes: [{ measure: 'k' }] },
              L2: {
                subgraphs: {
                  Z: { nodes: [{ measure: 'p' }] },
                },
                instances: [{ graph: 'X' }, { graph: 'Y' }, { graph: 'Z' }],
              },
            },
            instances: [{ graph: 'L2' }],
          },
        },
        instances: [{ graph: 'X' }, { graph: 'L1' }],
      };

      const canon3 = bp.canonicalizeGraphDoc(shadow3Doc);
      using gOrig3 = compileNativeGraph(minimal.lexicon, shadow3Doc);
      using gCanon3 = compileNativeGraph(minimal.lexicon, canon3.graph);

      assert.equal(gCanon3.dumpJson(), gOrig3.dumpJson(), '3-level shadow dumpJson diverged');
      assert.deepEqual(
        getFlattenedMeasureNames(minimal.lexicon, gCanon3),
        ['m', 'k', 'm', 'p'],
        '3-level nested shadowing measures must remain [m, k, m, p]',
      );
      assert.equal(gCanon3.getEntryCount(), 4);

      // 1c. Non-shadowed duplicates ARE still deduplicated & unused subgraphs pruned cleanly
      const dedupDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          D1: { nodes: [{ measure: 'm' }] },
          D2: { nodes: [{ measure: 'm' }] },
          Unused: { nodes: [{ measure: 'k' }] },
          Wrap: {
            instances: [{ graph: 'D1' }, { graph: 'D2' }],
          },
        },
        instances: [{ graph: 'Wrap' }],
      };

      const canonDedup = bp.canonicalizeGraphDoc(dedupDoc);
      assert.equal(
        canonDedup.removedSubgraphs,
        2,
        `expected 2 removed subgraphs (Unused + duplicate D2), got ${canonDedup.removedSubgraphs}`,
      );
      assert.deepEqual(
        Object.keys(canonDedup.graph.subgraphs ?? {}).sort(),
        ['D1', 'Wrap'],
        'only D1 and Wrap should remain after non-shadowed dedup',
      );
      using gOrigDedup = compileNativeGraph(minimal.lexicon, dedupDoc);
      using gCanonDedup = compileNativeGraph(minimal.lexicon, canonDedup.graph);
      assert.equal(gCanonDedup.dumpJson(), gOrigDedup.dumpJson());
      assert.deepEqual(getFlattenedMeasureNames(minimal.lexicon, gCanonDedup), ['m', 'm']);

      return '2-level shadow=[m,k,m] exact dumpJson, 3-level shadow=[m,k,m,p] exact dumpJson, non-shadowed dedup removed=2/2';
    });

    // 1b. B-01 Round-2: `renameSubgraph` lexical capture rejection (`root A -> B` with `H.B`)
    runCheck('B-01b:renameSubgraph-lexical-capture-rejection', () => {
      const renameDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          A: { nodes: [{ measure: 'm' }] },
          H: {
            subgraphs: {
              B: { nodes: [{ measure: 'k' }] },
            },
            instances: [{ graph: 'A' }, { graph: 'B' }],
          },
        },
        instances: [{ graph: 'A' }, { graph: 'H' }],
      };

      using gOrig = compileNativeGraph(minimal.lexicon, renameDoc);
      assert.deepEqual(getFlattenedMeasureNames(minimal.lexicon, gOrig), ['m', 'm', 'k']);

      const { editor, notifications } = createHeadlessEditor(bp, renameDoc, serializedSandboxLex);

      // Renaming root `A -> B` would be captured by `H.B` at H's `{ graph: 'A' }` site: MUST reject!
      const rejected = editor.renameSubgraph([], 'A', 'B');
      assert.equal(rejected, false, 'renameSubgraph(root A -> B) with H.B must be rejected');
      assert.ok(notifications.length > 0, 'rejected capture rename should notify caller');
      assert.ok(
        Object.prototype.hasOwnProperty.call(editor.graph?.subgraphs ?? {}, 'A'),
        'rejected rename must leave original key "A" intact',
      );
      assert.equal(
        Object.prototype.hasOwnProperty.call(editor.graph?.subgraphs ?? {}, 'B'),
        false,
        'rejected rename must not create colliding key "B"',
      );
      using gAfterReject = compileNativeGraph(minimal.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfterReject.dumpJson(), gOrig.dumpJson(), 'rejected rename must preserve exact dumpJson');
      assert.deepEqual(getFlattenedMeasureNames(minimal.lexicon, gAfterReject), ['m', 'm', 'k']);

      // Positive control: capture-free rename `A -> C` succeeds cleanly with identical compiled semantics
      const accepted = editor.renameSubgraph([], 'A', 'C');
      assert.equal(accepted, true, 'capture-free renameSubgraph(root A -> C) must succeed');
      using gAfterAccept = compileNativeGraph(minimal.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfterAccept.dumpJson(), gOrig.dumpJson(), 'capture-free rename must preserve exact dumpJson');
      assert.deepEqual(getFlattenedMeasureNames(minimal.lexicon, gAfterAccept), ['m', 'm', 'k']);

      return 'root A->B with H.B rejected (exact [m,m,k] dumpJson), capture-free A->C accepted';
    });

    // 1c. B-01 Round-2: `insertPresetIntoGraph` capture-free disambiguation (`H` has local `A_2`)
    runCheck('B-01c:insertPresetIntoGraph-capture-free-disambiguation', () => {
      const baseDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          A: { nodes: [{ measure: 'p' }] },
        },
        instances: [{ graph: 'A', name: 'orig_a' }],
      };
      const incomingDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          A: { nodes: [{ measure: 'm' }] },
          H: {
            subgraphs: {
              A_2: { nodes: [{ measure: 'k' }] },
            },
            instances: [{ graph: 'A' }, { graph: 'A_2' }],
          },
        },
        instances: [{ graph: 'H', name: 'h_in' }],
      };

      using gInc = compileNativeGraph(minimal.lexicon, incomingDoc);
      assert.deepEqual(getFlattenedMeasureNames(minimal.lexicon, gInc), ['m', 'k']);

      const { editor } = createHeadlessEditor(bp, baseDoc, serializedSandboxLex);
      const ok = editor.insertPresetIntoGraph(incomingDoc, { title: 'shadow-A2-preset' });
      assert.equal(ok, true, 'insertPresetIntoGraph should succeed');

      using gMerged = compileNativeGraph(minimal.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.deepEqual(
        getFlattenedMeasureNames(minimal.lexicon, gMerged),
        ['p', 'm', 'k'],
        'inserted preset H must preserve [m, k] without capture by H.A_2 (expected [p, m, k])',
      );
      assert.equal(gMerged.getEntryCount(), 3);
      assert.equal(gMerged.getInstanceCount(), 2);
      const insertedInstInfo = gMerged.getInstanceInfo(2);
      using insertedSubGraph = insertedInstInfo.graph;
      assert.equal(
        insertedSubGraph.dumpJson(),
        gInc.dumpJson(),
        'inserted H instance dumpJson must match standalone incoming preset exactly',
      );

      return 'disambiguated root A without H.A_2 capture: flattened=[p,m,k], inserted H dumpJson exact';
    });

    // 1d. B-01 Round-2: `addSubgraph` (`instantiate: false`) outer-reference capture prevention
    runCheck('B-01d:addSubgraph-uninstantiated-outer-capture-prevention', () => {
      const outerRefDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          foo: { nodes: [{ name: 'a', measure: 'frost' }] },
          bar: { nodes: [{ name: 'b', measure: 'kinetic' }] },
          H: {
            subgraphs: {
              Inner: {
                instances: [{ graph: 'bar' }],
              },
            },
            instances: [{ graph: 'foo' }, { graph: 'Inner' }],
          },
        },
        instances: [{ graph: 'H' }],
      };

      using gBefore = compileNativeGraph(sandbox.lexicon, outerRefDoc);
      assert.deepEqual(getFlattenedMeasureNames(sandbox.lexicon, gBefore), ['frost', 'kinetic']);

      const { editor } = createHeadlessEditor(bp, outerRefDoc, serializedSandboxLex);
      editor.scopePath = ['H'];

      // Adding uninstantiated subgraphs named "foo" (directly referenced in H) and "bar"
      // (referenced in nested H.Inner) MUST NEVER capture outer references or change compiled graph.
      const kFoo = editor.addSubgraph('foo', { openAfter: false, instantiate: false });
      assert.notEqual(kFoo, 'foo', 'addSubgraph("foo", {instantiate:false}) must not capture outer "foo"');
      const kBar = editor.addSubgraph('bar', { openAfter: false, instantiate: false });
      assert.notEqual(kBar, 'bar', 'addSubgraph("bar", {instantiate:false}) must not capture outer "bar"');

      using gAfter = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(
        gAfter.dumpJson(),
        gBefore.dumpJson(),
        'uninstantiated addSubgraph must preserve exact native dumpJson',
      );
      assert.deepEqual(getFlattenedMeasureNames(sandbox.lexicon, gAfter), ['frost', 'kinetic']);

      return `uninstantiated addSubgraph avoided capture (foo->${String(kFoo)}, bar->${String(kBar)}), exact dumpJson [frost,kinetic]`;
    });

    // -----------------------------------------------------------------------
    // 2. B-02: `addDirectNode` / `deleteDirectNode` structural edit migration
    // -----------------------------------------------------------------------
    runCheck('B-02:structural-edit-endpoint-migration', () => {
      // 2a. Exact Codex `Bucket -> Leaf` repro with parent channel `{ from: 1, to: { instance: 1, node: 1 } }`
      const bucketDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          Leaf: {
            nodes: [{ name: 'leaf', measure: 'mana' }],
          },
          Bucket: {
            instances: [{ graph: 'Leaf' }],
          },
        },
        nodes: [{ name: 'src', measure: 'mana' }],
        instances: [{ graph: 'Bucket' }],
        channels: [{ from: 1, to: { instance: 1, node: 1 }, weight: 1 }],
      };

      using gBefore = compileNativeGraph(sandbox.lexicon, bucketDoc);
      assert.equal(gBefore.getNodeCount(), 2);
      assert.equal(gBefore.getEntryCount(), 1);
      assert.equal(gBefore.getChannelAt(0).toNodeId, 2);

      const { editor } = createHeadlessEditor(bp, bucketDoc, serializedSandboxLex);
      editor.scopePath = ['Bucket'];

      // Adding a concept node inside Bucket shifts Leaf:leaf from flattened slot 1 -> 2;
      // native entryCount stays strictly 1 and channel stays bound to Leaf:leaf (nodeId 3).
      editor.addDirectNode('emit');
      const rootChAfterEmit = editor.graph!.channels![0]!;
      assert.deepEqual(
        rootChAfterEmit.to,
        { instance: 1, node: 2 },
        'parent numeric endpoint must migrate {instance:1,node:1} -> {instance:1,node:2}',
      );
      using gAfterEmit = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfterEmit.getNodeCount(), 3);
      assert.equal(gAfterEmit.getEntryCount(), 1, 'native entryCount must remain 1 after adding emit to Bucket');
      assert.equal(gAfterEmit.getChannelAt(0).fromNodeId, 1);
      assert.equal(gAfterEmit.getChannelAt(0).toNodeId, 3, 'channel must still target Leaf:leaf (flat id 3)');
      assert.equal(
        sandbox.measureNames.get(gAfterEmit.getNodeInfo(3).measureId),
        'mana',
      );
      assert.equal(gAfterEmit.getNodeInfo(3).conceptId, 0, 'destination Leaf:leaf must remain conceptless');

      // Deleting Bucket's direct node migrates parent endpoint back 2 -> 1 cleanly!
      editor.deleteDirectNode(0);
      assert.deepEqual(
        editor.graph!.channels![0]!.to,
        { instance: 1, node: 1 },
        'deleteDirectNode must migrate parent endpoint back 2 -> 1',
      );
      using gRestored = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gRestored.dumpJson(), gBefore.dumpJson(), 'restored graph must match original dumpJson');
      assert.equal(gRestored.getEntryCount(), 1);

      // Also verify `addDirectNode('router')` + `deleteDirectNode(0)` keeps destination bound to Leaf:leaf.
      editor.addDirectNode('router');
      assert.deepEqual(editor.graph!.channels![0]!.to, { instance: 1, node: 2 });
      using gAfterRouter = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfterRouter.getChannelAt(0).toNodeId, 3);
      editor.deleteDirectNode(0);
      assert.deepEqual(editor.graph!.channels![0]!.to, { instance: 1, node: 1 });

      // 2b. 3-level transitive migration: `mid -> outer -> root`
      const threeLevelDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          leaf: {
            nodes: [{ name: 'sink', measure: 'heat', concept: 'emit', params: emitParams({ radius: 2 }) }],
          },
          mid: {
            instances: [{ graph: 'leaf', name: 'lf' }],
          },
          outer: {
            instances: [{ graph: 'mid', name: 'md' }],
          },
        },
        nodes: [{ name: 'in', measure: 'mana' }],
        instances: [{ graph: 'outer', name: 'out' }],
        channels: [{ from: 1, to: { instance: 1, node: 1 }, weight: 1 }],
      };

      using g3Orig = compileNativeGraph(sandbox.lexicon, threeLevelDoc);
      const { editor: ed3 } = createHeadlessEditor(bp, threeLevelDoc, serializedSandboxLex);

      // Edit 1: add direct node inside `mid` -> shifts root endpoint 1 -> 2
      ed3.scopePath = ['mid'];
      ed3.addDirectNode('emit');
      assert.deepEqual(ed3.graph!.channels![0]!.to, { instance: 1, node: 2 });
      using g3Step1 = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(ed3.graph));
      assert.equal(g3Step1.getEntryCount(), 1);
      assert.equal(g3Step1.getChannelAt(0).toNodeId, 3);
      assert.equal(sandbox.measureNames.get(g3Step1.getNodeInfo(3).measureId), 'heat');

      // Edit 2: add direct node inside `outer` -> shifts root endpoint 2 -> 3
      ed3.scopePath = ['outer'];
      ed3.addDirectNode('delay');
      assert.deepEqual(ed3.graph!.channels![0]!.to, { instance: 1, node: 3 });
      using g3Step2 = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(ed3.graph));
      assert.equal(g3Step2.getEntryCount(), 1);
      assert.equal(g3Step2.getChannelAt(0).toNodeId, 4);

      // 2c. Mixed direct + nested instance endpoint options in `outer` & `root`
      const rootEps = ed3.getInstanceEndpoints(ed3.graph, [], 0);
      assert.equal(rootEps.length, 3, 'outer instance should expose 3 flattened endpoints');
      assert.equal(rootEps[0]!.isDirect, true);
      assert.equal(rootEps[1]!.isDirect, false);
      assert.equal(rootEps[1]!.ref, 2);
      assert.equal(rootEps[2]!.isDirect, false);
      assert.equal(rootEps[2]!.ref, 3);

      const optionsHtml = ed3.buildEndpointOptionsHtml(ed3.graph, [], 'i:0:2');
      assert.ok(optionsHtml.includes('<optgroup label="Direct Nodes">'), 'missing Direct Nodes optgroup');
      assert.ok(optionsHtml.includes('value="n:0"'), 'missing direct node option n:0');
      assert.ok(optionsHtml.includes('value="i:0:0"'), 'missing instance direct option i:0:0');
      assert.ok(optionsHtml.includes('value="i:0:1"'), 'missing nested option i:0:1');
      assert.ok(optionsHtml.includes('value="i:0:2" selected'), 'missing selected nested option i:0:2');

      // Unwind both edits -> root endpoint returns 3 -> 2 -> 1 and matches original dumpJson
      ed3.scopePath = ['outer'];
      ed3.deleteDirectNode(0);
      assert.deepEqual(ed3.graph!.channels![0]!.to, { instance: 1, node: 2 });
      ed3.scopePath = ['mid'];
      ed3.deleteDirectNode(0);
      assert.deepEqual(ed3.graph!.channels![0]!.to, { instance: 1, node: 1 });
      using g3Restored = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(ed3.graph));
      assert.equal(g3Restored.dumpJson(), g3Orig.dumpJson());

      return 'Bucket->Leaf 1->2->1 exact (entryCount=1), 3-level mid->outer->root 1->2->3->2->1 exact, mixed direct+nested endpoint options verified';
    });

    // 2b. B-02 Round-2: `replaceActiveScopeWithPreset` identical-replacement preservation
    runCheck('B-02b:replaceActiveScopeWithPreset-identical-preservation', () => {
      const pPreset = {
        format: 'ogmr-graph/1.0.0',
        nodes: [
          { name: 'entry', measure: 'mana' },
          { name: 'sink', measure: 'heat', concept: 'emit', params: emitParams({ radius: 2 }) },
        ],
        channels: [{ from: 'entry', to: 'sink', exit: 'none', weight: 1 }],
      };
      const replaceDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          P: {
            nodes: [
              { name: 'entry', measure: 'mana' },
              { name: 'sink', measure: 'heat', concept: 'emit', params: emitParams({ radius: 2 }) },
            ],
            channels: [{ from: 'entry', to: 'sink', exit: 'none', weight: 1 }],
          },
        },
        nodes: [{ name: 'src', measure: 'mana' }],
        instances: [{ graph: 'P', name: 'p_inst' }],
        channels: [{ from: 1, to: { instance: 1, node: 1 }, weight: 1 }],
      };

      using gBefore = compileNativeGraph(sandbox.lexicon, replaceDoc);
      assert.equal(gBefore.getNodeCount(), 3);
      assert.equal(gBefore.getChannelCount(), 2);
      assert.equal(gBefore.getEntryCount(), 1);

      const { editor } = createHeadlessEditor(bp, replaceDoc, serializedSandboxLex);
      editor.scopePath = ['P'];

      const ok = editor.replaceActiveScopeWithPreset(pPreset, { title: 'identical-P' });
      assert.equal(ok, true, 'replaceActiveScopeWithPreset must succeed');
      assert.equal(
        editor.graph?.channels?.length,
        1,
        'root channel targeting P by numeric endpoint must be preserved on identical replacement',
      );

      using gAfter = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfter.dumpJson(), gBefore.dumpJson(), 'identical replacement must preserve exact dumpJson');
      assert.equal(gAfter.getChannelCount(), gBefore.getChannelCount(), 'channelCount must remain 2');
      assert.equal(gAfter.getEntryCount(), gBefore.getEntryCount(), 'entryCount must remain 1');

      return `identical replacement of P preserved exact dumpJson, channels=${gAfter.getChannelCount()}, entries=${gAfter.getEntryCount()}`;
    });

    // 2c. B-02 Round-2: deleting named child node `drop` prunes parent `{ instance: "l", node: "drop" }`
    runCheck('B-02c:deleteDirectNode-prunes-named-parent-endpoint', () => {
      const namedDropDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          L: {
            nodes: [
              { name: 'keep', measure: 'mana' },
              { name: 'drop', measure: 'mana' },
            ],
          },
        },
        nodes: [
          { name: 'src', measure: 'mana' },
          { name: 'sink', measure: 'heat', concept: 'emit', params: emitParams({ radius: 2 }) },
        ],
        instances: [{ graph: 'L', name: 'l' }],
        channels: [
          { from: 'src', to: { instance: 'l', node: 'keep' }, weight: 0.5 },
          { from: 'src', to: { instance: 'l', node: 'drop' }, weight: 0.5 },
          { from: { instance: 'l', node: 'drop' }, to: 'sink', weight: 1 },
        ],
      };

      using gBefore = compileNativeGraph(sandbox.lexicon, namedDropDoc);
      assert.equal(gBefore.getNodeCount(), 4);
      assert.equal(gBefore.getChannelCount(), 3);

      const { editor } = createHeadlessEditor(bp, namedDropDoc, serializedSandboxLex);
      editor.scopePath = ['L'];
      editor.deleteDirectNode(1); // deletes named node "drop"

      const rootChannels = editor.graph?.channels ?? [];
      assert.equal(
        rootChannels.length,
        1,
        `deleting L.drop must prune both parent channels referencing {instance:"l",node:"drop"}, got ${rootChannels.length}`,
      );
      assert.deepEqual(rootChannels[0]?.to, { instance: 'l', node: 'keep' });

      using gAfter = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfter.getNodeCount(), 3);
      assert.equal(gAfter.getChannelCount(), 1);
      assert.equal(gAfter.getEntryCount(), 1);

      return 'deleting named child L.drop pruned parent {instance:"l",node:"drop"} channels and compiled cleanly (3n, 1ch, 1in)';
    });

    // 2d. B-02 Round-2: 2-level nested `root -> H -> L` source concept change updates ancestor exit `none -> rest`
    runCheck('B-02d:nested-source-concept-change-updates-ancestor-exit', () => {
      const nestedConceptDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          H: {
            subgraphs: {
              L: {
                nodes: [{ name: 'leaf', measure: 'mana' }],
              },
            },
            instances: [{ graph: 'L', name: 'l' }],
          },
        },
        nodes: [
          { name: 'src', measure: 'mana' },
          { name: 'dst', measure: 'mana' },
        ],
        instances: [{ graph: 'H', name: 'h' }],
        channels: [
          { from: 'src', to: { instance: 'h', node: 1 }, exit: 'none', weight: 1 },
          { from: { instance: 'h', node: 1 }, to: 'dst', exit: 'none', weight: 1 },
        ],
      };

      using gBefore = compileNativeGraph(sandbox.lexicon, nestedConceptDoc);
      assert.equal(gBefore.getNodeCount(), 3);
      assert.equal(gBefore.getChannelCount(), 2);
      assert.equal(gBefore.getEntryCount(), 1);

      const { editor } = createHeadlessEditor(bp, nestedConceptDoc, serializedSandboxLex);
      editor.scopePath = ['H', 'L'];
      const insp = makeInteractiveInspectorStub();
      editor.renderNodeInspector(insp.el, 0);

      const conceptSel = insp.controls.get('#node-concept');
      assert.ok(conceptSel?.onchange, 'renderNodeInspector must bind #node-concept onchange handler');

      // Change L.leaf from conceptless -> emit: ancestor channel from {instance:"h",node:1} must become exit:"rest"
      conceptSel.onchange({ target: { value: 'emit' } });
      assert.equal(
        editor.graph?.channels?.[0]?.exit,
        'none',
        'unrelated root channel from conceptless src must keep exit:"none"',
      );
      assert.equal(
        editor.graph?.channels?.[1]?.exit,
        'rest',
        '2-level ancestor channel from H->L:leaf must update exit none -> rest',
      );
      using gAfterEmit = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfterEmit.getNodeCount(), 3);
      assert.equal(gAfterEmit.getChannelCount(), 2);
      assert.equal(gAfterEmit.getEntryCount(), 1);

      // Revert L.leaf from emit -> conceptless: ancestor channel must revert exit rest -> none
      editor.renderNodeInspector(insp.el, 0);
      const conceptSel2 = insp.controls.get('#node-concept');
      assert.ok(conceptSel2?.onchange);
      conceptSel2.onchange({ target: { value: '' } });
      assert.equal(
        editor.graph?.channels?.[1]?.exit,
        'none',
        '2-level ancestor channel from H->L:leaf must revert exit rest -> none',
      );
      using gRestored = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gRestored.dumpJson(), gBefore.dumpJson(), 'reverted nested concept must restore exact dumpJson');

      return 'root->H->L concept toggle updated ancestor channel exit none->rest->none with clean native compilation';
    });

    // -----------------------------------------------------------------------
    // 3. M-02: Nested validation provenance
    // -----------------------------------------------------------------------
    runCheck('M-02:nested-validation-provenance', () => {
      // 3a. Exact Codex unused broken subgraph repro
      const unusedBrokenDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'valid-root', measure: 'mana' }],
        subgraphs: {
          unused: {
            nodes: [{ name: 'bad-child' }],
          },
        },
      };

      const info = inspectGraphForWorld(sandbox, 'rpg', unusedBrokenDoc);
      assert.equal(info.valid, false, 'unused broken subgraph must fail validation');
      assert.ok(info.validationError, 'validationError must be populated');
      assert.equal(info.validationError.name, 'UNRESOLVED_MEASURE');
      assert.notEqual(
        info.validationError.targetKey,
        'node:1',
        'must never blame innocent root node:1',
      );
      assert.equal(info.validationError.targetKey, 'sub:["unused"]:1');
      assert.deepEqual(info.validationError.targetAncestors, []);
      assert.ok(
        info.validationError.targetPath &&
          info.validationError.targetPath.includes('unused') &&
          !info.validationError.targetPath.includes('valid-root'),
        `targetPath must point into unused subgraph, got ${JSON.stringify(info.validationError.targetPath)}`,
      );

      // 3b. Deeply nested unused broken subgraph (`outer/inner`)
      const deepUnusedDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'valid-root', measure: 'mana' }],
        subgraphs: {
          outer: {
            nodes: [{ name: 'ok-mid', measure: 'mana' }],
            subgraphs: {
              inner: {
                nodes: [{ name: 'bad-deep' }],
              },
            },
          },
        },
      };
      const deepInfo = inspectGraphForWorld(sandbox, 'rpg', deepUnusedDoc);
      assert.equal(deepInfo.valid, false);
      assert.equal(deepInfo.validationError?.targetKey, 'sub:["outer","inner"]:1');
      assert.ok(
        deepInfo.validationError?.targetPath?.includes('outer/inner') &&
          !deepInfo.validationError.targetPath.includes('valid-root'),
        `deep targetPath mismatch: ${JSON.stringify(deepInfo.validationError?.targetPath)}`,
      );

      // 3c. `BlueprintEditor.prototype.getOffendingLocation` respects explicit `targetKey: null`
      const { editor } = createHeadlessEditor(bp, unusedBrokenDoc, serializedSandboxLex);
      editor.inspection = {
        valid: false,
        validationError: {
          code: 7,
          name: 'UNRESOLVED_MEASURE',
          instanceId: 0,
          nodeId: 1,
          exitKind: 0,
          targetKey: null,
          targetPath: 'unused',
          targetAncestors: [],
        },
      };
      const locNull = editor.getOffendingLocation();
      assert.ok(locNull !== null);
      assert.equal(
        locNull.targetKey,
        null,
        'explicit targetKey: null must NOT fall back to innocent root node:1',
      );
      assert.equal(locNull.targetAncestors.size, 0);

      // Contrast: legacy payload omitting `targetKey` property completely still falls back
      editor.inspection = {
        valid: false,
        validationError: {
          code: 7,
          name: 'UNRESOLVED_MEASURE',
          instanceId: 0,
          nodeId: 1,
          exitKind: 0,
        },
      };
      const locLegacy = editor.getOffendingLocation();
      assert.equal(locLegacy?.targetKey, 'node:1');

      return `unused=${info.validationError.targetKey} (${info.validationError.targetPath}), deep=${deepInfo.validationError?.targetKey}, explicit targetKey:null respected`;
    });

    // 3b. M-02 / N-03 Round-2: unresolved concept without throwing + sibling A->B non-misattribution
    runCheck('M-02/N-03:unresolved-concept-no-throw-and-sibling-provenance', () => {
      // 3b-1. `{ "concept": "absent" }` returns structured UNRESOLVED_CONCEPT without throwing
      const absentConceptDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ concept: 'absent' }],
      };
      const resAbsent = inspectGraphForWorld(sandbox, 'rpg', absentConceptDoc);
      assert.equal(resAbsent.valid, false, '{ concept: "absent" } must fail validation');
      assert.ok(resAbsent.validationError, '{ concept: "absent" } must populate validationError');
      assert.equal(resAbsent.validationError.name, 'UNRESOLVED_CONCEPT');
      assert.equal(resAbsent.validationError.code, 10);
      assert.equal(resAbsent.validationError.targetKey, 'node:1');

      // 3b-2. `{ "concept": "absent", "measure": null }` returns structured UNRESOLVED_CONCEPT without throwing
      const absentNullMeasureDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ concept: 'absent', measure: null }],
      };
      const resAbsentNull = inspectGraphForWorld(sandbox, 'rpg', absentNullMeasureDoc);
      assert.equal(resAbsentNull.valid, false, '{ concept: "absent", measure: null } must fail validation');
      assert.ok(resAbsentNull.validationError, '{ concept: "absent", measure: null } must populate validationError');
      assert.equal(resAbsentNull.validationError.name, 'UNRESOLVED_CONCEPT');
      assert.equal(resAbsentNull.validationError.code, 10);
      assert.equal(resAbsentNull.validationError.targetKey, 'node:1');

      // 3b-3. Sibling `A(absent concept, measure:"mana") -> B(missing measure)` must NEVER blame B
      const siblingAbDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          A: {
            nodes: [{ name: 'a', measure: 'mana', concept: 'absent' }],
            instances: [{ graph: 'B', name: 'b_inst' }],
            channels: [{ from: 'a', to: { instance: 'b_inst', node: 'b' }, weight: 1 }],
          },
          B: {
            nodes: [{ name: 'b' }],
          },
        },
        instances: [{ graph: 'A', name: 'a_inst' }],
      };
      const resSibling = inspectGraphForWorld(sandbox, 'rpg', siblingAbDoc);
      assert.equal(resSibling.valid, false, 'sibling A->B doc must fail validation');
      assert.ok(resSibling.validationError, 'sibling A->B doc must populate validationError');
      assert.equal(resSibling.validationError.name, 'UNRESOLVED_CONCEPT');
      assert.notEqual(
        resSibling.validationError.targetKey,
        'sub:["B"]:1',
        'UNRESOLVED_CONCEPT in sibling A must NEVER blame B (sub:["B"]:1)',
      );
      assert.equal(
        resSibling.validationError.targetKey,
        'sub:["A"]:1',
        `expected strict targetKey sub:["A"]:1, got ${JSON.stringify(resSibling.validationError.targetKey)}`,
      );
      assert.ok(
        !(resSibling.validationError.targetPath ?? '').includes('B:b'),
        `targetPath must never blame B:b, got ${JSON.stringify(resSibling.validationError.targetPath)}`,
      );

      return `absent=${resAbsent.validationError.name}(${resAbsent.validationError.targetKey}), absent+null=${resAbsentNull.validationError.name}(${resAbsentNull.validationError.targetKey}), sibling A->B target=${String(resSibling.validationError.targetKey)}`;
    });

    // -----------------------------------------------------------------------
    // 4. M-03: Uninstantiated subgraphs do not alter live execution / trace
    // -----------------------------------------------------------------------
    runCheck('M-03:uninstantiated-subgraph-trace-isolation', () => {
      const baseDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'in', measure: 'mana' }],
      };
      const withUnusedDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'in', measure: 'mana' }],
        subgraphs: {
          unused_jet: {
            nodes: [
              {
                name: 'jet',
                measure: 'heat',
                concept: 'projectile',
                params: projectileParams({ upkeepRate: 0 }),
              },
            ],
          },
          unused_neg_emit: {
            nodes: [
              {
                name: 'cool',
                measure: 'heat',
                concept: 'emit',
                params: emitParams({ sign: -1 }),
              },
            ],
          },
        },
      };

      using gBase = compileNativeGraph(sandbox.lexicon, baseDoc);
      using gUnused = compileNativeGraph(sandbox.lexicon, withUnusedDoc);
      assert.equal(gUnused.dumpJson(), gBase.dumpJson(), 'unused subgraph must not change native dumpJson');

      assert.equal(hasContinuousJet(baseDoc), false);
      assert.equal(
        hasContinuousJet(withUnusedDoc),
        false,
        'unused projectile(upkeepRate:0) subgraph must NOT trigger hasContinuousJet',
      );
      assert.equal(
        extractMeasureSigns(withUnusedDoc, sandbox).has('heat'),
        false,
        'unused emit(sign:-1) subgraph must NOT pollute extractMeasureSigns',
      );

      // Positive control: instantiated continuous jet DOES trigger hasContinuousJet
      const instantiatedJetDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'in', measure: 'mana' }],
        subgraphs: withUnusedDoc.subgraphs,
        instances: [{ graph: 'unused_jet', name: 'live_jet' }],
        channels: [{ from: 'in', to: { instance: 'live_jet', node: 'jet' }, weight: 1 }],
      };
      assert.equal(hasContinuousJet(instantiatedJetDoc), true);

      const traceOpts = { budget: 240, maxSeconds: 0.1, settle: 0, seed: 1 } as const;
      const trBase = recordTrace(ctx, sandbox, 'rpg', baseDoc, traceOpts);
      const trUnused = recordTrace(ctx, sandbox, 'rpg', withUnusedDoc, traceOpts);

      assert.equal(trBase.result.inflow, 240);
      assert.equal(trUnused.result.inflow, 240);
      assert.equal(trBase.result.cancelled, false);
      assert.equal(trUnused.result.cancelled, false);
      assert.equal(trUnused.result.t, trBase.result.t, 'trace duration must be identical');
      assert.equal(trUnused.frames.length, trBase.frames.length, 'trace frame count must be identical');
      assert.equal(trUnused.result.unhandled, trBase.result.unhandled);
      assert.equal(trUnused.result.delivered, trBase.result.delivered);
      assert.equal(trUnused.result.held, trBase.result.held);
      assert.equal(trUnused.result.diagnostics, 0);

      return `identical dumpJson, hasContinuousJet=false, inflow=${trUnused.result.inflow}, duration=${trUnused.result.t.toFixed(4)}s, cancelled=false`;
    });

    // -----------------------------------------------------------------------
    // 5. M-04: Raw JSON validation before normalization & identifier preservation
    // -----------------------------------------------------------------------
    runCheck('M-04:raw-json-validation-and-exact-identifiers', () => {
      // 5a. `inspectGraphForWorld` rejects all 5 raw invalid documents
      const invalidCases: Array<{ label: string; doc: unknown }> = [
        {
          label: 'wrong-format',
          doc: { format: 'ogmr-graph/0.0.0', nodes: [{ name: 'in', measure: 'mana' }] },
        },
        {
          label: 'negative-bandwidth',
          doc: {
            format: 'ogmr-graph/1.0.0',
            nodes: [
              { name: 'in', measure: 'mana' },
              { name: 'out', measure: 'mana' },
            ],
            channels: [{ from: 1, to: 2, weight: 1, bandwidth: -1 }],
          },
        },
        {
          label: 'fractional-from-ref',
          doc: {
            format: 'ogmr-graph/1.0.0',
            nodes: [
              { name: 'in', measure: 'mana' },
              { name: 'out', measure: 'mana' },
            ],
            channels: [{ from: 1.5, to: 2, weight: 1 }],
          },
        },
        {
          label: 'unknown-channel-field',
          doc: {
            format: 'ogmr-graph/1.0.0',
            nodes: [
              { name: 'in', measure: 'mana' },
              { name: 'out', measure: 'mana' },
            ],
            channels: [{ from: 1, to: 2, weight: 1, unknownField: 123 }],
          },
        },
        {
          label: 'empty-nodes-array',
          doc: { format: 'ogmr-graph/1.0.0', nodes: [] },
        },
      ];

      for (const tc of invalidCases) {
        const res = inspectGraphForWorld(sandbox, 'rpg', tc.doc);
        assert.equal(res.valid, false, `raw invalid doc (${tc.label}) must be rejected`);
        assert.ok(
          res.jsonError !== null || res.validationError !== null || res.errors.length > 0,
          `raw invalid doc (${tc.label}) must return structured error detail`,
        );
      }

      // 5b. Verify `viz/public/app.js` `#btn-json-apply` inspects raw JSON string BEFORE normalization
      const appJsSource = fs.readFileSync(path.join(__dirname, 'public', 'app.js'), 'utf8');
      const applyStart = appJsSource.indexOf("$('btn-json-apply').onclick");
      assert.ok(applyStart >= 0, 'could not locate #btn-json-apply handler in viz/public/app.js');
      const applyEndMarker = appJsSource.indexOf("$('btn-prev-preset').onclick", applyStart);
      const applySlice = appJsSource.slice(
        applyStart,
        applyEndMarker > applyStart ? applyEndMarker : applyStart + 2600,
      );
      const inspectMatch = /postJson\(\s*['"]\/api\/graph\/inspect['"]\s*,\s*\{[\s\S]*?\}\s*\)/.exec(applySlice);
      assert.ok(inspectMatch, '#btn-json-apply must call postJson("/api/graph/inspect", ...)');
      assert.equal(
        /\bgraph\s*:\s*parsed\b/.test(inspectMatch[0]),
        false,
        '#btn-json-apply must pass RAW JSON text (not JS-parsed object) to /api/graph/inspect so duplicate keys and overflow are caught natively',
      );
      assert.equal(
        /toSchemaCleanGraph/.test(inspectMatch[0]),
        false,
        '#btn-json-apply must NOT clean/normalize before /api/graph/inspect',
      );
      const inspectIdx = inspectMatch.index;
      const guardIdx = applySlice.indexOf('if (!info || !info.valid)');
      const cleanIdx = applySlice.indexOf('toSchemaCleanGraph(');
      const setGraphIdx = applySlice.indexOf('editor.setGraph(');
      assert.ok(guardIdx > inspectIdx, '#btn-json-apply must gate Apply on `if (!info || !info.valid)`');
      assert.ok(cleanIdx > guardIdx, '#btn-json-apply must NOT normalize/clean before validation');
      assert.ok(
        applySlice.slice(guardIdx, cleanIdx).includes('return;'),
        '#btn-json-apply must return early without mutating state when inspection fails',
      );
      assert.ok(setGraphIdx > cleanIdx, '#btn-json-apply must NOT mutate editor graph before validation');

      // 5c. Exact identifier preservation (`"A"` vs `" A "`) across normalizeGraphDoc & toSchemaCleanGraph
      const spacedIdDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          'A': { nodes: [{ name: 'n', measure: 'm' }] },
          ' A ': { nodes: [{ name: ' n ', measure: 'k' }] },
        },
        instances: [
          { graph: 'A', name: 'i' },
          { graph: ' A ', name: ' i ' },
        ],
        channels: [
          { from: { instance: 'i', node: 'n' }, to: { instance: ' i ', node: ' n ' }, weight: 1 },
        ],
      };

      const normalized = bp.normalizeGraphDoc(spacedIdDoc);
      const cleaned = bp.toSchemaCleanGraph(normalized);

      assert.ok(
        Object.prototype.hasOwnProperty.call(cleaned.subgraphs ?? {}, 'A'),
        'key "A" must be preserved verbatim',
      );
      assert.ok(
        Object.prototype.hasOwnProperty.call(cleaned.subgraphs ?? {}, ' A '),
        'key " A " must be preserved verbatim without trimming',
      );
      assert.equal(cleaned.instances?.[0]?.graph, 'A');
      assert.equal(cleaned.instances?.[0]?.name, 'i');
      assert.equal(cleaned.instances?.[1]?.graph, ' A ');
      assert.equal(cleaned.instances?.[1]?.name, ' i ');
      assert.equal(cleaned.subgraphs?.['A']?.nodes?.[0]?.name, 'n');
      assert.equal(cleaned.subgraphs?.[' A ']?.nodes?.[0]?.name, ' n ');

      using gOrigSpaced = compileNativeGraph(minimal.lexicon, spacedIdDoc);
      using gCleanSpaced = compileNativeGraph(minimal.lexicon, cleaned);
      assert.equal(gCleanSpaced.dumpJson(), gOrigSpaced.dumpJson(), 'spaced-identifier dumpJson diverged');
      assert.deepEqual(
        getFlattenedMeasureNames(minimal.lexicon, gCleanSpaced),
        ['m', 'k'],
        '"A" vs " A " must stay [m, k] on ogmr.dll (never collapse to [k, k])',
      );
      assert.equal(gCleanSpaced.getChannelAt(0).fromNodeId, 1);
      assert.equal(gCleanSpaced.getChannelAt(0).toNodeId, 2);

      return '5/5 raw invalid docs rejected, app.js inspects raw JSON text before cleaning, "A" vs " A " preserved verbatim as [m,k]';
    });

    // 5b-r2. M-04 Round-2: raw JSON string duplicate keys & numeric overflow rejected by `inspectGraphForWorld`
    runCheck('M-04b:raw-json-duplicate-keys-and-overflow', () => {
      const dupKeyJson =
        '{"format":"ogmr-graph/1.0.0","nodes":[{"measure":"heat","measure":"mana"}]}';
      const dupRes = inspectGraphForWorld(sandbox, 'rpg', dupKeyJson);
      assert.equal(dupRes.valid, false, 'raw JSON string with duplicate keys must be rejected');
      assert.ok(dupRes.jsonError, 'duplicate keys must produce structured jsonError');
      assert.equal(dupRes.jsonError.name, 'DUPLICATE_NAME');

      const overflowJson =
        '{"format":"ogmr-graph/1.0.0","nodes":[{"measure":"mana"},{"measure":"mana"}],"channels":[{"from":1,"to":2,"weight":1,"bandwidth":1e400}]}';
      const ovfRes = inspectGraphForWorld(sandbox, 'rpg', overflowJson);
      assert.equal(ovfRes.valid, false, 'raw JSON string with bandwidth: 1e400 overflow must be rejected');
      assert.ok(ovfRes.jsonError, 'bandwidth: 1e400 overflow must produce structured jsonError');

      return `duplicate keys rejected (${dupRes.jsonError.name}), overflow 1e400 rejected (${ovfRes.jsonError.name})`;
    });

    // 5c-r2. M-04 Round-2: `"__proto__"` subgraph key survives normalize/clean/canonicalize & compiles on ogmr.dll
    runCheck('M-04c:proto-subgraph-key-preservation', () => {
      const rawProtoJson =
        '{"format":"ogmr-graph/1.0.0","subgraphs":{"__proto__":{"nodes":[{"name":"n","measure":"mana"}]}},"instances":[{"graph":"__proto__","name":"p"}]}';
      const protoDoc = JSON.parse(rawProtoJson) as V1GraphDoc;
      assert.equal(
        Object.prototype.hasOwnProperty.call(protoDoc.subgraphs ?? {}, '__proto__'),
        true,
        'JSON.parse baseline must create own "__proto__" subgraph property',
      );

      using gOrigProto = compileNativeGraph(sandbox.lexicon, protoDoc);
      assert.equal(gOrigProto.getNodeCount(), 1);
      assert.equal(gOrigProto.getEntryCount(), 1);

      const normProto = bp.normalizeGraphDoc(protoDoc);
      assert.equal(
        Object.prototype.hasOwnProperty.call(normProto.subgraphs ?? {}, '__proto__'),
        true,
        'normalizeGraphDoc must preserve own "__proto__" subgraph property',
      );

      const cleanProto = bp.toSchemaCleanGraph(normProto);
      assert.equal(
        Object.prototype.hasOwnProperty.call(cleanProto.subgraphs ?? {}, '__proto__'),
        true,
        'toSchemaCleanGraph must preserve own "__proto__" subgraph property',
      );
      using gCleanProto = compileNativeGraph(sandbox.lexicon, cleanProto);
      assert.equal(gCleanProto.dumpJson(), gOrigProto.dumpJson(), 'cleaned "__proto__" dumpJson diverged');

      const canonProto = bp.canonicalizeGraphDoc(protoDoc);
      assert.equal(
        Object.prototype.hasOwnProperty.call(canonProto.graph.subgraphs ?? {}, '__proto__'),
        true,
        'canonicalizeGraphDoc must preserve own "__proto__" subgraph property',
      );
      using gCanonProto = compileNativeGraph(sandbox.lexicon, canonProto.graph);
      assert.equal(gCanonProto.dumpJson(), gOrigProto.dumpJson(), 'canonicalized "__proto__" dumpJson diverged');

      const inspectProto = inspectGraphForWorld(sandbox, 'rpg', rawProtoJson);
      assert.equal(inspectProto.valid, true, 'inspectGraphForWorld must accept "__proto__" subgraph');
      assert.equal(inspectProto.entries.length, 1);

      return '"__proto__" subgraph survived normalizeGraphDoc, toSchemaCleanGraph, canonicalizeGraphDoc, inspectGraphForWorld & native ogmr.dll';
    });

    // 5d-r2. M-04 Round-2: `inspectSeq` race check verifying older inspection cannot overwrite Apply
    await runCheckAsync('M-04d:inspectSeq-race-guard-on-json-apply', async () => {
      const appJsSource = fs.readFileSync(path.join(__dirname, 'public', 'app.js'), 'utf8');

      // 1. Verify `runInspect()` guards commits on `seq !== inspectSeq`
      const runInspectStart = appJsSource.indexOf('async function runInspect()');
      assert.ok(runInspectStart >= 0, 'could not locate runInspect() in viz/public/app.js');
      const runInspectEnd = appJsSource.indexOf('async function fetchPresetGraph', runInspectStart);
      const runInspectSlice = appJsSource.slice(
        runInspectStart,
        runInspectEnd > runInspectStart ? runInspectEnd : runInspectStart + 700,
      );
      assert.ok(
        /\+\+\s*inspectSeq/.test(runInspectSlice),
        'runInspect() must increment inspectSeq',
      );
      assert.ok(
        /if\s*\(\s*seq\s*!==\s*inspectSeq\s*\)\s*return\s*;/.test(runInspectSlice),
        'runInspect() must drop stale responses when seq !== inspectSeq',
      );

      // 2. Verify `#btn-json-apply` advances `inspectSeq` before committing inspection
      const applyStart = appJsSource.indexOf("$('btn-json-apply').onclick");
      assert.ok(applyStart >= 0, 'could not locate #btn-json-apply handler in viz/public/app.js');
      const applyEnd = appJsSource.indexOf("$('btn-prev-preset').onclick", applyStart);
      const applySlice = appJsSource.slice(
        applyStart,
        applyEnd > applyStart ? applyEnd : applyStart + 2600,
      );
      const bumpMatch = /\+\+\s*inspectSeq|inspectSeq\s*\+\+|inspectSeq\s*\+=\s*1/.exec(applySlice);
      assert.ok(
        bumpMatch,
        '#btn-json-apply must advance inspectSeq so an older in-flight runInspect() cannot overwrite Apply',
      );
      const setInspIdx = applySlice.indexOf('editor.setInspection(');
      assert.ok(setInspIdx > 0, '#btn-json-apply must call editor.setInspection(...)');
      assert.ok(
        bumpMatch.index < setInspIdx,
        '#btn-json-apply must advance inspectSeq BEFORE calling editor.setInspection(...)',
      );

      // 3. Exercise out-of-order async settlement under the verified `inspectSeq` discipline
      let seqCounter = 0;
      let appliedTag = '';
      let resolveOld!: (tag: string) => void;
      const oldInspectPromise = new Promise<string>((resolve) => {
        resolveOld = resolve;
      });
      const oldInspectTask = (async () => {
        const mySeq = ++seqCounter;
        const result = await oldInspectPromise;
        if (mySeq !== seqCounter) return;
        appliedTag = result;
      })();

      // Apply completes before the older inspection settles, advancing `seqCounter`
      const applySeq = ++seqCounter;
      if (applySeq === seqCounter) {
        appliedTag = 'apply-fresh';
      }
      // Older inspection now resolves late and MUST NOT overwrite Apply
      resolveOld('stale-old-inspect');
      await oldInspectTask;
      assert.equal(
        appliedTag,
        'apply-fresh',
        'older in-flight inspection must never overwrite Apply state',
      );

      return 'runInspect() seq!==inspectSeq guard + #btn-json-apply inspectSeq advancement before setInspection verified';
    });

    // -----------------------------------------------------------------------
    // 6. M-06: Concept nodes never classified as automatic `IN`
    // -----------------------------------------------------------------------
    runCheck('M-06:concept-nodes-never-auto-in', () => {
      // Minimal adapter for checking Execution rejection of 0-entry graphs
      using ab = new AdapterBuilder<undefined>(ctx);
      ab.setInChannelStep((_w, _info, inCtx) => { inCtx.close(); })
        .setOutChannelOpen(() => {})
        .setOutChannelPulse(() => {})
        .setOutChannelStream(() => {})
        .setOutChannelClose(() => {});
      using probeAdapter = ab.build();

      // 6a. Standalone concept node with explicit measure (`emit` on sandbox lexicon)
      const soloEmitDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'solo_emit', measure: 'heat', concept: 'emit', params: emitParams({ radius: 2 }) }],
      };
      using gEmit = compileNativeGraph(sandbox.lexicon, soloEmitDoc);
      assert.equal(gEmit.getEntryCount(), 0, 'standalone emit concept node must have entryCount === 0');
      assert.throws(
        () => {
          using _ex = new Execution(gEmit, probeAdapter);
        },
        (err: unknown) => err instanceof OgmrError && err.status === Status.VALIDATION_FAILED,
        'Execution must reject 0-entry standalone emit graph with VALIDATION_FAILED',
      );

      // 6b. Standalone concept node with unique allowedMeasure omitting explicit `measure`
      const soloZapDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'solo_zap', concept: 'zap' }],
      };
      using gZap = compileNativeGraph(minimal.lexicon, soloZapDoc);
      assert.equal(gZap.getEntryCount(), 0, 'unique-measure concept node must have entryCount === 0');
      assert.throws(
        () => {
          using _ex = new Execution(gZap, probeAdapter);
        },
        (err: unknown) => err instanceof OgmrError && err.status === Status.VALIDATION_FAILED,
        'Execution must reject 0-entry standalone unique-measure concept graph with VALIDATION_FAILED',
      );

      // 6c. `isAutoInNode` in both `lexicons-api.ts` and `blueprint.js`
      assert.equal(apiIsAutoInNode({ concept: 'emit' }, 0), false);
      assert.equal(apiIsAutoInNode({ concept: 'zap' }, 0), false);
      assert.equal(apiIsAutoInNode({ concept: null }, 0), true);
      assert.equal(apiIsAutoInNode({ concept: null }, 1), false);
      assert.equal(bp.isAutoInNode({ concept: 'emit' }, 0), false);
      assert.equal(bp.isAutoInNode({ concept: 'zap' }, 0), false);
      assert.equal(bp.isAutoInNode({ concept: null }, 0), true);
      assert.equal(bp.isAutoInNode({ concept: null }, 1), false);

      // 6d. `buildRunGraphMeta` & `inspectGraphForWorld` report 0 autoIn / 0 entries
      const meta = buildRunGraphMeta(soloEmitDoc, sandbox);
      assert.equal(meta.autoInNodes.length, 0, 'buildRunGraphMeta must have 0 concept nodes in autoInNodes');
      assert.equal(meta.nodesByConcept.get('emit')?.length, 1);

      const inspectEmit = inspectGraphForWorld(sandbox, 'rpg', soloEmitDoc);
      assert.equal(inspectEmit.valid, true);
      assert.equal(inspectEmit.entries.length, 0);

      // 6e. Blueprint card rendering never assigns `AUTO IN` badge or `role-autoin` to concept node
      const { editor: edConcept } = createHeadlessEditor(bp, soloEmitDoc, serializedSandboxLex);
      assert.deepEqual(edConcept.computeScopeInDegrees([]).autoIn, [false]);
      assert.equal(
        edConcept.nodesEl.innerHTML.includes('AUTO IN'),
        false,
        'Blueprint card HTML must NOT render AUTO IN badge on concept node',
      );
      assert.equal(
        edConcept.nodesEl.innerHTML.includes('role-autoin'),
        false,
        'Blueprint card HTML must NOT assign role-autoin class to concept node',
      );
      assert.ok(
        edConcept.nodesEl.innerHTML.includes('role-action'),
        'Blueprint card HTML should render concept node with role-action',
      );

      // Positive control: conceptless router DOES render AUTO IN
      const routerDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'in', measure: 'mana' }],
      };
      const { editor: edRouter } = createHeadlessEditor(bp, routerDoc, serializedSandboxLex);
      assert.deepEqual(edRouter.computeScopeInDegrees([]).autoIn, [true]);
      assert.ok(edRouter.nodesEl.innerHTML.includes('AUTO IN'));
      assert.ok(edRouter.nodesEl.innerHTML.includes('role-autoin'));

      return 'explicit-measure & unique-measure concept nodes: entryCount=0, Execution->VALIDATION_FAILED, isAutoInNode=false, autoInNodes=0, Blueprint card 0 AUTO IN badges';
    });

    // -----------------------------------------------------------------------
    // 7. N-07: Collision-free path keys (`"A/B"` vs `["A", "B"]`)
    // -----------------------------------------------------------------------
    runCheck('N-07:collision-free-path-keys', () => {
      const collisionDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          'A/B': {
            nodes: [{ name: 'slash_leaf', measure: 'heat', concept: 'emit', params: emitParams({ radius: 2 }) }],
          },
          A: {
            subgraphs: {
              B: {
                nodes: [{ name: 'nested_leaf', measure: 'frost', concept: 'emit', params: emitParams({ radius: 2 }) }],
              },
            },
            instances: [{ graph: 'B', name: 'b_inst' }],
          },
        },
        nodes: [{ name: 'in', measure: 'mana' }],
        instances: [
          { graph: 'A/B', name: 'ab_inst' },
          { graph: 'A', name: 'a_inst' },
        ],
        channels: [
          { from: 'in', to: { instance: 'ab_inst', node: 'slash_leaf' }, weight: 0.5 },
          { from: 'in', to: { instance: 'a_inst', node: 1 }, weight: 0.5 },
        ],
      };

      // Native compilation succeeds cleanly with 3 distinct nodes
      using gCol = compileNativeGraph(sandbox.lexicon, collisionDoc);
      assert.equal(gCol.getNodeCount(), 3);
      assert.deepEqual(getFlattenedMeasureNames(sandbox.lexicon, gCol), ['mana', 'heat', 'frost']);

      // 7a. `flattenGraphDoc` produces strictly distinct `defKey`s
      const flat = flattenGraphDoc(collisionDoc, sandbox);
      const slashNode = flat.nodes.find((n) => n.node.name === 'slash_leaf');
      const nestedNode = flat.nodes.find((n) => n.node.name === 'nested_leaf');
      assert.ok(slashNode && nestedNode, 'both slash_leaf and nested_leaf must be present');
      assert.equal(slashNode.defKey, 'sub:["A/B"]:1');
      assert.equal(nestedNode.defKey, 'sub:["A","B"]:1');
      assert.notEqual(slashNode.defKey, nestedNode.defKey);

      // 7b. `inspectGraphForWorld` populates both distinct `nodeStatus` keys and distinct error provenance
      const infoValid = inspectGraphForWorld(sandbox, 'rpg', collisionDoc);
      assert.equal(infoValid.valid, true);
      assert.ok('sub:["A/B"]:1' in infoValid.nodeStatus, 'missing nodeStatus for sub:["A/B"]:1');
      assert.ok('sub:["A","B"]:1' in infoValid.nodeStatus, 'missing nodeStatus for sub:["A","B"]:1');

      const brokenSlashDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'in', measure: 'mana' }],
        subgraphs: {
          'A/B': { nodes: [{ name: 'bad_slash' }] },
          A: { subgraphs: { B: { nodes: [{ name: 'ok_nested', measure: 'frost' }] } } },
        },
      };
      const brokenNestedDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'in', measure: 'mana' }],
        subgraphs: {
          'A/B': { nodes: [{ name: 'ok_slash', measure: 'heat' }] },
          A: { subgraphs: { B: { nodes: [{ name: 'bad_nested' }] } } },
        },
      };
      const errSlash = inspectGraphForWorld(sandbox, 'rpg', brokenSlashDoc);
      const errNested = inspectGraphForWorld(sandbox, 'rpg', brokenNestedDoc);
      assert.equal(errSlash.valid, false);
      assert.equal(errNested.valid, false);
      assert.equal(errSlash.validationError?.targetKey, 'sub:["A/B"]:1');
      assert.equal(errNested.validationError?.targetKey, 'sub:["A","B"]:1');
      assert.notEqual(errSlash.validationError?.targetKey, errNested.validationError?.targetKey);

      // 7c. `blueprint.js` & `lexicons-api.ts` key constructors match 1:1 and never collide
      assert.equal(bp.makeNodeDefKey(['A/B'], 0), 'sub:["A/B"]:1');
      assert.equal(bp.makeNodeDefKey(['A', 'B'], 0), 'sub:["A","B"]:1');
      assert.equal(apiMakeNodeDefKey(['A/B'], 0), bp.makeNodeDefKey(['A/B'], 0));
      assert.equal(apiMakeNodeDefKey(['A', 'B'], 0), bp.makeNodeDefKey(['A', 'B'], 0));
      assert.notEqual(bp.makeInstCardKey(['A/B'], 0), bp.makeInstCardKey(['A', 'B'], 0));
      assert.equal(apiMakeInstCardKey(['A/B'], 0), bp.makeInstCardKey(['A/B'], 0));
      assert.notEqual(bp.makeWireKey(['A/B'], 0), bp.makeWireKey(['A', 'B'], 0));
      assert.equal(apiMakeWireKey(['A/B'], 0), bp.makeWireKey(['A/B'], 0));
      assert.notEqual(bp.scopePathKey(['A/B']), bp.scopePathKey(['A', 'B']));

      return 'sub:["A/B"]:1 vs sub:["A","B"]:1 strictly distinct across flattenGraphDoc, inspectGraphForWorld, and blueprint.js';
    });

    // -----------------------------------------------------------------------
    // 8. MAJOR-01: Normalize incompatible outgoing exits after scope replacement
    // -----------------------------------------------------------------------
    runCheck('MAJOR-01:scope-replacement-exit-normalization', () => {
      // 8a. Bidirectional router <-> emit replacement & compatible concept exit preservation
      const routerPreset = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'slot_node', measure: 'heat' }],
      };
      const emitPresetA = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'slot_node', measure: 'heat', concept: 'emit', params: emitParams({ radius: 2 }) }],
      };
      const emitPresetB = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'slot_node', measure: 'heat', concept: 'emit', params: emitParams({ radius: 3 }) }],
      };

      const hostDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          slot: {
            nodes: [{ name: 'slot_node', measure: 'heat' }],
          },
        },
        nodes: [{ name: 'sink', measure: 'heat' }],
        instances: [{ graph: 'slot', name: 's' }],
        channels: [
          { from: { instance: 's', node: 1 }, to: 'sink', exit: 'none', weight: 1 },
        ],
      };

      const { editor } = createHeadlessEditor(bp, hostDoc, serializedSandboxLex);
      editor.scopePath = ['slot'];

      // Router -> emit normalizes none -> rest and compiles cleanly on ogmr.dll
      assert.equal(editor.replaceActiveScopeWithPreset(emitPresetA, { title: 'emit-A' }), true);
      assert.equal(
        editor.graph?.channels?.[0]?.exit,
        'rest',
        'router -> emit replacement must normalize retained parent exit none -> rest',
      );
      {
        using g = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // Compatible concept exit ('flow') is preserved across concept -> concept replacement
      editor.graph!.channels![0]!.exit = 'flow';
      assert.equal(editor.replaceActiveScopeWithPreset(emitPresetB, { title: 'emit-B' }), true);
      assert.equal(
        editor.graph?.channels?.[0]?.exit,
        'flow',
        'concept -> concept replacement must preserve compatible exit "flow"',
      );
      {
        using g = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // Emit ('flow') -> router normalizes flow -> none and compiles cleanly on ogmr.dll
      assert.equal(editor.replaceActiveScopeWithPreset(routerPreset, { title: 'router-back' }), true);
      assert.equal(
        editor.graph?.channels?.[0]?.exit,
        'none',
        'emit -> router replacement must normalize retained parent exit flow -> none',
      );
      {
        using g = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(editor.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // Also verify emit ('rest') -> router normalizes rest -> none across 2-level ancestor (`root -> outer -> slot`)
      const nestedHostDoc = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          outer: {
            subgraphs: {
              slot: {
                nodes: [{ name: 'inner', measure: 'heat' }],
              },
            },
            instances: [{ graph: 'slot', name: 'sl' }],
          },
        },
        nodes: [{ name: 'sink', measure: 'heat' }],
        instances: [{ graph: 'outer', name: 'out' }],
        channels: [
          { from: { instance: 'out', node: 1 }, to: 'sink', exit: 'none', weight: 1 },
        ],
      };
      const { editor: nestedEd } = createHeadlessEditor(bp, nestedHostDoc, serializedSandboxLex);
      nestedEd.scopePath = ['outer', 'slot'];
      assert.equal(nestedEd.replaceActiveScopeWithPreset(emitPresetA, { title: 'nested-emit' }), true);
      assert.equal(nestedEd.graph?.channels?.[0]?.exit, 'rest');
      {
        using g = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(nestedEd.graph));
        assert.equal(g.getChannelCount(), 1);
      }
      assert.equal(nestedEd.replaceActiveScopeWithPreset(routerPreset, { title: 'nested-router' }), true);
      assert.equal(nestedEd.graph?.channels?.[0]?.exit, 'none');
      {
        using g = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(nestedEd.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // 8b. Specific `noita-wand:timer-fireworks-cascade` slot 3 check (router slot 3 -> emit slot 3 -> router)
      const fireworksEntry = resolveCatalogueEntry(
        new URLSearchParams({ id: 'noita-wand:timer-fireworks-cascade' }),
      );
      assert.ok(fireworksEntry, 'missing noita-wand:timer-fireworks-cascade preset');
      const fireworksDoc = fireworksEntry.graph();
      const fwRouters = [
        { name: 'r1', measure: 'heat' },
        { name: 'r2', measure: 'heat' },
        { name: 'r3', measure: 'heat' },
      ];
      const fwHost = {
        format: 'ogmr-graph/1.0.0',
        subgraphs: { slot: { nodes: fwRouters } },
        nodes: [{ name: 'sink', measure: 'heat' }],
        instances: [{ graph: 'slot', name: 's' }],
        channels: [
          { from: { instance: 's', node: 3 }, to: 'sink', exit: 'none', weight: 1 },
        ],
      };
      const { editor: fwEd } = createHeadlessEditor(bp, fwHost, serializedSandboxLex);
      fwEd.scopePath = ['slot'];
      assert.equal(
        fwEd.replaceActiveScopeWithPreset(fireworksDoc, { title: 'timer-fireworks-cascade' }),
        true,
      );
      assert.equal(
        fwEd.graph?.channels?.[0]?.exit,
        'rest',
        'noita-wand:timer-fireworks-cascade slot 3 must normalize none -> rest',
      );
      {
        using g = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(fwEd.graph));
        assert.ok(g.getNodeCount() > 3);
      }
      assert.equal(
        fwEd.replaceActiveScopeWithPreset({ format: 'ogmr-graph/1.0.0', nodes: fwRouters }, { title: 'routers-back' }),
        true,
      );
      assert.equal(
        fwEd.graph?.channels?.[0]?.exit,
        'none',
        'reverting noita-wand:timer-fireworks-cascade slot 3 back to router must normalize rest -> none',
      );
      {
        using g = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(fwEd.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // 8c. Sweep ALL 483 eligible catalogue presets replacing a router slot with an emit slot
      let eligibleCount = 0;
      for (const meta of CATALOGUE_METADATA) {
        const entry = resolveCatalogueEntry(new URLSearchParams({ id: meta.id }));
        assert.ok(entry, `catalogue entry missing: ${meta.id}`);
        const presetDoc = entry.graph();
        const flat = flattenGraphDoc(presetDoc, sandbox);
        const outRest = new Array<number>(flat.nodes.length).fill(0);
        for (const e of flat.edges) {
          if (e.exit === 'rest') outRest[e.fromFlatIdx] = (outRest[e.fromFlatIdx] ?? 0) + e.weight;
        }
        const emitIdx0 = flat.nodes.findIndex(
          (n, idx) => n.node.concept === 'emit' && (outRest[idx] ?? 0) === 0,
        );
        if (emitIdx0 < 0) continue;
        eligibleCount++;
        const slot1 = emitIdx0 + 1;
        const emitMeasure = flat.inferredMeasures[emitIdx0] || 'mana';
        const routers = Array.from({ length: slot1 }, (_, i) => ({
          name: `r${i + 1}`,
          measure: emitMeasure,
        }));
        const sweepHost = {
          format: 'ogmr-graph/1.0.0',
          subgraphs: { slot: { nodes: routers } },
          nodes: [{ name: 'sink', measure: emitMeasure }],
          instances: [{ graph: 'slot', name: 's' }],
          channels: [
            { from: { instance: 's', node: slot1 }, to: 'sink', exit: 'none', weight: 1 },
          ],
        };
        const { editor: sweepEd } = createHeadlessEditor(bp, sweepHost, serializedSandboxLex);
        sweepEd.scopePath = ['slot'];
        assert.equal(sweepEd.replaceActiveScopeWithPreset(presetDoc, { title: meta.id }), true);
        assert.equal(
          sweepEd.graph?.channels?.[0]?.exit,
          'rest',
          `${meta.id} slot ${slot1} must normalize parent exit none -> rest`,
        );
        using gSweep = compileNativeGraph(sandbox.lexicon, bp.toSchemaCleanGraph(sweepEd.graph));
        assert.ok(gSweep.getNodeCount() >= slot1);
      }
      assert.equal(
        eligibleCount,
        483,
        `expected 483 eligible catalogue presets with a free emit slot, got ${eligibleCount}`,
      );

      return `router<->emit (none<->rest, flow preserved), 2-level nested, noita-wand:timer-fireworks-cascade slot 3, and all ${eligibleCount}/${eligibleCount} eligible catalogue presets compiled cleanly`;
    });

    // -----------------------------------------------------------------------
    // 9. MAJOR-03: Native raw declaration order, sequential dependency order, and cast jsonError
    // -----------------------------------------------------------------------
    runCheck('MAJOR-03:native-order-sequential-deps-and-cast-jsonError', () => {
      // 9a. Raw JSON declaration order: "A" (1 param) before "1" (3 params) vs reversed "1" before "A"
      const rawABefore1 =
        '{"format":"ogmr-graph/1.0.0","subgraphs":{"A":{"nodes":[{"name":"a","measure":"heat","concept":"emit","params":[1]}]},"1":{"nodes":[{"name":"one","measure":"heat","concept":"emit","params":[1,2,3]}]}}}';
      const raw1BeforeA =
        '{"format":"ogmr-graph/1.0.0","subgraphs":{"1":{"nodes":[{"name":"one","measure":"heat","concept":"emit","params":[1,2,3]}]},"A":{"nodes":[{"name":"a","measure":"heat","concept":"emit","params":[1]}]}}}';

      assert.deepEqual(extractRawSubgraphKeyOrders(rawABefore1)?.subgraphKeys, ['A', '1']);
      assert.deepEqual(extractRawSubgraphKeyOrders(raw1BeforeA)?.subgraphKeys, ['1', 'A']);

      const resABefore1 = inspectGraphForWorld(sandbox, 'rpg', rawABefore1);
      assert.equal(resABefore1.valid, false);
      assert.equal(resABefore1.validationError?.name, 'INVALID_PARAM_COUNT');
      assert.equal(resABefore1.validationError?.value, 1);
      assert.equal(
        resABefore1.validationError?.targetKey,
        'sub:["A"]:1',
        'raw declaration order "A" before "1" must target sub:["A"]:1, NOT sub:["1"]:1',
      );

      const res1BeforeA = inspectGraphForWorld(sandbox, 'rpg', raw1BeforeA);
      assert.equal(res1BeforeA.valid, false);
      assert.equal(res1BeforeA.validationError?.name, 'INVALID_PARAM_COUNT');
      assert.equal(res1BeforeA.validationError?.value, 3);
      assert.equal(
        res1BeforeA.validationError?.targetKey,
        'sub:["1"]:1',
        'raw declaration order "1" before "A" must target sub:["1"]:1, NOT sub:["A"]:1',
      );

      // Even when BOTH "A" and "1" carry the exact same scalar value=1, raw declaration order wins
      const rawSameValABefore1 =
        '{"format":"ogmr-graph/1.0.0","subgraphs":{"A":{"nodes":[{"name":"a","measure":"heat","concept":"emit","params":[1]}]},"1":{"nodes":[{"name":"one","measure":"heat","concept":"emit","params":[9]}]}}}';
      const resSameVal = inspectGraphForWorld(sandbox, 'rpg', rawSameValABefore1);
      assert.equal(resSameVal.valid, false);
      assert.equal(resSameVal.validationError?.targetKey, 'sub:["A"]:1');

      // 9b. Sequential dependency before later self-cycle (`A -> [B, A]` with `C` also failing)
      const seqDepBeforeCycleRaw = JSON.stringify({
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          A: {
            nodes: [{ name: 'ok', measure: 'mana' }],
            instances: [{ graph: 'B' }, { graph: 'A' }],
          },
          B: {
            nodes: [{ name: 'bad_b', measure: 'heat', concept: 'emit', params: [1] }],
          },
          C: {
            nodes: [{ name: 'bad_c', measure: 'heat', concept: 'emit', params: [1, 2, 3] }],
          },
        },
      });
      const resSeqDep = inspectGraphForWorld(sandbox, 'rpg', seqDepBeforeCycleRaw);
      assert.equal(resSeqDep.valid, false);
      assert.equal(resSeqDep.validationError?.name, 'INVALID_PARAM_COUNT');
      assert.equal(resSeqDep.validationError?.value, 1);
      assert.equal(
        resSeqDep.validationError?.targetKey,
        'sub:["B"]:1',
        'sequential dependency B before later self-cycle A must target sub:["B"]:1, NOT sub:["C"]:1',
      );

      // 9c. LiveSession.cast passes rawText + err.jsonError so competing MISSING_FIELD vs
      //     VALIDATION_FAILED on INVALID_PARAM_COUNT targets sub:["B"]:1 identically to inspect
      const competingJsonErrRaw =
        '{"format":"ogmr-graph/1.0.0","subgraphs":{"B":{"nodes":[{"name":"b","measure":"heat","concept":"emit","params":[]}]},"1":{"nodes":[{"name":"one","measure":"heat","concept":"emit"}]}}}';
      const competingCallerRaw = JSON.stringify({
        format: 'ogmr-graph/1.0.0',
        subgraphs: {
          Caller: {
            nodes: [{ name: 'c', measure: 'mana' }],
            instances: [{ graph: 'B' }],
          },
          A: {
            nodes: [{ name: 'a', measure: 'heat', concept: 'emit', params: [1] }],
          },
          B: {
            nodes: [{ name: 'b', measure: 'heat', concept: 'emit', params: { radius: 1 } }],
          },
        },
      });

      const inspectComp1 = inspectGraphForWorld(sandbox, 'rpg', competingJsonErrRaw);
      const inspectComp2 = inspectGraphForWorld(sandbox, 'rpg', competingCallerRaw);
      assert.equal(inspectComp1.valid, false);
      assert.equal(inspectComp1.jsonError?.name, 'VALIDATION_FAILED');
      assert.equal(inspectComp1.validationError?.name, 'INVALID_PARAM_COUNT');
      assert.equal(inspectComp1.validationError?.targetKey, 'sub:["B"]:1');

      assert.equal(inspectComp2.valid, false);
      assert.equal(inspectComp2.jsonError?.name, 'MISSING_FIELD');
      assert.equal(inspectComp2.validationError?.name, 'INVALID_PARAM_COUNT');
      assert.equal(inspectComp2.validationError?.targetKey, 'sub:["B"]:1');

      const session = new LiveSession('audit-major-03', ctx, sandbox, 'rpg');
      try {
        const castComp1 = session.cast(competingJsonErrRaw);
        assert.equal(castComp1.ok, false);
        assert.equal(castComp1.jsonError?.name, inspectComp1.jsonError?.name);
        assert.equal(
          castComp1.validationError?.targetKey,
          'sub:["B"]:1',
          'LiveSession.cast must preserve raw declaration order + jsonError to target sub:["B"]:1',
        );

        const castComp2 = session.cast(competingCallerRaw);
        assert.equal(castComp2.ok, false);
        assert.equal(castComp2.jsonError?.name, inspectComp2.jsonError?.name);
        assert.equal(
          castComp2.validationError?.targetKey,
          'sub:["B"]:1',
          'LiveSession.cast with competing MISSING_FIELD vs VALIDATION_FAILED must target sub:["B"]:1 identically to inspect',
        );

        const castSeq = session.cast(seqDepBeforeCycleRaw);
        assert.equal(castSeq.ok, false);
        assert.equal(castSeq.validationError?.targetKey, 'sub:["B"]:1');
      } finally {
        session.dispose();
      }

      return 'raw order A<1 -> sub:["A"]:1 & 1<A -> sub:["1"]:1, sequential A->[B,A] -> sub:["B"]:1, LiveSession.cast matches /api/graph/inspect 1:1';
    });

    // -----------------------------------------------------------------------
    // 10. MAJOR-04: Loopback HTTP `/api/session/:id/cast` raw graph extraction
    // -----------------------------------------------------------------------
    await runCheckAsync('MAJOR-04:http-cast-raw-inline-object-extraction', async () => {
      const studio = createStudioServer();
      try {
        await new Promise<void>((resolveListen, rejectListen) => {
          studio.server.once('error', rejectListen);
          studio.server.listen(0, '127.0.0.1', () => {
            studio.server.off('error', rejectListen);
            resolveListen();
          });
        });
        const addr = studio.server.address() as AddressInfo;
        const baseUrl = `http://127.0.0.1:${addr.port}`;

        const postRaw = async (
          urlPath: string,
          rawBody: string,
        ): Promise<{ status: number; body: Record<string, unknown> }> => {
          const res = await fetch(`${baseUrl}${urlPath}`, {
            method: 'POST',
            headers: { 'content-type': 'application/json' },
            body: rawBody,
          });
          const body = (await res.json()) as Record<string, unknown>;
          return { status: res.status, body };
        };

        // Create live session
        const createRes = await postRaw('/api/session', JSON.stringify({ world: 'rpg' }));
        assert.equal(createRes.status, 200);
        const sid = String(createRes.body.sessionId ?? '');
        assert.ok(sid.length > 0, 'sessionId must be non-empty');

        try {
          const dupGraphSlice =
            '{"format":"ogmr-graph/1.0.0","nodes":[{"measure":"heat","measure":"mana"}]}';
          const ovfGraphSlice =
            '{"format":"ogmr-graph/1.0.0","nodes":[{"measure":"mana"},{"measure":"mana"}],"channels":[{"from":1,"to":2,"weight":1,"bandwidth":1e400}]}';
          const rawOrderSlice =
            '{"format":"ogmr-graph/1.0.0","subgraphs":{"A":{"nodes":[{"name":"a","measure":"heat","concept":"emit","params":[1]}]},"1":{"nodes":[{"name":"one","measure":"heat","concept":"emit","params":[1,2,3]}]}}}';

          // Compare inspect vs cast across BOTH `"graph"` and `"magic"` inline objects
          for (const field of ['graph', 'magic'] as const) {
            const dupPayload = `{"world":"rpg","${field}":${dupGraphSlice}}`;
            const dupInspect = await postRaw('/api/graph/inspect', dupPayload);
            assert.equal(dupInspect.status, 200);
            assert.equal(dupInspect.body.valid, false);
            assert.equal((dupInspect.body.jsonError as { name?: string } | null)?.name, 'DUPLICATE_NAME');

            const dupCast = await postRaw(`/api/session/${sid}/cast`, dupPayload);
            assert.equal(
              dupCast.status,
              400,
              `inline ${field} duplicate keys on /cast must return HTTP 400`,
            );
            assert.equal(dupCast.body.ok, false);
            assert.equal(
              (dupCast.body.jsonError as { name?: string } | null)?.name,
              'DUPLICATE_NAME',
              `inline ${field} duplicate keys on /cast must report DUPLICATE_NAME`,
            );

            const ovfPayload = `{"world":"rpg","${field}":${ovfGraphSlice}}`;
            const ovfInspect = await postRaw('/api/graph/inspect', ovfPayload);
            assert.equal(ovfInspect.status, 200);
            assert.equal(ovfInspect.body.valid, false);
            assert.equal((ovfInspect.body.jsonError as { name?: string } | null)?.name, 'SYNTAX');

            const ovfCast = await postRaw(`/api/session/${sid}/cast`, ovfPayload);
            assert.equal(
              ovfCast.status,
              400,
              `inline ${field} bandwidth:1e400 on /cast must return HTTP 400`,
            );
            assert.equal(ovfCast.body.ok, false);
            assert.equal(
              (ovfCast.body.jsonError as { name?: string } | null)?.name,
              'SYNTAX',
              `inline ${field} bandwidth:1e400 on /cast must report SYNTAX`,
            );
          }

          // String payloads on /cast also reject duplicate keys & 1e400 with HTTP 400
          const dupStrCast = await postRaw(
            `/api/session/${sid}/cast`,
            JSON.stringify({ graph: dupGraphSlice }),
          );
          assert.equal(dupStrCast.status, 400);
          assert.equal((dupStrCast.body.jsonError as { name?: string } | null)?.name, 'DUPLICATE_NAME');

          const ovfStrCast = await postRaw(
            `/api/session/${sid}/cast`,
            JSON.stringify({ magic: ovfGraphSlice }),
          );
          assert.equal(ovfStrCast.status, 400);
          assert.equal((ovfStrCast.body.jsonError as { name?: string } | null)?.name, 'SYNTAX');

          // Inline object raw declaration order on /cast also targets sub:["A"]:1
          const orderCast = await postRaw(
            `/api/session/${sid}/cast`,
            `{"graph":${rawOrderSlice}}`,
          );
          assert.equal(orderCast.status, 400);
          assert.equal(
            (orderCast.body.validationError as { targetKey?: string } | null)?.targetKey,
            'sub:["A"]:1',
          );

          // Positive control: valid inline graph succeeds with HTTP 200
          const validCast = await postRaw(
            `/api/session/${sid}/cast`,
            JSON.stringify({
              graph: { format: 'ogmr-graph/1.0.0', nodes: [{ name: 'in', measure: 'mana' }] },
            }),
          );
          assert.equal(validCast.status, 200);
          assert.equal(validCast.body.ok, true);
        } finally {
          await fetch(`${baseUrl}/api/session/${sid}`, { method: 'DELETE' });
        }
      } finally {
        await studio.close();
      }

      return 'loopback /api/session/:id/cast rejected inline & string duplicate keys (DUPLICATE_NAME) and 1e400 (SYNTAX) on both "graph" and "magic" with HTTP 400 matching /api/graph/inspect';
    });

    // -----------------------------------------------------------------------
    // 11. MINOR-01: Cancel pending debounce timer at the START of `#btn-json-apply`
    // -----------------------------------------------------------------------
    await runCheckAsync('MINOR-01:json-apply-cancels-pending-debounce-timer', async () => {
      const appJsSource = fs.readFileSync(path.join(__dirname, 'public', 'app.js'), 'utf8');
      const applyStart = appJsSource.indexOf("$('btn-json-apply').onclick");
      assert.ok(applyStart >= 0, 'could not locate #btn-json-apply handler in viz/public/app.js');
      const applyEnd = appJsSource.indexOf("$('btn-prev-preset').onclick", applyStart);
      const applySlice = appJsSource.slice(
        applyStart,
        applyEnd > applyStart ? applyEnd : applyStart + 2600,
      );

      const firstClearIdx = applySlice.indexOf('clearTimeout(inspectTimer)');
      const seqBumpMatch = /\+\+\s*inspectSeq/.exec(applySlice);
      const awaitInspectIdx = applySlice.indexOf("await postJson('/api/graph/inspect'");

      assert.ok(firstClearIdx > 0, '#btn-json-apply must call clearTimeout(inspectTimer)');
      assert.ok(seqBumpMatch, '#btn-json-apply must advance inspectSeq');
      assert.ok(awaitInspectIdx > 0, '#btn-json-apply must await /api/graph/inspect');
      assert.ok(
        firstClearIdx < seqBumpMatch.index,
        '#btn-json-apply must cancel pending inspectTimer BEFORE incrementing inspectSeq',
      );
      assert.ok(
        firstClearIdx < awaitInspectIdx,
        '#btn-json-apply must cancel pending inspectTimer BEFORE awaiting HTTP validation',
      );
      assert.ok(
        applySlice.slice(firstClearIdx, seqBumpMatch.index).includes('inspectTimer = null'),
        '#btn-json-apply must reset inspectTimer = null immediately after clearTimeout',
      );

      // Behavioral simulation: queued debounce timer (10ms) must NOT fire while Apply awaits (40ms)
      let inspectTimer: ReturnType<typeof setTimeout> | null = null;
      let inspectSeq = 0;
      let timerFiredCount = 0;
      let installedGraph: V1GraphDoc | null = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'old', measure: 'mana' }],
      };

      const runInspect = (): void => {
        inspectTimer = null;
        timerFiredCount++;
        ++inspectSeq;
      };

      // Queue pending debounce timer just like `scheduleInspect()`
      inspectTimer = setTimeout(runInspect, 10);

      // Execute Apply handler matching `viz/public/app.js`: clearTimeout BEFORE seq++ and await!
      const incomingValidDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        nodes: [{ name: 'fresh_applied', measure: 'heat' }],
      };
      const runApply = async (): Promise<void> => {
        if (inspectTimer) {
          clearTimeout(inspectTimer);
          inspectTimer = null;
        }
        const seq = ++inspectSeq;
        await new Promise<void>((resolveDelay) => setTimeout(resolveDelay, 40));
        if (seq !== inspectSeq) return;
        installedGraph = incomingValidDoc;
      };

      await runApply();
      assert.equal(timerFiredCount, 0, 'cancelled debounce timer must never fire while Apply awaits');
      assert.equal(inspectSeq, 1, 'inspectSeq must not be superseded by cancelled timer');
      assert.equal(
        installedGraph?.nodes?.[0]?.name,
        'fresh_applied',
        'Apply must install the new valid graph instead of aborting on stale seq',
      );

      return 'clearTimeout(inspectTimer) + inspectTimer=null verified before seq++ and await; queued timer cancelled cleanly and fresh graph installed';
    });

    const passed = results.filter((r) => r.passed).length;
    const failed = results.length - passed;
    const elapsedMs = Math.round(performance.now() - t0);
    console.log('================================================================================');
    console.log(
      `STUDIO AUDIT SUMMARY: ${passed}/${results.length} passed, ${failed} failed | elapsed: ${elapsedMs} ms`,
    );
    console.log('================================================================================');
    if (failed > 0) {
      process.exitCode = 1;
    }
  } finally {
    minimal.lexicon.release();
    sandbox.lexicon.release();
  }
}

await main();
