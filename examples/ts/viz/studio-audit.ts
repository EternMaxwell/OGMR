/**
 * OGMR v1.0.0 Multi-Lexicon Studio Regression & Security Hygiene Audit Suite
 * (`examples/ts/viz/studio-audit.ts`).
 *
 * Fail-closed automated regression suite exercising:
 * 1. Multi-lexicon `/api/lexicons` schema, 5-layer registry (`ogmr.core.v1`,
 *    `ogmr.physical.v1`, `ogmr.alchemy.v1`, `ogmr.social.v1`, `ogmr.occult.v1`),
 *    zero-enum-param hygiene (`PARAM_ENUMS` absent), and `discreteFloor` metadata.
 * 2. Headless `BlueprintEditor` multi-lexicon switching, lexicon-aware node defaults,
 *    and discrete-floor vs continuous-scalar node inspector rendering.
 * 3. Strict layer validation (`ogmr.physical.v1` rejecting alchemy `oil`/`imbue`),
 *    cross-domain compatibility warnings (`social`/`occult` vs `rpg`), incompatible
 *    cast rejection, and live multi-domain SSE execution with exact conservation
 *    (`maxImbalance <= 1e-9`) and zero diagnostics.
 * 4. Every preserved Codex Round-1, Round-2, and Final Sign-Off Studio regression
 *    (`B-01`, `B-02`, `M-02`, `M-03`, `M-04`, `M-06`, `N-03`, `N-07`, `MAJOR-01`,
 *    `MAJOR-03`, `MAJOR-04`, `MINOR-01`) plus static asset path-traversal hardening
 *    (`resolvePublicAssetPath`) and live `/api/catalogue`, `/api/trace`, `/api/summary`.
 *
 * Run via:
 *   node examples/ts/viz/studio-audit.ts
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import http from 'node:http';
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
} from '@ogmr/node';
import {
  ALCHEMY_LEXICON_ID,
  CORE_LEXICON_ID,
  DISCRETE_FLOOR_PARAMS,
  LEXICON_IDS,
  OCCULT_LEXICON_ID,
  PHYSICAL_LEXICON_ID,
  SOCIAL_LEXICON_ID,
  areaPolygonParams,
  buildLexiconRegistry,
  holdParams,
  imbueParams,
  manifestParams,
  projectileParams,
  type CompiledLexiconRegistry,
} from '../presets/lexicon.ts';
import type { LexiconId, V1GraphDoc } from '../presets/types.ts';
import {
  CARD_NAMES,
  CATALOGUE_METADATA,
  PRESET_COUNTS,
  WORLD_META,
  WORLD_NAMES,
  resolveCatalogueEntry,
} from './catalogue.ts';
import {
  WORLD_LEXICON,
  extractRawSubgraphKeyOrders,
  flattenGraphDoc,
  inspectGraphForWorld,
  isAutoInNode as apiIsAutoInNode,
  makeInstCardKey as apiMakeInstCardKey,
  makeNodeDefKey as apiMakeNodeDefKey,
  makeWireKey as apiMakeWireKey,
  serializeLexiconRegistry,
  type SerializedLexicon,
  type SerializedLexiconRegistry,
  type SerializedParam,
} from './lexicons-api.ts';
import {
  createStudioServer,
  resolvePublicAssetPath,
} from './server.ts';
import {
  buildRunGraphMeta,
  LiveSession,
  type LiveFramePacket,
} from './session.ts';
import {
  extractMeasureSigns,
  hasContinuousJet,
  recordTrace,
} from './trace.ts';
import { createOccultAdapter } from '../worlds/occult/adapter.ts';
import { createSocialAdapter } from '../worlds/social/adapter.ts';
import { createSpatialAdapter } from '../worlds/spatial-adapter.ts';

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

interface BlueprintParamSpec {
  name: string;
  min: number;
  max: number;
  defaultValue?: number;
  discreteFloor?: boolean;
  doc?: string;
}

interface BlueprintConceptSpec {
  id: string | number;
  name: string;
  allowedMeasures: string[];
  params: BlueprintParamSpec[];
  doc?: string;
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
  onLexiconChange: (lexId: string) => void;
  onNotify: (msg: string) => void;
  onOpenPresetPicker: (opts?: unknown) => void;
  lexiconRegistry: Record<string, unknown>;
  worldLexiconMap: Record<string, unknown>;
  activeLexiconId: string;
  lexicon: unknown;
  measureList: Array<{ id: string | number; name: string }>;
  conceptList: BlueprintConceptSpec[];
  conceptMap: Map<string, BlueprintConceptSpec>;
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

  setLexiconRegistry(lexRegistryPayload: unknown, preferredLexiconId?: string | null): void;
  setLexicon(lexData: unknown): void;
  selectLexicon(lexId: string, opts?: { updateGraph?: boolean }): void;
  isDiscreteFloorParam(conceptName: string, spec: BlueprintParamSpec): boolean;
  getParamValue(node: unknown, conceptDef: BlueprintConceptSpec, pIndex: number): number;
  setParamValue(
    node: unknown,
    conceptDef: BlueprintConceptSpec,
    pIndex: number,
    value: number,
  ): void;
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
  serializedLexicon: SerializedLexiconRegistry | SerializedLexicon,
  preferredLexiconId?: LexiconId | null,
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
  editor.onLexiconChange = () => {};
  editor.onNotify = (msg) => { notifications.push(msg); };
  editor.onOpenPresetPicker = () => {};
  editor.lexiconRegistry = Object.create(null) as Record<string, unknown>;
  editor.worldLexiconMap = Object.create(null) as Record<string, unknown>;
  editor.activeLexiconId = ALCHEMY_LEXICON_ID;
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

  if ('lexicons' in serializedLexicon) {
    editor.setLexiconRegistry(serializedLexicon, preferredLexiconId ?? null);
  } else {
    editor.setLexicon(serializedLexicon);
  }
  editor.graph = bp.normalizeGraphDoc(rawDoc, preferredLexiconId ?? editor.activeLexiconId);
  if (
    !preferredLexiconId &&
    editor.graph.lexicon &&
    Object.prototype.hasOwnProperty.call(editor.lexiconRegistry, editor.graph.lexicon)
  ) {
    editor.selectLexicon(editor.graph.lexicon, { updateGraph: false });
  } else {
    editor.render();
  }
  return { editor, notifications, lastEmitted: () => emitted };
}

/* ========================================================================= */
/* 2. Native OGMR Runtime, Raw HTTP & Live SSE Helpers                       */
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

function sumValues(rec: Readonly<Record<string, number>> | undefined): number {
  if (!rec) return 0;
  let total = 0;
  for (const v of Object.values(rec)) {
    if (Number.isFinite(v)) total += v;
  }
  return total;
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

/**
 * Issues a raw HTTP/1.1 GET request without WHATWG URL path normalization so
 * traversal sequences (`/../`, `/%2e%2e/`, `%00`, `%ZZ`) reach the server verbatim.
 */
function rawHttpGet(
  port: number,
  rawPath: string,
): Promise<{ status: number; body: string }> {
  return new Promise((resolve, reject) => {
    const req = http.request(
      {
        host: '127.0.0.1',
        port,
        method: 'GET',
        path: rawPath,
      },
      (res) => {
        const chunks: Buffer[] = [];
        res.on('data', (chunk: Buffer) => chunks.push(chunk));
        res.on('end', () => {
          resolve({
            status: res.statusCode ?? 0,
            body: Buffer.concat(chunks).toString('utf8'),
          });
        });
      },
    );
    req.on('error', reject);
    req.end();
  });
}

interface SseStreamHandle {
  readonly frames: LiveFramePacket[];
  waitForFrame(
    predicate: (frame: LiveFramePacket) => boolean,
    timeoutMs?: number,
  ): Promise<LiveFramePacket>;
  close(): void;
}

function connectSseStream(port: number, sessionId: string): Promise<SseStreamHandle> {
  return new Promise((resolveConnect, rejectConnect) => {
    const frames: LiveFramePacket[] = [];
    const waiters: Array<{
      predicate: (frame: LiveFramePacket) => boolean;
      resolve: (frame: LiveFramePacket) => void;
      reject: (err: Error) => void;
      timer: ReturnType<typeof setTimeout>;
    }> = [];
    let buffer = '';
    let closed = false;
    let connected = false;

    const req = http.get(
      {
        host: '127.0.0.1',
        port,
        path: `/api/session/${sessionId}/stream`,
        headers: { accept: 'text/event-stream' },
      },
      (res) => {
        const status = res.statusCode ?? 0;
        const ctype = String(res.headers['content-type'] ?? '');
        if (status !== 200 || !ctype.includes('text/event-stream')) {
          res.resume();
          rejectConnect(
            new Error(`SSE connect failed: status=${status}, content-type=${ctype}`),
          );
          return;
        }

        const close = (): void => {
          if (closed) return;
          closed = true;
          while (waiters.length > 0) {
            const w = waiters.shift()!;
            clearTimeout(w.timer);
            w.reject(new Error('SSE stream closed before matching frame arrived'));
          }
          res.destroy();
          req.destroy();
        };

        const waitForFrame = (
          predicate: (frame: LiveFramePacket) => boolean,
          timeoutMs = 2500,
        ): Promise<LiveFramePacket> => {
          for (const existing of frames) {
            if (predicate(existing)) return Promise.resolve(existing);
          }
          if (closed) {
            return Promise.reject(new Error('SSE stream already closed'));
          }
          return new Promise<LiveFramePacket>((resolve, reject) => {
            const timer = setTimeout(() => {
              const idx = waiters.findIndex((w) => w.resolve === resolve);
              if (idx >= 0) waiters.splice(idx, 1);
              reject(
                new Error(
                  `Timed out after ${timeoutMs}ms waiting for SSE frame (received ${frames.length} frames)`,
                ),
              );
            }, timeoutMs);
            waiters.push({ predicate, resolve, reject, timer });
          });
        };

        res.setEncoding('utf8');
        res.on('data', (chunk: string) => {
          buffer += chunk;
          let sepIdx = buffer.indexOf('\n\n');
          while (sepIdx >= 0) {
            const block = buffer.slice(0, sepIdx);
            buffer = buffer.slice(sepIdx + 2);
            for (const line of block.split(/\r?\n/)) {
              if (!line.startsWith('data: ')) continue;
              try {
                const pkt = JSON.parse(line.slice(6)) as LiveFramePacket;
                frames.push(pkt);
                for (let i = waiters.length - 1; i >= 0; i--) {
                  const w = waiters[i]!;
                  if (w.predicate(pkt)) {
                    clearTimeout(w.timer);
                    waiters.splice(i, 1);
                    w.resolve(pkt);
                  }
                }
              } catch {
                // Ignore non-JSON comments/keepalives
              }
            }
            sepIdx = buffer.indexOf('\n\n');
          }
        });

        res.on('error', () => {
          // Expected on explicit teardown via res.destroy()
        });

        connected = true;
        resolveConnect({ frames, waitForFrame, close });
      },
    );

    req.on('error', (err) => {
      if (!connected) rejectConnect(err);
    });
  });
}

/* ========================================================================= */
/* 3. Suite Runner                                                           */
/* ========================================================================= */

interface AuditResult {
  readonly id: string;
  readonly passed: boolean;
  readonly detail: string;
}

function assertDiscreteFloorMap(
  lexRegistry: SerializedLexiconRegistry,
): { checkedTrue: number; checkedFalse: number } {
  const requiredTrue: ReadonlyArray<[LexiconId, string, string]> = [
    [CORE_LEXICON_ID, 'pulse_repeat', 'count'],
    [CORE_LEXICON_ID, 'split_echo', 'count'],
    [PHYSICAL_LEXICON_ID, 'area_polygon', 'sides'],
    [PHYSICAL_LEXICON_ID, 'scatter', 'count'],
    [PHYSICAL_LEXICON_ID, 'pulse_repeat', 'count'],
    [PHYSICAL_LEXICON_ID, 'projectile', 'bounce'],
    [PHYSICAL_LEXICON_ID, 'projectile', 'pierce'],
    [PHYSICAL_LEXICON_ID, 'chain', 'maxHops'],
    [PHYSICAL_LEXICON_ID, 'sense_entity', 'minCount'],
    [PHYSICAL_LEXICON_ID, 'sense_hostile', 'minCount'],
    [PHYSICAL_LEXICON_ID, 'sense_ally', 'minCount'],
    [ALCHEMY_LEXICON_ID, 'area_polygon', 'sides'],
    [SOCIAL_LEXICON_ID, 'propagate', 'maxHops'],
    [SOCIAL_LEXICON_ID, 'scope_neighbors', 'depth'],
    [OCCULT_LEXICON_ID, 'walk_bloodline', 'maxHops'],
    [OCCULT_LEXICON_ID, 'walk_covenant', 'maxHops'],
    [OCCULT_LEXICON_ID, 'walk_resonance', 'maxHops'],
    [OCCULT_LEXICON_ID, 'walk_curse', 'maxHops'],
  ];

  for (const [lexId, conceptName, paramName] of requiredTrue) {
    const lex = lexRegistry.lexicons[lexId];
    assert.ok(lex, `missing lexicon ${lexId}`);
    const concept = lex.concepts.find((c) => c.name === conceptName);
    assert.ok(concept, `missing concept ${conceptName} in ${lexId}`);
    const param = concept.params.find((p) => p.name === paramName);
    assert.ok(param, `missing param ${conceptName}:${paramName} in ${lexId}`);
    assert.equal(
      param.discreteFloor,
      true,
      `expected discreteFloor: true on ${lexId} ${conceptName}:${paramName}`,
    );
  }

  const requiredFalse: ReadonlyArray<[LexiconId, string, string]> = [
    [CORE_LEXICON_ID, 'hold', 'duration'],
    [CORE_LEXICON_ID, 'split_echo', 'decay'],
    [PHYSICAL_LEXICON_ID, 'area_polygon', 'radius'],
    [PHYSICAL_LEXICON_ID, 'projectile', 'speed'],
    [PHYSICAL_LEXICON_ID, 'projectile', 'gravity'],
    [PHYSICAL_LEXICON_ID, 'manifest', 'rate'],
    [SOCIAL_LEXICON_ID, 'propagate', 'minTrust'],
    [SOCIAL_LEXICON_ID, 'propagate', 'hopDelay'],
    [OCCULT_LEXICON_ID, 'walk_bloodline', 'hopDelay'],
    [OCCULT_LEXICON_ID, 'divine_entity', 'pierce'],
  ];

  for (const [lexId, conceptName, paramName] of requiredFalse) {
    const lex = lexRegistry.lexicons[lexId];
    const concept = lex.concepts.find((c) => c.name === conceptName);
    assert.ok(concept, `missing concept ${conceptName} in ${lexId}`);
    const param = concept.params.find((p) => p.name === paramName);
    assert.ok(param, `missing param ${conceptName}:${paramName} in ${lexId}`);
    assert.equal(
      param.discreteFloor,
      false,
      `expected discreteFloor: false on continuous scalar ${lexId} ${conceptName}:${paramName}`,
    );
  }

  // Cross-check EVERY DISCRETE_FLOOR_PARAMS entry is reflected in serialized lexicons
  for (const [conceptName, floorParams] of Object.entries(DISCRETE_FLOOR_PARAMS)) {
    let foundInAny = false;
    for (const lexId of LEXICON_IDS) {
      const c = lexRegistry.lexicons[lexId].concepts.find((x) => x.name === conceptName);
      if (!c) continue;
      foundInAny = true;
      for (const pName of floorParams) {
        const floorParam: SerializedParam | undefined = c.params.find((x) => x.name === pName);
        assert.ok(floorParam !== undefined, `${lexId} ${conceptName}:${pName} missing`);
        assert.equal(
          floorParam.discreteFloor,
          true,
          `${lexId} ${conceptName}:${pName} must have discreteFloor=true`,
        );
      }
    }
    assert.equal(foundInAny, true, `DISCRETE_FLOOR_PARAMS concept ${conceptName} not found in any lexicon`);
  }

  return { checkedTrue: requiredTrue.length, checkedFalse: requiredFalse.length };
}

async function main(): Promise<void> {
  const t0 = performance.now();
  const __dirname = path.dirname(fileURLToPath(import.meta.url));
  const blueprintUrl = new URL('./public/blueprint.js', import.meta.url).href;
  const bp = (await import(blueprintUrl)) as BlueprintModule;

  console.log('================================================================================');
  console.log(
    `OGMR v${VERSION.major}.${VERSION.minor}.${VERSION.patch} MULTI-LEXICON STUDIO AUDIT & SECURITY REGRESSION SUITE`,
  );
  console.log('================================================================================');

  using ctx = new Context({ maxActivationsPerStep: 4096, quantumEpsilon: 1e-10 });
  const registry: CompiledLexiconRegistry = buildLexiconRegistry(ctx);
  const serializedRegistry = serializeLexiconRegistry(registry);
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
    // =========================================================================
    // SECTION A: Multi-Lexicon Schema, Zero-Enum Hygiene & Blueprint Switching
    // =========================================================================

    runCheck('LEX-01:multi-lexicon-registry-and-zero-enum-params', () => {
      // 1a. Verify all 5 lexicons, inheritance chains, measure/concept counts, worldLexicon & default mirror
      assert.equal(serializedRegistry.default, ALCHEMY_LEXICON_ID);
      assert.equal(serializedRegistry.id, ALCHEMY_LEXICON_ID);
      assert.deepEqual(Object.keys(serializedRegistry.lexicons).sort(), [...LEXICON_IDS].sort());

      const expectedLayers: Record<LexiconId, { measures: number; concepts: number; imports: LexiconId[] }> = {
        'ogmr.core.v1': { measures: 0, concepts: 3, imports: [] },
        'ogmr.physical.v1': { measures: 10, concepts: 40, imports: [CORE_LEXICON_ID] },
        'ogmr.alchemy.v1': { measures: 20, concepts: 44, imports: [PHYSICAL_LEXICON_ID] },
        'ogmr.social.v1': { measures: 12, concepts: 22, imports: [CORE_LEXICON_ID] },
        'ogmr.occult.v1': { measures: 12, concepts: 25, imports: [CORE_LEXICON_ID] },
      };

      for (const lexId of LEXICON_IDS) {
        const layer = serializedRegistry.lexicons[lexId];
        const exp = expectedLayers[lexId];
        assert.equal(layer.id, lexId);
        assert.equal(layer.format, 'ogmr-lexicon/1.0.0');
        assert.deepEqual(layer.imports, exp.imports, `${lexId} imports mismatch`);
        assert.equal(layer.measures.length, exp.measures, `${lexId} measure count mismatch`);
        assert.equal(layer.concepts.length, exp.concepts, `${lexId} concept count mismatch`);
      }

      // Default convenience mirror matches `ogmr.alchemy.v1`
      assert.equal(serializedRegistry.measures.length, 20);
      assert.equal(serializedRegistry.concepts.length, 44);
      assert.deepEqual(serializedRegistry.worldLexicon, WORLD_LEXICON);
      assert.equal(Object.keys(serializedRegistry.worldLexicon).length, 8);
      assert.equal(serializedRegistry.worldLexicon.rpg, ALCHEMY_LEXICON_ID);
      assert.equal(serializedRegistry.worldLexicon.social, SOCIAL_LEXICON_ID);
      assert.equal(serializedRegistry.worldLexicon.occult, OCCULT_LEXICON_ID);

      // 1b. Verify `discreteFloor` flags across all 5 lexicons
      const floorStats = assertDiscreteFloorMap(serializedRegistry);

      // 1c. Verify `viz/public/blueprint.js` contains ZERO `PARAM_ENUMS` or legacy enum-dispatch switches
      const bpSource = fs.readFileSync(path.join(__dirname, 'public', 'blueprint.js'), 'utf8');
      const forbiddenTokens = [
        'PARAM_ENUMS',
        'data-enum-param',
        'MOD_KIND',
        'SENSOR_KIND',
        'pathMode',
        'tieKind',
        'targetMat',
      ];
      for (const tok of forbiddenTokens) {
        assert.equal(
          bpSource.includes(tok),
          false,
          `viz/public/blueprint.js must not contain legacy enum-dispatch token "${tok}"`,
        );
      }

      return `5/5 lexicons + worldLexicon(8) + default mirror verified, discreteFloor checked (${floorStats.checkedTrue} true / ${floorStats.checkedFalse} false), 0 PARAM_ENUMS in blueprint.js`;
    });

    runCheck('LEX-02:blueprint-multi-lexicon-switching-and-discrete-floor-inspector', () => {
      const startDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'in', measure: 'mana' }],
      };
      const { editor } = createHeadlessEditor(bp, startDoc, serializedRegistry, PHYSICAL_LEXICON_ID);

      // Verify lexicon dropdown includes all 5 lexicons
      for (const lexId of LEXICON_IDS) {
        assert.ok(
          editor.lexSelectEl.innerHTML.includes(`value="${lexId}"`),
          `lexSelectEl missing option for ${lexId}`,
        );
      }

      // Switch across all 5 lexicons in sequence and verify state + lexicon-aware `addDirectNode` defaults
      const switchSpecs: ReadonlyArray<{
        lexId: LexiconId;
        measures: number;
        concepts: number;
        mustHaveConcept: string;
        mustLackConcept: string | null;
        expectedActionConcept: string;
        expectedActionMeasure: string | null;
        expectedRouterMeasure: string | null;
      }> = [
        {
          lexId: PHYSICAL_LEXICON_ID,
          measures: 10,
          concepts: 40,
          mustHaveConcept: 'manifest',
          mustLackConcept: 'imbue',
          expectedActionConcept: 'manifest',
          expectedActionMeasure: 'heat',
          expectedRouterMeasure: 'mana',
        },
        {
          lexId: ALCHEMY_LEXICON_ID,
          measures: 20,
          concepts: 44,
          mustHaveConcept: 'imbue',
          mustLackConcept: 'express',
          expectedActionConcept: 'manifest',
          expectedActionMeasure: 'heat',
          expectedRouterMeasure: 'mana',
        },
        {
          lexId: SOCIAL_LEXICON_ID,
          measures: 12,
          concepts: 22,
          mustHaveConcept: 'express',
          mustLackConcept: 'manifest',
          expectedActionConcept: 'express',
          expectedActionMeasure: 'rumor',
          expectedRouterMeasure: 'attention',
        },
        {
          lexId: OCCULT_LEXICON_ID,
          measures: 12,
          concepts: 25,
          mustHaveConcept: 'walk_bloodline',
          mustLackConcept: 'express',
          expectedActionConcept: 'channel',
          expectedActionMeasure: 'spirit',
          expectedRouterMeasure: 'spirit',
        },
        {
          lexId: CORE_LEXICON_ID,
          measures: 0,
          concepts: 3,
          mustHaveConcept: 'hold',
          mustLackConcept: 'manifest',
          expectedActionConcept: 'hold',
          expectedActionMeasure: null,
          expectedRouterMeasure: null,
        },
      ];

      for (const spec of switchSpecs) {
        editor.selectLexicon(spec.lexId, { updateGraph: true });
        assert.equal(editor.activeLexiconId, spec.lexId);
        assert.equal(editor.graph?.lexicon, spec.lexId, `graph.lexicon must update to ${spec.lexId}`);
        assert.equal(editor.measureList.length, spec.measures, `${spec.lexId} measureList length`);
        assert.equal(editor.conceptList.length, spec.concepts, `${spec.lexId} conceptList length`);
        assert.equal(editor.conceptMap.has(spec.mustHaveConcept), true, `${spec.lexId} missing ${spec.mustHaveConcept}`);
        if (spec.mustLackConcept) {
          assert.equal(
            editor.conceptMap.has(spec.mustLackConcept),
            false,
            `${spec.lexId} must not expose ${spec.mustLackConcept}`,
          );
        }

        const beforeLen = editor.graph!.nodes!.length;
        editor.addDirectNode('action');
        const addedAction = editor.graph!.nodes![beforeLen]!;
        assert.equal(
          addedAction.concept,
          spec.expectedActionConcept,
          `${spec.lexId} addDirectNode('action') concept mismatch`,
        );
        assert.equal(
          addedAction.measure,
          spec.expectedActionMeasure,
          `${spec.lexId} addDirectNode('action') measure mismatch`,
        );

        editor.addDirectNode('router');
        const addedRouter = editor.graph!.nodes![beforeLen + 1]!;
        assert.equal(addedRouter.concept, null);
        assert.equal(
          addedRouter.measure,
          spec.expectedRouterMeasure,
          `${spec.lexId} addDirectNode('router') measure mismatch`,
        );
      }

      // Switch to alchemy and confirm alchemy-specific concept default (`imbue` -> `oil`)
      editor.selectLexicon(ALCHEMY_LEXICON_ID, { updateGraph: true });
      const idxBeforeImbue = editor.graph!.nodes!.length;
      editor.addDirectNode('imbue');
      assert.equal(editor.graph!.nodes![idxBeforeImbue]!.concept, 'imbue');
      assert.equal(editor.graph!.nodes![idxBeforeImbue]!.measure, 'oil');

      // Inspect `area_polygon` node: `sides` gets `floor(n)` badge + integer step="1",
      // while `radius` renders continuous decimal slider without `floor(n)` or enum select.
      const polyDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [
          {
            name: 'hex',
            measure: 'mana',
            concept: 'area_polygon',
            params: areaPolygonParams({ sides: 6, radius: 3.5 }),
          },
        ],
      };
      const { editor: polyEd } = createHeadlessEditor(bp, polyDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
      const insp = makeInteractiveInspectorStub();
      polyEd.renderNodeInspector(insp.el, 0);

      const html = insp.el.innerHTML;
      assert.ok(html.includes('bp-badge-floor'), 'area_polygon inspector must render bp-badge-floor');
      assert.ok(html.includes('floor(n)'), 'area_polygon inspector must render floor(n) badge for sides');
      assert.ok(
        html.includes('0=disk, 3=tri, 4=sq, 5=pent, 6=hex'),
        'area_polygon inspector must display polygon geometry hint',
      );
      assert.ok(
        /data-num-for="cp_0"[^>]*step="1"/.test(html),
        'area_polygon:sides numeric input must use integer step="1"',
      );
      assert.ok(
        /data-bind="cp_0"[^>]*step="1"/.test(html),
        'area_polygon:sides range slider must use integer step="1"',
      );
      assert.ok(
        /data-bind="cp_1"[^>]*step="0\.25"/.test(html),
        'area_polygon:radius range slider must use continuous scalar step="0.25"',
      );
      assert.equal(
        /data-enum-param/.test(html),
        false,
        'renderNodeInspector must emit zero enum-dispatch selects',
      );
      // Verify `floor(n)` badge appears exactly once (on `sides`, NOT on `radius`)
      const floorMatches = html.match(/bp-badge-floor/g) ?? [];
      assert.equal(floorMatches.length, 1, 'only discreteFloor param sides should carry bp-badge-floor');

      // Verify `setParamValue` floors fractional `sides` (5.9 -> 5) and keeps smooth `radius` (3.25)
      const polyDef = polyEd.conceptMap.get('area_polygon')!;
      const polyNode = polyEd.graph!.nodes![0]!;
      polyEd.setParamValue(polyNode, polyDef, 0, 5.9);
      polyEd.setParamValue(polyNode, polyDef, 1, 3.25);
      assert.equal(polyEd.getParamValue(polyNode, polyDef, 0), 5, 'sides must floor 5.9 -> 5');
      assert.equal(polyEd.getParamValue(polyNode, polyDef, 1), 3.25, 'radius must preserve smooth scalar 3.25');

      return '5-lexicon switching (physical->alchemy->social->occult->core), lexicon-aware addDirectNode defaults, and area_polygon floor(n) vs scalar inspector verified';
    });

    runCheck('LEX-03:strict-layer-and-cross-domain-compatibility-inspect', () => {
      // 3a. Strict layer enforcement: `ogmr.physical.v1` MUST reject alchemy-only `oil` and `imbue`
      const physOilDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'in', measure: 'oil' }],
      };
      const resPhysOil = inspectGraphForWorld(registry, 'rpg', physOilDoc);
      assert.equal(resPhysOil.ok, false, 'ogmr.physical.v1 graph using "oil" must fail validation');
      assert.equal(resPhysOil.valid, false);
      assert.equal(resPhysOil.lexicon, PHYSICAL_LEXICON_ID);
      assert.equal(resPhysOil.jsonError?.name, 'UNRESOLVED_REF');

      const physImbueDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [
          { name: 'in', measure: 'mana' },
          { name: 'coat', measure: 'water', concept: 'imbue', params: imbueParams({ duration: 4 }) },
        ],
        channels: [{ from: 'in', to: 'coat', weight: 1 }],
      };
      const resPhysImbue = inspectGraphForWorld(registry, 'rpg', physImbueDoc);
      assert.equal(resPhysImbue.ok, false, 'ogmr.physical.v1 graph using "imbue" must fail validation');
      assert.equal(resPhysImbue.valid, false);
      assert.equal(resPhysImbue.lexicon, PHYSICAL_LEXICON_ID);
      assert.equal(resPhysImbue.validationError?.name, 'UNRESOLVED_CONCEPT');
      assert.equal(resPhysImbue.validationError?.targetKey, 'node:2');

      // Contrast: the same `oil` + `imbue` graph under `ogmr.alchemy.v1` passes cleanly!
      const alchemyImbueDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: ALCHEMY_LEXICON_ID,
        nodes: [
          { name: 'in', measure: 'mana' },
          { name: 'coat', measure: 'oil', concept: 'imbue', params: imbueParams({ duration: 4 }) },
        ],
        channels: [{ from: 'in', to: 'coat', weight: 1 }],
      };
      const resAlchImbue = inspectGraphForWorld(registry, 'rpg', alchemyImbueDoc);
      assert.equal(resAlchImbue.ok, true, 'ogmr.alchemy.v1 graph using oil+imbue must pass');
      assert.equal(resAlchImbue.valid, true);
      assert.equal(resAlchImbue.compatible, true);
      assert.equal(resAlchImbue.compatibilityWarning, undefined);

      // Core layer also rejects physical `heat` / `manifest`
      const coreBadDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: CORE_LEXICON_ID,
        nodes: [{ name: 'bad', measure: 'heat', concept: 'manifest', params: manifestParams() }],
      };
      const resCoreBad = inspectGraphForWorld(registry, 'rpg', coreBadDoc);
      assert.equal(resCoreBad.ok, false, 'ogmr.core.v1 must reject physical measure/concept');

      // 3b. Cross-domain compatibility: valid `ogmr.social.v1` graph inspected against `rpg`
      const socialPreset = resolveCatalogueEntry(
        new URLSearchParams({ id: 'social:harbour-whisper-chain' }),
      );
      assert.ok(socialPreset, 'missing social:harbour-whisper-chain preset');
      const socialOnRpg = inspectGraphForWorld(registry, 'rpg', socialPreset.graph());
      assert.equal(socialOnRpg.ok, true, 'valid social graph inspected on rpg must still be ok:true');
      assert.equal(socialOnRpg.valid, true);
      assert.equal(socialOnRpg.lexicon, SOCIAL_LEXICON_ID);
      assert.equal(socialOnRpg.worldLexicon, ALCHEMY_LEXICON_ID);
      assert.equal(socialOnRpg.compatible, false, 'social graph on rpg must report compatible:false');
      assert.ok(
        typeof socialOnRpg.compatibilityWarning === 'string' &&
          socialOnRpg.compatibilityWarning.includes(SOCIAL_LEXICON_ID) &&
          socialOnRpg.compatibilityWarning.includes('rpg'),
        `expected clear compatibilityWarning, got ${JSON.stringify(socialOnRpg.compatibilityWarning)}`,
      );

      // Valid `ogmr.occult.v1` graph inspected against `rpg` and `social`
      const occultPreset = resolveCatalogueEntry(
        new URLSearchParams({ id: 'occult:bloodline-wither-curse' }),
      );
      assert.ok(occultPreset, 'missing occult:bloodline-wither-curse preset');
      const occultOnRpg = inspectGraphForWorld(registry, 'rpg', occultPreset.graph());
      assert.equal(occultOnRpg.ok, true);
      assert.equal(occultOnRpg.compatible, false);
      assert.ok(occultOnRpg.compatibilityWarning?.includes(OCCULT_LEXICON_ID));

      // Valid `ogmr.physical.v1` graph inspected against `social`
      const physPreset = resolveCatalogueEntry(new URLSearchParams({ id: 'noita:spark-bolt' }));
      assert.ok(physPreset, 'missing noita:spark-bolt preset');
      const physOnSocial = inspectGraphForWorld(registry, 'social', physPreset.graph());
      assert.equal(physOnSocial.ok, true);
      assert.equal(physOnSocial.compatible, false);
      assert.ok(physOnSocial.compatibilityWarning?.includes(PHYSICAL_LEXICON_ID));

      // Positive domain matches report `compatible: true` and no warning
      const socialOnSocial = inspectGraphForWorld(registry, 'social', socialPreset.graph());
      const occultOnOccult = inspectGraphForWorld(registry, 'occult', occultPreset.graph());
      const physOnRpg = inspectGraphForWorld(registry, 'rpg', physPreset.graph());
      assert.equal(socialOnSocial.ok && socialOnSocial.compatible && !socialOnSocial.compatibilityWarning, true);
      assert.equal(occultOnOccult.ok && occultOnOccult.compatible && !occultOnOccult.compatibilityWarning, true);
      assert.equal(physOnRpg.ok && physOnRpg.compatible && !physOnRpg.compatibilityWarning, true);

      return 'physical rejects oil/imbue (UNRESOLVED_REF/UNRESOLVED_CONCEPT), alchemy accepts oil+imbue, cross-domain social/occult/physical return ok:true + compatible:false + clear warning';
    });

    runCheck('LEX-04:incompatible-cast-rejection-and-session-isolation', () => {
      const socialDoc = resolveCatalogueEntry(
        new URLSearchParams({ id: 'social:harbour-whisper-chain' }),
      )!.graph();
      const occultDoc = resolveCatalogueEntry(
        new URLSearchParams({ id: 'occult:bloodline-wither-curse' }),
      )!.graph();
      const physDoc = resolveCatalogueEntry(
        new URLSearchParams({ id: 'noita:spark-bolt' }),
      )!.graph();
      const physOilBad: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'in', measure: 'oil' }],
      };

      const rpgSess = new LiveSession('audit-lex04-rpg', ctx, registry, 'rpg');
      try {
        const rejSocial = rpgSess.cast(socialDoc);
        assert.equal(rejSocial.ok, false, 'casting social graph into rpg session must fail cleanly');
        assert.ok(rejSocial.error?.includes(SOCIAL_LEXICON_ID));

        const rejOccult = rpgSess.cast(occultDoc);
        assert.equal(rejOccult.ok, false, 'casting occult graph into rpg session must fail cleanly');
        assert.ok(rejOccult.error?.includes(OCCULT_LEXICON_ID));

        const rejLayer = rpgSess.cast(physOilBad);
        assert.equal(rejLayer.ok, false, 'casting ogmr.physical.v1 graph with oil into rpg must fail layer check');

        // Session state must remain completely healthy and accept valid casts afterwards
        const beforeFrame = rpgSess.buildFrame();
        assert.equal(beforeFrame.stats.totalCasts, 0, 'rejected casts must not increment totalCasts');
        assert.equal(beforeFrame.ledger.diagnostics, 0);

        const okCast = rpgSess.cast(physDoc, { budget: 200 });
        assert.equal(okCast.ok, true, 'valid physical cast must succeed after rejected casts');
        assert.equal(rpgSess.buildFrame().stats.totalCasts, 1);
      } finally {
        rpgSess.dispose();
      }

      const socialSess = new LiveSession('audit-lex04-social', ctx, registry, 'social');
      try {
        const rejPhys = socialSess.cast(physDoc);
        assert.equal(rejPhys.ok, false, 'casting physical graph into social session must fail cleanly');
        const okSocial = socialSess.cast(socialDoc, { budget: 200 });
        assert.equal(okSocial.ok, true);
      } finally {
        socialSess.dispose();
      }

      return 'cross-domain casts (social/occult->rpg, physical->social) and strict-layer violations rejected cleanly with 0 session corruption';
    });

    // =========================================================================
    // SECTION B: Preserved Codex Semantic-Preservation & Blueprint Regressions
    // =========================================================================

    // 1. B-01: Lexical capture in `canonicalizeGraphDoc`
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

      const { editor, notifications } = createHeadlessEditor(bp, renameDoc, serializedRegistry);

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

      const { editor } = createHeadlessEditor(bp, baseDoc, serializedRegistry);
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
        lexicon: PHYSICAL_LEXICON_ID,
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

      using gBefore = compileNativeGraph(registry.physical.lexicon, outerRefDoc);
      assert.deepEqual(getFlattenedMeasureNames(registry.physical.lexicon, gBefore), ['frost', 'kinetic']);

      const { editor } = createHeadlessEditor(bp, outerRefDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
      editor.scopePath = ['H'];

      // Adding uninstantiated subgraphs named "foo" (directly referenced in H) and "bar"
      // (referenced in nested H.Inner) MUST NEVER capture outer references or change compiled graph.
      const kFoo = editor.addSubgraph('foo', { openAfter: false, instantiate: false });
      assert.notEqual(kFoo, 'foo', 'addSubgraph("foo", {instantiate:false}) must not capture outer "foo"');
      const kBar = editor.addSubgraph('bar', { openAfter: false, instantiate: false });
      assert.notEqual(kBar, 'bar', 'addSubgraph("bar", {instantiate:false}) must not capture outer "bar"');

      using gAfter = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(
        gAfter.dumpJson(),
        gBefore.dumpJson(),
        'uninstantiated addSubgraph must preserve exact native dumpJson',
      );
      assert.deepEqual(getFlattenedMeasureNames(registry.physical.lexicon, gAfter), ['frost', 'kinetic']);

      return `uninstantiated addSubgraph avoided capture (foo->${String(kFoo)}, bar->${String(kBar)}), exact dumpJson [frost,kinetic]`;
    });

    // 2. B-02: `addDirectNode` / `deleteDirectNode` structural edit migration
    runCheck('B-02:structural-edit-endpoint-migration', () => {
      // 2a. Exact Codex `Bucket -> Leaf` repro with parent channel `{ from: 1, to: { instance: 1, node: 1 } }`
      const bucketDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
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

      using gBefore = compileNativeGraph(registry.physical.lexicon, bucketDoc);
      assert.equal(gBefore.getNodeCount(), 2);
      assert.equal(gBefore.getEntryCount(), 1);
      assert.equal(gBefore.getChannelAt(0).toNodeId, 2);

      const { editor } = createHeadlessEditor(bp, bucketDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
      editor.scopePath = ['Bucket'];

      // Adding a concept node inside Bucket shifts Leaf:leaf from flattened slot 1 -> 2;
      // native entryCount stays strictly 1 and channel stays bound to Leaf:leaf (nodeId 3).
      editor.addDirectNode('manifest');
      const rootChAfterManifest = editor.graph!.channels![0]!;
      assert.deepEqual(
        rootChAfterManifest.to,
        { instance: 1, node: 2 },
        'parent numeric endpoint must migrate {instance:1,node:1} -> {instance:1,node:2}',
      );
      using gAfterManifest = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfterManifest.getNodeCount(), 3);
      assert.equal(gAfterManifest.getEntryCount(), 1, 'native entryCount must remain 1 after adding manifest to Bucket');
      assert.equal(gAfterManifest.getChannelAt(0).fromNodeId, 1);
      assert.equal(gAfterManifest.getChannelAt(0).toNodeId, 3, 'channel must still target Leaf:leaf (flat id 3)');
      assert.equal(
        registry.physical.measureNames.get(gAfterManifest.getNodeInfo(3).measureId),
        'mana',
      );
      assert.equal(gAfterManifest.getNodeInfo(3).conceptId, 0, 'destination Leaf:leaf must remain conceptless');

      // Deleting Bucket's direct node migrates parent endpoint back 2 -> 1 cleanly!
      editor.deleteDirectNode(0);
      assert.deepEqual(
        editor.graph!.channels![0]!.to,
        { instance: 1, node: 1 },
        'deleteDirectNode must migrate parent endpoint back 2 -> 1',
      );
      using gRestored = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gRestored.dumpJson(), gBefore.dumpJson(), 'restored graph must match original dumpJson');
      assert.equal(gRestored.getEntryCount(), 1);

      // Also verify `addDirectNode('router')` + `deleteDirectNode(0)` keeps destination bound to Leaf:leaf.
      editor.addDirectNode('router');
      assert.deepEqual(editor.graph!.channels![0]!.to, { instance: 1, node: 2 });
      using gAfterRouter = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfterRouter.getChannelAt(0).toNodeId, 3);
      editor.deleteDirectNode(0);
      assert.deepEqual(editor.graph!.channels![0]!.to, { instance: 1, node: 1 });

      // 2b. 3-level transitive migration: `mid -> outer -> root`
      const threeLevelDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        subgraphs: {
          leaf: {
            nodes: [{ name: 'sink', measure: 'heat', concept: 'manifest', params: manifestParams({ rate: 0 }) }],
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

      using g3Orig = compileNativeGraph(registry.physical.lexicon, threeLevelDoc);
      const { editor: ed3 } = createHeadlessEditor(bp, threeLevelDoc, serializedRegistry, PHYSICAL_LEXICON_ID);

      // Edit 1: add direct node inside `mid` -> shifts root endpoint 1 -> 2
      ed3.scopePath = ['mid'];
      ed3.addDirectNode('manifest');
      assert.deepEqual(ed3.graph!.channels![0]!.to, { instance: 1, node: 2 });
      using g3Step1 = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(ed3.graph));
      assert.equal(g3Step1.getEntryCount(), 1);
      assert.equal(g3Step1.getChannelAt(0).toNodeId, 3);
      assert.equal(registry.physical.measureNames.get(g3Step1.getNodeInfo(3).measureId), 'heat');

      // Edit 2: add direct node inside `outer` -> shifts root endpoint 2 -> 3
      ed3.scopePath = ['outer'];
      ed3.addDirectNode('hold');
      assert.deepEqual(ed3.graph!.channels![0]!.to, { instance: 1, node: 3 });
      using g3Step2 = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(ed3.graph));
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
      using g3Restored = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(ed3.graph));
      assert.equal(g3Restored.dumpJson(), g3Orig.dumpJson());

      return 'Bucket->Leaf 1->2->1 exact (entryCount=1), 3-level mid->outer->root 1->2->3->2->1 exact, mixed direct+nested endpoint options verified';
    });

    // 2b. B-02 Round-2: `replaceActiveScopeWithPreset` identical-replacement preservation
    runCheck('B-02b:replaceActiveScopeWithPreset-identical-preservation', () => {
      const pPreset = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [
          { name: 'entry', measure: 'mana' },
          { name: 'sink', measure: 'heat', concept: 'manifest', params: manifestParams({ rate: 0 }) },
        ],
        channels: [{ from: 'entry', to: 'sink', exit: 'none', weight: 1 }],
      };
      const replaceDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        subgraphs: {
          P: {
            nodes: [
              { name: 'entry', measure: 'mana' },
              { name: 'sink', measure: 'heat', concept: 'manifest', params: manifestParams({ rate: 0 }) },
            ],
            channels: [{ from: 'entry', to: 'sink', exit: 'none', weight: 1 }],
          },
        },
        nodes: [{ name: 'src', measure: 'mana' }],
        instances: [{ graph: 'P', name: 'p_inst' }],
        channels: [{ from: 1, to: { instance: 1, node: 1 }, weight: 1 }],
      };

      using gBefore = compileNativeGraph(registry.physical.lexicon, replaceDoc);
      assert.equal(gBefore.getNodeCount(), 3);
      assert.equal(gBefore.getChannelCount(), 2);
      assert.equal(gBefore.getEntryCount(), 1);

      const { editor } = createHeadlessEditor(bp, replaceDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
      editor.scopePath = ['P'];

      const ok = editor.replaceActiveScopeWithPreset(pPreset, { title: 'identical-P' });
      assert.equal(ok, true, 'replaceActiveScopeWithPreset must succeed');
      assert.equal(
        editor.graph?.channels?.length,
        1,
        'root channel targeting P by numeric endpoint must be preserved on identical replacement',
      );

      using gAfter = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfter.dumpJson(), gBefore.dumpJson(), 'identical replacement must preserve exact dumpJson');
      assert.equal(gAfter.getChannelCount(), gBefore.getChannelCount(), 'channelCount must remain 2');
      assert.equal(gAfter.getEntryCount(), gBefore.getEntryCount(), 'entryCount must remain 1');

      return `identical replacement of P preserved exact dumpJson, channels=${gAfter.getChannelCount()}, entries=${gAfter.getEntryCount()}`;
    });

    // 2c. B-02 Round-2: deleting named child node `drop` prunes parent `{ instance: "l", node: "drop" }`
    runCheck('B-02c:deleteDirectNode-prunes-named-parent-endpoint', () => {
      const namedDropDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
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
          { name: 'sink', measure: 'heat', concept: 'manifest', params: manifestParams({ rate: 0 }) },
        ],
        instances: [{ graph: 'L', name: 'l' }],
        channels: [
          { from: 'src', to: { instance: 'l', node: 'keep' }, weight: 0.5 },
          { from: 'src', to: { instance: 'l', node: 'drop' }, weight: 0.5 },
          { from: { instance: 'l', node: 'drop' }, to: 'sink', weight: 1 },
        ],
      };

      using gBefore = compileNativeGraph(registry.physical.lexicon, namedDropDoc);
      assert.equal(gBefore.getNodeCount(), 4);
      assert.equal(gBefore.getChannelCount(), 3);

      const { editor } = createHeadlessEditor(bp, namedDropDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
      editor.scopePath = ['L'];
      editor.deleteDirectNode(1); // deletes named node "drop"

      const rootChannels = editor.graph?.channels ?? [];
      assert.equal(
        rootChannels.length,
        1,
        `deleting L.drop must prune both parent channels referencing {instance:"l",node:"drop"}, got ${rootChannels.length}`,
      );
      assert.deepEqual(rootChannels[0]?.to, { instance: 'l', node: 'keep' });

      using gAfter = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfter.getNodeCount(), 3);
      assert.equal(gAfter.getChannelCount(), 1);
      assert.equal(gAfter.getEntryCount(), 1);

      return 'deleting named child L.drop pruned parent {instance:"l",node:"drop"} channels and compiled cleanly (3n, 1ch, 1in)';
    });

    // 2d. B-02 Round-2: 2-level nested `root -> H -> L` source concept change updates ancestor exit `none -> rest`
    runCheck('B-02d:nested-source-concept-change-updates-ancestor-exit', () => {
      const nestedConceptDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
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

      using gBefore = compileNativeGraph(registry.physical.lexicon, nestedConceptDoc);
      assert.equal(gBefore.getNodeCount(), 3);
      assert.equal(gBefore.getChannelCount(), 2);
      assert.equal(gBefore.getEntryCount(), 1);

      const { editor } = createHeadlessEditor(bp, nestedConceptDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
      editor.scopePath = ['H', 'L'];
      const insp = makeInteractiveInspectorStub();
      editor.renderNodeInspector(insp.el, 0);

      const conceptSel = insp.controls.get('#node-concept');
      assert.ok(conceptSel?.onchange, 'renderNodeInspector must bind #node-concept onchange handler');

      // Change L.leaf from conceptless -> manifest: ancestor channel from {instance:"h",node:1} must become exit:"rest"
      conceptSel.onchange({ target: { value: 'manifest' } });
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
      using gAfterManifest = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gAfterManifest.getNodeCount(), 3);
      assert.equal(gAfterManifest.getChannelCount(), 2);
      assert.equal(gAfterManifest.getEntryCount(), 1);

      // Revert L.leaf from manifest -> conceptless: ancestor channel must revert exit rest -> none
      editor.renderNodeInspector(insp.el, 0);
      const conceptSel2 = insp.controls.get('#node-concept');
      assert.ok(conceptSel2?.onchange);
      conceptSel2.onchange({ target: { value: '' } });
      assert.equal(
        editor.graph?.channels?.[1]?.exit,
        'none',
        '2-level ancestor channel from H->L:leaf must revert exit rest -> none',
      );
      using gRestored = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
      assert.equal(gRestored.dumpJson(), gBefore.dumpJson(), 'reverted nested concept must restore exact dumpJson');

      return 'root->H->L concept toggle updated ancestor channel exit none->rest->none with clean native compilation';
    });

    // 3. M-02: Nested validation provenance
    runCheck('M-02:nested-validation-provenance', () => {
      // 3a. Exact Codex unused broken subgraph repro
      const unusedBrokenDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'valid-root', measure: 'mana' }],
        subgraphs: {
          unused: {
            nodes: [{ name: 'bad-child' }],
          },
        },
      };

      const info = inspectGraphForWorld(registry, 'rpg', unusedBrokenDoc);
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
        lexicon: PHYSICAL_LEXICON_ID,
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
      const deepInfo = inspectGraphForWorld(registry, 'rpg', deepUnusedDoc);
      assert.equal(deepInfo.valid, false);
      assert.equal(deepInfo.validationError?.targetKey, 'sub:["outer","inner"]:1');
      assert.ok(
        deepInfo.validationError?.targetPath?.includes('outer/inner') &&
          !deepInfo.validationError.targetPath.includes('valid-root'),
        `deep targetPath mismatch: ${JSON.stringify(deepInfo.validationError?.targetPath)}`,
      );

      // 3c. `BlueprintEditor.prototype.getOffendingLocation` respects explicit `targetKey: null`
      const { editor } = createHeadlessEditor(bp, unusedBrokenDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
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
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ concept: 'absent' }],
      };
      const resAbsent = inspectGraphForWorld(registry, 'rpg', absentConceptDoc);
      assert.equal(resAbsent.valid, false, '{ concept: "absent" } must fail validation');
      assert.ok(resAbsent.validationError, '{ concept: "absent" } must populate validationError');
      assert.equal(resAbsent.validationError.name, 'UNRESOLVED_CONCEPT');
      assert.equal(resAbsent.validationError.code, 10);
      assert.equal(resAbsent.validationError.targetKey, 'node:1');

      // 3b-2. `{ "concept": "absent", "measure": null }` returns structured UNRESOLVED_CONCEPT without throwing
      const absentNullMeasureDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ concept: 'absent', measure: null }],
      };
      const resAbsentNull = inspectGraphForWorld(registry, 'rpg', absentNullMeasureDoc);
      assert.equal(resAbsentNull.valid, false, '{ concept: "absent", measure: null } must fail validation');
      assert.ok(resAbsentNull.validationError, '{ concept: "absent", measure: null } must populate validationError');
      assert.equal(resAbsentNull.validationError.name, 'UNRESOLVED_CONCEPT');
      assert.equal(resAbsentNull.validationError.code, 10);
      assert.equal(resAbsentNull.validationError.targetKey, 'node:1');

      // 3b-3. Sibling `A(absent concept, measure:"mana") -> B(missing measure)` must NEVER blame B
      const siblingAbDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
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
      const resSibling = inspectGraphForWorld(registry, 'rpg', siblingAbDoc);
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

    // 4. M-03: Uninstantiated subgraphs do not alter live execution / trace
    runCheck('M-03:uninstantiated-subgraph-trace-isolation', () => {
      const baseDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'in', measure: 'mana' }],
      };
      const withUnusedDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'in', measure: 'mana' }],
        subgraphs: {
          unused_jet: {
            nodes: [
              {
                name: 'jet',
                measure: 'heat',
                concept: 'projectile',
                params: projectileParams({ speed: 28 }),
              },
            ],
          },
          unused_stream: {
            nodes: [
              {
                name: 'stream',
                measure: 'heat',
                concept: 'manifest',
                params: manifestParams({ rate: 30 }),
              },
            ],
          },
        },
      };

      using gBase = compileNativeGraph(registry.physical.lexicon, baseDoc);
      using gUnused = compileNativeGraph(registry.physical.lexicon, withUnusedDoc);
      assert.equal(gUnused.dumpJson(), gBase.dumpJson(), 'unused subgraph must not change native dumpJson');

      assert.equal(hasContinuousJet(baseDoc, registry), false);
      assert.equal(
        hasContinuousJet(withUnusedDoc, registry),
        false,
        'unused projectile/manifest(rate>0) subgraphs must NOT trigger hasContinuousJet',
      );
      assert.equal(
        extractMeasureSigns(withUnusedDoc, registry).has('heat'),
        false,
        'unused heat subgraph must NOT pollute extractMeasureSigns',
      );

      // Positive controls: instantiated un-gated projectile IS a continuous jet; LIF-gated projectile is PULSE
      const instantiatedJetDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'in', measure: 'mana' }],
        subgraphs: withUnusedDoc.subgraphs,
        instances: [{ graph: 'unused_jet', name: 'live_jet' }],
        channels: [{ from: 'in', to: { instance: 'live_jet', node: 'jet' }, weight: 1 }],
      };
      assert.equal(hasContinuousJet(instantiatedJetDoc, registry), true);

      const lifGatedBoltDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [
          { name: 'in', measure: 'mana' },
          { name: 'lif', measure: 'mana', threshold: 14, leak: 0.5 },
          { name: 'bolt', measure: 'mana', concept: 'projectile', params: projectileParams({ speed: 28 }) },
        ],
        channels: [
          { from: 'in', to: 'lif', weight: 1 },
          { from: 'lif', to: 'bolt', weight: 1 },
        ],
      };
      assert.equal(
        hasContinuousJet(lifGatedBoltDoc, registry),
        false,
        'LIF-gated projectile is discrete FlowKind.PULSE and must NOT trigger hasContinuousJet',
      );

      const traceOpts = { budget: 240, maxSeconds: 0.1, settle: 0, seed: 1 } as const;
      const trBase = recordTrace(ctx, registry, 'rpg', baseDoc, traceOpts);
      const trUnused = recordTrace(ctx, registry, 'rpg', withUnusedDoc, traceOpts);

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

      return `identical dumpJson, hasContinuousJet=false (unused & LIF-gated), instantiated jet=true, inflow=${trUnused.result.inflow}, duration=${trUnused.result.t.toFixed(4)}s`;
    });

    // 5. M-04: Raw JSON validation before normalization & identifier preservation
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
        const res = inspectGraphForWorld(registry, 'rpg', tc.doc);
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
        '"A" vs " A " must stay [m, k] in the OGMR runtime (never collapse to [k, k])',
      );
      assert.equal(gCleanSpaced.getChannelAt(0).fromNodeId, 1);
      assert.equal(gCleanSpaced.getChannelAt(0).toNodeId, 2);

      return '5/5 raw invalid docs rejected, app.js inspects raw JSON text before cleaning, "A" vs " A " preserved verbatim as [m,k]';
    });

    // 5b-r2. M-04 Round-2: raw JSON string duplicate keys & numeric overflow rejected by `inspectGraphForWorld`
    runCheck('M-04b:raw-json-duplicate-keys-and-overflow', () => {
      const dupKeyJson =
        '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","nodes":[{"measure":"heat","measure":"mana"}]}';
      const dupRes = inspectGraphForWorld(registry, 'rpg', dupKeyJson);
      assert.equal(dupRes.valid, false, 'raw JSON string with duplicate keys must be rejected');
      assert.ok(dupRes.jsonError, 'duplicate keys must produce structured jsonError');
      assert.equal(dupRes.jsonError.name, 'DUPLICATE_NAME');

      const overflowJson =
        '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","nodes":[{"measure":"mana"},{"measure":"mana"}],"channels":[{"from":1,"to":2,"weight":1,"bandwidth":1e400}]}';
      const ovfRes = inspectGraphForWorld(registry, 'rpg', overflowJson);
      assert.equal(ovfRes.valid, false, 'raw JSON string with bandwidth: 1e400 overflow must be rejected');
      assert.ok(ovfRes.jsonError, 'bandwidth: 1e400 overflow must produce structured jsonError');
      assert.equal(ovfRes.jsonError.name, 'SYNTAX');

      return `duplicate keys rejected (${dupRes.jsonError.name}), overflow 1e400 rejected (${ovfRes.jsonError.name})`;
    });

    // 5c-r2. M-04 Round-2: `"__proto__"`, `"constructor"`, `"toString"` subgraph keys survive safely
    runCheck('M-04c:proto-constructor-toString-subgraph-key-preservation', () => {
      const sensitiveKeys = ['__proto__', 'constructor', 'toString'] as const;
      const rawProtoJson =
        '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","subgraphs":{"__proto__":{"nodes":[{"name":"n_proto","measure":"mana"}]},"constructor":{"nodes":[{"name":"n_ctor","measure":"heat"}]},"toString":{"nodes":[{"name":"n_tostr","measure":"frost"}]}},"instances":[{"graph":"__proto__","name":"p"},{"graph":"constructor","name":"c"},{"graph":"toString","name":"t"}]}';
      const protoDoc = JSON.parse(rawProtoJson) as V1GraphDoc;

      for (const k of sensitiveKeys) {
        assert.equal(
          Object.prototype.hasOwnProperty.call(protoDoc.subgraphs ?? {}, k),
          true,
          `JSON.parse baseline must create own "${k}" subgraph property`,
        );
      }

      using gOrigProto = compileNativeGraph(registry.physical.lexicon, protoDoc);
      assert.equal(gOrigProto.getNodeCount(), 3);
      assert.equal(gOrigProto.getEntryCount(), 3);
      assert.deepEqual(getFlattenedMeasureNames(registry.physical.lexicon, gOrigProto), ['mana', 'heat', 'frost']);

      const normProto = bp.normalizeGraphDoc(protoDoc);
      const cleanProto = bp.toSchemaCleanGraph(normProto);
      const canonProto = bp.canonicalizeGraphDoc(protoDoc);
      const { editor } = createHeadlessEditor(bp, protoDoc, serializedRegistry, PHYSICAL_LEXICON_ID);

      for (const k of sensitiveKeys) {
        assert.equal(
          Object.prototype.hasOwnProperty.call(normProto.subgraphs ?? {}, k),
          true,
          `normalizeGraphDoc must preserve own "${k}" subgraph property`,
        );
        assert.equal(
          Object.prototype.hasOwnProperty.call(cleanProto.subgraphs ?? {}, k),
          true,
          `toSchemaCleanGraph must preserve own "${k}" subgraph property`,
        );
        assert.equal(
          Object.prototype.hasOwnProperty.call(canonProto.graph.subgraphs ?? {}, k),
          true,
          `canonicalizeGraphDoc must preserve own "${k}" subgraph property`,
        );
        assert.equal(
          Object.prototype.hasOwnProperty.call(editor.graph?.subgraphs ?? {}, k),
          true,
          `BlueprintEditor must preserve own "${k}" subgraph property`,
        );
      }

      using gCleanProto = compileNativeGraph(registry.physical.lexicon, cleanProto);
      assert.equal(gCleanProto.dumpJson(), gOrigProto.dumpJson(), 'cleaned proto/constructor/toString dumpJson diverged');

      using gCanonProto = compileNativeGraph(registry.physical.lexicon, canonProto.graph);
      assert.equal(gCanonProto.dumpJson(), gOrigProto.dumpJson(), 'canonicalized proto/constructor/toString dumpJson diverged');

      const inspectProto = inspectGraphForWorld(registry, 'rpg', rawProtoJson);
      assert.equal(inspectProto.valid, true, 'inspectGraphForWorld must accept __proto__/constructor/toString subgraphs');
      assert.equal(inspectProto.entries.length, 3);

      // Confirm zero prototype pollution on fresh plain objects
      const probe: Record<string, unknown> = {};
      assert.equal(probe.nodes, undefined, 'Object.prototype must never be polluted');

      return '"__proto__", "constructor", "toString" survived normalize/clean/canonicalize/BlueprintEditor/inspect/OGMR runtime with 0 prototype pollution';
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

    // 6. M-06: Concept nodes never classified as automatic `IN`
    runCheck('M-06:concept-nodes-never-auto-in', () => {
      using ab = new AdapterBuilder<undefined>(ctx);
      ab.setInChannelStep((_w, _info, inCtx) => { inCtx.close(); })
        .setOutChannelOpen(() => {})
        .setOutChannelPulse(() => {})
        .setOutChannelStream(() => {})
        .setOutChannelClose(() => {});
      using probeAdapter = ab.build();

      // 6a. Standalone concept node with explicit measure (`manifest` on physical lexicon)
      const soloManifestDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'solo_manifest', measure: 'heat', concept: 'manifest', params: manifestParams({ rate: 0 }) }],
      };
      using gManifest = compileNativeGraph(registry.physical.lexicon, soloManifestDoc);
      assert.equal(gManifest.getEntryCount(), 0, 'standalone manifest concept node must have entryCount === 0');
      assert.throws(
        () => {
          using _ex = new Execution(gManifest, probeAdapter);
        },
        (err: unknown) => err instanceof OgmrError && err.status === Status.VALIDATION_FAILED,
        'Execution must reject 0-entry standalone manifest graph with VALIDATION_FAILED',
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
      assert.equal(apiIsAutoInNode({ concept: 'manifest' }, 0), false);
      assert.equal(apiIsAutoInNode({ concept: 'zap' }, 0), false);
      assert.equal(apiIsAutoInNode({ concept: null }, 0), true);
      assert.equal(apiIsAutoInNode({ concept: null }, 1), false);
      assert.equal(bp.isAutoInNode({ concept: 'manifest' }, 0), false);
      assert.equal(bp.isAutoInNode({ concept: 'zap' }, 0), false);
      assert.equal(bp.isAutoInNode({ concept: null }, 0), true);
      assert.equal(bp.isAutoInNode({ concept: null }, 1), false);

      // 6d. `buildRunGraphMeta` & `inspectGraphForWorld` report 0 autoIn / 0 entries
      const meta = buildRunGraphMeta(soloManifestDoc, registry);
      assert.equal(meta.autoInNodes.length, 0, 'buildRunGraphMeta must have 0 concept nodes in autoInNodes');
      assert.equal(meta.nodesByConcept.get('manifest')?.length, 1);

      const inspectManifest = inspectGraphForWorld(registry, 'rpg', soloManifestDoc);
      assert.equal(inspectManifest.valid, true);
      assert.equal(inspectManifest.entries.length, 0);

      // 6e. Blueprint card rendering never assigns `AUTO IN` badge or `role-autoin` to concept node
      const { editor: edConcept } = createHeadlessEditor(bp, soloManifestDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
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
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'in', measure: 'mana' }],
      };
      const { editor: edRouter } = createHeadlessEditor(bp, routerDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
      assert.deepEqual(edRouter.computeScopeInDegrees([]).autoIn, [true]);
      assert.ok(edRouter.nodesEl.innerHTML.includes('AUTO IN'));
      assert.ok(edRouter.nodesEl.innerHTML.includes('role-autoin'));

      return 'explicit-measure & unique-measure concept nodes: entryCount=0, Execution->VALIDATION_FAILED, isAutoInNode=false, autoInNodes=0, Blueprint card 0 AUTO IN badges';
    });

    // 7. N-07: Collision-free path keys (`"A/B"` vs `["A", "B"]`)
    runCheck('N-07:collision-free-path-keys', () => {
      const collisionDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        subgraphs: {
          'A/B': {
            nodes: [{ name: 'slash_leaf', measure: 'heat', concept: 'manifest', params: manifestParams({ rate: 0 }) }],
          },
          A: {
            subgraphs: {
              B: {
                nodes: [{ name: 'nested_leaf', measure: 'frost', concept: 'manifest', params: manifestParams({ rate: 0 }) }],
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

      using gCol = compileNativeGraph(registry.physical.lexicon, collisionDoc);
      assert.equal(gCol.getNodeCount(), 3);
      assert.deepEqual(getFlattenedMeasureNames(registry.physical.lexicon, gCol), ['mana', 'heat', 'frost']);

      // 7a. `flattenGraphDoc` produces strictly distinct `defKey`s
      const flat = flattenGraphDoc(collisionDoc, registry.physical);
      const slashNode = flat.nodes.find((n) => n.node.name === 'slash_leaf');
      const nestedNode = flat.nodes.find((n) => n.node.name === 'nested_leaf');
      assert.ok(slashNode && nestedNode, 'both slash_leaf and nested_leaf must be present');
      assert.equal(slashNode.defKey, 'sub:["A/B"]:1');
      assert.equal(nestedNode.defKey, 'sub:["A","B"]:1');
      assert.notEqual(slashNode.defKey, nestedNode.defKey);

      // 7b. `inspectGraphForWorld` populates both distinct `nodeStatus` keys and distinct error provenance
      const infoValid = inspectGraphForWorld(registry, 'rpg', collisionDoc);
      assert.equal(infoValid.valid, true);
      assert.ok('sub:["A/B"]:1' in infoValid.nodeStatus, 'missing nodeStatus for sub:["A/B"]:1');
      assert.ok('sub:["A","B"]:1' in infoValid.nodeStatus, 'missing nodeStatus for sub:["A","B"]:1');

      const brokenSlashDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'in', measure: 'mana' }],
        subgraphs: {
          'A/B': { nodes: [{ name: 'bad_slash' }] },
          A: { subgraphs: { B: { nodes: [{ name: 'ok_nested', measure: 'frost' }] } } },
        },
      };
      const brokenNestedDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'in', measure: 'mana' }],
        subgraphs: {
          'A/B': { nodes: [{ name: 'ok_slash', measure: 'heat' }] },
          A: { subgraphs: { B: { nodes: [{ name: 'bad_nested' }] } } },
        },
      };
      const errSlash = inspectGraphForWorld(registry, 'rpg', brokenSlashDoc);
      const errNested = inspectGraphForWorld(registry, 'rpg', brokenNestedDoc);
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

    // 8. MAJOR-01: Normalize incompatible outgoing exits after scope replacement (all 442 presets!)
    runCheck('MAJOR-01:scope-replacement-exit-normalization', () => {
      // 8a. Bidirectional router <-> manifest replacement & compatible concept exit preservation
      const routerPreset = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'slot_node', measure: 'heat' }],
      };
      const manifestPresetA = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'slot_node', measure: 'heat', concept: 'manifest', params: manifestParams({ rate: 0 }) }],
      };
      const manifestPresetB = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'slot_node', measure: 'heat', concept: 'manifest', params: manifestParams({ rate: 12 }) }],
      };

      const hostDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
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

      const { editor } = createHeadlessEditor(bp, hostDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
      editor.scopePath = ['slot'];

      // Router -> manifest normalizes none -> rest and compiles cleanly in the OGMR runtime
      assert.equal(editor.replaceActiveScopeWithPreset(manifestPresetA, { title: 'manifest-A' }), true);
      assert.equal(
        editor.graph?.channels?.[0]?.exit,
        'rest',
        'router -> manifest replacement must normalize retained parent exit none -> rest',
      );
      {
        using g = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // Compatible concept exit ('flow') is preserved across concept -> concept replacement
      editor.graph!.channels![0]!.exit = 'flow';
      assert.equal(editor.replaceActiveScopeWithPreset(manifestPresetB, { title: 'manifest-B' }), true);
      assert.equal(
        editor.graph?.channels?.[0]?.exit,
        'flow',
        'concept -> concept replacement must preserve compatible exit "flow"',
      );
      {
        using g = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // Manifest ('flow') -> router normalizes flow -> none and compiles cleanly in the OGMR runtime
      assert.equal(editor.replaceActiveScopeWithPreset(routerPreset, { title: 'router-back' }), true);
      assert.equal(
        editor.graph?.channels?.[0]?.exit,
        'none',
        'manifest -> router replacement must normalize retained parent exit flow -> none',
      );
      {
        using g = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(editor.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // 2-level ancestor (`root -> outer -> slot`) normalization
      const nestedHostDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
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
      const { editor: nestedEd } = createHeadlessEditor(bp, nestedHostDoc, serializedRegistry, PHYSICAL_LEXICON_ID);
      nestedEd.scopePath = ['outer', 'slot'];
      assert.equal(nestedEd.replaceActiveScopeWithPreset(manifestPresetA, { title: 'nested-manifest' }), true);
      assert.equal(nestedEd.graph?.channels?.[0]?.exit, 'rest');
      {
        using g = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(nestedEd.graph));
        assert.equal(g.getChannelCount(), 1);
      }
      assert.equal(nestedEd.replaceActiveScopeWithPreset(routerPreset, { title: 'nested-router' }), true);
      assert.equal(nestedEd.graph?.channels?.[0]?.exit, 'none');
      {
        using g = compileNativeGraph(registry.physical.lexicon, bp.toSchemaCleanGraph(nestedEd.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // 8b. Specific 3-layer god-wand (`noita:god-three-layer-alchemy-grand-opus`) slot 4 check
      const grandOpusEntry = resolveCatalogueEntry(
        new URLSearchParams({ id: 'noita:god-three-layer-alchemy-grand-opus' }),
      );
      assert.ok(grandOpusEntry, 'missing noita:god-three-layer-alchemy-grand-opus preset');
      const grandOpusDoc = grandOpusEntry.graph();
      const goRouters = [
        { name: 'r1', measure: 'damage' },
        { name: 'r2', measure: 'damage' },
        { name: 'r3', measure: 'damage' },
        { name: 'r4', measure: 'damage' },
      ];
      const goHost = {
        format: 'ogmr-graph/1.0.0',
        lexicon: ALCHEMY_LEXICON_ID,
        subgraphs: { slot: { nodes: goRouters } },
        nodes: [{ name: 'sink', measure: 'damage' }],
        instances: [{ graph: 'slot', name: 's' }],
        channels: [
          { from: { instance: 's', node: 4 }, to: 'sink', exit: 'none', weight: 1 },
        ],
      };
      const { editor: goEd } = createHeadlessEditor(bp, goHost, serializedRegistry, ALCHEMY_LEXICON_ID);
      goEd.scopePath = ['slot'];
      assert.equal(
        goEd.replaceActiveScopeWithPreset(grandOpusDoc, { title: 'god-three-layer-alchemy-grand-opus' }),
        true,
      );
      assert.equal(
        goEd.graph?.channels?.[0]?.exit,
        'rest',
        'grand-opus slot 4 (manifest:damage) must normalize parent exit none -> rest',
      );
      {
        using g = compileNativeGraph(registry.alchemy.lexicon, bp.toSchemaCleanGraph(goEd.graph));
        assert.ok(g.getNodeCount() > 10);
      }
      assert.equal(
        goEd.replaceActiveScopeWithPreset(
          { format: 'ogmr-graph/1.0.0', lexicon: ALCHEMY_LEXICON_ID, nodes: goRouters },
          { title: 'routers-back' },
        ),
        true,
      );
      assert.equal(
        goEd.graph?.channels?.[0]?.exit,
        'none',
        'reverting grand-opus slot 4 back to router must normalize rest -> none',
      );
      {
        using g = compileNativeGraph(registry.alchemy.lexicon, bp.toSchemaCleanGraph(goEd.graph));
        assert.equal(g.getChannelCount(), 1);
      }

      // 8c. Sweep ALL 442 catalogue presets across ALL 4 domain lexicons (physical, alchemy, social, occult)
      let eligibleCount = 0;
      for (const meta of CATALOGUE_METADATA) {
        const entry = resolveCatalogueEntry(new URLSearchParams({ id: meta.id }));
        assert.ok(entry, `catalogue entry missing: ${meta.id}`);
        const presetDoc = entry.graph();
        const lex = registry.forGraph(presetDoc);
        const flat = flattenGraphDoc(presetDoc, lex);
        const outRest = new Array<number>(flat.nodes.length).fill(0);
        for (const e of flat.edges) {
          if (e.exit === 'rest') outRest[e.fromFlatIdx] = (outRest[e.fromFlatIdx] ?? 0) + e.weight;
        }
        const conceptIdx0 = flat.nodes.findIndex(
          (n, idx) => typeof n.node.concept === 'string' && n.node.concept.length > 0 && (outRest[idx] ?? 0) === 0,
        );
        if (conceptIdx0 < 0) continue;
        eligibleCount++;
        const slot1 = conceptIdx0 + 1;
        const fallbackMeasure =
          lex.id === SOCIAL_LEXICON_ID ? 'attention' : lex.id === OCCULT_LEXICON_ID ? 'spirit' : 'mana';
        const slotMeasure = flat.inferredMeasures[conceptIdx0] || fallbackMeasure;
        const routers = Array.from({ length: slot1 }, (_, i) => ({
          name: `r${i + 1}`,
          measure: slotMeasure,
        }));
        const sweepHost = {
          format: 'ogmr-graph/1.0.0',
          lexicon: lex.id,
          subgraphs: { slot: { nodes: routers } },
          nodes: [{ name: 'sink', measure: slotMeasure }],
          instances: [{ graph: 'slot', name: 's' }],
          channels: [
            { from: { instance: 's', node: slot1 }, to: 'sink', exit: 'none', weight: 1 },
          ],
        };
        const { editor: sweepEd } = createHeadlessEditor(bp, sweepHost, serializedRegistry, lex.id);
        sweepEd.scopePath = ['slot'];
        assert.equal(sweepEd.replaceActiveScopeWithPreset(presetDoc, { title: meta.id }), true);
        assert.equal(
          sweepEd.graph?.channels?.[0]?.exit,
          'rest',
          `${meta.id} slot ${slot1} must normalize parent exit none -> rest`,
        );
        using gSweep = compileNativeGraph(lex.lexicon, bp.toSchemaCleanGraph(sweepEd.graph));
        assert.ok(gSweep.getNodeCount() >= slot1);
      }
      assert.equal(
        eligibleCount,
        442,
        `expected all 442 multi-lexicon catalogue presets to compile cleanly, got ${eligibleCount}`,
      );

      return `router<->manifest (none<->rest, flow preserved), 2-level nested, grand-opus slot 4, and all ${eligibleCount}/442 multi-lexicon catalogue presets compiled cleanly`;
    });

    // 9. MAJOR-03: Native raw declaration order, sequential dependency order, and cast jsonError
    runCheck('MAJOR-03:native-order-sequential-deps-and-cast-jsonError', () => {
      // 9a. Raw JSON declaration order: "A" (1 param) before "1" (3 params) vs reversed "1" before "A"
      //     (`projectile` expects 7 params, so both [1] and [1,2,3] fail with distinct INVALID_PARAM_COUNT values)
      const rawABefore1 =
        '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","subgraphs":{"A":{"nodes":[{"name":"a","measure":"mana","concept":"projectile","params":[1]}]},"1":{"nodes":[{"name":"one","measure":"mana","concept":"projectile","params":[1,2,3]}]}}}';
      const raw1BeforeA =
        '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","subgraphs":{"1":{"nodes":[{"name":"one","measure":"mana","concept":"projectile","params":[1,2,3]}]},"A":{"nodes":[{"name":"a","measure":"mana","concept":"projectile","params":[1]}]}}}';

      assert.deepEqual(extractRawSubgraphKeyOrders(rawABefore1)?.subgraphKeys, ['A', '1']);
      assert.deepEqual(extractRawSubgraphKeyOrders(raw1BeforeA)?.subgraphKeys, ['1', 'A']);

      const resABefore1 = inspectGraphForWorld(registry, 'rpg', rawABefore1);
      assert.equal(resABefore1.valid, false);
      assert.equal(resABefore1.validationError?.name, 'INVALID_PARAM_COUNT');
      assert.equal(resABefore1.validationError?.value, 1);
      assert.equal(
        resABefore1.validationError?.targetKey,
        'sub:["A"]:1',
        'raw declaration order "A" before "1" must target sub:["A"]:1, NOT sub:["1"]:1',
      );

      const res1BeforeA = inspectGraphForWorld(registry, 'rpg', raw1BeforeA);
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
        '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","subgraphs":{"A":{"nodes":[{"name":"a","measure":"mana","concept":"projectile","params":[1]}]},"1":{"nodes":[{"name":"one","measure":"mana","concept":"projectile","params":[9]}]}}}';
      const resSameVal = inspectGraphForWorld(registry, 'rpg', rawSameValABefore1);
      assert.equal(resSameVal.valid, false);
      assert.equal(resSameVal.validationError?.targetKey, 'sub:["A"]:1');

      // 9b. Sequential dependency before later self-cycle (`A -> [B, A]` with `C` also failing)
      const seqDepBeforeCycleRaw = JSON.stringify({
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        subgraphs: {
          A: {
            nodes: [{ name: 'ok', measure: 'mana' }],
            instances: [{ graph: 'B' }, { graph: 'A' }],
          },
          B: {
            nodes: [{ name: 'bad_b', measure: 'mana', concept: 'projectile', params: [1] }],
          },
          C: {
            nodes: [{ name: 'bad_c', measure: 'mana', concept: 'projectile', params: [1, 2, 3] }],
          },
        },
      });
      const resSeqDep = inspectGraphForWorld(registry, 'rpg', seqDepBeforeCycleRaw);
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
        '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","subgraphs":{"B":{"nodes":[{"name":"b","measure":"mana","concept":"projectile","params":[]}]},"1":{"nodes":[{"name":"one","measure":"mana","concept":"projectile"}]}}}';
      const competingCallerRaw = JSON.stringify({
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
        subgraphs: {
          Caller: {
            nodes: [{ name: 'c', measure: 'mana' }],
            instances: [{ graph: 'B' }],
          },
          A: {
            nodes: [{ name: 'a', measure: 'mana', concept: 'projectile', params: [1] }],
          },
          B: {
            nodes: [{ name: 'b', measure: 'mana', concept: 'projectile', params: { speed: 10 } }],
          },
        },
      });

      const inspectComp1 = inspectGraphForWorld(registry, 'rpg', competingJsonErrRaw);
      const inspectComp2 = inspectGraphForWorld(registry, 'rpg', competingCallerRaw);
      assert.equal(inspectComp1.valid, false);
      assert.equal(inspectComp1.jsonError?.name, 'VALIDATION_FAILED');
      assert.equal(inspectComp1.validationError?.name, 'INVALID_PARAM_COUNT');
      assert.equal(inspectComp1.validationError?.targetKey, 'sub:["B"]:1');

      assert.equal(inspectComp2.valid, false);
      assert.equal(inspectComp2.jsonError?.name, 'MISSING_FIELD');
      assert.equal(inspectComp2.validationError?.name, 'INVALID_PARAM_COUNT');
      assert.equal(inspectComp2.validationError?.targetKey, 'sub:["B"]:1');

      const session = new LiveSession('audit-major-03', ctx, registry, 'rpg');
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

    // 10. MINOR-01: Cancel pending debounce timer at the START of `#btn-json-apply`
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
        lexicon: PHYSICAL_LEXICON_ID,
        nodes: [{ name: 'old', measure: 'mana' }],
      };

      const runInspect = (): void => {
        inspectTimer = null;
        timerFiredCount++;
        ++inspectSeq;
      };

      inspectTimer = setTimeout(runInspect, 10);

      const incomingValidDoc: V1GraphDoc = {
        format: 'ogmr-graph/1.0.0',
        lexicon: PHYSICAL_LEXICON_ID,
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

    // =========================================================================
    // SECTION C: Security Hygiene & Live Loopback HTTP / SSE Multi-Lexicon Audit
    // =========================================================================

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
      const port = addr.port;
      const baseUrl = `http://127.0.0.1:${port}`;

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

      // SEC-01: Static asset path-traversal hardening (unit + raw HTTP loopback)
      await runCheckAsync('SEC-01:resolvePublicAssetPath-traversal-and-http-hardening', async () => {
        // Unit checks on `resolvePublicAssetPath`
        const okIndex = resolvePublicAssetPath('/');
        assert.equal(okIndex.ok, true);
        assert.ok(okIndex.ok && okIndex.filePath.endsWith(`${path.sep}index.html`));

        const okOverview = resolvePublicAssetPath('/overview');
        assert.equal(okOverview.ok, true);
        assert.ok(okOverview.ok && okOverview.filePath.endsWith(`${path.sep}overview.html`));

        const okBlueprint = resolvePublicAssetPath('/blueprint.js');
        assert.equal(okBlueprint.ok, true);

        const forbiddenPaths: ReadonlyArray<[string, 400 | 403]> = [
          ['/../server.ts', 403],
          ['/../../package.json', 403],
          ['/%2e%2e/server.ts', 403],
          ['/%2e%2e%2fstudio-audit.ts', 403],
          ['/../public-evil/x.js', 403],
          ['/../public2/secret.txt', 403],
          ['/app.js\0.html', 400],
          ['/app.js%00.html', 400],
          ['/%E0%A4%A', 400],
          ['/%ZZ', 400],
        ];

        for (const [badPath, expectedStatus] of forbiddenPaths) {
          const r = resolvePublicAssetPath(badPath);
          assert.equal(r.ok, false, `resolvePublicAssetPath("${badPath}") must reject`);
          if (!r.ok) {
            assert.equal(
              r.status,
              expectedStatus,
              `resolvePublicAssetPath("${badPath}") expected status ${expectedStatus}, got ${r.status}`,
            );
          }
        }

        // Real raw HTTP/1.1 loopback requests (bypassing client-side URL normalization)
        const httpChecks: ReadonlyArray<[string, number]> = [
          ['/', 200],
          ['/overview', 200],
          ['/blueprint.js', 200],
          ['/app.js', 200],
          ['/../server.ts', 403],
          ['/%2e%2e/server.ts', 403],
          ['/../public-evil/x.js', 403],
          ['/app.js%00.html', 400],
          ['/%ZZ', 400],
        ];
        for (const [rawPath, expectedStatus] of httpChecks) {
          const resp = await rawHttpGet(port, rawPath);
          assert.equal(
            resp.status,
            expectedStatus,
            `raw HTTP GET ${rawPath} expected ${expectedStatus}, got ${resp.status}`,
          );
        }

        return `resolvePublicAssetPath blocked all ${forbiddenPaths.length} traversal/sibling/null/encoding attacks (400/403) + raw HTTP loopback verified`;
      });

      // MAJOR-04: Loopback HTTP `/api/session/:id/cast` raw extraction + layer & cross-domain HTTP gates
      await runCheckAsync('MAJOR-04:http-cast-raw-inline-object-and-cross-domain-gates', async () => {
        const createRes = await postRaw('/api/session', JSON.stringify({ world: 'rpg' }));
        assert.equal(createRes.status, 200);
        const sid = String(createRes.body.sessionId ?? '');
        assert.ok(sid.length > 0, 'sessionId must be non-empty');

        try {
          const dupGraphSlice =
            '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","nodes":[{"measure":"heat","measure":"mana"}]}';
          const ovfGraphSlice =
            '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","nodes":[{"measure":"mana"},{"measure":"mana"}],"channels":[{"from":1,"to":2,"weight":1,"bandwidth":1e400}]}';
          const rawOrderSlice =
            '{"format":"ogmr-graph/1.0.0","lexicon":"ogmr.physical.v1","subgraphs":{"A":{"nodes":[{"name":"a","measure":"mana","concept":"projectile","params":[1]}]},"1":{"nodes":[{"name":"one","measure":"mana","concept":"projectile","params":[1,2,3]}]}}}';

          // Compare inspect vs cast across BOTH `"graph"` and `"magic"` inline objects
          for (const field of ['graph', 'magic'] as const) {
            const dupPayload = `{"world":"rpg","${field}":${dupGraphSlice}}`;
            const dupInspect = await postRaw('/api/graph/inspect', dupPayload);
            assert.equal(dupInspect.status, 200);
            assert.equal(dupInspect.body.valid, false);
            assert.equal((dupInspect.body.jsonError as { name?: string } | null)?.name, 'DUPLICATE_NAME');

            const dupCast = await postRaw(`/api/session/${sid}/cast`, dupPayload);
            assert.equal(dupCast.status, 400, `inline ${field} duplicate keys on /cast must return HTTP 400`);
            assert.equal(dupCast.body.ok, false);
            assert.equal((dupCast.body.jsonError as { name?: string } | null)?.name, 'DUPLICATE_NAME');

            const ovfPayload = `{"world":"rpg","${field}":${ovfGraphSlice}}`;
            const ovfInspect = await postRaw('/api/graph/inspect', ovfPayload);
            assert.equal(ovfInspect.status, 200);
            assert.equal(ovfInspect.body.valid, false);
            assert.equal((ovfInspect.body.jsonError as { name?: string } | null)?.name, 'SYNTAX');

            const ovfCast = await postRaw(`/api/session/${sid}/cast`, ovfPayload);
            assert.equal(ovfCast.status, 400, `inline ${field} bandwidth:1e400 on /cast must return HTTP 400`);
            assert.equal(ovfCast.body.ok, false);
            assert.equal((ovfCast.body.jsonError as { name?: string } | null)?.name, 'SYNTAX');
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

          // Strict layer rejection over HTTP (`ogmr.physical.v1` trying to use `oil` or `imbue`)
          const physOilInspect = await postRaw(
            '/api/graph/inspect',
            JSON.stringify({
              world: 'rpg',
              graph: { format: 'ogmr-graph/1.0.0', lexicon: PHYSICAL_LEXICON_ID, nodes: [{ name: 'in', measure: 'oil' }] },
            }),
          );
          assert.equal(physOilInspect.status, 200);
          assert.equal(physOilInspect.body.ok, false);

          const physImbueInspect = await postRaw(
            '/api/graph/inspect',
            JSON.stringify({
              world: 'rpg',
              graph: {
                format: 'ogmr-graph/1.0.0',
                lexicon: PHYSICAL_LEXICON_ID,
                nodes: [
                  { name: 'in', measure: 'mana' },
                  { name: 'c', measure: 'water', concept: 'imbue', params: imbueParams({ duration: 4 }) },
                ],
                channels: [{ from: 'in', to: 'c', weight: 1 }],
              },
            }),
          );
          assert.equal(physImbueInspect.status, 200);
          assert.equal(physImbueInspect.body.ok, false);
          assert.equal(
            (physImbueInspect.body.validationError as { name?: string } | null)?.name,
            'UNRESOLVED_CONCEPT',
          );

          // Cross-domain HTTP inspect (`social` on `rpg`) returns `ok: true`, `compatible: false`, clear warning, and native adapterValidationError
          const socialDoc = resolveCatalogueEntry(
            new URLSearchParams({ id: 'social:harbour-whisper-chain' }),
          )!.graph();
          const socialInspect = await postRaw(
            '/api/graph/inspect',
            JSON.stringify({ world: 'rpg', graph: socialDoc }),
          );
          assert.equal(socialInspect.status, 200);
          assert.equal(socialInspect.body.ok, true);
          assert.equal(socialInspect.body.compatible, false);
          assert.ok(
            typeof socialInspect.body.compatibilityWarning === 'string' &&
              socialInspect.body.compatibilityWarning.length > 0,
          );
          const socialAdapterErr = socialInspect.body.adapterValidationError as { name?: string } | null;
          assert.ok(
            socialAdapterErr !== null &&
              (socialAdapterErr.name === 'UNHANDLED_IN_MEASURE' ||
                socialAdapterErr.name === 'UNHANDLED_OUT_CONCEPT' ||
                socialAdapterErr.name === 'UNHANDLED_OUT_NONE'),
            `HTTP /api/graph/inspect must surface native adapterValidationError on cross-domain graph, got ${JSON.stringify(socialAdapterErr)}`,
          );

          // Cross-domain HTTP cast (`social` into `rpg` session) rejected with HTTP 400 (`ok: false`)
          const socialCast = await postRaw(
            `/api/session/${sid}/cast`,
            JSON.stringify({ graph: socialDoc }),
          );
          assert.equal(socialCast.status, 400);
          assert.equal(socialCast.body.ok, false);
          assert.ok(String(socialCast.body.error ?? '').includes(SOCIAL_LEXICON_ID));

          // Positive control: valid inline graph succeeds with HTTP 200 on the intact session
          const validCast = await postRaw(
            `/api/session/${sid}/cast`,
            JSON.stringify({
              graph: {
                format: 'ogmr-graph/1.0.0',
                lexicon: PHYSICAL_LEXICON_ID,
                nodes: [
                  { name: 'in', measure: 'mana' },
                  { name: 'wait', measure: 'mana', concept: 'hold', params: holdParams({ duration: 0.1 }) },
                ],
                channels: [{ from: 'in', to: 'wait', weight: 1 }],
              },
            }),
          );
          assert.equal(validCast.status, 200);
          assert.equal(validCast.body.ok, true);
        } finally {
          await fetch(`${baseUrl}/api/session/${sid}`, { method: 'DELETE' });
        }

        return 'loopback /inspect & /cast verified raw duplicate keys, 1e400 overflow, declaration order, physical oil/imbue rejection, social->rpg compatibilityWarning + cast rejection (HTTP 400)';
      });

      // SPEC-01: Native adapter.validateGraph() pre-flight coverage via inspectGraphForWorld & HTTP /api/graph/inspect
      await runCheckAsync('SPEC-01:adapter-validateGraph-studio-preflight', async () => {
        using spatialAdp = createSpatialAdapter(ctx, registry.alchemy);
        using socialAdp = createSocialAdapter(ctx, registry.social);
        using occultAdp = createOccultAdapter(ctx, registry.occult);

        const physDoc = resolveCatalogueEntry(new URLSearchParams({ id: 'noita:spark-bolt' }))!.graph();
        const socDoc = resolveCatalogueEntry(
          new URLSearchParams({ id: 'social:harbour-whisper-chain' }),
        )!.graph();
        const occDoc = resolveCatalogueEntry(
          new URLSearchParams({ id: 'occult:bloodline-wither-curse' }),
        )!.graph();

        // Same-domain strict adapters pass pre-flight with adapterValidationError: null
        const okPhys = inspectGraphForWorld(registry, 'rpg', physDoc, { adapter: spatialAdp });
        const okSoc = inspectGraphForWorld(registry, 'social', socDoc, { adapter: socialAdp });
        const okOcc = inspectGraphForWorld(registry, 'occult', occDoc, { adapter: occultAdp });
        assert.equal(okPhys.ok && okPhys.compatible && okPhys.adapterValidationError === null, true);
        assert.equal(okSoc.ok && okSoc.compatible && okSoc.adapterValidationError === null, true);
        assert.equal(okOcc.ok && okOcc.compatible && okOcc.adapterValidationError === null, true);

        // Cross-domain strict adapters natively catch missing handlers via validateGraph()
        const strictNames = new Set([
          'UNHANDLED_IN_MEASURE',
          'UNHANDLED_OUT_CONCEPT',
          'UNHANDLED_OUT_NONE',
        ]);
        const badSocOnRpg = inspectGraphForWorld(registry, 'rpg', socDoc, { adapter: spatialAdp });
        const badPhysOnSoc = inspectGraphForWorld(registry, 'social', physDoc, { adapter: socialAdp });
        const badPhysOnOcc = inspectGraphForWorld(registry, 'occult', physDoc, { adapter: occultAdp });

        for (const [label, res] of [
          ['soc@spatial', badSocOnRpg],
          ['phys@social', badPhysOnSoc],
          ['phys@occult', badPhysOnOcc],
        ] as const) {
          assert.equal(res.ok, true, `${label}: graph itself must remain valid under its declared lexicon`);
          assert.equal(res.compatible, false, `${label}: must report compatible:false`);
          assert.ok(
            res.adapterValidationError && strictNames.has(res.adapterValidationError.name),
            `${label}: expected strict UNHANDLED_* adapterValidationError, got ${JSON.stringify(res.adapterValidationError)}`,
          );
        }

        // Live HTTP /api/graph/inspect positive control: same-domain graph returns adapterValidationError: null
        const httpOk = await postRaw(
          '/api/graph/inspect',
          JSON.stringify({ world: 'rpg', graph: physDoc }),
        );
        assert.equal(httpOk.status, 200);
        assert.equal(httpOk.body.ok, true);
        assert.equal(httpOk.body.compatible, true);
        assert.equal(httpOk.body.adapterValidationError, null);

        return `direct & HTTP validateGraph pre-flight verified across all 3 strict domain adapters (soc@spatial=${badSocOnRpg.adapterValidationError?.name}, phys@social=${badPhysOnSoc.adapterValidationError?.name}, phys@occult=${badPhysOnOcc.adapterValidationError?.name})`;
      });

      // HTTP-01: Live `/api/lexicons`, `/api/catalogue`, `/api/graph/preset`, `/api/trace`, `/api/summary`
      await runCheckAsync('HTTP-01:live-lexicons-catalogue-trace-and-summary-endpoints', async () => {
        // 1. GET /api/lexicons
        const lexResp = await fetch(`${baseUrl}/api/lexicons`);
        assert.equal(lexResp.status, 200);
        const lexBody = (await lexResp.json()) as SerializedLexiconRegistry;
        assert.equal(lexBody.default, ALCHEMY_LEXICON_ID);
        assert.equal(lexBody.id, ALCHEMY_LEXICON_ID);
        assert.deepEqual(Object.keys(lexBody.lexicons).sort(), [...LEXICON_IDS].sort());
        assert.deepEqual(lexBody.worldLexicon, WORLD_LEXICON);
        assertDiscreteFloorMap(lexBody);

        // 2. GET /api/catalogue
        const catResp = await fetch(`${baseUrl}/api/catalogue`);
        assert.equal(catResp.status, 200);
        const catBody = (await catResp.json()) as {
          entries: Array<{ id: string; domain: string; lexicon: string }>;
          worlds: string[];
          worldMeta: Array<{ id: string; lexiconId: string }>;
          cards: string[];
          counts: Record<string, number>;
        };
        assert.equal(catBody.entries.length, 442, `expected 442 catalogue entries, got ${catBody.entries.length}`);
        assert.equal(catBody.counts.total, PRESET_COUNTS.total);
        assert.equal(catBody.worlds.length, WORLD_NAMES.length);
        assert.equal(catBody.worldMeta.length, WORLD_META.length);
        for (const wm of catBody.worldMeta) {
          assert.ok(
            (LEXICON_IDS as readonly string[]).includes(wm.lexiconId),
            `world ${wm.id} missing valid lexiconId`,
          );
        }
        assert.equal(catBody.cards.length, CARD_NAMES.length);
        assert.equal(catBody.cards.length, 106);

        const socialEntries = catBody.entries.filter((e) => e.lexicon === SOCIAL_LEXICON_ID);
        const occultEntries = catBody.entries.filter((e) => e.lexicon === OCCULT_LEXICON_ID);
        assert.ok(socialEntries.length >= 38, `expected >= 38 social entries, got ${socialEntries.length}`);
        assert.ok(occultEntries.length >= 38, `expected >= 38 occult entries, got ${occultEntries.length}`);

        // 3. GET /api/graph/preset across spatial, social, occult & custom wand cards
        for (const query of [
          'id=noita:spark-bolt',
          'id=social:harbour-whisper-chain',
          'id=occult:bloodline-wither-curse',
          'cards=double-spell,spark-bolt,spark-bolt',
        ]) {
          const pr = await fetch(`${baseUrl}/api/graph/preset?${query}`);
          assert.equal(pr.status, 200, `GET /api/graph/preset?${query} failed`);
          const pBody = (await pr.json()) as { graph?: V1GraphDoc; lexicon?: string };
          assert.ok(pBody.graph && pBody.graph.format === 'ogmr-graph/1.0.0');
          assert.ok(pBody.lexicon && (LEXICON_IDS as readonly string[]).includes(pBody.lexicon));
        }

        // 4. GET /api/trace & GET /api/summary across spatial (physical & alchemy), social, and occult
        const traceTargets: ReadonlyArray<{ id: string; world: string; expectedGraphLex: LexiconId; expectedWorldLex: LexiconId }> = [
          {
            id: 'noita:spark-bolt',
            world: 'rpg',
            expectedGraphLex: PHYSICAL_LEXICON_ID,
            expectedWorldLex: ALCHEMY_LEXICON_ID,
          },
          {
            id: 'fixture:alchemy-transmute',
            world: 'rpg',
            expectedGraphLex: ALCHEMY_LEXICON_ID,
            expectedWorldLex: ALCHEMY_LEXICON_ID,
          },
          {
            id: 'social:harbour-whisper-chain',
            world: 'social',
            expectedGraphLex: SOCIAL_LEXICON_ID,
            expectedWorldLex: SOCIAL_LEXICON_ID,
          },
          {
            id: 'occult:bloodline-wither-curse',
            world: 'occult',
            expectedGraphLex: OCCULT_LEXICON_ID,
            expectedWorldLex: OCCULT_LEXICON_ID,
          },
        ];

        for (const target of traceTargets) {
          for (const endpoint of ['/api/trace', '/api/summary'] as const) {
            const resp = await fetch(
              `${baseUrl}${endpoint}?id=${encodeURIComponent(target.id)}&world=${encodeURIComponent(target.world)}`,
            );
            assert.equal(resp.status, 200, `GET ${endpoint} (${target.id} on ${target.world}) failed`);
            const data = (await resp.json()) as {
              world: string;
              lexiconId: string;
              graphLexicon: string;
              compatible: boolean;
              diagnostics: number;
              maxImbalance: number;
              result: { done: boolean; error: string | null; inflow: number; delivered: number };
            };
            assert.equal(data.world, target.world);
            assert.equal(data.lexiconId, target.expectedWorldLex);
            assert.equal(data.graphLexicon, target.expectedGraphLex);
            assert.equal(data.compatible, true);
            assert.equal(data.result.done, true);
            assert.equal(data.result.error, null);
            assert.equal(data.diagnostics, 0);
            assert.ok(data.maxImbalance <= 1e-9, `${endpoint} ${target.id} imbalance=${data.maxImbalance}`);
            assert.ok(data.result.inflow > 0, `${endpoint} ${target.id} inflow must be > 0`);
            assert.ok(data.result.delivered > 0, `${endpoint} ${target.id} delivered must be > 0`);
          }
        }

        return `GET /api/lexicons(5), /api/catalogue(442 presets, 8 worlds, 106 cards), /api/trace & /api/summary across physical/alchemy/social/occult all PASS (imbalance<=1e-9, diag=0)`;
      });

      // HTTP-02: Live SSE multi-domain cast, real-time frame updates, conservation & 0 diagnostics
      await runCheckAsync('HTTP-02:multi-domain-live-cast-sse-and-conservation', async () => {
        const scenarios: ReadonlyArray<{
          world: string;
          expectedLexiconId: LexiconId;
          presetIds: readonly string[];
        }> = [
          {
            world: 'rpg',
            expectedLexiconId: ALCHEMY_LEXICON_ID,
            presetIds: ['noita:spark-bolt', 'fixture:alchemy-transmute'],
          },
          {
            world: 'social',
            expectedLexiconId: SOCIAL_LEXICON_ID,
            presetIds: ['social:harbour-whisper-chain'],
          },
          {
            world: 'occult',
            expectedLexiconId: OCCULT_LEXICON_ID,
            presetIds: ['occult:bloodline-wither-curse'],
          },
        ];

        const summaryParts: string[] = [];

        for (const sc of scenarios) {
          const createRes = await postRaw('/api/session', JSON.stringify({ world: sc.world }));
          assert.equal(createRes.status, 200, `POST /api/session (${sc.world}) failed`);
          const sid = String(createRes.body.sessionId ?? '');
          assert.ok(sid.length > 0);

          let sse: SseStreamHandle | null = null;
          try {
            sse = await connectSseStream(port, sid);
            const initFrame = await sse.waitForFrame((f) => f.sessionId === sid, 2000);
            assert.equal(initFrame.world, sc.world);
            assert.equal(initFrame.lexiconId, sc.expectedLexiconId);

            for (const presetId of sc.presetIds) {
              const entry = resolveCatalogueEntry(new URLSearchParams({ id: presetId }));
              assert.ok(entry, `missing preset ${presetId}`);
              const castRes = await postRaw(
                `/api/session/${sid}/cast`,
                JSON.stringify({ graph: entry.graph(), budget: 240 }),
              );
              assert.equal(
                castRes.status,
                200,
                `live cast ${presetId} on ${sc.world} failed: ${JSON.stringify(castRes.body)}`,
              );
              assert.equal(castRes.body.ok, true);
            }

            // Wait for live 30 Hz SSE loop to step and broadcast updated frames with conservation stats
            const liveFrame = await sse.waitForFrame(
              (f) =>
                f.stats.totalCasts >= sc.presetIds.length &&
                f.t >= 0.12 &&
                sumValues(f.ledger.inflow) > 0,
              3000,
            );

            assert.equal(liveFrame.world, sc.world);
            assert.equal(liveFrame.lexiconId, sc.expectedLexiconId);
            assert.equal(liveFrame.stats.totalCasts, sc.presetIds.length);
            assert.equal(liveFrame.ledger.diagnostics, 0, `${sc.world} diagnostics must be 0`);
            assert.equal(liveFrame.stats.diagnostics, 0);
            assert.ok(
              liveFrame.stats.maxImbalance <= 1e-9,
              `${sc.world} maxImbalance=${liveFrame.stats.maxImbalance} exceeded 1e-9`,
            );
            const totalInflow = sumValues(liveFrame.ledger.inflow);
            assert.ok(totalInflow > 0, `${sc.world} SSE ledger inflow must be > 0`);

            summaryParts.push(
              `${sc.world}(${sc.presetIds.length} casts, t=${liveFrame.t.toFixed(2)}s, inflow=${totalInflow.toFixed(0)}, imb=${liveFrame.stats.maxImbalance}, diag=0, sseFrames=${sse.frames.length})`,
            );
          } finally {
            sse?.close();
            await fetch(`${baseUrl}/api/session/${sid}`, { method: 'DELETE' });
          }
        }

        return `live SSE + conservation verified: ${summaryParts.join('; ')}`;
      });

      // INT-01: True 3D Aim, 3D Cast Ray, 3D Spawn, Smooth Continuous Move-Input & Aim-Preset
      await runCheckAsync('INT-01:3d-aim-cast-spawn-and-smooth-move', async () => {
        const straightProjGraph: V1GraphDoc = {
          format: 'ogmr-graph/1.0.0',
          lexicon: PHYSICAL_LEXICON_ID,
          nodes: [
            { name: 'in', measure: 'mana' },
            { name: 'lif', measure: 'mana', threshold: 60, leak: 0 },
            {
              name: 'bolt',
              measure: 'mana',
              concept: 'projectile',
              params: projectileParams({
                speed: 14,
                gravity: 0,
                radius: 0.12,
                bounce: 0,
                pierce: 0,
                homing: 0,
              }),
            },
            {
              name: 'hit',
              measure: 'damage',
              concept: 'manifest',
              params: manifestParams({ rate: 0 }),
            },
          ],
          channels: [
            { from: 'in', to: 'lif', weight: 1 },
            { from: 'lif', to: 'bolt', weight: 1 },
            { from: 'bolt', to: 'hit', exit: 'match', weight: 1 },
          ],
        };

        const worlds3d = ['voxel3d', 'rapier3d', 'kinematic3d'] as const;
        const verifiedWorlds: string[] = [];

        for (const worldName of worlds3d) {
          const createRes = await postRaw('/api/session', JSON.stringify({ world: worldName }));
          assert.equal(createRes.status, 200, `POST /api/session (${worldName}) failed`);
          const sid = String(createRes.body.sessionId ?? '');
          assert.ok(sid.length > 0);

          let sse: SseStreamHandle | null = null;
          try {
            const initFrame = createRes.body.frame as LiveFramePacket;
            assert.equal(initFrame.world, worldName);
            assert.ok(initFrame.caster.pos, `${worldName} initial caster.pos missing`);
            const p0 = [...initFrame.caster.pos] as [number, number, number];

            // 1. True 3D aiming via control({ action: 'aim', pos: [11, 4, 5] })
            const aimTarget1: [number, number, number] = [11, 4, 5];
            const aimRes = await postRaw(
              `/api/session/${sid}/control`,
              JSON.stringify({ action: 'aim', pos: aimTarget1 }),
            );
            assert.equal(aimRes.status, 200);
            const aimFrame = aimRes.body.frame as LiveFramePacket;
            assert.ok(aimFrame.caster.forward, `${worldName} caster.forward missing after 3D aim`);
            const expDiff1 = [
              aimTarget1[0] - p0[0],
              aimTarget1[1] - p0[1],
              aimTarget1[2] - p0[2],
            ] as const;
            const expLen1 = Math.hypot(expDiff1[0], expDiff1[1], expDiff1[2]);
            const expFwd1 = [
              expDiff1[0] / expLen1,
              expDiff1[1] / expLen1,
              expDiff1[2] / expLen1,
            ] as const;
            assert.ok(
              Math.abs(aimFrame.caster.forward[1]) > 0.1,
              `${worldName} 3D aim discarded Y axis: forward=${JSON.stringify(aimFrame.caster.forward)}`,
            );
            assert.ok(
              Math.abs(aimFrame.caster.forward[2]) > 0.05,
              `${worldName} 3D aim locked Z axis: forward=${JSON.stringify(aimFrame.caster.forward)}`,
            );
            assert.ok(
              Math.hypot(
                aimFrame.caster.forward[0] - expFwd1[0],
                aimFrame.caster.forward[1] - expFwd1[1],
                aimFrame.caster.forward[2] - expFwd1[2],
              ) < 1e-6,
              `${worldName} 3D aim forward mismatch: got ${JSON.stringify(aimFrame.caster.forward)}, expected ${JSON.stringify(expFwd1)}`,
            );
            assert.deepEqual(aimFrame.caster.aimTarget, aimTarget1);

            // 2. True 3D cast with aimPos: [11, -3, 5] fires carrier along exact 3D vector
            const castTarget: [number, number, number] = [11, -3, 5];
            const castRes = await postRaw(
              `/api/session/${sid}/cast`,
              JSON.stringify({ graph: straightProjGraph, budget: 120, aimPos: castTarget }),
            );
            assert.equal(castRes.status, 200, `${worldName} 3D cast failed`);
            assert.equal(castRes.body.ok, true);
            const castFrame = castRes.body.frame as LiveFramePacket;
            const expDiffCast = [
              castTarget[0] - p0[0],
              castTarget[1] - p0[1],
              castTarget[2] - p0[2],
            ] as const;
            const expLenCast = Math.hypot(expDiffCast[0], expDiffCast[1], expDiffCast[2]);
            const expFwdCast = [
              expDiffCast[0] / expLenCast,
              expDiffCast[1] / expLenCast,
              expDiffCast[2] / expLenCast,
            ] as const;
            assert.ok(castFrame.caster.forward);
            assert.ok(
              Math.hypot(
                castFrame.caster.forward[0] - expFwdCast[0],
                castFrame.caster.forward[1] - expFwdCast[1],
                castFrame.caster.forward[2] - expFwdCast[2],
              ) < 1e-6,
              `${worldName} cast aimPos[3] forward mismatch`,
            );
            assert.deepEqual(castFrame.caster.aimTarget, castTarget);

            // Step 2 ticks and verify the spawned projectile carrier moves along true 3D vector
            await postRaw(`/api/session/${sid}/control`, JSON.stringify({ action: 'step' }));
            const stepCastRes = await postRaw(
              `/api/session/${sid}/control`,
              JSON.stringify({ action: 'step' }),
            );
            const stepCastFrame = stepCastRes.body.frame as LiveFramePacket;
            const carrier = stepCastFrame.view.carriers.find((c) => c.vel || c.pos);
            assert.ok(carrier, `${worldName} expected active projectile carrier after 3D cast`);
            const carrierDirRaw = carrier.vel
              ? carrier.vel
              : carrier.pos
                ? ([
                    carrier.pos[0] - p0[0],
                    carrier.pos[1] - p0[1],
                    carrier.pos[2] - p0[2],
                  ] as const)
                : ([0, 0, 0] as const);
            const carrierSpeed = Math.hypot(
              carrierDirRaw[0],
              carrierDirRaw[1],
              carrierDirRaw[2],
            );
            assert.ok(carrierSpeed > 1e-3, `${worldName} carrier has zero velocity/displacement`);
            const carrierDir = [
              carrierDirRaw[0] / carrierSpeed,
              carrierDirRaw[1] / carrierSpeed,
              carrierDirRaw[2] / carrierSpeed,
            ] as const;
            const cosSim =
              carrierDir[0] * expFwdCast[0] +
              carrierDir[1] * expFwdCast[1] +
              carrierDir[2] * expFwdCast[2];
            assert.ok(
              cosSim > 0.99,
              `${worldName} carrier trajectory did not match 3D aimPos ray (cos=${cosSim.toFixed(4)}, dir=${JSON.stringify(carrierDir)}, exp=${JSON.stringify(expFwdCast)})`,
            );
            assert.ok(
              carrierDir[1] < -0.1 && carrierDir[2] > 0.05,
              `${worldName} carrier missing true 3D Y/Z components: ${JSON.stringify(carrierDir)}`,
            );

            // Cancel active cast so clean state remains for spawn / move / preset checks
            const cancelRes = await postRaw(
              `/api/session/${sid}/control`,
              JSON.stringify({ action: 'cancel-all' }),
            );
            const preSpawnFrame = cancelRes.body.frame as LiveFramePacket;
            const beforeIds = new Set<number>();
            for (const d of preSpawnFrame.draw) {
              if ('id' in d && typeof d.id === 'number') beforeIds.add(d.id);
            }

            // 3. Exact 3D spawn via control({ action: 'spawn', pos: [10, 2.5, 4] })
            const spawnPos: [number, number, number] = [10, 2.5, 4];
            const spawnRes = await postRaw(
              `/api/session/${sid}/control`,
              JSON.stringify({ action: 'spawn', pos: spawnPos }),
            );
            assert.equal(spawnRes.status, 200);
            const spawnFrame = spawnRes.body.frame as LiveFramePacket;
            const spawnedDraw = spawnFrame.draw.find(
              (d) => 'id' in d && typeof d.id === 'number' && !beforeIds.has(d.id),
            );
            assert.ok(spawnedDraw, `${worldName} 3D spawn did not add a new world object`);
            let spawnedCenter: [number, number, number];
            if (spawnedDraw.k === 'ball') {
              spawnedCenter = [spawnedDraw.p[0], spawnedDraw.p[1], spawnedDraw.p[2]];
            } else if (spawnedDraw.k === 'solid') {
              const n = spawnedDraw.pts.length;
              let sx = 0;
              let sy = 0;
              let sz = 0;
              for (const pt of spawnedDraw.pts) {
                sx += pt[0];
                sy += pt[1];
                sz += pt[2];
              }
              spawnedCenter = [sx / n, sy / n, sz / n];
            } else {
              assert.fail(`${worldName} unexpected spawned drawable kind: ${spawnedDraw.k}`);
            }
            assert.ok(
              Math.hypot(
                spawnedCenter[0] - spawnPos[0],
                spawnedCenter[1] - spawnPos[1],
                spawnedCenter[2] - spawnPos[2],
              ) < 1e-5,
              `${worldName} 3D spawn coords mismatch: got ${JSON.stringify(spawnedCenter)}, expected ${JSON.stringify(spawnPos)}`,
            );
            const spawnRipple = spawnFrame.ripples.find(
              (r) =>
                r.kind === 'spawn' &&
                Math.hypot(
                  r.pos[0] - spawnPos[0],
                  r.pos[1] - spawnPos[1],
                  r.pos[2] - spawnPos[2],
                ) < 1e-5,
            );
            assert.ok(spawnRipple, `${worldName} missing spawn ripple at exact 3D coordinates`);

            // 4. Smooth continuous held-key movement (`move-input`) across all 3 axes + clean stop
            const startMovePos = [...spawnFrame.caster.pos!] as [number, number, number];
            const moveStartRes = await postRaw(
              `/api/session/${sid}/control`,
              JSON.stringify({ action: 'move-input', dx: 1, dy: 0.5, dz: 0.5 }),
            );
            assert.equal(moveStartRes.status, 200);
            const afterInputFrame = moveStartRes.body.frame as LiveFramePacket;
            assert.deepEqual(
              afterInputFrame.caster.pos,
              startMovePos,
              `${worldName} move-input must NOT discrete-teleport before stepping`,
            );

            let movedFrame = afterInputFrame;
            const moveTicks = 6;
            for (let i = 0; i < moveTicks; i++) {
              const sr = await postRaw(
                `/api/session/${sid}/control`,
                JSON.stringify({ action: 'step' }),
              );
              movedFrame = sr.body.frame as LiveFramePacket;
            }
            const movedPos = movedFrame.caster.pos!;
            const inputMag = Math.hypot(1, 0.5, 0.5);
            const expectedDist = moveTicks * (1 / 30) * 8.5;
            const expDx = (1 / inputMag) * expectedDist;
            const expDy = (0.5 / inputMag) * expectedDist;
            const expDz = (0.5 / inputMag) * expectedDist;
            assert.ok(
              Math.abs(movedPos[0] - (startMovePos[0] + expDx)) < 1e-4 &&
                Math.abs(movedPos[1] - (startMovePos[1] + expDy)) < 1e-4 &&
                Math.abs(movedPos[2] - (startMovePos[2] + expDz)) < 1e-4,
              `${worldName} smooth 3D move-input mismatch: start=${JSON.stringify(startMovePos)}, moved=${JSON.stringify(movedPos)}, expDelta=${JSON.stringify([expDx, expDy, expDz])}`,
            );

            // Release move-input -> (0, 0, 0) and confirm zero drift over subsequent ticks
            await postRaw(
              `/api/session/${sid}/control`,
              JSON.stringify({ action: 'move-input', dx: 0, dy: 0, dz: 0 }),
            );
            let stoppedFrame = movedFrame;
            for (let i = 0; i < 3; i++) {
              const sr = await postRaw(
                `/api/session/${sid}/control`,
                JSON.stringify({ action: 'step' }),
              );
              stoppedFrame = sr.body.frame as LiveFramePacket;
            }
            assert.deepEqual(
              stoppedFrame.caster.pos,
              movedPos,
              `${worldName} casterPos drifted after releasing move-input to (0,0,0)`,
            );

            // 5. Aim preset (`aim-preset: 'off-target'`) updates caster.forward cleanly
            const aheadRes = await postRaw(
              `/api/session/${sid}/control`,
              JSON.stringify({ action: 'aim-preset', preset: 'ahead' }),
            );
            const aheadFwd = (aheadRes.body.frame as LiveFramePacket).caster.forward!;
            const offTargetRes = await postRaw(
              `/api/session/${sid}/control`,
              JSON.stringify({ action: 'aim-preset', preset: 'off-target' }),
            );
            const offTargetFwd = (offTargetRes.body.frame as LiveFramePacket).caster.forward!;
            const presetDelta = Math.hypot(
              offTargetFwd[0] - aheadFwd[0],
              offTargetFwd[1] - aheadFwd[1],
              offTargetFwd[2] - aheadFwd[2],
            );
            assert.ok(
              presetDelta > 0.25,
              `${worldName} aim-preset 'off-target' did not update caster.forward (delta=${presetDelta.toFixed(4)})`,
            );

            // Verify cast({ preset: 'floor' }) forwards preset cleanly through server.ts
            const floorCastRes = await postRaw(
              `/api/session/${sid}/cast`,
              JSON.stringify({ graph: straightProjGraph, budget: 60, preset: 'floor' }),
            );
            assert.equal(floorCastRes.status, 200);
            const floorFwd = (floorCastRes.body.frame as LiveFramePacket).caster.forward!;
            assert.ok(
              Math.hypot(
                floorFwd[0] - offTargetFwd[0],
                floorFwd[1] - offTargetFwd[1],
                floorFwd[2] - offTargetFwd[2],
              ) > 0.15,
              `${worldName} cast with preset 'floor' did not update caster.forward`,
            );

            // Verify paused SSE broadcast on action: 'aim' (on voxel3d)
            if (worldName === 'voxel3d') {
              await postRaw(
                `/api/session/${sid}/control`,
                JSON.stringify({ action: 'pause', value: true }),
              );
              sse = await connectSseStream(port, sid);
              await sse.waitForFrame((f) => f.paused === true, 1500);
              const pausedAim: [number, number, number] = [14, 3, 6];
              await postRaw(
                `/api/session/${sid}/control`,
                JSON.stringify({ action: 'aim', pos: pausedAim }),
              );
              const pausedAimFrame = await sse.waitForFrame(
                (f) =>
                  f.paused === true &&
                  Array.isArray(f.caster.aimTarget) &&
                  f.caster.aimTarget[0] === pausedAim[0] &&
                  f.caster.aimTarget[1] === pausedAim[1] &&
                  f.caster.aimTarget[2] === pausedAim[2],
                1500,
              );
              assert.deepEqual(pausedAimFrame.caster.aimTarget, pausedAim);
            }

            verifiedWorlds.push(worldName);
          } finally {
            sse?.close();
            await fetch(`${baseUrl}/api/session/${sid}`, { method: 'DELETE' });
          }
        }

        // Bonus check: RPG per-axis smooth movement + wall slide + clean stop
        const rpgCreate = await postRaw('/api/session', JSON.stringify({ world: 'rpg' }));
        assert.equal(rpgCreate.status, 200);
        const rpgSid = String(rpgCreate.body.sessionId ?? '');
        try {
          const rpgInit = rpgCreate.body.frame as LiveFramePacket;
          const rpgP0 = [...rpgInit.caster.pos!] as [number, number, number];
          await postRaw(
            `/api/session/${rpgSid}/control`,
            JSON.stringify({ action: 'move-input', dx: 1, dy: 0.5, dz: 0 }),
          );
          let rpgMoved = rpgInit;
          for (let i = 0; i < 4; i++) {
            const sr = await postRaw(
              `/api/session/${rpgSid}/control`,
              JSON.stringify({ action: 'step' }),
            );
            rpgMoved = sr.body.frame as LiveFramePacket;
          }
          assert.ok(
            rpgMoved.caster.pos![0] > rpgP0[0] + 0.5 && rpgMoved.caster.pos![1] > rpgP0[1] + 0.25,
            `rpg smooth move-input did not advance caster`,
          );
          assert.equal(rpgMoved.caster.pos![2], 0, 'rpg 2D caster Z must remain 0');
          await postRaw(
            `/api/session/${rpgSid}/control`,
            JSON.stringify({ action: 'move-input', dx: 0, dy: 0, dz: 0 }),
          );
          const rpgStop1 = (
            await postRaw(`/api/session/${rpgSid}/control`, JSON.stringify({ action: 'step' }))
          ).body.frame as LiveFramePacket;
          assert.deepEqual(rpgStop1.caster.pos, rpgMoved.caster.pos);
        } finally {
          await fetch(`${baseUrl}/api/session/${rpgSid}`, { method: 'DELETE' });
        }

        return `3D aim + 3D cast ray + exact 3D spawn + smooth 3D move-input + aim-preset + paused SSE aim verified on [${verifiedWorlds.join(', ')}] + rpg smooth move`;
      });
    } finally {
      await studio.close();
    }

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
    registry.dispose();
  }
}

await main();
