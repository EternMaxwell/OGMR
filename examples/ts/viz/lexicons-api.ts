/**
 * OGMR v1.0.0 Multi-Lexicon Serialization, Unified Graph Flattening & Live Inspection API
 * (`viz/lexicons-api.ts`).
 *
 * Queries all 5 layered native `Lexicon` handles (`ogmr.core.v1`, `ogmr.physical.v1`,
 * `ogmr.alchemy.v1`, `ogmr.social.v1`, `ogmr.occult.v1`) and validates arbitrary unified
 * `ogmr-graph/1.0.0` documents (direct root `nodes`, modular `subgraphs` + `instances`,
 * mixed glue nodes + instances, and recursively nested `subgraphs`) directly through
 * `GraphBuilder.loadJson()` + `build()` on the native OGMR runtime, returning structured JSON/Validation
 * error diagnostics, AUTO IN entry metadata, exact-rational APSP cross-measure conversion
 * routes, lexicon-world compatibility checks, and honest per-world native support & node
 * status badges keyed by a unified path-scoped addressing scheme shared with `viz/session.ts`
 * and `viz/public/blueprint.js`.
 */
import {
  ExitKind,
  GraphBuilder,
  JsonErrorCode,
  MEASURE_ID_NONE,
  OgmrError,
  ValidationErrorCode,
  type Graph,
  type JsonError,
  type MeasureId,
  type ValidationError,
} from '@ogmr/node';
import {
  ALCHEMY_CONCEPTS,
  ALCHEMY_LEXICON_ID,
  ALCHEMY_MEASURES,
  CONCEPT_DEFAULTS,
  CORE_LEXICON_ID,
  DEFAULT_SPATIAL_LEXICON_ID,
  DISCRETE_FLOOR_PARAMS,
  isLexiconId,
  LEXICON_DOCS,
  LEXICON_IDS,
  OCCULT_CONCEPTS,
  OCCULT_LEXICON_ID,
  OCCULT_MEASURES,
  PHYSICAL_LEXICON_ID,
  SOCIAL_CONCEPTS,
  SOCIAL_LEXICON_ID,
  SOCIAL_MEASURES,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
} from '../presets/lexicon.ts';
import type {
  LexiconId,
  V1EndpointDoc,
  V1ExitKind,
  V1GraphDoc,
  V1LocalRef,
  V1NodeDoc,
  V1SubgraphDoc,
} from '../presets/types.ts';
import type { DomainKind, WorldName } from '../worlds/scenes.ts';

/* ========================================================================= */
/* 1. Enum Name Maps & Structured Error Formatting                           */
/* ========================================================================= */

export const JSON_ERROR_NAMES: Readonly<Record<number, string>> = {
  [JsonErrorCode.NONE]: 'NONE',
  [JsonErrorCode.SYNTAX]: 'SYNTAX',
  [JsonErrorCode.SCHEMA_TYPE]: 'SCHEMA_TYPE',
  [JsonErrorCode.MISSING_FIELD]: 'MISSING_FIELD',
  [JsonErrorCode.UNKNOWN_FIELD]: 'UNKNOWN_FIELD',
  [JsonErrorCode.UNRESOLVED_REF]: 'UNRESOLVED_REF',
  [JsonErrorCode.DUPLICATE_NAME]: 'DUPLICATE_NAME',
  [JsonErrorCode.VALUE_OUT_OF_RANGE]: 'VALUE_OUT_OF_RANGE',
  [JsonErrorCode.VALIDATION_FAILED]: 'VALIDATION_FAILED',
};

export const VALIDATION_ERROR_NAMES: Readonly<Record<number, string>> = {
  [ValidationErrorCode.NONE]: 'NONE',
  [ValidationErrorCode.ARBITRAGE_CYCLE]: 'ARBITRAGE_CYCLE',
  [ValidationErrorCode.EMPTY_GRAPH]: 'EMPTY_GRAPH',
  [ValidationErrorCode.EXIT_WEIGHT_OVERFLOW]: 'EXIT_WEIGHT_OVERFLOW',
  [ValidationErrorCode.ZERO_LATENCY_CYCLE]: 'ZERO_LATENCY_CYCLE',
  [ValidationErrorCode.UNREACHABLE_CONVERSION]: 'UNREACHABLE_CONVERSION',
  [ValidationErrorCode.UNALLOWED_MEASURE]: 'UNALLOWED_MEASURE',
  [ValidationErrorCode.UNRESOLVED_MEASURE]: 'UNRESOLVED_MEASURE',
  [ValidationErrorCode.INVALID_PARAM_COUNT]: 'INVALID_PARAM_COUNT',
  [ValidationErrorCode.INVALID_EXIT_KIND]: 'INVALID_EXIT_KIND',
  [ValidationErrorCode.UNRESOLVED_CONCEPT]: 'UNRESOLVED_CONCEPT',
  [ValidationErrorCode.UNHANDLED_IN_MEASURE]: 'UNHANDLED_IN_MEASURE',
  [ValidationErrorCode.UNHANDLED_OUT_CONCEPT]: 'UNHANDLED_OUT_CONCEPT',
  [ValidationErrorCode.UNHANDLED_OUT_NONE]: 'UNHANDLED_OUT_NONE',
};

export const EXIT_KIND_NAMES: Readonly<Record<number, string>> = {
  [ExitKind.NONE]: 'none',
  [ExitKind.FLOW]: 'flow',
  [ExitKind.MATCH]: 'match',
  [ExitKind.REST]: 'rest',
};

export interface FormattedJsonError {
  code: number;
  name: string;
  byteOffset: number;
  line: number;
  column: number;
}

export interface FormattedValidationError {
  code: number;
  name: string;
  instanceId: number;
  nodeId: number;
  exitKind: number;
  exitName: string;
  measureId: number;
  measureName: string | null;
  toMeasureId: number;
  toMeasureName: string | null;
  conceptId: number;
  conceptName: string | null;
  value: number;
  /** Unified Blueprint node key (`"node:<1-based>"` or `"sub:<path>:<1-based>"`), if resolved. */
  targetKey?: string | null;
  /** Human-readable hierarchical node path (e.g. `"root:proj"` or `"mid_0/leaf_0:burst"`). */
  targetPath?: string | null;
  /** Enclosing Blueprint instance card keys from root down to parent scope. */
  targetAncestors?: string[];
}

export function formatJsonError(err?: JsonError): FormattedJsonError | null {
  if (!err || err.code === JsonErrorCode.NONE) return null;
  return {
    code: err.code,
    name: JSON_ERROR_NAMES[err.code] ?? `JSON_ERROR_${err.code}`,
    byteOffset: err.byteOffset,
    line: err.line,
    column: err.column,
  };
}

/* ========================================================================= */
/* 2. Unified Path-Scoped Addressing & Recursive Flattening (Core 1:1)       */
/* ========================================================================= */

export const MAX_SUBGRAPH_DEPTH = 64;

export function isCompiledLexiconRegistry(
  value: CompiledLexiconRegistry | CompiledLexicon | null | undefined,
): value is CompiledLexiconRegistry {
  return Boolean(
    value &&
      typeof value === 'object' &&
      'byId' in value &&
      typeof value.byId === 'object' &&
      value.byId !== null &&
      'forWorld' in value &&
      typeof value.forWorld === 'function',
  );
}

function makeDict<T = unknown>(): Record<string, T> {
  return Object.create(null) as Record<string, T>;
}

function hasOwn(obj: unknown, key: string): boolean {
  return Boolean(obj && typeof obj === 'object' && Object.prototype.hasOwnProperty.call(obj, key));
}

function getOwn<T>(obj: Readonly<Record<string, T>> | null | undefined, key: string): T | undefined {
  return hasOwn(obj, key) ? (obj as Readonly<Record<string, T>>)[key] : undefined;
}

function setOwn<T>(obj: Record<string, T>, key: string, value: T): Record<string, T> {
  Object.defineProperty(obj, key, {
    value,
    enumerable: true,
    writable: true,
    configurable: true,
  });
  return obj;
}

function isPlainObject(v: unknown): v is Record<string, unknown> {
  return Boolean(v && typeof v === 'object' && !Array.isArray(v));
}

/** Collision-free Blueprint node key: `"node:<1-based>"` at root, `"sub:<json-path>:<1-based>"` in subgraphs. */
export function makeNodeDefKey(defPath: readonly string[], localNodeIdx0: number): string {
  return defPath.length === 0
    ? `node:${localNodeIdx0 + 1}`
    : `sub:${JSON.stringify(defPath)}:${localNodeIdx0 + 1}`;
}

/** Collision-free Blueprint instance card key: `"inst:<1-based>"` at root, `"sub:<json-path>:inst:<1-based>"` in subgraphs. */
export function makeInstCardKey(defPath: readonly string[], instIdx0: number): string {
  return defPath.length === 0
    ? `inst:${instIdx0 + 1}`
    : `sub:${JSON.stringify(defPath)}:inst:${instIdx0 + 1}`;
}

/** Collision-free Blueprint wire key: `"root:ch:<1-based>"` at root, `"sub:<json-path>:ch:<1-based>"` in subgraphs. */
export function makeWireKey(defPath: readonly string[], chIdx0: number): string {
  return defPath.length === 0
    ? `root:ch:${chIdx0 + 1}`
    : `sub:${JSON.stringify(defPath)}:ch:${chIdx0 + 1}`;
}

/**
 * Canonical OGMR v1.0.0 automatic-IN predicate (matching Core `computeCanonicalAutoInNodes`):
 * a flattened node is an automatic `IN` entry iff it has no concept and zero total incoming edges.
 */
export function isAutoInNode(
  node: Pick<V1NodeDoc, 'concept'> | null | undefined,
  totalIncomingEdgeCount: number,
): boolean {
  const hasConcept = typeof node?.concept === 'string' && node.concept.length > 0;
  return !hasConcept && totalIncomingEdgeCount === 0;
}

function formatDefPathDisplay(path: readonly string[]): string {
  if (path.length === 0) return 'root';
  if (path.some((seg) => seg.includes('/') || seg.includes(':') || seg.includes('"'))) {
    return JSON.stringify(path);
  }
  return path.join('/');
}

export interface FlattenedNode {
  readonly flatIdx: number;
  readonly flatId: number;
  /** `0` for direct root nodes (`1..L`), `1..K` for root-instance-owned nodes (`L+1..`). */
  readonly rootInstanceId: number;
  readonly defPath: readonly string[];
  readonly defKey: string;
  readonly localNodeIdx: number;
  readonly node: V1NodeDoc;
  readonly displayPath: string;
  readonly ancestorInstKeys: readonly string[];
}

export interface FlattenedEdge {
  readonly fromFlatIdx: number;
  readonly toFlatIdx: number;
  readonly exit: V1ExitKind;
  readonly weight: number;
  readonly bandwidth: number | null;
  readonly wireKey: string;
}

export interface FlattenedRootInstance {
  readonly instIdx: number;
  readonly instId: number;
  readonly name: string | null;
  readonly graphName: string;
  readonly firstFlatIdx: number;
  readonly nodeCount: number;
  readonly defPath: readonly string[];
}

export interface FlattenedGraph {
  readonly nodes: readonly FlattenedNode[];
  readonly edges: readonly FlattenedEdge[];
  readonly rootInstances: readonly FlattenedRootInstance[];
  readonly inferredMeasures: readonly (string | null)[];
}

interface LexicalScopeFrame {
  readonly defPath: readonly string[];
  readonly subgraphs: Readonly<Record<string, V1SubgraphDoc>>;
}

interface RawFlatNode {
  readonly rootInstanceId: number;
  readonly defPath: readonly string[];
  readonly defKey: string;
  readonly localNodeIdx: number;
  readonly node: V1NodeDoc;
  readonly displayPath: string;
  readonly ancestorInstKeys: readonly string[];
}

interface RawFlatEdge {
  readonly fromOffset: number;
  readonly toOffset: number;
  readonly exit: V1ExitKind;
  readonly weight: number;
  readonly bandwidth: number | null;
  readonly wireKey: string;
}

interface InstSlice {
  readonly firstOffset: number;
  readonly nodeCount: number;
  readonly directNodeNames: readonly (string | null)[];
  readonly defPath: readonly string[];
}

function nodeLabel(node: V1NodeDoc | undefined, idx: number): string {
  return isPlainObject(node) && typeof node.name === 'string' && node.name ? node.name : `#${idx + 1}`;
}

function normalizeExitKind(exit: unknown, hasConcept: boolean): V1ExitKind {
  if (exit === 'none' || exit === 'flow' || exit === 'match' || exit === 'rest') {
    return exit;
  }
  return hasConcept ? 'rest' : 'none';
}

function resolveDirectNodeRef(nodes: readonly V1NodeDoc[], ref: V1LocalRef): number {
  if (!nodes.length) return -1;
  if (typeof ref === 'number') {
    const idx = Math.trunc(ref) - 1;
    return idx >= 0 && idx < nodes.length ? idx : -1;
  }
  if (typeof ref === 'string') {
    return nodes.findIndex((n) => isPlainObject(n) && n.name === ref);
  }
  return -1;
}

function resolveInstanceRef(
  instances: readonly { graph: string; name?: string }[],
  ref: V1LocalRef,
): number {
  if (!instances.length) return -1;
  if (typeof ref === 'number') {
    const idx = Math.trunc(ref) - 1;
    return idx >= 0 && idx < instances.length ? idx : -1;
  }
  if (typeof ref === 'string') {
    return instances.findIndex((inst) => isPlainObject(inst) && inst.name === ref);
  }
  return -1;
}

function resolveEndpointOffset(
  directNodes: readonly V1NodeDoc[],
  instances: readonly { graph: string; name?: string }[],
  instSlices: readonly InstSlice[],
  ep: V1EndpointDoc | undefined,
): number {
  if (ep === null || ep === undefined) return -1;
  if (typeof ep === 'number' || typeof ep === 'string') {
    return resolveDirectNodeRef(directNodes, ep);
  }
  if (isPlainObject(ep)) {
    const ii = resolveInstanceRef(instances, ep.instance as V1LocalRef);
    if (ii < 0) return -1;
    const slice = instSlices[ii];
    if (!slice || slice.nodeCount <= 0) return -1;
    if (typeof ep.node === 'number') {
      const ci = Math.trunc(ep.node) - 1;
      return ci >= 0 && ci < slice.nodeCount ? slice.firstOffset + ci : -1;
    }
    if (typeof ep.node === 'string') {
      const ci = slice.directNodeNames.findIndex((nm) => nm === ep.node);
      return ci >= 0 && ci < slice.nodeCount ? slice.firstOffset + ci : -1;
    }
  }
  return -1;
}

function flattenScopeAux(
  scope: V1SubgraphDoc,
  defPath: readonly string[],
  instPath: readonly string[],
  rootInstanceId: number,
  ancestorInstKeys: readonly string[],
  enclosingScopes: readonly LexicalScopeFrame[],
  visiting: Set<string>,
  depth: number,
  isLocalRoot = false,
): { nodes: RawFlatNode[]; edges: RawFlatEdge[]; rootInstances: FlattenedRootInstance[] } {
  const nodes: RawFlatNode[] = [];
  const edges: RawFlatEdge[] = [];
  const rootInstances: FlattenedRootInstance[] = [];

  if (!isPlainObject(scope) || depth > MAX_SUBGRAPH_DEPTH) {
    return { nodes, edges, rootInstances };
  }

  const isRoot = isLocalRoot || (defPath.length === 0 && instPath.length === 0);
  const curScopes: readonly LexicalScopeFrame[] = [
    {
      defPath,
      subgraphs: isPlainObject(scope.subgraphs)
        ? (scope.subgraphs as Readonly<Record<string, V1SubgraphDoc>>)
        : makeDict<V1SubgraphDoc>(),
    },
    ...enclosingScopes,
  ];

  // 1. Direct local `nodes[0..L-1]` come first (`1..L` in Core).
  const directNodes = Array.isArray(scope.nodes) ? scope.nodes : [];
  for (let i = 0; i < directNodes.length; i++) {
    const rawNode = directNodes[i];
    const n: V1NodeDoc = isPlainObject(rawNode) ? (rawNode as V1NodeDoc) : {};
    const label = nodeLabel(n, i);
    nodes.push({
      rootInstanceId,
      defPath,
      defKey: makeNodeDefKey(defPath, i),
      localNodeIdx: i,
      node: n,
      displayPath: instPath.length === 0 ? label : `${formatDefPathDisplay(instPath)}:${label}`,
      ancestorInstKeys,
    });
  }

  // 2. Child `instances[0..K-1]` follow in declaration order (`L+1..` in Core).
  const instances = Array.isArray(scope.instances) ? scope.instances : [];
  const instSlices: InstSlice[] = [];

  for (let instIdx = 0; instIdx < instances.length; instIdx++) {
    const rawInst = instances[instIdx];
    const inst = isPlainObject(rawInst)
      ? (rawInst as { graph?: unknown; name?: unknown })
      : null;
    const firstOffset = nodes.length;

    if (!inst || typeof inst.graph !== 'string' || !inst.graph) {
      instSlices.push({ firstOffset, nodeCount: 0, directNodeNames: [], defPath: [] });
      if (isRoot) {
        rootInstances.push({
          instIdx,
          instId: instIdx + 1,
          name: typeof inst?.name === 'string' ? inst.name : null,
          graphName: typeof inst?.graph === 'string' ? inst.graph : '',
          firstFlatIdx: firstOffset,
          nodeCount: 0,
          defPath: [],
        });
      }
      continue;
    }

    let foundScopeIdx = -1;
    let targetSub: V1SubgraphDoc | undefined;
    for (let s = 0; s < curScopes.length; s++) {
      const subs = curScopes[s]!.subgraphs;
      if (isPlainObject(subs) && hasOwn(subs, inst.graph)) {
        const cand = getOwn(subs, inst.graph);
        if (isPlainObject(cand)) {
          foundScopeIdx = s;
          targetSub = cand as V1SubgraphDoc;
          break;
        }
      }
    }

    if (foundScopeIdx < 0 || !targetSub) {
      instSlices.push({ firstOffset, nodeCount: 0, directNodeNames: [], defPath: [] });
      if (isRoot) {
        rootInstances.push({
          instIdx,
          instId: instIdx + 1,
          name: typeof inst.name === 'string' ? inst.name : null,
          graphName: inst.graph,
          firstFlatIdx: firstOffset,
          nodeCount: 0,
          defPath: [],
        });
      }
      continue;
    }

    const ownerFrame = curScopes[foundScopeIdx]!;
    const childDefPath = [...ownerFrame.defPath, inst.graph];
    const visitKey = JSON.stringify(childDefPath);

    if (visiting.has(visitKey) || depth >= MAX_SUBGRAPH_DEPTH) {
      instSlices.push({ firstOffset, nodeCount: 0, directNodeNames: [], defPath: childDefPath });
      if (isRoot) {
        rootInstances.push({
          instIdx,
          instId: instIdx + 1,
          name: typeof inst.name === 'string' ? inst.name : null,
          graphName: inst.graph,
          firstFlatIdx: firstOffset,
          nodeCount: 0,
          defPath: childDefPath,
        });
      }
      continue;
    }

    const instName = typeof inst.name === 'string' && inst.name ? inst.name : null;
    const instLabel = instName || (instances.length > 1 ? `I${instIdx + 1}` : inst.graph);
    const childInstPath = [...instPath, instLabel];
    const childRootInstId = isRoot ? instIdx + 1 : rootInstanceId;
    const childAncestors = [...ancestorInstKeys, makeInstCardKey(defPath, instIdx)];

    visiting.add(visitKey);
    const childFlat = flattenScopeAux(
      targetSub,
      childDefPath,
      childInstPath,
      childRootInstId,
      childAncestors,
      curScopes.slice(foundScopeIdx),
      visiting,
      depth + 1,
      false,
    );
    visiting.delete(visitKey);

    for (const cn of childFlat.nodes) {
      nodes.push(cn);
    }
    for (const ce of childFlat.edges) {
      edges.push({
        fromOffset: firstOffset + ce.fromOffset,
        toOffset: firstOffset + ce.toOffset,
        exit: ce.exit,
        weight: ce.weight,
        bandwidth: ce.bandwidth,
        wireKey: ce.wireKey,
      });
    }

    const directChildNames = (Array.isArray(targetSub.nodes) ? targetSub.nodes : []).map((n) =>
      isPlainObject(n) && typeof n.name === 'string' && n.name ? n.name : null,
    );
    instSlices.push({
      firstOffset,
      nodeCount: childFlat.nodes.length,
      directNodeNames: directChildNames,
      defPath: childDefPath,
    });

    if (isRoot) {
      rootInstances.push({
        instIdx,
        instId: instIdx + 1,
        name: instName,
        graphName: inst.graph,
        firstFlatIdx: firstOffset,
        nodeCount: childFlat.nodes.length,
        defPath: childDefPath,
      });
    }
  }

  // 3. Channels in this scope resolve symmetric `localRef` and `{ instance, node }` endpoints.
  const channels = Array.isArray(scope.channels) ? scope.channels : [];
  for (let chIdx = 0; chIdx < channels.length; chIdx++) {
    const ch = channels[chIdx];
    if (!isPlainObject(ch)) continue;
    const u = resolveEndpointOffset(directNodes, instances, instSlices, ch.from as V1EndpointDoc | undefined);
    const v = resolveEndpointOffset(directNodes, instances, instSlices, ch.to as V1EndpointDoc | undefined);
    if (u < 0 || v < 0 || u >= nodes.length || v >= nodes.length) continue;
    const srcNode = nodes[u]?.node;
    const srcHasConcept = isPlainObject(srcNode) && typeof srcNode.concept === 'string' && Boolean(srcNode.concept);
    edges.push({
      fromOffset: u,
      toOffset: v,
      exit: normalizeExitKind(ch.exit, srcHasConcept),
      weight: typeof ch.weight === 'number' && Number.isFinite(ch.weight) ? ch.weight : 1,
      bandwidth:
        typeof ch.bandwidth === 'number' && Number.isFinite(ch.bandwidth) && ch.bandwidth > 0
          ? ch.bandwidth
          : null,
      wireKey: makeWireKey(defPath, chIdx),
    });
  }

  return { nodes, edges, rootInstances };
}

function uniqueAllowedMeasureOfConcept(
  bundle: CompiledLexicon | undefined,
  conceptName: string,
): string | null {
  if (!bundle || typeof conceptName !== 'string' || !conceptName) return null;
  try {
    const lex = bundle.lexicon;
    const cid = lex.findConcept(conceptName);
    if (!cid) return null;
    const count = lex.getConceptCount();
    for (let i = 0; i < count; i++) {
      const info = lex.getConceptAt(i);
      if (info.id === cid) {
        if (info.allowedMeasures.length === 1) {
          return bundle.measureNames.get(info.allowedMeasures[0]!) ?? null;
        }
        return null;
      }
    }
    return null;
  } catch {
    return null;
  }
}

function buildFlattenedFromRaw(
  raw: { nodes: RawFlatNode[]; edges: RawFlatEdge[]; rootInstances: FlattenedRootInstance[] },
  bundle?: CompiledLexicon,
): FlattenedGraph {
  const nodes: FlattenedNode[] = raw.nodes.map((n, idx) => ({
    ...n,
    flatIdx: idx,
    flatId: idx + 1,
  }));
  const edges: FlattenedEdge[] = raw.edges.map((e) => ({
    fromFlatIdx: e.fromOffset,
    toFlatIdx: e.toOffset,
    exit: e.exit,
    weight: e.weight,
    bandwidth: e.bandwidth,
    wireKey: e.wireKey,
  }));

  // Initial measure resolution: explicit measure or unique concept allowedMeasure.
  const inferredMeasures: Array<string | null> = nodes.map((fn) => {
    const n = fn.node;
    if (!isPlainObject(n)) return null;
    if (typeof n.measure === 'string' && n.measure) return n.measure;
    if (typeof n.concept === 'string' && n.concept) {
      return uniqueAllowedMeasureOfConcept(bundle, n.concept);
    }
    return null;
  });

  // Forward measure propagation along flattened channels for conceptless routers with `measure: null`.
  const maxIter = Math.min(Math.max(4, nodes.length + 2), 128);
  let changed = true;
  for (let iter = 0; iter < maxIter && changed; iter++) {
    changed = false;
    for (const e of edges) {
      const srcM = inferredMeasures[e.fromFlatIdx];
      if (srcM && !inferredMeasures[e.toFlatIdx]) {
        inferredMeasures[e.toFlatIdx] = srcM;
        changed = true;
      }
    }
  }

  return {
    nodes,
    edges,
    rootInstances: raw.rootInstances,
    inferredMeasures,
  };
}

/**
 * Recursively flattens a unified `ogmr-graph/1.0.0` document following Core's exact
 * lexical-scope resolution and node ordering (`nodes[0..L-1]` -> `1..L`, then
 * `instances[0..K-1]` -> `L+1..`), propagating inferred measures across all edges.
 */
export function flattenGraphDoc(
  doc: V1GraphDoc,
  bundle?: CompiledLexicon,
): FlattenedGraph {
  const raw = flattenScopeAux(doc, [], [], 0, [], [], new Set(), 0, true);
  return buildFlattenedFromRaw(raw, bundle);
}

function isPrefixDefPath(prefix: readonly string[], full: readonly string[]): boolean {
  if (prefix.length > full.length) return false;
  for (let i = 0; i < prefix.length; i++) {
    if (prefix[i] !== full[i]) return false;
  }
  return true;
}

function getScopeChainAtPath(
  doc: V1GraphDoc,
  path: readonly string[],
): Array<{ defPath: readonly string[]; scope: V1SubgraphDoc }> | null {
  if (!isPlainObject(doc)) return null;
  const chain: Array<{ defPath: readonly string[]; scope: V1SubgraphDoc }> = [
    { defPath: [], scope: doc },
  ];
  let cur: V1SubgraphDoc = doc;
  const walked: string[] = [];
  for (const seg of path) {
    const subs = cur.subgraphs;
    if (!isPlainObject(subs) || !hasOwn(subs, seg)) return null;
    const next = getOwn(subs, seg);
    if (!isPlainObject(next)) return null;
    walked.push(seg);
    cur = next as V1SubgraphDoc;
    chain.push({ defPath: [...walked], scope: cur });
  }
  return chain;
}

function resolveLexicalTargetInDoc(
  doc: V1GraphDoc,
  fromPath: readonly string[],
  graphName: string,
): readonly string[] | null {
  const chain = getScopeChainAtPath(doc, fromPath);
  if (!chain) return null;
  for (let i = chain.length - 1; i >= 0; i--) {
    const subs = chain[i]!.scope.subgraphs;
    if (isPlainObject(subs) && hasOwn(subs, graphName)) {
      return [...chain[i]!.defPath, graphName];
    }
  }
  return null;
}

function flattenSubgraphLocal(
  doc: V1GraphDoc,
  subPath: readonly string[],
  bundle?: CompiledLexicon,
): FlattenedGraph | null {
  const chain = getScopeChainAtPath(doc, subPath);
  if (!chain || chain.length === 0) return null;
  const target = chain[chain.length - 1]!.scope;
  const enclosing: LexicalScopeFrame[] = [];
  for (let i = chain.length - 2; i >= 0; i--) {
    const subs = chain[i]!.scope.subgraphs;
    enclosing.push({
      defPath: chain[i]!.defPath,
      subgraphs: isPlainObject(subs)
        ? (subs as Readonly<Record<string, V1SubgraphDoc>>)
        : makeDict<V1SubgraphDoc>(),
    });
  }
  const raw = flattenScopeAux(target, subPath, subPath, 0, [], enclosing, new Set(), 0, true);
  return buildFlattenedFromRaw(raw, bundle);
}

function resolveValidationErrorTarget(
  flattened: FlattenedGraph,
  err: ValidationError,
  basePath: readonly string[] = [],
): { targetKey: string | null; targetPath: string | null; targetAncestors: string[] } {
  if (!err.nodeId || err.nodeId <= 0) {
    return {
      targetKey: null,
      targetPath: basePath.length > 0 ? formatDefPathDisplay(basePath) : null,
      targetAncestors: [],
    };
  }

  // Primary: unified 1-based `nodeId` matching Core's flattened graph (`instanceId === 0` strictly
  // for direct local nodes, `instanceId > 0` strictly for child-instance-owned nodes).
  const unified = flattened.nodes[err.nodeId - 1];
  if (unified && unified.rootInstanceId === err.instanceId) {
    return {
      targetKey: unified.defKey,
      targetPath:
        basePath.length === 0 && unified.rootInstanceId === 0
          ? `root:${unified.displayPath}`
          : unified.displayPath,
      targetAncestors: [...unified.ancestorInstKeys],
    };
  }

  // Fallback for local 1-based `nodeId` within `instanceId` if reported before full Core flattening.
  if (err.instanceId > 0) {
    const ri = flattened.rootInstances[err.instanceId - 1];
    if (ri && err.nodeId <= ri.nodeCount) {
      const localTarget = flattened.nodes[ri.firstFlatIdx + err.nodeId - 1];
      if (localTarget) {
        return {
          targetKey: localTarget.defKey,
          targetPath: localTarget.displayPath,
          targetAncestors: [...localTarget.ancestorInstKeys],
        };
      }
    }
  }

  return {
    targetKey: null,
    targetPath: basePath.length > 0 ? formatDefPathDisplay(basePath) : null,
    targetAncestors: [],
  };
}

interface SubgraphProbeFailure {
  readonly kind: 'failed' | 'ambiguous';
  readonly subPath: readonly string[];
  readonly jsonErrorCode: number;
  readonly validationError?: ValidationError;
}

interface NativeProbeOutcome {
  readonly ok: boolean;
  readonly jsonErrorCode: number;
  readonly validationError?: ValidationError;
}

function runNativeProbeDoc(
  bundle: CompiledLexicon,
  probeDoc: Record<string, unknown>,
): NativeProbeOutcome {
  const gbTest = new GraphBuilder(bundle.lexicon);
  try {
    gbTest.loadJson(JSON.stringify(probeDoc));
    const compiled = gbTest.build();
    compiled.release();
    return { ok: true, jsonErrorCode: JsonErrorCode.NONE };
  } catch (subErr) {
    if (subErr instanceof OgmrError) {
      const subJsonCode = subErr.jsonError?.code ?? JsonErrorCode.NONE;
      const subLast = safeGetLastError(gbTest);
      const subValErr =
        subErr.validationError && subErr.validationError.code !== ValidationErrorCode.NONE
          ? subErr.validationError
          : subLast && subLast.code !== ValidationErrorCode.NONE
            ? subLast
            : undefined;
      return subValErr
        ? { ok: false, jsonErrorCode: subJsonCode, validationError: subValErr }
        : { ok: false, jsonErrorCode: subJsonCode };
    }
    return { ok: false, jsonErrorCode: JsonErrorCode.NONE };
  } finally {
    gbTest.release();
  }
}

export interface RawSubgraphOrderNode {
  readonly subgraphKeys: readonly string[];
  readonly children: Readonly<Record<string, RawSubgraphOrderNode>>;
}

const MAX_RAW_JSON_DEPTH = 512;

/**
 * Lightweight strict RFC-8259 raw JSON object key-order extractor returning the exact
 * source declaration order of `subgraphs` maps at every depth (matching native `yyjson`
 * rather than JS `Object.keys`'s integer-index-first ordering).
 */
export function extractRawSubgraphKeyOrders(rawJsonText: string): RawSubgraphOrderNode | null {
  if (typeof rawJsonText !== 'string' || rawJsonText.length === 0) return null;
  const len = rawJsonText.length;
  let i = 0;

  const skipWs = (): void => {
    while (i < len) {
      const c = rawJsonText.charCodeAt(i);
      if (c === 32 || c === 9 || c === 10 || c === 13) i++;
      else break;
    }
  };

  const readString = (): string | null => {
    if (i >= len || rawJsonText.charCodeAt(i) !== 34) return null;
    const start = i;
    i++;
    while (i < len) {
      const c = rawJsonText.charCodeAt(i);
      if (c < 0x20) return null;
      if (c === 92) {
        if (i + 1 >= len) return null;
        i += 2;
      } else if (c === 34) {
        i++;
        try {
          return JSON.parse(rawJsonText.slice(start, i)) as string;
        } catch {
          return null;
        }
      } else {
        i++;
      }
    }
    return null;
  };

  const skipNumber = (): boolean => {
    if (i < len && rawJsonText.charCodeAt(i) === 45) i++; // '-'
    if (i >= len) return false;
    const first = rawJsonText.charCodeAt(i);
    if (first === 48) {
      i++;
    } else if (first >= 49 && first <= 57) {
      i++;
      while (i < len) {
        const c = rawJsonText.charCodeAt(i);
        if (c >= 48 && c <= 57) i++;
        else break;
      }
    } else {
      return false;
    }
    if (i < len && rawJsonText.charCodeAt(i) === 46) {
      // '.'
      i++;
      const fracStart = i;
      while (i < len) {
        const c = rawJsonText.charCodeAt(i);
        if (c >= 48 && c <= 57) i++;
        else break;
      }
      if (i === fracStart) return false;
    }
    if (i < len) {
      const e = rawJsonText.charCodeAt(i);
      if (e === 101 || e === 69) {
        // 'e' | 'E'
        i++;
        if (i < len) {
          const s = rawJsonText.charCodeAt(i);
          if (s === 43 || s === 45) i++; // '+' | '-'
        }
        const expStart = i;
        while (i < len) {
          const c = rawJsonText.charCodeAt(i);
          if (c >= 48 && c <= 57) i++;
          else break;
        }
        if (i === expStart) return false;
      }
    }
    return true;
  };

  const skipValue = (depth: number): boolean => {
    if (depth > MAX_RAW_JSON_DEPTH) return false;
    skipWs();
    if (i >= len) return false;
    const c = rawJsonText.charCodeAt(i);
    if (c === 34) {
      return readString() !== null;
    }
    if (c === 123) {
      // '{'
      i++;
      skipWs();
      if (i < len && rawJsonText.charCodeAt(i) === 125) {
        i++;
        return true;
      }
      while (i < len) {
        if (readString() === null) return false;
        skipWs();
        if (i >= len || rawJsonText.charCodeAt(i) !== 58) return false;
        i++;
        if (!skipValue(depth + 1)) return false;
        skipWs();
        if (i < len && rawJsonText.charCodeAt(i) === 44) {
          i++;
          skipWs();
          continue;
        }
        if (i < len && rawJsonText.charCodeAt(i) === 125) {
          i++;
          return true;
        }
        return false;
      }
      return false;
    }
    if (c === 91) {
      // '['
      i++;
      skipWs();
      if (i < len && rawJsonText.charCodeAt(i) === 93) {
        i++;
        return true;
      }
      while (i < len) {
        if (!skipValue(depth + 1)) return false;
        skipWs();
        if (i < len && rawJsonText.charCodeAt(i) === 44) {
          i++;
          skipWs();
          continue;
        }
        if (i < len && rawJsonText.charCodeAt(i) === 93) {
          i++;
          return true;
        }
        return false;
      }
      return false;
    }
    if (c === 116) {
      if (rawJsonText.startsWith('true', i)) {
        i += 4;
        return true;
      }
      return false;
    }
    if (c === 102) {
      if (rawJsonText.startsWith('false', i)) {
        i += 5;
        return true;
      }
      return false;
    }
    if (c === 110) {
      if (rawJsonText.startsWith('null', i)) {
        i += 4;
        return true;
      }
      return false;
    }
    if (c === 45 || (c >= 48 && c <= 57)) {
      return skipNumber();
    }
    return false;
  };

  const parseSubgraphsMap = (depth: number): RawSubgraphOrderNode | null => {
    skipWs();
    if (i >= len || rawJsonText.charCodeAt(i) !== 123) return null;
    i++;
    skipWs();
    const subgraphKeys: string[] = [];
    const seen = new Set<string>();
    const children = makeDict<RawSubgraphOrderNode>();
    if (i < len && rawJsonText.charCodeAt(i) === 125) {
      i++;
      return { subgraphKeys, children };
    }
    while (i < len) {
      const subKey = readString();
      if (subKey === null) return null;
      skipWs();
      if (i >= len || rawJsonText.charCodeAt(i) !== 58) return null;
      i++;
      skipWs();
      if (!seen.has(subKey)) {
        seen.add(subKey);
        subgraphKeys.push(subKey);
      }
      if (i < len && rawJsonText.charCodeAt(i) === 123 && depth <= MAX_SUBGRAPH_DEPTH + 4) {
        const child = parseGraphObject(depth + 1);
        if (!child) return null;
        setOwn(children, subKey, child);
      } else if (!skipValue(depth + 1)) {
        return null;
      }
      skipWs();
      if (i < len && rawJsonText.charCodeAt(i) === 44) {
        i++;
        skipWs();
        continue;
      }
      if (i < len && rawJsonText.charCodeAt(i) === 125) {
        i++;
        return { subgraphKeys, children };
      }
      return null;
    }
    return null;
  };

  const parseGraphObject = (depth: number): RawSubgraphOrderNode | null => {
    if (depth > MAX_RAW_JSON_DEPTH) return null;
    skipWs();
    if (i >= len || rawJsonText.charCodeAt(i) !== 123) return null;
    i++;
    skipWs();
    let subgraphKeys: readonly string[] = [];
    let children: Readonly<Record<string, RawSubgraphOrderNode>> = makeDict<RawSubgraphOrderNode>();
    if (i < len && rawJsonText.charCodeAt(i) === 125) {
      i++;
      return { subgraphKeys, children };
    }
    while (i < len) {
      const key = readString();
      if (key === null) return null;
      skipWs();
      if (i >= len || rawJsonText.charCodeAt(i) !== 58) return null;
      i++;
      skipWs();
      if (key === 'subgraphs' && i < len && rawJsonText.charCodeAt(i) === 123) {
        const parsedSubs = parseSubgraphsMap(depth);
        if (!parsedSubs) return null;
        subgraphKeys = parsedSubs.subgraphKeys;
        children = parsedSubs.children;
      } else if (!skipValue(depth + 1)) {
        return null;
      }
      skipWs();
      if (i < len && rawJsonText.charCodeAt(i) === 44) {
        i++;
        skipWs();
        continue;
      }
      if (i < len && rawJsonText.charCodeAt(i) === 125) {
        i++;
        return { subgraphKeys, children };
      }
      return null;
    }
    return null;
  };

  const root = parseGraphObject(0);
  if (!root) return null;
  skipWs();
  if (i !== len) return null;
  return root;
}

function getSubgraphKeysInDeclarationOrder(
  subgraphs: Record<string, unknown>,
  subPath: readonly string[],
  rawOrderTree: RawSubgraphOrderNode | null,
): string[] {
  const jsKeys = Object.keys(subgraphs);
  if (!rawOrderTree) return jsKeys;
  let node: RawSubgraphOrderNode | undefined = rawOrderTree;
  for (const seg of subPath) {
    node = node ? getOwn(node.children, seg) : undefined;
    if (!node) return jsKeys;
  }
  const ordered: string[] = [];
  const seen = new Set<string>();
  for (const k of node.subgraphKeys) {
    if (hasOwn(subgraphs, k) && !seen.has(k)) {
      seen.add(k);
      ordered.push(k);
    }
  }
  for (const k of jsKeys) {
    if (!seen.has(k)) {
      seen.add(k);
      ordered.push(k);
    }
  }
  return ordered;
}

function sameValidationScalar(a: number, b: number): boolean {
  if (Object.is(a, b)) return true;
  if (Number.isNaN(a) && Number.isNaN(b)) return true;
  return a === b;
}

function probeMatchesRootSignature(
  outcome: NativeProbeOutcome,
  rootValErr: ValidationError,
  expectedJsonCode: number | null,
): boolean {
  if (outcome.ok) return false;
  const pv = outcome.validationError;
  if (!pv || pv.code !== rootValErr.code) return false;
  if (expectedJsonCode !== null && expectedJsonCode !== JsonErrorCode.NONE) {
    if (outcome.jsonErrorCode !== expectedJsonCode) return false;
  }
  if (pv.exitKind !== rootValErr.exitKind) return false;
  if (pv.measureId !== rootValErr.measureId) return false;
  if (pv.toMeasureId !== rootValErr.toMeasureId) return false;
  if (pv.conceptId !== rootValErr.conceptId) return false;
  if (
    rootValErr.code === ValidationErrorCode.INVALID_PARAM_COUNT ||
    rootValErr.code === ValidationErrorCode.EXIT_WEIGHT_OVERFLOW ||
    rootValErr.code === ValidationErrorCode.ZERO_LATENCY_CYCLE
  ) {
    if (!sameValidationScalar(pv.value, rootValErr.value)) return false;
  }
  return true;
}

function collectDirectExternalDeps(
  doc: V1GraphDoc,
  subPath: readonly string[],
  scope: V1SubgraphDoc,
): { deps: Array<readonly string[]>; hasCycle: boolean } {
  const deps: Array<readonly string[]> = [];
  const seen = new Set<string>();
  let hasCycle = false;

  const walk = (sc: V1SubgraphDoc, scPath: readonly string[], depth: number): void => {
    if (!isPlainObject(sc) || depth > MAX_SUBGRAPH_DEPTH) return;
    if (Array.isArray(sc.instances)) {
      for (const inst of sc.instances) {
        if (!isPlainObject(inst) || typeof inst.graph !== 'string' || !inst.graph) continue;
        const targetPath = resolveLexicalTargetInDoc(doc, scPath, inst.graph);
        if (!targetPath) continue;
        if (isPrefixDefPath(subPath, targetPath)) {
          if (targetPath.length === subPath.length) {
            hasCycle = true;
          }
          continue;
        }
        if (isPrefixDefPath(targetPath, subPath)) {
          hasCycle = true;
          continue;
        }
        const k = JSON.stringify(targetPath);
        if (!seen.has(k)) {
          seen.add(k);
          deps.push(targetPath);
        }
      }
    }
    if (isPlainObject(sc.subgraphs)) {
      for (const ck of Object.keys(sc.subgraphs)) {
        const child = getOwn(sc.subgraphs, ck);
        if (isPlainObject(child)) {
          walk(child as V1SubgraphDoc, [...scPath, ck], depth + 1);
        }
      }
    }
  };

  walk(scope, subPath, 0);
  return { deps, hasCycle };
}

function collectTransitiveExternalDeps(
  doc: V1GraphDoc,
  subPath: readonly string[],
  scope: V1SubgraphDoc,
): { deps: Array<readonly string[]>; hasCycle: boolean } {
  const allDeps: Array<readonly string[]> = [];
  const seen = new Set<string>();
  const queue: Array<{ path: readonly string[]; sc: V1SubgraphDoc }> = [{ path: subPath, sc: scope }];
  let hasCycle = false;

  while (queue.length > 0) {
    const cur = queue.shift()!;
    const { deps, hasCycle: cyc } = collectDirectExternalDeps(doc, cur.path, cur.sc);
    if (cyc) hasCycle = true;
    for (const depPath of deps) {
      if (isPrefixDefPath(depPath, subPath)) {
        hasCycle = true;
        continue;
      }
      const k = JSON.stringify(depPath);
      if (seen.has(k)) continue;
      seen.add(k);
      allDeps.push(depPath);
      const depChain = getScopeChainAtPath(doc, depPath);
      if (depChain && depChain.length > 0) {
        queue.push({ path: depPath, sc: depChain[depChain.length - 1]!.scope });
      }
    }
  }

  return { deps: allDeps, hasCycle };
}

function collectDeclaredSubgraphNames(scope: V1SubgraphDoc, out: Set<string>, depth = 0): void {
  if (!isPlainObject(scope) || depth > MAX_SUBGRAPH_DEPTH) return;
  if (isPlainObject(scope.subgraphs)) {
    for (const k of Object.keys(scope.subgraphs)) {
      out.add(k);
      const child = getOwn(scope.subgraphs, k);
      if (isPlainObject(child)) {
        collectDeclaredSubgraphNames(child as V1SubgraphDoc, out, depth + 1);
      }
    }
  }
}

function cloneProbeValue(v: unknown): unknown {
  if (Array.isArray(v)) {
    return v.map((item) => cloneProbeValue(item));
  }
  if (isPlainObject(v)) {
    const out = makeDict<unknown>();
    for (const k of Object.keys(v)) {
      setOwn(out, k, cloneProbeValue(getOwn(v, k)));
    }
    return out;
  }
  return v;
}

function cloneScopeForRootProbe(
  doc: V1GraphDoc,
  scope: V1SubgraphDoc,
  origPath: readonly string[],
  depKeyByPathJson: ReadonlyMap<string, string>,
  isRootProbeScope: boolean,
  depth = 0,
): Record<string, unknown> {
  const out = makeDict<unknown>();
  if (!isPlainObject(scope) || depth > MAX_SUBGRAPH_DEPTH) return out;
  const raw = scope as unknown as Record<string, unknown>;

  for (const k of Object.keys(raw)) {
    if (!isRootProbeScope && (k === 'format' || k === 'lexicon')) continue;
    if (k === 'subgraphs') {
      const rawSubs = getOwn(raw, 'subgraphs');
      if (isPlainObject(rawSubs)) {
        const subsOut = makeDict<unknown>();
        for (const ck of Object.keys(rawSubs)) {
          const child = getOwn(rawSubs, ck);
          setOwn(
            subsOut,
            ck,
            isPlainObject(child)
              ? cloneScopeForRootProbe(
                  doc,
                  child as V1SubgraphDoc,
                  [...origPath, ck],
                  depKeyByPathJson,
                  false,
                  depth + 1,
                )
              : cloneProbeValue(child),
          );
        }
        setOwn(out, 'subgraphs', subsOut);
      } else {
        setOwn(out, 'subgraphs', cloneProbeValue(rawSubs));
      }
      continue;
    }
    if (k === 'instances') {
      const rawInsts = getOwn(raw, 'instances');
      if (Array.isArray(rawInsts)) {
        const instsOut = rawInsts.map((inst) => {
          if (!isPlainObject(inst)) return cloneProbeValue(inst);
          const clonedInst = cloneProbeValue(inst) as Record<string, unknown>;
          if (typeof inst.graph === 'string' && inst.graph.length > 0) {
            const targetPath = resolveLexicalTargetInDoc(doc, origPath, inst.graph);
            if (targetPath) {
              const mapped = depKeyByPathJson.get(JSON.stringify(targetPath));
              if (mapped !== undefined) {
                setOwn(clonedInst, 'graph', mapped);
              }
            }
          }
          return clonedInst;
        });
        setOwn(out, 'instances', instsOut);
      } else {
        setOwn(out, 'instances', cloneProbeValue(rawInsts));
      }
      continue;
    }
    setOwn(out, k, cloneProbeValue(getOwn(raw, k)));
  }

  return out;
}

/**
 * Builds a standalone root-level (`depth == 0`) probe document placing `scope` itself at
 * the document root so native `json.cpp` preserves `scope`'s exact local `(instanceId, nodeId)`
 * coordinates instead of zeroing them at `depth > 0`, while hoisting only the enclosing lexical
 * dependencies referenced by `scope` into top-level `subgraphs` without shadowing or collisions.
 */
function buildStandaloneSubgraphDoc(
  doc: V1GraphDoc,
  subPath: readonly string[],
  scope: V1SubgraphDoc,
  depPaths: readonly (readonly string[])[],
): Record<string, unknown> {
  if (depPaths.length === 0) {
    const out = cloneProbeValue(scope) as Record<string, unknown>;
    if (!hasOwn(out, 'format') || getOwn(out, 'format') === undefined) {
      setOwn(out, 'format', 'ogmr-graph/1.0.0');
    }
    return out;
  }

  const usedTopKeys = new Set<string>();
  const allInnerSubNames = new Set<string>();
  if (isPlainObject(scope.subgraphs)) {
    for (const k of Object.keys(scope.subgraphs)) {
      usedTopKeys.add(k);
      const child = getOwn(scope.subgraphs, k);
      if (isPlainObject(child)) {
        collectDeclaredSubgraphNames(child as V1SubgraphDoc, allInnerSubNames, 1);
      }
    }
  }

  const resolvedDeps: Array<{ depPath: readonly string[]; depScope: V1SubgraphDoc }> = [];
  for (const depPath of depPaths) {
    const depChain = getScopeChainAtPath(doc, depPath);
    if (!depChain || depChain.length === 0) continue;
    const depScope = depChain[depChain.length - 1]!.scope;
    resolvedDeps.push({ depPath, depScope });
    collectDeclaredSubgraphNames(depScope, allInnerSubNames, 1);
  }

  const depKeyByPathJson = new Map<string, string>();
  let freshIdx = 0;
  for (const { depPath } of resolvedDeps) {
    const baseName = depPath[depPath.length - 1] ?? '';
    let hoistKey: string;
    if (baseName.length > 0 && !usedTopKeys.has(baseName) && !allInnerSubNames.has(baseName)) {
      hoistKey = baseName;
    } else {
      while (
        usedTopKeys.has(`__ogmr_dep_${freshIdx}`) ||
        allInnerSubNames.has(`__ogmr_dep_${freshIdx}`)
      ) {
        freshIdx++;
      }
      hoistKey = `__ogmr_dep_${freshIdx++}`;
    }
    usedTopKeys.add(hoistKey);
    depKeyByPathJson.set(JSON.stringify(depPath), hoistKey);
  }

  const rootDoc = cloneScopeForRootProbe(doc, scope, subPath, depKeyByPathJson, true, 0);
  if (!hasOwn(rootDoc, 'format') || getOwn(rootDoc, 'format') === undefined) {
    setOwn(rootDoc, 'format', 'ogmr-graph/1.0.0');
  }

  const existingSubs = getOwn(rootDoc, 'subgraphs');
  const mergedSubs: Record<string, unknown> = isPlainObject(existingSubs)
    ? existingSubs
    : makeDict<unknown>();

  for (const { depPath, depScope } of resolvedDeps) {
    const hoistKey = depKeyByPathJson.get(JSON.stringify(depPath));
    if (!hoistKey) continue;
    setOwn(
      mergedSubs,
      hoistKey,
      cloneScopeForRootProbe(doc, depScope, depPath, depKeyByPathJson, false, 1),
    );
  }
  setOwn(rootDoc, 'subgraphs', mergedSubs);
  return rootDoc;
}

function findEnclosingRootAncestorsForDefPath(
  doc: V1GraphDoc,
  targetDefPath: readonly string[],
): string[] {
  const flat = flattenGraphDoc(doc);
  for (const fn of flat.nodes) {
    if (
      fn.defPath.length === targetDefPath.length &&
      isPrefixDefPath(targetDefPath, fn.defPath) &&
      fn.ancestorInstKeys.length > 0
    ) {
      return [...fn.ancestorInstKeys];
    }
  }
  return [];
}

function findFailingSubgraphProvenance(
  bundle: CompiledLexicon,
  doc: V1GraphDoc,
  rootValErr: ValidationError,
  expectedJsonCode: number | null,
  rawOrderTree: RawSubgraphOrderNode | null,
): SubgraphProbeFailure | null {
  if (!isPlainObject(doc.subgraphs)) return null;
  const topKeys = getSubgraphKeysInDeclarationOrder(doc.subgraphs, [], rawOrderTree);
  if (topKeys.length === 0) return null;

  const verifiedOk = new Set<string>();
  const checkedMismatch = new Set<string>();
  const activeTesting = new Set<string>();

  const probeSubgraph = (subPath: readonly string[]): SubgraphProbeFailure | null => {
    const key = JSON.stringify(subPath);
    if (verifiedOk.has(key) || checkedMismatch.has(key)) return null;
    if (activeTesting.has(key) || subPath.length > MAX_SUBGRAPH_DEPTH) {
      return null;
    }

    const chain = getScopeChainAtPath(doc, subPath);
    if (!chain || chain.length === 0) return null;
    const scope = chain[chain.length - 1]!.scope;

    activeTesting.add(key);

    // 1. Validate nested inline subgraphs depth-first in exact raw JSON declaration order
    //    (matching Core json.cpp:585-621).
    if (scope.subgraphs !== undefined) {
      if (!isPlainObject(scope.subgraphs)) {
        activeTesting.delete(key);
        checkedMismatch.add(key);
        return null;
      }
      const childKeys = getSubgraphKeysInDeclarationOrder(scope.subgraphs, subPath, rawOrderTree);
      for (const childKey of childKeys) {
        const childPath = [...subPath, childKey];
        const childKeyJson = JSON.stringify(childPath);
        const childFail = probeSubgraph(childPath);
        if (childFail) {
          activeTesting.delete(key);
          return childFail;
        }
        if (!verifiedOk.has(childKeyJson)) {
          activeTesting.delete(key);
          checkedMismatch.add(key);
          return null;
        }
      }
    }

    // 2. Check this subgraph's OWN direct `nodes` FIRST (matching json.cpp:630-837, which stages
    //    direct nodes before resolving `instances` -> sibling `subgraphs`!).
    if (scope.nodes !== undefined) {
      if (!Array.isArray(scope.nodes)) {
        activeTesting.delete(key);
        checkedMismatch.add(key);
        return null;
      }
      if (scope.nodes.length > 0) {
        const directNodesProbe = makeDict<unknown>();
        setOwn(directNodesProbe, 'format', 'ogmr-graph/1.0.0');
        setOwn(directNodesProbe, 'nodes', cloneProbeValue(scope.nodes));
        const directOutcome = runNativeProbeDoc(bundle, directNodesProbe);
        if (!directOutcome.ok) {
          activeTesting.delete(key);
          if (probeMatchesRootSignature(directOutcome, rootValErr, expectedJsonCode)) {
            return directOutcome.validationError
              ? {
                  kind: 'failed',
                  subPath,
                  jsonErrorCode: directOutcome.jsonErrorCode,
                  validationError: directOutcome.validationError,
                }
              : { kind: 'failed', subPath, jsonErrorCode: directOutcome.jsonErrorCode };
          }
          checkedMismatch.add(key);
          return null;
        }
      }
    }

    // 3. Evaluate `scope.instances` SEQUENTIALLY in exact native declaration order
    //    (matching json.cpp:841-904): probe each unvisited dependency on demand BEFORE
    //    inspecting any later instance in `scope.instances`, so a later self-reference
    //    or cycle never aborts an earlier failing dependency!
    let instPhaseAborted = false;
    if (scope.instances !== undefined) {
      if (!Array.isArray(scope.instances)) {
        instPhaseAborted = true;
      } else {
        const seenInstNames = new Set<string>();
        for (const inst of scope.instances) {
          if (!isPlainObject(inst) || typeof inst.graph !== 'string' || !inst.graph) {
            instPhaseAborted = true;
            break;
          }
          if (Object.keys(inst).some((k) => k !== 'graph' && k !== 'name')) {
            instPhaseAborted = true;
            break;
          }
          if (inst.name !== undefined) {
            if (typeof inst.name !== 'string' || !inst.name || seenInstNames.has(inst.name)) {
              instPhaseAborted = true;
              break;
            }
            seenInstNames.add(inst.name);
          }

          const targetPath = resolveLexicalTargetInDoc(doc, subPath, inst.graph);
          if (!targetPath) {
            instPhaseAborted = true;
            break;
          }
          const targetKey = JSON.stringify(targetPath);

          // Exact mirror of json.cpp:881 (`foundEntry->state == SubgraphVisitState::Visiting`)
          if (activeTesting.has(targetKey)) {
            instPhaseAborted = true;
            break;
          }

          // Own direct subgraph (`foundScope == &myScope`) was already compiled in Step 1.
          const isOwnDirectSubgraph =
            targetPath.length === subPath.length + 1 && isPrefixDefPath(subPath, targetPath);
          if (isOwnDirectSubgraph) {
            if (checkedMismatch.has(targetKey)) {
              instPhaseAborted = true;
              break;
            }
            continue;
          }

          if (!verifiedOk.has(targetKey)) {
            if (checkedMismatch.has(targetKey)) {
              instPhaseAborted = true;
              break;
            }
            const depFail = probeSubgraph(targetPath);
            if (depFail) {
              activeTesting.delete(key);
              return depFail;
            }
            if (!verifiedOk.has(targetKey)) {
              instPhaseAborted = true;
              break;
            }
          }
        }
      }
    }

    if (instPhaseAborted) {
      activeTesting.delete(key);
      checkedMismatch.add(key);
      return null;
    }

    // 4. Compile this subgraph AT ROOT LEVEL (`depth == 0`) with its minimal hoisted lexical
    //    dependencies via the native OGMR runtime so local `(instanceId, nodeId)` coordinates are preserved!
    const { deps: allDeps, hasCycle: transCycle } = collectTransitiveExternalDeps(doc, subPath, scope);
    if (transCycle) {
      activeTesting.delete(key);
      checkedMismatch.add(key);
      return null;
    }

    const standaloneDoc = buildStandaloneSubgraphDoc(doc, subPath, scope, allDeps);
    const fullOutcome = runNativeProbeDoc(bundle, standaloneDoc);
    activeTesting.delete(key);

    if (fullOutcome.ok) {
      verifiedOk.add(key);
      return null;
    }
    if (probeMatchesRootSignature(fullOutcome, rootValErr, expectedJsonCode)) {
      return fullOutcome.validationError
        ? {
            kind: 'failed',
            subPath,
            jsonErrorCode: fullOutcome.jsonErrorCode,
            validationError: fullOutcome.validationError,
          }
        : { kind: 'failed', subPath, jsonErrorCode: fullOutcome.jsonErrorCode };
    }
    checkedMismatch.add(key);
    return null;
  };

  for (const topKey of topKeys) {
    const topPath = [topKey];
    const topKeyJson = JSON.stringify(topPath);
    const fail = probeSubgraph(topPath);
    if (fail) return fail;
    if (!verifiedOk.has(topKeyJson)) {
      return null;
    }
  }
  return null;
}

function resolveValidationErrorProvenance(
  bundle: CompiledLexicon,
  err: ValidationError,
  doc: V1GraphDoc,
  rawJsonText?: string | null,
  jsonErr?: JsonError,
): { targetKey: string | null; targetPath: string | null; targetAncestors: string[] } {
  const expectedJsonCode =
    jsonErr && jsonErr.code !== JsonErrorCode.NONE ? jsonErr.code : null;
  const rawOrderTree =
    typeof rawJsonText === 'string' ? extractRawSubgraphKeyOrders(rawJsonText) : null;

  // Check inline subgraphs recursively first so nested/unused subgraph validation errors
  // report their exact definition path instead of misattributing to a root node.
  if (isPlainObject(doc.subgraphs) && Object.keys(doc.subgraphs).length > 0) {
    const subFailure = findFailingSubgraphProvenance(
      bundle,
      doc,
      err,
      expectedJsonCode,
      rawOrderTree,
    );
    if (subFailure) {
      if (subFailure.kind === 'failed' && subFailure.validationError) {
        const localFlat = flattenSubgraphLocal(doc, subFailure.subPath, bundle);
        if (localFlat) {
          const localTarget = resolveValidationErrorTarget(
            localFlat,
            subFailure.validationError,
            subFailure.subPath,
          );
          const rootAncestors = findEnclosingRootAncestorsForDefPath(doc, subFailure.subPath);
          const mergedAncestors = [...rootAncestors, ...localTarget.targetAncestors];
          return {
            targetKey: localTarget.targetKey,
            targetPath: localTarget.targetPath,
            targetAncestors: mergedAncestors,
          };
        }
      }
      return {
        targetKey: null,
        targetPath: formatDefPathDisplay(subFailure.subPath),
        targetAncestors: findEnclosingRootAncestorsForDefPath(doc, subFailure.subPath),
      };
    }
  }

  return resolveValidationErrorTarget(flattenGraphDoc(doc, bundle), err, []);
}

export function formatValidationError(
  bundleOrRegistry: CompiledLexicon | CompiledLexiconRegistry,
  err?: ValidationError,
  doc?: V1GraphDoc | null,
  rawJsonTextOrJsonErr?: string | JsonError | null,
  jsonErr?: JsonError,
): FormattedValidationError | null {
  if (!err || err.code === ValidationErrorCode.NONE) return null;
  const bundle: CompiledLexicon = isCompiledLexiconRegistry(bundleOrRegistry)
    ? doc
      ? bundleOrRegistry.forGraph(doc)
      : bundleOrRegistry.alchemy
    : bundleOrRegistry;
  const rawJsonText =
    typeof rawJsonTextOrJsonErr === 'string' ? rawJsonTextOrJsonErr : null;
  const resolvedJsonErr =
    jsonErr ??
    (rawJsonTextOrJsonErr && typeof rawJsonTextOrJsonErr === 'object'
      ? rawJsonTextOrJsonErr
      : undefined);
  let resolved: { targetKey: string | null; targetPath: string | null; targetAncestors: string[] } | null = null;
  if (doc) {
    try {
      resolved = resolveValidationErrorProvenance(bundle, err, doc, rawJsonText, resolvedJsonErr);
    } catch {
      resolved = { targetKey: null, targetPath: null, targetAncestors: [] };
    }
  }
  return {
    code: err.code,
    name: VALIDATION_ERROR_NAMES[err.code] ?? `VALIDATION_ERROR_${err.code}`,
    instanceId: err.instanceId,
    nodeId: err.nodeId,
    exitKind: err.exitKind,
    exitName: EXIT_KIND_NAMES[err.exitKind] ?? String(err.exitKind),
    measureId: err.measureId,
    measureName: err.measureId ? (bundle.measureNames.get(err.measureId) ?? null) : null,
    toMeasureId: err.toMeasureId,
    toMeasureName: err.toMeasureId ? (bundle.measureNames.get(err.toMeasureId) ?? null) : null,
    conceptId: err.conceptId,
    conceptName: err.conceptId ? (bundle.conceptNames.get(err.conceptId) ?? null) : null,
    value: err.value,
    ...(resolved
      ? {
          targetKey: resolved.targetKey,
          targetPath: resolved.targetPath,
          targetAncestors: resolved.targetAncestors,
        }
      : {}),
  };
}

/* ========================================================================= */
/* 3. Multi-Lexicon World Compatibility & Per-World Capability Matrix        */
/* ========================================================================= */

export const WORLD_LEXICON: Readonly<Record<WorldName, LexiconId>> = Object.freeze({
  rpg: ALCHEMY_LEXICON_ID,
  rigid2d: ALCHEMY_LEXICON_ID,
  sand: ALCHEMY_LEXICON_ID,
  kinematic3d: ALCHEMY_LEXICON_ID,
  rapier3d: ALCHEMY_LEXICON_ID,
  voxel3d: ALCHEMY_LEXICON_ID,
  social: SOCIAL_LEXICON_ID,
  occult: OCCULT_LEXICON_ID,
});

/**
 * Checks whether a graph authored against `graphLexiconId` can execute cleanly on `world`:
 * - `social` accepts `ogmr.social.v1` and `ogmr.core.v1`
 * - `occult` accepts `ogmr.occult.v1` and `ogmr.core.v1`
 * - all 6 spatial worlds accept `ogmr.physical.v1`, `ogmr.alchemy.v1`, and `ogmr.core.v1`
 */
export function isLexiconCompatibleWithWorld(
  graphLexiconId: LexiconId,
  world: WorldName | string,
): boolean {
  if (world === 'social') {
    return graphLexiconId === SOCIAL_LEXICON_ID || graphLexiconId === CORE_LEXICON_ID;
  }
  if (world === 'occult') {
    return graphLexiconId === OCCULT_LEXICON_ID || graphLexiconId === CORE_LEXICON_ID;
  }
  return (
    graphLexiconId === PHYSICAL_LEXICON_ID ||
    graphLexiconId === ALCHEMY_LEXICON_ID ||
    graphLexiconId === CORE_LEXICON_ID
  );
}

export function describeLexiconWorldIncompatibility(
  graphLexiconId: LexiconId,
  world: WorldName,
): string | undefined {
  if (isLexiconCompatibleWithWorld(graphLexiconId, world)) return undefined;
  if (graphLexiconId === SOCIAL_LEXICON_ID) {
    const kind = world === 'occult' ? '0D occult' : 'spatial';
    return `Graph uses ${graphLexiconId} which is incompatible with ${kind} world '${world}'; switch to 'social'.`;
  }
  if (graphLexiconId === OCCULT_LEXICON_ID) {
    const kind = world === 'social' ? '0D social' : 'spatial';
    return `Graph uses ${graphLexiconId} which is incompatible with ${kind} world '${world}'; switch to 'occult'.`;
  }
  return `Graph uses ${graphLexiconId} which is incompatible with 0D world '${world}'; switch to a spatial world such as 'rpg'.`;
}

export interface WorldCapabilitySpec {
  readonly domain: DomainKind;
  readonly lexiconId: LexiconId;
  readonly nativeMeasures: ReadonlySet<string>;
  readonly nativeConcepts: ReadonlySet<string>;
}

const ALL_ALCHEMY_MEASURES: ReadonlySet<string> = new Set<string>(ALCHEMY_MEASURES);
const ALL_ALCHEMY_CONCEPTS: ReadonlySet<string> = new Set<string>(ALCHEMY_CONCEPTS);
const SAND_NATIVE_CONCEPTS: ReadonlySet<string> = new Set<string>(
  ALCHEMY_CONCEPTS.filter((c) => c !== 'swap'),
);
const RIGID_3D_NATIVE_MEASURES: ReadonlySet<string> = new Set<string>(
  ALCHEMY_MEASURES.filter((m) => m !== 'wood' && m !== 'poison' && m !== 'blood'),
);
const SOCIAL_NATIVE_MEASURES: ReadonlySet<string> = new Set<string>(SOCIAL_MEASURES);
const SOCIAL_NATIVE_CONCEPTS: ReadonlySet<string> = new Set<string>(SOCIAL_CONCEPTS);
const OCCULT_NATIVE_MEASURES: ReadonlySet<string> = new Set<string>(OCCULT_MEASURES);
const OCCULT_NATIVE_CONCEPTS: ReadonlySet<string> = new Set<string>(OCCULT_CONCEPTS);

export const WORLD_CAPABILITIES: Readonly<Record<WorldName, WorldCapabilitySpec>> = {
  rpg: {
    domain: 'spatial-2d',
    lexiconId: ALCHEMY_LEXICON_ID,
    nativeConcepts: ALL_ALCHEMY_CONCEPTS,
    nativeMeasures: ALL_ALCHEMY_MEASURES,
  },
  rigid2d: {
    domain: 'spatial-2d',
    lexiconId: ALCHEMY_LEXICON_ID,
    nativeConcepts: ALL_ALCHEMY_CONCEPTS,
    nativeMeasures: ALL_ALCHEMY_MEASURES,
  },
  sand: {
    domain: 'spatial-2d',
    lexiconId: ALCHEMY_LEXICON_ID,
    nativeConcepts: SAND_NATIVE_CONCEPTS,
    nativeMeasures: ALL_ALCHEMY_MEASURES,
  },
  kinematic3d: {
    domain: 'spatial-3d',
    lexiconId: ALCHEMY_LEXICON_ID,
    nativeConcepts: ALL_ALCHEMY_CONCEPTS,
    nativeMeasures: RIGID_3D_NATIVE_MEASURES,
  },
  rapier3d: {
    domain: 'spatial-3d',
    lexiconId: ALCHEMY_LEXICON_ID,
    nativeConcepts: ALL_ALCHEMY_CONCEPTS,
    nativeMeasures: RIGID_3D_NATIVE_MEASURES,
  },
  voxel3d: {
    domain: 'spatial-3d',
    lexiconId: ALCHEMY_LEXICON_ID,
    nativeConcepts: ALL_ALCHEMY_CONCEPTS,
    nativeMeasures: ALL_ALCHEMY_MEASURES,
  },
  social: {
    domain: 'graph-0d',
    lexiconId: SOCIAL_LEXICON_ID,
    nativeConcepts: SOCIAL_NATIVE_CONCEPTS,
    nativeMeasures: SOCIAL_NATIVE_MEASURES,
  },
  occult: {
    domain: 'graph-0d',
    lexiconId: OCCULT_LEXICON_ID,
    nativeConcepts: OCCULT_NATIVE_CONCEPTS,
    nativeMeasures: OCCULT_NATIVE_MEASURES,
  },
};

/* ========================================================================= */
/* 4. Multi-Lexicon Registry Serialization (`GET /api/lexicons`)             */
/* ========================================================================= */

export interface SerializedMeasure {
  id: number;
  name: string;
  doc: string;
}

export interface SerializedConversion {
  from: string;
  to: string;
  rate: number;
  loss: number;
}

export interface SerializedParam {
  name: string;
  min: number;
  max: number;
  defaultValue: number;
  discreteFloor: boolean;
  doc?: string;
}

export interface SerializedConcept {
  id: number;
  name: string;
  doc: string;
  allowedMeasures: string[];
  params: SerializedParam[];
}

export interface SerializedRoute {
  reachable: boolean;
  hops: number;
  rate: number;
  retention: number;
}

export interface SerializedLexicon {
  id: LexiconId;
  format: 'ogmr-lexicon/1.0.0';
  imports: LexiconId[];
  doc: string;
  measures: SerializedMeasure[];
  concepts: SerializedConcept[];
  conversions: SerializedConversion[];
  routes: Record<string, Record<string, SerializedRoute>>;
}

export interface SerializedLexiconRegistry {
  default: LexiconId;
  lexicons: Record<LexiconId, SerializedLexicon>;
  worldLexicon: Record<WorldName, LexiconId>;
  // Top-level convenience mirror of default lexicon for backward-compatible readers:
  id: LexiconId;
  format: 'ogmr-lexicon/1.0.0';
  imports: LexiconId[];
  doc: string;
  measures: SerializedMeasure[];
  concepts: SerializedConcept[];
  conversions: SerializedConversion[];
  routes: Record<string, Record<string, SerializedRoute>>;
}

export type SerializedSandboxLexicon = SerializedLexiconRegistry | SerializedLexicon;

function collectLexiconDocLineage(rootId: LexiconId): LexiconId[] {
  const ordered: LexiconId[] = [];
  const visited = new Set<LexiconId>();
  const visit = (id: LexiconId): void => {
    if (visited.has(id)) return;
    visited.add(id);
    const doc = LEXICON_DOCS[id];
    for (const imp of doc.imports ?? []) {
      if (isLexiconId(imp)) visit(imp);
    }
    ordered.push(id);
  };
  visit(rootId);
  return ordered;
}

function buildLineageDocMaps(rootId: LexiconId): {
  measureDocs: Map<string, string>;
  conceptDocs: Map<string, string>;
  paramDocs: Map<string, Map<string, string>>;
} {
  const measureDocs = new Map<string, string>();
  const conceptDocs = new Map<string, string>();
  const paramDocs = new Map<string, Map<string, string>>();

  for (const id of collectLexiconDocLineage(rootId)) {
    const doc = LEXICON_DOCS[id];
    for (const m of doc.measures ?? []) {
      if (m.doc) measureDocs.set(m.name, m.doc);
    }
    for (const c of doc.concepts ?? []) {
      if (c.doc) conceptDocs.set(c.name, c.doc);
      let pMap = paramDocs.get(c.name);
      if (!pMap) {
        pMap = new Map<string, string>();
        paramDocs.set(c.name, pMap);
      }
      for (const p of c.params ?? []) {
        if (p.name && p.doc) pMap.set(p.name, p.doc);
      }
    }
  }

  return { measureDocs, conceptDocs, paramDocs };
}

/**
 * Serializes a single compiled native `CompiledLexicon` directly from `compiled.lexicon`,
 * including its imported hierarchy, documentation strings, measures, concepts with bounded
 * parameters (`defaultValue` and `discreteFloor` count flags), direct conversions, and the
 * complete exact-rational APSP route table.
 */
export function serializeCompiledLexicon(compiled: CompiledLexicon): SerializedLexicon {
  const lex = compiled.lexicon;
  const { measureDocs, conceptDocs, paramDocs } = buildLineageDocMaps(compiled.id);
  const measures: SerializedMeasure[] = [];
  const idToMeasure = new Map<MeasureId, string>();

  const measureCount = lex.getMeasureCount();
  for (let i = 0; i < measureCount; i++) {
    const m = lex.getMeasureAt(i);
    measures.push({
      id: m.id,
      name: m.name,
      doc: measureDocs.get(m.name) ?? '',
    });
    idToMeasure.set(m.id, m.name);
  }

  const conversions: SerializedConversion[] = [];
  const conversionCount = lex.getConversionCount();
  for (let i = 0; i < conversionCount; i++) {
    const c = lex.getConversionAt(i);
    const from = idToMeasure.get(c.fromMeasureId);
    const to = idToMeasure.get(c.toMeasureId);
    if (!from || !to) continue;
    conversions.push({
      from,
      to,
      rate: c.rate,
      loss: c.loss,
    });
  }

  const concepts: SerializedConcept[] = [];
  const conceptCount = lex.getConceptCount();
  for (let i = 0; i < conceptCount; i++) {
    const c = lex.getConceptAt(i);
    const defaultsForConcept =
      getOwn(CONCEPT_DEFAULTS, c.name) ?? getOwn(compiled.conceptDefaults, c.name);
    const floorParams = getOwn(DISCRETE_FLOOR_PARAMS, c.name) ?? [];
    const cParamDocs = paramDocs.get(c.name);

    const allowedMeasures = c.allowedMeasures
      .map((mid) => idToMeasure.get(mid))
      .filter((name): name is string => name !== undefined);

    const params: SerializedParam[] = c.params.map((p) => {
      const defVal =
        defaultsForConcept && hasOwn(defaultsForConcept, p.name)
          ? defaultsForConcept[p.name]!
          : Number.isFinite(p.min) && Number.isFinite(p.max)
            ? p.min <= 0 && p.max >= 0
              ? 0
              : p.min
            : 0;
      const pDoc = cParamDocs?.get(p.name);
      return {
        name: p.name,
        min: p.min,
        max: p.max,
        defaultValue: defVal,
        discreteFloor: floorParams.includes(p.name),
        ...(pDoc ? { doc: pDoc } : {}),
      };
    });

    concepts.push({
      id: c.id,
      name: c.name,
      doc: conceptDocs.get(c.name) ?? '',
      allowedMeasures,
      params,
    });
  }

  const routes = makeDict<Record<string, SerializedRoute>>();
  for (const src of measures) {
    const row = makeDict<SerializedRoute>();
    for (const dst of measures) {
      if (src.id === dst.id) continue;
      const route = lex.getConversionRoute(src.id, dst.id);
      if (route.reachable) {
        setOwn(row, dst.name, {
          reachable: true,
          hops: route.hops,
          rate: route.rate,
          retention: route.retention,
        });
      }
    }
    setOwn(routes, src.name, row);
  }

  const imports = (compiled.doc.imports ?? []).filter((imp): imp is LexiconId => isLexiconId(imp));

  return {
    id: compiled.id,
    format: 'ogmr-lexicon/1.0.0',
    imports,
    doc: compiled.doc.doc ?? '',
    measures,
    concepts,
    conversions,
    routes,
  };
}

/**
 * Serializes the full 5-lexicon `CompiledLexiconRegistry` for `GET /api/lexicons`,
 * including every layered lexicon (`ogmr.core.v1`, `ogmr.physical.v1`, `ogmr.alchemy.v1`,
 * `ogmr.social.v1`, `ogmr.occult.v1`), the `worldLexicon` mapping, and a top-level
 * convenience mirror of the default spatial lexicon (`ogmr.alchemy.v1`).
 */
export function serializeLexiconRegistry(
  registry: CompiledLexiconRegistry,
): SerializedLexiconRegistry {
  const lexicons = makeDict<SerializedLexicon>() as Record<LexiconId, SerializedLexicon>;
  for (const id of LEXICON_IDS) {
    setOwn(lexicons, id, serializeCompiledLexicon(registry.byId[id]));
  }
  const defaultLex = lexicons[DEFAULT_SPATIAL_LEXICON_ID];
  const worldLexicon: Record<WorldName, LexiconId> = { ...WORLD_LEXICON };

  return {
    default: DEFAULT_SPATIAL_LEXICON_ID,
    lexicons,
    worldLexicon,
    id: defaultLex.id,
    format: defaultLex.format,
    imports: [...defaultLex.imports],
    doc: defaultLex.doc,
    measures: defaultLex.measures,
    concepts: defaultLex.concepts,
    conversions: defaultLex.conversions,
    routes: defaultLex.routes,
  };
}

/**
 * Backward-compatible alias accepting either a full `CompiledLexiconRegistry` or a single
 * `CompiledLexicon`.
 */
export function serializeSandboxLexicon(
  registryOrLex: CompiledLexiconRegistry,
): SerializedLexiconRegistry;
export function serializeSandboxLexicon(
  registryOrLex: CompiledLexicon,
): SerializedLexicon;
export function serializeSandboxLexicon(
  registryOrLex: CompiledLexiconRegistry | CompiledLexicon,
): SerializedLexiconRegistry | SerializedLexicon;
export function serializeSandboxLexicon(
  registryOrLex: CompiledLexiconRegistry | CompiledLexicon,
): SerializedLexiconRegistry | SerializedLexicon {
  if (isCompiledLexiconRegistry(registryOrLex)) {
    return serializeLexiconRegistry(registryOrLex);
  }
  return serializeCompiledLexicon(registryOrLex);
}

/* ========================================================================= */
/* 5. Live Graph Inspection (`POST /api/graph/inspect`)                      */
/* ========================================================================= */

export interface InspectedEntry {
  index: number;
  measureId: number;
  measure: string;
  topologyBandwidth: number | null;
}

export interface InspectedNodeSummary {
  flatId: number;
  defKey: string;
  displayPath: string;
  name: string | null;
  concept: string | null;
  measure: string | null;
  threshold: number;
  leak: number;
  autoIn: boolean;
}

export interface InspectedEdgeSummary {
  from: string;
  to: string;
  fromFlatId: number;
  toFlatId: number;
  exit: V1ExitKind;
  weight: number;
  bandwidth: number | null;
  wireKey: string;
}

export interface InspectedRoute {
  from: string;
  to: string;
  fromMeasure: string;
  toMeasure: string;
  rate: number;
  retention: number;
  hops: number;
}

export type NodeSupportStatus = 'native' | 'converted' | 'fallback';

export interface WorldSupportInfo {
  supported: boolean;
  status: NodeSupportStatus;
  note: string;
  concept: string | null;
  measure: string | null;
}

export interface NodeStatusBadge {
  status: NodeSupportStatus | 'error';
  label: string;
}

export interface GraphValidatorAdapter {
  validateGraph(graph: Graph): ValidationError | null;
}

export interface InspectGraphOptions {
  /** Optional target-world `Adapter` used for native pre-flight `adapter.validateGraph(graph)` coverage checks. */
  readonly adapter?: GraphValidatorAdapter;
}

export interface InspectGraphResult {
  ok: boolean;
  lexicon: LexiconId;
  worldLexicon: LexiconId;
  compatible: boolean;
  compatibilityWarning?: string;
  autoIn: InspectedEntry[];
  nodes: InspectedNodeSummary[];
  edges: InspectedEdgeSummary[];
  routes: InspectedRoute[];
  worldSupport: Record<string, WorldSupportInfo>;
  jsonError: FormattedJsonError | null;
  validationError: FormattedValidationError | null;
  adapterValidationError?: FormattedValidationError | null;
  // Backward-compatible & Blueprint editor diagnostic fields
  valid: boolean;
  errors: string[];
  entries: InspectedEntry[];
  nodeStatus: Record<string, NodeStatusBadge>;
}

function safeGetLastError(gb: GraphBuilder): ValidationError | undefined {
  try {
    return gb.getLastError();
  } catch {
    return undefined;
  }
}

function statusSeverity(status: NodeSupportStatus): number {
  if (status === 'fallback') return 3;
  if (status === 'converted') return 2;
  return 1;
}

function evaluateNodeCapability(
  node: V1NodeDoc,
  measure: string | null,
  resolvedWorld: WorldName,
  caps: WorldCapabilitySpec,
  graphLexiconId: LexiconId,
  compatible: boolean,
): { info: WorldSupportInfo; badge: NodeStatusBadge } {
  const safeNode = isPlainObject(node) ? node : ({} as V1NodeDoc);
  const concept = typeof safeNode.concept === 'string' && safeNode.concept ? safeNode.concept : null;

  let status: NodeSupportStatus;
  let supported: boolean;
  let label: string;
  let note: string;

  if (!compatible) {
    const conceptOk = concept === null || caps.nativeConcepts.has(concept);
    const measureOk = !measure || caps.nativeMeasures.has(measure);
    if (conceptOk && measureOk) {
      status = 'converted';
      supported = false;
      label = 'incompatible';
      note = `Graph lexicon ${graphLexiconId} is incompatible with ${resolvedWorld} (expects ${caps.lexiconId})`;
    } else if (!conceptOk) {
      status = 'fallback';
      supported = false;
      label = 'unsupported';
      note = `${concept} is not supported in ${resolvedWorld} (belongs to ${graphLexiconId})`;
    } else {
      status = 'fallback';
      supported = false;
      label = 'unsupported';
      note = `${measure} is not a native measure of ${resolvedWorld} (belongs to ${graphLexiconId})`;
    }
  } else if (concept === null) {
    const threshold = typeof safeNode.threshold === 'number' ? safeNode.threshold : 0;
    if (!measure || caps.nativeMeasures.has(measure)) {
      status = 'native';
      supported = true;
      label = threshold > 0 ? 'LIF' : 'router';
      note =
        threshold > 0
          ? `LIF threshold=${threshold} router (${measure ?? 'inferred'})`
          : `router (${measure ?? 'inferred'})`;
    } else {
      status = 'fallback';
      supported = false;
      label = 'unabsorbed';
      note = `${measure} is not absorbed by ${resolvedWorld} (returned unhandled)`;
    }
  } else if (!caps.nativeConcepts.has(concept)) {
    status = 'fallback';
    supported = false;
    label = 'unsupported';
    note = `${concept} is not supported in ${resolvedWorld}`;
  } else if (measure && !caps.nativeMeasures.has(measure)) {
    status = 'fallback';
    supported = false;
    label = 'unabsorbed';
    note = `${concept}(${measure}) is not absorbed by ${resolvedWorld} (returned unhandled)`;
  } else {
    status = 'native';
    supported = true;
    label = 'native';
    note = `${concept}(${measure ?? 'inferred'}) native in ${resolvedWorld}`;
  }

  return {
    info: { supported, status, note, concept, measure },
    badge: { status, label },
  };
}

function inspectUninstantiatedSubgraphs(
  scope: V1SubgraphDoc,
  defPath: readonly string[],
  resolvedWorld: WorldName,
  caps: WorldCapabilitySpec,
  bundle: CompiledLexicon,
  compatible: boolean,
  worldSupport: Record<string, WorldSupportInfo>,
  nodeStatus: Record<string, NodeStatusBadge>,
  seen: Set<V1SubgraphDoc>,
  depth: number,
): void {
  if (!isPlainObject(scope) || seen.has(scope) || depth > MAX_SUBGRAPH_DEPTH) {
    return;
  }
  seen.add(scope);

  const directNodes = Array.isArray(scope.nodes) ? scope.nodes : [];
  if (directNodes.length > 0) {
    const localMeasures: Array<string | null> = directNodes.map((n) => {
      if (!isPlainObject(n)) return null;
      if (typeof n.measure === 'string' && n.measure) return n.measure;
      if (typeof n.concept === 'string' && n.concept) {
        return uniqueAllowedMeasureOfConcept(bundle, n.concept);
      }
      return null;
    });
    // Propagate along local direct channels for uninstantiated subgraphs
    const channels = Array.isArray(scope.channels) ? scope.channels : [];
    let changed = true;
    for (let iter = 0; iter < directNodes.length + 2 && changed; iter++) {
      changed = false;
      for (const ch of channels) {
        if (!isPlainObject(ch)) continue;
        if (typeof ch.from === 'object' || typeof ch.to === 'object') continue;
        const u = resolveDirectNodeRef(directNodes, ch.from as V1LocalRef);
        const v = resolveDirectNodeRef(directNodes, ch.to as V1LocalRef);
        if (u >= 0 && v >= 0 && localMeasures[u] && !localMeasures[v]) {
          localMeasures[v] = localMeasures[u]!;
          changed = true;
        }
      }
    }

    for (let i = 0; i < directNodes.length; i++) {
      const defKey = makeNodeDefKey(defPath, i);
      if (hasOwn(nodeStatus, defKey)) continue;
      const rawNode = directNodes[i];
      if (!isPlainObject(rawNode)) continue;
      const n = rawNode as V1NodeDoc;
      const { info, badge } = evaluateNodeCapability(
        n,
        localMeasures[i] ?? null,
        resolvedWorld,
        caps,
        bundle.id,
        compatible,
      );
      setOwn(nodeStatus, defKey, badge);
      const dispKey = defPath.length === 0 ? nodeLabel(n, i) : `${formatDefPathDisplay(defPath)}:${nodeLabel(n, i)}`;
      if (!hasOwn(worldSupport, dispKey)) {
        setOwn(worldSupport, dispKey, info);
      }
    }
  }

  if (isPlainObject(scope.subgraphs)) {
    for (const subKey of Object.keys(scope.subgraphs)) {
      const childSub = getOwn(scope.subgraphs, subKey);
      if (!isPlainObject(childSub)) continue;
      inspectUninstantiatedSubgraphs(
        childSub as V1SubgraphDoc,
        [...defPath, subKey],
        resolvedWorld,
        caps,
        bundle,
        compatible,
        worldSupport,
        nodeStatus,
        seen,
        depth + 1,
      );
    }
  }
}

function tryParseGraphDoc(graphDoc: unknown, jsonText: string): V1GraphDoc | null {
  if (typeof graphDoc === 'string') {
    try {
      const parsed: unknown = JSON.parse(jsonText);
      if (isPlainObject(parsed)) {
        return parsed as unknown as V1GraphDoc;
      }
    } catch {
      return null;
    }
    return null;
  }
  return isPlainObject(graphDoc) ? (graphDoc as unknown as V1GraphDoc) : null;
}

function resolveInspectionLexicon(
  registryOrLex: CompiledLexiconRegistry | CompiledLexicon,
  resolvedWorld: WorldName,
  parsedDoc: V1GraphDoc | null,
): { lex: CompiledLexicon; unknownDeclaredLexicon?: string } {
  if (!isCompiledLexiconRegistry(registryOrLex)) {
    return { lex: registryOrLex };
  }
  const declared = parsedDoc?.lexicon;
  if (typeof declared === 'string' && declared.trim().length > 0) {
    if (isLexiconId(declared)) {
      return { lex: registryOrLex.forGraph(parsedDoc!) };
    }
    return {
      lex: registryOrLex.forWorld(resolvedWorld),
      unknownDeclaredLexicon: declared,
    };
  }
  return { lex: registryOrLex.forWorld(resolvedWorld) };
}

/**
 * Compiles and validates `rawOrDoc` through real `GraphBuilder.loadJson()` + `build()`
 * on the native OGMR runtime against its resolved lexicon layer (`doc.lexicon`, defaulting to the
 * active world's lexicon when omitted), returning native AUTO IN entries, flattened
 * node/edge summaries, cross-measure APSP routes, lexicon-world compatibility status,
 * and honest per-world support diagnostics across direct root nodes, mixed glue+instance
 * topologies, and arbitrarily nested subgraphs.
 */
export function inspectGraphForWorld(
  registryOrLex: CompiledLexiconRegistry | CompiledLexicon,
  worldName: string,
  rawOrDoc: unknown,
  opts?: InspectGraphOptions,
): InspectGraphResult {
  const resolvedWorld: WorldName = hasOwn(WORLD_CAPABILITIES, worldName)
    ? (worldName as WorldName)
    : 'rpg';
  const worldLexicon = WORLD_LEXICON[resolvedWorld];
  const fallbackLex: CompiledLexicon = isCompiledLexiconRegistry(registryOrLex)
    ? registryOrLex.forWorld(resolvedWorld)
    : registryOrLex;

  if (rawOrDoc === null || rawOrDoc === undefined) {
    return {
      ok: false,
      valid: false,
      lexicon: fallbackLex.id,
      worldLexicon,
      compatible: isLexiconCompatibleWithWorld(fallbackLex.id, resolvedWorld),
      errors: ['Missing graph document'],
      jsonError: null,
      validationError: null,
      autoIn: [],
      entries: [],
      nodes: [],
      edges: [],
      routes: [],
      worldSupport: makeDict<WorldSupportInfo>(),
      nodeStatus: makeDict<NodeStatusBadge>(),
    };
  }

  let jsonText: string;
  if (typeof rawOrDoc === 'string') {
    jsonText = rawOrDoc;
  } else {
    try {
      jsonText = JSON.stringify(rawOrDoc);
    } catch (e) {
      return {
        ok: false,
        valid: false,
        lexicon: fallbackLex.id,
        worldLexicon,
        compatible: isLexiconCompatibleWithWorld(fallbackLex.id, resolvedWorld),
        errors: [e instanceof Error ? e.message : String(e)],
        jsonError: null,
        validationError: null,
        autoIn: [],
        entries: [],
        nodes: [],
        edges: [],
        routes: [],
        worldSupport: makeDict<WorldSupportInfo>(),
        nodeStatus: makeDict<NodeStatusBadge>(),
      };
    }
  }

  const parsedDocForLex = tryParseGraphDoc(rawOrDoc, jsonText);
  const { lex: resolvedLex, unknownDeclaredLexicon } = resolveInspectionLexicon(
    registryOrLex,
    resolvedWorld,
    parsedDocForLex,
  );
  const baseCompatible = isLexiconCompatibleWithWorld(resolvedLex.id, resolvedWorld);
  const compatible = unknownDeclaredLexicon ? false : baseCompatible;
  const compatibilityWarning = unknownDeclaredLexicon
    ? `Unknown graph lexicon '${unknownDeclaredLexicon}'; inspected against '${resolvedLex.id}'.`
    : describeLexiconWorldIncompatibility(resolvedLex.id, resolvedWorld);

  const gb = new GraphBuilder(resolvedLex.lexicon);
  try {
    // Validate the raw JSON string directly on the native OGMR runtime FIRST before any JS mutation
    // so yyjson catches syntax errors, duplicate object keys, and numeric overflow verbatim.
    gb.loadJson(jsonText);
    const graph = gb.build();
    try {
      const entries: InspectedEntry[] = [];
      const entryCount = graph.getEntryCount();
      for (let i = 0; i < entryCount; i++) {
        const info = graph.getEntryAt(i);
        const measureName = resolvedLex.measureNames.get(info.measureId) ?? `#${info.measureId}`;
        entries.push({
          index: i,
          measureId: info.measureId,
          measure: measureName,
          topologyBandwidth: Number.isFinite(info.topologyBandwidth) ? info.topologyBandwidth : null,
        });
      }

      const nodes: InspectedNodeSummary[] = [];
      const edges: InspectedEdgeSummary[] = [];
      const routes: InspectedRoute[] = [];
      const seenRoutes = new Set<string>();
      const worldSupport = makeDict<WorldSupportInfo>();
      const nodeStatus = makeDict<NodeStatusBadge>();

      const parsedDoc = parsedDocForLex;
      if (parsedDoc) {
        try {
          const flattened = flattenGraphDoc(parsedDoc, resolvedLex);
          const inDegree = new Array<number>(flattened.nodes.length).fill(0);
          for (const edge of flattened.edges) {
            inDegree[edge.toFlatIdx] = (inDegree[edge.toFlatIdx] ?? 0) + 1;
          }

          for (let i = 0; i < flattened.nodes.length; i++) {
            const fn = flattened.nodes[i]!;
            const n = isPlainObject(fn.node) ? fn.node : ({} as V1NodeDoc);
            nodes.push({
              flatId: fn.flatId,
              defKey: fn.defKey,
              displayPath: fn.displayPath,
              name: typeof n.name === 'string' && n.name ? n.name : null,
              concept: typeof n.concept === 'string' && n.concept ? n.concept : null,
              measure: flattened.inferredMeasures[i] ?? null,
              threshold: typeof n.threshold === 'number' && Number.isFinite(n.threshold) ? n.threshold : 0,
              leak: typeof n.leak === 'number' && Number.isFinite(n.leak) ? n.leak : 0,
              autoIn: isAutoInNode(n, inDegree[i] ?? 0),
            });
          }

          for (const edge of flattened.edges) {
            const src = flattened.nodes[edge.fromFlatIdx];
            const dst = flattened.nodes[edge.toFlatIdx];
            edges.push({
              from: src?.displayPath ?? `#${edge.fromFlatIdx + 1}`,
              to: dst?.displayPath ?? `#${edge.toFlatIdx + 1}`,
              fromFlatId: edge.fromFlatIdx + 1,
              toFlatId: edge.toFlatIdx + 1,
              exit: edge.exit,
              weight: edge.weight,
              bandwidth: edge.bandwidth,
              wireKey: edge.wireKey,
            });
          }

          const pushRoute = (
            from: string,
            to: string,
            fromMeasure: string | null,
            toMeasure: string | null,
          ): void => {
            if (!fromMeasure || !toMeasure || fromMeasure === toMeasure) return;
            const dedupKey = JSON.stringify([from, to, fromMeasure, toMeasure]);
            if (seenRoutes.has(dedupKey)) return;
            try {
              const fromId = resolvedLex.lexicon.findMeasure(fromMeasure);
              const toId = resolvedLex.lexicon.findMeasure(toMeasure);
              if (fromId === MEASURE_ID_NONE || toId === MEASURE_ID_NONE) return;
              const r = resolvedLex.lexicon.getConversionRoute(fromId, toId);
              if (!r.reachable) return;
              seenRoutes.add(dedupKey);
              routes.push({
                from,
                to,
                fromMeasure,
                toMeasure,
                rate: r.rate,
                retention: r.retention,
                hops: r.hops,
              });
            } catch {
              return;
            }
          };

          // 1. Cross-measure APSP routes across all flattened channels (direct, mixed & nested)
          for (const edge of flattened.edges) {
            const src = flattened.nodes[edge.fromFlatIdx];
            const dst = flattened.nodes[edge.toFlatIdx];
            if (!src || !dst) continue;
            pushRoute(
              src.displayPath,
              dst.displayPath,
              flattened.inferredMeasures[edge.fromFlatIdx] ?? null,
              flattened.inferredMeasures[edge.toFlatIdx] ?? null,
            );
          }

          // 2. Per-node worldSupport & nodeStatus badges across all flattened nodes
          const caps = WORLD_CAPABILITIES[resolvedWorld];
          const instAgg = new Map<string, { native: number; converted: number; fallback: number }>();

          for (let i = 0; i < flattened.nodes.length; i++) {
            const fn = flattened.nodes[i]!;
            const measure = flattened.inferredMeasures[i] ?? null;
            const { info, badge } = evaluateNodeCapability(
              fn.node,
              measure,
              resolvedWorld,
              caps,
              resolvedLex.id,
              compatible,
            );

            const dispKey =
              fn.defPath.length === 0
                ? nodeLabel(fn.node, fn.localNodeIdx)
                : `${formatDefPathDisplay(fn.defPath)}:${nodeLabel(fn.node, fn.localNodeIdx)}`;

            const existingInfo = getOwn(worldSupport, dispKey);
            if (!existingInfo || statusSeverity(info.status) > statusSeverity(existingInfo.status)) {
              setOwn(worldSupport, dispKey, info);
            }

            const existingBadge = getOwn(nodeStatus, fn.defKey);
            if (
              !existingBadge ||
              (existingBadge.status !== 'error' &&
                statusSeverity(badge.status as NodeSupportStatus) >
                  statusSeverity(existingBadge.status))
            ) {
              setOwn(nodeStatus, fn.defKey, badge);
            }

            // Roll up child node capabilities onto every enclosing instance card key
            for (const instKey of fn.ancestorInstKeys) {
              let agg = instAgg.get(instKey);
              if (!agg) {
                agg = { native: 0, converted: 0, fallback: 0 };
                instAgg.set(instKey, agg);
              }
              if (info.status === 'fallback') agg.fallback++;
              else if (info.status === 'converted') agg.converted++;
              else agg.native++;
            }
          }

          // 3. Summary capability badges for every instantiated subgraph card
          for (const [instKey, agg] of instAgg.entries()) {
            if (agg.fallback > 0 && agg.native + agg.converted > 0) {
              setOwn(nodeStatus, instKey, { status: 'converted', label: 'partial' });
            } else if (agg.fallback > 0) {
              setOwn(nodeStatus, instKey, { status: 'fallback', label: 'unsupported' });
            } else if (agg.converted > 0) {
              setOwn(nodeStatus, instKey, { status: 'converted', label: 'incompatible' });
            } else {
              setOwn(nodeStatus, instKey, { status: 'native', label: 'native' });
            }
          }

          // 4. Also cover any uninstantiated inline subgraphs for immediate Blueprint feedback
          inspectUninstantiatedSubgraphs(
            parsedDoc,
            [],
            resolvedWorld,
            caps,
            resolvedLex,
            compatible,
            worldSupport,
            nodeStatus,
            new Set(),
            0,
          );
        } catch {
          // Supplemental diagnostics are best-effort; native graph validation already succeeded.
        }
      }

      let adapterValidationError: FormattedValidationError | null = null;
      let effectiveCompatible = compatible;
      let effectiveCompatibilityWarning = compatibilityWarning;

      if (opts?.adapter && entryCount >= 1) {
        const rawAdapterErr = opts.adapter.validateGraph(graph);
        if (rawAdapterErr !== null) {
          try {
            adapterValidationError = formatValidationError(
              resolvedLex,
              rawAdapterErr,
              parsedDocForLex,
              jsonText,
            );
          } catch {
            adapterValidationError = formatValidationError(
              resolvedLex,
              rawAdapterErr,
              null,
              jsonText,
            );
          }
          effectiveCompatible = false;
          if (!effectiveCompatibilityWarning) {
            effectiveCompatibilityWarning = `World '${resolvedWorld}' adapter cannot execute this graph (${adapterValidationError?.name ?? rawAdapterErr.code}).`;
          }
        }
      }

      return {
        ok: true,
        valid: true,
        lexicon: resolvedLex.id,
        worldLexicon,
        compatible: effectiveCompatible,
        ...(effectiveCompatibilityWarning
          ? { compatibilityWarning: effectiveCompatibilityWarning }
          : {}),
        errors: [],
        jsonError: null,
        validationError: null,
        adapterValidationError,
        autoIn: entries,
        entries,
        nodes,
        edges,
        routes,
        worldSupport,
        nodeStatus,
      };
    } finally {
      graph.release();
    }
  } catch (err) {
    if (err instanceof OgmrError) {
      const jsonError = formatJsonError(err.jsonError);
      const lastErr = safeGetLastError(gb);
      const rawValErr =
        err.validationError && err.validationError.code !== ValidationErrorCode.NONE
          ? err.validationError
          : lastErr && lastErr.code !== ValidationErrorCode.NONE
            ? lastErr
            : undefined;
      let validationError: FormattedValidationError | null = null;
      if (rawValErr) {
        try {
          validationError = formatValidationError(
            resolvedLex,
            rawValErr,
            parsedDocForLex,
            jsonText,
            err.jsonError,
          );
        } catch {
          validationError = formatValidationError(
            resolvedLex,
            rawValErr,
            null,
            jsonText,
            err.jsonError,
          );
        }
      }
      return {
        ok: false,
        valid: false,
        lexicon: resolvedLex.id,
        worldLexicon,
        compatible,
        ...(compatibilityWarning ? { compatibilityWarning } : {}),
        errors: [err.message],
        jsonError,
        validationError,
        autoIn: [],
        entries: [],
        nodes: [],
        edges: [],
        routes: [],
        worldSupport: makeDict<WorldSupportInfo>(),
        nodeStatus: makeDict<NodeStatusBadge>(),
      };
    }
    return {
      ok: false,
      valid: false,
      lexicon: resolvedLex.id,
      worldLexicon,
      compatible,
      ...(compatibilityWarning ? { compatibilityWarning } : {}),
      errors: [err instanceof Error ? err.message : String(err)],
      jsonError: null,
      validationError: null,
      autoIn: [],
      entries: [],
      nodes: [],
      edges: [],
      routes: [],
      worldSupport: makeDict<WorldSupportInfo>(),
      nodeStatus: makeDict<NodeStatusBadge>(),
    };
  } finally {
    gb.release();
  }
}
