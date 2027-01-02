/**
 * OGMR v1.0.0 Unified Recursive Visual Blueprint Editor (`viz/public/blueprint.js`).
 *
 * Native editor for canonical `ogmr-graph/1.0.0` (`spec/schemas/graph.schema.json`):
 * - Uniformly edits ANY graph scope via `scopePath` (`[]` for root graph,
 *   `["fireball"]` or `["mid_0", "shell_0"]` for arbitrarily nested inline `subgraphs`).
 * - Every scope supports direct local `nodes` (Router, AUTO IN, LIF θ/λ, bounded
 *   Concept action nodes), child subgraph `instances`, inline reusable `subgraphs`,
 *   and symmetric `channels` connecting `localRef ↔ localRef`,
 *   `localRef ↔ { instance, node }`, and `{ instance, node } ↔ { instance, node }`.
 * - Cycle-safe layout & cyclic wiring validated live by the native OGMR runtime.
 */
import { conceptColor } from './render.js';

const MAX_SUBGRAPH_DEPTH = 64;
const EXIT_KINDS_CONCEPT = ['flow', 'match', 'rest'];
const EXIT_COLOR = {
  none: '#94a3b8',
  flow: '#38bdf8',
  match: '#34d399',
  rest: '#f59e0b',
};
const EXIT_SHORT = {
  none: 'out',
  flow: 'F',
  match: 'M',
  rest: 'R',
};
const EXIT_INDEX_TO_NAME = ['none', 'flow', 'match', 'rest'];

const DEFAULT_LEXICON_ID = 'ogmr.alchemy.v1';
const LEXICON_ORDER = [
  'ogmr.physical.v1',
  'ogmr.alchemy.v1',
  'ogmr.social.v1',
  'ogmr.occult.v1',
  'ogmr.core.v1',
];

/**
 * Fallback set of mathematical `Math.floor(param)` count parameters when a lexicon
 * payload omits `discreteFloor` on param descriptors. Pure counts only (zero enum switches).
 */
const DISCRETE_FLOOR_FALLBACK = {
  pulse_repeat: ['count'],
  split_echo: ['count'],
  projectile: ['bounce', 'pierce'],
  chain: ['maxHops'],
  area_polygon: ['sides'],
  scatter: ['count'],
  sense_entity: ['minCount'],
  sense_hostile: ['minCount'],
  sense_ally: ['minCount'],
  propagate: ['maxHops'],
  scope_neighbors: ['depth'],
  walk_bloodline: ['maxHops'],
  walk_covenant: ['maxHops'],
  walk_resonance: ['maxHops'],
  walk_curse: ['maxHops'],
};

/** Pure mathematical geometry hint for regular polygon vertex count (`area_polygon:sides`). */
const PARAM_GEOMETRY_HINTS = {
  'area_polygon:sides': '0=disk, 3=tri, 4=sq, 5=pent, 6=hex',
};

/** Domain-faithful concept categories for intuitive grouping across all 5 lexicons. */
const CONCEPT_CATEGORIES = [
  { label: 'Core', names: ['hold', 'pulse_repeat', 'split_echo'] },
  // Physical & Alchemy
  { label: 'Action & Matter', names: ['manifest', 'transmute', 'excavate', 'dispel'] },
  { label: 'Alchemy', names: ['imbue', 'catalyze', 'distill', 'alloy'] },
  { label: 'Kinematics', names: ['teleport', 'swap', 'tether', 'launch'] },
  { label: 'Carriers', names: ['projectile', 'boomerang', 'orbit', 'chain', 'wave'] },
  { label: 'Fields', names: ['barrier', 'attract', 'repel', 'vortex', 'levitate', 'accelerate', 'damp', 'weaken', 'anchor', 'cloak'] },
  { label: 'Locus Shapers', names: ['area_polygon', 'area_cone', 'area_wall', 'area_ring', 'scatter', 'raycast', 'bind_caster', 'bind_surface'] },
  { label: 'Sensors', names: ['sense_entity', 'sense_hostile', 'sense_ally', 'sense_substance', 'sense_vitality', 'sense_motion'] },
  // Social (0D)
  { label: 'Speech', names: ['express', 'propagate', 'debate', 'leak', 'mobilize'] },
  { label: 'Institutions', names: ['censor', 'amplify', 'forge_pact', 'ostracize', 'polarize'] },
  { label: 'Scopers', names: ['scope_neighbors', 'scope_faction', 'scope_rivals', 'scope_city', 'scope_bridge', 'bind_speaker'] },
  { label: 'Social Sensors', names: ['sense_measure', 'sense_leader', 'sense_swing'] },
  // Occult (0D)
  { label: 'Rites', names: ['channel', 'purge', 'mark_true_name', 'transfuse', 'sever_tie'] },
  { label: 'Conduits', names: ['walk_bloodline', 'walk_covenant', 'walk_resonance', 'walk_curse'] },
  { label: 'Bindings', names: ['ward', 'veil', 'summon', 'bind_vow', 'consecrate'] },
  { label: 'Occult Scopers', names: ['scope_sanctum', 'scope_bloodline', 'scope_covenant', 'scope_relic', 'bind_ritualist'] },
  { label: 'Divination', names: ['divine_entity', 'divine_measure', 'divine_tie'] },
];

const QUICK_CONCEPTS_BY_LEXICON = {
  'ogmr.core.v1': ['hold', 'pulse_repeat', 'split_echo'],
  'ogmr.physical.v1': ['manifest', 'projectile', 'area_polygon', 'barrier', 'scatter'],
  'ogmr.alchemy.v1': ['manifest', 'projectile', 'area_polygon', 'imbue', 'catalyze'],
  'ogmr.social.v1': ['express', 'propagate', 'scope_faction', 'forge_pact', 'sense_measure'],
  'ogmr.occult.v1': ['channel', 'walk_bloodline', 'ward', 'scope_sanctum', 'divine_entity'],
};

function defaultMeasureForLexiconId(lexId) {
  if (lexId === 'ogmr.social.v1') return 'attention';
  if (lexId === 'ogmr.occult.v1') return 'spirit';
  if (lexId === 'ogmr.core.v1') return null;
  return 'mana';
}

function shortLexName(lexId) {
  if (!lexId) return 'core';
  const m = /^ogmr\.([^.]+)\.v\d+$/i.exec(String(lexId));
  return m ? m[1] : String(lexId);
}

const DYADIC_SCALE = 1048576; // 2^20 exact IEEE-754 dyadic grid for interactive sliders

const makeDict = () => Object.create(null);
const hasOwn = (obj, key) => Boolean(obj && typeof obj === 'object' && Object.prototype.hasOwnProperty.call(obj, key));
const getOwn = (obj, key) => (hasOwn(obj, key) ? obj[key] : undefined);
const setOwn = (obj, key, val) => {
  Object.defineProperty(obj, key, {
    value: val,
    enumerable: true,
    writable: true,
    configurable: true,
  });
  return obj;
};

function reviveNullProtoDicts(val) {
  if (Array.isArray(val)) {
    for (let i = 0; i < val.length; i++) reviveNullProtoDicts(val[i]);
    return val;
  }
  if (val && typeof val === 'object') {
    if (hasOwn(val, 'subgraphs') && val.subgraphs && typeof val.subgraphs === 'object' && !Array.isArray(val.subgraphs)) {
      const d = makeDict();
      for (const k of Object.keys(val.subgraphs)) {
        setOwn(d, k, reviveNullProtoDicts(getOwn(val.subgraphs, k)));
      }
      val.subgraphs = d;
    }
    if (Array.isArray(val.nodes)) {
      for (const nd of val.nodes) {
        if (nd && typeof nd === 'object' && hasOwn(nd, 'params') && nd.params && typeof nd.params === 'object' && !Array.isArray(nd.params)) {
          const pd = makeDict();
          for (const pk of Object.keys(nd.params)) {
            setOwn(pd, pk, getOwn(nd.params, pk));
          }
          nd.params = pd;
        }
      }
    }
    if (Array.isArray(val.instances)) reviveNullProtoDicts(val.instances);
    if (Array.isArray(val.channels)) reviveNullProtoDicts(val.channels);
  }
  return val;
}

const clone = (x) => reviveNullProtoDicts(JSON.parse(JSON.stringify(x)));
const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
const r3 = (v) => Math.round(v * 1000) / 1000;
const r4 = (v) => Math.round(v * 10000) / 10000;

function esc(str) {
  return String(str ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

function dyadicFloor(x) {
  if (!Number.isFinite(x) || x <= 0) return 0;
  return Math.floor(Math.min(1, x) * DYADIC_SCALE) / DYADIC_SCALE;
}

function fmtBw(bw) {
  if (bw === null || bw === undefined || !Number.isFinite(bw) || bw <= 0 || bw >= 1e100) return '∞';
  return bw >= 100 ? `${Math.round(bw)}/s` : `${r3(bw)}/s`;
}

function fmtPct(w) {
  const pct = (w ?? 1) * 100;
  if (pct > 0 && pct < 1) return '<1%';
  return `${Math.round(pct)}%`;
}

function normalizeExitName(exit) {
  if (typeof exit === 'number') return EXIT_INDEX_TO_NAME[exit] ?? 'none';
  if (exit === 'flow' || exit === 'match' || exit === 'rest' || exit === 'none') return exit;
  return 'none';
}

function uniqueKey(base, existingSet) {
  const cleanBase = String(base || 'item').replace(/[^a-zA-Z0-9_.:-]/g, '_') || 'item';
  if (!existingSet.has(cleanBase)) return cleanBase;
  let k = 2;
  while (existingSet.has(`${cleanBase}_${k}`)) k++;
  return `${cleanBase}_${k}`;
}

function pickCaptureFreeKey(baseName, isCandidateAllowed, { preserveExact = false } = {}) {
  const raw = String(baseName ?? '');
  if (preserveExact && raw.length > 0 && isCandidateAllowed(raw)) return raw;
  const cleanBase = (raw || 'item').replace(/[^a-zA-Z0-9_.:-]/g, '_') || 'item';
  if (isCandidateAllowed(cleanBase)) return cleanBase;
  let k = 2;
  while (!isCandidateAllowed(`${cleanBase}_${k}`)) k++;
  return `${cleanBase}_${k}`;
}

function samePath(a, b) {
  if (!a || !b || a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function isPrefixPath(prefix, full) {
  if (!prefix || !full || prefix.length > full.length) return false;
  for (let i = 0; i < prefix.length; i++) if (prefix[i] !== full[i]) return false;
  return true;
}

/* ========================================================================= */
/* Shared Path-Scoped Addressing Helpers (Matching `lexicons-api.ts`)        */
/* ========================================================================= */

export function scopePathKey(scopePath) {
  return !scopePath || scopePath.length === 0 ? 'root' : `sub:${JSON.stringify(scopePath)}`;
}

function parseScopePathKey(key) {
  if (key === 'root') return [];
  if (typeof key === 'string' && key.startsWith('sub:')) {
    try {
      const parsed = JSON.parse(key.slice(4));
      if (Array.isArray(parsed)) return parsed;
    } catch { /* ignore malformed key */ }
  }
  return null;
}

export function makeNodeDefKey(scopePath, nodeIdx0) {
  return !scopePath || scopePath.length === 0
    ? `node:${nodeIdx0 + 1}`
    : `sub:${JSON.stringify(scopePath)}:${nodeIdx0 + 1}`;
}

export function makeInstCardKey(scopePath, instIdx0) {
  return !scopePath || scopePath.length === 0
    ? `inst:${instIdx0 + 1}`
    : `sub:${JSON.stringify(scopePath)}:inst:${instIdx0 + 1}`;
}

export function makeWireKey(scopePath, chIdx0) {
  return !scopePath || scopePath.length === 0
    ? `root:ch:${chIdx0 + 1}`
    : `sub:${JSON.stringify(scopePath)}:ch:${chIdx0 + 1}`;
}

/**
 * Canonical OGMR v1.0.0 automatic-IN predicate (matching Core `computeCanonicalAutoInNodes`):
 * a flattened node is an automatic `IN` entry iff it has no concept and zero total incoming edges.
 */
export function isAutoInNode(node, totalIncomingEdgeCount) {
  const hasConcept = typeof node?.concept === 'string' && node.concept.length > 0;
  return !hasConcept && totalIncomingEdgeCount === 0;
}

export function isInstEndpoint(ep) {
  return Boolean(ep && typeof ep === 'object' && 'instance' in ep && 'node' in ep);
}

export function resolveNodeIndex(scope, ref) {
  if (!scope?.nodes?.length) return -1;
  if (typeof ref === 'number') {
    const idx = Math.trunc(ref) - 1;
    return idx >= 0 && idx < scope.nodes.length ? idx : -1;
  }
  if (typeof ref === 'string') {
    return scope.nodes.findIndex((n) => n.name === ref);
  }
  return -1;
}

export function nodeRefOf(scope, idx) {
  const n = scope?.nodes?.[idx];
  return n?.name ? n.name : idx + 1;
}

export function nodeLabelOf(scope, idx) {
  const n = scope?.nodes?.[idx];
  return n?.name ? n.name : `#${idx + 1}`;
}

export function resolveInstIndex(scope, ref) {
  if (!scope?.instances?.length) return -1;
  if (typeof ref === 'number') {
    const idx = Math.trunc(ref) - 1;
    return idx >= 0 && idx < scope.instances.length ? idx : -1;
  }
  if (typeof ref === 'string') {
    return scope.instances.findIndex((inst) => inst.name === ref);
  }
  return -1;
}

export function instRefOf(scope, idx) {
  const inst = scope?.instances?.[idx];
  return inst?.name ? inst.name : idx + 1;
}

export function instLabelOf(scope, idx) {
  const inst = scope?.instances?.[idx];
  return inst?.name ? inst.name : `I${idx + 1}`;
}

/* ========================================================================= */
/* Schema Normalization, Strict Cleaning & Recursive Canonicalization        */
/* ========================================================================= */

function cleanLocalRef(ref) {
  if (typeof ref === 'number') return Math.max(1, Math.trunc(ref));
  if (typeof ref === 'string') return ref.length > 0 ? ref : 1;
  return 1;
}

function cleanEndpoint(ep) {
  if (isInstEndpoint(ep)) {
    return {
      instance: cleanLocalRef(ep.instance),
      node: cleanLocalRef(ep.node),
    };
  }
  return cleanLocalRef(ep);
}

function normalizeScopeInPlace(scope, depth = 0, fallbackMeasure = 'mana') {
  if (!scope || typeof scope !== 'object') return;
  if (!scope.subgraphs || typeof scope.subgraphs !== 'object' || Array.isArray(scope.subgraphs)) {
    scope.subgraphs = makeDict();
  }
  if (!Array.isArray(scope.nodes)) scope.nodes = [];
  if (!Array.isArray(scope.instances)) scope.instances = [];
  if (!Array.isArray(scope.channels)) scope.channels = [];

  for (const n of scope.nodes) {
    if (!n || typeof n !== 'object') continue;
    if (n.concept === undefined) n.concept = null;
    if (n.measure === undefined) n.measure = null;
    if (n.threshold === undefined || !Number.isFinite(n.threshold) || n.threshold < 0) n.threshold = 0;
    if (n.leak === undefined || !Number.isFinite(n.leak) || n.leak < 0) n.leak = 0;
    if (!n.concept) {
      delete n.params;
    } else if (n.params && typeof n.params === 'object' && !Array.isArray(n.params)) {
      const pDict = makeDict();
      for (const pk of Object.keys(n.params)) {
        setOwn(pDict, pk, getOwn(n.params, pk));
      }
      n.params = pDict;
    }
  }

  scope.instances = scope.instances
    .filter((inst) => inst && typeof inst === 'object' && typeof inst.graph === 'string' && inst.graph.length > 0)
    .map((inst) => {
      const out = { graph: inst.graph };
      if (typeof inst.name === 'string' && inst.name.length > 0) out.name = inst.name;
      return out;
    });

  if (depth < MAX_SUBGRAPH_DEPTH) {
    const cleanSubs = makeDict();
    for (const k of Object.keys(scope.subgraphs)) {
      const child = getOwn(scope.subgraphs, k);
      if (typeof k !== 'string' || k.length === 0 || !child || typeof child !== 'object' || Array.isArray(child)) continue;
      // Choice 2A: inline subgraphs omit redundant `format` and `lexicon`.
      delete child.format;
      delete child.lexicon;
      normalizeScopeInPlace(child, depth + 1, fallbackMeasure);
      setOwn(cleanSubs, k, child);
    }
    scope.subgraphs = cleanSubs;
  }

  if (scope.nodes.length === 0 && scope.instances.length === 0) {
    scope.nodes.push({ name: 'in', measure: fallbackMeasure, concept: null, threshold: 0, leak: 0 });
  }

  for (const ch of scope.channels) {
    if (!ch || typeof ch !== 'object') continue;
    ch.from = cleanEndpoint(ch.from);
    ch.to = cleanEndpoint(ch.to);
    if (ch.exit !== undefined) ch.exit = normalizeExitName(ch.exit);
    if (ch.weight === undefined || !Number.isFinite(ch.weight)) ch.weight = 1;
    if (ch.bandwidth === undefined || ch.bandwidth === 0) ch.bandwidth = null;
  }
}

function resolveFlattenedNodeAt(sub, ref, enclosingScopes, depth = 0, visiting = new Set()) {
  if (!sub || depth > MAX_SUBGRAPH_DEPTH) return null;
  const direct = sub.nodes ?? [];
  if (typeof ref === 'string') {
    const ni = resolveNodeIndex(sub, ref);
    return ni >= 0 ? direct[ni] : null;
  }
  if (typeof ref === 'number') {
    const targetIdx0 = Math.trunc(ref) - 1;
    if (targetIdx0 < 0) return null;
    if (targetIdx0 < direct.length) return direct[targetIdx0];
    let offset = direct.length;
    const curScopes = [sub.subgraphs ?? makeDict(), ...enclosingScopes];
    for (const inst of sub.instances ?? []) {
      let foundIdx = -1;
      let target = null;
      for (let s = 0; s < curScopes.length; s++) {
        if (hasOwn(curScopes[s], inst.graph)) {
          foundIdx = s;
          target = getOwn(curScopes[s], inst.graph);
          break;
        }
      }
      if (!target || visiting.has(target)) continue;
      visiting.add(target);
      const countAndFind = (sc, enc, d) => {
        if (!sc || d > MAX_SUBGRAPH_DEPTH) return [];
        const list = [...(sc.nodes ?? [])];
        const nextEnc = [sc.subgraphs ?? makeDict(), ...enc];
        for (const ci of sc.instances ?? []) {
          let fi = -1;
          let t = null;
          for (let s = 0; s < nextEnc.length; s++) {
            if (hasOwn(nextEnc[s], ci.graph)) {
              fi = s;
              t = getOwn(nextEnc[s], ci.graph);
              break;
            }
          }
          if (!t || visiting.has(t)) continue;
          visiting.add(t);
          list.push(...countAndFind(t, nextEnc.slice(fi), d + 1));
          visiting.delete(t);
        }
        return list;
      };
      const childFlat = countAndFind(target, curScopes.slice(foundIdx), depth + 1);
      visiting.delete(target);
      if (targetIdx0 < offset + childFlat.length) {
        return childFlat[targetIdx0 - offset];
      }
      offset += childFlat.length;
    }
  }
  return null;
}

function fixChannelExitsRecursive(scope, enclosingScopes, depth = 0) {
  if (!scope || depth > MAX_SUBGRAPH_DEPTH) return;
  const curScopes = [scope.subgraphs ?? makeDict(), ...enclosingScopes];
  for (const k of Object.keys(scope.subgraphs ?? {})) {
    fixChannelExitsRecursive(getOwn(scope.subgraphs, k), curScopes, depth + 1);
  }
  for (const ch of scope.channels ?? []) {
    if (ch.exit) continue;
    let hasConcept = false;
    if (isInstEndpoint(ch.from)) {
      const ii = resolveInstIndex(scope, ch.from.instance);
      const gName = ii >= 0 ? scope.instances[ii]?.graph : null;
      let foundIdx = -1;
      let targetSub = null;
      if (gName) {
        for (let s = 0; s < curScopes.length; s++) {
          if (hasOwn(curScopes[s], gName)) {
            foundIdx = s;
            targetSub = getOwn(curScopes[s], gName);
            break;
          }
        }
      }
      if (targetSub) {
        const srcNode = resolveFlattenedNodeAt(targetSub, ch.from.node, curScopes.slice(foundIdx), depth + 1);
        hasConcept = Boolean(srcNode?.concept);
      }
    } else {
      const ni = resolveNodeIndex(scope, ch.from);
      hasConcept = Boolean(ni >= 0 && scope.nodes?.[ni]?.concept);
    }
    ch.exit = hasConcept ? 'rest' : 'none';
  }
}

/**
 * Ensures an arbitrary `V1GraphDoc` has mutable recursive `subgraphs`, `nodes`,
 * `instances`, and `channels` structures normalized for safe in-memory editing
 * while preserving all valid non-empty identifiers verbatim.
 */
export function normalizeGraphDoc(raw, fallbackLexicon = DEFAULT_LEXICON_ID) {
  const doc = clone(raw && typeof raw === 'object' && !Array.isArray(raw) ? raw : {});
  doc.format = 'ogmr-graph/1.0.0';
  if (typeof doc.lexicon === 'string' && doc.lexicon.length > 0) {
    // Preserve exact non-empty lexicon identifier verbatim.
  } else if (doc.lexicon === undefined && (!raw || Object.keys(raw).length === 0)) {
    doc.lexicon = fallbackLexicon;
  } else if (typeof doc.lexicon !== 'string' || doc.lexicon.length === 0) {
    delete doc.lexicon;
  }
  normalizeScopeInPlace(doc, 0, defaultMeasureForLexiconId(doc.lexicon || fallbackLexicon));
  fixChannelExitsRecursive(doc, [], 0);
  return doc;
}

function cleanNodeDoc(n) {
  const nOut = {};
  if (typeof n.name === 'string' && n.name.length > 0) nOut.name = n.name;
  if (n.measure !== undefined) {
    nOut.measure = typeof n.measure === 'string' && n.measure.length > 0 ? n.measure : null;
  }
  if (n.concept !== undefined) {
    nOut.concept = typeof n.concept === 'string' && n.concept.length > 0 ? n.concept : null;
  }
  if (typeof n.threshold === 'number' && Number.isFinite(n.threshold) && n.threshold >= 0) {
    nOut.threshold = n.threshold;
  }
  if (typeof n.leak === 'number' && Number.isFinite(n.leak) && n.leak >= 0) {
    nOut.leak = n.leak;
  }
  if (typeof nOut.concept === 'string' && nOut.concept.length > 0 && n.params !== undefined) {
    if (Array.isArray(n.params)) {
      nOut.params = n.params.map((v) => (Number.isFinite(v) ? v : 0));
    } else if (n.params && typeof n.params === 'object') {
      const pObj = makeDict();
      for (const pk of Object.keys(n.params)) {
        const pv = getOwn(n.params, pk);
        if (pk.length > 0 && Number.isFinite(pv)) setOwn(pObj, pk, pv);
      }
      nOut.params = pObj;
    }
  }
  return nOut;
}

function cleanChannelDoc(c) {
  const cOut = {
    from: cleanEndpoint(c.from),
    to: cleanEndpoint(c.to),
  };
  if (c.exit !== undefined) cOut.exit = normalizeExitName(c.exit);
  if (typeof c.weight === 'number' && Number.isFinite(c.weight)) {
    cOut.weight = clamp(c.weight, 0, 1);
  }
  if (c.bandwidth !== undefined) {
    cOut.bandwidth =
      typeof c.bandwidth === 'number' && Number.isFinite(c.bandwidth) && c.bandwidth > 0
        ? c.bandwidth
        : null;
  }
  return cOut;
}

function toSchemaCleanScope(scope, isRoot, depth = 0, fallbackMeasure = 'mana') {
  const out = {};
  if (isRoot) out.format = 'ogmr-graph/1.0.0';
  if (typeof scope.id === 'string' && scope.id.length > 0) out.id = scope.id;
  if (typeof scope.doc === 'string' && scope.doc.length > 0) out.doc = scope.doc;
  // Choice 2A: keep optional `lexicon` on root only; omit on inline subgraphs.
  if (isRoot && typeof scope.lexicon === 'string' && scope.lexicon.length > 0) {
    out.lexicon = scope.lexicon;
  }

  const nextFallbackMeasure = isRoot
    ? defaultMeasureForLexiconId(scope.lexicon || DEFAULT_LEXICON_ID)
    : fallbackMeasure;

  if (depth < MAX_SUBGRAPH_DEPTH && scope.subgraphs && typeof scope.subgraphs === 'object') {
    const subs = makeDict();
    for (const k of Object.keys(scope.subgraphs)) {
      const child = getOwn(scope.subgraphs, k);
      if (typeof k !== 'string' || k.length === 0 || !child || typeof child !== 'object') continue;
      setOwn(subs, k, toSchemaCleanScope(child, false, depth + 1, nextFallbackMeasure));
    }
    if (Object.keys(subs).length > 0) out.subgraphs = subs;
  }

  const nodes = (scope.nodes ?? []).map(cleanNodeDoc);
  const instances = (scope.instances ?? [])
    .filter((inst) => inst && typeof inst.graph === 'string' && inst.graph.length > 0)
    .map((inst) => {
      const iOut = { graph: inst.graph };
      if (typeof inst.name === 'string' && inst.name.length > 0) iOut.name = inst.name;
      return iOut;
    });

  if (nodes.length > 0) out.nodes = nodes;
  if (instances.length > 0) out.instances = instances;
  if (nodes.length === 0 && instances.length === 0) {
    out.nodes = [{ name: 'in', measure: nextFallbackMeasure, concept: null, threshold: 0, leak: 0 }];
  }

  const channels = (scope.channels ?? []).map(cleanChannelDoc);
  if (channels.length > 0) out.channels = channels;

  return out;
}

/**
 * Emits a strict Draft 2020-12 schema-clean `ogmr-graph/1.0.0` copy (`additionalProperties: false`)
 * matching `spec/schemas/graph.schema.json`, preserving all valid identifiers verbatim.
 */
export function toSchemaCleanGraph(doc) {
  return toSchemaCleanScope(doc ?? {}, true, 0);
}

/**
 * Builds a complete lexical resolution table mapping every `(scopePathKey, instIdx)` across
 * the document tree to its exact resolved target definition `(ownerPath, targetName)`.
 */
function buildLexicalResolutionMap(rootDoc) {
  const resMap = new Map();
  const walk = (scope, scPath, enclosingFrames, depth) => {
    if (!scope || typeof scope !== 'object' || depth > MAX_SUBGRAPH_DEPTH) return;
    const curFrames = [{ path: scPath, subgraphs: scope.subgraphs ?? makeDict() }, ...enclosingFrames];
    const entries = [];
    for (const inst of scope.instances ?? []) {
      const gName = inst?.graph;
      let resolved = null;
      if (typeof gName === 'string' && gName.length > 0) {
        for (const frame of curFrames) {
          if (hasOwn(frame.subgraphs, gName)) {
            resolved = {
              resolved: true,
              ownerPath: frame.path,
              targetName: gName,
              defPath: [...frame.path, gName],
            };
            break;
          }
        }
      }
      entries.push(resolved ?? { resolved: false, ownerPath: null, targetName: gName ?? '', defPath: null });
    }
    resMap.set(scopePathKey(scPath), entries);
    for (const k of Object.keys(scope.subgraphs ?? {})) {
      walk(getOwn(scope.subgraphs, k), [...scPath, k], curFrames, depth + 1);
    }
  };
  walk(rootDoc, [], [], 0);
  return resMap;
}

function getScopeObjectAtPath(rootDoc, scPath) {
  if (!rootDoc || typeof rootDoc !== 'object') return null;
  let cur = rootDoc;
  for (const seg of scPath ?? []) {
    const next = getOwn(cur?.subgraphs, seg);
    if (!next || typeof next !== 'object') return null;
    cur = next;
  }
  return cur;
}

/**
 * Checks whether defining a subgraph named `candName` directly inside `scopePath`
 * would lexically capture ANY existing instance reference in `scopePath` or any
 * descendant scope that currently resolves to an enclosing outer definition named `candName`.
 */
function wouldDefinitionCaptureOuterRef(rootDoc, scopePath, candName, resMap) {
  const rootScope = getScopeObjectAtPath(rootDoc, scopePath);
  if (!rootScope) return false;
  let captured = false;
  const walk = (sc, curPath, depth) => {
    if (!sc || captured || depth > MAX_SUBGRAPH_DEPTH) return;
    const entries = resMap.get(scopePathKey(curPath)) ?? [];
    for (const entry of entries) {
      if (entry.resolved && entry.targetName === candName && entry.ownerPath.length < scopePath.length) {
        captured = true;
        return;
      }
    }
    for (const k of Object.keys(sc.subgraphs ?? {})) {
      walk(getOwn(sc.subgraphs, k), [...curPath, k], depth + 1);
      if (captured) return;
    }
  };
  walk(rootScope, scopePath, 0);
  return captured;
}

/**
 * Checks whether rewriting a reference at `refScopePath` (inside `ownerScope` at `ownerPath`)
 * to `candName` would be intercepted/shadowed by any intermediate or local subgraph named
 * `candName` along `(ownerPath .. refScopePath]` inclusive.
 */
function isNameShadowedAlongPath(ownerScope, ownerPath, refScopePath, candName) {
  let cur = ownerScope;
  for (let i = ownerPath.length; i < refScopePath.length; i++) {
    cur = getOwn(cur?.subgraphs, refScopePath[i]);
    if (!cur) return true;
    if (hasOwn(cur.subgraphs, candName)) return true;
  }
  return false;
}

/**
 * Computes a structural canonical signature for subgraph `sub` at `subPath` using resolved
 * target definition identities rather than raw unresolved `"graph"` names.
 */
function buildResolvedCanonicalSignature(sub, subPath, resMap, curPath = subPath, depth = 0) {
  if (!sub || typeof sub !== 'object' || depth > MAX_SUBGRAPH_DEPTH) return null;
  const out = {};

  const nodes = (sub.nodes ?? []).map(cleanNodeDoc);
  if (nodes.length > 0) out.nodes = nodes;

  const instResList = resMap.get(scopePathKey(curPath)) ?? [];
  const instances = (sub.instances ?? [])
    .map((inst, idx) => {
      if (!inst || typeof inst.graph !== 'string' || inst.graph.length === 0) return null;
      const target = instResList[idx];
      let targetSig;
      if (target?.resolved) {
        if (isPrefixPath(subPath, target.ownerPath)) {
          targetSig = {
            kind: 'internal',
            relOwnerPath: target.ownerPath.slice(subPath.length),
            targetName: target.targetName,
          };
        } else {
          targetSig = {
            kind: 'external',
            ownerPath: target.ownerPath,
            targetName: target.targetName,
          };
        }
      } else {
        targetSig = { kind: 'unresolved', graph: inst.graph };
      }
      const item = { target: targetSig };
      if (typeof inst.name === 'string' && inst.name.length > 0) item.name = inst.name;
      return item;
    })
    .filter(Boolean);
  if (instances.length > 0) out.instances = instances;

  const channels = (sub.channels ?? []).map(cleanChannelDoc);
  if (channels.length > 0) out.channels = channels;

  const subKeys = Object.keys(sub.subgraphs ?? {}).sort();
  if (subKeys.length > 0) {
    const subsOut = makeDict();
    for (const k of subKeys) {
      setOwn(
        subsOut,
        k,
        buildResolvedCanonicalSignature(
          getOwn(sub.subgraphs, k),
          subPath,
          resMap,
          [...curPath, k],
          depth + 1,
        ),
      );
    }
    out.subgraphs = subsOut;
  }

  return out;
}

function canonicalizeScopeInPlace(rootDoc, scope, scPath, depth = 0) {
  if (!scope || depth > MAX_SUBGRAPH_DEPTH) return 0;
  let removed = 0;

  // 1. Canonicalize nested subgraphs bottom-up first.
  for (const k of Object.keys(scope.subgraphs ?? {})) {
    removed += canonicalizeScopeInPlace(rootDoc, getOwn(scope.subgraphs, k), [...scPath, k], depth + 1);
  }

  const initialKeys = Object.keys(scope.subgraphs ?? {});
  if (initialKeys.length === 0) return removed;

  // 2. Remove genuinely unreferenced sibling subgraphs at `scPath` using exact lexical resolution.
  let resMap = buildLexicalResolutionMap(rootDoc);
  const used = new Set();
  for (const entry of resMap.get(scopePathKey(scPath)) ?? []) {
    if (entry.resolved && samePath(entry.ownerPath, scPath)) {
      used.add(entry.targetName);
    }
  }
  const markReferencedInSubtree = (curSc, curPath, d) => {
    if (!curSc || d > MAX_SUBGRAPH_DEPTH) return;
    for (const entry of resMap.get(scopePathKey(curPath)) ?? []) {
      if (entry.resolved && samePath(entry.ownerPath, scPath)) {
        used.add(entry.targetName);
      }
    }
    for (const ck of Object.keys(curSc.subgraphs ?? {})) {
      markReferencedInSubtree(getOwn(curSc.subgraphs, ck), [...curPath, ck], d + 1);
    }
  };
  let grew = true;
  while (grew) {
    grew = false;
    for (const k of [...used]) {
      const sub = getOwn(scope.subgraphs, k);
      if (!sub) continue;
      const before = used.size;
      markReferencedInSubtree(sub, [...scPath, k], depth + 1);
      if (used.size > before) grew = true;
    }
  }
  for (const k of initialKeys) {
    if (!used.has(k)) {
      delete scope.subgraphs[k];
      removed++;
    }
  }

  // 3. Lexical-capture-safe deduplication of structurally identical used sibling subgraphs.
  let mergedAny = true;
  while (mergedAny) {
    mergedAny = false;
    resMap = buildLexicalResolutionMap(rootDoc);
    const subKeysNow = Object.keys(scope.subgraphs ?? {});
    if (subKeysNow.length < 2) break;

    const refSitesByKey = new Map();
    for (const k of subKeysNow) refSitesByKey.set(k, []);
    const collectSites = (curSc, curPath, d) => {
      if (!curSc || d > MAX_SUBGRAPH_DEPTH) return;
      const entries = resMap.get(scopePathKey(curPath)) ?? [];
      entries.forEach((entry, instIdx) => {
        if (entry.resolved && samePath(entry.ownerPath, scPath) && refSitesByKey.has(entry.targetName)) {
          refSitesByKey.get(entry.targetName).push({
            refScopePath: curPath,
            refScope: curSc,
            instIdx,
          });
        }
      });
      for (const ck of Object.keys(curSc.subgraphs ?? {})) {
        collectSites(getOwn(curSc.subgraphs, ck), [...curPath, ck], d + 1);
      }
    };
    collectSites(scope, scPath, 0);

    // Verify that at EVERY reference site of `(scPath, fromKey)`, looking up `intoKey`
    // lexically resolves to `(scPath, intoKey)` (no shadowing `intoKey` between `scPath` and `refScopePath`).
    const isCaptureFree = (fromKey, intoKey) => {
      const sites = refSitesByKey.get(fromKey) ?? [];
      for (const { refScopePath } of sites) {
        if (isNameShadowedAlongPath(scope, scPath, refScopePath, intoKey)) {
          return false;
        }
      }
      return true;
    };

    const sigToReps = new Map();
    for (const k of subKeysNow) {
      const sub = getOwn(scope.subgraphs, k);
      const sigObj = buildResolvedCanonicalSignature(sub, [...scPath, k], resMap);
      const sig = JSON.stringify(sigObj);
      const reps = sigToReps.get(sig);
      if (!reps) {
        sigToReps.set(sig, [k]);
        continue;
      }
      const safeTarget = reps.find((repKey) => isCaptureFree(k, repKey));
      if (safeTarget) {
        for (const { refScope, instIdx } of refSitesByKey.get(k) ?? []) {
          refScope.instances[instIdx].graph = safeTarget;
        }
        delete scope.subgraphs[k];
        removed++;
        mergedAny = true;
        break;
      } else {
        // Retain `k` intact so lexical shadowing semantics remain 100% preserved.
        reps.push(k);
      }
    }
  }

  return removed;
}

/**
 * Recursively deduplicates structurally identical inline `subgraphs` and removes
 * unreferenced `subgraphs` across all nesting levels while guaranteeing zero lexical capture.
 */
export function canonicalizeGraphDoc(doc) {
  const clean = normalizeGraphDoc(doc);
  const removedSubgraphs = canonicalizeScopeInPlace(clean, clean, [], 0);
  return { graph: toSchemaCleanGraph(clean), removedSubgraphs };
}

/* ========================================================================= */
/* Unified Blueprint Editor                                                  */
/* ========================================================================= */

export class BlueprintEditor {
  constructor(opts) {
    this.viewport = opts.viewport;
    this.worldEl = opts.worldEl;
    this.wiresSvg = opts.wiresSvg;
    this.nodesEl = opts.nodesEl;
    this.inspectorEl = opts.inspectorEl;
    this.addbarEl = opts.addbarEl;
    this.scopeNavEl = opts.scopeNavEl;
    this.defPillsEl = opts.defPillsEl;
    this.lexSelectEl = opts.lexSelectEl;
    this.ctxMenuEl = opts.ctxMenuEl;
    this.onChange = opts.onChange;
    this.onScopeChange = opts.onScopeChange ?? (() => {});
    this.onLexiconChange = opts.onLexiconChange ?? (() => {});
    this.onNotify = opts.onNotify ?? (() => {});
    this.onOpenPresetPicker = opts.onOpenPresetPicker ?? (() => {});

    this.lexiconRegistry = makeDict();
    this.worldLexiconMap = makeDict();
    this.activeLexiconId = DEFAULT_LEXICON_ID;
    this.lexicon = null;
    this.measureList = [];
    this.conceptList = [];
    this.conceptMap = new Map();
    this.routes = {};

    this.graph = null;
    this.inspection = null;

    /** Active definition scope path (`[]` = root graph, `["mid_0", "shell_0"]` = nested subgraph). */
    this.scopePath = [];
    /** Active selection: `{ kind: 'node'|'inst'|'channel', index }` within `this.scopePath`. */
    this.selection = null;

    this.views = new Map();
    this.positions = new Map();
    this.undoStack = [];

    this.draggingCard = null;
    this.panning = null;
    this.wireDrag = null;

    this.bindViewportEvents();
  }

  /* ========================================================================= */
  /* Lexicon & Scope Lookup                                                    */
  /* ========================================================================= */

  setLexiconRegistry(lexRegistryPayload, preferredLexiconId = null) {
    if (!this.lexiconRegistry) this.lexiconRegistry = makeDict();
    if (!this.worldLexiconMap) this.worldLexiconMap = makeDict();
    const payload = lexRegistryPayload && typeof lexRegistryPayload === 'object' ? lexRegistryPayload : {};

    if (payload.worldLexicon && typeof payload.worldLexicon === 'object') {
      for (const wk of Object.keys(payload.worldLexicon)) {
        setOwn(this.worldLexiconMap, wk, getOwn(payload.worldLexicon, wk));
      }
    }

    if (payload.lexicons && typeof payload.lexicons === 'object') {
      if (Array.isArray(payload.lexicons)) {
        for (const item of payload.lexicons) {
          if (item && typeof item === 'object') {
            const id = item.id || DEFAULT_LEXICON_ID;
            setOwn(this.lexiconRegistry, id, item);
          }
        }
      } else {
        for (const key of Object.keys(payload.lexicons)) {
          const item = getOwn(payload.lexicons, key);
          if (item && typeof item === 'object') {
            const id = item.id || key;
            setOwn(this.lexiconRegistry, id, item);
          }
        }
      }
    } else if (payload.measures || payload.concepts) {
      const id = payload.id || DEFAULT_LEXICON_ID;
      setOwn(this.lexiconRegistry, id, payload);
    }

    const keys = Object.keys(this.lexiconRegistry);
    const chosenId =
      (preferredLexiconId && hasOwn(this.lexiconRegistry, preferredLexiconId) && preferredLexiconId)
      || (this.graph?.lexicon && hasOwn(this.lexiconRegistry, this.graph.lexicon) && this.graph.lexicon)
      || (payload.default && hasOwn(this.lexiconRegistry, payload.default) && payload.default)
      || (payload.id && hasOwn(this.lexiconRegistry, payload.id) && payload.id)
      || keys[0]
      || DEFAULT_LEXICON_ID;

    const activeLex = getOwn(this.lexiconRegistry, chosenId) ?? payload;
    this._activateLexicon(activeLex);
    this._refreshLexiconDropdown();
  }

  setLexicon(lexData) {
    if (!this.lexiconRegistry) this.lexiconRegistry = makeDict();
    if (lexData?.lexicons && typeof lexData.lexicons === 'object') {
      this.setLexiconRegistry(lexData);
      return;
    }
    const lex = lexData && typeof lexData === 'object' ? lexData : {};
    const lexId = lex.id || DEFAULT_LEXICON_ID;
    setOwn(this.lexiconRegistry, lexId, lex);
    this._activateLexicon(lex);
    this._refreshLexiconDropdown();
  }

  selectLexicon(lexId, { updateGraph = false } = {}) {
    if (!this.lexiconRegistry) this.lexiconRegistry = makeDict();
    const target = lexId ? getOwn(this.lexiconRegistry, lexId) : null;
    if (target) {
      this._activateLexicon(target);
      this._refreshLexiconDropdown();
    }
    if (updateGraph && this.graph) {
      if (lexId) this.graph.lexicon = lexId;
      else delete this.graph.lexicon;
    }
    if (this.graph) this.render();
  }

  _activateLexicon(lex) {
    const src = lex && typeof lex === 'object' ? lex : {};
    this.lexicon = src;
    this.activeLexiconId = src.id || DEFAULT_LEXICON_ID;
    this.measureList = (src.measures ?? []).map((m) => (
      typeof m === 'string'
        ? { id: m, name: m }
        : { id: m.id ?? m.name, name: m.name ?? String(m.id), color: m.color, doc: m.doc }
    ));
    this.conceptList = (src.concepts ?? []).map((c) => {
      const cName = c.name ?? String(c.id);
      const fallbackFloors = getOwn(DISCRETE_FLOOR_FALLBACK, cName) ?? [];
      return {
        id: c.id ?? cName,
        name: cName,
        allowedMeasures: c.allowedMeasures ?? [],
        doc: c.doc ?? '',
        params: (c.params ?? []).map((p) => {
          const pName = p.name ?? 'p';
          return {
            name: pName,
            min: Number.isFinite(p.min) ? p.min : 0,
            max: Number.isFinite(p.max) ? p.max : 100,
            defaultValue: p.defaultValue ?? p.default,
            discreteFloor: typeof p.discreteFloor === 'boolean'
              ? p.discreteFloor
              : fallbackFloors.includes(pName),
            doc: p.doc ?? '',
          };
        }),
      };
    });
    this.conceptMap.clear();
    for (const c of this.conceptList) this.conceptMap.set(c.name, c);
    this.routes = src.routes ?? {};
  }

  _refreshLexiconDropdown() {
    if (!this.lexSelectEl) return;
    if (!this.lexiconRegistry) this.lexiconRegistry = makeDict();
    const regKeys = Object.keys(this.lexiconRegistry);
    const ordered = [];
    for (const id of LEXICON_ORDER) {
      if (hasOwn(this.lexiconRegistry, id)) ordered.push(id);
    }
    for (const id of regKeys) {
      if (!ordered.includes(id)) ordered.push(id);
    }
    if (ordered.length === 0) {
      ordered.push(this.activeLexiconId || DEFAULT_LEXICON_ID);
    }
    const graphLex = this.graph?.lexicon ?? '';
    if (graphLex && !ordered.includes(graphLex)) {
      ordered.push(graphLex);
    }

    this.lexSelectEl.innerHTML = ordered
      .map((id) => `<option value="${esc(id)}">${esc(id)}</option>`)
      .join('') + '<option value="">(omit lexicon)</option>';
    this.lexSelectEl.value = this.graph ? graphLex : (this.activeLexiconId || ordered[0]);
    this.lexSelectEl.onchange = () => {
      if (!this.graph) return;
      this.pushUndo();
      const nextLex = this.lexSelectEl.value;
      if (nextLex) {
        this.graph.lexicon = nextLex;
        if (hasOwn(this.lexiconRegistry, nextLex)) {
          this._activateLexicon(getOwn(this.lexiconRegistry, nextLex));
        }
      } else {
        delete this.graph.lexicon;
      }
      this.onLexiconChange?.(nextLex);
      this.emitChange();
      this.render();
    };
  }

  groupConcepts(concepts = this.conceptList) {
    const byName = new Map();
    for (const c of concepts) byName.set(c.name, c);
    const assigned = new Set();
    const groups = [];
    for (const cat of CONCEPT_CATEGORIES) {
      const items = [];
      for (const nm of cat.names) {
        if (byName.has(nm) && !assigned.has(nm)) {
          items.push(byName.get(nm));
          assigned.add(nm);
        }
      }
      if (items.length > 0) groups.push({ label: cat.label, items });
    }
    const extras = concepts.filter((c) => !assigned.has(c.name));
    if (extras.length > 0) groups.push({ label: 'Other', items: extras });
    return groups;
  }

  getDefaultEntryMeasure() {
    const lexId = this.activeLexiconId || this.lexicon?.id || DEFAULT_LEXICON_ID;
    const preferred = defaultMeasureForLexiconId(lexId);
    if (preferred && this.measureList.some((m) => m.name === preferred)) return preferred;
    return this.measureList[0]?.name ?? preferred;
  }

  getDefaultActionSpec() {
    const entryMeasure = this.getDefaultEntryMeasure();
    const hasMeasure = (m) => this.measureList.some((x) => x.name === m);
    if (this.conceptMap.has('manifest')) {
      return { concept: 'manifest', measure: hasMeasure('heat') ? 'heat' : entryMeasure };
    }
    if (this.conceptMap.has('express')) {
      return { concept: 'express', measure: hasMeasure('rumor') ? 'rumor' : entryMeasure };
    }
    if (this.conceptMap.has('channel')) {
      return { concept: 'channel', measure: hasMeasure('spirit') ? 'spirit' : entryMeasure };
    }
    if (this.conceptMap.has('hold')) {
      return { concept: 'hold', measure: entryMeasure };
    }
    const first = this.conceptList[0];
    if (first) {
      const m = first.allowedMeasures?.length ? first.allowedMeasures[0] : (hasMeasure('heat') ? 'heat' : entryMeasure);
      return { concept: first.name, measure: m };
    }
    return { concept: null, measure: entryMeasure };
  }

  isDiscreteFloorParam(conceptName, spec) {
    if (spec && typeof spec.discreteFloor === 'boolean') return spec.discreteFloor;
    const fallback = getOwn(DISCRETE_FLOOR_FALLBACK, conceptName);
    return Array.isArray(fallback) && fallback.includes(spec?.name);
  }

  getScopeChain(path = this.scopePath) {
    if (!this.graph) return [];
    const chain = [{ path: [], scope: this.graph }];
    let cur = this.graph;
    const walked = [];
    for (const seg of path ?? []) {
      const next = getOwn(cur?.subgraphs, seg);
      if (!next) break;
      walked.push(seg);
      chain.push({ path: [...walked], scope: next });
      cur = next;
    }
    return chain;
  }

  getScopeAt(path = this.scopePath) {
    const chain = this.getScopeChain(path);
    return chain.length > 0 ? chain[chain.length - 1].scope : null;
  }

  getActiveScope() {
    return this.getScopeAt(this.scopePath);
  }

  getScopeLabel(path = this.scopePath) {
    return !path || path.length === 0 ? 'Root Graph' : path.join(' / ');
  }

  resolveLexicalSubgraph(graphName, path = this.scopePath) {
    const chain = this.getScopeChain(path);
    for (let i = chain.length - 1; i >= 0; i--) {
      const subs = chain[i].scope?.subgraphs;
      if (hasOwn(subs, graphName)) {
        return {
          ownerPath: chain[i].path,
          defPath: [...chain[i].path, graphName],
          subgraph: getOwn(subs, graphName),
        };
      }
    }
    return null;
  }

  listVisibleSubgraphs(path = this.scopePath, { excludeAncestors = false } = {}) {
    const chain = this.getScopeChain(path);
    const seen = new Set();
    const out = [];
    for (let i = chain.length - 1; i >= 0; i--) {
      const subs = chain[i].scope?.subgraphs ?? makeDict();
      for (const key of Object.keys(subs)) {
        if (seen.has(key)) continue;
        seen.add(key);
        const defPath = [...chain[i].path, key];
        if (excludeAncestors && isPrefixPath(defPath, path)) continue;
        out.push({
          name: key,
          ownerPath: chain[i].path,
          defPath,
          subgraph: getOwn(subs, key),
        });
      }
    }
    return out;
  }

  /**
   * Flattens a scope's nodes and edges (following Core's exact lexical-scope resolution and
   * ordering: direct nodes `0..L-1`, then child instances `L..N-1`), returning flattened
   * slots, flattened edges, and exact incoming edge counts per flattened slot.
   */
  flattenSubgraphWithEdges(sub, defPath, depth = 0, visiting = new Set()) {
    if (!sub || depth > MAX_SUBGRAPH_DEPTH) {
      return { nodes: [], edges: [], inDeg: [] };
    }
    const nodes = [];
    const edges = [];
    const direct = sub.nodes ?? [];
    for (let i = 0; i < direct.length; i++) {
      nodes.push({
        node: direct[i],
        label: direct[i].name || `#${i + 1}`,
        defPath,
        defKey: makeNodeDefKey(defPath, i),
        localIdx: i,
        identity: [direct[i]],
        instChain: [],
        instSlotRefs: [],
      });
    }

    const instances = sub.instances ?? [];
    const instSlices = [];
    for (let instIdx = 0; instIdx < instances.length; instIdx++) {
      const inst = instances[instIdx];
      const firstOffset = nodes.length;
      const res = this.resolveLexicalSubgraph(inst.graph, defPath);
      if (!res) {
        instSlices.push({ firstOffset, nodeCount: 0, directNames: [] });
        continue;
      }
      const vKey = JSON.stringify(res.defPath);
      if (visiting.has(vKey) || depth >= MAX_SUBGRAPH_DEPTH) {
        instSlices.push({ firstOffset, nodeCount: 0, directNames: [] });
        continue;
      }
      visiting.add(vKey);
      const childFlat = this.flattenSubgraphWithEdges(res.subgraph, res.defPath, depth + 1, visiting);
      visiting.delete(vKey);

      const instKey = makeInstCardKey(defPath, instIdx);
      const prefix = inst.name || (instances.length > 1 ? `I${instIdx + 1}` : inst.graph);
      childFlat.nodes.forEach((cn, childOffset) => {
        nodes.push({
          node: cn.node,
          label: `${prefix}:${cn.label}`,
          defPath: cn.defPath,
          defKey: cn.defKey,
          localIdx: -1,
          identity: [inst, ...cn.identity],
          instChain: [{ inst, defPath: res.defPath }, ...cn.instChain],
          instSlotRefs: [...cn.instSlotRefs, { instKey, epIdx: childOffset }],
        });
      });
      for (const ce of childFlat.edges) {
        edges.push({
          fromOffset: firstOffset + ce.fromOffset,
          toOffset: firstOffset + ce.toOffset,
          exit: ce.exit,
          weight: ce.weight,
        });
      }
      instSlices.push({
        firstOffset,
        nodeCount: childFlat.nodes.length,
        directNames: (res.subgraph.nodes ?? []).map((n) => (typeof n?.name === 'string' && n.name.length > 0 ? n.name : null)),
      });
    }

    const resolveFlatEp = (ep) => {
      if (ep === null || ep === undefined) return -1;
      if (isInstEndpoint(ep)) {
        const ii = resolveInstIndex(sub, ep.instance);
        if (ii < 0) return -1;
        const slice = instSlices[ii];
        if (!slice || slice.nodeCount <= 0) return -1;
        if (typeof ep.node === 'number') {
          const ci = Math.trunc(ep.node) - 1;
          return ci >= 0 && ci < slice.nodeCount ? slice.firstOffset + ci : -1;
        }
        if (typeof ep.node === 'string') {
          const ci = slice.directNames.findIndex((nm) => nm === ep.node);
          return ci >= 0 && ci < slice.nodeCount ? slice.firstOffset + ci : -1;
        }
        return -1;
      }
      return resolveNodeIndex(sub, ep);
    };

    for (const ch of sub.channels ?? []) {
      const u = resolveFlatEp(ch.from);
      const v = resolveFlatEp(ch.to);
      if (u < 0 || v < 0 || u >= nodes.length || v >= nodes.length) continue;
      edges.push({
        fromOffset: u,
        toOffset: v,
        exit: normalizeExitName(ch.exit),
        weight: typeof ch.weight === 'number' && Number.isFinite(ch.weight) ? ch.weight : 1,
      });
    }

    const inDeg = Array(nodes.length).fill(0);
    for (const e of edges) {
      inDeg[e.toOffset]++;
    }
    return { nodes, edges, inDeg };
  }

  /**
   * Flattens a subgraph's nodes (bounded depth) for endpoint lookup and summary statistics.
   */
  flattenSubgraphNodes(sub, defPath, depth = 0, visiting = new Set()) {
    return this.flattenSubgraphWithEdges(sub, defPath, depth, visiting).nodes;
  }

  /**
   * Returns ALL valid flattened node endpoints of `scope.instances[instIdx]`:
   * direct local nodes (`0..L-1`, addressable by name or 1-based index) AND flattened
   * descendant nodes (`L..N-1`, addressable by 1-based flattened integer index), matching Core 1:1.
   */
  getInstanceEndpoints(scope, scopePath, instIdx) {
    const inst = scope?.instances?.[instIdx];
    if (!inst) return [];
    const res = this.resolveLexicalSubgraph(inst.graph, scopePath);
    if (!res) return [];
    const sub = res.subgraph;
    const directCount = sub.nodes?.length ?? 0;
    const flat = this.flattenSubgraphWithEdges(sub, res.defPath);

    return flat.nodes.map((fn, idx0) => {
      const isDirect = idx0 < directCount;
      const internalInDeg = flat.inDeg[idx0] ?? 0;
      return {
        epIdx: idx0,
        isDirect,
        ref: isDirect ? (fn.node?.name || (idx0 + 1)) : (idx0 + 1),
        label: fn.label,
        node: fn.node,
        internalInDeg,
        isZeroIn: internalInDeg === 0,
        isAutoIn: isAutoInNode(fn.node, internalInDeg),
      };
    });
  }

  resolveEndpointInScope(scope, scopePath, ep) {
    if (!scope || ep === null || ep === undefined) return null;
    if (isInstEndpoint(ep)) {
      const instIdx = resolveInstIndex(scope, ep.instance);
      if (instIdx < 0) return null;
      const eps = this.getInstanceEndpoints(scope, scopePath, instIdx);
      let found = null;
      if (typeof ep.node === 'number') {
        const targetIdx0 = Math.trunc(ep.node) - 1;
        found = eps.find((e) => e.epIdx === targetIdx0) ?? null;
      } else if (typeof ep.node === 'string') {
        // Core string node refs only match direct local node names of the target subgraph.
        found = eps.find((e) => e.isDirect && e.node?.name === ep.node) ?? null;
      }
      if (!found) return null;
      return {
        kind: 'inst',
        instIdx,
        epIdx: found.epIdx,
        ref: found.ref,
        label: `${instLabelOf(scope, instIdx)}:${found.label}`,
        node: found.node,
      };
    }
    const nodeIdx = resolveNodeIndex(scope, ep);
    if (nodeIdx < 0) return null;
    return {
      kind: 'node',
      nodeIdx,
      ref: nodeRefOf(scope, nodeIdx),
      label: nodeLabelOf(scope, nodeIdx),
      node: scope.nodes[nodeIdx],
    };
  }

  endpointKey(resolved) {
    if (!resolved) return '';
    return resolved.kind === 'node'
      ? `n:${resolved.nodeIdx}`
      : `i:${resolved.instIdx}:${resolved.epIdx}`;
  }

  makeEndpointDoc(scope, scopePath, spec) {
    if (spec.kind === 'node') {
      return nodeRefOf(scope, spec.nodeIdx);
    }
    const eps = this.getInstanceEndpoints(scope, scopePath, spec.instIdx);
    const ep = eps.find((e) => e.epIdx === spec.epIdx);
    return {
      instance: instRefOf(scope, spec.instIdx),
      node: ep ? ep.ref : spec.epIdx + 1,
    };
  }

  getRoute(fromMeasure, toMeasure) {
    if (!fromMeasure || !toMeasure || fromMeasure === toMeasure) return null;
    const row = getOwn(this.routes, fromMeasure);
    const direct = getOwn(row, toMeasure);
    if (direct) return direct;
    const fromInspect = (this.inspection?.routes ?? []).find(
      (r) => r.fromMeasure === fromMeasure && r.toMeasure === toMeasure,
    );
    return fromInspect ?? null;
  }

  getDefaultParamValue(conceptName, spec) {
    const raw = Number.isFinite(spec.defaultValue)
      ? clamp(spec.defaultValue, spec.min, spec.max)
      : clamp(0, spec.min, spec.max);
    return this.isDiscreteFloorParam(conceptName, spec) ? Math.floor(raw) : raw;
  }

  getParamValue(node, conceptDef, pIndex) {
    const spec = conceptDef?.params?.[pIndex];
    if (!spec) return 0;
    const fallback = this.getDefaultParamValue(conceptDef.name, spec);
    if (Array.isArray(node.params)) {
      const v = node.params[pIndex];
      return Number.isFinite(v) ? v : fallback;
    }
    if (node.params && typeof node.params === 'object') {
      const v = getOwn(node.params, spec.name);
      return Number.isFinite(v) ? v : fallback;
    }
    return fallback;
  }

  setParamValue(node, conceptDef, pIndex, value) {
    const spec = conceptDef?.params?.[pIndex];
    if (!spec) return;
    const isFloor = this.isDiscreteFloorParam(conceptDef.name, spec);
    const bounded = clamp(value, spec.min, spec.max);
    const clamped = isFloor ? Math.floor(bounded) : r4(bounded);
    if (Array.isArray(node.params)) {
      const arr = conceptDef.params.map((ps, idx) => {
        const cur = node.params[idx];
        return Number.isFinite(cur) ? cur : this.getDefaultParamValue(conceptDef.name, ps);
      });
      arr[pIndex] = clamped;
      node.params = arr;
    } else {
      const obj = makeDict();
      if (node.params && typeof node.params === 'object') {
        for (const pk of Object.keys(node.params)) {
          setOwn(obj, pk, getOwn(node.params, pk));
        }
      }
      for (const ps of conceptDef.params) {
        if (!Number.isFinite(getOwn(obj, ps.name))) {
          setOwn(obj, ps.name, this.getDefaultParamValue(conceptDef.name, ps));
        }
      }
      setOwn(obj, spec.name, clamped);
      node.params = obj;
    }
  }

  defaultParamsForConcept(conceptName) {
    const def = this.conceptMap.get(conceptName);
    const out = makeDict();
    if (!def) return out;
    for (const spec of def.params) {
      setOwn(out, spec.name, this.getDefaultParamValue(conceptName, spec));
    }
    return out;
  }

  /* ========================================================================= */
  /* Graph Lifecycle, Navigation & Undo                                        */
  /* ========================================================================= */

  setGraph(graphDoc, { resetLayout = false, scopePath = null } = {}) {
    if (!this.lexiconRegistry) this.lexiconRegistry = makeDict();
    this.graph = normalizeGraphDoc(graphDoc, this.lexicon?.id || DEFAULT_LEXICON_ID);
    if (this.graph.lexicon && hasOwn(this.lexiconRegistry, this.graph.lexicon) && this.activeLexiconId !== this.graph.lexicon) {
      this._activateLexicon(getOwn(this.lexiconRegistry, this.graph.lexicon));
      this._refreshLexiconDropdown();
    }
    if (Array.isArray(scopePath)) {
      const chain = this.getScopeChain(scopePath);
      this.scopePath = chain.length > 0 ? chain[chain.length - 1].path : [];
    } else if (resetLayout) {
      this.scopePath = [];
    } else {
      const chain = this.getScopeChain(this.scopePath);
      this.scopePath = chain.length > 0 ? chain[chain.length - 1].path : [];
    }
    this.selection = null;
    if (resetLayout) {
      this.positions.clear();
      this.views.clear();
      this.autoLayout(true);
    }
    this.onScopeChange(this.scopePath);
    this.render();
    if (resetLayout) {
      requestAnimationFrame(() => {
        this.renderWires();
        this.fitView();
        setTimeout(() => { this.renderWires(); this.fitView(); }, 45);
      });
    }
  }

  setScopePath(nextPath) {
    if (!this.graph) return;
    const chain = this.getScopeChain(nextPath);
    this.scopePath = chain.length > 0 ? chain[chain.length - 1].path : [];
    this.selection = null;
    this.ensurePositions();
    this.onScopeChange(this.scopePath);
    this.render();
    requestAnimationFrame(() => {
      this.renderWires();
      this.fitView();
    });
  }

  setInspection(info) {
    this.inspection = info;
    this.applyInspectionHighlights();
  }

  getView() {
    const key = scopePathKey(this.scopePath);
    let v = this.views.get(key);
    if (!v) this.views.set(key, (v = { tx: 40, ty: 50, scale: 1 }));
    return v;
  }

  applyTransform() {
    const v = this.getView();
    this.worldEl.style.transform = `translate(${v.tx}px, ${v.ty}px) scale(${v.scale})`;
  }

  screenToWorld(clientX, clientY) {
    const rect = this.viewport.getBoundingClientRect();
    const v = this.getView();
    return {
      x: (clientX - rect.left - v.tx) / v.scale,
      y: (clientY - rect.top - v.ty) / v.scale,
    };
  }

  pushUndo() {
    if (!this.graph) return;
    this.undoStack.push({
      graph: clone(this.graph),
      scopePath: [...this.scopePath],
    });
    if (this.undoStack.length > 40) this.undoStack.shift();
  }

  undo() {
    const prev = this.undoStack.pop();
    if (!prev) return;
    this.graph = prev.graph;
    const nextLex = this.graph?.lexicon ?? '';
    if (nextLex && hasOwn(this.lexiconRegistry, nextLex)) {
      this._activateLexicon(getOwn(this.lexiconRegistry, nextLex));
    }
    this._refreshLexiconDropdown();
    this.onLexiconChange?.(nextLex);
    const chain = this.getScopeChain(prev.scopePath);
    this.scopePath = chain.length > 0 ? chain[chain.length - 1].path : [];
    this.selection = null;
    this.ensurePositions();
    this.onScopeChange(this.scopePath);
    this.emitChange();
    this.render();
  }

  emitChange() {
    if (!this.graph) return;
    this.onChange?.(toSchemaCleanGraph(this.graph));
  }

  /* ========================================================================= */
  /* Live Pulses & Inspection / Validation Error Highlighting                  */
  /* ========================================================================= */

  getOffendingLocation() {
    const ve = this.inspection?.validationError;
    if (!ve || !this.graph) return null;
    const exit = ve.exitKind !== undefined && ve.exitKind !== null ? normalizeExitName(ve.exitKind) : null;
    const hasBackendTarget = Object.prototype.hasOwnProperty.call(ve, 'targetKey');
    let targetKey = ve.targetKey ?? null;
    const targetAncestors = new Set(ve.targetAncestors ?? []);

    // Only apply legacy fallback when backend omitted `targetKey` completely;
    // when backend explicitly resolved `targetKey: null`, never blame an innocent root node.
    if (!hasBackendTarget && ve.instanceId === 0 && typeof ve.nodeId === 'number' && ve.nodeId > 0) {
      targetKey = `node:${ve.nodeId}`;
    }
    if (!hasBackendTarget && targetAncestors.size === 0 && typeof ve.instanceId === 'number' && ve.instanceId > 0) {
      targetAncestors.add(`inst:${ve.instanceId}`);
    }
    return {
      targetKey,
      targetAncestors,
      exit,
      label: ve.name || `ERR ${ve.code}`,
    };
  }

  applyInspectionHighlights() {
    if (!this.graph) return;
    const err = this.getOffendingLocation();
    const statusMap = this.inspection?.nodeStatus ?? makeDict();

    // 1. Direct node cards in active scope
    for (const el of this.nodesEl.querySelectorAll('.bp-node[data-node-key]')) {
      const nodeKey = el.dataset.nodeKey;
      const isErr = Boolean(err && err.targetKey === nodeKey);
      const st = getOwn(statusMap, nodeKey);

      const badge = el.querySelector('.bp-node-head .st');
      if (badge) {
        if (isErr) {
          badge.className = 'st badge dissipate';
          badge.textContent = err.label;
        } else if (st) {
          const cls = st.status === 'error'
            ? 'dissipate'
            : st.status === 'fallback'
              ? 'degrade'
              : st.status === 'converted'
                ? 'bridge'
                : 'native';
          badge.className = `st badge ${cls}`;
          badge.textContent = st.label;
        } else {
          badge.className = 'st';
          badge.textContent = '';
        }
      }

      if (isErr) {
        el.style.borderColor = '#f43f5e';
        el.style.boxShadow = '0 0 0 2px rgba(244, 63, 94, 0.35), 0 8px 22px rgba(244, 63, 94, 0.25)';
      } else {
        el.style.borderColor = '';
        el.style.boxShadow = '';
      }

      for (const pin of el.querySelectorAll('[data-out-pin]')) {
        const pinErr = isErr && err.exit && pin.dataset.exit === err.exit;
        pin.style.color = pinErr ? '#fda4af' : '';
        pin.style.fontWeight = pinErr ? '700' : '';
      }
    }

    // 2. Instance cards in active scope
    for (const el of this.nodesEl.querySelectorAll('.bp-node[data-inst-key]')) {
      const instKey = el.dataset.instKey;
      const isErr = Boolean(err && err.targetAncestors.has(instKey));
      const st = getOwn(statusMap, instKey);

      const badge = el.querySelector('.bp-node-head .st');
      if (badge) {
        if (isErr) {
          badge.className = 'st badge dissipate';
          badge.textContent = err.label;
        } else if (st) {
          const cls = st.status === 'error'
            ? 'dissipate'
            : st.status === 'fallback'
              ? 'degrade'
              : st.status === 'converted'
                ? (st.label === 'partial' ? 'partial' : 'bridge')
                : 'native';
          badge.className = `st badge ${cls}`;
          badge.textContent = st.label;
        } else {
          badge.className = 'st badge ok';
          badge.textContent = el.dataset.instGraph || '';
        }
      }

      if (isErr) {
        el.style.borderColor = '#f43f5e';
        el.style.boxShadow = '0 0 0 2px rgba(244, 63, 94, 0.35), 0 8px 22px rgba(244, 63, 94, 0.25)';
      } else {
        el.style.borderColor = '';
        el.style.boxShadow = '';
      }
    }

    // 3. Highlight offending wires in SVG
    for (const path of this.wiresSvg.querySelectorAll('.bp-wire[data-from-key]')) {
      const fk = path.dataset.fromKey;
      const ex = path.dataset.wireExit;
      const wErr = Boolean(
        err
        && (fk === err.targetKey || err.targetAncestors.has(fk))
        && (!err.exit || err.exit === ex),
      );
      path.style.stroke = wErr ? '#f43f5e' : '';
    }
  }

  updatePulses(pulses, wirePulses = []) {
    const hotDefKeys = new Set();
    const hotInstKeys = new Set();
    for (const p of pulses ?? []) {
      if (!((p.intensity ?? 0) > 0.05)) continue;
      if (p.defKey) hotDefKeys.add(String(p.defKey));
      if (p.key) hotDefKeys.add(String(p.key));
      for (const anc of p.ancestors ?? []) {
        hotInstKeys.add(String(anc));
      }
    }

    const hotWires = new Set();
    for (const wp of wirePulses ?? []) {
      if (!((wp.intensity ?? 0) > 0.05)) continue;
      const ex = wp.exit ? normalizeExitName(wp.exit) : '';
      if (wp.key) {
        hotWires.add(`${wp.key}|${ex}`);
        hotWires.add(`${wp.key}|`);
      }
    }

    for (const el of this.nodesEl.querySelectorAll('.bp-node[data-node-key]')) {
      el.classList.toggle('pulsing', hotDefKeys.has(el.dataset.nodeKey));
    }
    for (const el of this.nodesEl.querySelectorAll('.bp-node[data-inst-key]')) {
      el.classList.toggle('pulsing', hotInstKeys.has(el.dataset.instKey));
    }
    for (const wire of this.wiresSvg.querySelectorAll('.bp-wire[data-wire-key]')) {
      const key = wire.dataset.wireKey;
      const ex = wire.dataset.wireExit || '';
      const active = hotWires.has(`${key}|${ex}`) || hotWires.has(`${key}|`);
      wire.classList.toggle('pulsing', active);
    }
  }

  /* ========================================================================= */
  /* Auto Layout & Positions (Unified Direct Nodes + Instances, Cycle-Safe)    */
  /* ========================================================================= */

  posKeyNode(scopePath, nodeIdx) {
    return `${scopePathKey(scopePath)}:n:${nodeIdx}`;
  }

  posKeyInst(scopePath, instIdx) {
    return `${scopePathKey(scopePath)}:i:${instIdx}`;
  }

  computeScopeInDegrees(scopePath = this.scopePath) {
    const scope = this.getScopeAt(scopePath);
    if (!scope) return { internalIn: [], externalFed: [], autoIn: [] };
    const n = scope.nodes.length;
    const internalIn = Array(n).fill(0);
    for (const ch of scope.channels ?? []) {
      if (!isInstEndpoint(ch.to)) {
        const to = resolveNodeIndex(scope, ch.to);
        if (to >= 0) internalIn[to]++;
      }
    }

    // Account for BOTH internal channels and ALL enclosing ancestor channels via full root flattening.
    const rootFlat = this.flattenSubgraphWithEdges(this.graph, []);
    const rootMinInByDefKey = new Map();
    for (let fi = 0; fi < rootFlat.nodes.length; fi++) {
      const fn = rootFlat.nodes[fi];
      const deg = rootFlat.inDeg[fi] ?? 0;
      const prev = rootMinInByDefKey.get(fn.defKey);
      if (prev === undefined || deg < prev) {
        rootMinInByDefKey.set(fn.defKey, deg);
      }
    }

    // Fallback for uninstantiated subgraphs referenced only by other uninstantiated scopes.
    let directRefs = null;
    const getDirectRefs = () => {
      if (directRefs !== null) return directRefs;
      directRefs = [];
      if (scopePath.length > 0) {
        const walk = (sc, scPath, depth) => {
          if (!sc || depth > MAX_SUBGRAPH_DEPTH) return;
          for (let ii = 0; ii < (sc.instances ?? []).length; ii++) {
            const res = this.resolveLexicalSubgraph(sc.instances[ii].graph, scPath);
            if (res && samePath(res.defPath, scopePath)) {
              directRefs.push({ sc, scPath, instIdx: ii });
            }
          }
          for (const [k, child] of Object.entries(sc.subgraphs ?? {})) {
            walk(child, [...scPath, k], depth + 1);
          }
        };
        walk(this.graph, [], 0);
      }
      return directRefs;
    };

    const externalFed = Array(n).fill(false);
    const autoIn = Array(n).fill(false);
    for (let ni = 0; ni < n; ni++) {
      const defKey = makeNodeDefKey(scopePath, ni);
      if (rootMinInByDefKey.has(defKey)) {
        const minTotalIn = rootMinInByDefKey.get(defKey);
        externalFed[ni] = internalIn[ni] === 0 && minTotalIn > 0;
        autoIn[ni] = isAutoInNode(scope.nodes[ni], minTotalIn);
      } else {
        const refs = getDirectRefs();
        let minExt = 0;
        if (refs.length > 0) {
          const extCounts = refs.map(({ sc, scPath, instIdx }) =>
            (sc.channels ?? []).filter((ch) => {
              const rTo = this.resolveEndpointInScope(sc, scPath, ch.to);
              return rTo?.kind === 'inst' && rTo.instIdx === instIdx && rTo.epIdx === ni;
            }).length,
          );
          minExt = Math.min(...extCounts);
          externalFed[ni] = internalIn[ni] === 0 && minExt > 0;
        }
        autoIn[ni] = isAutoInNode(scope.nodes[ni], internalIn[ni] + minExt);
      }
    }
    return { internalIn, externalFed, autoIn };
  }

  _collectAllScopes() {
    const out = [];
    const walk = (sc, scPath, depth) => {
      if (!sc || typeof sc !== 'object' || depth > MAX_SUBGRAPH_DEPTH) return;
      out.push({ path: scPath, pathKey: scopePathKey(scPath), scope: sc });
      for (const k of Object.keys(sc.subgraphs ?? {})) {
        walk(getOwn(sc.subgraphs, k), [...scPath, k], depth + 1);
      }
    };
    walk(this.graph, [], 0);
    return out;
  }

  /**
   * Executes a structural graph mutation while snapshotting every scope's flattened node
   * slot identities, pre-existing channel object references, and immutable direct-node name
   * maps pre- and post-edit, then migrating ONLY pre-existing `{ instance, node }` channel
   * endpoints across ALL scopes (transitively up through parent/grandparent definitions)
   * while preserving brand-new replacement/inserted channels and pruning dangling refs cleanly.
   */
  _withFlattenedMigration(mutator, { retargetedInstance = null, replacedScopePath = null } = {}) {
    if (!this.graph) return mutator();

    const preScopes = this._collectAllScopes();
    const preExistingChannels = new Set();
    const preFromConceptByChannel = new Map();
    const preDirectNodesByPathKey = new Map();
    const preSlotsByPathKey = new Map();
    for (const { path, pathKey, scope } of preScopes) {
      for (const ch of scope.channels ?? []) {
        if (ch && typeof ch === 'object') {
          preExistingChannels.add(ch);
          const preFrom = this.resolveEndpointInScope(scope, path, ch.from);
          const preSrc = preFrom?.node;
          preFromConceptByChannel.set(ch, {
            resolved: Boolean(preSrc),
            hasConcept: Boolean(
              preSrc && typeof preSrc.concept === 'string' && preSrc.concept.length > 0,
            ),
          });
        }
      }
      const directMap = new Map();
      for (const nd of scope.nodes ?? []) {
        if (nd && typeof nd.name === 'string' && nd.name.length > 0) {
          directMap.set(nd.name, nd);
        }
      }
      preDirectNodesByPathKey.set(pathKey, directMap);
      preSlotsByPathKey.set(pathKey, this.flattenSubgraphWithEdges(scope, path).nodes);
    }

    const result = mutator();

    const postScopes = this._collectAllScopes();
    const postScopeByPathKey = new Map();
    const postSlotsByPathKey = new Map();
    for (const { path, pathKey, scope } of postScopes) {
      postScopeByPathKey.set(pathKey, scope);
      postSlotsByPathKey.set(pathKey, this.flattenSubgraphWithEdges(scope, path).nodes);
    }

    const sameIdentity = (a, b) =>
      a.length === b.length && a.every((obj, k) => obj === b[k]);

    const getReplacedInvocationKey = (scopePath, fn) => {
      if (!replacedScopePath) return null;
      if (samePath(scopePath, replacedScopePath)) return [];
      const chain = fn.instChain ?? [];
      for (let r = 0; r < chain.length; r++) {
        if (samePath(chain[r].defPath, replacedScopePath)) {
          return chain.slice(0, r + 1).map((x) => x.inst);
        }
      }
      return null;
    };

    const buildReplacedPositionalIndex = (scopePath, flatNodes) => {
      const groups = [];
      const findGroup = (prefix) =>
        groups.find((g) => g.prefix.length === prefix.length && g.prefix.every((o, idx) => o === prefix[idx]));
      const slotInfo = new Map();
      for (let i = 0; i < flatNodes.length; i++) {
        const prefix = getReplacedInvocationKey(scopePath, flatNodes[i]);
        if (!prefix) continue;
        let grp = findGroup(prefix);
        if (!grp) {
          grp = { prefix, slots: [] };
          groups.push(grp);
        }
        const subSlotIdx = grp.slots.length;
        grp.slots.push(i);
        slotInfo.set(i, { prefix, subSlotIdx });
      }
      return { groups, findGroup, slotInfo };
    };

    const changedRemapsByPathKey = new Map();
    for (const { path: scPath, pathKey } of preScopes) {
      const preNodes = preSlotsByPathKey.get(pathKey);
      const postNodes = postSlotsByPathKey.get(pathKey);
      if (!preNodes || !postNodes) continue;

      const preReplacedIdx = replacedScopePath ? buildReplacedPositionalIndex(scPath, preNodes) : null;
      const postReplacedIdx = replacedScopePath ? buildReplacedPositionalIndex(scPath, postNodes) : null;

      const remap = new Map();
      let anyChange = preNodes.length !== postNodes.length;
      for (let old0 = 0; old0 < preNodes.length; old0++) {
        const oldId = preNodes[old0].identity;
        let new0 = -1;
        for (let j = 0; j < postNodes.length; j++) {
          if (sameIdentity(oldId, postNodes[j].identity)) {
            new0 = j;
            break;
          }
        }
        if (new0 < 0 && preReplacedIdx && postReplacedIdx) {
          const info = preReplacedIdx.slotInfo.get(old0);
          if (info) {
            const postGrp = postReplacedIdx.findGroup(info.prefix);
            if (postGrp && info.subSlotIdx < postGrp.slots.length) {
              new0 = postGrp.slots[info.subSlotIdx];
            }
          }
        }
        const newFlat = new0 >= 0 ? new0 + 1 : null;
        remap.set(old0 + 1, newFlat);
        if (newFlat !== old0 + 1) anyChange = true;
      }
      if (anyChange) {
        changedRemapsByPathKey.set(pathKey, remap);
      }
    }

    let anyDirectNameRemoved = false;
    for (const [pathKey, preDirectMap] of preDirectNodesByPathKey.entries()) {
      const postScope = postScopeByPathKey.get(pathKey);
      if (!postScope) {
        if (preDirectMap.size > 0) anyDirectNameRemoved = true;
        continue;
      }
      for (const name of preDirectMap.keys()) {
        if (resolveNodeIndex(postScope, name) < 0) {
          anyDirectNameRemoved = true;
          break;
        }
      }
      if (anyDirectNameRemoved) break;
    }

    const needsEndpointMigration =
      changedRemapsByPathKey.size > 0
      || Boolean(retargetedInstance)
      || Boolean(replacedScopePath)
      || anyDirectNameRemoved;

    if (needsEndpointMigration) {
      for (const { path: scPath, scope: sc } of postScopes) {
        sc.channels = (sc.channels ?? []).filter((ch) => {
          // NEVER migrate or prune brand-new channels authored inside a replaced scope or inserted preset.
          if (!preExistingChannels.has(ch)) return true;

          for (const side of ['from', 'to']) {
            const ep = ch[side];
            if (!isInstEndpoint(ep)) continue;
            const ii = resolveInstIndex(sc, ep.instance);
            if (ii < 0) continue;
            const instObj = sc.instances[ii];
            const res = this.resolveLexicalSubgraph(instObj.graph, scPath);
            if (!res) continue;
            const targetPathKey = scopePathKey(res.defPath);

            if (retargetedInstance && instObj === retargetedInstance) {
              if (!this.resolveEndpointInScope(sc, scPath, ep)) return false;
              continue;
            }

            if (typeof ep.node === 'number') {
              const remap = changedRemapsByPathKey.get(targetPathKey);
              if (!remap) continue;
              const oldFlat = Math.trunc(ep.node);
              if (!remap.has(oldFlat)) continue;
              const newFlat = remap.get(oldFlat);
              if (newFlat === null) return false;
              if (newFlat !== oldFlat) {
                ep.node = newFlat;
              }
            } else if (typeof ep.node === 'string') {
              const preDirectMap = preDirectNodesByPathKey.get(targetPathKey);
              if (preDirectMap && preDirectMap.has(ep.node)) {
                if (resolveNodeIndex(res.subgraph, ep.node) < 0) {
                  return false;
                }
              }
            }
          }
          return true;
        });
      }
    }

    // Normalize incompatible outgoing channel exit disciplines for retained pre-existing
    // channels whenever a scope was replaced or a source node transitioned between
    // conceptless and concept-bearing across the structural edit.
    for (const { path: scPath, scope: sc } of postScopes) {
      for (const ch of sc.channels ?? []) {
        if (!preExistingChannels.has(ch)) continue;
        const rFrom = this.resolveEndpointInScope(sc, scPath, ch.from);
        const srcNode = rFrom?.node;
        if (!srcNode) continue;
        const postHasConcept =
          typeof srcNode.concept === 'string' && srcNode.concept.length > 0;
        const preInfo = preFromConceptByChannel.get(ch);
        const conceptStatusChanged =
          !preInfo || !preInfo.resolved || preInfo.hasConcept !== postHasConcept;
        if (!replacedScopePath && !conceptStatusChanged) continue;
        const curExit = normalizeExitName(ch.exit);
        if (postHasConcept) {
          if (!ch.exit || curExit === 'none') {
            ch.exit = 'rest';
          }
        } else if (ch.exit && curExit !== 'none') {
          ch.exit = 'none';
        }
      }
    }

    return result;
  }

  _migratePositionsAndViewsPrefix(oldPath, newPath) {
    for (const [pk, pos] of [...this.positions.entries()]) {
      const m = pk.match(/^(.*):([ni]):(\d+)$/);
      if (!m) continue;
      const scPath = parseScopePathKey(m[1]);
      if (!scPath || !isPrefixPath(oldPath, scPath)) continue;
      this.positions.delete(pk);
      if (newPath) {
        const nextPath = [...newPath, ...scPath.slice(oldPath.length)];
        this.positions.set(`${scopePathKey(nextPath)}:${m[2]}:${m[3]}`, pos);
      }
    }
    for (const [vk, view] of [...this.views.entries()]) {
      const scPath = parseScopePathKey(vk);
      if (!scPath || !isPrefixPath(oldPath, scPath)) continue;
      this.views.delete(vk);
      if (newPath) {
        const nextPath = [...newPath, ...scPath.slice(oldPath.length)];
        this.views.set(scopePathKey(nextPath), view);
      }
    }
  }

  ensurePositions() {
    const scope = this.getActiveScope();
    if (!scope) return;
    const missingNode = scope.nodes.some((_, i) => !this.positions.has(this.posKeyNode(this.scopePath, i)));
    const missingInst = scope.instances.some((_, i) => !this.positions.has(this.posKeyInst(this.scopePath, i)));
    if (missingNode || missingInst) {
      this.layoutScope(this.scopePath, false);
    }
  }

  autoLayout(all = false) {
    if (!this.graph) return;
    if (all) {
      const walk = (sc, scPath, depth) => {
        if (!sc || depth > MAX_SUBGRAPH_DEPTH) return;
        this.layoutScope(scPath, true);
        for (const [k, child] of Object.entries(sc.subgraphs ?? {})) {
          walk(child, [...scPath, k], depth + 1);
        }
      };
      walk(this.graph, [], 0);
    } else {
      this.layoutScope(this.scopePath, true);
      this.render();
      requestAnimationFrame(() => this.fitView());
    }
  }

  layoutScope(scopePath, overwrite) {
    const scope = this.getScopeAt(scopePath);
    if (!scope) return;
    const L = scope.nodes.length;
    const K = scope.instances.length;
    const V = L + K;
    if (V === 0) return;

    const itemKey = (v) => (v < L ? this.posKeyNode(scopePath, v) : this.posKeyInst(scopePath, v - L));
    const itemHeight = (v) => {
      if (v < L) return 155;
      const eps = this.getInstanceEndpoints(scope, scopePath, v - L);
      return Math.max(195, 134 + eps.length * 25);
    };
    const setPos = (v, x, y) => {
      const k = itemKey(v);
      if (overwrite || !this.positions.has(k)) this.positions.set(k, { x, y });
    };

    const epToItem = (ep) => {
      const resolved = this.resolveEndpointInScope(scope, scopePath, ep);
      if (!resolved) return -1;
      return resolved.kind === 'node' ? resolved.nodeIdx : L + resolved.instIdx;
    };

    const adj = Array.from({ length: V }, () => []);
    const inDeg = Array(V).fill(0);
    for (const ch of scope.channels ?? []) {
      const u = epToItem(ch.from);
      const v = epToItem(ch.to);
      if (u >= 0 && v >= 0 && u !== v) {
        adj[u].push(v);
        inDeg[v]++;
      }
    }

    // Cycle-safe BFS layering from zero-in-degree roots
    const col = Array(V).fill(-1);
    const queue = [];
    for (let i = 0; i < V; i++) {
      if (inDeg[i] === 0) {
        col[i] = 0;
        queue.push(i);
      }
    }
    if (queue.length === 0) {
      col[0] = 0;
      queue.push(0);
    }
    while (queue.length) {
      const u = queue.shift();
      for (const v of adj[u]) {
        if (col[v] === -1) {
          col[v] = col[u] + 1;
          queue.push(v);
        }
      }
    }
    for (let i = 0; i < V; i++) {
      if (col[i] === -1) {
        col[i] = 0;
        const q2 = [i];
        while (q2.length) {
          const u = q2.shift();
          for (const v of adj[u]) {
            if (col[v] === -1) {
              col[v] = col[u] + 1;
              q2.push(v);
            }
          }
        }
      }
    }

    const byCol = new Map();
    col.forEach((c, i) => {
      const list = byCol.get(c) ?? [];
      list.push(i);
      byCol.set(c, list);
    });

    const pitchX = K > 0 ? 320 : 285;
    for (const [c, list] of byCol) {
      const heights = list.map((v) => itemHeight(v));
      const totalH = heights.reduce((a, b) => a + b, 0) + Math.max(0, list.length - 1) * 34;
      let curY = Math.max(48, Math.round(230 - totalH / 2));
      list.forEach((v, row) => {
        setPos(v, 48 + c * pitchX, curY);
        curY += heights[row] + 34;
      });
    }
  }

  fitView() {
    const cards = [...this.nodesEl.querySelectorAll('.bp-node')];
    if (!cards.length) return;
    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (const c of cards) {
      const x = parseFloat(c.style.left) || 0;
      const y = parseFloat(c.style.top) || 0;
      const w = c.offsetWidth || 214;
      const h = c.offsetHeight || 130;
      minX = Math.min(minX, x);
      minY = Math.min(minY, y);
      maxX = Math.max(maxX, x + w);
      maxY = Math.max(maxY, y + h);
    }
    const vw = this.viewport.clientWidth || 500;
    const vh = this.viewport.clientHeight || 400;
    const pad = 48;
    const gw = Math.max(140, maxX - minX);
    const gh = Math.max(140, maxY - minY);
    const scale = clamp(Math.min((vw - pad * 2) / gw, (vh - pad * 2) / gh), 0.2, 1.1);
    const v = this.getView();
    v.scale = scale;
    v.tx = (vw - gw * scale) / 2 - minX * scale;
    v.ty = (vh - gh * scale) / 2 - minY * scale;
    this.applyTransform();
  }

  /* ========================================================================= */
  /* Subgraph, Direct Node & Instance Mutations                                */
  /* ========================================================================= */

  addSubgraph(arg1 = 'subgraph', arg2 = undefined, arg3 = undefined) {
    let targetPath;
    let baseName;
    let opts;
    if (Array.isArray(arg1)) {
      targetPath = arg1;
      baseName = arg2 ?? 'subgraph';
      opts = arg3 ?? {};
    } else {
      targetPath = this.scopePath;
      baseName = arg1 ?? 'subgraph';
      opts = arg2 ?? {};
    }
    const { openAfter = true, instantiate = false, atPos = null } = opts;
    const scope = this.getScopeAt(targetPath);
    if (!scope) return null;
    this.pushUndo();

    const resMap = buildLexicalResolutionMap(this.graph);
    const existing = new Set(Object.keys(scope.subgraphs ?? {}));
    const key = pickCaptureFreeKey(
      baseName,
      (cand) => !existing.has(cand) && !wouldDefinitionCaptureOuterRef(this.graph, targetPath, cand, resMap),
    );
    const defaultMeasure = this.getDefaultEntryMeasure();
    const actionSpec = this.getDefaultActionSpec();
    const actionNodeName = actionSpec.concept ? `${actionSpec.concept}_0` : 'out';
    const actionNode = actionSpec.concept
      ? {
          name: actionNodeName,
          measure: actionSpec.measure,
          concept: actionSpec.concept,
          threshold: 0,
          leak: 0,
          params: this.defaultParamsForConcept(actionSpec.concept),
        }
      : {
          name: actionNodeName,
          measure: defaultMeasure,
          concept: null,
          threshold: 0,
          leak: 0,
        };

    setOwn(scope.subgraphs, key, {
      id: key,
      subgraphs: makeDict(),
      nodes: [
        { name: 'in', measure: defaultMeasure, concept: null, threshold: 0, leak: 0 },
        actionNode,
      ],
      instances: [],
      channels: [{ from: 'in', to: actionNodeName, exit: 'none', weight: 1, bandwidth: null }],
    });

    const nextPath = [...targetPath, key];
    this.layoutScope(nextPath, true);

    if (instantiate) {
      this._withFlattenedMigration(() => {
        const existingInstNames = new Set(scope.instances.map((x) => x.name).filter(Boolean));
        const instName = uniqueKey(key, existingInstNames);
        const instIdx = scope.instances.length;
        scope.instances.push({ graph: key, name: instName });
        const pos = atPos ?? this._findOpenPosition(targetPath, 320);
        this.positions.set(this.posKeyInst(targetPath, instIdx), pos);
        if (samePath(targetPath, this.scopePath)) {
          this.selection = { kind: 'inst', index: instIdx };
        }
      });
    }

    if (openAfter) {
      this.scopePath = nextPath;
      this.selection = { kind: 'node', index: 0 };
      this.onScopeChange(this.scopePath);
    }

    this.emitChange();
    this.render();
    if (openAfter && typeof requestAnimationFrame === 'function') requestAnimationFrame(() => this.fitView());
    if (!defaultMeasure && this.measureList.length === 0) {
      this.onNotify(
        `Created Subgraph "${key}" — note: ${this.activeLexiconId || 'ogmr.core.v1'} defines 0 measures; pick a domain lexicon or omit lexicon to assign measures.`,
      );
    } else {
      this.onNotify(instantiate ? `Created & instantiated Subgraph "${key}"` : `Created Subgraph "${key}"`);
    }
    return key;
  }

  duplicateActiveSubgraph() {
    if (this.scopePath.length === 0) return;
    const parentPath = this.scopePath.slice(0, -1);
    const curKey = this.scopePath[this.scopePath.length - 1];
    const parent = this.getScopeAt(parentPath);
    const sub = getOwn(parent?.subgraphs, curKey);
    if (!parent || !sub) return;

    this.pushUndo();
    const resMap = buildLexicalResolutionMap(this.graph);
    const existing = new Set(Object.keys(parent.subgraphs));
    const nextKey = pickCaptureFreeKey(
      `${curKey}_copy`,
      (cand) => !existing.has(cand) && !wouldDefinitionCaptureOuterRef(this.graph, parentPath, cand, resMap),
    );
    const dup = clone(sub);
    dup.id = nextKey;
    setOwn(parent.subgraphs, nextKey, dup);

    this.scopePath = [...parentPath, nextKey];
    this.selection = null;
    this.layoutScope(this.scopePath, true);
    this.onScopeChange(this.scopePath);
    this.emitChange();
    this.render();
    if (typeof requestAnimationFrame === 'function') requestAnimationFrame(() => this.fitView());
    this.onNotify(`Duplicated Subgraph → "${nextKey}"`);
  }

  renameSubgraph(parentPath, oldKey, rawNewKey) {
    const nextKey = String(rawNewKey ?? '');
    const parent = this.getScopeAt(parentPath);
    if (nextKey.length === 0 || nextKey === oldKey || !hasOwn(parent?.subgraphs, oldKey)) return false;
    if (hasOwn(parent.subgraphs, nextKey)) {
      this.onNotify(`Subgraph "${nextKey}" already exists in this scope.`);
      return false;
    }

    // Strict lexical-capture verification before mutating `this.graph`:
    // (a) No reference site currently resolving to `(parentPath, oldKey)` may be shadowed by
    //     any local/intermediate subgraph named `nextKey` along `(parentPath .. refScopePath]`.
    // (b) Introducing `nextKey` at `parentPath` must NOT capture any existing reference in
    //     `parentPath` or its descendants currently resolving to an enclosing outer `nextKey`.
    const resMap = buildLexicalResolutionMap(this.graph);
    const refSites = [];
    let captureReason = null;

    const verifySubtree = (curSc, curPath, depth) => {
      if (!curSc || captureReason || depth > MAX_SUBGRAPH_DEPTH) return;
      const entries = resMap.get(scopePathKey(curPath)) ?? [];
      for (let instIdx = 0; instIdx < entries.length; instIdx++) {
        const entry = entries[instIdx];
        if (!entry.resolved) continue;
        if (samePath(entry.ownerPath, parentPath) && entry.targetName === oldKey) {
          if (isNameShadowedAlongPath(parent, parentPath, curPath, nextKey)) {
            captureReason = `Cannot rename "${oldKey}" to "${nextKey}": shadowed by nested "${nextKey}" in ${this.getScopeLabel(curPath)} (lexical capture).`;
            return;
          }
          refSites.push({ scope: curSc, instIdx });
        } else if (entry.targetName === nextKey && entry.ownerPath.length < parentPath.length) {
          captureReason = `Cannot rename "${oldKey}" to "${nextKey}": would capture outer "${nextKey}" referenced in ${this.getScopeLabel(curPath)} (lexical capture).`;
          return;
        }
      }
      for (const ck of Object.keys(curSc.subgraphs ?? {})) {
        verifySubtree(getOwn(curSc.subgraphs, ck), [...curPath, ck], depth + 1);
        if (captureReason) return;
      }
    };
    verifySubtree(parent, parentPath, 0);

    if (captureReason) {
      this.onNotify(captureReason);
      return false;
    }

    this.pushUndo();
    const sub = getOwn(parent.subgraphs, oldKey);
    if (sub.id === oldKey) sub.id = nextKey;

    const nextMap = makeDict();
    for (const k of Object.keys(parent.subgraphs)) {
      setOwn(nextMap, k === oldKey ? nextKey : k, getOwn(parent.subgraphs, k));
    }
    parent.subgraphs = nextMap;

    // Rewrite every verified reference site previously bound to `(parentPath, oldKey)`.
    for (const { scope: refScope, instIdx } of refSites) {
      if (refScope.instances?.[instIdx]) {
        refScope.instances[instIdx].graph = nextKey;
      }
    }

    // Migrate saved positions and views using collision-free scope path keys
    this._migratePositionsAndViewsPrefix([...parentPath, oldKey], [...parentPath, nextKey]);

    if (isPrefixPath([...parentPath, oldKey], this.scopePath)) {
      this.scopePath = [...parentPath, nextKey, ...this.scopePath.slice(parentPath.length + 1)];
    }
    this.onScopeChange(this.scopePath);
    this.emitChange();
    this.render();
    return true;
  }

  deleteSubgraph(parentPath, subKey) {
    const parent = this.getScopeAt(parentPath);
    if (!hasOwn(parent?.subgraphs, subKey)) return;
    const targetDefPath = [...parentPath, subKey];

    // Verify no scope would become completely empty (0 nodes & 0 instances) after removing referencing instances
    const impactedScopes = [];
    const checkWalk = (sc, scPath, depth) => {
      if (!sc || depth > MAX_SUBGRAPH_DEPTH) return true;
      const toRemove = [];
      for (let i = 0; i < (sc.instances ?? []).length; i++) {
        const res = this.resolveLexicalSubgraph(sc.instances[i].graph, scPath);
        if (res && samePath(res.defPath, targetDefPath)) toRemove.push(i);
      }
      if (toRemove.length > 0) {
        if ((sc.nodes?.length ?? 0) === 0 && sc.instances.length - toRemove.length <= 0) {
          return false;
        }
        impactedScopes.push({ sc, scPath, toRemove });
      }
      for (const k of Object.keys(sc.subgraphs ?? {})) {
        if (samePath([...scPath, k], targetDefPath)) continue;
        if (!checkWalk(getOwn(sc.subgraphs, k), [...scPath, k], depth + 1)) return false;
      }
      return true;
    };

    if (!checkWalk(parent, parentPath, 0)) {
      this.onNotify(`Cannot delete "${subKey}": removing its instances would leave a scope empty.`);
      return;
    }

    this.pushUndo();
    this._withFlattenedMigration(() => {
      for (const { sc, scPath, toRemove } of impactedScopes) {
        for (let i = toRemove.length - 1; i >= 0; i--) {
          this._removeInstanceInScope(sc, scPath, toRemove[i]);
        }
      }
      delete parent.subgraphs[subKey];
    });

    this._migratePositionsAndViewsPrefix(targetDefPath, null);
    if (isPrefixPath(targetDefPath, this.scopePath)) {
      this.scopePath = [...parentPath];
    }
    this.selection = null;
    this.onScopeChange(this.scopePath);
    this.emitChange();
    this.render();
    if (typeof requestAnimationFrame === 'function') requestAnimationFrame(() => this.fitView());
    this.onNotify(`Deleted Subgraph "${subKey}"`);
  }

  _findOpenPosition(scopePath, stepX = 275) {
    const scope = this.getScopeAt(scopePath);
    if (!scope) return { x: 48, y: 120 };
    const existingPos = [];
    for (let i = 0; i < scope.nodes.length; i++) {
      const p = this.positions.get(this.posKeyNode(scopePath, i));
      if (p) existingPos.push(p);
    }
    for (let i = 0; i < scope.instances.length; i++) {
      const p = this.positions.get(this.posKeyInst(scopePath, i));
      if (p) existingPos.push(p);
    }
    if (existingPos.length === 0) return { x: 48, y: 120 };
    let maxX = -Infinity;
    let refY = 120;
    for (const p of existingPos) {
      if (p.x >= maxX) { maxX = p.x; refY = p.y; }
    }
    const pos = { x: maxX + stepX, y: refY };
    const collides = (x, y) => existingPos.some((p) => Math.abs(p.x - x) < 190 && Math.abs(p.y - y) < 145);
    let tries = 0;
    while (collides(pos.x, pos.y) && tries++ < 8) pos.y += 185;
    return pos;
  }

  addDirectNode(kind, atPos = null) {
    const scope = this.getActiveScope();
    if (!scope) return;
    this.pushUndo();

    const existingNames = new Set(scope.nodes.map((n) => n.name).filter(Boolean));
    const defaultMeasure = this.getDefaultEntryMeasure();
    const hasMeasure = (m) => this.measureList.some((x) => x.name === m);
    const resolvedKind = kind === 'action' || !kind ? (this.getDefaultActionSpec().concept ?? 'router') : kind;

    let node;
    if (resolvedKind === 'router') {
      node = {
        name: uniqueKey(scope.nodes.length === 0 ? 'in' : 'router', existingNames),
        measure: defaultMeasure,
        concept: null,
        threshold: 0,
        leak: 0,
      };
    } else if (resolvedKind === 'lif') {
      node = {
        name: uniqueKey('lif', existingNames),
        measure: defaultMeasure,
        concept: null,
        threshold: 50,
        leak: 0.2,
      };
    } else {
      const cDef = this.conceptMap.get(resolvedKind);
      let measure = defaultMeasure;
      if (cDef?.allowedMeasures?.length) {
        measure = cDef.allowedMeasures[0];
      } else if ((resolvedKind === 'manifest' || resolvedKind === 'emit') && hasMeasure('heat')) {
        measure = 'heat';
      } else if (resolvedKind === 'express' && hasMeasure('rumor')) {
        measure = 'rumor';
      } else if (resolvedKind === 'channel' && hasMeasure('spirit')) {
        measure = 'spirit';
      } else if (resolvedKind === 'transmute' && hasMeasure('oil')) {
        measure = 'oil';
      }
      node = {
        name: uniqueKey(resolvedKind, existingNames),
        measure,
        concept: resolvedKind,
        threshold: 0,
        leak: 0,
        params: this.defaultParamsForConcept(resolvedKind),
      };
    }

    const idx = scope.nodes.length;
    this._withFlattenedMigration(() => {
      scope.nodes.push(node);
    });
    const pos = atPos ?? this._findOpenPosition(this.scopePath, 275);
    this.positions.set(this.posKeyNode(this.scopePath, idx), pos);
    this.selection = { kind: 'node', index: idx };
    this.emitChange();
    this.render();
  }

  renameDirectNode(idx, rawName) {
    const scope = this.getActiveScope();
    if (!scope || !scope.nodes[idx]) return false;
    const nextName = String(rawName ?? '');
    const oldName = scope.nodes[idx].name ?? '';
    if (nextName === oldName) return true;
    if (nextName.length > 0 && scope.nodes.some((n, i) => i !== idx && n.name === nextName)) {
      this.onNotify(`Node name "${nextName}" is already used in this scope.`);
      return false;
    }
    this.pushUndo();
    if (nextName.length > 0) scope.nodes[idx].name = nextName;
    else delete scope.nodes[idx].name;

    const newRef = nextName.length > 0 ? nextName : (idx + 1);
    const matchesOld = (ref) => (oldName.length > 0 && ref === oldName) || ref === idx + 1;

    // 1. Update local endpoints inside this scope
    for (const ch of scope.channels) {
      if (!isInstEndpoint(ch.from) && matchesOld(ch.from)) ch.from = newRef;
      if (!isInstEndpoint(ch.to) && matchesOld(ch.to)) ch.to = newRef;
    }

    // 2. If inside a subgraph, update `{ instance, node }` endpoints in all referencing scopes
    if (this.scopePath.length > 0) {
      const targetPath = this.scopePath;
      const walk = (sc, scPath, depth) => {
        if (!sc || depth > MAX_SUBGRAPH_DEPTH) return;
        for (const ch of sc.channels ?? []) {
          for (const side of ['from', 'to']) {
            const ep = ch[side];
            if (!isInstEndpoint(ep)) continue;
            const ii = resolveInstIndex(sc, ep.instance);
            if (ii < 0) continue;
            const res = this.resolveLexicalSubgraph(sc.instances[ii].graph, scPath);
            if (res && samePath(res.defPath, targetPath) && matchesOld(ep.node)) {
              ep.node = newRef;
            }
          }
        }
        for (const [k, child] of Object.entries(sc.subgraphs ?? {})) {
          walk(child, [...scPath, k], depth + 1);
        }
      };
      walk(this.graph, [], 0);
    }

    this.emitChange();
    this.render();
    return true;
  }

  deleteDirectNode(idx) {
    const scope = this.getActiveScope();
    if (!scope || idx < 0 || idx >= scope.nodes.length) return;
    if (scope.nodes.length <= 1 && scope.instances.length === 0) {
      this.onNotify('A graph or subgraph must keep at least 1 node or instance.');
      return;
    }
    this.pushUndo();
    const oldName = scope.nodes[idx].name;
    const oldPos = scope.nodes.map((_, i) => this.positions.get(this.posKeyNode(this.scopePath, i)));
    const isTarget = (ref) => (typeof oldName === 'string' && oldName.length > 0 && ref === oldName) || ref === idx + 1;
    const shiftRef = (ref) => (typeof ref === 'number' && ref > idx + 1 ? ref - 1 : ref);

    this._withFlattenedMigration(() => {
      scope.nodes.splice(idx, 1);
      scope.channels = scope.channels.filter(
        (c) => !(!isInstEndpoint(c.from) && isTarget(c.from)) && !(!isInstEndpoint(c.to) && isTarget(c.to)),
      );
      for (const c of scope.channels) {
        if (!isInstEndpoint(c.from)) c.from = shiftRef(c.from);
        if (!isInstEndpoint(c.to)) c.to = shiftRef(c.to);
      }
    });

    oldPos.splice(idx, 1);
    oldPos.forEach((p, i) => {
      if (p) this.positions.set(this.posKeyNode(this.scopePath, i), p);
    });
    this.positions.delete(this.posKeyNode(this.scopePath, scope.nodes.length));
    this.selection = null;
    this.emitChange();
    this.render();
  }

  addInstance(reuseGraphName = null, atPos = null) {
    const scope = this.getActiveScope();
    if (!scope) return;
    if (!reuseGraphName || !this.resolveLexicalSubgraph(reuseGraphName, this.scopePath)) {
      this.addSubgraph('subgraph', { openAfter: false, instantiate: true, atPos });
      return;
    }
    const res = this.resolveLexicalSubgraph(reuseGraphName, this.scopePath);
    if (res && isPrefixPath(res.defPath, this.scopePath)) {
      this.onNotify(`Cannot instantiate ancestor Subgraph "${reuseGraphName}" (would form a cycle).`);
      return;
    }
    this.pushUndo();
    const existingInstNames = new Set(scope.instances.map((x) => x.name).filter(Boolean));
    const instName = uniqueKey(reuseGraphName, existingInstNames);
    const instIdx = scope.instances.length;
    this._withFlattenedMigration(() => {
      scope.instances.push({ graph: reuseGraphName, name: instName });
    });

    const pos = atPos ?? this._findOpenPosition(this.scopePath, 320);
    this.positions.set(this.posKeyInst(this.scopePath, instIdx), pos);
    this.selection = { kind: 'inst', index: instIdx };
    this.emitChange();
    this.render();
  }

  renameInstance(idx, rawName) {
    const scope = this.getActiveScope();
    if (!scope?.instances?.[idx]) return false;
    const nextName = String(rawName ?? '');
    const oldName = scope.instances[idx].name ?? '';
    if (nextName === oldName) return true;
    if (nextName.length > 0 && scope.instances.some((inst, i) => i !== idx && inst.name === nextName)) {
      this.onNotify(`Instance name "${nextName}" is already used in this scope.`);
      return false;
    }
    this.pushUndo();
    if (nextName.length > 0) scope.instances[idx].name = nextName;
    else delete scope.instances[idx].name;

    const newRef = nextName.length > 0 ? nextName : (idx + 1);
    const matchesOld = (ref) => (oldName.length > 0 && ref === oldName) || ref === idx + 1;
    for (const ch of scope.channels) {
      if (isInstEndpoint(ch.from) && matchesOld(ch.from.instance)) ch.from.instance = newRef;
      if (isInstEndpoint(ch.to) && matchesOld(ch.to.instance)) ch.to.instance = newRef;
    }
    this.emitChange();
    this.render();
    return true;
  }

  _removeInstanceInScope(scope, scopePath, idx) {
    const oldName = scope.instances[idx]?.name;
    const oldPos = scope.instances.map((_, i) => this.positions.get(this.posKeyInst(scopePath, i)));
    const isTarget = (ref) => (typeof oldName === 'string' && oldName.length > 0 && ref === oldName) || ref === idx + 1;
    const shiftRef = (ref) => (typeof ref === 'number' && ref > idx + 1 ? ref - 1 : ref);

    scope.instances.splice(idx, 1);
    scope.channels = scope.channels.filter(
      (c) => !(isInstEndpoint(c.from) && isTarget(c.from.instance)) && !(isInstEndpoint(c.to) && isTarget(c.to.instance)),
    );
    for (const c of scope.channels) {
      if (isInstEndpoint(c.from)) c.from.instance = shiftRef(c.from.instance);
      if (isInstEndpoint(c.to)) c.to.instance = shiftRef(c.to.instance);
    }

    oldPos.splice(idx, 1);
    oldPos.forEach((p, i) => {
      if (p) this.positions.set(this.posKeyInst(scopePath, i), p);
    });
    this.positions.delete(this.posKeyInst(scopePath, scope.instances.length));
  }

  deleteInstance(idx) {
    const scope = this.getActiveScope();
    if (!scope || idx < 0 || idx >= scope.instances.length) return;
    if (scope.instances.length <= 1 && scope.nodes.length === 0) {
      this.onNotify('A graph or subgraph must keep at least 1 node or instance.');
      return;
    }
    this.pushUndo();
    this._withFlattenedMigration(() => {
      this._removeInstanceInScope(scope, this.scopePath, idx);
    });
    this.selection = null;
    this.emitChange();
    this.render();
  }

  /* ========================================================================= */
  /* Unified Cyclic-Safe Wiring (Direct ↔ Direct, Direct ↔ Inst, Inst ↔ Inst)  */
  /* ========================================================================= */

  sumOutgoingWeightForEndpoint(scope, scopePath, fromSpec, exit) {
    const fromKey = this.endpointKey(fromSpec);
    let total = 0;
    for (const c of scope.channels ?? []) {
      const rFrom = this.resolveEndpointInScope(scope, scopePath, c.from);
      if (this.endpointKey(rFrom) === fromKey && normalizeExitName(c.exit) === exit) {
        total += Math.max(0, c.weight ?? 0);
      }
    }
    // If source is an instance endpoint, include internal outgoing channels of that flattened node inside `sub`
    if (fromSpec.kind === 'inst') {
      const inst = scope.instances[fromSpec.instIdx];
      const res = inst ? this.resolveLexicalSubgraph(inst.graph, scopePath) : null;
      if (res?.subgraph) {
        const flat = this.flattenSubgraphWithEdges(res.subgraph, res.defPath);
        for (const e of flat.edges) {
          if (e.fromOffset === fromSpec.epIdx && e.exit === exit) {
            total += Math.max(0, e.weight ?? 0);
          }
        }
      }
    }
    return total;
  }

  connectWire(fromSpec, exit, toSpec) {
    const scope = this.getActiveScope();
    if (!scope || !fromSpec || !toSpec) return;
    const fromDoc = this.makeEndpointDoc(scope, this.scopePath, fromSpec);
    const toDoc = this.makeEndpointDoc(scope, this.scopePath, toSpec);
    const rFrom = this.resolveEndpointInScope(scope, this.scopePath, fromDoc);
    const rTo = this.resolveEndpointInScope(scope, this.scopePath, toDoc);
    if (!rFrom || !rTo) return;

    const cleanExit = rFrom.node?.concept
      ? (EXIT_KINDS_CONCEPT.includes(exit) ? exit : 'rest')
      : 'none';

    const fKey = this.endpointKey(rFrom);
    const tKey = this.endpointKey(rTo);
    const existingIdx = scope.channels.findIndex((c) => {
      const cf = this.resolveEndpointInScope(scope, this.scopePath, c.from);
      const ct = this.resolveEndpointInScope(scope, this.scopePath, c.to);
      return this.endpointKey(cf) === fKey
        && this.endpointKey(ct) === tKey
        && normalizeExitName(c.exit) === cleanExit;
    });
    if (existingIdx >= 0) {
      this.selection = { kind: 'channel', index: existingIdx };
      this.render();
      return;
    }

    this.pushUndo();
    const usedW = this.sumOutgoingWeightForEndpoint(scope, this.scopePath, rFrom, cleanExit);
    let w = usedW < 0.99 ? dyadicFloor(Math.min(1, 1 - usedW)) : 0.25;
    if (fKey === tKey && usedW === 0) w = 0.5;
    if (w <= 0) w = 0.25;

    scope.channels.push({
      from: fromDoc,
      to: toDoc,
      exit: cleanExit,
      weight: w,
      bandwidth: null,
    });
    this.selection = { kind: 'channel', index: scope.channels.length - 1 };
    this.emitChange();
    this.render();
  }

  normalizeExitGroup(fromSpec, exit) {
    const scope = this.getActiveScope();
    if (!scope || !fromSpec) return;
    const fromKey = this.endpointKey(fromSpec);

    let innerSum = 0;
    if (fromSpec.kind === 'inst') {
      const inst = scope.instances[fromSpec.instIdx];
      const res = inst ? this.resolveLexicalSubgraph(inst.graph, this.scopePath) : null;
      if (res?.subgraph) {
        const flat = this.flattenSubgraphWithEdges(res.subgraph, res.defPath);
        for (const e of flat.edges) {
          if (e.fromOffset === fromSpec.epIdx && e.exit === exit) {
            innerSum += Math.max(0, e.weight ?? 0);
          }
        }
      }
    }
    const avail = Math.max(0, 1 - innerSum);
    const group = scope.channels.filter((c) => {
      const cf = this.resolveEndpointInScope(scope, this.scopePath, c.from);
      return this.endpointKey(cf) === fromKey && normalizeExitName(c.exit) === exit;
    });
    const gSum = group.reduce((s, c) => s + Math.max(0, c.weight ?? 0), 0);
    if (gSum <= avail || gSum <= 0) return;

    this.pushUndo();
    for (const c of group) {
      c.weight = Math.max(1 / DYADIC_SCALE, dyadicFloor(((c.weight ?? 0) / gSum) * avail));
    }
    this.emitChange();
    this.render();
  }

  deleteSelected() {
    if (!this.selection || !this.graph) return;
    const sel = this.selection;
    if (sel.kind === 'node') return this.deleteDirectNode(sel.index);
    if (sel.kind === 'inst') return this.deleteInstance(sel.index);
    if (sel.kind === 'channel') {
      const scope = this.getActiveScope();
      if (!scope || sel.index < 0 || sel.index >= scope.channels.length) return;
      this.pushUndo();
      scope.channels.splice(sel.index, 1);
      this.selection = null;
      this.emitChange();
      this.render();
    }
  }

  /* ========================================================================= */
  /* Preset Composition: Insert into Active Scope / Replace Active Scope       */
  /* ========================================================================= */

  insertPresetIntoGraph(incomingDoc, { title = 'Preset', atPos = null } = {}) {
    const scope = this.getActiveScope();
    if (!scope || !incomingDoc) return false;
    const inc = normalizeGraphDoc(incomingDoc, this.graph.lexicon || this.activeLexiconId || DEFAULT_LEXICON_ID);
    this.pushUndo();

    const targetResMap = buildLexicalResolutionMap(this.graph);
    const incResMap = buildLexicalResolutionMap(inc);

    const subKeySet = new Set(Object.keys(scope.subgraphs ?? {}));
    const instNameSet = new Set(scope.instances.map((x) => x.name).filter(Boolean));
    const instOffset = scope.instances.length;

    const isPureModular = inc.nodes.length === 0 && inc.instances.length > 0;
    let addedSubs = 0;
    let addedInsts = 0;

    this._withFlattenedMigration(() => {
      if (isPureModular) {
        const incTopKeys = new Set(Object.keys(inc.subgraphs ?? {}));
        const incRefSitesByKey = new Map();
        for (const k of incTopKeys) incRefSitesByKey.set(k, []);
        const collectIncSites = (curSc, curPath, depth) => {
          if (!curSc || depth > MAX_SUBGRAPH_DEPTH) return;
          const entries = incResMap.get(scopePathKey(curPath)) ?? [];
          for (let instIdx = 0; instIdx < entries.length; instIdx++) {
            const entry = entries[instIdx];
            if (entry.resolved && entry.ownerPath.length === 0 && incRefSitesByKey.has(entry.targetName)) {
              incRefSitesByKey.get(entry.targetName).push({ refScopePath: curPath, instIdx });
            }
          }
          for (const ck of Object.keys(curSc.subgraphs ?? {})) {
            collectIncSites(getOwn(curSc.subgraphs, ck), [...curPath, ck], depth + 1);
          }
        };
        collectIncSites(inc, [], 0);

        const wouldIncomingRefBeCaptured = (oldSubKey, cand) => {
          for (const { refScopePath } of incRefSitesByKey.get(oldSubKey) ?? []) {
            if (isNameShadowedAlongPath(inc, [], refScopePath, cand)) {
              return true;
            }
          }
          return false;
        };

        // Choose collision-free AND lexical-capture-free target names for every incoming subgraph:
        // (i) not already in target `scope.subgraphs` (and not stealing another incoming top-level key),
        // (ii) does NOT capture any outer definition referenced in `scope` or its descendants, and
        // (iii) rewriting `oldSubKey -> cand` inside `inc` will NOT be shadowed by an inner `cand`.
        const subRemap = new Map();
        const copiedSubEntries = [];
        for (const oldSubKey of Object.keys(inc.subgraphs ?? {})) {
          const sub = getOwn(inc.subgraphs, oldSubKey);
          const nextKey = pickCaptureFreeKey(
            oldSubKey,
            (cand) =>
              !subKeySet.has(cand)
              && (cand === oldSubKey || !incTopKeys.has(cand))
              && !wouldDefinitionCaptureOuterRef(this.graph, this.scopePath, cand, targetResMap)
              && !wouldIncomingRefBeCaptured(oldSubKey, cand),
            { preserveExact: true },
          );
          subKeySet.add(nextKey);
          subRemap.set(oldSubKey, nextKey);
          const copy = clone(sub);
          delete copy.format;
          delete copy.lexicon;
          if (copy.id === oldSubKey) copy.id = nextKey;
          setOwn(scope.subgraphs, nextKey, copy);
          copiedSubEntries.push({ oldSubKey, nextKey, copy });
          addedSubs++;
        }

        // Rewrite ONLY top-level incoming lexical references inside each copied subgraph using `incResMap`.
        const rewriteCopiedSubtree = (curSc, origPath, depth) => {
          if (!curSc || depth > MAX_SUBGRAPH_DEPTH) return;
          const entries = incResMap.get(scopePathKey(origPath)) ?? [];
          for (let instIdx = 0; instIdx < (curSc.instances ?? []).length; instIdx++) {
            const entry = entries[instIdx];
            if (entry?.resolved && entry.ownerPath.length === 0 && subRemap.has(entry.targetName)) {
              curSc.instances[instIdx].graph = subRemap.get(entry.targetName);
            }
          }
          for (const ck of Object.keys(curSc.subgraphs ?? {})) {
            rewriteCopiedSubtree(getOwn(curSc.subgraphs, ck), [...origPath, ck], depth + 1);
          }
        };
        for (const { oldSubKey, nextKey, copy } of copiedSubEntries) {
          rewriteCopiedSubtree(copy, [oldSubKey], 0);
          this.layoutScope([...this.scopePath, nextKey], true);
        }

        // Append incoming instances with collision-free names
        const rootIncEntries = incResMap.get('root') ?? [];
        const instRefRemap = new Map();
        inc.instances.forEach((rawInst, oldIdx) => {
          const entry = rootIncEntries[oldIdx];
          const mappedGraph = entry?.resolved && entry.ownerPath.length === 0 && subRemap.has(entry.targetName)
            ? subRemap.get(entry.targetName)
            : (subRemap.get(rawInst.graph) ?? rawInst.graph);
          const nextName = uniqueKey(rawInst.name || mappedGraph, instNameSet);
          instNameSet.add(nextName);
          instRefRemap.set(oldIdx, nextName);
          scope.instances.push({ graph: mappedGraph, name: nextName });
          addedInsts++;
        });

        // Remap and append incoming channels
        for (const ch of inc.channels ?? []) {
          const remapEp = (ep) => {
            if (!isInstEndpoint(ep)) return ep;
            const ii = resolveInstIndex(inc, ep.instance);
            if (ii < 0) return null;
            return { instance: instRefRemap.get(ii), node: ep.node };
          };
          const fEp = remapEp(ch.from);
          const tEp = remapEp(ch.to);
          if (!fEp || !tEp) continue;
          scope.channels.push({
            from: fEp,
            to: tEp,
            exit: normalizeExitName(ch.exit),
            weight: ch.weight ?? 1,
            bandwidth: ch.bandwidth ?? null,
          });
        }
      } else {
        // Direct root graph OR mixed/nested graph: embed as a clean capture-free inline subgraph + instantiate it!
        const rawSlug = (inc.id || title || 'sub').split(':').pop();
        const subKey = pickCaptureFreeKey(
          rawSlug,
          (cand) => !subKeySet.has(cand) && !wouldDefinitionCaptureOuterRef(this.graph, this.scopePath, cand, targetResMap),
        );
        const embedded = clone(inc);
        delete embedded.format;
        delete embedded.lexicon;
        embedded.id = subKey;
        setOwn(scope.subgraphs, subKey, embedded);
        this.layoutScope([...this.scopePath, subKey], true);
        addedSubs = 1;

        const instName = uniqueKey(subKey, instNameSet);
        scope.instances.push({ graph: subKey, name: instName });
        addedInsts = 1;
      }
    });

    // Place newly added instance cards cleanly
    const basePos = atPos ?? this._findOpenPosition(this.scopePath, 320);
    for (let i = 0; i < addedInsts; i++) {
      this.positions.set(this.posKeyInst(this.scopePath, instOffset + i), {
        x: Math.round(basePos.x + (i % 3) * 320),
        y: Math.round(basePos.y + Math.floor(i / 3) * 235),
      });
    }

    this.selection = { kind: 'inst', index: instOffset };
    this.emitChange();
    this.render();
    if (typeof requestAnimationFrame === 'function') requestAnimationFrame(() => this.fitView());
    this.onNotify(`Added "${title}" into ${this.getScopeLabel()} (+${addedSubs} sub, +${addedInsts} inst)`);
    return true;
  }

  replaceActiveScopeWithPreset(incomingDoc, { title = 'Preset' } = {}) {
    if (!this.graph || !incomingDoc) return false;
    const inc = normalizeGraphDoc(incomingDoc, this.graph.lexicon || this.activeLexiconId || DEFAULT_LEXICON_ID);
    this.pushUndo();

    if (this.scopePath.length === 0) {
      this.graph = inc;
      this.positions.clear();
      this.views.clear();
      this.autoLayout(true);
      this.selection = null;
      this.onScopeChange(this.scopePath);
      this.emitChange();
      this.render();
      if (typeof requestAnimationFrame === 'function') requestAnimationFrame(() => this.fitView());
      this.onNotify(`Replaced Root Graph with "${title}"`);
      return true;
    }

    const parentPath = this.scopePath.slice(0, -1);
    const subKey = this.scopePath[this.scopePath.length - 1];
    const parent = this.getScopeAt(parentPath);
    if (!parent) return false;

    const copy = clone(inc);
    delete copy.format;
    delete copy.lexicon;
    copy.id = subKey;

    this._withFlattenedMigration(
      () => {
        setOwn(parent.subgraphs, subKey, copy);
      },
      { replacedScopePath: [...this.scopePath] },
    );

    this._migratePositionsAndViewsPrefix(this.scopePath, null);
    this.layoutScope(this.scopePath, true);
    this.selection = null;
    this.emitChange();
    this.render();
    if (typeof requestAnimationFrame === 'function') requestAnimationFrame(() => this.fitView());
    this.onNotify(`Loaded "${title}" into Subgraph "${subKey}"`);
    return true;
  }

  setDirectNodeConcept(idx, rawNextConcept) {
    const scope = this.getActiveScope();
    const node = scope?.nodes?.[idx];
    if (!scope || !node) return false;

    this.pushUndo();
    const nextConcept = rawNextConcept || null;
    node.concept = nextConcept;

    if (nextConcept) node.params = this.defaultParamsForConcept(nextConcept);
    else delete node.params;

    // Resolve EVERY outgoing channel's `from` endpoint across ALL scopes in the document
    // recursively to its actual flattened source node object (`rFrom.node === node`),
    // updating exit kinds cleanly through arbitrarily deep ancestor chains (`root -> H -> L`).
    for (const { path: scPath, scope: sc } of this._collectAllScopes()) {
      for (const ch of sc.channels ?? []) {
        const rFrom = this.resolveEndpointInScope(sc, scPath, ch.from);
        if (!rFrom || rFrom.node !== node) continue;
        if (nextConcept) {
          if (!EXIT_KINDS_CONCEPT.includes(normalizeExitName(ch.exit))) {
            ch.exit = 'rest';
          }
        } else {
          ch.exit = 'none';
        }
      }
    }

    this.emitChange();
    this.render();
    return true;
  }

  /* ========================================================================= */
  /* Rendering: Breadcrumb, Subgraph Pills, Cards & Wires                      */
  /* ========================================================================= */

  render() {
    if (!this.graph) return;
    this.ensurePositions();
    this.applyTransform();
    this.renderToolbar();
    this.renderScopeCards();
    this.renderWires();
    this.applyInspectionHighlights();
    this.renderInspector();
  }

  renderToolbar() {
    const scope = this.getActiveScope();
    if (!scope) return;

    // 1. Breadcrumb Scope Navigation (`Root › mid_0 › shell_0`)
    if (this.scopeNavEl) {
      const crumbs = [
        `<button class="layer-btn ${this.scopePath.length === 0 ? 'active' : ''}" data-crumb="0" title="Root ogmr-graph/1.0.0">Root</button>`,
      ];
      this.scopePath.forEach((seg, idx) => {
        const isLast = idx === this.scopePath.length - 1;
        crumbs.push('<span style="color:var(--muted);padding:0 1px;font-size:11px">›</span>');
        crumbs.push(
          `<button class="layer-btn ${isLast ? 'active' : ''}" data-crumb="${idx + 1}" title="Scope: ${esc(this.scopePath.slice(0, idx + 1).join(' / '))}">${esc(seg)}</button>`,
        );
      });
      if (this.scopePath.length > 0) {
        crumbs.push('<button class="layer-btn" id="bp-scope-up" title="Navigate up to parent scope" style="margin-left:2px;color:var(--accent)">↑</button>');
      }
      this.scopeNavEl.innerHTML = crumbs.join('');
      for (const b of this.scopeNavEl.querySelectorAll('[data-crumb]')) {
        b.onclick = () => {
          const depth = Number(b.dataset.crumb);
          this.setScopePath(this.scopePath.slice(0, depth));
        };
      }
      const upBtn = this.scopeNavEl.querySelector('#bp-scope-up');
      if (upBtn) upBtn.onclick = () => this.setScopePath(this.scopePath.slice(0, -1));
    }

    // 2. Subgraph Pills (`#def-pills`)
    const childSubKeys = Object.keys(scope.subgraphs ?? {});
    const useCounts = new Map();
    for (const inst of scope.instances ?? []) {
      useCounts.set(inst.graph, (useCounts.get(inst.graph) ?? 0) + 1);
    }

    if (this.scopePath.length > 0 && childSubKeys.length === 0) {
      // Leaf subgraph: show parent's sibling subgraphs for fast 1-click switching + `+ Nested`
      const parentPath = this.scopePath.slice(0, -1);
      const curKey = this.scopePath[this.scopePath.length - 1];
      const parentScope = this.getScopeAt(parentPath);
      const siblingKeys = Object.keys(parentScope?.subgraphs ?? {});
      const parentUses = new Map();
      for (const inst of parentScope?.instances ?? []) {
        parentUses.set(inst.graph, (parentUses.get(inst.graph) ?? 0) + 1);
      }
      const noMeasures = this.measureList.length === 0;
      const newSubTitle = noMeasures
        ? 'Create nested Subgraph (note: ogmr.core.v1 has 0 measures — switch to a domain lexicon or omit lexicon to validate)'
        : 'Create a nested inline Subgraph inside this Subgraph';
      this.defPillsEl.innerHTML = siblingKeys.map((k) => {
        const uses = parentUses.get(k) ?? 0;
        const active = k === curKey;
        return `<button class="def-pill ${active ? 'active' : ''}" data-sib-sub="${esc(k)}" title="Switch to Subgraph '${esc(k)}' (${uses} inst)">${esc(k)}${uses > 1 ? ` <span style="opacity:.65">×${uses}</span>` : ''}</button>`;
      }).join('') + `<button class="def-pill" id="bp-new-sub" title="${esc(newSubTitle)}">+ Sub</button>`;

      for (const b of this.defPillsEl.querySelectorAll('[data-sib-sub]')) {
        b.onclick = () => this.setScopePath([...parentPath, b.dataset.sibSub]);
      }
    } else {
      const noMeasures = this.measureList.length === 0;
      const newSubTitle = noMeasures
        ? 'Create Subgraph (note: ogmr.core.v1 has 0 measures — switch to a domain lexicon or omit lexicon to validate)'
        : 'Create a new reusable inline Subgraph in this scope';
      this.defPillsEl.innerHTML = childSubKeys.map((k) => {
        const uses = useCounts.get(k) ?? 0;
        return `<button class="def-pill" data-child-sub="${esc(k)}" title="Open inline Subgraph '${esc(k)}' (${uses} inst)">${esc(k)}${uses > 1 ? ` <span style="opacity:.65">×${uses}</span>` : ''}</button>`;
      }).join('') + `<button class="def-pill" id="bp-new-sub" title="${esc(newSubTitle)}">+ Sub</button>`;

      for (const b of this.defPillsEl.querySelectorAll('[data-child-sub]')) {
        b.onclick = () => this.setScopePath([...this.scopePath, b.dataset.childSub]);
      }
    }
    const newSubBtn = this.defPillsEl.querySelector('#bp-new-sub');
    if (newSubBtn) newSubBtn.onclick = () => this.addSubgraph('subgraph', { openAfter: true });

    // 3. Lexicon selector (Choice 2A metadata on root; populated across all 5 lexicons)
    const lexVal = this.graph.lexicon ?? '';
    if (lexVal && ![...this.lexSelectEl.options].some((o) => o.value === lexVal)) {
      this.lexSelectEl.innerHTML += `<option value="${esc(lexVal)}">${esc(lexVal)}</option>`;
    }
    this.lexSelectEl.value = lexVal;

    // 4. Unified Add Bar (Direct Nodes + Grouped Lexicon Concepts + Subgraph Instances + Presets)
    const activeLexId = this.activeLexiconId || this.lexicon?.id || DEFAULT_LEXICON_ID;
    const quickOrder = getOwn(QUICK_CONCEPTS_BY_LEXICON, activeLexId) ?? [];
    const quickConcepts = quickOrder
      .map((nm) => this.conceptMap.get(nm))
      .filter(Boolean);
    const barConcepts = quickConcepts.length > 0 ? quickConcepts : this.conceptList.slice(0, 5);

    const conceptBtns = barConcepts.map((c) => {
      const col = conceptColor(c.name);
      return `<button class="btn-sm" data-add="${esc(c.name)}" style="border-color:${col}88" title="${esc(c.doc || `Add direct ${c.name} concept node`)}">+ ${esc(c.name)}</button>`;
    }).join('');

    const conceptGroups = this.groupConcepts(this.conceptList);
    const conceptPickerHtml = conceptGroups.length > 0
      ? `<select id="bp-add-concept-select" class="bp-concept-select" title="Add any concept from ${esc(activeLexId)} (${this.conceptList.length} concepts)">
          <option value="">+ Concept (${this.conceptList.length})…</option>
          ${conceptGroups.map((g) => `<optgroup label="${esc(g.label)}">${g.items.map((c) => `<option value="${esc(c.name)}">${esc(c.name)}</option>`).join('')}</optgroup>`).join('')}
        </select>`
      : '';

    const visibleSubs = this.listVisibleSubgraphs(this.scopePath, { excludeAncestors: true });
    const instSelectHtml = visibleSubs.length > 0
      ? `<select id="bp-reuse-sub" title="Choose a lexically visible Subgraph to instantiate" style="font-size:11px;padding:2px 5px">${visibleSubs.map((s) => `<option value="${esc(s.name)}">${esc(s.name)}</option>`).join('')}</select><button class="btn-sm" id="bp-add-inst-reuse" style="border-color:rgba(99,102,241,.65)" title="Instantiate selected Subgraph in this scope">+ Inst</button>`
      : '';

    const statParts = [`${scope.nodes.length}n`];
    if (scope.instances.length > 0) statParts.push(`${scope.instances.length}i`);
    if (childSubKeys.length > 0) statParts.push(`${childSubKeys.length}sub`);
    statParts.push(`${scope.channels.length}ch`);
    const lexShort = shortLexName(activeLexId);

    this.addbarEl.innerHTML = `
      <span class="lex-pill lex-${esc(lexShort)}" title="Active Blueprint lexicon: ${esc(activeLexId)}">${esc(lexShort)}</span>
      <button class="btn-sm" data-add="router" style="border-color:rgba(148,163,184,.55)" title="Add conceptless Router / AUTO IN node">+ Router</button>
      <button class="btn-sm" data-add="lif" style="border-color:rgba(250,204,21,.55)" title="Add Leaky Integrate-and-Fire accumulator (θ > 0)">+ LIF</button>
      ${conceptBtns}
      ${conceptPickerHtml}
      <span style="width:1px;height:16px;background:var(--line);margin:0 2px"></span>
      ${instSelectHtml}
      <button class="btn-sm btn-accent" id="bp-add-new-subinst" title="Create a new inline Subgraph and instantiate it here">+ Sub+Inst</button>
      <button class="btn-sm btn-warn" id="bp-replace-scope" title="Replace active scope '${esc(this.getScopeLabel())}' with a preset">⇄ Into Scope</button>
      <button class="btn-sm btn-ok" id="bp-append-preset" title="Insert another preset into '${esc(this.getScopeLabel())}'">+ Insert Preset</button>
      <span class="node-counter">${esc(statParts.join(' · '))}</span>
    `;

    for (const b of this.addbarEl.querySelectorAll('[data-add]')) {
      b.onclick = () => this.addDirectNode(b.dataset.add);
    }
    const conceptSel = this.addbarEl.querySelector('#bp-add-concept-select');
    if (conceptSel) {
      conceptSel.onchange = () => {
        const picked = conceptSel.value;
        conceptSel.value = '';
        if (picked) this.addDirectNode(picked);
      };
    }
    const instReuseBtn = this.addbarEl.querySelector('#bp-add-inst-reuse');
    if (instReuseBtn) {
      instReuseBtn.onclick = () => {
        const sel = this.addbarEl.querySelector('#bp-reuse-sub');
        if (sel) this.addInstance(sel.value);
      };
    }
    const subInstBtn = this.addbarEl.querySelector('#bp-add-new-subinst');
    if (subInstBtn) {
      subInstBtn.onclick = () => {
        this.addSubgraph('subgraph', { openAfter: false, instantiate: true });
      };
    }
    const replaceScopeBtn = this.addbarEl.querySelector('#bp-replace-scope');
    if (replaceScopeBtn) {
      replaceScopeBtn.onclick = () => {
        this.onOpenPresetPicker({ mode: 'replace-def' });
      };
    }
    const appendPresetBtn = this.addbarEl.querySelector('#bp-append-preset');
    if (appendPresetBtn) {
      appendPresetBtn.onclick = () => {
        this.onOpenPresetPicker({ mode: 'append' });
      };
    }
  }

  summarizeConceptParams(node) {
    if (!node.concept) return '';
    const cDef = this.conceptMap.get(node.concept);
    if (!cDef?.params?.length) return '';
    const interesting = [];
    for (let i = 0; i < cDef.params.length; i++) {
      const ps = cDef.params[i];
      const val = this.getParamValue(node, cDef, i);
      const defVal = this.getDefaultParamValue(cDef.name, ps);
      const isFloor = this.isDiscreteFloorParam(cDef.name, ps);
      let fmtVal;
      if (cDef.name === 'area_polygon' && ps.name === 'sides') {
        const nSides = Math.floor(val);
        fmtVal = nSides < 3 || nSides >= 16 ? 'disk' : `${nSides}-gon`;
      } else if (isFloor) {
        fmtVal = String(Math.floor(val));
      } else {
        fmtVal = String(r3(val));
      }
      if (i < 3 || Math.abs(val - defVal) > 1e-6) {
        interesting.push(`${ps.name}=${fmtVal}`);
      }
      if (interesting.length >= 4) break;
    }
    return interesting.join(' · ');
  }

  renderScopeCards() {
    const scope = this.getActiveScope();
    if (!scope) { this.nodesEl.innerHTML = ''; return; }
    const { internalIn, externalFed, autoIn } = this.computeScopeInDegrees(this.scopePath);
    const rootFlat = this.flattenSubgraphWithEdges(this.graph, []);
    const rootMinInByInstSlot = new Map();
    for (let fi = 0; fi < rootFlat.nodes.length; fi++) {
      const deg = rootFlat.inDeg[fi] ?? 0;
      for (const slotRef of rootFlat.nodes[fi].instSlotRefs ?? []) {
        const slotKey = `${slotRef.instKey}\0${slotRef.epIdx}`;
        const prev = rootMinInByInstSlot.get(slotKey);
        if (prev === undefined || deg < prev) {
          rootMinInByInstSlot.set(slotKey, deg);
        }
      }
    }
    const cards = [];

    // 1. Direct local nodes in current scope
    scope.nodes.forEach((n, i) => {
      const pos = this.positions.get(this.posKeyNode(this.scopePath, i)) ?? { x: 48 + i * 260, y: 120 };
      const sel = this.selection?.kind === 'node' && this.selection.index === i;
      const isLif = (n.threshold ?? 0) > 0;
      const isAction = Boolean(n.concept);
      const isZeroIn = internalIn[i] === 0;
      const isAutoIn = Boolean(autoIn[i]);
      const nodeKey = makeNodeDefKey(this.scopePath, i);

      const roleCls = isAction
        ? 'role-action'
        : isLif
          ? 'role-lif'
          : isAutoIn
            ? 'role-autoin'
            : 'role-router';

      const mName = n.measure ?? 'none';
      const mCol = n.measure ? conceptColor(n.measure) : '#64748b';
      const headTitle = n.name || `node_${i + 1}`;

      const badges = [];
      if (isAutoIn) badges.push('<span class="bp-badge-autoin" title="Zero-in-degree conceptless automatic Graph IN entry">AUTO IN</span>');
      else if (isZeroIn && externalFed[i]) badges.push('<span class="bp-tag" title="Subgraph entry fed by enclosing channel">SUB IN</span>');
      if (isLif) badges.push(`<span class="bp-badge-lif" title="LIF threshold θ=${r3(n.threshold)}, leak λ=${r3(n.leak ?? 0)}">LIF θ=${r3(n.threshold)} λ=${r3(n.leak ?? 0)}</span>`);
      badges.push(`<span class="bp-tag" style="border-color:${mCol}aa;color:${mCol}">${esc(mName)}</span>`);
      if (isAction) {
        const cCol = conceptColor(n.concept);
        badges.push(`<span class="bp-tag" style="border-color:${cCol}aa;color:${cCol}">${esc(n.concept)}</span>`);
      }

      const paramLine = isAction
        ? this.summarizeConceptParams(n)
        : (isLif ? `Accumulates until θ=${r3(n.threshold)}` : 'Pass-through router');

      const outPins = isAction
        ? EXIT_KINDS_CONCEPT.map((ex) =>
          `<div class="bp-pin out bp-exit-${ex}" data-out-pin="n:${i}:${ex}" data-ep-kind="node" data-node="${i}" data-exit="${ex}"><span>${ex}</span><span class="dot"></span></div>`,
        ).join('')
        : `<div class="bp-pin out bp-exit-none" data-out-pin="n:${i}:none" data-ep-kind="node" data-node="${i}" data-exit="none"><span>none</span><span class="dot"></span></div>`;

      cards.push(`
        <div class="bp-node ${roleCls} ${sel ? 'selected' : ''}" data-node-idx="${i}" data-node-key="${esc(nodeKey)}" style="left:${pos.x}px;top:${pos.y}px;width:210px">
          <div class="bp-node-head">
            <span class="idx">#${i + 1}</span>
            <span style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(headTitle)}</span>
            <span class="st"></span>
          </div>
          <div class="bp-node-body">
            <div class="bp-tags">${badges.join('')}</div>
            <div class="bp-summary">${esc(paramLine)}</div>
            <div class="bp-pins-row">
              <div class="bp-pins-col">
                <div class="bp-pin in" data-in-pin="n:${i}" data-ep-kind="node" data-node="${i}"><span class="dot"></span><span>in</span></div>
              </div>
              <div class="bp-pins-col out">${outPins}</div>
            </div>
          </div>
        </div>
      `);
    });

    // 2. Child subgraph instances in current scope
    const graphUseCount = new Map();
    for (const inst of scope.instances) {
      graphUseCount.set(inst.graph, (graphUseCount.get(inst.graph) ?? 0) + 1);
    }

    scope.instances.forEach((inst, i) => {
      const res = this.resolveLexicalSubgraph(inst.graph, this.scopePath);
      const sub = res?.subgraph ?? null;
      const pos = this.positions.get(this.posKeyInst(this.scopePath, i)) ?? { x: 48 + (scope.nodes.length + i) * 320, y: 48 };
      const sel = this.selection?.kind === 'inst' && this.selection.index === i;
      const uses = graphUseCount.get(inst.graph) ?? 1;
      const instKey = makeInstCardKey(this.scopePath, i);
      const eps = this.getInstanceEndpoints(scope, this.scopePath, i);
      const flatCount = sub ? this.flattenSubgraphNodes(sub, res.defPath).length : 0;
      const nestedInstCount = sub?.instances?.length ?? 0;

      const nodeRows = eps.map((ep) => {
        const n = ep.node;
        const slotKey = `${instKey}\0${ep.epIdx}`;
        let totalInDeg;
        if (rootMinInByInstSlot.has(slotKey)) {
          totalInDeg = rootMinInByInstSlot.get(slotKey);
        } else {
          const scopeExtIn = (scope.channels ?? []).filter((ch) => {
            const rTo = this.resolveEndpointInScope(scope, this.scopePath, ch.to);
            return rTo?.kind === 'inst' && rTo.instIdx === i && rTo.epIdx === ep.epIdx;
          }).length;
          totalInDeg = (ep.internalInDeg ?? 0) + scopeExtIn;
        }
        const isAutoIn = isAutoInNode(n, totalInDeg);
        const mCol = n?.measure ? conceptColor(n.measure) : '#94a3b8';

        const outHtml = n?.concept
          ? EXIT_KINDS_CONCEPT.map((ex) =>
            `<span class="bp-pin out bp-exit-${ex}" data-out-pin="i:${i}:${ep.epIdx}:${ex}" data-ep-kind="inst" data-inst="${i}" data-ep-idx="${ep.epIdx}" data-exit="${ex}" title="${esc(ep.label)}.${ex}" style="gap:2px;font-size:9.5px"><span>${EXIT_SHORT[ex]}</span><span class="dot" style="margin-right:0;width:9px;height:9px"></span></span>`,
          ).join('')
          : `<span class="bp-pin out bp-exit-none" data-out-pin="i:${i}:${ep.epIdx}:none" data-ep-kind="inst" data-inst="${i}" data-ep-idx="${ep.epIdx}" data-exit="none" title="${esc(ep.label)}.none" style="gap:2px;font-size:9.5px"><span>out</span><span class="dot" style="margin-right:0;width:9px;height:9px"></span></span>`;

        return `
          <div style="display:flex;align-items:center;justify-content:space-between;gap:4px;padding:2px 0;border-top:1px solid rgba(255,255,255,0.04)">
            <div class="bp-pin in" data-in-pin="i:${i}:${ep.epIdx}" data-ep-kind="inst" data-inst="${i}" data-ep-idx="${ep.epIdx}" title="Input to ${esc(ep.label)} (${esc(n?.measure ?? 'none')})" style="min-width:0;overflow:hidden">
              <span class="dot" style="border-color:${isAutoIn ? '#34d399' : mCol}"></span>
              <span style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap;color:${isAutoIn ? '#a7f3d0' : 'var(--ink)'}">${esc(ep.label)}</span>
            </div>
            <div style="display:inline-flex;align-items:center;gap:5px;flex-shrink:0;margin-right:-4px">
              ${outHtml}
            </div>
          </div>
        `;
      }).join('');

      const lifCount = (sub?.nodes ?? []).filter((n) => (n.threshold ?? 0) > 0).length;
      const diveAttr = res ? `data-dive-path="${esc(JSON.stringify(res.defPath))}"` : '';

      cards.push(`
        <div class="bp-node inst-node role-inst ${sel ? 'selected' : ''}" data-inst-idx="${i}" data-inst-key="${esc(instKey)}" data-inst-graph="${esc(inst.graph)}" style="left:${pos.x}px;top:${pos.y}px;width:254px">
          <div class="bp-node-head">
            <span class="idx">I${i + 1}</span>
            <span style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(inst.name || inst.graph)}</span>
            <span class="st badge ok">${esc(inst.graph)}</span>
          </div>
          <div class="bp-node-body">
            <div class="bp-tags">
              <span class="bp-tag" title="Target subgraph">${esc(inst.graph)}</span>
              <span class="bp-tag">${flatCount}n</span>
              ${nestedInstCount > 0 ? `<span class="bp-tag" style="border-color:#38bdf8;color:#bae6fd">${nestedInstCount} nested</span>` : ''}
              ${uses > 1 ? `<span class="bp-tag" style="border-color:#818cf8;color:#c7d2fe">shared ×${uses}</span>` : ''}
              ${lifCount > 0 ? `<span class="bp-badge-lif">${lifCount} LIF</span>` : ''}
            </div>
            ${res ? `<div style="display:flex;justify-content:flex-end"><button class="btn-sm btn-accent" ${diveAttr} style="font-size:10px;padding:1px 6px">Edit Subgraph ▸</button></div>` : '<div style="font-size:10px;color:#fda4af">Unresolved subgraph ref</div>'}
            <div style="display:flex;flex-direction:column;gap:1px;margin-top:2px">${nodeRows}</div>
          </div>
        </div>
      `);
    });

    this.nodesEl.innerHTML = cards.join('');
    this.bindNodeCards();
  }

  pinWorldCenter(selector) {
    const el = this.nodesEl.querySelector(selector);
    if (!el) return null;
    const dot = el.querySelector('.dot') ?? el;
    const r = dot.getBoundingClientRect();
    return this.screenToWorld(r.left + r.width / 2, r.top + r.height / 2);
  }

  wireGeometry(a, b, { isSelf = false, parallelIdx = 0, parallelTotal = 1 } = {}) {
    const spread = (parallelIdx - (parallelTotal - 1) / 2) * 26;
    if (isSelf) {
      const lift = 95 + parallelIdx * 34;
      const d = `M ${a.x} ${a.y} C ${a.x + 85} ${a.y - lift}, ${b.x - 85} ${b.y - lift}, ${b.x} ${b.y}`;
      return { d, lx: (a.x + b.x) / 2, ly: Math.min(a.y, b.y) - lift * 0.75 };
    }
    if (b.x <= a.x + 18) {
      const drop = 115 + Math.min(120, Math.abs(a.x - b.x) * 0.22) + parallelIdx * 30;
      const d = `M ${a.x} ${a.y} C ${a.x + 95} ${a.y + drop}, ${b.x - 95} ${b.y + drop}, ${b.x} ${b.y}`;
      return { d, lx: (a.x + b.x) / 2, ly: Math.max(a.y, b.y) + drop * 0.74 };
    }
    const dx = Math.max(52, Math.abs(b.x - a.x) * 0.5);
    const cy1 = a.y + spread * 0.5;
    const cy2 = b.y + spread * 0.5;
    const d = `M ${a.x} ${a.y} C ${a.x + dx} ${cy1}, ${b.x - dx} ${cy2}, ${b.x} ${b.y}`;
    return { d, lx: (a.x + b.x) / 2, ly: (a.y + b.y) / 2 + spread * 0.38 };
  }

  renderWires() {
    const scope = this.getActiveScope();
    if (!scope) return;
    const wires = [];

    const pairTotals = new Map();
    const pairSeen = new Map();
    const resolvedChs = (scope.channels ?? []).map((c, idx) => {
      const rFrom = this.resolveEndpointInScope(scope, this.scopePath, c.from);
      const rTo = this.resolveEndpointInScope(scope, this.scopePath, c.to);
      if (rFrom && rTo) {
        const cardFrom = rFrom.kind === 'node' ? `n:${rFrom.nodeIdx}` : `i:${rFrom.instIdx}`;
        const cardTo = rTo.kind === 'node' ? `n:${rTo.nodeIdx}` : `i:${rTo.instIdx}`;
        const pk = `${cardFrom}->${cardTo}`;
        pairTotals.set(pk, (pairTotals.get(pk) ?? 0) + 1);
      }
      return { c, idx, rFrom, rTo };
    });

    for (const { c, idx, rFrom, rTo } of resolvedChs) {
      if (!rFrom || !rTo) continue;
      const exit = normalizeExitName(c.exit);
      const outSel = rFrom.kind === 'node'
        ? `[data-out-pin="n:${rFrom.nodeIdx}:${exit}"]`
        : `[data-out-pin="i:${rFrom.instIdx}:${rFrom.epIdx}:${exit}"]`;
      const inSel = rTo.kind === 'node'
        ? `[data-in-pin="n:${rTo.nodeIdx}"]`
        : `[data-in-pin="i:${rTo.instIdx}:${rTo.epIdx}"]`;
      const a = this.pinWorldCenter(outSel);
      const b = this.pinWorldCenter(inSel);
      if (!a || !b) continue;

      const cardFrom = rFrom.kind === 'node' ? `n:${rFrom.nodeIdx}` : `i:${rFrom.instIdx}`;
      const cardTo = rTo.kind === 'node' ? `n:${rTo.nodeIdx}` : `i:${rTo.instIdx}`;
      const pk = `${cardFrom}->${cardTo}`;
      const pIdx = pairSeen.get(pk) ?? 0;
      pairSeen.set(pk, pIdx + 1);

      const srcN = rFrom.node;
      const dstN = rTo.node;
      const route = this.getRoute(srcN?.measure, dstN?.measure);
      const bwTxt = c.bandwidth !== null && c.bandwidth !== undefined && c.bandwidth > 0 ? `B=${fmtBw(c.bandwidth)}` : null;
      const routeTxt = srcN?.measure && dstN?.measure && srcN.measure !== dstN.measure
        ? (route ? `×${r3(route.rate)}` : 'no route')
        : null;

      const fromKey = rFrom.kind === 'node'
        ? makeNodeDefKey(this.scopePath, rFrom.nodeIdx)
        : makeInstCardKey(this.scopePath, rFrom.instIdx);
      const wireKey = makeWireKey(this.scopePath, idx);

      wires.push({
        a, b, exit,
        isSelf: cardFrom === cardTo,
        parallelIdx: pIdx,
        parallelTotal: pairTotals.get(pk) ?? 1,
        weightTxt: fmtPct(c.weight),
        bwTxt,
        routeTxt,
        routeMissing: Boolean(srcN?.measure && dstN?.measure && srcN.measure !== dstN.measure && !route),
        sel: this.selection?.kind === 'channel' && this.selection.index === idx,
        meta: { kind: 'channel', index: idx },
        fromKey,
        wireKey,
      });
    }

    const parts = wires.map((w, idx) => {
      const { d, lx, ly } = this.wireGeometry(w.a, w.b, {
        isSelf: w.isSelf,
        parallelIdx: w.parallelIdx,
        parallelTotal: w.parallelTotal,
      });
      const col = EXIT_COLOR[w.exit] ?? EXIT_COLOR.none;
      const chips = [w.weightTxt];
      if (w.bwTxt) chips.push(w.bwTxt);
      if (w.routeTxt) chips.push(w.routeTxt);
      const pillText = chips.join(' · ');
      const pillW = Math.max(38, pillText.length * 6.2 + 12);
      const pillStroke = w.sel ? '#facc15' : (w.routeMissing ? '#f43f5e' : col);

      return `
        <path class="bp-wire-hit" d="${d}" data-wire-idx="${idx}" />
        <path class="bp-wire bp-exit-${w.exit} ${w.sel ? 'selected' : ''}" d="${d}" data-from-key="${esc(w.fromKey)}" data-wire-exit="${w.exit}" data-wire-key="${esc(w.wireKey)}" />
        <g class="bp-wire-pill" data-wire-idx="${idx}" transform="translate(${lx},${ly})">
          <rect x="${-pillW / 2}" y="-9.5" width="${pillW}" height="19" rx="9.5" fill="#0d131f" stroke="${pillStroke}" stroke-width="1.25" />
          <text text-anchor="middle" y="3.5" fill="${w.routeMissing ? '#fda4af' : '#e6edf3'}" font-size="9.5" font-weight="600">${esc(pillText)}</text>
        </g>
      `;
    });

    if (this.wireDrag) {
      const { d } = this.wireGeometry(
        { x: this.wireDrag.x1, y: this.wireDrag.y1 },
        { x: this.wireDrag.x2, y: this.wireDrag.y2 },
      );
      const col = EXIT_COLOR[this.wireDrag.exit] ?? '#38bdf8';
      parts.push(`<path class="bp-wire-draft" d="${d}" style="stroke:${col}" />`);
    }

    this.wiresSvg.innerHTML = parts.join('');
    for (const el of this.wiresSvg.querySelectorAll('[data-wire-idx]')) {
      el.addEventListener('mousedown', (ev) => {
        ev.stopPropagation();
        const w = wires[Number(el.dataset.wireIdx)];
        if (w) {
          this.selection = w.meta;
          this.render();
        }
      });
    }
    this.applyInspectionHighlights();
  }

  /* ========================================================================= */
  /* Canvas, Card & Wire Drag Interaction                                      */
  /* ========================================================================= */

  bindNodeCards() {
    for (const card of this.nodesEl.querySelectorAll('.bp-node')) {
      const head = card.querySelector('.bp-node-head');
      const nodeIdx = card.dataset.nodeIdx !== undefined ? Number(card.dataset.nodeIdx) : null;
      const instIdx = card.dataset.instIdx !== undefined ? Number(card.dataset.instIdx) : null;

      card.addEventListener('mousedown', (ev) => {
        if (ev.target.closest('.bp-pin') || ev.target.closest('button')) return;
        ev.stopPropagation();
        if (nodeIdx !== null && !(this.selection?.kind === 'node' && this.selection.index === nodeIdx)) {
          this.selection = { kind: 'node', index: nodeIdx };
          this.render();
        } else if (instIdx !== null && !(this.selection?.kind === 'inst' && this.selection.index === instIdx)) {
          this.selection = { kind: 'inst', index: instIdx };
          this.render();
        }
      });

      if (instIdx !== null) {
        card.addEventListener('dblclick', (ev) => {
          if (ev.target.closest('.bp-pin')) return;
          const scope = this.getActiveScope();
          const gName = scope?.instances?.[instIdx]?.graph;
          const res = gName ? this.resolveLexicalSubgraph(gName, this.scopePath) : null;
          if (res) this.setScopePath(res.defPath);
        });
      }

      head.addEventListener('mousedown', (ev) => {
        if (ev.button !== 0) return;
        ev.stopPropagation();
        const key = nodeIdx !== null
          ? this.posKeyNode(this.scopePath, nodeIdx)
          : this.posKeyInst(this.scopePath, instIdx);
        const startPos = this.positions.get(key) ?? {
          x: parseFloat(card.style.left) || 0,
          y: parseFloat(card.style.top) || 0,
        };
        const startWorld = this.screenToWorld(ev.clientX, ev.clientY);
        this.draggingCard = { key, card, startPos, startWorld };
      });
    }

    for (const btn of this.nodesEl.querySelectorAll('[data-dive-path]')) {
      btn.onclick = (ev) => {
        ev.stopPropagation();
        try {
          const nextPath = JSON.parse(btn.dataset.divePath);
          if (Array.isArray(nextPath)) this.setScopePath(nextPath);
        } catch { /* ignore */ }
      };
    }

    for (const pin of this.nodesEl.querySelectorAll('[data-out-pin]')) {
      pin.addEventListener('mousedown', (ev) => {
        if (ev.button !== 0) return;
        ev.stopPropagation();
        const p = this.pinWorldCenter(`[data-out-pin="${pin.dataset.outPin}"]`) ?? this.screenToWorld(ev.clientX, ev.clientY);
        const exit = pin.dataset.exit || 'none';
        const fromSpec = pin.dataset.epKind === 'node'
          ? { kind: 'node', nodeIdx: Number(pin.dataset.node) }
          : { kind: 'inst', instIdx: Number(pin.dataset.inst), epIdx: Number(pin.dataset.epIdx) };
        this.wireDrag = {
          fromSpec,
          exit,
          x1: p.x, y1: p.y, x2: p.x, y2: p.y,
        };
        this.renderWires();
      });
    }
  }

  bindViewportEvents() {
    this.viewport.addEventListener('mousedown', (ev) => {
      this.closeCtxMenu();
      if (ev.button === 1 || (ev.button === 0 && !ev.target.closest('.bp-node') && !ev.target.closest('.bp-wire-pill'))) {
        if (ev.button === 0 && !ev.target.closest('.bp-node') && !ev.target.closest('.bp-wire-pill') && !ev.target.closest('.bp-wire-hit')) {
          this.selection = null;
          this.renderInspector();
          this.renderWires();
          for (const el of this.nodesEl.querySelectorAll('.bp-node.selected')) el.classList.remove('selected');
        }
        const v = this.getView();
        this.panning = { startX: ev.clientX, startY: ev.clientY, tx: v.tx, ty: v.ty };
        this.viewport.classList.add('panning');
      }
    });

    window.addEventListener('mousemove', (ev) => {
      if (this.draggingCard) {
        const w = this.screenToWorld(ev.clientX, ev.clientY);
        const nx = Math.round(this.draggingCard.startPos.x + (w.x - this.draggingCard.startWorld.x));
        const ny = Math.round(this.draggingCard.startPos.y + (w.y - this.draggingCard.startWorld.y));
        this.positions.set(this.draggingCard.key, { x: nx, y: ny });
        this.draggingCard.card.style.left = `${nx}px`;
        this.draggingCard.card.style.top = `${ny}px`;
        this.renderWires();
      } else if (this.panning) {
        const v = this.getView();
        v.tx = this.panning.tx + (ev.clientX - this.panning.startX);
        v.ty = this.panning.ty + (ev.clientY - this.panning.startY);
        this.applyTransform();
      } else if (this.wireDrag) {
        const w = this.screenToWorld(ev.clientX, ev.clientY);
        this.wireDrag.x2 = w.x;
        this.wireDrag.y2 = w.y;
        this.renderWires();
      }
    });

    window.addEventListener('mouseup', (ev) => {
      if (this.draggingCard) this.draggingCard = null;
      if (this.panning) {
        this.panning = null;
        this.viewport.classList.remove('panning');
      }
      if (this.wireDrag) {
        const drag = this.wireDrag;
        this.wireDrag = null;
        const hitEl = document.elementFromPoint(ev.clientX, ev.clientY);
        const targetPin = hitEl?.closest('[data-in-pin]');
        const targetCard = !targetPin ? hitEl?.closest('.bp-node[data-node-idx], .bp-node[data-inst-idx]') : null;

        let toSpec = null;
        if (targetPin) {
          toSpec = targetPin.dataset.epKind === 'node'
            ? { kind: 'node', nodeIdx: Number(targetPin.dataset.node) }
            : { kind: 'inst', instIdx: Number(targetPin.dataset.inst), epIdx: Number(targetPin.dataset.epIdx) };
        } else if (targetCard?.dataset.nodeIdx !== undefined) {
          toSpec = { kind: 'node', nodeIdx: Number(targetCard.dataset.nodeIdx) };
        } else if (targetCard?.dataset.instIdx !== undefined) {
          const toInst = Number(targetCard.dataset.instIdx);
          const scope = this.getActiveScope();
          const eps = this.getInstanceEndpoints(scope, this.scopePath, toInst);
          const entryEp = eps.find((e) => e.isAutoIn) ?? eps.find((e) => e.isZeroIn) ?? eps[0];
          if (entryEp) {
            toSpec = { kind: 'inst', instIdx: toInst, epIdx: entryEp.epIdx };
          }
        }

        if (toSpec) this.connectWire(drag.fromSpec, drag.exit, toSpec);
        else this.renderWires();
      }
    });

    this.viewport.addEventListener('wheel', (ev) => {
      ev.preventDefault();
      const v = this.getView();
      const rect = this.viewport.getBoundingClientRect();
      const mx = ev.clientX - rect.left;
      const my = ev.clientY - rect.top;
      const factor = ev.deltaY < 0 ? 1.12 : 0.89;
      const next = clamp(v.scale * factor, 0.22, 2.2);
      v.tx = mx - ((mx - v.tx) / v.scale) * next;
      v.ty = my - ((my - v.ty) / v.scale) * next;
      v.scale = next;
      this.applyTransform();
    }, { passive: false });

    this.viewport.addEventListener('contextmenu', (ev) => {
      ev.preventDefault();
      const worldPos = this.screenToWorld(ev.clientX, ev.clientY);
      this.openCtxMenu(ev.clientX, ev.clientY, worldPos);
    });
    window.addEventListener('click', (ev) => {
      if (!ev.target.closest('.ctx-menu')) this.closeCtxMenu();
    });

    window.addEventListener('keydown', (ev) => {
      if (ev.target.matches('input, select, textarea')) return;
      if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'z') {
        ev.preventDefault();
        this.undo();
      } else if (ev.key === 'Delete' || ev.key === 'Backspace') {
        if (this.selection) {
          ev.preventDefault();
          this.deleteSelected();
        }
      }
    });
  }

  openCtxMenu(cx, cy, worldPos) {
    const m = this.ctxMenuEl;
    const conceptGroups = this.groupConcepts(this.conceptList);
    const conceptSections = conceptGroups.map((g) => `
      <div class="ctx-head" style="margin-top:3px;border-top:1px solid var(--line);padding-top:4px">${esc(g.label)}</div>
      ${g.items.map((c) => {
        const col = conceptColor(c.name);
        return `<button class="ctx-item" data-add="${esc(c.name)}" title="${esc(c.doc || '')}"><span class="ctx-dot" style="background:${col}"></span>${esc(c.name)}</button>`;
      }).join('')}
    `).join('');
    const visibleSubs = this.listVisibleSubgraphs(this.scopePath, { excludeAncestors: true });

    m.innerHTML = `
      <div class="ctx-head">Add Direct Node</div>
      <button class="ctx-item" data-add="router"><span class="ctx-dot" style="background:#94a3b8"></span>Router / AUTO IN</button>
      <button class="ctx-item" data-add="lif"><span class="ctx-dot" style="background:#facc15"></span>LIF Accumulator (θ &gt; 0)</button>
      ${conceptSections}
      <div class="ctx-head" style="margin-top:4px;border-top:1px solid var(--line);padding-top:5px">Subgraph Instances</div>
      <button class="ctx-item" data-a="new-subinst"><span class="ctx-dot" style="background:var(--role-inst)"></span>New Subgraph + Instance</button>
      ${visibleSubs.slice(0, 8).map((s) => `<button class="ctx-item" data-reuse="${esc(s.name)}"><span class="ctx-dot" style="background:#818cf8"></span>Instantiate "${esc(s.name)}"</button>`).join('')}
      <div class="ctx-head" style="margin-top:4px;border-top:1px solid var(--line);padding-top:5px">Presets</div>
      <button class="ctx-item" data-preset="append"><span class="ctx-dot" style="background:#10b981"></span>Insert Preset here…</button>
      <button class="ctx-item" data-preset="replace-def"><span class="ctx-dot" style="background:#f59e0b"></span>Replace "${esc(this.getScopeLabel())}"…</button>
    `;

    for (const b of m.querySelectorAll('[data-add]')) {
      b.onclick = () => { this.closeCtxMenu(); this.addDirectNode(b.dataset.add, worldPos); };
    }
    m.querySelector('[data-a="new-subinst"]').onclick = () => {
      this.closeCtxMenu();
      this.addSubgraph('subgraph', { openAfter: false, instantiate: true, atPos: worldPos });
    };
    for (const b of m.querySelectorAll('[data-reuse]')) {
      b.onclick = () => { this.closeCtxMenu(); this.addInstance(b.dataset.reuse, worldPos); };
    }
    m.querySelector('[data-preset="append"]').onclick = () => {
      this.closeCtxMenu();
      this.onOpenPresetPicker({ mode: 'append', atPos: worldPos });
    };
    m.querySelector('[data-preset="replace-def"]').onclick = () => {
      this.closeCtxMenu();
      this.onOpenPresetPicker({ mode: 'replace-def' });
    };

    m.style.left = `${Math.min(window.innerWidth - 220, cx)}px`;
    m.style.top = `${Math.min(window.innerHeight - 360, cy)}px`;
    m.classList.add('open');
  }

  closeCtxMenu() {
    this.ctxMenuEl.classList.remove('open');
  }

  /* ========================================================================= */
  /* Data-Driven Node, Instance, Channel & Scope Overview Inspectors           */
  /* ========================================================================= */

  sliderHtml(id, label, val, min, max, step = null, opts = {}) {
    const isFloor = Boolean(opts.discreteFloor);
    const span = Math.max(1e-6, max - min);
    const st = isFloor ? 1 : (step ?? (span <= 2 ? 0.01 : span <= 20 ? 0.05 : span <= 100 ? 0.25 : 1));
    const displayVal = isFloor ? Math.floor(val) : r4(val);
    const clampedSlider = isFloor ? Math.floor(clamp(val, min, max)) : clamp(val, min, max);
    const titleAttr = opts.doc ? ` title="${esc(opts.doc)}"` : '';
    const floorBadge = isFloor
      ? ' <span class="bp-badge-floor" title="Discrete mathematical count evaluated via Math.floor(n)">floor(n)</span>'
      : '';
    const hintHtml = opts.hint
      ? `<div class="field-hint">${esc(opts.hint)}</div>`
      : '';
    return `
      <div class="field"${titleAttr}>
        <div class="field-row">
          <span>${esc(label)}${floorBadge}</span>
          <input type="number" class="field-num" data-num-for="${esc(id)}" min="${min}" max="${max}" step="${st}" value="${displayVal}">
        </div>
        <input type="range" data-bind="${esc(id)}" min="${min}" max="${max}" step="${st}" value="${clampedSlider}">
        ${hintHtml}
      </div>
    `;
  }

  bindSlider(container, bindKey, onValue, { liveRender = true, discreteFloor = false } = {}) {
    const el = container.querySelector(`[data-bind="${bindKey}"]`);
    if (!el) return;
    const numEl = container.querySelector(`[data-num-for="${bindKey}"]`);
    const mn = Number(el.min);
    const mx = Number(el.max);
    const apply = (raw) => {
      const bounded = clamp(raw, mn, mx);
      const v = discreteFloor ? Math.floor(bounded) : r4(bounded);
      onValue(v);
      this.emitChange();
      if (liveRender) {
        this.renderScopeCards();
        this.renderWires();
      }
      return v;
    };
    el.addEventListener('pointerdown', () => this.pushUndo());
    el.addEventListener('input', () => {
      const v = apply(Number(el.value));
      if (numEl) numEl.value = String(v);
    });
    if (numEl) {
      numEl.addEventListener('change', () => {
        const raw = Number(numEl.value);
        if (!Number.isFinite(raw)) return;
        this.pushUndo();
        const v = apply(raw);
        numEl.value = String(v);
        el.value = String(clamp(v, mn, mx));
      });
    }
  }

  buildEndpointOptionsHtml(scope, scopePath, selectedKey) {
    const groups = [];
    if (scope.nodes.length > 0) {
      const opts = scope.nodes.map((n, ni) => {
        const k = `n:${ni}`;
        return `<option value="${k}" ${k === selectedKey ? 'selected' : ''}>#${ni + 1}: ${esc(n.name || `node_${ni + 1}`)}</option>`;
      }).join('');
      groups.push(`<optgroup label="Direct Nodes">${opts}</optgroup>`);
    }
    scope.instances.forEach((inst, ii) => {
      const eps = this.getInstanceEndpoints(scope, scopePath, ii);
      if (eps.length === 0) return;
      const opts = eps.map((ep) => {
        const k = `i:${ii}:${ep.epIdx}`;
        const suffix = ep.isDirect ? '' : ` (#${ep.epIdx + 1}, nested)`;
        return `<option value="${k}" ${k === selectedKey ? 'selected' : ''}>${esc(instLabelOf(scope, ii))}:${esc(ep.label)}${esc(suffix)}</option>`;
      }).join('');
      groups.push(`<optgroup label="Instance I${ii + 1}: ${esc(inst.name || inst.graph)}">${opts}</optgroup>`);
    });
    return groups.join('');
  }

  parseEndpointOptionKey(val) {
    if (!val) return null;
    const parts = String(val).split(':');
    if (parts[0] === 'n' && parts.length === 2) {
      return { kind: 'node', nodeIdx: Number(parts[1]) };
    }
    if (parts[0] === 'i' && parts.length === 3) {
      return { kind: 'inst', instIdx: Number(parts[1]), epIdx: Number(parts[2]) };
    }
    return null;
  }

  renderInspector() {
    const el = this.inspectorEl;
    if (!this.graph) { el.innerHTML = ''; return; }
    const sel = this.selection;

    if (!sel) {
      this.renderOverviewInspector(el);
      return;
    }
    if (sel.kind === 'node') {
      this.renderNodeInspector(el, sel.index);
      return;
    }
    if (sel.kind === 'inst') {
      this.renderInstanceInspector(el, sel.index);
      return;
    }
    if (sel.kind === 'channel') {
      this.renderChannelInspector(el, sel.index);
    }
  }

  renderOverviewInspector(el) {
    const scope = this.getActiveScope();
    if (!scope) return;
    const isRoot = this.scopePath.length === 0;
    const subKeys = Object.keys(scope.subgraphs ?? {});
    const { autoIn } = this.computeScopeInDegrees(this.scopePath);
    const autoInNodes = scope.nodes
      .map((n, i) => (autoIn[i] ? (n.name || `#${i + 1}`) : null))
      .filter(Boolean);
    const rootFlatForOverview = isRoot ? this.flattenSubgraphWithEdges(this.graph, []) : null;
    const hasAnyRootAutoIn = Boolean(
      rootFlatForOverview?.nodes.some((fn, fi) => isAutoInNode(fn.node, rootFlatForOverview.inDeg[fi] ?? 0)),
    );
    const lifCount = scope.nodes.filter((n) => (n.threshold ?? 0) > 0).length;
    const flattenedCount = this.flattenSubgraphNodes(scope, this.scopePath).length;

    const childSubsHtml = subKeys.length > 0
      ? subKeys.map((k) => {
          const s = getOwn(scope.subgraphs, k);
          const sFlat = this.flattenSubgraphNodes(s, [...this.scopePath, k]).length;
          return `
            <div class="ch-card" style="cursor:pointer" data-open-sub="${esc(k)}">
              <div class="field-row">
                <b>${esc(k)}</b>
                <span class="field-val">${sFlat}n${s.instances?.length ? ` · ${s.instances.length}i` : ''} ▸</span>
              </div>
            </div>
          `;
        }).join('')
      : '<div style="font-size:10.5px;color:var(--muted)">No inline subgraphs in this scope.</div>';

    if (!isRoot) {
      const parentPath = this.scopePath.slice(0, -1);
      const curKey = this.scopePath[this.scopePath.length - 1];
      const parentLabel = parentPath.length === 0 ? 'Root Graph' : parentPath.join(' / ');

      el.innerHTML = `
        <div class="insp-title">
          <span>Subgraph Overview</span>
          <button class="btn-sm" id="sub-up-btn">↑ ${esc(parentLabel)}</button>
        </div>
        <div class="insp-sec">
          <div class="insp-sec-head"><span>Subgraph Identity</span></div>
          <div class="field">
            <div style="display:flex;gap:4px">
              <input id="sub-rename-in" type="text" value="${esc(curKey)}" style="flex:1;font-size:11.5px;padding:3px 6px">
              <button class="btn-sm" id="sub-rename-btn">Rename</button>
            </div>
          </div>
          <div style="display:flex;gap:4px">
            <button class="btn-sm btn-accent" id="sub-dup-btn" style="flex:1">Duplicate</button>
            <button class="btn-sm btn-danger" id="sub-del-btn" style="flex:1">Delete</button>
          </div>
        </div>
        <div class="insp-sec">
          <div class="insp-sec-head"><span>Scope Topology</span></div>
          <div class="field-row"><span>Direct Nodes</span><span class="field-val">${scope.nodes.length}</span></div>
          <div class="field-row"><span>Child Instances</span><span class="field-val">${scope.instances.length}</span></div>
          <div class="field-row"><span>Channels</span><span class="field-val">${scope.channels.length}</span></div>
          <div class="field-row"><span>Flattened Nodes</span><span class="field-val">${flattenedCount}</span></div>
          <div class="field-row"><span>LIF Nodes</span><span class="field-val">${lifCount}</span></div>
          <div class="field-row"><span>AUTO IN</span><span class="field-val">${esc(autoInNodes.join(', ') || 'none')}</span></div>
        </div>
        <div class="insp-sec">
          <div class="insp-sec-head"><span>Nested Subgraphs (${subKeys.length})</span><button class="btn-sm" id="insp-add-sub" style="padding:0 5px;font-size:10px">+ Sub</button></div>
          ${childSubsHtml}
        </div>
      `;
      el.querySelector('#sub-up-btn').onclick = () => this.setScopePath(parentPath);
      const renameInput = el.querySelector('#sub-rename-in');
      el.querySelector('#sub-rename-btn').onclick = () => this.renameSubgraph(parentPath, curKey, renameInput.value);
      renameInput.onkeydown = (ev) => { if (ev.key === 'Enter') this.renameSubgraph(parentPath, curKey, renameInput.value); };
      el.querySelector('#sub-dup-btn').onclick = () => this.duplicateActiveSubgraph();
      el.querySelector('#sub-del-btn').onclick = () => this.deleteSubgraph(parentPath, curKey);
      el.querySelector('#insp-add-sub').onclick = () => this.addSubgraph('subgraph', { openAfter: true });
      for (const c of el.querySelectorAll('[data-open-sub]')) {
        c.onclick = () => this.setScopePath([...this.scopePath, c.dataset.openSub]);
      }
      return;
    }

    el.innerHTML = `
      <div class="insp-title"><span>Graph Overview</span><span class="badge ok">ogmr-graph/1.0.0</span></div>
      <div class="insp-sec">
        <div class="insp-sec-head"><span>Root Metadata</span></div>
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">Graph ID (optional)</span>
          <input id="graph-id-in" type="text" value="${esc(this.graph.id ?? '')}" placeholder="custom:graph">
        </div>
        <div class="field-row"><span>Lexicon</span><span class="lex-pill lex-${esc(shortLexName(this.graph.lexicon || this.activeLexiconId))}">${esc(this.graph.lexicon || '(inherited)')}</span></div>
      </div>
      <div class="insp-sec">
        <div class="insp-sec-head"><span>Topology</span></div>
        <div class="field-row"><span>Direct Nodes</span><span class="field-val">${scope.nodes.length}</span></div>
        <div class="field-row"><span>Child Instances</span><span class="field-val">${scope.instances.length}</span></div>
        <div class="field-row"><span>Channels</span><span class="field-val">${scope.channels.length}</span></div>
        <div class="field-row"><span>Flattened Nodes</span><span class="field-val">${flattenedCount}</span></div>
        <div class="field-row"><span>LIF Nodes</span><span class="field-val">${lifCount}</span></div>
        <div class="field-row"><span>Root AUTO IN</span><span class="field-val">${esc(autoInNodes.join(', ') || (hasAnyRootAutoIn ? 'via instances' : 'none'))}</span></div>
      </div>
      <div class="insp-sec">
        <div class="insp-sec-head"><span>Inline Subgraphs (${subKeys.length})</span><button class="btn-sm" id="insp-add-sub" style="padding:0 5px;font-size:10px">+ Sub</button></div>
        ${childSubsHtml}
      </div>
      <div class="insp-sec">
        <div class="insp-sec-head"><span>Unified Graph Tips</span></div>
        <div style="font-size:11px;color:var(--muted);line-height:1.5">
          • Mix direct <b>nodes</b> and reusable subgraph <b>instances</b> freely in any scope.<br>
          • Double-click any instance card to drill into its inline <b>Subgraph</b> (including nested subgraphs).<br>
          • Zero-in-degree conceptless nodes automatically become <span class="bp-badge-autoin">AUTO IN</span> entries.<br>
          • Cycles &amp; self-loops are supported. The OGMR runtime validates contractive gain live.<br>
          • Press <b>Space</b> or click the Game World to cast live!
        </div>
      </div>
    `;
    el.querySelector('#graph-id-in').onchange = (ev) => {
      this.pushUndo();
      const v = ev.target.value;
      if (v.length > 0) this.graph.id = v;
      else delete this.graph.id;
      this.emitChange();
    };
    el.querySelector('#insp-add-sub').onclick = () => this.addSubgraph('subgraph', { openAfter: true });
    for (const c of el.querySelectorAll('[data-open-sub]')) {
      c.onclick = () => this.setScopePath([c.dataset.openSub]);
    }
  }

  renderNodeInspector(el, idx) {
    const scope = this.getActiveScope();
    const node = scope?.nodes?.[idx];
    if (!node) { this.selection = null; return this.renderInspector(); }

    const cDef = node.concept ? this.conceptMap.get(node.concept) : null;
    const isLif = (node.threshold ?? 0) > 0;
    const { autoIn } = this.computeScopeInDegrees(this.scopePath);
    const isAutoIn = Boolean(autoIn[idx]);
    const cannotDelete = scope.nodes.length <= 1 && scope.instances.length === 0;

    const measureOpts = [
      `<option value="" ${!node.measure ? 'selected' : ''}>(none)</option>`,
      ...this.measureList.map((m) =>
        `<option value="${esc(m.name)}" ${node.measure === m.name ? 'selected' : ''}>${esc(m.name)}</option>`,
      ),
    ];
    if (node.measure && !this.measureList.some((m) => m.name === node.measure)) {
      measureOpts.push(`<option value="${esc(node.measure)}" selected>${esc(node.measure)}</option>`);
    }

    const conceptGroups = this.groupConcepts(this.conceptList);
    const conceptOpts = [
      `<option value="" ${!node.concept ? 'selected' : ''}>None (Router / LIF)</option>`,
      ...conceptGroups.map((g) =>
        `<optgroup label="${esc(g.label)}">${g.items.map((c) =>
          `<option value="${esc(c.name)}" ${node.concept === c.name ? 'selected' : ''}>${esc(c.name)}</option>`,
        ).join('')}</optgroup>`,
      ),
    ];
    if (node.concept && !this.conceptMap.has(node.concept)) {
      conceptOpts.push(`<option value="${esc(node.concept)}" selected>${esc(node.concept)}</option>`);
    }

    let paramsHtml = '';
    if (cDef?.params?.length) {
      const items = cDef.params.map((ps, pi) => {
        const val = this.getParamValue(node, cDef, pi);
        const isFloor = this.isDiscreteFloorParam(cDef.name, ps);
        const hint = getOwn(PARAM_GEOMETRY_HINTS, `${cDef.name}:${ps.name}`) ?? null;
        return this.sliderHtml(`cp_${pi}`, ps.name, val, ps.min, ps.max, isFloor ? 1 : null, {
          discreteFloor: isFloor,
          hint,
          doc: ps.doc,
        });
      }).join('');
      const docHtml = cDef.doc
        ? `<div class="field-hint" style="margin-bottom:2px">${esc(cDef.doc)}</div>`
        : '';
      paramsHtml = `
        <div class="insp-sec">
          <div class="insp-sec-head"><span>${esc(cDef.name)} Parameters</span><span>${cDef.params.length}</span></div>
          ${docHtml}
          ${items}
        </div>
      `;
    } else if (cDef?.doc) {
      paramsHtml = `
        <div class="insp-sec">
          <div class="insp-sec-head"><span>${esc(cDef.name)}</span><span>0 params</span></div>
          <div class="field-hint">${esc(cDef.doc)}</div>
        </div>
      `;
    }

    const outChannels = scope.channels
      .map((c, ci) => ({ c, ci, rFrom: this.resolveEndpointInScope(scope, this.scopePath, c.from), rTo: this.resolveEndpointInScope(scope, this.scopePath, c.to) }))
      .filter(({ rFrom }) => rFrom?.kind === 'node' && rFrom.nodeIdx === idx);

    const exitList = node.concept ? EXIT_KINDS_CONCEPT : ['none'];
    const sumByExit = {};
    for (const ex of exitList) sumByExit[ex] = 0;
    for (const { c } of outChannels) {
      const ex = normalizeExitName(c.exit);
      sumByExit[ex] = (sumByExit[ex] ?? 0) + (c.weight ?? 0);
    }

    const outHtml = outChannels.map(({ c, ci, rTo }) => {
      const ex = normalizeExitName(c.exit);
      return `
        <div class="ch-card" style="cursor:pointer" data-sel-ch="${ci}">
          <div class="field-row">
            <span class="bp-tag bp-exit-${ex}">${ex}</span>
            <span>→ <b>${esc(rTo?.label ?? '?')}</b></span>
            <span class="field-val">${fmtPct(c.weight)}${c.bandwidth ? ` · ${fmtBw(c.bandwidth)}` : ''}</span>
          </div>
        </div>
      `;
    }).join('');

    const targetEndpointOpts = this.buildEndpointOptionsHtml(scope, this.scopePath, '');

    el.innerHTML = `
      <div class="insp-title">
        <span>Node #${idx + 1}</span>
        <div style="display:flex;gap:4px;align-items:center">
          ${isAutoIn ? '<span class="bp-badge-autoin">AUTO IN</span>' : ''}
          <button class="btn-sm btn-danger" id="insp-del" ${cannotDelete ? 'disabled' : ''}>Delete</button>
        </div>
      </div>

      <div class="insp-sec">
        <div class="insp-sec-head"><span>Node Identity</span></div>
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">Name</span>
          <input id="node-name" type="text" value="${esc(node.name ?? '')}" placeholder="node_${idx + 1}">
        </div>
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">Measure</span>
          <select id="node-measure">${measureOpts.join('')}</select>
        </div>
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">Concept</span>
          <select id="node-concept">${conceptOpts.join('')}</select>
        </div>
      </div>

      <div class="insp-sec">
        <div class="insp-sec-head">
          <span>LIF Accumulation</span>
          <span id="lif-live-badge">${isLif ? `<span class="bp-badge-lif">θ=${r3(node.threshold)} λ=${r3(node.leak ?? 0)}</span>` : 'OFF'}</span>
        </div>
        ${this.sliderHtml('threshold', 'Threshold (θ ≥ 0)', node.threshold ?? 0, 0, Math.max(200, (node.threshold ?? 0) * 1.5), 1)}
        ${this.sliderHtml('leak', 'Leak Rate (λ ≥ 0)', node.leak ?? 0, 0, Math.max(5, (node.leak ?? 0) * 1.5), 0.05)}
      </div>

      ${paramsHtml}

      <div class="insp-sec">
        <div class="insp-sec-head"><span>Outgoing Channels (${outChannels.length})</span></div>
        ${exitList.map((ex) => {
          const s = sumByExit[ex] ?? 0;
          const over = s > 1 + 1e-6;
          return s > 0 ? `<div class="field-row" style="font-size:10.5px"><span class="bp-tag bp-exit-${ex}">${ex}</span><span style="color:${over ? '#fda4af' : 'var(--muted)'}">Σw = ${r3(s)}${over ? ' (>1!)' : ''}</span>${over ? `<button class="btn-sm btn-warn" data-norm-ex="${ex}" style="padding:0 5px;font-size:10px">Fix Σ≤1</button>` : ''}</div>` : '';
        }).join('')}
        ${outHtml || '<div style="font-size:10.5px;color:var(--muted)">Drag an output pin or add below.</div>'}
        <div class="ch-top" style="margin-top:3px">
          <select id="quick-wire-ex" style="max-width:68px">
            ${exitList.map((ex) => `<option value="${ex}">${ex}</option>`).join('')}
          </select>
          <select id="quick-wire-to">${targetEndpointOpts}</select>
          <button class="btn-sm btn-accent" id="quick-wire-add">+ Wire</button>
        </div>
      </div>
    `;

    el.querySelector('#insp-del').onclick = () => this.deleteDirectNode(idx);
    el.querySelector('#node-name').onchange = (ev) => this.renameDirectNode(idx, ev.target.value);
    el.querySelector('#node-measure').onchange = (ev) => {
      this.pushUndo();
      node.measure = ev.target.value || null;
      this.emitChange();
      this.render();
    };
    el.querySelector('#node-concept').onchange = (ev) => {
      this.setDirectNodeConcept(idx, ev.target.value || null);
    };

    const syncLifBadge = () => {
      const b = el.querySelector('#lif-live-badge');
      if (!b) return;
      b.innerHTML = (node.threshold ?? 0) > 0
        ? `<span class="bp-badge-lif">θ=${r3(node.threshold)} λ=${r3(node.leak ?? 0)}</span>`
        : 'OFF';
    };
    this.bindSlider(el, 'threshold', (v) => { node.threshold = Math.max(0, v); syncLifBadge(); });
    this.bindSlider(el, 'leak', (v) => { node.leak = Math.max(0, v); syncLifBadge(); });

    if (cDef?.params?.length) {
      cDef.params.forEach((ps, pi) => {
        const isFloor = this.isDiscreteFloorParam(cDef.name, ps);
        this.bindSlider(
          el,
          `cp_${pi}`,
          (v) => this.setParamValue(node, cDef, pi, v),
          { discreteFloor: isFloor },
        );
      });
    }

    for (const card of el.querySelectorAll('[data-sel-ch]')) {
      card.onclick = () => {
        this.selection = { kind: 'channel', index: Number(card.dataset.selCh) };
        this.render();
      };
    }
    for (const btn of el.querySelectorAll('[data-norm-ex]')) {
      btn.onclick = () => this.normalizeExitGroup({ kind: 'node', nodeIdx: idx }, btn.dataset.normEx);
    }
    el.querySelector('#quick-wire-add').onclick = () => {
      const ex = el.querySelector('#quick-wire-ex').value;
      const toSpec = this.parseEndpointOptionKey(el.querySelector('#quick-wire-to').value);
      if (toSpec) this.connectWire({ kind: 'node', nodeIdx: idx }, ex, toSpec);
    };
  }

  renderInstanceInspector(el, idx) {
    const scope = this.getActiveScope();
    const inst = scope?.instances?.[idx];
    if (!inst) { this.selection = null; return this.renderInspector(); }

    const res = this.resolveLexicalSubgraph(inst.graph, this.scopePath);
    const visibleSubs = this.listVisibleSubgraphs(this.scopePath, { excludeAncestors: true });
    const eps = this.getInstanceEndpoints(scope, this.scopePath, idx);
    const cannotDelete = scope.instances.length <= 1 && scope.nodes.length === 0;

    const outChs = scope.channels
      .map((c, ci) => ({ c, ci, rFrom: this.resolveEndpointInScope(scope, this.scopePath, c.from), rTo: this.resolveEndpointInScope(scope, this.scopePath, c.to) }))
      .filter(({ rFrom }) => rFrom?.kind === 'inst' && rFrom.instIdx === idx);

    const subOpts = visibleSubs.map((s) =>
      `<option value="${esc(s.name)}" ${s.name === inst.graph ? 'selected' : ''}>${esc(s.name)}</option>`,
    );
    if (!visibleSubs.some((s) => s.name === inst.graph)) {
      subOpts.unshift(`<option value="${esc(inst.graph)}" selected>${esc(inst.graph)} (unresolved)</option>`);
    }

    el.innerHTML = `
      <div class="insp-title">
        <span>Instance I${idx + 1}</span>
        <button class="btn-sm btn-danger" id="insp-del" ${cannotDelete ? 'disabled' : ''}>Delete</button>
      </div>

      <div class="insp-sec">
        <div class="insp-sec-head"><span>Instance Properties</span></div>
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">Name</span>
          <input id="inst-name" type="text" value="${esc(inst.name ?? '')}" placeholder="inst_${idx + 1}">
        </div>
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">Subgraph</span>
          <select id="inst-graph">${subOpts.join('')}</select>
        </div>
        ${res ? `<button class="btn-sm btn-accent" id="inst-dive">Edit Subgraph "${esc(inst.graph)}" ▸</button>` : ''}
      </div>

      <div class="insp-sec">
        <div class="insp-sec-head"><span>Addressable Nodes (${eps.length})</span></div>
        ${eps.map((ep) => `
          <div class="field-row" style="font-size:11px">
            <span>#${ep.epIdx + 1} <b>${esc(ep.label)}</b></span>
            <span style="color:var(--muted)">${esc(ep.node?.concept ?? ((ep.node?.threshold ?? 0) > 0 ? 'LIF' : 'router'))}</span>
          </div>
        `).join('') || '<div style="font-size:10.5px;color:var(--muted)">No addressable nodes.</div>'}
      </div>

      <div class="insp-sec">
        <div class="insp-sec-head"><span>Outgoing Channels (${outChs.length})</span></div>
        ${outChs.map(({ c, ci, rFrom, rTo }) => {
          const ex = normalizeExitName(c.exit);
          return `
            <div class="ch-card" style="cursor:pointer" data-sel-ch="${ci}">
              <div class="field-row">
                <span class="bp-tag bp-exit-${ex}">${esc(rFrom?.label?.split(':').pop() ?? '')}.${ex}</span>
                <span>→ ${esc(rTo?.label ?? '?')}</span>
                <span class="field-val">${fmtPct(c.weight)}</span>
              </div>
            </div>
          `;
        }).join('') || '<div style="font-size:10.5px;color:var(--muted)">Drag any node exit chip to wire.</div>'}
      </div>
    `;

    el.querySelector('#insp-del').onclick = () => this.deleteInstance(idx);
    el.querySelector('#inst-name').onchange = (ev) => this.renameInstance(idx, ev.target.value);
    el.querySelector('#inst-graph').onchange = (ev) => {
      this.pushUndo();
      this._withFlattenedMigration(() => {
        inst.graph = ev.target.value;
      }, { retargetedInstance: inst });
      this.emitChange();
      this.render();
    };
    const diveBtn = el.querySelector('#inst-dive');
    if (diveBtn && res) diveBtn.onclick = () => this.setScopePath(res.defPath);
    for (const card of el.querySelectorAll('[data-sel-ch]')) {
      card.onclick = () => {
        this.selection = { kind: 'channel', index: Number(card.dataset.selCh) };
        this.render();
      };
    }
  }

  renderChannelInspector(el, chIdx) {
    const scope = this.getActiveScope();
    const ch = scope?.channels?.[chIdx];
    if (!ch) { this.selection = null; return this.renderInspector(); }

    const rFrom = this.resolveEndpointInScope(scope, this.scopePath, ch.from);
    const rTo = this.resolveEndpointInScope(scope, this.scopePath, ch.to);
    const srcNode = rFrom?.node;
    const dstNode = rTo?.node;
    const exit = normalizeExitName(ch.exit);
    const exitOpts = srcNode?.concept ? EXIT_KINDS_CONCEPT : ['none'];
    const isFiniteBw = ch.bandwidth !== null && ch.bandwidth !== undefined && ch.bandwidth > 0;
    const bwVal = isFiniteBw ? ch.bandwidth : 10;

    const totalSum = rFrom ? this.sumOutgoingWeightForEndpoint(scope, this.scopePath, rFrom, exit) : (ch.weight ?? 1);
    const overSubMarkov = totalSum > 1 + 1e-6;

    const route = this.getRoute(srcNode?.measure, dstNode?.measure);
    const crossMeasure = Boolean(srcNode?.measure && dstNode?.measure && srcNode.measure !== dstNode.measure);

    const fromKey = this.endpointKey(rFrom);
    const toKey = this.endpointKey(rTo);

    el.innerHTML = `
      <div class="insp-title">
        <span>Channel ${esc(rFrom?.label ?? '?')} → ${esc(rTo?.label ?? '?')}</span>
        <button class="btn-sm btn-danger" id="insp-del">Delete</button>
      </div>

      <div class="insp-sec">
        <div class="insp-sec-head"><span>Endpoints &amp; Discipline</span></div>
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">From Endpoint</span>
          <select id="ch-from">${this.buildEndpointOptionsHtml(scope, this.scopePath, fromKey)}</select>
        </div>
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">Exit Discipline</span>
          <select id="ch-exit" ${!srcNode?.concept ? 'disabled' : ''}>
            ${exitOpts.map((ex) => `<option value="${ex}" ${ex === exit ? 'selected' : ''}>${ex}</option>`).join('')}
          </select>
        </div>
        <div class="field">
          <span style="font-size:11px;color:var(--muted)">To Endpoint</span>
          <select id="ch-to">${this.buildEndpointOptionsHtml(scope, this.scopePath, toKey)}</select>
        </div>
        ${crossMeasure ? `
          <div class="field-row">
            <span style="font-size:11px;color:var(--muted)">APSP Route</span>
            ${route
              ? `<span class="bp-badge-route">${esc(srcNode.measure)} → ${esc(dstNode.measure)} ×${r3(route.rate)} (${route.hops}h)</span>`
              : '<span class="badge dissipate">unreachable</span>'}
          </div>
        ` : ''}
      </div>

      <div class="insp-sec">
        <div class="insp-sec-head">
          <span>Sub-Markov Weight</span>
          <span id="ch-group-sum" style="color:${overSubMarkov ? '#fda4af' : 'var(--muted)'}">Σ=${r3(totalSum)}</span>
        </div>
        ${this.sliderHtml('weight', 'Weight ∈ (0, 1]', ch.weight ?? 1, 0.001, 1, 0.005)}
        ${overSubMarkov ? '<button class="btn-sm btn-warn" id="ch-norm">Normalize Exit Group Σ ≤ 1</button>' : ''}
      </div>

      <div class="insp-sec">
        <div class="insp-sec-head">
          <span>Bandwidth Capacity</span>
          <span class="bp-badge-bw" id="ch-bw-badge">${isFiniteBw ? `B=${fmtBw(bwVal)}` : '∞'}</span>
        </div>
        <div class="field-row">
          <label style="display:inline-flex;align-items:center;gap:6px;cursor:pointer">
            <input type="checkbox" id="ch-bw-inf" ${!isFiniteBw ? 'checked' : ''} style="width:auto">
            <span>Unbounded (∞)</span>
          </label>
        </div>
        ${isFiniteBw ? this.sliderHtml('bw', 'Bandwidth (flux/s)', bwVal, 0.1, Math.max(200, bwVal * 1.5), 0.5) : ''}
      </div>
    `;

    el.querySelector('#insp-del').onclick = () => this.deleteSelected();
    el.querySelector('#ch-from').onchange = (ev) => {
      const spec = this.parseEndpointOptionKey(ev.target.value);
      if (!spec) return;
      this.pushUndo();
      ch.from = this.makeEndpointDoc(scope, this.scopePath, spec);
      const nextFrom = this.resolveEndpointInScope(scope, this.scopePath, ch.from);
      ch.exit = nextFrom?.node?.concept
        ? (EXIT_KINDS_CONCEPT.includes(ch.exit) ? ch.exit : 'rest')
        : 'none';
      this.emitChange();
      this.render();
    };
    el.querySelector('#ch-exit').onchange = (ev) => {
      this.pushUndo();
      ch.exit = ev.target.value;
      this.emitChange();
      this.render();
    };
    el.querySelector('#ch-to').onchange = (ev) => {
      const spec = this.parseEndpointOptionKey(ev.target.value);
      if (!spec) return;
      this.pushUndo();
      ch.to = this.makeEndpointDoc(scope, this.scopePath, spec);
      this.emitChange();
      this.render();
    };
    this.bindSlider(el, 'weight', (v) => {
      ch.weight = Math.max(0.001, v);
      const s = rFrom ? this.sumOutgoingWeightForEndpoint(scope, this.scopePath, rFrom, exit) : ch.weight;
      const sumEl = el.querySelector('#ch-group-sum');
      if (sumEl) {
        sumEl.textContent = `Σ=${r3(s)}`;
        sumEl.style.color = s > 1 + 1e-6 ? '#fda4af' : 'var(--muted)';
      }
    });
    el.querySelector('#ch-norm')?.addEventListener('click', () => {
      if (rFrom) this.normalizeExitGroup(rFrom, exit);
    });
    el.querySelector('#ch-bw-inf').onchange = (ev) => {
      this.pushUndo();
      ch.bandwidth = ev.target.checked ? null : 10;
      this.emitChange();
      this.render();
    };
    if (isFiniteBw) {
      this.bindSlider(el, 'bw', (v) => {
        ch.bandwidth = Math.max(0.1, v);
        const bwEl = el.querySelector('#ch-bw-badge');
        if (bwEl) bwEl.textContent = `B=${fmtBw(ch.bandwidth)}`;
      });
    }
  }
}
