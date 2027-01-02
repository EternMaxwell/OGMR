/**
 * OGMR v1.0.0 Multi-Lexicon Interactive Sandbox & Blueprint Studio Controller
 * (`viz/public/app.js`).
 *
 * Connects:
 * - Left pane: Stateful live world simulation across all 8 worlds (6 spatial 2D/3D
 *   worlds running `ogmr.physical.v1`/`ogmr.alchemy.v1` + 2 native 0D graph worlds
 *   running `ogmr.social.v1` and `ogmr.occult.v1`) via SSE stream + 60 fps canvas
 *   render loop, WASD movement, mouse aim, Left-Click cast, Shift+Click spawn,
 *   0D actor hover/cast, world interactive actions, Open-System Conservation Ledger,
 *   and live OGMR runtime Graph Diagnostics & lexicon compatibility checks.
 * - Right pane: Native OGMR v1.0.0 unified recursive Blueprint Editor (`blueprint.js`)
 *   editing direct root graphs, mixed glue-node + instance graphs, and arbitrarily
 *   nested inline `subgraphs` across all 5 layered lexicons.
 */
import {
  BlueprintEditor,
  canonicalizeGraphDoc,
  toSchemaCleanGraph,
} from './blueprint.js';
import {
  SURFACE,
  conceptColor,
  drawFrame,
  drawLiveOverlays,
  drawWorld,
  geom,
  signedName,
} from './render.js';

const $ = (id) => document.getElementById(id);
const params = new URLSearchParams(location.search);

const DEFAULT_WORLD_LEXICON = {
  rpg: 'ogmr.alchemy.v1',
  rigid2d: 'ogmr.alchemy.v1',
  sand: 'ogmr.alchemy.v1',
  kinematic3d: 'ogmr.alchemy.v1',
  rapier3d: 'ogmr.alchemy.v1',
  voxel3d: 'ogmr.alchemy.v1',
  social: 'ogmr.social.v1',
  occult: 'ogmr.occult.v1',
};

const WORLD_LABELS = {
  rpg: 'RPG 2D',
  rigid2d: 'Rigid 2D',
  sand: 'Sand 2D',
  kinematic3d: 'Kin 3D',
  rapier3d: 'Rapier 3D',
  voxel3d: 'Voxel 3D',
  social: 'Social 0D',
  occult: 'Occult 0D',
};

let catalogue = null;
let lexiconRegistry = null;
let activeLexiconId = 'ogmr.alchemy.v1';
let sessionId = null;
let evtSource = null;
let latestFrame = null;
let currentWorld = params.get('world') || 'rpg';
let lastSpatialWorld = (currentWorld === 'social' || currentWorld === 'occult') ? 'rpg' : currentWorld;
let currentPresetId = null;
let currentPresetTitle = 'spark-bolt';
let activeCategory = 'featured';
let modalAction = 'replace'; // 'replace' | 'append' | 'replace-def'
let modalInsertPos = null;
let currentGraph = null;
let budget = 300;
let userCustomizedBudget = false;
let activeActorId = null;
let activeAimPreset = null;
let inspectTimer = null;
let inspectSeq = 0;

// Cached DOM signatures to prevent redundant innerHTML thrashing
let lastWorldUiHint = '';
let lastWorldUiKeySig = '';
let lastWorldUiActionsSig = '';
const hudHtmlCache = {
  ledger: '',
  fluxBar: '',
  fluxLegend: '',
  metrics: '',
  events: '',
};

// Interactive 3D perspective camera state (`panel.is3d === true`)
const DEFAULT_CAM3D = { yaw: -0.62, pitch: 0.42, zoom: 1.0, pan: [0, 0, 0] };
const cam3d = {
  yaw: DEFAULT_CAM3D.yaw,
  pitch: DEFAULT_CAM3D.pitch,
  zoom: DEFAULT_CAM3D.zoom,
  pan: [0, 0, 0],
};
let camDrag = null; // { mode: 'orbit' | 'pan', ... }
let nodeDrag = null; // { node, pr, startX, startY, moved }

// Live canvas interaction state
let panelRects = []; // [{ panel, g, idx }]
let mouseWorld = null; // 2D: { panelIdx, u, v }
let mouse3d = null; // 3D: { panelIdx, pos: [x, y, z], hitKind, label, mat, hp, tags, normal }
let lastPointer = null; // { clientX, clientY } while pointer is over canvas
let hoverActorId = null;
const graphNodeOffsets = new Map(); // 0D nodeId -> [x, y]
const keysHeld = new Set();
const MOVE_KEYS = new Set(['w', 'a', 's', 'd', 'q', 'e', 'arrowup', 'arrowdown', 'arrowleft', 'arrowright']);
let lastMoveInput = { dx: 0, dy: 0, dz: 0 };
let lastOrbitMoveSync = 0;

const canvas = $('world-canvas');
const ctx = canvas.getContext('2d');
const tooltipEl = $('hud-tooltip');

const EXIT_NAMES = ['none', 'flow', 'match', 'rest'];

function esc(str) {
  return String(str ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

function r3(v) {
  return Math.round(v * 1000) / 1000;
}

function fmtBw(bw) {
  if (bw === null || bw === undefined || !Number.isFinite(bw) || bw <= 0 || bw >= 1e100) return '∞';
  return bw >= 100 ? `${Math.round(bw)}/s` : `${r3(bw)}/s`;
}

function sumValues(rec) {
  let s = 0;
  for (const v of Object.values(rec ?? {})) {
    if (Number.isFinite(v)) s += v;
  }
  return s;
}

function scalarOrSum(val) {
  if (typeof val === 'number') return Number.isFinite(val) ? val : 0;
  if (val && typeof val === 'object') return sumValues(val);
  return 0;
}

function shortLexiconName(lexId) {
  if (!lexId) return 'alchemy';
  const m = /^ogmr\.([^.]+)\.v\d+$/i.exec(String(lexId));
  return m ? m[1] : String(lexId);
}

function lexPillHtml(lexId, extraTitle = '') {
  const short = shortLexiconName(lexId);
  const title = extraTitle || lexId || 'inherited lexicon';
  return `<span class="lex-pill lex-${esc(short)}" title="${esc(title)}">${esc(short)}</span>`;
}

function getPresets() {
  if (Array.isArray(catalogue?.presets)) return catalogue.presets;
  if (Array.isArray(catalogue?.entries)) return catalogue.entries;
  return [];
}

function getWorldMetas() {
  if (Array.isArray(catalogue?.worldMeta) && catalogue.worldMeta.length > 0 && typeof catalogue.worldMeta[0] === 'object') {
    return catalogue.worldMeta;
  }
  if (Array.isArray(catalogue?.worlds) && catalogue.worlds.length > 0 && typeof catalogue.worlds[0] === 'object') {
    return catalogue.worlds;
  }
  if (Array.isArray(catalogue?.worlds)) {
    return catalogue.worlds.map((id) => ({
      id,
      name: WORLD_LABELS[id] ?? id,
      domain: id === 'social' || id === 'occult' ? 'graph-0d' : 'spatial-2d',
      lexiconId: DEFAULT_WORLD_LEXICON[id] ?? 'ogmr.alchemy.v1',
      description: WORLD_LABELS[id] ?? id,
    }));
  }
  return Object.keys(DEFAULT_WORLD_LEXICON).map((id) => ({
    id,
    name: WORLD_LABELS[id] ?? id,
    domain: id === 'social' || id === 'occult' ? 'graph-0d' : 'spatial-2d',
    lexiconId: DEFAULT_WORLD_LEXICON[id],
    description: WORLD_LABELS[id] ?? id,
  }));
}

function getLexiconById(lexId) {
  if (!lexiconRegistry) return null;
  const map = lexiconRegistry.lexicons;
  if (map && typeof map === 'object' && !Array.isArray(map)) {
    if (lexId && map[lexId]) return map[lexId];
    if (lexiconRegistry.default && map[lexiconRegistry.default]) return map[lexiconRegistry.default];
    const firstKey = Object.keys(map)[0];
    if (firstKey) return map[firstKey];
  }
  return lexiconRegistry;
}

function getWorldLexiconId(worldId) {
  if (lexiconRegistry?.worldLexicon?.[worldId]) {
    return lexiconRegistry.worldLexicon[worldId];
  }
  const wm = getWorldMetas().find((w) => w.id === worldId);
  if (wm?.lexiconId) return wm.lexiconId;
  return DEFAULT_WORLD_LEXICON[worldId] ?? 'ogmr.alchemy.v1';
}

function isLexiconCompatibleWithWorld(graphLexId, worldId) {
  if (!graphLexId) return true;
  if (graphLexId === 'ogmr.core.v1') return true;
  const wLex = getWorldLexiconId(worldId);
  if (graphLexId === wLex) return true;
  if (graphLexId === 'ogmr.physical.v1' && wLex === 'ogmr.alchemy.v1') return true;
  return false;
}

function preferredWorldForLexicon(lexId, domain = null) {
  if (lexId === 'ogmr.social.v1' || domain === 'social') return 'social';
  if (lexId === 'ogmr.occult.v1' || domain === 'occult') return 'occult';
  if (lexId === 'ogmr.physical.v1' || lexId === 'ogmr.alchemy.v1' || domain === 'spatial') {
    return currentWorld === 'social' || currentWorld === 'occult' ? lastSpatialWorld : currentWorld;
  }
  return currentWorld;
}

function areLexiconsMergeCompatible(graphLexId, incomingLexId) {
  const gLex = graphLexId || getWorldLexiconId(currentWorld);
  const iLex = incomingLexId || gLex;
  if (!iLex || iLex === 'ogmr.core.v1' || gLex === iLex) return true;
  if (iLex === 'ogmr.physical.v1' && gLex === 'ogmr.alchemy.v1') return true;
  return false;
}

function isPresetCompatibleWithWorld(entry, worldId) {
  if (!entry) return false;
  if (entry.lexicon) return isLexiconCompatibleWithWorld(entry.lexicon, worldId);
  const dom = entry.domain;
  if (worldId === 'social') return dom === 'social' || entry.kind === 'social';
  if (worldId === 'occult') return dom === 'occult' || entry.kind === 'occult';
  return dom !== 'social' && dom !== 'occult' && entry.kind !== 'social' && entry.kind !== 'occult';
}

function getDefaultPresetIdForWorld(worldId) {
  const presets = getPresets();
  if (worldId === 'social') {
    const exact = presets.find((p) => p.id === 'social:harbour-whisper-chain');
    if (exact) return exact.id;
    const anySocial = presets.find((p) => p.domain === 'social' || p.lexicon === 'ogmr.social.v1');
    if (anySocial) return anySocial.id;
  } else if (worldId === 'occult') {
    const exact = presets.find((p) => p.id === 'occult:bloodline-wither-curse');
    if (exact) return exact.id;
    const anyOccult = presets.find((p) => p.domain === 'occult' || p.lexicon === 'ogmr.occult.v1');
    if (anyOccult) return anyOccult.id;
  } else {
    const exact = presets.find((p) => p.id === 'noita:spark-bolt');
    if (exact) return exact.id;
    const anySpatial = presets.find((p) => p.domain === 'spatial' || p.lexicon === 'ogmr.physical.v1' || p.lexicon === 'ogmr.alchemy.v1');
    if (anySpatial) return anySpatial.id;
  }
  return presets[0]?.id ?? null;
}

function syncActiveLexicon(lexId) {
  const targetId = lexId || getWorldLexiconId(currentWorld);
  activeLexiconId = targetId;
  const lexObj = getLexiconById(targetId);
  if (lexObj) {
    editor.setLexicon(lexObj);
  }
}

function resolveMeasureName(idOrName) {
  if (idOrName === null || idOrName === undefined || idOrName === 0 || idOrName === '') return '';
  if (typeof idOrName === 'string') return idOrName;
  const primary = getLexiconById(currentGraph?.lexicon || activeLexiconId);
  const foundPrimary = (primary?.measures ?? []).find((m) => m.id === idOrName);
  if (foundPrimary?.name) return foundPrimary.name;
  const allLex = lexiconRegistry?.lexicons;
  if (allLex && typeof allLex === 'object' && !Array.isArray(allLex)) {
    for (const lex of Object.values(allLex)) {
      const f = (lex?.measures ?? []).find((m) => m.id === idOrName);
      if (f?.name) return f.name;
    }
  }
  return `#${idOrName}`;
}

function resolveConceptName(idOrName) {
  if (idOrName === null || idOrName === undefined || idOrName === 0 || idOrName === '') return '';
  if (typeof idOrName === 'string') return idOrName;
  const primary = getLexiconById(currentGraph?.lexicon || activeLexiconId);
  const foundPrimary = (primary?.concepts ?? []).find((c) => c.id === idOrName);
  if (foundPrimary?.name) return foundPrimary.name;
  const allLex = lexiconRegistry?.lexicons;
  if (allLex && typeof allLex === 'object' && !Array.isArray(allLex)) {
    for (const lex of Object.values(allLex)) {
      const f = (lex?.concepts ?? []).find((c) => c.id === idOrName);
      if (f?.name) return f.name;
    }
  }
  return `#${idOrName}`;
}

function formatExit(exitKind) {
  if (exitKind === null || exitKind === undefined) return '';
  if (typeof exitKind === 'string') return exitKind;
  return EXIT_NAMES[exitKind] ?? String(exitKind);
}

function formatValidationError(ve) {
  if (!ve) return '';
  const parts = [];
  const errName = ve.name || (ve.code === 2 ? 'EMPTY_GRAPH' : ve.code === 10 ? 'UNRESOLVED_CONCEPT' : `code=${ve.code}`);
  parts.push(`[${errName}]`);
  if (ve.targetPath) {
    parts.push(ve.targetPath);
  } else if (ve.instanceId > 0) {
    parts.push(`inst=#${ve.instanceId}`);
  } else if (ve.nodeId > 0 && ve.targetKey !== null) {
    parts.push('root');
  }
  if (ve.nodeId > 0) parts.push(`node=#${ve.nodeId}`);
  if (ve.exitKind !== undefined && ve.exitKind !== null && (ve.nodeId || ve.exitKind !== 0)) {
    parts.push(`exit=${formatExit(ve.exitKind)}`);
  }
  if (ve.measureId) parts.push(`measure=${resolveMeasureName(ve.measureName || ve.measureId)}`);
  if (ve.toMeasureId) parts.push(`to=${resolveMeasureName(ve.toMeasureName || ve.toMeasureId)}`);
  if (ve.conceptId) parts.push(`concept=${resolveConceptName(ve.conceptName || ve.conceptId)}`);
  if (Number.isFinite(ve.value) && ve.value !== 0) parts.push(`value=${r3(ve.value)}`);
  return parts.join(' · ');
}

function formatJsonError(je) {
  if (!je) return '';
  const loc = Number.isFinite(je.line) && Number.isFinite(je.column)
    ? `line ${je.line}, col ${je.column}`
    : `byte ${je.byteOffset ?? 0}`;
  return `JSON [${je.name || `code=${je.code}`}] at ${loc}`;
}

// ---- Toast Helper ----
let toastEl = null;
let toastTimer = null;
function notify(msg) {
  if (!toastEl) {
    toastEl = document.createElement('div');
    Object.assign(toastEl.style, {
      position: 'fixed', bottom: '40px', left: '50%', transform: 'translateX(-50%)',
      background: '#1e293b', color: '#f8fafc', border: '1px solid #38bdf8',
      padding: '7px 14px', borderRadius: '7px', fontSize: '12px', zIndex: '120',
      boxShadow: '0 8px 28px rgba(0,0,0,0.65)', pointerEvents: 'none', transition: 'opacity 0.2s',
    });
    document.body.append(toastEl);
  }
  toastEl.textContent = msg;
  toastEl.style.opacity = '1';
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => { toastEl.style.opacity = '0'; }, 2600);
}

// ---- Blueprint Editor Instance ----
const editor = new BlueprintEditor({
  viewport: $('bp-viewport'),
  worldEl: $('bp-world'),
  wiresSvg: $('bp-wires'),
  nodesEl: $('bp-nodes'),
  inspectorEl: $('bp-inspector'),
  addbarEl: $('bp-addbar'),
  scopeNavEl: $('scope-nav'),
  defPillsEl: $('def-pills'),
  lexSelectEl: $('def-lexicon'),
  ctxMenuEl: $('ctx-menu'),
  onNotify: notify,
  onScopeChange: () => syncModalActionUI(),
  onLexiconChange: (nextLexId) => {
    syncActiveLexicon(nextLexId || getWorldLexiconId(currentWorld));
    scheduleInspect();
  },
  onOpenPresetPicker: (opts) => openPresetModal(opts),
  onChange: (graph) => {
    currentGraph = graph;
    scheduleInspect();
  },
});

// ---- Blank Canonical OGMR v1.0.0 Multi-Lexicon Starter Templates ----
const BLANK_TEMPLATES = {
  // 1. Clean direct root graph (`ogmr.physical.v1`: LIF-gated projectile -> area_polygon -> manifest heat + kinetic)
  physical: {
    format: 'ogmr-graph/1.0.0',
    id: 'starter:physical-bolt',
    lexicon: 'ogmr.physical.v1',
    nodes: [
      { name: 'in', measure: 'mana', concept: null, threshold: 0, leak: 0 },
      { name: 'lif', measure: 'mana', concept: null, threshold: 14, leak: 0.5 },
      {
        name: 'bolt',
        measure: 'mana',
        concept: 'projectile',
        threshold: 0,
        leak: 0,
        params: {
          speed: 24, gravity: 1.0, bounce: 0, pierce: 0, homing: 0, radius: 0.16,
        },
      },
      {
        name: 'blast_zone',
        measure: 'mana',
        concept: 'area_polygon',
        threshold: 0,
        leak: 0,
        params: { sides: 0, radius: 2.4 },
      },
      {
        name: 'blast_heat',
        measure: 'heat',
        concept: 'manifest',
        threshold: 0,
        leak: 0,
        params: { rate: 0 },
      },
      {
        name: 'blast_kin',
        measure: 'kinetic',
        concept: 'manifest',
        threshold: 0,
        leak: 0,
        params: { rate: 0 },
      },
    ],
    channels: [
      { from: 'in', to: 'lif', exit: 'none', weight: 1, bandwidth: null },
      { from: 'lif', to: 'bolt', exit: 'none', weight: 1, bandwidth: null },
      { from: 'bolt', to: 'blast_zone', exit: 'match', weight: 1, bandwidth: null },
      { from: 'blast_zone', to: 'blast_heat', exit: 'flow', weight: 0.625, bandwidth: null },
      { from: 'blast_zone', to: 'blast_kin', exit: 'flow', weight: 0.375, bandwidth: null },
    ],
  },
  // 2. Mixed direct glue `nodes` + inline `subgraphs`/`instances` (`ogmr.social.v1`)
  social: {
    format: 'ogmr-graph/1.0.0',
    id: 'starter:social-relay',
    lexicon: 'ogmr.social.v1',
    subgraphs: {
      rumor_relay: {
        id: 'rumor_relay',
        nodes: [
          { name: 'entry', measure: 'rumor', concept: null, threshold: 0, leak: 0 },
          {
            name: 'spread',
            measure: 'rumor',
            concept: 'propagate',
            threshold: 0,
            leak: 0,
            params: { maxHops: 4, minTrust: 0.2, hopDelay: 0.35 },
          },
          {
            name: 'whisper',
            measure: 'rumor',
            concept: 'express',
            threshold: 0,
            leak: 0,
            params: { rate: 0 },
          },
        ],
        channels: [
          { from: 'entry', to: 'spread', exit: 'none', weight: 1, bandwidth: null },
          { from: 'spread', to: 'whisper', exit: 'match', weight: 1, bandwidth: null },
        ],
      },
    },
    nodes: [
      { name: 'in', measure: 'attention', concept: null, threshold: 0, leak: 0 },
      {
        name: 'expose',
        measure: 'scandal',
        concept: 'leak',
        threshold: 0,
        leak: 0,
        params: { virality: 2.2 },
      },
    ],
    instances: [{ graph: 'rumor_relay', name: 'wave' }],
    channels: [
      { from: 'in', to: { instance: 'wave', node: 'entry' }, exit: 'none', weight: 1, bandwidth: null },
      { from: { instance: 'wave', node: 'spread' }, to: 'expose', exit: 'rest', weight: 1, bandwidth: null },
    ],
  },
  // 3. Modular multi-instance composed graph (`ogmr.occult.v1`)
  occult: {
    format: 'ogmr-graph/1.0.0',
    id: 'starter:occult-rite',
    lexicon: 'ogmr.occult.v1',
    subgraphs: {
      blood_conduit: {
        id: 'blood_conduit',
        nodes: [
          { name: 'in', measure: 'blood', concept: null, threshold: 0, leak: 0 },
          {
            name: 'walk',
            measure: 'blood',
            concept: 'walk_bloodline',
            threshold: 0,
            leak: 0,
            params: { maxHops: 4, hopDelay: 0.35 },
          },
        ],
        channels: [
          { from: 'in', to: 'walk', exit: 'none', weight: 1, bandwidth: null },
        ],
      },
      hex_burst: {
        id: 'hex_burst',
        nodes: [
          { name: 'in', measure: 'hex', concept: null, threshold: 0, leak: 0 },
          {
            name: 'hex_corr',
            measure: 'corruption',
            concept: 'channel',
            threshold: 0,
            leak: 0,
            params: { rate: 0 },
          },
          {
            name: 'hex_dread',
            measure: 'dread',
            concept: 'channel',
            threshold: 0,
            leak: 0,
            params: { rate: 0 },
          },
        ],
        channels: [
          { from: 'in', to: 'hex_corr', exit: 'none', weight: 0.625, bandwidth: null },
          { from: 'in', to: 'hex_dread', exit: 'none', weight: 0.375, bandwidth: null },
        ],
      },
    },
    instances: [
      { graph: 'blood_conduit', name: 'conduit' },
      { graph: 'hex_burst', name: 'payload' },
    ],
    channels: [
      {
        from: { instance: 'conduit', node: 'walk' },
        to: { instance: 'payload', node: 'in' },
        exit: 'match',
        weight: 0.5,
        bandwidth: null,
      },
      {
        from: { instance: 'conduit', node: 'walk' },
        to: { instance: 'payload', node: 'in' },
        exit: 'rest',
        weight: 1,
        bandwidth: null,
      },
    ],
  },
};

// ---- Session & Backend API Helpers ----
async function postJson(url, body) {
  const res = await fetch(url, {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify(body),
  });
  return res.json();
}

async function startSession(worldId) {
  if (evtSource) { evtSource.close(); evtSource = null; }
  const data = await postJson('/api/session', { world: worldId });
  sessionId = data.sessionId;
  latestFrame = data.frame;
  syncWorldUI();
  updateLiveHud();
  evtSource = new EventSource(`/api/session/${sessionId}/stream`);
  evtSource.onmessage = (ev) => {
    try {
      latestFrame = JSON.parse(ev.data);
      updateLiveHud();
      editor.updatePulses(latestFrame.pulses, latestFrame.wirePulses);
    } catch { /* ignore malformed SSE chunk */ }
  };
}

async function sendControl(cmd) {
  if (!sessionId) return;
  const r = await postJson(`/api/session/${sessionId}/control`, cmd);
  if (r.frame) {
    latestFrame = r.frame;
    syncWorldUI();
    updateLiveHud();
  }
}

function syncBudgetUI(nextBudget) {
  if (typeof nextBudget !== 'number' || !Number.isFinite(nextBudget) || nextBudget <= 0) return;
  const clamped = Math.max(20, Math.min(2000, Math.round(nextBudget)));
  budget = clamped;
  const slider = $('budget-slider');
  if (slider) {
    slider.max = String(Math.max(1000, clamped));
    slider.value = String(clamped);
  }
  const valEl = $('budget-val');
  if (valEl) valEl.textContent = String(clamped);
}

function resetCam3d() {
  cam3d.yaw = DEFAULT_CAM3D.yaw;
  cam3d.pitch = DEFAULT_CAM3D.pitch;
  cam3d.zoom = DEFAULT_CAM3D.zoom;
  cam3d.pan = [0, 0, 0];
}

function isCurrentWorld3d() {
  return latestFrame?.domain === 'spatial-3d' || (latestFrame?.panels ?? []).some((p) => p.is3d);
}

function computeMoveVector() {
  if (!latestFrame || latestFrame.domain === 'graph-0d') return [0, 0, 0];
  const fwd = (keysHeld.has('w') || keysHeld.has('arrowup') ? 1 : 0)
    - (keysHeld.has('s') || keysHeld.has('arrowdown') ? 1 : 0);
  const str = (keysHeld.has('d') || keysHeld.has('arrowright') ? 1 : 0)
    - (keysHeld.has('a') || keysHeld.has('arrowleft') ? 1 : 0);

  if (isCurrentWorld3d()) {
    const vert = (keysHeld.has('e') ? 1 : 0) - (keysHeld.has('q') ? 1 : 0);
    const forwardXY = [-Math.sin(cam3d.yaw), Math.cos(cam3d.yaw)];
    const rightXY = [Math.cos(cam3d.yaw), Math.sin(cam3d.yaw)];
    let dx = fwd * forwardXY[0] + str * rightXY[0];
    let dy = fwd * forwardXY[1] + str * rightXY[1];
    let dz = vert;
    const len = Math.hypot(dx, dy, dz);
    if (len > 1e-6) {
      dx /= len;
      dy /= len;
      dz /= len;
    }
    return [r3(dx), r3(dy), r3(dz)];
  }

  let dx = str;
  let dy = fwd;
  const len = Math.hypot(dx, dy);
  if (len > 1e-6) {
    dx /= len;
    dy /= len;
  }
  return [r3(dx), r3(dy), 0];
}

function syncMoveInput(force = false) {
  if (!sessionId) return;
  const [dx, dy, dz] = computeMoveVector();
  const changed = force
    || Math.abs(dx - lastMoveInput.dx) > 1e-3
    || Math.abs(dy - lastMoveInput.dy) > 1e-3
    || Math.abs(dz - lastMoveInput.dz) > 1e-3;
  if (!changed) return;
  lastMoveInput = { dx, dy, dz };
  sendControl({ action: 'move-input', dx, dy, dz });
}

function resetMoveInput(sendZero = true) {
  keysHeld.clear();
  const hadNonZero = Math.abs(lastMoveInput.dx) > 1e-3
    || Math.abs(lastMoveInput.dy) > 1e-3
    || Math.abs(lastMoveInput.dz) > 1e-3;
  lastMoveInput = { dx: 0, dy: 0, dz: 0 };
  if (sendZero && hadNonZero && sessionId) {
    sendControl({ action: 'move-input', dx: 0, dy: 0, dz: 0 });
  }
}

function currentCastExtra() {
  if (isCurrentWorld3d()) {
    return mouse3d ? { aimPos: mouse3d.pos, panelIdx: mouse3d.panelIdx } : {};
  }
  return mouseWorld ? { aimPos: [mouseWorld.u, mouseWorld.v], panelIdx: mouseWorld.panelIdx } : {};
}

async function switchLiveWorld(targetWorld, { autoLoadPreset = false, silent = false } = {}) {
  if (!targetWorld || targetWorld === currentWorld) return false;
  resetMoveInput(true);
  currentWorld = targetWorld;
  if (targetWorld !== 'social' && targetWorld !== 'occult') {
    lastSpatialWorld = targetWorld;
  }
  for (const x of $('world-tabs').querySelectorAll('.world-tab')) {
    x.classList.toggle('active', x.dataset.world === targetWorld);
  }
  mouseWorld = null;
  mouse3d = null;
  lastPointer = null;
  hoverActorId = null;
  activeActorId = null;
  activeAimPreset = null;
  camDrag = null;
  nodeDrag = null;
  graphNodeOffsets.clear();
  canvas.classList.remove('orbiting', 'panning', 'dragging-node');
  resetCam3d();
  tooltipEl.style.display = 'none';
  await sendControl({ action: 'switch-world', world: targetWorld });

  if (autoLoadPreset && !isLexiconCompatibleWithWorld(currentGraph?.lexicon, targetWorld)) {
    const fittingId = getDefaultPresetIdForWorld(targetWorld);
    if (fittingId) {
      await loadPresetById(fittingId, { skipWorldAutoSwitch: true });
      if (!silent) {
        notify(`Switched to ${WORLD_LABELS[targetWorld] ?? targetWorld} (${getWorldLexiconId(targetWorld)})`);
      }
      return true;
    }
    syncActiveLexicon(getWorldLexiconId(targetWorld));
  } else if (!currentGraph?.lexicon) {
    syncActiveLexicon(getWorldLexiconId(targetWorld));
    editor.render();
  }
  await runInspect();
  return true;
}

async function liveCast(extra = {}) {
  if (!sessionId || !currentGraph) return;
  const payload = {
    graph: toSchemaCleanGraph(currentGraph),
    budget,
    ...extra,
  };
  const is0d = currentWorld === 'social' || currentWorld === 'occult' || latestFrame?.domain === 'graph-0d';
  if (is0d && !payload.actorId && activeActorId) {
    payload.actorId = activeActorId;
  } else if (!is0d && !payload.aimPos && activeAimPreset) {
    payload.preset = activeAimPreset;
  }
  const r = await postJson(`/api/session/${sessionId}/cast`, payload);
  if (!r.ok) {
    const detail = r.compatibilityWarning
      || (r.validationError ? formatValidationError(r.validationError) : (r.error || 'invalid graph'));
    notify(`Cast failed: ${detail}`);
  }
  if (r.frame) {
    latestFrame = r.frame;
    updateLiveHud();
    editor.updatePulses(latestFrame.pulses, latestFrame.wirePulses);
  }
}

function scheduleInspect() {
  clearTimeout(inspectTimer);
  inspectTimer = setTimeout(runInspect, 90);
}

async function runInspect() {
  inspectTimer = null;
  if (!currentGraph) return;
  const seq = ++inspectSeq;
  try {
    const info = await postJson('/api/graph/inspect', {
      world: currentWorld,
      graph: toSchemaCleanGraph(currentGraph),
    });
    if (seq !== inspectSeq) return;
    if (info && info.valid === undefined && typeof info.ok === 'boolean') {
      info.valid = info.ok;
    }
    editor.setInspection(info);
    renderGraphDiagnostics(info);
  } catch { /* ignore transient network errors */ }
}

async function fetchPresetGraph(id) {
  const res = await fetch(`/api/graph/preset?id=${encodeURIComponent(id)}`);
  if (!res.ok) {
    notify(`Preset '${id}' not found`);
    return null;
  }
  return res.json();
}

async function loadPresetById(id, { skipWorldAutoSwitch = false } = {}) {
  const data = await fetchPresetGraph(id);
  if (!data?.graph) return;
  const metaEntry = getPresets().find((e) => e.id === data.id);
  const targetLex = data.graph.lexicon || data.lexicon || getWorldLexiconId(currentWorld);

  if (!skipWorldAutoSwitch) {
    const neededWorld = preferredWorldForLexicon(targetLex, data.domain);
    if (neededWorld && neededWorld !== currentWorld) {
      await switchLiveWorld(neededWorld, { autoLoadPreset: false, silent: true });
      notify(`Switched live world to ${WORLD_LABELS[neededWorld] ?? neededWorld} for ${targetLex}`);
    }
  }

  // Sync preset authored Flux budget only when user has not manually customized the Flux slider
  if (!userCustomizedBudget) {
    const presetBudget = (typeof data.budget === 'number' && data.budget > 0)
      ? data.budget
      : (typeof metaEntry?.budget === 'number' && metaEntry.budget > 0 ? metaEntry.budget : 300);
    syncBudgetUI(presetBudget);
  }

  // Sync preset default actor (0D graph worlds) or aim preset (spatial worlds)
  const presetTarget = data.preset ?? metaEntry?.preset ?? null;
  const is0d = currentWorld === 'social' || currentWorld === 'occult' || latestFrame?.domain === 'graph-0d';
  if (presetTarget) {
    if (is0d) {
      activeActorId = String(presetTarget);
      activeAimPreset = null;
      await sendControl({ action: 'select-actor', actorId: activeActorId });
    } else {
      activeActorId = null;
      activeAimPreset = String(presetTarget);
      await sendControl({ action: 'aim-preset', preset: activeAimPreset });
    }
  } else {
    activeActorId = null;
    activeAimPreset = null;
  }

  syncActiveLexicon(targetLex);
  currentPresetId = data.id;
  currentPresetTitle = data.title;
  $('preset-name').textContent = data.title;
  currentGraph = toSchemaCleanGraph(data.graph);
  editor.setGraph(currentGraph, { resetLayout: true, scopePath: [] });
  syncModalActionUI();
  await runInspect();
}

async function insertPresetById(id, { atPos = null, keepOpen = false } = {}) {
  const data = await fetchPresetGraph(id);
  if (!data?.graph) return;
  if (!currentGraph) return loadPresetById(id);
  const curLex = currentGraph.lexicon || getWorldLexiconId(currentWorld);
  const incLex = data.graph.lexicon || data.lexicon || curLex;
  if (!areLexiconsMergeCompatible(curLex, incLex)) {
    notify(`Cannot insert "${data.title}" (${incLex}) into ${curLex} graph — switch lexicon or Open as a new Graph.`);
    return;
  }
  const ok = editor.insertPresetIntoGraph(data.graph, {
    title: data.title,
    atPos: atPos ?? modalInsertPos,
  });
  modalInsertPos = null;
  if (ok) {
    currentPresetTitle = `${currentPresetTitle.split(' + ')[0]} + ${data.title}`;
    $('preset-name').textContent = currentPresetTitle;
    syncModalActionUI();
    await runInspect();
    if (!keepOpen) closePresetModal();
  }
}

async function replaceScopeWithPresetById(id) {
  const data = await fetchPresetGraph(id);
  if (!data?.graph) return;
  if (!currentGraph) return loadPresetById(id);
  if (editor.scopePath.length === 0) {
    const targetLex = data.graph.lexicon || data.lexicon;
    const neededWorld = preferredWorldForLexicon(targetLex, data.domain);
    if (neededWorld && neededWorld !== currentWorld) {
      await switchLiveWorld(neededWorld, { autoLoadPreset: false, silent: true });
    }
    syncActiveLexicon(targetLex);
  } else {
    const curLex = currentGraph.lexicon || getWorldLexiconId(currentWorld);
    const incLex = data.graph.lexicon || data.lexicon || curLex;
    if (!areLexiconsMergeCompatible(curLex, incLex)) {
      notify(`Cannot load "${data.title}" (${incLex}) into ${curLex} subgraph scope — switch graph lexicon first.`);
      return;
    }
  }
  const ok = editor.replaceActiveScopeWithPreset(data.graph, {
    title: data.title,
  });
  if (ok) {
    syncModalActionUI();
    await runInspect();
    closePresetModal();
  }
}

function stepPreset(delta) {
  const all = getPresets();
  if (!all.length) return;
  const compatible = all.filter((e) => isPresetCompatibleWithWorld(e, currentWorld));
  const list = compatible.length > 0 ? compatible : all;
  const i = list.findIndex((e) => e.id === currentPresetId);
  const next = list[((i < 0 ? 0 : i) + delta + list.length) % list.length];
  if (next) loadPresetById(next.id, { skipWorldAutoSwitch: true });
}

async function compileCardsToBlueprint(cardsStr, { append = false } = {}) {
  const cleaned = cardsStr.trim();
  if (!cleaned) return;
  const res = await fetch(`/api/graph/preset?cards=${encodeURIComponent(cleaned)}`);
  if (!res.ok) return notify('Could not compile wand cards');
  const data = await res.json();
  if (!data?.graph) return notify('Wand compiler returned empty graph');
  const dropped = Array.isArray(data.dropped) ? data.dropped.filter(Boolean) : [];
  const targetLex = data.graph.lexicon || data.lexicon || 'ogmr.alchemy.v1';

  if (append && currentGraph) {
    const curLex = currentGraph.lexicon || getWorldLexiconId(currentWorld);
    if (!areLexiconsMergeCompatible(curLex, targetLex)) {
      notify(`Cannot append Noita wand (${targetLex}) into ${curLex} graph — open it as a new Graph or switch to alchemy.`);
      return;
    }
    editor.insertPresetIntoGraph(data.graph, { title: `wand: ${cleaned}`, atPos: modalInsertPos });
    modalInsertPos = null;
    syncModalActionUI();
    closePresetModal();
    await runInspect();
    if (dropped.length > 0) {
      notify(`Appended wand — warning: ignored unrecognized card(s): ${dropped.join(', ')}`);
    }
    return;
  }

  const neededWorld = preferredWorldForLexicon(targetLex, 'spatial');
  if (neededWorld && neededWorld !== currentWorld) {
    await switchLiveWorld(neededWorld, { autoLoadPreset: false, silent: true });
  }
  syncActiveLexicon(targetLex);
  currentPresetId = null;
  currentPresetTitle = `wand: ${cleaned}`;
  $('preset-name').textContent = currentPresetTitle.slice(0, 26);
  currentGraph = toSchemaCleanGraph(data.graph);
  editor.setGraph(currentGraph, { resetLayout: true, scopePath: [] });
  syncModalActionUI();
  closePresetModal();
  await runInspect();
  if (dropped.length > 0) {
    notify(`Compiled wand — warning: ignored unrecognized card(s): ${dropped.join(', ')}`);
  } else {
    notify('Compiled Noita wand cards into OGMR v1.0.0 Graph!');
  }
}

// ---- World UI, Conservation Ledger & Diagnostics ----
function buildWorldTabs() {
  const worlds = getWorldMetas();
  $('world-tabs').innerHTML = worlds.map((w) => {
    const desc = w.description ?? w.desc ?? w.name ?? w.id;
    const lexId = w.lexiconId ?? getWorldLexiconId(w.id);
    const title = `${desc} [${lexId}]`;
    return `<button class="world-tab ${w.domain === 'graph-0d' ? 'is0d' : ''} ${w.id === currentWorld ? 'active' : ''}" data-world="${esc(w.id)}" title="${esc(title)}">${esc(WORLD_LABELS[w.id] ?? w.name ?? w.id)}</button>`;
  }).join('');
  for (const b of $('world-tabs').querySelectorAll('.world-tab')) {
    b.onclick = async () => {
      const w = b.dataset.world;
      if (w === currentWorld) return;
      await switchLiveWorld(w, { autoLoadPreset: true });
    };
  }
}

function setHtmlIfChanged(id, cacheKey, html) {
  if (hudHtmlCache[cacheKey] === html) return;
  hudHtmlCache[cacheKey] = html;
  const el = $(id);
  if (el) el.innerHTML = html;
}

function syncWorldUI() {
  if (!latestFrame) return;
  const is0d = latestFrame.domain === 'graph-0d';
  const is3d = latestFrame.domain === 'spatial-3d' || (latestFrame.panels ?? []).some((p) => p.is3d);
  $('world-stage')?.classList.toggle('is-3d', is3d);

  const hintText = is0d
    ? 'Click node to cast · Right-Click set origin · Hover inspect · Space cast'
    : is3d
      ? 'WASD/QE move · Left-Click 3D aim+cast · Right-Drag orbit · Mid/Shift+Right pan · Wheel zoom · R reset'
      : 'WASD move · Mouse aim · Left-Click cast · Shift+Click spawn · Space cast';
  if (hintText !== lastWorldUiHint) {
    lastWorldUiHint = hintText;
    $('hud-hint').textContent = hintText;
  }

  const keyEntries = latestFrame.key ?? [];
  const keySig = `${latestFrame.world}|${JSON.stringify(keyEntries)}`;
  if (keySig !== lastWorldUiKeySig) {
    lastWorldUiKeySig = keySig;
    $('world-key').innerHTML = keyEntries
      .map(([col, lbl]) => `<span><i style="background:${esc(col)}"></i>${esc(lbl)}</span>`)
      .join('');
  }

  const actions = latestFrame.actions ?? [];
  const actionsSig = `${latestFrame.world}|${JSON.stringify(actions)}`;
  if (actionsSig !== lastWorldUiActionsSig) {
    lastWorldUiActionsSig = actionsSig;
    $('world-actions').innerHTML = '<span class="label">Actions:</span>'
      + actions.map((a) => `<button class="btn-sm" data-wact="${esc(a.id)}" title="${esc(a.description ?? '')}">${esc(a.label)}</button>`).join('')
      + '<button class="btn-sm btn-danger" id="btn-cancel-all" style="margin-left:auto" title="Cancel all active executions &amp; revoke fields">Cancel Active</button>';

    for (const b of $('world-actions').querySelectorAll('[data-wact]')) {
      b.onclick = () => sendControl({ action: 'world-action', id: b.dataset.wact });
    }
    $('world-actions').querySelector('#btn-cancel-all').onclick = () => sendControl({ action: 'cancel-all' });
  }

  const pauseLabel = latestFrame.paused ? '▶ Play' : '⏸ Pause';
  const pauseBtn = $('btn-pause');
  if (pauseBtn && pauseBtn.textContent !== pauseLabel) {
    pauseBtn.textContent = pauseLabel;
  }
}

function updateLiveHud() {
  if (!latestFrame) return;
  const f = latestFrame;
  const st = f.stats ?? {};
  const ledger = f.ledger ?? {};
  const activeRuns = st.activeRuns ?? 0;
  const totalCasts = st.totalCasts ?? 0;
  const maxImb = Number.isFinite(st.maxImbalance) ? st.maxImbalance : 0;
  const diagnostics = ledger.diagnostics ?? st.diagnostics ?? 0;

  $('hud-status').textContent = `t = ${(f.t ?? 0).toFixed(2)}s · ${f.paused ? 'PAUSED' : 'LIVE'} · casts: ${totalCasts} · active: ${activeRuns}${f.caster?.actorId ? ` · @${f.caster.actorId}` : ''}`;

  const imbEl = $('hud-imbalance');
  imbEl.textContent = `imbalance ${maxImb.toExponential(1)} · diag ${diagnostics}`;
  imbEl.style.color = diagnostics === 0 && maxImb < 1e-6 ? '#6ee7b7' : '#fda4af';

  // Open-System Conservation Ledger (`Inflow`, `Absorbed`, `Unhandled`, `Cancelled`, `Held`, `Diagnostics`)
  const inflowMap = ledger.inflow ?? st.inflow ?? {};
  const inflowTotal = sumValues(inflowMap);
  const rawAbsorbed = ledger.absorbed ?? st.absorbed;
  const absorbedMap = Object.keys(rawAbsorbed ?? {}).length ? rawAbsorbed : (st.delivered ?? {});
  const absorbedTotal = sumValues(absorbedMap);
  const unhandledTotal = sumValues(ledger.unhandled ?? st.unhandled);
  const cancelledTotal = scalarOrSum(ledger.cancelled ?? st.cancelled);
  const cancelledByMeasure = ledger.cancelledByMeasure ?? st.cancelledByMeasure ?? {};
  const cancelledEntries = Object.entries(cancelledByMeasure)
    .filter(([, v]) => Number.isFinite(v) && v > 0.05)
    .sort((a, b) => b[1] - a[1]);
  const cancelledFullTip = cancelledEntries.map(([m, v]) => `${m} ${v.toFixed(1)}`).join(', ');
  const cancelledTopHtml = cancelledEntries
    .slice(0, 3)
    .map(([m, v]) => `${esc(m)} ${v.toFixed(1)}`)
    .join(', ');
  const cancelledBreakdown = cancelledTopHtml
    ? ` <span style="opacity:.8">(${cancelledTopHtml}${cancelledEntries.length > 3 ? ', …' : ''})</span>`
    : '';
  const heldTotal = scalarOrSum(ledger.held ?? st.held);
  const dissTotal = scalarOrSum(ledger.dissipated ?? st.dissipated);
  const showDissipated =
    typeof ledger.dissipated === 'number'
    || (ledger.dissipated && typeof ledger.dissipated === 'object' && dissTotal > 0.05)
    || dissTotal > 0.05;
  const diagCls = diagnostics === 0 ? 'cl-ok' : 'cl-warn';

  const measureChips = Object.entries(inflowMap)
    .filter(([, v]) => v > 0.05)
    .sort((a, b) => b[1] - a[1])
    .slice(0, 4)
    .map(([m, v]) => `<span class="cl-item"><i style="display:inline-block;width:7px;height:7px;border-radius:50%;background:${conceptColor(m)}"></i>${esc(m)} <b>${v.toFixed(1)}</b></span>`)
    .join('');

  const ledgerHtml = `
    <span class="cl-item">Inflow <b>${inflowTotal.toFixed(1)}</b></span>
    <span class="cl-item">Absorbed <b>${absorbedTotal.toFixed(1)}</b></span>
    <span class="cl-item">Unhandled <b>${unhandledTotal.toFixed(1)}</b></span>
    ${cancelledTotal > 0.05 ? `<span class="cl-item"${cancelledFullTip ? ` title="${esc(`Cancelled: ${cancelledFullTip}`)}"` : ''}>Cancelled <b>${cancelledTotal.toFixed(1)}</b>${cancelledBreakdown}</span>` : ''}
    <span class="cl-item cl-held" title="Active flux currently buffered in LIF/Hold nodes or in-flight carriers">Held <b>${heldTotal.toFixed(1)}</b></span>
    ${showDissipated ? `<span class="cl-item cl-diss" title="Thermodynamic conversion loss across cross-measure APSP routes">Dissipated <b>${dissTotal.toFixed(1)}</b></span>` : ''}
    <span class="cl-item ${diagCls}">Diagnostics <b>${diagnostics}</b></span>
    ${measureChips}
  `;
  setHtmlIfChanged('conservation-ledger', 'ledger', ledgerHtml);

  // Stacked per-measure flux bar
  const segs = [];
  for (const [k, v] of Object.entries(absorbedMap)) {
    if (v > 0.05) {
      const sign = Math.sign(st.net?.[k] ?? v) || 1;
      segs.push({ label: signedName(k, sign), val: v, col: conceptColor(k, sign) });
    }
  }
  if (heldTotal > 0.05) segs.push({ label: 'held (buffered / in flight)', val: heldTotal, col: '#818cf8' });
  if (cancelledTotal > 0.05) {
    const canLabel = cancelledEntries.length
      ? `cancelled (${cancelledEntries.slice(0, 2).map(([m, v]) => `${m} ${v.toFixed(1)}`).join(', ')})`
      : 'cancelled';
    segs.push({ label: canLabel, val: cancelledTotal, col: '#f59e0b' });
  }
  if (unhandledTotal > 0.05) segs.push({ label: 'unhandled', val: unhandledTotal, col: '#94a3b8' });
  if (dissTotal > 0.05) segs.push({ label: 'dissipated (conversion loss)', val: dissTotal, col: '#475569' });

  const sum = segs.reduce((a, s) => a + s.val, 0);
  const fluxBarHtml = sum > 0
    ? segs.map((s) => `<div style="width:${(100 * s.val) / sum}%;background:${s.col}" title="${esc(s.label)}: ${s.val.toFixed(1)}"></div>`).join('')
    : '';
  const fluxLegendHtml = sum > 0
    ? segs.map((s) => `<span><i style="background:${s.col}"></i>${esc(s.label)} <b>${s.val.toFixed(1)}</b></span>`).join('')
    : '<span style="color:var(--muted)">Cast a Graph (Click canvas or press Space) to observe live open-system conservation.</span>';
  setHtmlIfChanged('flux-bar', 'fluxBar', fluxBarHtml);
  setHtmlIfChanged('flux-legend', 'fluxLegend', fluxLegendHtml);

  // World Metrics Grid with baseline deltas
  const base = f.baselineMetrics ?? {};
  const metricsHtml = Object.entries(f.metrics ?? {}).map(([k, v]) => {
    const b = base[k] ?? v;
    const d = v - b;
    const dStr = Math.abs(d) > 0.05
      ? `<span class="md ${d > 0 ? 'pos' : 'neg'}">${d > 0 ? '+' : ''}${d.toFixed(1)}</span>`
      : '';
    return `<div class="metric-box"><div class="mk">${esc(k)}</div><div class="mv">${Number.isInteger(v) ? v : v.toFixed(1)}${dStr}</div></div>`;
  }).join('');
  setHtmlIfChanged('metrics-grid', 'metrics', metricsHtml);

  // Live Events Log
  const eventsHtml = [...(f.events ?? [])].reverse().map((e) =>
    `<div class="event-line"><span class="et">${(e.t ?? 0).toFixed(2)}s</span><span class="ek">${esc(e.type)}</span><span>${e.instance !== undefined ? `I${esc(e.instance)}${e.node !== undefined ? `:#${esc(e.node)}` : ''} ` : ''}${esc(e.detail)}</span></div>`,
  ).join('') || '<div style="color:var(--muted)">No events yet. Cast a Graph!</div>';
  setHtmlIfChanged('event-list', 'events', eventsHtml);
}

function updateCompatibilityBanner(info) {
  const banner = $('compat-banner');
  if (!banner) return;
  const graphLex = info?.lexicon || currentGraph?.lexicon || '';
  const worldLex = info?.worldLexicon || getWorldLexiconId(currentWorld);
  const warning = info?.compatibilityWarning
    || (info?.compatible === false || !isLexiconCompatibleWithWorld(graphLex, currentWorld)
      ? `Graph lexicon "${graphLex}" is incompatible with world "${currentWorld}" (${worldLex}).`
      : null);

  if (!warning) {
    banner.style.display = 'none';
    banner.innerHTML = '';
    return;
  }

  const targetWorld = preferredWorldForLexicon(graphLex);
  const canSwitch = targetWorld && targetWorld !== currentWorld;
  banner.style.display = 'flex';
  banner.innerHTML = `
    <span class="badge degrade">lexicon mismatch</span>
    <span class="compat-msg">${esc(warning)}</span>
    ${canSwitch ? `<button class="btn-sm btn-warn" id="btn-compat-switch">Switch to ${esc(WORLD_LABELS[targetWorld] ?? targetWorld)}</button>` : ''}
  `;
  const swBtn = banner.querySelector('#btn-compat-switch');
  if (swBtn) {
    swBtn.onclick = () => switchLiveWorld(targetWorld, { autoLoadPreset: false });
  }
}

function renderGraphDiagnostics(info) {
  const rows = [];
  if (!info) {
    updateCompatibilityBanner(null);
    $('plan-list').innerHTML = '<div style="color:var(--muted)">Waiting for native OGMR inspection…</div>';
    return;
  }

  updateCompatibilityBanner(info);

  const isValid = typeof info.valid === 'boolean' ? info.valid : Boolean(info.ok);
  const entries = info.entries ?? info.autoIn ?? [];
  const routes = info.routes ?? [];
  const graphLex = info.lexicon || currentGraph?.lexicon || activeLexiconId;
  const worldLex = info.worldLexicon || getWorldLexiconId(currentWorld);
  const compatWarn = info.compatibilityWarning
    || (info.compatible === false ? `Graph lexicon "${graphLex}" does not match world lexicon "${worldLex}".` : null);

  if (compatWarn) {
    rows.push(
      `<div class="plan-row"><span class="badge degrade">mismatch</span><span style="color:#fde68a">${esc(compatWarn)}</span></div>`,
    );
  }

  if (isValid) {
    const reuseNote = entries.length === 0 ? ' (reusable subgraph)' : '';
    rows.push(
      `<div class="plan-row"><span class="badge ok">valid</span>${lexPillHtml(graphLex)}<span>OGMR runtime verified · <b>${entries.length}</b> AUTO IN${reuseNote} · <b>${routes.length}</b> APSP route(s) · world ${lexPillHtml(worldLex)}</span></div>`,
    );
  } else {
    rows.push(
      `<div class="plan-row"><span class="badge dissipate">invalid</span>${lexPillHtml(graphLex)}<span>Graph failed native OGMR validation</span></div>`,
    );
    if (info.jsonError) {
      rows.push(`<div class="plan-row"><span class="badge dissipate">json</span><span>${esc(formatJsonError(info.jsonError))}</span></div>`);
    }
    if (info.validationError) {
      rows.push(`<div class="plan-row"><span class="badge dissipate">validation</span><span>${esc(formatValidationError(info.validationError))}</span></div>`);
    }
    for (const msg of info.errors ?? []) {
      rows.push(`<div class="plan-row"><span class="badge dissipate">error</span><span>${esc(msg)}</span></div>`);
    }
  }

  // AUTO IN entries
  for (const e of entries) {
    const entryIdx = e.index ?? e.entryIndex ?? e.nodeId ?? 0;
    const mName = resolveMeasureName(e.measure ?? e.measureId);
    const mCol = conceptColor(mName);
    rows.push(
      `<div class="plan-row"><span class="bp-badge-autoin">AUTO IN #${esc(entryIdx)}</span><span style="color:${mCol};font-weight:700">${esc(mName)}</span><span class="bp-badge-bw">B_topo=${fmtBw(e.topologyBandwidth)}</span></div>`,
    );
  }

  // Active APSP cross-measure conversion routes
  for (const r of routes) {
    const retPct = Math.round((r.retention ?? r.rate ?? 0) * 100);
    rows.push(
      `<div class="plan-row"><span class="bp-badge-route">APSP ${esc(r.hops ?? 1)}h</span><span><b>${esc(r.fromMeasure)} → ${esc(r.toMeasure)}</b> <span style="color:var(--muted)">(${esc(r.from)} → ${esc(r.to)})</span> · ×${r3(r.rate ?? 0)} · ret ${retPct}%</span></div>`,
    );
  }

  // World adapter grounding notes (supports both Record and Array payloads)
  const wsEntries = Array.isArray(info.worldSupport)
    ? info.worldSupport.map((item) => [item.concept ?? item.key ?? item.name ?? 'concept', item])
    : Object.entries(info.worldSupport ?? {});
  for (const [key, ws] of wsEntries) {
    const cls = ws.supported ? 'native' : 'degrade';
    rows.push(
      `<div class="plan-row"><span class="badge ${cls}">${ws.supported ? 'native' : 'fallback'}</span><span><b>${esc(key)}</b>${ws.note ? ` <span style="color:var(--muted)">— ${esc(ws.note)}</span>` : ''}</span></div>`,
    );
  }

  $('plan-list').innerHTML = rows.join('') || '<div style="color:var(--muted)">No diagnostics reported.</div>';
}

// ---- Canvas 60 FPS Render Loop & Mouse/Keyboard Controls ----
function renderWorldCanvas(now) {
  requestAnimationFrame(renderWorldCanvas);
  if (!latestFrame) return;
  const stage = $('world-stage');
  const dpr = window.devicePixelRatio || 1;
  const W = Math.max(100, stage.clientWidth);
  const H = Math.max(100, stage.clientHeight);
  if (canvas.width !== Math.round(W * dpr) || canvas.height !== Math.round(H * dpr)) {
    canvas.width = Math.round(W * dpr);
    canvas.height = Math.round(H * dpr);
  }
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.fillStyle = SURFACE;
  ctx.fillRect(0, 0, W, H);

  const panels = latestFrame.panels ?? [];
  const gap = 8;
  const pad = 8;
  const eachH = (H - pad * 2 - gap * Math.max(0, panels.length - 1)) / Math.max(1, panels.length);
  panelRects = [];

  panels.forEach((p, idx) => {
    const py = pad + idx * (eachH + gap);
    const g = geom(p, pad, py, W - pad * 2, eachH, p.is3d ? cam3d : undefined);
    panelRects.push({ panel: p, g, idx });
  });

  // Refresh 60 fps live 3D pick & hover tooltip under stationary cursor as targets/camera move
  if (lastPointer && !camDrag && !nodeDrag) {
    const liveHit = hitTestCanvas(lastPointer.clientX, lastPointer.clientY);
    if (liveHit?.is3d) {
      mouse3d = { panelIdx: liveHit.panelIdx, ...liveHit.pick };
      updateSpatialTooltip(liveHit, liveHit.pick && liveHit.pick.hitKind !== 'plane' ? liveHit.pick : null);
    }
  }

  panelRects.forEach(({ panel: p, g, idx }) => {
    ctx.save();
    ctx.beginPath();
    ctx.rect(g.x, g.y, g.w, g.h);
    ctx.clip();
    ctx.fillStyle = SURFACE;
    ctx.fillRect(g.x, g.y, g.w, g.h);
    drawWorld(ctx, g, p, latestFrame.draw ?? [], {
      detail: true,
      castActorId: latestFrame.caster?.actorId,
      hoverActorId,
      nodeOffsets: p.isGraph && graphNodeOffsets.size > 0 ? graphNodeOffsets : null,
      modifiers: latestFrame.view?.modifiers ?? null,
      cam: cam3d,
      now,
    });
    drawLiveOverlays(ctx, g, p, latestFrame, {
      mouseWorld: !p.is3d && mouseWorld && mouseWorld.panelIdx === idx ? [mouseWorld.u, mouseWorld.v] : null,
      mouse3d: p.is3d && !camDrag && mouse3d && mouse3d.panelIdx === idx ? mouse3d : null,
      nodeOffsets: p.isGraph && graphNodeOffsets.size > 0 ? graphNodeOffsets : null,
      cam: cam3d,
      now,
    });
    ctx.restore();
    drawFrame(ctx, g, p, { cam: cam3d });
  });
}

function clampVal(v, lo, hi) {
  return v < lo ? lo : v > hi ? hi : v;
}

function formatSpatialTooltip(item) {
  const parts = [];
  const title = item.label || (item.mat ? `${item.mat} ${item.kind || 'body'}` : (item.kind || 'target'));
  parts.push(title);
  if (typeof item.hp === 'number' && Number.isFinite(item.hp)) {
    parts.push(`HP ${Math.round(clampVal(item.hp, 0, 1) * 100)}%`);
  }
  const titleLow = title.toLowerCase();
  const tags = (item.tags ?? [])
    .filter((t) => !titleLow.includes(String(t).toLowerCase()))
    .slice(0, 3);
  for (const t of tags) {
    parts.push(String(t).toUpperCase());
  }
  return parts.join(' · ');
}

function updateSpatialTooltip(hit, item) {
  if (!item) {
    tooltipEl.style.display = 'none';
    return;
  }
  tooltipEl.style.display = 'block';
  tooltipEl.style.left = `${Math.max(8, Math.min(canvas.clientWidth - 185, hit.cx + 14))}px`;
  tooltipEl.style.top = `${Math.max(8, hit.cy - 28)}px`;
  tooltipEl.innerHTML = `<div class="tt-line">${esc(formatSpatialTooltip(item))}</div>`;
}

function hitTestCanvas(clientX, clientY) {
  const rect = canvas.getBoundingClientRect();
  const cx = clientX - rect.left;
  const cy = clientY - rect.top;
  for (const pr of panelRects) {
    if (cx >= pr.g.x && cx <= pr.g.x + pr.g.w && cy >= pr.g.y && cy <= pr.g.y + pr.g.h) {
      if (pr.panel.is3d) {
        const fallbackZ = latestFrame?.caster?.pos?.[2] ?? pr.g.midZ;
        const pick = pr.g.pick3d(cx, cy, latestFrame?.draw ?? [], fallbackZ);
        const uAxis = pr.panel.u ?? 0;
        const vAxis = pr.panel.v ?? 1;
        return {
          panelIdx: pr.idx,
          u: pick.pos[uAxis],
          v: pick.pos[vAxis],
          pos3d: pick.pos,
          pick,
          cx,
          cy,
          isGraph: false,
          is3d: true,
          node: null,
          hoverEntity: null,
          pr,
        };
      }

      const [u, v] = pr.g.unpx(cx, cy);
      let node = null;
      let hoverEntity = null;

      if (pr.panel.isGraph && latestFrame) {
        const gd = (latestFrame.draw ?? []).find((d) => d.k === 'graph0d');
        if (gd) {
          let bestD = 30;
          for (const n of gd.nodes) {
            const ov = graphNodeOffsets.get(n.id);
            const [nx, ny] = pr.g.px([ov ? ov[0] : n.x, ov ? ov[1] : n.y, 0]);
            const dist = Math.hypot(cx - nx, cy - ny);
            if (dist < bestD) { bestD = dist; node = n; }
          }
        }
      } else if (latestFrame) {
        let bestDist = Infinity;
        for (const d of latestFrame.draw ?? []) {
          if (d.k === 'ball' && d.kind !== 'particle' && d.p) {
            const [bx, by] = pr.g.px(d.p);
            const rad = Math.max(8, d.r * pr.g.s + 4);
            const dist = Math.hypot(cx - bx, cy - by);
            if (dist <= rad && dist < bestDist) {
              bestDist = dist;
              hoverEntity = {
                label: d.label || (d.mat && d.kind ? `${d.mat} ${d.kind}` : (d.mat || d.kind || 'entity')),
                mat: d.mat,
                kind: d.kind,
                hp: d.hp,
                tags: d.tags,
              };
            }
          } else if (d.k === 'solid' && d.pts?.length) {
            const proj = d.pts.map((pt) => pr.g.px(pt));
            let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
            for (const [px, py] of proj) {
              if (px < minX) minX = px;
              if (px > maxX) maxX = px;
              if (py < minY) minY = py;
              if (py > maxY) maxY = py;
            }
            if (cx >= minX - 4 && cx <= maxX + 4 && cy >= minY - 4 && cy <= maxY + 4) {
              const dist = Math.hypot(cx - (minX + maxX) * 0.5, cy - (minY + maxY) * 0.5);
              if (dist < bestDist) {
                bestDist = dist;
                hoverEntity = {
                  label: d.label || (d.mat && d.kind ? `${d.mat} ${d.kind}` : (d.mat || d.kind || 'solid')),
                  mat: d.mat,
                  kind: d.kind,
                  hp: d.hp,
                  tags: d.tags,
                };
              }
            }
          }
        }
      }

      return {
        panelIdx: pr.idx,
        u,
        v,
        cx,
        cy,
        isGraph: !!pr.panel.isGraph,
        is3d: false,
        node,
        hoverEntity,
        pr,
      };
    }
  }
  return null;
}

let lastAimSent = 0;
canvas.addEventListener('mousemove', (ev) => {
  lastPointer = { clientX: ev.clientX, clientY: ev.clientY };
  if (camDrag || nodeDrag) return;
  const hit = hitTestCanvas(ev.clientX, ev.clientY);
  if (!hit) {
    mouseWorld = null;
    mouse3d = null;
    hoverActorId = null;
    tooltipEl.style.display = 'none';
    return;
  }
  if (hit.isGraph) {
    mouseWorld = null;
    mouse3d = null;
    hoverActorId = hit.node?.id ?? null;
    if (hit.node) {
      tooltipEl.style.display = 'block';
      tooltipEl.style.left = `${Math.max(8, Math.min(canvas.clientWidth - 180, hit.cx + 14))}px`;
      tooltipEl.style.top = `${Math.max(8, hit.cy - 20)}px`;
      const statRows = (hit.node.stats?.length ? hit.node.stats : (hit.node.bars ?? [])).slice(0, 9);
      tooltipEl.innerHTML = `
        <div style="font-weight:700;color:${esc(hit.node.color)}">${esc(hit.node.name)}</div>
        <div style="font-size:10px;color:var(--muted);margin-bottom:4px">${esc(hit.node.role)} · ${esc(hit.node.group)}</div>
        ${statRows.map((b) => {
          const d = typeof b.delta === 'number' && Math.abs(b.delta) >= 0.2
            ? ` <span style="font-size:9px;opacity:.85;color:${b.delta > 0 ? '#6ee7b7' : '#fda4af'}">${b.delta > 0 ? '+' : ''}${b.delta.toFixed(1)}</span>`
            : '';
          return `<div style="display:flex;justify-content:space-between;gap:8px"><span>${esc(b.label)}</span><b style="color:${esc(b.color)}">${b.value.toFixed(1)}${d}</b></div>`;
        }).join('')}
        ${(hit.node.halos ?? []).map((h) => `<div style="font-size:10px;color:${esc(h.color)};margin-top:2px">● ${esc(h.label)}</div>`).join('')}
      `;
    } else {
      tooltipEl.style.display = 'none';
    }
  } else if (hit.is3d) {
    hoverActorId = null;
    mouseWorld = null;
    activeAimPreset = null;
    mouse3d = { panelIdx: hit.panelIdx, ...hit.pick };
    updateSpatialTooltip(hit, hit.pick && hit.pick.hitKind !== 'plane' ? hit.pick : null);
    const now = performance.now();
    if (now - lastAimSent > 70) {
      lastAimSent = now;
      sendControl({ action: 'aim', pos: hit.pos3d, u: hit.u, v: hit.v, panel: hit.panelIdx });
    }
  } else {
    hoverActorId = null;
    mouse3d = null;
    activeAimPreset = null;
    mouseWorld = { panelIdx: hit.panelIdx, u: hit.u, v: hit.v };
    updateSpatialTooltip(hit, hit.hoverEntity);
    const now = performance.now();
    if (now - lastAimSent > 70) {
      lastAimSent = now;
      sendControl({ action: 'aim', u: hit.u, v: hit.v, panel: hit.panelIdx });
    }
  }
});

canvas.addEventListener('mouseleave', () => {
  lastPointer = null;
  mouseWorld = null;
  mouse3d = null;
  hoverActorId = null;
  tooltipEl.style.display = 'none';
});

canvas.addEventListener('mousedown', (ev) => {
  const hit = hitTestCanvas(ev.clientX, ev.clientY);
  if (!hit) return;

  // Interactive 3D camera controls:
  // Right-Drag or Alt+Left-Drag -> Orbit
  // Middle-Drag or Shift+Right-Drag -> Pan
  // Left-Click -> 3D Ray-Picked Cast
  // Shift+Left-Click -> 3D Ray-Picked Spawn
  if (hit.is3d) {
    if (ev.button === 1 || (ev.button === 2 && ev.shiftKey)) {
      ev.preventDefault();
      tooltipEl.style.display = 'none';
      camDrag = {
        mode: 'pan',
        startX: ev.clientX,
        startY: ev.clientY,
        startPan: [...cam3d.pan],
        g: hit.pr.g,
        moved: false,
      };
      return;
    }
    if ((ev.button === 2 && !ev.shiftKey) || (ev.button === 0 && ev.altKey)) {
      ev.preventDefault();
      tooltipEl.style.display = 'none';
      camDrag = {
        mode: 'orbit',
        startX: ev.clientX,
        startY: ev.clientY,
        startYaw: cam3d.yaw,
        startPitch: cam3d.pitch,
        moved: false,
      };
      return;
    }
    if (ev.button !== 0) return;
    if (ev.shiftKey) {
      let spawnPos = hit.pos3d;
      if (hit.pick && hit.pick.hitKind !== 'plane' && Array.isArray(hit.pick.normal)) {
        const spawnRadius = currentWorld === 'voxel3d' ? 0.55 : currentWorld === 'rapier3d' ? 0.34 : 0.38;
        const n = hit.pick.normal;
        spawnPos = [
          hit.pos3d[0] + n[0] * spawnRadius,
          hit.pos3d[1] + n[1] * spawnRadius,
          hit.pos3d[2] + n[2] * spawnRadius,
        ];
      }
      sendControl({ action: 'spawn', pos: spawnPos, u: hit.u, v: hit.v, panel: hit.panelIdx });
      return;
    }
    activeAimPreset = null;
    liveCast({ aimPos: hit.pos3d, panelIdx: hit.panelIdx });
    return;
  }

  // 0D Graph World controls:
  // Right-Click on node -> Set origin
  // Left-Click on node -> Cast (or Drag >5px to reposition node smoothly without casting)
  // Shift+Left-Click -> Spawn / recruit / inscribe
  if (hit.isGraph) {
    if (ev.button === 2) {
      if (hit.node) {
        activeActorId = hit.node.id;
        sendControl({ action: 'select-actor', actorId: hit.node.id });
        notify(`Origin set to ${hit.node.name}`);
      }
      return;
    }
    if (ev.button !== 0) return;
    if (ev.shiftKey) {
      sendControl({ action: 'spawn', u: hit.u, v: hit.v, panel: hit.panelIdx });
      return;
    }
    if (hit.node) {
      nodeDrag = {
        node: hit.node,
        pr: hit.pr,
        startX: ev.clientX,
        startY: ev.clientY,
        moved: false,
      };
    } else {
      liveCast();
    }
    return;
  }

  // 2D Spatial World controls
  if (ev.button !== 0) return;
  if (ev.shiftKey) {
    sendControl({ action: 'spawn', u: hit.u, v: hit.v, panel: hit.panelIdx });
    return;
  }
  activeAimPreset = null;
  liveCast({ aimPos: [hit.u, hit.v], panelIdx: hit.panelIdx });
});

window.addEventListener('mousemove', (ev) => {
  if (camDrag) {
    const dx = ev.clientX - camDrag.startX;
    const dy = ev.clientY - camDrag.startY;
    if (!camDrag.moved && Math.hypot(dx, dy) > 2) {
      camDrag.moved = true;
      canvas.classList.add(camDrag.mode === 'pan' ? 'panning' : 'orbiting');
    }
    if (camDrag.moved) {
      if (camDrag.mode === 'orbit') {
        cam3d.yaw = camDrag.startYaw - dx * 0.0085;
        cam3d.pitch = clampVal(camDrag.startPitch + dy * 0.0075, -0.15, 1.42);
        const now = performance.now();
        if (keysHeld.size > 0 && now - lastOrbitMoveSync > 45) {
          lastOrbitMoveSync = now;
          syncMoveInput();
        }
      } else {
        const g = camDrag.g;
        const invS = 1 / Math.max(8, g.s);
        const [x0, x1, y0, y1, z0, z1] = g.bounds3d;
        const maxSpan = Math.max(x1 - x0, y1 - y0, z1 - z0);
        const px = camDrag.startPan[0] + (-g.R[0] * dx + g.U[0] * dy) * invS;
        const py = camDrag.startPan[1] + (-g.R[1] * dx + g.U[1] * dy) * invS;
        const pz = camDrag.startPan[2] + (-g.R[2] * dx + g.U[2] * dy) * invS;
        cam3d.pan = [
          clampVal(px, -maxSpan, maxSpan),
          clampVal(py, -maxSpan, maxSpan),
          clampVal(pz, -maxSpan, maxSpan),
        ];
      }
    }
    return;
  }

  if (nodeDrag) {
    const dx = ev.clientX - nodeDrag.startX;
    const dy = ev.clientY - nodeDrag.startY;
    if (!nodeDrag.moved && Math.hypot(dx, dy) > 5) {
      nodeDrag.moved = true;
      canvas.classList.add('dragging-node');
      tooltipEl.style.display = 'none';
    }
    if (nodeDrag.moved) {
      const rect = canvas.getBoundingClientRect();
      const [nu, nv] = nodeDrag.pr.g.unpx(ev.clientX - rect.left, ev.clientY - rect.top);
      graphNodeOffsets.set(nodeDrag.node.id, [clampVal(nu, 0.05, 0.95), clampVal(nv, 0.05, 0.95)]);
    }
  }
});

window.addEventListener('mouseup', () => {
  if (camDrag) {
    const wasOrbit = camDrag.mode === 'orbit';
    camDrag = null;
    canvas.classList.remove('orbiting', 'panning');
    if (wasOrbit && keysHeld.size > 0) {
      syncMoveInput();
    }
    return;
  }
  if (nodeDrag) {
    const drag = nodeDrag;
    nodeDrag = null;
    canvas.classList.remove('dragging-node');
    if (!drag.moved) {
      activeActorId = drag.node.id;
      liveCast({ actorId: drag.node.id });
    }
  }
});

canvas.addEventListener('wheel', (ev) => {
  const hit = hitTestCanvas(ev.clientX, ev.clientY);
  if (!hit?.is3d) return;
  ev.preventDefault();
  const factor = ev.deltaY < 0 ? 1.1 : 1 / 1.1;
  cam3d.zoom = clampVal(cam3d.zoom * factor, 0.45, 3.2);
}, { passive: false });

canvas.addEventListener('contextmenu', (ev) => ev.preventDefault());

// Smooth continuous camera-relative movement (`move-input`) + Studio keyboard shortcuts
window.addEventListener('keydown', (ev) => {
  if (ev.target.matches('input, select, textarea')) return;
  const k = ev.key.toLowerCase();
  if (MOVE_KEYS.has(k)) {
    if (k.startsWith('arrow')) ev.preventDefault();
    if (!keysHeld.has(k)) {
      keysHeld.add(k);
      syncMoveInput();
    }
  } else if (k === 'r' && isCurrentWorld3d()) {
    resetCam3d();
    if (keysHeld.size > 0) syncMoveInput();
    notify('3D camera reset');
  } else if (ev.code === 'Space') {
    ev.preventDefault();
    liveCast(currentCastExtra());
  } else if (ev.key === '[') {
    stepPreset(-1);
  } else if (ev.key === ']') {
    stepPreset(1);
  }
});

window.addEventListener('keyup', (ev) => {
  const k = ev.key.toLowerCase();
  if (keysHeld.delete(k)) {
    syncMoveInput();
  }
});

window.addEventListener('blur', () => resetMoveInput(true));
document.addEventListener('visibilitychange', () => {
  if (document.hidden) resetMoveInput(true);
});

// ---- Studio Chrome & Multi-Lexicon Preset Browser Modal ----
function syncModalActionUI() {
  const scopeLabel = editor.getScopeLabel();
  const defBtn = $('mm-replace-def');
  if (defBtn) defBtn.textContent = `⇄ Into "${scopeLabel}"`;
  const modeSwitch = $('modal-mode-switch');
  if (modeSwitch) {
    for (const b of modeSwitch.querySelectorAll('.mm-btn')) {
      b.classList.toggle('active', b.dataset.mm === modalAction);
    }
  }
  const hint = $('modal-mode-hint');
  if (hint) {
    if (modalAction === 'append') {
      hint.className = 'mode-hint';
      hint.textContent = `Click inserts into "${scopeLabel}" (Shift+Click keeps open)`;
    } else if (modalAction === 'replace-def') {
      hint.className = 'mode-hint warn';
      hint.textContent = `Click replaces active scope "${scopeLabel}"`;
    } else {
      hint.className = 'mode-hint muted';
      hint.textContent = 'Click opens Graph (auto-switches world) · click + to insert';
    }
  }
}

function openPresetModal(opts = {}) {
  modalAction = opts.mode ?? 'replace';
  modalInsertPos = opts.atPos ?? null;
  if (Array.isArray(opts.scopePath)) editor.setScopePath(opts.scopePath);
  $('preset-search').value = '';
  $('preset-modal').classList.add('open');

  const c = catalogue?.counts;
  if (c) {
    const parts = [];
    if (c.total) parts.push(`${c.total} presets`);
    if (c.gallery) parts.push(`Gallery ${c.gallery}`);
    if (c.social) parts.push(`Social ${c.social}`);
    if (c.occult) parts.push(`Occult ${c.occult}`);
    if (c.noita) parts.push(`Noita ${c.noita}`);
    if (c.cards) parts.push(`${c.cards} cards`);
    $('noita-cov-badge').textContent = parts.join(' · ');
  }
  syncModalActionUI();
  renderCatPills();
  renderPresetList();
  renderCardPalette();
  const entries = getPresets();
  const cur = entries.find((e) => e.id === currentPresetId);
  renderPresetPreview(cur ?? entries[0] ?? null);
  $('preset-search').focus();
}

function closePresetModal() {
  modalInsertPos = null;
  $('preset-modal').classList.remove('open');
}

const CAT_SPECS = [
  ['featured', '★ Featured', false, (e) => Boolean(e.featured)],
  ['gallery', 'Gallery (Physical & Alchemy)', false, (e) => e.kind === 'gallery' || e.kind === 'use case'],
  ['composed', 'Composed', false, (e) => e.kind === 'composed'],
  ['social', 'Social (0D)', false, (e) => e.kind === 'social' || e.domain === 'social' || e.lexicon === 'ogmr.social.v1'],
  ['occult', 'Occult (0D)', false, (e) => e.kind === 'occult' || e.domain === 'occult' || e.lexicon === 'ogmr.occult.v1'],
  ['wand', 'Wands', false, (e) => e.kind === 'wand'],
  ['noita:projectile', 'Noita: Projectiles', true, (e) => e.kind === 'noita:projectile'],
  ['noita:static', 'Noita: Static & Areas', true, (e) => e.kind === 'noita:static'],
  ['noita:modifier', 'Noita: Modifiers', true, (e) => e.kind === 'noita:modifier'],
  ['noita:material', 'Noita: Materials', true, (e) => e.kind === 'noita:material'],
  ['noita:multicast', 'Noita: Multicast', true, (e) => e.kind === 'noita:multicast'],
  ['noita:utility', 'Noita: Utility & Passive', true, (e) => e.kind === 'noita:utility' || e.kind === 'noita:passive' || e.kind === 'noita:other'],
  ['noita:god-wand', 'Noita: God-Wands', true, (e) => e.kind === 'noita:god-wand'],
  ['fixture', 'Fixtures', false, (e) => e.kind === 'fixture'],
  ['all', 'All', false, () => true],
];

const BADGE_MAP = {
  'noita:god-wand': ['god', 'WAND'],
  'noita:projectile': ['proj', 'PROJ'],
  'noita:static': ['stat', 'STAT'],
  'noita:modifier': ['mod', 'MOD'],
  'noita:material': ['mat', 'MAT'],
  'noita:multicast': ['multi', 'CAST'],
  'noita:utility': ['util', 'UTIL'],
  'noita:passive': ['util', 'PASS'],
  'noita:other': ['multi', 'OTH'],
  social: ['d0', '0D'],
  occult: ['d0', '0D'],
  'social & occult (0D)': ['d0', '0D'],
  gallery: ['proj', 'GAL'],
  'use case': ['proj', 'GAL'],
  composed: ['multi', 'COMP'],
  wand: ['god', 'WAND'],
  fixture: ['stat', 'FIX'],
};

function renderCatPills() {
  const entries = getPresets();
  const visible = CAT_SPECS.filter(([k, , , fn]) => k === 'all' || entries.some(fn));
  if (!visible.some(([k]) => k === activeCategory)) activeCategory = visible[0]?.[0] ?? 'all';

  $('cat-pills').innerHTML = visible.map(([k, lbl, isNoita, fn]) => {
    const n = entries.filter(fn).length;
    return `<button class="cat-pill ${isNoita ? 'pill-noita' : ''} ${activeCategory === k ? 'active' : ''}" data-cat="${esc(k)}">${esc(lbl)} <span style="opacity:.65">${n}</span></button>`;
  }).join('');
  for (const b of $('cat-pills').querySelectorAll('.cat-pill')) {
    b.onclick = () => {
      activeCategory = b.dataset.cat;
      $('preset-search').value = '';
      renderCatPills();
      renderPresetList();
    };
  }
}

function renderCardPalette() {
  const pal = $('card-palette');
  if (!catalogue?.cardGroups || pal.dataset.built === '1') return;
  pal.dataset.built = '1';
  pal.innerHTML = Object.entries(catalogue.cardGroups).map(([grp, list]) => `
    <div class="cp-group">
      <span class="cp-lbl">${esc(grp)}</span>
      ${list.map((c) => `<button class="cp-chip" data-card="${esc(c)}">${esc(c)}</button>`).join('')}
    </div>
  `).join('');
  for (const ch of pal.querySelectorAll('.cp-chip')) {
    ch.onclick = () => {
      const inp = $('wand-input');
      inp.value = inp.value.trim() ? `${inp.value.trim()}, ${ch.dataset.card}` : ch.dataset.card;
      inp.focus();
    };
  }
}

function renderPresetPreview(e) {
  const box = $('preset-preview');
  if (!box) return;
  if (!e) {
    box.innerHTML = '<div class="pp-desc">Hover any preset to inspect its lexicon, Noita mapping, OGMR v1.0.0 graph shape, and mechanics.</div>';
    return;
  }
  const st = e.stats
    ? `${e.stats.instances > 0 ? `${e.stats.instances} inst · ` : ''}${e.stats.subgraphs > 0 ? `${e.stats.subgraphs} sub · ` : ''}${e.stats.nodes}n`
    : (e.domain ?? '');
  const typeLbl = e.noitaType ? `Noita ${e.noitaType}` : e.kind;
  const noitaList = e.noita?.length ? `Noita: ${e.noita.join(' + ')}` : '';
  const scopeLbl = editor.getScopeLabel();
  box.innerHTML = `
    <div class="pp-top">
      <b>${esc(e.title)}</b>
      ${lexPillHtml(e.lexicon)}
      <span class="pp-meta">${esc(typeLbl)} · ${esc(st)}</span>
      ${noitaList ? `<span class="pp-noita" style="margin-left:0">${esc(noitaList)}</span>` : ''}
      <span class="pp-actions">
        <button class="btn-sm" id="pp-act-open" title="Open Graph (auto-switches live world if needed)">Open</button>
        <button class="btn-sm btn-ok" id="pp-act-add" title="Insert this preset into your active Graph scope">+ Add to Graph</button>
        <button class="btn-sm btn-warn" id="pp-act-def" title="Replace '${esc(scopeLbl)}' with this preset">⇄ Into "${esc(scopeLbl)}"</button>
      </span>
    </div>
    <div class="pp-desc">${esc(e.what)}${e.technique ? `<code>${esc(e.technique)}</code>` : ''}</div>
  `;
  box.querySelector('#pp-act-open').onclick = () => { closePresetModal(); loadPresetById(e.id); };
  box.querySelector('#pp-act-add').onclick = (ev) => insertPresetById(e.id, { keepOpen: ev.shiftKey });
  box.querySelector('#pp-act-def').onclick = () => replaceScopeWithPresetById(e.id);
}

function renderPresetList() {
  const entries = getPresets();
  const q = $('preset-search').value.trim().toLowerCase();
  const spec = CAT_SPECS.find(([k]) => k === activeCategory) ?? CAT_SPECS[0];
  const filterFn = q ? () => true : spec[3];

  const list = entries.filter((e) => {
    if (!filterFn(e)) return false;
    if (!q) return true;
    return (
      (e.title ?? '').toLowerCase().includes(q)
      || (e.noita ?? []).some((n) => n.toLowerCase().includes(q))
      || (e.technique ?? '').toLowerCase().includes(q)
      || (e.group ?? '').toLowerCase().includes(q)
      || (e.domain ?? '').toLowerCase().includes(q)
      || (e.lexicon ?? '').toLowerCase().includes(q)
      || (e.what ?? '').toLowerCase().includes(q)
    );
  });

  $('preset-match-count').textContent = `${list.length} / ${entries.length}`;
  const byId = new Map(list.map((e) => [e.id, e]));
  const modeCls = modalAction === 'append' ? 'mode-append' : modalAction === 'replace-def' ? 'mode-def' : '';

  $('preset-list').innerHTML = list.map((e) => {
    const [bCls, bTxt] = BADGE_MAP[e.kind]
      ?? (e.domain === 'social' || e.domain === 'occult' ? ['d0', '0D'] : ['', (e.group || e.kind || '').slice(0, 5)]);
    const statTxt = e.stats
      ? (e.stats.instances > 0 ? `${e.stats.instances}i` : `${e.stats.nodes}n`)
      : '';
    return `
      <div class="preset-row ${modeCls} ${e.id === currentPresetId ? 'current' : ''}" role="button" tabindex="0" data-pid="${esc(e.id)}">
        <span class="rn">${e.featured ? '<span class="star">★</span>' : ''}${esc(e.title)}</span>
        <span class="rm">${lexPillHtml(e.lexicon)}${statTxt ? `<span class="rs">${esc(statTxt)}</span>` : ''}<span class="pk ${bCls}">${esc(bTxt)}</span><button class="row-add" type="button" data-qadd="${esc(e.id)}" title="Insert into current Graph (Shift+Click to keep picker open)">+</button></span>
      </div>
    `;
  }).join('') || '<div style="color:var(--muted);padding:12px">No matching presets.</div>';

  for (const row of $('preset-list').querySelectorAll('.preset-row')) {
    const item = byId.get(row.dataset.pid);
    row.onmouseenter = () => renderPresetPreview(item);
    row.onfocus = () => renderPresetPreview(item);
    const activate = (ev) => {
      if (modalAction === 'append') {
        insertPresetById(row.dataset.pid, { keepOpen: ev.shiftKey });
      } else if (modalAction === 'replace-def') {
        replaceScopeWithPresetById(row.dataset.pid);
      } else {
        closePresetModal();
        loadPresetById(row.dataset.pid);
      }
    };
    row.onclick = (ev) => {
      if (ev.target.closest('.row-add')) return;
      activate(ev);
    };
    row.onkeydown = (ev) => {
      if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); activate(ev); }
    };
    const qAdd = row.querySelector('.row-add');
    if (qAdd) {
      qAdd.onclick = (ev) => {
        ev.stopPropagation();
        insertPresetById(qAdd.dataset.qadd, { keepOpen: ev.shiftKey });
      };
    }
  }
}

function bindStudioControls() {
  // Top bar
  $('budget-slider').oninput = () => {
    userCustomizedBudget = true;
    budget = Number($('budget-slider').value);
    $('budget-val').textContent = String(budget);
  };
  $('btn-pause').onclick = () => sendControl({ action: 'pause', value: !latestFrame?.paused });
  $('btn-step').onclick = () => sendControl({ action: 'step' });
  $('speed-select').onchange = () => sendControl({ action: 'speed', value: Number($('speed-select').value) });
  $('btn-reset').onclick = () => {
    resetMoveInput(true);
    activeActorId = null;
    activeAimPreset = null;
    graphNodeOffsets.clear();
    sendControl({ action: 'reset' });
  };
  $('btn-cast').onclick = () => liveCast(currentCastExtra());

  // World bottom subtabs
  for (const b of document.querySelectorAll('.subtab')) {
    b.onclick = () => {
      const target = b.dataset.subtab;
      for (const x of document.querySelectorAll('.subtab')) x.classList.toggle('active', x === b);
      for (const name of ['metrics', 'plan', 'events']) {
        $(`subtab-${name}`).style.display = name === target ? '' : 'none';
      }
    };
  }

  // Blueprint toolbar utilities
  $('btn-undo').onclick = () => editor.undo();
  $('btn-autolayout').onclick = () => editor.autoLayout(false);
  $('btn-fit').onclick = () => editor.fitView();
  $('btn-canonicalize').onclick = async () => {
    if (!currentGraph) return;
    editor.pushUndo();
    const { graph, removedSubgraphs } = canonicalizeGraphDoc(currentGraph);
    currentGraph = graph;
    editor.setGraph(currentGraph, { resetLayout: true, scopePath: editor.scopePath });
    syncModalActionUI();
    await runInspect();
    const countSubs = (sc) => Object.values(sc?.subgraphs ?? {}).reduce((s, c) => s + 1 + countSubs(c), 0);
    const subCount = countSubs(graph);
    const instCount = graph.instances?.length ?? 0;
    const nodeCount = graph.nodes?.length ?? 0;
    notify(`Canonicalized: ${nodeCount} root node(s), ${subCount} subgraph(s), ${instCount} root inst${removedSubgraphs ? ` (−${removedSubgraphs} dup/unused)` : ''}`);
  };

  // Raw `ogmr-graph/1.0.0` JSON Drawer
  $('btn-json').onclick = () => {
    $('json-text').value = JSON.stringify(toSchemaCleanGraph(currentGraph), null, 2);
    $('json-error').textContent = '';
    $('json-drawer').classList.add('open');
  };
  $('btn-json-close').onclick = () => $('json-drawer').classList.remove('open');
  $('btn-json-copy').onclick = () => {
    navigator.clipboard?.writeText($('json-text').value);
    notify('Copied ogmr-graph/1.0.0 JSON to clipboard!');
  };
  $('btn-json-apply').onclick = async () => {
    if (inspectTimer) {
      clearTimeout(inspectTimer);
      inspectTimer = null;
    }
    const rawText = $('json-text').value;
    const seq = ++inspectSeq;
    try {
      // Validate the RAW JSON text directly on the native OGMR runtime BEFORE any JS JSON.parse
      // or editor normalization so duplicate keys, numeric overflow (1e400), and syntax
      // errors are rejected verbatim.
      const info = await postJson('/api/graph/inspect', { world: currentWorld, graph: rawText });
      if (seq !== inspectSeq) return;
      if (info && info.valid === undefined && typeof info.ok === 'boolean') {
        info.valid = info.ok;
      }
      if (!info || !info.valid) {
        const errParts = [];
        if (info?.jsonError) errParts.push(formatJsonError(info.jsonError));
        if (info?.validationError) errParts.push(formatValidationError(info.validationError));
        if (errParts.length === 0 && info?.errors?.length) errParts.push(info.errors.join('; '));
        const errTxt = errParts.join(' · ') || 'Graph failed native/schema validation.';
        $('json-error').textContent = `Rejected invalid JSON: ${errTxt}`;
        notify(`Apply rejected: ${errTxt}`);
        return;
      }
      const parsed = JSON.parse(rawText);
      if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) {
        $('json-error').textContent = 'Rejected invalid JSON: root must be an ogmr-graph/1.0.0 object.';
        notify('Apply rejected: root JSON value must be an object');
        return;
      }
      if (inspectTimer) {
        clearTimeout(inspectTimer);
        inspectTimer = null;
      }
      const clean = toSchemaCleanGraph(parsed);
      syncActiveLexicon(clean.lexicon);
      editor.pushUndo();
      currentGraph = clean;
      editor.setGraph(currentGraph, { resetLayout: true, scopePath: [] });
      syncModalActionUI();
      editor.setInspection(info);
      renderGraphDiagnostics(info);
      $('json-error').textContent = '';
      $('json-drawer').classList.remove('open');
      notify('Applied ogmr-graph/1.0.0 JSON to Blueprint!');
    } catch (e) {
      if (seq !== inspectSeq) return;
      $('json-error').textContent = String(e);
    }
  };

  // Preset Modal & Stepper
  $('btn-prev-preset').onclick = () => stepPreset(-1);
  $('btn-next-preset').onclick = () => stepPreset(1);
  $('btn-presets').onclick = () => openPresetModal({ mode: 'replace' });
  for (const b of $('modal-mode-switch').querySelectorAll('.mm-btn')) {
    b.onclick = () => {
      modalAction = b.dataset.mm;
      syncModalActionUI();
      renderPresetList();
    };
  }
  $('btn-modal-close').onclick = closePresetModal;
  $('preset-modal').onclick = (ev) => { if (ev.target === $('preset-modal')) closePresetModal(); };
  window.addEventListener('keydown', (ev) => {
    if (ev.key === 'Escape' && $('preset-modal').classList.contains('open')) closePresetModal();
  });
  $('preset-search').oninput = renderPresetList;
  $('btn-toggle-cards').onclick = () => {
    const p = $('card-palette');
    const open = p.style.display === 'none';
    p.style.display = open ? 'flex' : 'none';
    $('btn-toggle-cards').textContent = open ? 'Deck Cards ▴' : 'Deck Cards ▾';
  };
  $('btn-clear-wand').onclick = () => { $('wand-input').value = ''; };
  $('btn-append-wand').onclick = () => compileCardsToBlueprint($('wand-input').value, { append: true });
  $('btn-compile-wand').onclick = () => compileCardsToBlueprint($('wand-input').value, { append: false });
  $('wand-input').onkeydown = (ev) => {
    if (ev.key === 'Enter') compileCardsToBlueprint($('wand-input').value, { append: modalAction === 'append' });
  };

  // Inspector collapse toggle + auto-collapse on narrow viewports
  const syncInspBtn = () => {
    const collapsed = $('bp-inspector').classList.contains('collapsed');
    $('btn-toggle-insp').textContent = collapsed ? '◂ Insp' : 'Insp ▸';
  };
  let userToggledInsp = false;
  $('btn-toggle-insp').onclick = () => {
    userToggledInsp = true;
    $('bp-inspector').classList.toggle('collapsed');
    syncInspBtn();
    requestAnimationFrame(() => editor.renderWires());
  };
  const applyResponsiveInspector = () => {
    if (userToggledInsp) return;
    $('bp-inspector').classList.toggle('collapsed', window.innerWidth < 960);
    syncInspBtn();
  };
  applyResponsiveInspector();
  window.addEventListener('resize', applyResponsiveInspector);

  const loadBlank = async (kind, title) => {
    closePresetModal();
    const tpl = BLANK_TEMPLATES[kind];
    const targetLex = tpl.lexicon;
    const neededWorld = preferredWorldForLexicon(targetLex, kind);
    if (neededWorld && neededWorld !== currentWorld) {
      await switchLiveWorld(neededWorld, { autoLoadPreset: false, silent: true });
    }
    syncActiveLexicon(targetLex);
    currentPresetId = null;
    currentPresetTitle = title;
    $('preset-name').textContent = title;
    currentGraph = toSchemaCleanGraph(tpl);
    editor.setGraph(currentGraph, { resetLayout: true, scopePath: [] });
    syncModalActionUI();
    await runInspect();
  };
  $('btn-blank-phys').onclick = () => loadBlank('physical', 'Physical Bolt Starter');
  $('btn-blank-social').onclick = () => loadBlank('social', 'Social 0D Relay Starter');
  $('btn-blank-occult').onclick = () => loadBlank('occult', 'Occult 0D Rite Starter');

  // Resizable splitter between Live Game World and Blueprint Editor
  const splitter = $('splitter');
  const pane = $('world-pane');
  let resizing = false;
  splitter.addEventListener('mousedown', () => { resizing = true; splitter.classList.add('dragging'); });
  window.addEventListener('mousemove', (ev) => {
    if (!resizing) return;
    const pct = Math.max(28, Math.min(68, (ev.clientX / window.innerWidth) * 100));
    pane.style.width = `${pct}%`;
  });
  window.addEventListener('mouseup', () => {
    if (resizing) { resizing = false; splitter.classList.remove('dragging'); }
  });
  window.addEventListener('pagehide', () => {
    if (evtSource) { evtSource.close(); evtSource = null; }
    if (sessionId) fetch(`/api/session/${sessionId}`, { method: 'DELETE', keepalive: true }).catch(() => {});
  });
}

// ---- Boot ----
async function init() {
  [catalogue, lexiconRegistry] = await Promise.all([
    fetch('/api/catalogue').then((r) => r.json()),
    fetch('/api/lexicons').then((r) => r.json()),
  ]);
  const initialLex = getWorldLexiconId(currentWorld);
  activeLexiconId = initialLex;
  editor.setLexiconRegistry(lexiconRegistry, initialLex);

  const presets = getPresets();
  $('preset-count').textContent = `(${presets.length})`;
  buildWorldTabs();
  bindStudioControls();

  await startSession(currentWorld);
  const requestedId = params.get('id');
  const defaultId = getDefaultPresetIdForWorld(currentWorld);
  const preferredId = requestedId || defaultId;
  const exists = presets.some((e) => e.id === preferredId);
  const initialId = exists ? preferredId : (defaultId ?? presets[0]?.id);
  if (initialId) {
    await loadPresetById(initialId, { skipWorldAutoSwitch: !requestedId });
  }
  requestAnimationFrame(renderWorldCanvas);
}

init();
