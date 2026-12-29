/**
 * OGMR v1.0.0 Interactive Sandbox & Blueprint Studio Controller (`viz/public/app.js`).
 *
 * Connects:
 * - Left pane: Stateful live world simulation across all 8 worlds (6 spatial 2D/3D +
 *   2 native 0D graph worlds) via SSE stream + 60 fps canvas render loop, WASD movement,
 *   mouse aim, Left-Click cast, Shift+Click spawn, 0D node hover/cast, world actions,
 *   Open-System Conservation Ledger, and `ogmr.dll` Graph Diagnostics.
 * - Right pane: Native OGMR v1.0.0 unified recursive Blueprint Editor (`blueprint.js`)
 *   editing direct root graphs, mixed glue-node + instance graphs, and arbitrarily nested
 *   inline `subgraphs` in canonical `ogmr-graph/1.0.0` live.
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

let catalogue = null;
let lexiconDoc = null;
let sessionId = null;
let evtSource = null;
let latestFrame = null;
let currentWorld = params.get('world') || 'rpg';
let currentPresetId = null;
let currentPresetTitle = 'spark-bolt';
let activeCategory = 'noita:featured';
let modalAction = 'replace'; // 'replace' | 'append' | 'replace-def'
let modalInsertPos = null;
let currentGraph = null;
let budget = 300;
let inspectTimer = null;
let inspectSeq = 0;

// Live canvas interaction state
let panelRects = []; // [{ panel, g, idx }]
let mouseWorld = null; // { panelIdx, u, v }
let hoverActorId = null;
const keysHeld = new Set();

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

function resolveMeasureName(idOrName) {
  if (idOrName === null || idOrName === undefined || idOrName === 0 || idOrName === '') return '';
  if (typeof idOrName === 'string') return idOrName;
  const found = (lexiconDoc?.measures ?? []).find((m) => m.id === idOrName);
  return found?.name ?? `#${idOrName}`;
}

function resolveConceptName(idOrName) {
  if (idOrName === null || idOrName === undefined || idOrName === 0 || idOrName === '') return '';
  if (typeof idOrName === 'string') return idOrName;
  const found = (lexiconDoc?.concepts ?? []).find((c) => c.id === idOrName);
  return found?.name ?? `#${idOrName}`;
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
  onOpenPresetPicker: (opts) => openPresetModal(opts),
  onChange: (graph) => {
    currentGraph = graph;
    scheduleInspect();
  },
});

// ---- Blank Canonical OGMR v1.0.0 Starter Templates ----
const BLANK_TEMPLATES = {
  // 1. Clean pure direct root graph (`nodes` + `channels`, zero wrapper subgraphs/instances)
  physical: {
    format: 'ogmr-graph/1.0.0',
    id: 'starter:direct-bolt',
    lexicon: 'ogmr.sandbox.v1',
    nodes: [
      { name: 'in', measure: 'mana', concept: null, threshold: 0, leak: 0 },
      {
        name: 'bolt',
        measure: 'heat',
        concept: 'projectile',
        threshold: 0,
        leak: 0,
        params: {
          speed: 22, upkeepRate: 6, duration: 1.6, gravity: 0.15,
          radius: 0.12, pierce: 0, bounce: 0, homing: 0,
          yaw: 0, pitch: 0, pathMode: 0, count: 1, spread: 0,
        },
      },
      {
        name: 'blast_heat',
        measure: 'heat',
        concept: 'emit',
        threshold: 0,
        leak: 0,
        params: {
          radius: 2.4, shape: 0, upkeepRate: 0, falloff: 1,
          sign: 1, length: 0, growth: 0, dirMode: 0,
        },
      },
      {
        name: 'blast_kin',
        measure: 'kinetic',
        concept: 'emit',
        threshold: 0,
        leak: 0,
        params: {
          radius: 2.4, shape: 0, upkeepRate: 0, falloff: 1,
          sign: 1, length: 0, growth: 0, dirMode: 0,
        },
      },
    ],
    channels: [
      { from: 'in', to: 'bolt', exit: 'none', weight: 1, bandwidth: null },
      { from: 'bolt', to: 'blast_heat', exit: 'rest', weight: 0.625, bandwidth: null },
      { from: 'bolt', to: 'blast_kin', exit: 'rest', weight: 0.375, bandwidth: null },
    ],
  },
  // 2. Mixed direct glue `nodes` + inline `subgraphs`/`instances` + symmetric endpoints
  social: {
    format: 'ogmr-graph/1.0.0',
    id: 'starter:mixed-social',
    lexicon: 'ogmr.sandbox.v1',
    subgraphs: {
      rumor_relay: {
        id: 'rumor_relay',
        nodes: [
          { name: 'entry', measure: 'rumor', concept: null, threshold: 0, leak: 0 },
          {
            name: 'spread',
            measure: 'rumor',
            concept: 'thread',
            threshold: 0,
            leak: 0,
            params: {
              hops: 4, hopDelay: 0.4, minWeight: 0.25,
              stealth: 0, bias: 0, echo: 0.25, scopeMode: 1,
            },
          },
          {
            name: 'emit_rumor',
            measure: 'rumor',
            concept: 'emit',
            threshold: 0,
            leak: 0,
            params: {
              radius: 1.5, shape: 5, upkeepRate: 0, falloff: 1,
              sign: 1, length: 0, growth: 0, dirMode: 0,
            },
          },
        ],
        channels: [
          { from: 'entry', to: 'spread', exit: 'none', weight: 1, bandwidth: null },
          { from: 'spread', to: 'emit_rumor', exit: 'match', weight: 1, bandwidth: null },
        ],
      },
    },
    nodes: [
      { name: 'in', measure: 'attention', concept: null, threshold: 0, leak: 0 },
      {
        name: 'fear_spike',
        measure: 'fear',
        concept: 'emit',
        threshold: 0,
        leak: 0,
        params: {
          radius: 1.5, shape: 5, upkeepRate: 0, falloff: 1,
          sign: 1, length: 0, growth: 0, dirMode: 0,
        },
      },
    ],
    instances: [{ graph: 'rumor_relay', name: 'wave' }],
    channels: [
      { from: 'in', to: { instance: 'wave', node: 'entry' }, exit: 'none', weight: 1, bandwidth: null },
      { from: { instance: 'wave', node: 'spread' }, to: 'fear_spike', exit: 'rest', weight: 1, bandwidth: null },
    ],
  },
  // 3. Modular multi-instance composed graph (`subgraphs` + `instances` + `{ instance, node }` channels)
  occult: {
    format: 'ogmr-graph/1.0.0',
    id: 'starter:modular-occult',
    lexicon: 'ogmr.sandbox.v1',
    subgraphs: {
      rite_carrier: {
        id: 'rite_carrier',
        nodes: [
          { name: 'in', measure: 'spirit', concept: null, threshold: 0, leak: 0 },
          {
            name: 'rite',
            measure: 'corruption',
            concept: 'thread',
            threshold: 0,
            leak: 0,
            params: {
              hops: 4, hopDelay: 0.4, minWeight: 0.2,
              stealth: 0.5, bias: 0, echo: 0, scopeMode: 3,
            },
          },
        ],
        channels: [
          { from: 'in', to: 'rite', exit: 'none', weight: 1, bandwidth: null },
        ],
      },
      hex_burst: {
        id: 'hex_burst',
        nodes: [
          { name: 'in', measure: 'corruption', concept: null, threshold: 0, leak: 0 },
          {
            name: 'hex_corr',
            measure: 'corruption',
            concept: 'emit',
            threshold: 0,
            leak: 0,
            params: {
              radius: 1.5, shape: 5, upkeepRate: 0, falloff: 1,
              sign: 1, length: 0, growth: 0, dirMode: 0,
            },
          },
          {
            name: 'hex_omen',
            measure: 'omen',
            concept: 'emit',
            threshold: 0,
            leak: 0,
            params: {
              radius: 1.5, shape: 5, upkeepRate: 0, falloff: 1,
              sign: 1, length: 0, growth: 0, dirMode: 0,
            },
          },
        ],
        channels: [
          { from: 'in', to: 'hex_corr', exit: 'none', weight: 0.625, bandwidth: null },
          { from: 'in', to: 'hex_omen', exit: 'none', weight: 0.375, bandwidth: null },
        ],
      },
    },
    instances: [
      { graph: 'rite_carrier', name: 'carrier' },
      { graph: 'hex_burst', name: 'payload' },
    ],
    channels: [
      {
        from: { instance: 'carrier', node: 'rite' },
        to: { instance: 'payload', node: 'in' },
        exit: 'match',
        weight: 0.5,
        bandwidth: null,
      },
      {
        from: { instance: 'carrier', node: 'rite' },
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

async function liveCast(extra = {}) {
  if (!sessionId || !currentGraph) return;
  const r = await postJson(`/api/session/${sessionId}/cast`, {
    graph: toSchemaCleanGraph(currentGraph),
    budget,
    ...extra,
  });
  if (!r.ok) {
    const detail = r.validationError ? formatValidationError(r.validationError) : (r.error || 'invalid graph');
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

async function loadPresetById(id) {
  const data = await fetchPresetGraph(id);
  if (!data?.graph) return;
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
  if (!catalogue?.entries?.length) return;
  const list = catalogue.entries;
  const i = list.findIndex((e) => e.id === currentPresetId);
  const next = list[((i < 0 ? 0 : i) + delta + list.length) % list.length];
  if (next) loadPresetById(next.id);
}

async function compileCardsToBlueprint(cardsStr, { append = false } = {}) {
  const cleaned = cardsStr.trim();
  if (!cleaned) return;
  const res = await fetch(`/api/graph/preset?cards=${encodeURIComponent(cleaned)}`);
  if (!res.ok) return notify('Could not compile wand cards');
  const data = await res.json();
  if (!data?.graph) return notify('Wand compiler returned empty graph');
  if (append && currentGraph) {
    editor.insertPresetIntoGraph(data.graph, { title: `wand: ${cleaned}`, atPos: modalInsertPos });
    modalInsertPos = null;
    syncModalActionUI();
    closePresetModal();
    await runInspect();
    return;
  }
  currentPresetId = null;
  currentPresetTitle = `wand: ${cleaned}`;
  $('preset-name').textContent = currentPresetTitle.slice(0, 26);
  currentGraph = toSchemaCleanGraph(data.graph);
  editor.setGraph(currentGraph, { resetLayout: true, scopePath: [] });
  syncModalActionUI();
  closePresetModal();
  await runInspect();
  notify('Compiled Noita wand cards into OGMR v1.0.0 Graph!');
}

// ---- World UI, Conservation Ledger & Diagnostics ----
function buildWorldTabs() {
  const labels = {
    rpg: 'RPG 2D', rigid2d: 'Rigid 2D', sand: 'Sand 2D',
    kinematic3d: 'Kin 3D', rapier3d: 'Rapier 3D', voxel3d: 'Voxel 3D',
    social: 'Social 0D', occult: 'Occult 0D',
  };
  $('world-tabs').innerHTML = (catalogue.worldMeta ?? []).map((w) => {
    const desc = w.desc ?? w.description ?? w.name ?? w.id;
    return `<button class="world-tab ${w.domain === 'graph-0d' ? 'is0d' : ''} ${w.id === currentWorld ? 'active' : ''}" data-world="${esc(w.id)}" title="${esc(desc)}">${esc(labels[w.id] ?? w.name ?? w.id)}</button>`;
  }).join('');
  for (const b of $('world-tabs').querySelectorAll('.world-tab')) {
    b.onclick = async () => {
      const w = b.dataset.world;
      if (w === currentWorld) return;
      currentWorld = w;
      for (const x of $('world-tabs').querySelectorAll('.world-tab')) {
        x.classList.toggle('active', x.dataset.world === w);
      }
      mouseWorld = null;
      hoverActorId = null;
      tooltipEl.style.display = 'none';
      await sendControl({ action: 'switch-world', world: w });
      await runInspect();
    };
  }
}

function syncWorldUI() {
  if (!latestFrame) return;
  const is0d = latestFrame.domain === 'graph-0d';
  $('hud-hint').textContent = is0d
    ? 'Click node to cast from it · Right-click node to select · Shift+Click to recruit/inscribe'
    : 'WASD move caster · Mouse aim · Left-Click live cast · Shift+Click spawn target';

  $('world-key').innerHTML = (latestFrame.key ?? [])
    .map(([col, lbl]) => `<span><i style="background:${esc(col)}"></i>${esc(lbl)}</span>`)
    .join('');

  const actions = latestFrame.actions ?? [];
  $('world-actions').innerHTML = '<span class="label">Actions:</span>'
    + actions.map((a) => `<button class="btn-sm" data-wact="${esc(a.id)}" title="${esc(a.description ?? '')}">${esc(a.label)}</button>`).join('')
    + '<button class="btn-sm btn-danger" id="btn-cancel-all" style="margin-left:auto" title="Cancel all active executions &amp; revoke fields">Cancel Active</button>';

  for (const b of $('world-actions').querySelectorAll('[data-wact]')) {
    b.onclick = () => sendControl({ action: 'world-action', id: b.dataset.wact });
  }
  $('world-actions').querySelector('#btn-cancel-all').onclick = () => sendControl({ action: 'cancel-all' });

  $('btn-pause').textContent = latestFrame.paused ? '▶ Play' : '⏸ Pause';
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
  const diagCls = diagnostics === 0 ? 'cl-ok' : 'cl-warn';

  const measureChips = Object.entries(inflowMap)
    .filter(([, v]) => v > 0.05)
    .sort((a, b) => b[1] - a[1])
    .slice(0, 4)
    .map(([m, v]) => `<span class="cl-item"><i style="display:inline-block;width:7px;height:7px;border-radius:50%;background:${conceptColor(m)}"></i>${esc(m)} <b>${v.toFixed(1)}</b></span>`)
    .join('');

  $('conservation-ledger').innerHTML = `
    <span class="cl-item">Inflow <b>${inflowTotal.toFixed(1)}</b></span>
    <span class="cl-item">Absorbed <b>${absorbedTotal.toFixed(1)}</b></span>
    <span class="cl-item">Unhandled <b>${unhandledTotal.toFixed(1)}</b></span>
    ${cancelledTotal > 0.05 ? `<span class="cl-item"${cancelledFullTip ? ` title="${esc(`Cancelled: ${cancelledFullTip}`)}"` : ''}>Cancelled <b>${cancelledTotal.toFixed(1)}</b>${cancelledBreakdown}</span>` : ''}
    <span class="cl-item">Held <b>${heldTotal.toFixed(1)}</b></span>
    <span class="cl-item ${diagCls}">Diagnostics <b>${diagnostics}</b></span>
    ${measureChips}
  `;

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
  const dissTotal = sumValues(st.dissipated);
  if (dissTotal > 0.05) segs.push({ label: 'dissipated', val: dissTotal, col: '#475569' });

  const sum = segs.reduce((a, s) => a + s.val, 0);
  $('flux-bar').innerHTML = sum > 0
    ? segs.map((s) => `<div style="width:${(100 * s.val) / sum}%;background:${s.col}" title="${esc(s.label)}: ${s.val.toFixed(1)}"></div>`).join('')
    : '';
  $('flux-legend').innerHTML = sum > 0
    ? segs.map((s) => `<span><i style="background:${s.col}"></i>${esc(s.label)} <b>${s.val.toFixed(1)}</b></span>`).join('')
    : '<span style="color:var(--muted)">Cast a Graph (Click canvas or press Space) to observe live open-system conservation.</span>';

  // World Metrics Grid with baseline deltas
  const base = f.baselineMetrics ?? {};
  $('metrics-grid').innerHTML = Object.entries(f.metrics ?? {}).map(([k, v]) => {
    const b = base[k] ?? v;
    const d = v - b;
    const dStr = Math.abs(d) > 0.05
      ? `<span class="md ${d > 0 ? 'pos' : 'neg'}">${d > 0 ? '+' : ''}${d.toFixed(1)}</span>`
      : '';
    return `<div class="metric-box"><div class="mk">${esc(k)}</div><div class="mv">${Number.isInteger(v) ? v : v.toFixed(1)}${dStr}</div></div>`;
  }).join('');

  // Live Events Log
  $('event-list').innerHTML = [...(f.events ?? [])].reverse().map((e) =>
    `<div class="event-line"><span class="et">${(e.t ?? 0).toFixed(2)}s</span><span class="ek">${esc(e.type)}</span><span>${e.instance !== undefined ? `I${esc(e.instance)}${e.node !== undefined ? `:#${esc(e.node)}` : ''} ` : ''}${esc(e.detail)}</span></div>`,
  ).join('') || '<div style="color:var(--muted)">No events yet. Cast a Graph!</div>';
}

function renderGraphDiagnostics(info) {
  const rows = [];
  if (!info) {
    $('plan-list').innerHTML = '<div style="color:var(--muted)">Waiting for ogmr.dll inspection…</div>';
    return;
  }

  const entries = info.entries ?? [];
  const routes = info.routes ?? [];

  if (info.valid) {
    const reuseNote = entries.length === 0 ? ' (reusable subgraph)' : '';
    rows.push(
      `<div class="plan-row"><span class="badge ok">valid</span><span>ogmr.dll verified · <b>${entries.length}</b> AUTO IN${reuseNote} · <b>${routes.length}</b> APSP route(s)</span></div>`,
    );
  } else {
    rows.push('<div class="plan-row"><span class="badge dissipate">invalid</span><span>Graph failed ogmr.dll validation</span></div>');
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
    const entryIdx = e.index ?? e.entryIndex ?? 0;
    const mName = resolveMeasureName(e.measure);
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

  // World adapter grounding notes
  for (const [key, ws] of Object.entries(info.worldSupport ?? {})) {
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
    const g = geom(p, pad, py, W - pad * 2, eachH);
    panelRects.push({ panel: p, g, idx });
    ctx.save();
    ctx.beginPath();
    ctx.rect(g.x, g.y, g.w, g.h);
    ctx.clip();
    ctx.fillStyle = '#0f1520';
    ctx.fillRect(g.x, g.y, g.w, g.h);
    drawWorld(ctx, g, p, latestFrame.draw ?? [], {
      detail: true,
      castActorId: latestFrame.caster?.actorId,
      hoverActorId,
      now,
    });
    drawLiveOverlays(ctx, g, p, latestFrame, {
      mouseWorld: mouseWorld && mouseWorld.panelIdx === idx ? [mouseWorld.u, mouseWorld.v] : null,
      now,
    });
    ctx.restore();
    drawFrame(ctx, g, p);
  });
}

function hitTestCanvas(clientX, clientY) {
  const rect = canvas.getBoundingClientRect();
  const cx = clientX - rect.left;
  const cy = clientY - rect.top;
  for (const pr of panelRects) {
    if (cx >= pr.g.x && cx <= pr.g.x + pr.g.w && cy >= pr.g.y && cy <= pr.g.y + pr.g.h) {
      const [u, v] = pr.g.unpx(cx, cy);
      let node = null;
      if (pr.panel.isGraph && latestFrame) {
        const gd = (latestFrame.draw ?? []).find((d) => d.k === 'graph0d');
        if (gd) {
          let bestD = 32;
          for (const n of gd.nodes) {
            const [nx, ny] = pr.g.px([n.x, n.y, 0]);
            const dist = Math.hypot(cx - nx, cy - ny);
            if (dist < bestD) { bestD = dist; node = n; }
          }
        }
      }
      return { panelIdx: pr.idx, u, v, cx, cy, isGraph: !!pr.panel.isGraph, node };
    }
  }
  return null;
}

let lastAimSent = 0;
canvas.addEventListener('mousemove', (ev) => {
  const hit = hitTestCanvas(ev.clientX, ev.clientY);
  if (!hit) {
    mouseWorld = null;
    hoverActorId = null;
    tooltipEl.style.display = 'none';
    return;
  }
  if (hit.isGraph) {
    mouseWorld = null;
    hoverActorId = hit.node?.id ?? null;
    if (hit.node) {
      tooltipEl.style.display = 'block';
      tooltipEl.style.left = `${Math.min(canvas.clientWidth - 165, hit.cx + 14)}px`;
      tooltipEl.style.top = `${Math.max(8, hit.cy - 20)}px`;
      tooltipEl.innerHTML = `
        <div style="font-weight:700;color:${esc(hit.node.color)}">${esc(hit.node.name)}</div>
        <div style="font-size:10px;color:var(--muted);margin-bottom:4px">${esc(hit.node.role)} · ${esc(hit.node.group)}</div>
        ${(hit.node.bars ?? []).map((b) => `<div style="display:flex;justify-content:space-between;gap:8px"><span>${esc(b.label)}</span><b style="color:${esc(b.color)}">${b.value.toFixed(1)}</b></div>`).join('')}
        ${(hit.node.halos ?? []).map((h) => `<div style="font-size:10px;color:${esc(h.color)};margin-top:2px">● ${esc(h.label)}</div>`).join('')}
      `;
    } else {
      tooltipEl.style.display = 'none';
    }
  } else {
    hoverActorId = null;
    tooltipEl.style.display = 'none';
    mouseWorld = { panelIdx: hit.panelIdx, u: hit.u, v: hit.v };
    const now = performance.now();
    if (now - lastAimSent > 70) {
      lastAimSent = now;
      sendControl({ action: 'aim', u: hit.u, v: hit.v, panel: hit.panelIdx });
    }
  }
});

canvas.addEventListener('mouseleave', () => {
  mouseWorld = null;
  hoverActorId = null;
  tooltipEl.style.display = 'none';
});

canvas.addEventListener('mousedown', (ev) => {
  const hit = hitTestCanvas(ev.clientX, ev.clientY);
  if (!hit) return;
  if (ev.button === 2) {
    if (hit.isGraph && hit.node) {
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
  if (hit.isGraph) {
    if (hit.node) liveCast({ actorId: hit.node.id });
    else liveCast();
  } else {
    liveCast({ aimPos: [hit.u, hit.v], panelIdx: hit.panelIdx });
  }
});
canvas.addEventListener('contextmenu', (ev) => ev.preventDefault());

// Continuous WASD / Arrow movement loop + Studio keyboard shortcuts
window.addEventListener('keydown', (ev) => {
  if (ev.target.matches('input, select, textarea')) return;
  const k = ev.key.toLowerCase();
  if (['w', 'a', 's', 'd', 'arrowup', 'arrowdown', 'arrowleft', 'arrowright'].includes(k)) {
    keysHeld.add(k);
  } else if (ev.code === 'Space') {
    ev.preventDefault();
    liveCast(mouseWorld ? { aimPos: [mouseWorld.u, mouseWorld.v], panelIdx: mouseWorld.panelIdx } : {});
  } else if (ev.key === '[') {
    stepPreset(-1);
  } else if (ev.key === ']') {
    stepPreset(1);
  }
});
window.addEventListener('keyup', (ev) => keysHeld.delete(ev.key.toLowerCase()));
setInterval(() => {
  if (!keysHeld.size || !latestFrame || latestFrame.domain === 'graph-0d') return;
  let du = 0;
  let dv = 0;
  const step = currentWorld === 'sand' ? 0.45 : 0.7;
  if (keysHeld.has('a') || keysHeld.has('arrowleft')) du -= step;
  if (keysHeld.has('d') || keysHeld.has('arrowright')) du += step;
  if (keysHeld.has('w') || keysHeld.has('arrowup')) dv += step;
  if (keysHeld.has('s') || keysHeld.has('arrowdown')) dv -= step;
  if (du || dv) sendControl({ action: 'move', du, dv, panel: 0 });
}, 65);

// ---- Studio Chrome & Preset Browser Modal ----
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
      hint.textContent = 'Click opens full Graph · click + to insert into active scope';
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
    $('noita-cov-badge').textContent = `Noita ${c.noita} · Gallery ${c.gallery} · Composed ${c.composed} · Wands ${c.wands} · ${c.cards} cards`;
  }
  syncModalActionUI();
  renderCatPills();
  renderPresetList();
  renderCardPalette();
  const cur = catalogue?.entries?.find((e) => e.id === currentPresetId);
  renderPresetPreview(cur ?? catalogue?.entries?.[0] ?? null);
  $('preset-search').focus();
}

function closePresetModal() {
  modalInsertPos = null;
  $('preset-modal').classList.remove('open');
}

const CAT_SPECS = [
  ['noita:featured', '★ Featured', true, (e) => e.kind.startsWith('noita:') && e.featured],
  ['noita:all', 'All Noita', true, (e) => e.kind.startsWith('noita:')],
  ['noita:god-wand', 'God-Wands', true, (e) => e.kind === 'noita:god-wand'],
  ['noita:projectile', 'Projectiles', true, (e) => e.kind === 'noita:projectile'],
  ['noita:static', 'Static', true, (e) => e.kind === 'noita:static'],
  ['noita:modifier', 'Modifiers', true, (e) => e.kind === 'noita:modifier'],
  ['noita:material', 'Materials', true, (e) => e.kind === 'noita:material'],
  ['noita:multicast', 'Multicasts', true, (e) => e.kind === 'noita:multicast'],
  ['noita:utility', 'Utilities', true, (e) => e.kind === 'noita:utility'],
  ['noita:passive', 'Passives', true, (e) => e.kind === 'noita:passive'],
  ['noita:other', 'Other/Greek', true, (e) => e.kind === 'noita:other'],
  ['all', 'All', false, () => true],
  ['gallery', 'Gallery', false, (e) => e.kind === 'gallery' || e.kind === 'use case'],
  ['social & occult (0D)', '0D Social/Occult', false, (e) => e.kind === 'social & occult (0D)' || e.domain === 'social' || e.domain === 'occult'],
  ['composed', 'Composed', false, (e) => e.kind === 'composed'],
  ['wand', 'Wands', false, (e) => e.kind === 'wand'],
  ['fixture', 'Fixtures', false, (e) => e.kind === 'fixture'],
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
  'social & occult (0D)': ['d0', '0D'],
  gallery: ['proj', 'GAL'],
  'use case': ['proj', 'GAL'],
  composed: ['multi', 'COMP'],
  wand: ['god', 'WAND'],
  fixture: ['stat', 'FIX'],
};

function renderCatPills() {
  const entries = catalogue?.entries ?? [];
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
    box.innerHTML = '<div class="pp-desc">Hover any preset to inspect its Noita mapping, OGMR v1.0.0 graph shape, and mechanics.</div>';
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
      <span class="pp-meta">${esc(typeLbl)} · ${esc(st)}</span>
      ${noitaList ? `<span class="pp-noita" style="margin-left:0">${esc(noitaList)}</span>` : ''}
      <span class="pp-actions">
        <button class="btn-sm" id="pp-act-open" title="Replace entire workspace with this Graph">Open</button>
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
  const entries = catalogue?.entries ?? [];
  const q = $('preset-search').value.trim().toLowerCase();
  const spec = CAT_SPECS.find(([k]) => k === activeCategory) ?? CAT_SPECS[0];
  const filterFn = q ? () => true : spec[3];

  const list = entries.filter((e) => {
    if (!filterFn(e)) return false;
    if (!q) return true;
    return (
      e.title.toLowerCase().includes(q)
      || (e.noita ?? []).some((n) => n.toLowerCase().includes(q))
      || (e.technique ?? '').toLowerCase().includes(q)
      || (e.group ?? '').toLowerCase().includes(q)
      || (e.domain ?? '').toLowerCase().includes(q)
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
        <span class="rm">${statTxt ? `<span class="rs">${esc(statTxt)}</span>` : ''}<span class="pk ${bCls}">${esc(bTxt)}</span><button class="row-add" type="button" data-qadd="${esc(e.id)}" title="Insert into current Graph (Shift+Click to keep picker open)">+</button></span>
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
    budget = Number($('budget-slider').value);
    $('budget-val').textContent = String(budget);
  };
  $('btn-pause').onclick = () => sendControl({ action: 'pause', value: !latestFrame?.paused });
  $('btn-step').onclick = () => sendControl({ action: 'step' });
  $('speed-select').onchange = () => sendControl({ action: 'speed', value: Number($('speed-select').value) });
  $('btn-reset').onclick = () => sendControl({ action: 'reset' });
  $('btn-cast').onclick = () => liveCast(mouseWorld ? { aimPos: [mouseWorld.u, mouseWorld.v], panelIdx: mouseWorld.panelIdx } : {});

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
      // Validate the RAW JSON text directly on native ogmr.dll BEFORE any JS JSON.parse
      // or editor normalization so duplicate keys, numeric overflow (1e400), and syntax
      // errors are rejected verbatim.
      const info = await postJson('/api/graph/inspect', { world: currentWorld, graph: rawText });
      if (seq !== inspectSeq) return;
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
    currentPresetId = null;
    currentPresetTitle = title;
    $('preset-name').textContent = title;
    currentGraph = toSchemaCleanGraph(BLANK_TEMPLATES[kind]);
    editor.setGraph(currentGraph, { resetLayout: true, scopePath: [] });
    syncModalActionUI();
    await runInspect();
  };
  $('btn-blank-phys').onclick = () => loadBlank('physical', 'Direct Physical Bolt');
  $('btn-blank-social').onclick = () => loadBlank('social', 'Mixed Glue + Subgraph 0D');
  $('btn-blank-occult').onclick = () => loadBlank('occult', 'Modular Multi-Subgraph 0D');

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
  [catalogue, lexiconDoc] = await Promise.all([
    fetch('/api/catalogue').then((r) => r.json()),
    fetch('/api/lexicons').then((r) => r.json()),
  ]);
  editor.setLexicon(lexiconDoc);
  $('preset-count').textContent = `(${(catalogue.entries ?? []).length})`;
  buildWorldTabs();
  bindStudioControls();

  await startSession(currentWorld);
  const preferredId = params.get('id')
    || (currentWorld === 'social' ? 'social-rumor-wave' : currentWorld === 'occult' ? 'occult-bloodline-hex' : 'noita:spark-bolt');
  const exists = (catalogue.entries ?? []).some((e) => e.id === preferredId);
  const initialId = exists ? preferredId : (catalogue.entries?.[0]?.id ?? preferredId);
  await loadPresetById(initialId);
  requestAnimationFrame(renderWorldCanvas);
}

init();
