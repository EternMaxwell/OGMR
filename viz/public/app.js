/**
 * OGMR 0.8 Interactive Game Sandbox & Blueprint Studio (`viz/public/app.js`).
 *
 * Connects:
 * - Left pane: Stateful 30 Hz live game world (SSE stream + 60 fps canvas loop, WASD move,
 *   mouse aim, Left-Click live cast, Shift+Click spawn, 0D node hover/click, world actions)
 * - Right pane: Blender/Unreal Blueprint Visual Node Editor (`blueprint.js`) editing both
 *   `Magic Graph` (instances/defs/links/join) and `Spell Flow DAG` (<= 1 driver + <= 4 leaves) live!
 */
import { BlueprintEditor } from './blueprint.js';
import {
  SURFACE, conceptColor, drawFrame, drawLiveOverlays, drawWorld, geom, shortName, signedName,
} from './render.js';

const $ = (id) => document.getElementById(id);
const params = new URLSearchParams(location.search);

let catalogue = null;
let lexSchema = null;
let sessionId = null;
let evtSource = null;
let latestFrame = null;
let currentWorld = params.get('world') || 'rpg';
let currentPresetId = null;
let currentPresetTitle = 'firebolt';
let activeCategory = 'noita:featured';
let modalAction = 'replace'; // 'replace' | 'append' | 'replace-def'
let modalInsertPos = null;
let currentMagic = null;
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
  toastTimer = setTimeout(() => { toastEl.style.opacity = '0'; }, 2400);
}

// ---- Blueprint Editor Instance ----
const editor = new BlueprintEditor({
  viewport: $('bp-viewport'),
  worldEl: $('bp-world'),
  wiresSvg: $('bp-wires'),
  nodesEl: $('bp-nodes'),
  inspectorEl: $('bp-inspector'),
  addbarEl: $('bp-addbar'),
  defPillsEl: $('def-pills'),
  lexSelectEl: $('def-lexicon'),
  ctxMenuEl: $('ctx-menu'),
  onNotify: notify,
  onModeChange: () => syncModeButtons(),
  onOpenPresetPicker: (opts) => openPresetModal(opts),
  onChange: (magic) => {
    currentMagic = magic;
    scheduleInspect();
  },
});

// ---- Blank Starter Templates ----
const BLANK_TEMPLATES = {
  physical: {
    format: 'ogmr/0.8',
    lexicon: 'ogmr.physical',
    defs: [{
      nodes: [
        { role: 'propagate', onset: 0, duration: 2.5, count: 1, perContact: 1, scope: { concept: 'ogmr.physical:ballistic', args: { speed: 18, yaw: 0, pitch: 0, spread: 0, fan: 0, bodyRadius: 0.14 } }, modifiers: [{ concept: 'ogmr.physical:gravity', weight: 0.02, value: -0.4 }] },
        { role: 'emit', onset: 0, duration: 0, scope: { concept: 'ogmr.physical:sphere', args: { radius: 2.4, falloff: 1 } }, channels: [{ concept: 'ogmr.physical:heat', weight: 0.6, value: 1 }, { concept: 'ogmr.physical:kinetic', weight: 0.4, value: 1 }], aspects: [] },
      ],
      entry: [1, 0],
      edges: [{ from: 0, event: 'end', to: 1, weight: 1 }],
    }],
    instances: [{ spell: 0, join: 'each', window: 1 }],
    entry: [1],
    links: [],
  },
  social: {
    format: 'ogmr/0.8',
    lexicon: 'ogmr.social',
    defs: [{
      nodes: [
        { role: 'propagate', onset: 0, duration: 6, count: 2, perContact: 0.45, scope: { concept: 'ogmr.social:rumor-spread', args: { hopDelay: 0.45, maxHops: 4, minTrust: 0.25 } }, modifiers: [{ concept: 'ogmr.social:viral', weight: 0.08, value: 0.5 }] },
        { role: 'emit', onset: 0, duration: 0, scope: { concept: 'ogmr.social:direct', args: {} }, channels: [{ concept: 'ogmr.social:rumor', weight: 0.7, value: 1 }, { concept: 'ogmr.social:fear', weight: 0.3, value: 1 }], aspects: [] },
      ],
      entry: [1, 0],
      edges: [{ from: 0, event: 'contact', to: 1, weight: 1 }],
    }],
    instances: [{ spell: 0, join: 'each', window: 1 }],
    entry: [1],
    links: [],
  },
  occult: {
    format: 'ogmr/0.8',
    lexicon: 'ogmr.occult',
    defs: [{
      nodes: [
        { role: 'propagate', onset: 0, duration: 6, count: 1, perContact: 0.5, scope: { concept: 'ogmr.occult:ritual-thread', args: { stepDelay: 0.4, maxSteps: 4, resonanceMin: 0.2 } }, modifiers: [{ concept: 'ogmr.occult:conceal', weight: 0.06, value: 0.5 }] },
        { role: 'emit', onset: 0, duration: 0, scope: { concept: 'ogmr.occult:bloodline', args: { generations: 2 } }, channels: [{ concept: 'ogmr.occult:corruption', weight: 0.6, value: 1 }, { concept: 'ogmr.occult:omen', weight: 0.4, value: 1 }], aspects: [] },
      ],
      entry: [1, 0],
      edges: [{ from: 0, event: 'contact', to: 1, weight: 1 }],
    }],
    instances: [{ spell: 0, join: 'each', window: 1 }],
    entry: [1],
    links: [],
  },
};

// ---- Session & API Helpers ----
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
  evtSource = new EventSource(`/api/session/${sessionId}/stream`);
  evtSource.onmessage = (ev) => {
    try {
      latestFrame = JSON.parse(ev.data);
      updateLiveHud();
      editor.updatePulses(latestFrame.pulses);
    } catch { /* ignore malformed */ }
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
  if (!sessionId || !currentMagic) return;
  const r = await postJson(`/api/session/${sessionId}/cast`, {
    magic: currentMagic,
    budget,
    ...extra,
  });
  if (!r.ok && r.error) notify(`Cast error: ${r.error}`);
  if (r.frame) {
    latestFrame = r.frame;
    updateLiveHud();
    editor.updatePulses(latestFrame.pulses);
  }
}

function scheduleInspect() {
  clearTimeout(inspectTimer);
  inspectTimer = setTimeout(runInspect, 90);
}

async function runInspect() {
  if (!currentMagic) return;
  const seq = ++inspectSeq;
  try {
    const info = await postJson('/api/magic/inspect', { world: currentWorld, magic: currentMagic });
    if (seq !== inspectSeq) return;
    editor.setPlan(info.plan);
    renderBindingPlan(info);
  } catch { /* ignore */ }
}

async function fetchPresetMagic(id) {
  const res = await fetch(`/api/magic/preset?id=${encodeURIComponent(id)}`);
  if (!res.ok) {
    notify(`Preset '${id}' not found`);
    return null;
  }
  return res.json();
}

async function loadPresetById(id) {
  const data = await fetchPresetMagic(id);
  if (!data) return;
  currentPresetId = data.id;
  currentPresetTitle = data.title;
  $('preset-name').textContent = data.title;
  currentMagic = data.magic;
  editor.setMagic(data.magic, { resetLayout: true });
  syncModeButtons();
  await runInspect();
}

async function insertPresetById(id, { atPos = null, keepOpen = false } = {}) {
  const data = await fetchPresetMagic(id);
  if (!data) return;
  if (!currentMagic) return loadPresetById(id);
  const ok = editor.insertPresetIntoMagic(data.magic, {
    title: data.title,
    atPos: atPos ?? modalInsertPos,
  });
  modalInsertPos = null;
  if (ok) {
    currentPresetTitle = `${currentPresetTitle.split(' + ')[0]} + ${data.title}`;
    $('preset-name').textContent = currentPresetTitle;
    syncModeButtons();
    await runInspect();
    if (!keepOpen) closePresetModal();
  }
}

async function replaceDefWithPresetById(id, { defIdx = 0 } = {}) {
  const data = await fetchPresetMagic(id);
  if (!data) return;
  if (!currentMagic) return loadPresetById(id);
  const ok = editor.replaceActiveDefWithPreset(data.magic, {
    title: data.title,
    defIdx,
  });
  if (ok) {
    syncModeButtons();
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
  const res = await fetch(`/api/magic/preset?cards=${encodeURIComponent(cleaned)}`);
  if (!res.ok) return notify('Could not compile cards');
  const data = await res.json();
  if (append && currentMagic) {
    editor.insertPresetIntoMagic(data.magic, { title: `wand: ${cleaned}`, atPos: modalInsertPos });
    modalInsertPos = null;
    syncModeButtons();
    closePresetModal();
    await runInspect();
    return;
  }
  currentPresetTitle = `wand: ${cleaned}`;
  $('preset-name').textContent = currentPresetTitle.slice(0, 26);
  currentMagic = data.magic;
  editor.setMagic(data.magic, { resetLayout: true });
  syncModeButtons();
  closePresetModal();
  await runInspect();
  notify('Compiled wand cards into Blueprint!');
}

// ---- World UI & HUD ----
function buildWorldTabs() {
  const icons = {
    rpg: 'RPG 2D', rigid2d: 'Rigid 2D', sand: 'Sand 2D',
    kinematic3d: 'Kin 3D', rapier3d: 'Rapier 3D', voxel3d: 'Voxel 3D',
    social: 'Social 0D', occult: 'Occult 0D',
  };
  $('world-tabs').innerHTML = catalogue.worldMeta.map((w) =>
    `<button class="world-tab ${w.domain === 'graph-0d' ? 'is0d' : ''} ${w.id === currentWorld ? 'active' : ''}" data-world="${w.id}" title="${w.description}">${icons[w.id] ?? w.id}</button>`,
  ).join('');
  for (const b of $('world-tabs').querySelectorAll('.world-tab')) {
    b.onclick = async () => {
      const w = b.dataset.world;
      if (w === currentWorld) return;
      currentWorld = w;
      for (const x of $('world-tabs').querySelectorAll('.world-tab')) x.classList.toggle('active', x.dataset.world === w);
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

  // Legend
  $('world-key').innerHTML = (latestFrame.key ?? [])
    .map(([col, lbl]) => `<span><i style="background:${col}"></i>${lbl}</span>`)
    .join('');

  // World Actions bar
  const actions = latestFrame.actions ?? [];
  $('world-actions').innerHTML = `<span class="label">Actions:</span>`
    + actions.map((a) => `<button class="btn-sm" data-wact="${a.id}" title="${a.description ?? ''}">${a.label}</button>`).join('')
    + `<button class="btn-sm btn-danger" id="btn-cancel-all" style="margin-left:auto" title="Cancel all active spells & revoke modifiers">Cancel Active</button>`;

  for (const b of $('world-actions').querySelectorAll('[data-wact]')) {
    b.onclick = () => sendControl({ action: 'world-action', id: b.dataset.wact });
  }
  $('world-actions').querySelector('#btn-cancel-all').onclick = () => sendControl({ action: 'cancel-all' });

  $('btn-pause').textContent = latestFrame.paused ? '▶ Play' : '⏸ Pause';
}

function updateLiveHud() {
  if (!latestFrame) return;
  const f = latestFrame;
  const st = f.stats;
  $('hud-status').textContent = `t = ${f.t.toFixed(2)}s · ${f.paused ? 'PAUSED' : 'LIVE'} · casts: ${st.totalCasts} · active: ${st.activeRuns}${f.caster?.actorId ? ` · @${f.caster.actorId}` : ''}`;
  $('hud-imbalance').textContent = `imbalance ${st.maxImbalance.toExponential(1)}`;

  // Flux conservation bar
  const segs = [];
  for (const [k, v] of Object.entries(st.delivered ?? {})) {
    if (v > 0.05) {
      const sign = Math.sign((st.net?.[k] ?? v)) || 1;
      segs.push({ label: signedName(k, sign), val: v, col: conceptColor(k, sign) });
    }
  }
  const dissTotal = Object.values(st.dissipated ?? {}).reduce((a, b) => a + b, 0);
  if (st.held > 0.05) segs.push({ label: 'held (in flight)', val: st.held, col: '#38bdf8' });
  if (dissTotal > 0.05) segs.push({ label: 'dissipated', val: dissTotal, col: '#475569' });
  const sum = segs.reduce((a, s) => a + s.val, 0);
  $('flux-bar').innerHTML = sum > 0
    ? segs.map((s) => `<div style="width:${(100 * s.val) / sum}%;background:${s.col}" title="${s.label}: ${s.val.toFixed(1)}"></div>`).join('')
    : '';
  $('flux-legend').innerHTML = sum > 0
    ? segs.map((s) => `<span><i style="background:${s.col}"></i>${s.label} <b>${s.val.toFixed(1)}</b></span>`).join('')
    : '<span style="color:var(--muted)">Cast a spell (Click canvas or press Space) to watch live Flux accounting.</span>';

  // Metrics grid with before -> now deltas
  const base = f.baselineMetrics ?? {};
  $('metrics-grid').innerHTML = Object.entries(f.metrics ?? {}).map(([k, v]) => {
    const b = base[k] ?? v;
    const d = v - b;
    const dStr = Math.abs(d) > 0.05 ? `<span class="md ${d > 0 ? 'pos' : 'neg'}">${d > 0 ? '+' : ''}${d.toFixed(1)}</span>` : '';
    return `<div class="metric-box"><div class="mk">${k}</div><div class="mv">${Number.isInteger(v) ? v : v.toFixed(1)}${dStr}</div></div>`;
  }).join('');

  // Live Events log
  $('event-list').innerHTML = [...(f.events ?? [])].reverse().map((e) =>
    `<div class="event-line"><span class="et">${e.t.toFixed(2)}s</span><span class="ek">${e.type}</span><span>${e.instance !== undefined ? `I${e.instance}${e.node !== undefined ? `:#${e.node}` : ''} ` : ''}${e.detail}</span></div>`,
  ).join('') || '<div style="color:var(--muted)">No events yet. Cast a spell!</div>';
}

function renderBindingPlan(info) {
  const rows = [];
  if (!info.valid && info.errors?.length) {
    rows.push(`<div class="plan-row"><span class="badge dissipate">invalid</span><span>${info.errors.join('; ')}</span></div>`);
  }
  for (const e of info.plan.entries ?? []) {
    rows.push(`<div class="plan-row"><span class="badge ${e.mode}">${e.mode}</span><span><b>${e.concept}</b>${e.use ? ' (aspect)' : ''} → ${e.targets.join(', ') || 'dissipate'} <span style="color:var(--muted)">(eff ${Math.round(e.efficiency * 100)}%)</span></span></div>`);
  }
  for (const s of info.plan.scopes ?? []) {
    const cls = s.mode === 'native' || s.mode === 'descendant' ? 'native' : s.mode === 'bridge' ? 'bridge' : s.mode === 'refines' ? 'refines' : 'dissipate';
    rows.push(`<div class="plan-row"><span class="badge ${cls}">scope:${s.mode}</span><span>${s.concept}${s.target && s.target !== s.concept ? ` → ${s.target}` : ''}</span></div>`);
  }
  for (const sr of info.plan.senses ?? []) {
    rows.push(`<div class="plan-row"><span class="badge ${sr.sensible ? 'native' : 'dissipate'}">sense</span><span>${sr.concept} → ${sr.sensible ? sr.terms.map((t) => `${shortName(t.target)} ×${t.factor.toFixed(2)}`).join(' + ') : 'insensible'}</span></div>`);
  }
  if (!info.plan.carriers) {
    rows.push(`<div class="plan-row"><span class="badge dissipate">carriers</span><span>this world moves no carriers (propagate dissipates)</span></div>`);
  }
  $('plan-list').innerHTML = rows.join('') || '<div style="color:var(--muted)">No concepts used yet.</div>';
}

// ---- Canvas 60 FPS Render Loop & Mouse/Keyboard Sandbox Controls ----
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
    drawWorld(ctx, g, p, latestFrame.draw, {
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
        const gd = latestFrame.draw.find((d) => d.k === 'graph0d');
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
        <div style="font-weight:700;color:${hit.node.color}">${hit.node.name}</div>
        <div style="font-size:10px;color:var(--muted);margin-bottom:4px">${hit.node.role} · ${hit.node.group}</div>
        ${hit.node.bars.map((b) => `<div style="display:flex;justify-content:space-between;gap:8px"><span>${b.label}</span><b style="color:${b.color}">${b.value.toFixed(1)}</b></div>`).join('')}
        ${hit.node.halos.map((h) => `<div style="font-size:10px;color:${h.color};margin-top:2px">● ${h.label}</div>`).join('')}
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
    // Right-click 0D node: select origin without casting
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
    if (hit.node) {
      liveCast({ actorId: hit.node.id });
    } else {
      liveCast();
    }
  } else {
    liveCast({ aimPos: [hit.u, hit.v], panelIdx: hit.panelIdx });
  }
});
canvas.addEventListener('contextmenu', (ev) => ev.preventDefault());

// Continuous WASD / Arrow movement loop for spatial worlds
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
  let du = 0, dv = 0;
  const step = currentWorld === 'sand' ? 0.45 : 0.7;
  if (keysHeld.has('a') || keysHeld.has('arrowleft')) du -= step;
  if (keysHeld.has('d') || keysHeld.has('arrowright')) du += step;
  if (keysHeld.has('w') || keysHeld.has('arrowup')) dv += step;
  if (keysHeld.has('s') || keysHeld.has('arrowdown')) dv -= step;
  if (du || dv) sendControl({ action: 'move', du, dv, panel: 0 });
}, 65);

// ---- Studio Chrome & Modal Bindings ----
function syncModeButtons() {
  $('mode-magic').classList.toggle('active', editor.mode === 'magic');
  $('mode-spell').classList.toggle('active', editor.mode === 'spell');
}

function syncModalActionUI() {
  const defNum = editor.activeDef ?? 0;
  const defBtn = $('mm-replace-def');
  if (defBtn) defBtn.textContent = `⇄ Into Def #${defNum}`;
  for (const b of $('modal-mode-switch').querySelectorAll('.mm-btn')) {
    b.classList.toggle('active', b.dataset.mm === modalAction);
  }
  const hint = $('modal-mode-hint');
  if (hint) {
    if (modalAction === 'append') {
      hint.className = 'mode-hint';
      hint.textContent = 'Click inserts into current Magic (Shift+Click keeps open)';
    } else if (modalAction === 'replace-def') {
      hint.className = 'mode-hint warn';
      hint.textContent = `Click loads single Spell into Def #${defNum} only`;
    } else {
      hint.className = 'mode-hint muted';
      hint.textContent = 'Click opens full Magic · click + to insert into current graph';
    }
  }
}

function openPresetModal(opts = {}) {
  modalAction = opts.mode ?? 'replace';
  modalInsertPos = opts.atPos ?? null;
  if (opts.defIdx !== undefined && opts.defIdx !== null) editor.activeDef = opts.defIdx;
  $('preset-search').value = '';
  $('preset-modal').classList.add('open');
  if (catalogue?.noitaAudit) {
    const a = catalogue.noitaAudit;
    $('noita-cov-badge').textContent = `Noita ${a.implementedExpressible}/${a.totalExpressible} (100%) · ${a.implementedSingleSpells} spells + ${a.implementedGodWands} wands`;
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
  ['use case', 'Spatial', false, (e) => e.kind === 'use case'],
  ['social & occult (0D)', '0D Social/Occult', false, (e) => e.kind === 'social & occult (0D)'],
  ['composed', 'Composed', false, (e) => e.kind === 'composed'],
  ['wand', 'Wands', false, (e) => e.kind === 'wand'],
  ['fixture', 'Fixtures', false, (e) => e.kind === 'fixture'],
  ['blend', 'Blends', false, (e) => e.kind === 'blend'],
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
};

function renderCatPills() {
  $('cat-pills').innerHTML = CAT_SPECS.map(([k, lbl, isNoita, fn]) => {
    const n = catalogue.entries.filter(fn).length;
    return `<button class="cat-pill ${isNoita ? 'pill-noita' : ''} ${activeCategory === k ? 'active' : ''}" data-cat="${k}">${lbl} <span style="opacity:.65">${n}</span></button>`;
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
      <span class="cp-lbl">${grp}</span>
      ${list.map((c) => `<button class="cp-chip" data-card="${c}">${c}</button>`).join('')}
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
    box.innerHTML = '<div class="pp-desc">Hover any preset to inspect its Noita mapping, OGMR graph shape, and mechanics.</div>';
    return;
  }
  const st = e.stats ? `${e.stats.insts > 1 ? `${e.stats.insts} inst · ` : ''}${e.stats.defs} def · ${e.stats.nodes}n` : (e.lexicon ?? '');
  const typeLbl = e.noitaType ? `Noita ${e.noitaType}` : e.kind;
  const noitaList = e.noita?.length ? `Noita: ${e.noita.join(' + ')}` : '';
  const defNum = editor.activeDef ?? 0;
  box.innerHTML = `
    <div class="pp-top">
      <b>${e.title}</b>
      <span class="pp-meta">${typeLbl} · ${st}</span>
      ${noitaList ? `<span class="pp-noita" style="margin-left:0">${noitaList}</span>` : ''}
      <span class="pp-actions">
        <button class="btn-sm" id="pp-act-open" title="Replace entire workspace with this preset">Open</button>
        <button class="btn-sm btn-ok" id="pp-act-add" title="Insert this preset's SpellDef(s) & Instance(s) into your current Magic Graph">+ Add to Graph</button>
        <button class="btn-sm btn-warn" id="pp-act-def" title="Load this preset's Spell into Def #${defNum} only">⇄ Def #${defNum}</button>
      </span>
    </div>
    <div class="pp-desc">${e.what}${e.technique ? `<code>${e.technique}</code>` : ''}</div>
  `;
  box.querySelector('#pp-act-open').onclick = () => { closePresetModal(); loadPresetById(e.id); };
  box.querySelector('#pp-act-add').onclick = (ev) => insertPresetById(e.id, { keepOpen: ev.shiftKey });
  box.querySelector('#pp-act-def').onclick = () => replaceDefWithPresetById(e.id);
}

function renderPresetList() {
  const q = $('preset-search').value.trim().toLowerCase();
  const spec = CAT_SPECS.find(([k]) => k === activeCategory) ?? CAT_SPECS[0];
  // When searching, search across ALL 491 presets globally so the user never hits a hidden-category dead end!
  const filterFn = q ? () => true : spec[3];
  const list = catalogue.entries.filter((e) => {
    if (!filterFn(e)) return false;
    if (!q) return true;
    return (
      e.title.toLowerCase().includes(q)
      || (e.noita ?? []).some((n) => n.toLowerCase().includes(q))
      || (e.technique ?? '').toLowerCase().includes(q)
      || (e.group ?? '').toLowerCase().includes(q)
      || (e.lexicon ?? '').toLowerCase().includes(q)
      || e.what.toLowerCase().includes(q)
    );
  });
  $('preset-match-count').textContent = `${list.length} / ${catalogue.entries.length}`;
  const byId = new Map(list.map((e) => [e.id, e]));
  const modeCls = modalAction === 'append' ? 'mode-append' : modalAction === 'replace-def' ? 'mode-def' : '';
  $('preset-list').innerHTML = list.map((e) => {
    const [bCls, bTxt] = BADGE_MAP[e.kind] ?? ['', (e.group || (e.lexicon ?? '').split('.').at(-1) || e.kind).slice(0, 5)];
    const statTxt = e.stats ? (e.stats.insts > 1 ? `${e.stats.insts}i` : `${e.stats.nodes}n`) : '';
    return `
      <div class="preset-row ${modeCls} ${e.id === currentPresetId ? 'current' : ''}" role="button" tabindex="0" data-pid="${e.id}">
        <span class="rn">${e.featured ? '<span class="star">★</span>' : ''}${e.title}</span>
        <span class="rm">${statTxt ? `<span class="rs">${statTxt}</span>` : ''}<span class="pk ${bCls}">${bTxt}</span><button class="row-add" type="button" data-qadd="${e.id}" title="Insert into current Magic Graph (Shift+Click to keep picker open)">+</button></span>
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
        replaceDefWithPresetById(row.dataset.pid);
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

  // Blueprint toolbar
  $('mode-magic').onclick = () => { editor.setMode('magic'); syncModeButtons(); };
  $('mode-spell').onclick = () => { editor.setMode('spell'); syncModeButtons(); };
  $('btn-undo').onclick = () => editor.undo();
  $('btn-autolayout').onclick = () => editor.autoLayout(false);
  $('btn-fit').onclick = () => editor.fitView();
  $('btn-canonicalize').onclick = async () => {
    if (!currentMagic) return;
    const res = await postJson('/api/magic/canonicalize', { magic: currentMagic });
    if (res.magic) {
      editor.pushUndo();
      currentMagic = res.magic;
      editor.setMagic(res.magic, { resetLayout: true, selectMode: editor.mode });
      await runInspect();
      notify(`Canonicalized: ${res.magic.defs.length} def(s), ${res.magic.instances.length} instance(s)`);
    }
  };

  // JSON Drawer
  $('btn-json').onclick = () => {
    $('json-text').value = JSON.stringify(currentMagic, null, 2);
    $('json-error').textContent = '';
    $('json-drawer').classList.add('open');
  };
  $('btn-json-close').onclick = () => $('json-drawer').classList.remove('open');
  $('btn-json-copy').onclick = () => {
    navigator.clipboard?.writeText($('json-text').value);
    notify('Copied ogmr/0.8 JSON to clipboard!');
  };
  $('btn-json-apply').onclick = async () => {
    try {
      const parsed = JSON.parse($('json-text').value);
      const info = await postJson('/api/magic/inspect', { world: currentWorld, magic: parsed });
      editor.pushUndo();
      currentMagic = info.magic;
      editor.setMagic(info.magic, { resetLayout: true });
      editor.setPlan(info.plan);
      renderBindingPlan(info);
      $('json-drawer').classList.remove('open');
      notify('Applied JSON to Blueprint!');
    } catch (e) {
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

  // Inspector collapse toggle + auto-collapse on narrow screens (< 960px)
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
    currentPresetTitle = title;
    $('preset-name').textContent = title;
    const info = await postJson('/api/magic/inspect', { world: currentWorld, magic: BLANK_TEMPLATES[kind] });
    currentMagic = info.magic;
    editor.setMagic(info.magic, { resetLayout: true, selectMode: 'spell' });
    syncModeButtons();
    editor.setPlan(info.plan);
    renderBindingPlan(info);
  };
  $('btn-blank-phys').onclick = () => loadBlank('physical', 'Blank Physical Bolt');
  $('btn-blank-social').onclick = () => loadBlank('social', 'Blank 0D Social Spell');
  $('btn-blank-occult').onclick = () => loadBlank('occult', 'Blank 0D Occult Ritual');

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
  [catalogue, lexSchema] = await Promise.all([
    fetch('/api/catalogue').then((r) => r.json()),
    fetch('/api/lexicons').then((r) => r.json()),
  ]);
  editor.setSchema(lexSchema);
  $('preset-count').textContent = `(${catalogue.entries.length})`;
  buildWorldTabs();
  bindStudioControls();

  await startSession(currentWorld);
  const initialId = params.get('id') || (currentWorld === 'social' ? 'social-rumor-wave' : currentWorld === 'occult' ? 'occult-bloodline-hex' : 'noita:spark-bolt');
  await loadPresetById(initialId);
  requestAnimationFrame(renderWorldCanvas);
}

init();
