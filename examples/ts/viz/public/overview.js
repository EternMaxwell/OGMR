import { MUTED, SURFACE, alpha, conceptColor, drawCaster, drawFrame, drawWorld, geom, region, signedName } from './render.js';

const $ = (id) => document.getElementById(id);
const params = new URLSearchParams(location.search);
const PER_PAGE = 16;
let catalogue;
let renderSeq = 0;

const hex = (c) => (c && c.startsWith('#') ? c : '#e6edf3');

const KIND_SPECS = [
  ['noita:featured', '★ Noita Featured', (e) => e.kind.startsWith('noita:') && e.featured],
  ['noita:god-wand', 'Noita God-Wands', (e) => e.kind === 'noita:god-wand'],
  ['noita:projectile', 'Noita Projectiles', (e) => e.kind === 'noita:projectile'],
  ['noita:static', 'Noita Static Projectiles', (e) => e.kind === 'noita:static'],
  ['noita:modifier', 'Noita Modifiers', (e) => e.kind === 'noita:modifier'],
  ['noita:material', 'Noita Materials', (e) => e.kind === 'noita:material'],
  ['noita:multicast', 'Noita Multicasts', (e) => e.kind === 'noita:multicast'],
  ['noita:utility', 'Noita Utilities', (e) => e.kind === 'noita:utility'],
  ['noita:passive', 'Noita Passives', (e) => e.kind === 'noita:passive'],
  ['noita:other', 'Noita Other & Greek', (e) => e.kind === 'noita:other'],
  ['noita:all', 'All Noita Arsenal', (e) => e.kind.startsWith('noita:')],
  ['use case', 'Spatial Use Cases', (e) => e.kind === 'use case'],
  ['social & occult (0D)', '0D Social & Occult', (e) => e.kind === 'social & occult (0D)'],
  ['composed', 'Composed Graphs', (e) => e.kind === 'composed'],
  ['wand', 'Classic Wands', (e) => e.kind === 'wand'],
  ['fixture', 'Fixtures', (e) => e.kind === 'fixture'],
  ['blend', 'Tensor Blends', (e) => e.kind === 'blend'],
  ['all', 'All Presets', () => true],
];

let activeKindSpecs = KIND_SPECS;

async function init() {
  try {
    const res = await fetch('/api/catalogue');
    if (!res.ok) throw new Error(`HTTP ${res.status}`);
    catalogue = await res.json();
  } catch (err) {
    $('status').textContent = `Catalogue error: ${err?.message ?? err}`;
    return;
  }
  const entries = catalogue.entries ?? [];
  const wanted = params.get('kind');
  const knownKinds = new Set();
  for (const e of entries) {
    if (KIND_SPECS.slice(0, -1).some(([, , fn]) => fn(e))) continue;
    if (e.kind) knownKinds.add(e.kind);
  }
  const extraSpecs = [...knownKinds].map((k) => [k, k, (e) => e.kind === k]);
  const allSpecs = [...KIND_SPECS.slice(0, -1), ...extraSpecs, KIND_SPECS[KIND_SPECS.length - 1]];
  activeKindSpecs = allSpecs.filter(([val, , fn]) => val === 'all' || val === wanted || entries.some(fn));

  const sel = $('kind');
  sel.replaceChildren();
  for (const [val, lbl, fn] of activeKindSpecs) {
    const n = entries.filter(fn).length;
    const opt = document.createElement('option');
    opt.value = val;
    opt.textContent = `${lbl} (${n})`;
    sel.append(opt);
  }
  const defaultKind = activeKindSpecs.some(([v]) => v === 'noita:featured')
    ? 'noita:featured'
    : (activeKindSpecs[0]?.[0] ?? 'all');
  sel.value = activeKindSpecs.some(([v]) => v === wanted) ? wanted : defaultKind;
  sel.onchange = () => { params.set('kind', sel.value); params.set('page', '0'); go(); };
  $('page').onchange = () => { params.set('page', $('page').value); go(); };
  $('ov-search').oninput = () => { params.set('page', '0'); render(); };
  if (params.get('id')) sheet(params.get('id'));
  else render();
}

function createCell(presetId, world, { tagWorld = false } = {}) {
  const cell = document.createElement('div');
  cell.className = 'cell';
  if (tagWorld) cell.dataset.world = world;
  const cv = document.createElement('canvas');
  const tag = document.createElement('span');
  tag.className = 'tag';
  tag.textContent = '…';
  cell.append(cv, tag);
  cell.onclick = () => (location.href = `/?id=${encodeURIComponent(presetId)}&world=${encodeURIComponent(world)}`);
  return { cell, cv };
}

function renderErrorCell(cv, cell, reason, W = 196) {
  const msg = String(reason || 'Summary unavailable');
  cv.width = Math.max(80, W);
  cv.height = 56;
  const ctx = cv.getContext('2d');
  if (ctx) {
    ctx.fillStyle = SURFACE;
    ctx.fillRect(0, 0, cv.width, cv.height);
    ctx.fillStyle = '#fda4af';
    ctx.font = '11px system-ui, sans-serif';
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText('error', cv.width / 2, cv.height / 2);
  }
  cell.title = msg;
  const tag = cell.querySelector('.tag');
  if (tag) {
    tag.textContent = `${cell.dataset.world ? `${cell.dataset.world} · ` : ''}err`;
    tag.title = msg;
    tag.className = 'tag bad';
  }
}

async function fetchAndPaintCell(cv, cell, presetId, world, width, isStale) {
  try {
    const res = await fetch(`/api/summary?id=${encodeURIComponent(presetId)}&world=${encodeURIComponent(world)}`);
    let s = null;
    try {
      s = await res.json();
    } catch {
      s = null;
    }
    if (isStale()) return;
    if (!res.ok || !s || !Array.isArray(s.panels)) {
      const detail = s?.error || `HTTP ${res.status}`;
      renderErrorCell(cv, cell, detail, width);
      return;
    }
    paintCell(cv, cell, s, width);
  } catch (err) {
    if (isStale()) return;
    renderErrorCell(cv, cell, err?.message ?? String(err), width);
  }
}

function sheet(id) {
  const seq = ++renderSeq;
  const all = catalogue.entries ?? [];
  const i = all.findIndex((e) => e.id === id);
  const e = all[i];
  if (!e) return render();
  const header = document.querySelector('.ov-head header');
  if (header) {
    const prevLink = document.createElement('a');
    prevLink.href = `?id=${encodeURIComponent(all[(i - 1 + all.length) % all.length].id)}`;
    prevLink.textContent = '◂';
    const titleEl = document.createElement('strong');
    titleEl.textContent = e.title ?? '';
    const whatEl = document.createElement('span');
    whatEl.style.color = 'var(--muted)';
    whatEl.textContent = e.what ?? '';
    const nextLink = document.createElement('a');
    nextLink.href = `?id=${encodeURIComponent(all[(i + 1) % all.length].id)}`;
    nextLink.style.marginLeft = 'auto';
    nextLink.textContent = '▸';
    header.replaceChildren(prevLink, titleEl, whatEl, nextLink);
  }
  const grid = $('grid');
  grid.style.gridTemplateColumns = 'repeat(4, minmax(0, 1fr))';
  grid.replaceChildren();
  const jobs = (catalogue.worlds ?? []).map((w) => {
    const { cell, cv } = createCell(e.id, w, { tagWorld: true });
    grid.append(cell);
    return { w, cell, cv };
  });
  for (const j of jobs) {
    const wPx = Math.max(120, Math.floor(j.cell.clientWidth) || 196);
    fetchAndPaintCell(j.cv, j.cell, e.id, j.w, wPx, () => seq !== renderSeq);
  }
}

function go() {
  history.replaceState(null, '', `?${params}`);
  render();
}

function render() {
  const seq = ++renderSeq;
  const kind = $('kind').value;
  const spec = activeKindSpecs.find(([v]) => v === kind) ?? activeKindSpecs[0] ?? KIND_SPECS[0];
  const q = ($('ov-search')?.value ?? '').trim().toLowerCase();
  const list = (catalogue.entries ?? []).filter((e) => {
    if (!spec[2](e)) return false;
    if (!q) return true;
    return (
      (e.title ?? '').toLowerCase().includes(q)
      || (e.noita ?? []).some((n) => n.toLowerCase().includes(q))
      || (e.technique ?? '').toLowerCase().includes(q)
      || (e.group ?? '').toLowerCase().includes(q)
      || (e.lexicon ?? '').toLowerCase().includes(q)
    );
  });
  const pages = Math.max(1, Math.ceil(list.length / PER_PAGE));
  const pageSel = $('page');
  pageSel.replaceChildren();
  for (let i = 0; i < pages; i++) {
    const opt = document.createElement('option');
    opt.value = String(i);
    opt.textContent = `${i * PER_PAGE + 1}–${Math.min(list.length, (i + 1) * PER_PAGE)} / ${list.length}`;
    pageSel.append(opt);
  }
  const page = Math.min(+(params.get('page') ?? 0), pages - 1);
  pageSel.value = String(page);
  const rows = list.slice(page * PER_PAGE, (page + 1) * PER_PAGE);
  const worlds = catalogue.worlds ?? [];
  const grid = $('grid');
  grid.style.gridTemplateColumns = `118px repeat(${worlds.length}, minmax(0, 1fr))`;
  grid.replaceChildren();

  const presetHead = document.createElement('div');
  presetHead.className = 'colhead';
  presetHead.textContent = `Preset (${list.length})`;
  grid.append(presetHead);
  for (const w of worlds) {
    const colHead = document.createElement('div');
    colHead.className = 'colhead';
    colHead.textContent = w;
    grid.append(colHead);
  }

  const jobs = [];
  for (const e of rows) {
    const head = document.createElement('div');
    head.className = 'rowhead';
    head.title = [e.title, e.what, e.technique ? `OGMR: ${e.technique}` : '', e.noita?.length ? `Noita: ${e.noita.join(', ')}` : ''].filter(Boolean).join('\n');
    const titleNode = document.createElement('b');
    titleNode.textContent = e.title ?? '';
    const descNode = document.createElement('span');
    descNode.className = 'muted';
    descNode.textContent = e.technique ?? e.what ?? '';
    head.append(titleNode, descNode);
    grid.append(head);
    for (const w of worlds) {
      const { cell, cv } = createCell(e.id, w);
      grid.append(cell);
      jobs.push({ e, w, cell, cv });
    }
  }
  let done = 0;
  const total = jobs.length;
  $('status').textContent = total ? `0/${total}` : 'empty';
  const worker = async () => {
    while (jobs.length) {
      if (seq !== renderSeq) return;
      const j = jobs.shift();
      await fetchAndPaintCell(j.cv, j.cell, j.e.id, j.w, 196, () => seq !== renderSeq);
      if (seq !== renderSeq) return;
      done++;
      $('status').textContent = done < total ? `${done}/${total}` : '';
    }
  };
  for (let k = 0; k < 4; k++) worker();
}

function paintCell(cv, cell, s, W = 196) {
  if (!s || !Array.isArray(s.panels) || s.panels.length === 0) {
    renderErrorCell(cv, cell, s?.error || 'Invalid summary payload', W);
    return;
  }
  const heights = s.panels.map((p) => {
    if (p.isGraph) return 78;
    const [u0, u1, v0, v1] = p.bounds;
    return Math.max(40, Math.min(84, (W * (v1 - v0)) / (u1 - u0)));
  });
  cv.width = W;
  cv.height = Math.round(heights.reduce((a, b) => a + b + 2, 0));
  const ctx = cv.getContext('2d');
  let y = 0;
  s.panels.forEach((p, i) => {
    const g = geom(p, 0, y, W, heights[i]);
    ctx.save();
    ctx.beginPath();
    ctx.rect(g.x, g.y, g.w, g.h);
    ctx.clip();
    ctx.fillStyle = SURFACE;
    ctx.fillRect(g.x, g.y, g.w, g.h);
    if (!p.isGraph) drawWorld(ctx, g, p, s.first ?? [], { ghost: true, detail: false });
    drawWorld(ctx, g, p, s.last ?? [], { detail: false, castActorId: s.cast?.actorId });
    if (!p.isGraph) {
      for (const a of s.areas ?? []) {
        const c = a.kind === 'gate' ? '#fde68a' : hex(conceptColor(a.concept, a.sign ?? Math.sign(a.strength ?? 1)));
        if (a.path && a.path.length > 1) {
          ctx.beginPath();
          a.path.forEach((q, k) => { const [x, yy] = g.px(q); k ? ctx.lineTo(x, yy) : ctx.moveTo(x, yy); });
          ctx.strokeStyle = alpha(c, 0.1);
          ctx.lineWidth = Math.max(2, 2 * a.radius * g.s);
          ctx.lineCap = 'round';
          ctx.stroke();
          ctx.lineCap = 'butt';
        }
        region(ctx, g, a.pos, a.forward, a.radius, a.coneCos, a.kind === 'gate' ? null : alpha(c, 0.12), c, a.kind === 'emitter' ? null : [5, 3]);
      }
      for (const tr of s.paths ?? []) {
        if (tr.pts.length < 2) continue;
        ctx.beginPath();
        tr.pts.forEach((q, k) => { const [x, yy] = g.px(q); k ? ctx.lineTo(x, yy) : ctx.moveTo(x, yy); });
        ctx.strokeStyle = alpha(hex(conceptColor(tr.payload)), 0.85);
        ctx.lineWidth = 1.25;
        ctx.stroke();
      }
      for (const e of s.events ?? []) {
        if (!e.pos) continue;
        const [x, yy] = g.px(e.pos);
        ctx.lineWidth = 1.4;
        if (e.type === 'carrier-contact') {
          ctx.strokeStyle = e.detail === 'body' ? '#22d3ee' : '#facc15';
          ctx.beginPath();
          if (e.detail === 'body') { ctx.moveTo(x, yy - 3.5); ctx.lineTo(x + 3.5, yy); ctx.lineTo(x, yy + 3.5); ctx.lineTo(x - 3.5, yy); ctx.closePath(); } else ctx.arc(x, yy, 3.5, 0, Math.PI * 2);
          ctx.stroke();
        } else if (e.type === 'carrier-end') {
          ctx.strokeStyle = e.detail === 'expire' ? MUTED : '#ffffff';
          ctx.beginPath();
          if (e.detail === 'expire') ctx.arc(x, yy, 2.2, 0, Math.PI * 2);
          else { ctx.moveTo(x - 2.8, yy - 2.8); ctx.lineTo(x + 2.8, yy + 2.8); ctx.moveTo(x + 2.8, yy - 2.8); ctx.lineTo(x - 2.8, yy + 2.8); }
          ctx.stroke();
        }
      }
      if (s.cast) drawCaster(ctx, g, s.cast);
    }
    ctx.restore();
    drawFrame(ctx, g, p);
    y += heights[i] + 2;
  });
  const r = s.result ?? {};
  const pct = Math.round((100 * (r.delivered ?? 0)) / Math.max(1e-9, s.cast?.budget ?? 1));
  const bad = !r.done || r.error || r.adapterErrors || (r.imbalance ?? 0) > 1e-9;
  const into = Object.entries(s.delivered ?? {}).sort((a, b) => b[1] - a[1]).slice(0, 2).map(([k]) => signedName(k, Math.sign(s.net?.[k] ?? 1))).join('+');
  const tag = cell.querySelector('.tag');
  if (tag) {
    tag.textContent = `${cell.dataset.world ? `${cell.dataset.world} · ` : ''}${bad ? '⚠ ' : ''}${pct}% ${into}`;
    tag.title = r.error ? String(r.error) : '';
    tag.className = `tag${bad ? ' bad' : ''}`;
  }
}

init();
