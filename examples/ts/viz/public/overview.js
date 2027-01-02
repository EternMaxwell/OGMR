import {
  MUTED,
  SURFACE,
  alpha,
  clipSegNear3D,
  conceptColor,
  drawCaster,
  drawFrame,
  drawShapedOverlay,
  drawWorld,
  geom,
  signedName,
} from './render.js';

const $ = (id) => document.getElementById(id);
const params = new URLSearchParams(location.search);
const PER_PAGE = 16;

const DEFAULT_SPATIAL_WORLDS = ['rpg', 'rigid2d', 'sand', 'kinematic3d', 'rapier3d', 'voxel3d'];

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

let catalogue;
let renderSeq = 0;

const hex = (c) => (c && c.startsWith('#') ? c : '#e6edf3');

function shortLexiconName(lexId) {
  if (!lexId) return 'alchemy';
  const m = /^ogmr\.([^.]+)\.v\d+$/i.exec(String(lexId));
  return m ? m[1] : String(lexId);
}

function makeLexPill(lexId) {
  const short = shortLexiconName(lexId);
  const pill = document.createElement('span');
  pill.className = `lex-pill lex-${short}`;
  pill.textContent = short;
  pill.title = lexId || 'inherited lexicon';
  return pill;
}

function getPresets() {
  if (Array.isArray(catalogue?.presets)) return catalogue.presets;
  if (Array.isArray(catalogue?.entries)) return catalogue.entries;
  return [];
}

function getWorldIds() {
  if (Array.isArray(catalogue?.worlds) && catalogue.worlds.length > 0) {
    return catalogue.worlds.map((w) => (typeof w === 'string' ? w : w.id));
  }
  if (Array.isArray(catalogue?.worldMeta) && catalogue.worldMeta.length > 0) {
    return catalogue.worldMeta.map((w) => w.id);
  }
  return [...DEFAULT_SPATIAL_WORLDS, 'social', 'occult'];
}

function getSpatialWorlds() {
  const all = getWorldIds();
  const spatial = all.filter((w) => w !== 'social' && w !== 'occult');
  return spatial.length > 0 ? spatial : DEFAULT_SPATIAL_WORLDS;
}

function presetDomainBucket(entry) {
  if (!entry) return 'spatial';
  if (entry.domain === 'social' || entry.lexicon === 'ogmr.social.v1' || entry.kind === 'social') {
    return 'social';
  }
  if (entry.domain === 'occult' || entry.lexicon === 'ogmr.occult.v1' || entry.kind === 'occult') {
    return 'occult';
  }
  return 'spatial';
}

function worldsForPreset(entry) {
  const bucket = presetDomainBucket(entry);
  if (bucket === 'social') return ['social'];
  if (bucket === 'occult') return ['occult'];
  return getSpatialWorlds();
}

const KIND_SPECS = [
  ['featured', '★ Featured (All Domains)', (e) => Boolean(e.featured)],
  ['gallery', 'Spatial: Gallery (Physical & Alchemy)', (e) => e.kind === 'gallery' || e.kind === 'use case'],
  ['composed', 'Spatial: Composed Graphs', (e) => e.kind === 'composed'],
  ['social', 'Social (0D · ogmr.social.v1)', (e) => presetDomainBucket(e) === 'social'],
  ['occult', 'Occult (0D · ogmr.occult.v1)', (e) => presetDomainBucket(e) === 'occult'],
  ['wand', 'Spatial: Classic Wands', (e) => e.kind === 'wand'],
  ['noita:god-wand', 'Noita: God-Wands', (e) => e.kind === 'noita:god-wand'],
  ['noita:projectile', 'Noita: Projectiles', (e) => e.kind === 'noita:projectile'],
  ['noita:static', 'Noita: Static & Areas', (e) => e.kind === 'noita:static'],
  ['noita:modifier', 'Noita: Modifiers', (e) => e.kind === 'noita:modifier'],
  ['noita:material', 'Noita: Materials', (e) => e.kind === 'noita:material'],
  ['noita:multicast', 'Noita: Multicast', (e) => e.kind === 'noita:multicast'],
  ['noita:utility', 'Noita: Utility & Passive', (e) => e.kind === 'noita:utility' || e.kind === 'noita:passive' || e.kind === 'noita:other'],
  ['noita:all', 'Noita: All Arsenal', (e) => String(e.kind ?? '').startsWith('noita:')],
  ['fixture', 'Fixtures (All Domains)', (e) => e.kind === 'fixture'],
  ['all', 'All Presets (Grouped by Domain)', () => true],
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
  const entries = getPresets();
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
  const defaultKind = activeKindSpecs.some(([v]) => v === 'featured')
    ? 'featured'
    : (activeKindSpecs[0]?.[0] ?? 'all');
  sel.value = activeKindSpecs.some(([v]) => v === wanted) ? wanted : defaultKind;
  sel.onchange = () => { params.set('kind', sel.value); params.set('page', '0'); go(); };
  $('page').onchange = () => { params.set('page', $('page').value); go(); };
  $('ov-search').oninput = () => { params.set('page', '0'); render(); };
  if (params.get('id')) sheet(params.get('id'));
  else render();
}

function createCell(presetId, world, { tagWorld = false, headerEntry = null } = {}) {
  const cell = document.createElement('div');
  cell.className = headerEntry ? 'cell cell-0d' : 'cell';
  if (tagWorld) cell.dataset.world = world;
  if (headerEntry) {
    const head = document.createElement('div');
    head.className = 'cell-0d-head';
    const title = document.createElement('b');
    title.textContent = headerEntry.title ?? headerEntry.id;
    head.append(title, makeLexPill(headerEntry.lexicon));
    cell.append(head);
    if (headerEntry.technique || headerEntry.what) {
      const sub = document.createElement('div');
      sub.className = 'cell-0d-sub';
      sub.textContent = headerEntry.technique || headerEntry.what;
      cell.append(sub);
    }
    cell.title = [
      headerEntry.title,
      headerEntry.lexicon ? `Lexicon: ${headerEntry.lexicon}` : '',
      headerEntry.what,
      headerEntry.technique ? `OGMR: ${headerEntry.technique}` : '',
    ].filter(Boolean).join('\n');
  }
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
  const all = getPresets();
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
    const lexPill = makeLexPill(e.lexicon);
    const whatEl = document.createElement('span');
    whatEl.style.color = 'var(--muted)';
    whatEl.textContent = e.what ?? '';
    const nextLink = document.createElement('a');
    nextLink.href = `?id=${encodeURIComponent(all[(i + 1) % all.length].id)}`;
    nextLink.style.marginLeft = 'auto';
    nextLink.textContent = '▸';
    const backLink = document.createElement('a');
    backLink.href = '/overview';
    backLink.className = 'btn-sm top-link';
    backLink.textContent = 'Matrix';
    header.replaceChildren(prevLink, titleEl, lexPill, whatEl, nextLink, backLink);
  }

  const compatibleWorlds = worldsForPreset(e);
  const container = $('grid');
  container.className = 'ov-sections';
  container.replaceChildren();

  const domainGrid = document.createElement('div');
  domainGrid.className = 'ov-domain-grid';
  domainGrid.style.gridTemplateColumns = compatibleWorlds.length === 1
    ? 'minmax(280px, 560px)'
    : `repeat(${Math.min(3, compatibleWorlds.length)}, minmax(0, 1fr))`;
  container.append(domainGrid);

  const jobs = compatibleWorlds.map((w) => {
    const { cell, cv } = createCell(e.id, w, { tagWorld: true });
    domainGrid.append(cell);
    return { w, cell, cv };
  });
  for (const j of jobs) {
    const wPx = Math.max(180, Math.floor(j.cell.clientWidth) || 280);
    fetchAndPaintCell(j.cv, j.cell, e.id, j.w, wPx, () => seq !== renderSeq);
  }
}

function go() {
  history.replaceState(null, '', `?${params}`);
  render();
}

function appendDomainSectionHeader(container, title, subtitle, lexId) {
  const head = document.createElement('div');
  head.className = 'ov-section-head';
  const left = document.createElement('div');
  left.className = 'ov-section-left';
  const strong = document.createElement('strong');
  strong.textContent = title;
  const sub = document.createElement('span');
  sub.className = 'muted';
  sub.textContent = subtitle;
  left.append(strong, makeLexPill(lexId), sub);
  head.append(left);
  container.append(head);
}

function render() {
  const seq = ++renderSeq;
  const kind = $('kind').value;
  const spec = activeKindSpecs.find(([v]) => v === kind) ?? activeKindSpecs[0] ?? KIND_SPECS[0];
  const q = ($('ov-search')?.value ?? '').trim().toLowerCase();
  const list = getPresets().filter((e) => {
    if (!spec[2](e)) return false;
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

  const spatialRows = rows.filter((e) => presetDomainBucket(e) === 'spatial');
  const socialRows = rows.filter((e) => presetDomainBucket(e) === 'social');
  const occultRows = rows.filter((e) => presetDomainBucket(e) === 'occult');

  const container = $('grid');
  container.className = 'ov-sections';
  container.replaceChildren();

  const jobs = [];

  // 1. Spatial Matrix (6 Spatial 2D/3D Worlds x physical/alchemy presets)
  if (spatialRows.length > 0) {
    const spatialWorlds = getSpatialWorlds();
    appendDomainSectionHeader(
      container,
      `Spatial 2D / 3D Worlds (${spatialRows.length} on page)`,
      `6 physics worlds · ogmr.physical.v1 / ogmr.alchemy.v1`,
      'ogmr.alchemy.v1',
    );
    const grid = document.createElement('div');
    grid.className = 'ov-domain-grid';
    grid.style.gridTemplateColumns = `138px repeat(${spatialWorlds.length}, minmax(0, 1fr))`;

    const presetHead = document.createElement('div');
    presetHead.className = 'colhead';
    presetHead.textContent = `Preset (${spatialRows.length})`;
    grid.append(presetHead);
    for (const w of spatialWorlds) {
      const colHead = document.createElement('div');
      colHead.className = 'colhead';
      colHead.textContent = WORLD_LABELS[w] ?? w;
      grid.append(colHead);
    }

    for (const e of spatialRows) {
      const head = document.createElement('div');
      head.className = 'rowhead';
      head.title = [
        e.title,
        e.lexicon ? `Lexicon: ${e.lexicon}` : '',
        e.what,
        e.technique ? `OGMR: ${e.technique}` : '',
        e.noita?.length ? `Noita: ${e.noita.join(', ')}` : '',
      ].filter(Boolean).join('\n');
      const titleRow = document.createElement('div');
      titleRow.className = 'rowhead-top';
      const titleNode = document.createElement('b');
      titleNode.textContent = e.title ?? '';
      titleRow.append(titleNode, makeLexPill(e.lexicon));
      const descNode = document.createElement('span');
      descNode.className = 'muted';
      descNode.textContent = e.technique ?? e.what ?? '';
      head.append(titleRow, descNode);
      grid.append(head);

      for (const w of spatialWorlds) {
        const { cell, cv } = createCell(e.id, w);
        grid.append(cell);
        jobs.push({ e, w, cell, cv, width: 196 });
      }
    }
    container.append(grid);
  }

  // 2. Social 0D Matrix (Harbour City 0D Graph x ogmr.social.v1 presets)
  if (socialRows.length > 0) {
    appendDomainSectionHeader(
      container,
      `Social 0D Graph World (${socialRows.length} on page)`,
      'Harbour City civic graph · ogmr.social.v1',
      'ogmr.social.v1',
    );
    const grid0d = document.createElement('div');
    grid0d.className = 'ov-grid-0d';
    for (const e of socialRows) {
      const { cell, cv } = createCell(e.id, 'social', { headerEntry: e });
      grid0d.append(cell);
      jobs.push({ e, w: 'social', cell, cv, width: 280 });
    }
    container.append(grid0d);
  }

  // 3. Occult 0D Matrix (House Ashford & Vesper Circle x ogmr.occult.v1 presets)
  if (occultRows.length > 0) {
    appendDomainSectionHeader(
      container,
      `Occult 0D Graph World (${occultRows.length} on page)`,
      'House Ashford & Vesper Circle · ogmr.occult.v1',
      'ogmr.occult.v1',
    );
    const grid0d = document.createElement('div');
    grid0d.className = 'ov-grid-0d';
    for (const e of occultRows) {
      const { cell, cv } = createCell(e.id, 'occult', { headerEntry: e });
      grid0d.append(cell);
      jobs.push({ e, w: 'occult', cell, cv, width: 280 });
    }
    container.append(grid0d);
  }

  if (rows.length === 0) {
    const empty = document.createElement('div');
    empty.style.padding = '16px';
    empty.style.color = 'var(--muted)';
    empty.textContent = 'No presets match the current filter.';
    container.append(empty);
  }

  let done = 0;
  const total = jobs.length;
  $('status').textContent = total ? `0/${total}` : 'empty';
  const worker = async () => {
    while (jobs.length) {
      if (seq !== renderSeq) return;
      const j = jobs.shift();
      await fetchAndPaintCell(j.cv, j.cell, j.e.id, j.w, j.width, () => seq !== renderSeq);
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
    if (p.isGraph) return W >= 240 ? 116 : 78;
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
          let started = false;
          for (let k = 1; k < a.path.length; k++) {
            const seg = g.is3d ? clipSegNear3D(g, a.path[k - 1], a.path[k], 0.25) : [a.path[k - 1], a.path[k]];
            if (!seg) continue;
            const [x1, y1] = g.px(seg[0]);
            const [x2, y2] = g.px(seg[1]);
            ctx.moveTo(x1, y1);
            ctx.lineTo(x2, y2);
            started = true;
          }
          if (started) {
            ctx.strokeStyle = alpha(c, 0.1);
            ctx.lineWidth = Math.max(2, 2 * a.radius * g.s);
            ctx.lineCap = 'round';
            ctx.stroke();
            ctx.lineCap = 'butt';
          }
        }
        if (a.pos && (!g.is3d || g.depth(a.pos) >= 0.25 || a.shape)) {
          drawShapedOverlay(ctx, g, a, a.kind === 'gate' ? null : alpha(c, 0.12), c, a.kind === 'emitter' ? null : [5, 3]);
        }
      }
      for (const tr of s.paths ?? []) {
        if (tr.pts.length < 2) continue;
        ctx.beginPath();
        let hasSeg = false;
        for (let k = 1; k < tr.pts.length; k++) {
          const seg = g.is3d ? clipSegNear3D(g, tr.pts[k - 1], tr.pts[k], 0.25) : [tr.pts[k - 1], tr.pts[k]];
          if (!seg) continue;
          const [x1, y1] = g.px(seg[0]);
          const [x2, y2] = g.px(seg[1]);
          ctx.moveTo(x1, y1);
          ctx.lineTo(x2, y2);
          hasSeg = true;
        }
        if (hasSeg) {
          ctx.strokeStyle = alpha(hex(conceptColor(tr.payload)), 0.85);
          ctx.lineWidth = 1.25;
          ctx.stroke();
        }
      }
      for (const e of s.events ?? []) {
        if (!e.pos) continue;
        if (g.is3d && g.depth(e.pos) < 0.25) continue;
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
  const deliveredVal = r.delivered ?? r.absorbed ?? 0;
  const pct = Math.round((100 * deliveredVal) / Math.max(1e-9, s.cast?.budget ?? 1));
  const bad = !r.done || r.error || r.adapterErrors || (r.imbalance ?? 0) > 1e-9;
  const deliveredMap = s.delivered ?? s.absorbed ?? {};
  const into = Object.entries(deliveredMap).sort((a, b) => b[1] - a[1]).slice(0, 2).map(([k]) => signedName(k, Math.sign(s.net?.[k] ?? 1))).join('+');
  const tag = cell.querySelector('.tag');
  if (tag) {
    tag.textContent = `${cell.dataset.world ? `${cell.dataset.world} · ` : ''}${bad ? '⚠ ' : ''}${pct}% ${into}`;
    tag.title = r.error ? String(r.error) : '';
    tag.className = `tag${bad ? ' bad' : ''}`;
  }
}

init();
