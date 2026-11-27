import { INK, MUTED, SURFACE, alpha, conceptColor, drawCaster, drawFrame, drawWorld, geom, region, signedName } from './render.js';

const $ = (id) => document.getElementById(id);
const params = new URLSearchParams(location.search);
const PER_PAGE = 6;
let catalogue;

const hex = (c) => (c && c.startsWith('#') ? c : '#e6edf3');

async function init() {
  catalogue = await (await fetch('/api/catalogue')).json();
  $('kind').value = params.get('kind') ?? 'use case';
  $('kind').onchange = () => { params.set('kind', $('kind').value); params.set('page', '0'); go(); };
  $('page').onchange = () => { params.set('page', $('page').value); go(); };
  if (params.get('id')) sheet(params.get('id'));
  else render();
}

/** One example on every world, three to a row, sized for a narrow window. */
function sheet(id) {
  const all = catalogue.entries;
  const i = all.findIndex((e) => e.id === id);
  const e = all[i];
  document.querySelector('.ov-head header').innerHTML =
    `<a href="?id=${encodeURIComponent(all[(i - 1 + all.length) % all.length].id)}">◂</a><strong>${e.title}</strong><span class="muted">${e.what}</span>${e.cards ? `<code>${e.cards.join(' ')}</code>` : ''}<a href="?id=${encodeURIComponent(all[(i + 1) % all.length].id)}" style="margin-left:auto">▸</a>`;
  const grid = $('grid');
  grid.style.gridTemplateColumns = 'repeat(3, minmax(0, 1fr))';
  grid.innerHTML = '';
  const jobs = catalogue.worlds.map((w) => {
    const cell = document.createElement('div');
    cell.className = 'cell';
    cell.innerHTML = '<span class="tag">…</span>';
    cell.dataset.world = w;
    const cv = document.createElement('canvas');
    cell.prepend(cv);
    cell.onclick = () => (location.href = `/?id=${encodeURIComponent(e.id)}&world=${w}`);
    grid.append(cell);
    return { w, cell, cv };
  });
  for (const j of jobs)
    fetch(`/api/summary?id=${encodeURIComponent(e.id)}&world=${j.w}`).then((r) => r.json()).then((s) => paintCell(j.cv, j.cell, s, Math.floor(j.cell.clientWidth)));
}

function go() {
  history.replaceState(null, '', `?${params}`);
  render();
}

function render() {
  const kind = $('kind').value;
  const list = catalogue.entries.filter((e) => e.kind === kind);
  const pages = Math.ceil(list.length / PER_PAGE);
  $('page').innerHTML = Array.from({ length: pages }, (_, i) => `<option value="${i}">${i * PER_PAGE + 1}–${Math.min(list.length, (i + 1) * PER_PAGE)} of ${list.length}</option>`).join('');
  const page = Math.min(+(params.get('page') ?? 0), pages - 1);
  $('page').value = String(page);
  const rows = list.slice(page * PER_PAGE, (page + 1) * PER_PAGE);
  const grid = $('grid');
  grid.style.gridTemplateColumns = `150px repeat(${catalogue.worlds.length}, minmax(0, 1fr))`;
  grid.innerHTML = `<div></div>${catalogue.worlds.map((w) => `<div class="colhead">${w}</div>`).join('')}`;
  const jobs = [];
  for (const e of rows) {
    const head = document.createElement('div');
    head.className = 'rowhead';
    head.innerHTML = `<b>${e.title}</b><span class="muted">${e.what}</span>${e.cards ? `<br><code>${e.cards.join(' ')}</code>` : ''}`;
    grid.append(head);
    for (const w of catalogue.worlds) {
      const cell = document.createElement('div');
      cell.className = 'cell';
      cell.innerHTML = '<span class="tag">…</span>';
      const cv = document.createElement('canvas');
      cell.prepend(cv);
      cell.onclick = () => (location.href = `/?id=${encodeURIComponent(e.id)}&world=${w}`);
      grid.append(cell);
      jobs.push({ e, w, cell, cv });
    }
  }
  let done = 0;
  $('status').textContent = `running 0 / ${jobs.length}`;
  const worker = async () => {
    while (jobs.length) {
      const j = jobs.shift();
      const s = await (await fetch(`/api/summary?id=${encodeURIComponent(j.e.id)}&world=${j.w}`)).json();
      paintCell(j.cv, j.cell, s);
      $('status').textContent = `running ${++done} / ${done + jobs.length}`;
    }
    if (!jobs.length) $('status').textContent = '';
  };
  for (let k = 0; k < 3; k++) worker();
}

function paintCell(cv, cell, s, W = 340) {
  const heights = s.panels.map((p) => { const [u0, u1, v0, v1] = p.bounds; return Math.max(60, Math.min(190, (W * (v1 - v0)) / (u1 - u0))); });
  cv.width = W;
  cv.height = Math.round(heights.reduce((a, b) => a + b + 4, 0));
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
    drawWorld(ctx, g, p, s.first, { ghost: true, detail: false });
    drawWorld(ctx, g, p, s.last, { detail: false });
    for (const a of s.areas) {
      const c = a.kind === 'react' ? '#fde68a' : hex(conceptColor(a.concept, a.sign ?? Math.sign(a.strength ?? 1)));
      if (a.path && a.path.length > 1) {
        // An area that moved: the band it swept, then its last extent.
        ctx.beginPath();
        a.path.forEach((q, k) => { const [x, yy] = g.px(q); k ? ctx.lineTo(x, yy) : ctx.moveTo(x, yy); });
        ctx.strokeStyle = alpha(c, 0.1);
        ctx.lineWidth = Math.max(2, 2 * a.radius * g.s);
        ctx.lineCap = 'round';
        ctx.stroke();
        ctx.lineCap = 'butt';
      }
      region(ctx, g, a.pos, a.forward, a.radius, a.coneCos, a.kind === 'react' ? null : alpha(c, 0.12), c, a.kind === 'emitter' ? null : [5, 3]);
    }
    for (const e of s.events) {
      if (e.type === 'activate' && e.node && (e.node.duration ?? 0) <= 1e-3) {
        const c = hex(conceptColor(e.node.concepts?.[0]?.[0], Math.sign(e.node.concepts?.[0]?.[1] ?? 1)));
        region(ctx, g, e.pos, e.forward, e.node.radius, e.node.coneCos, alpha(c, 0.16), alpha(c, 0.7));
      }
    }
    for (const tr of s.paths) {
      if (tr.pts.length < 2) continue;
      ctx.beginPath();
      tr.pts.forEach((q, k) => { const [x, yy] = g.px(q); k ? ctx.lineTo(x, yy) : ctx.moveTo(x, yy); });
      ctx.strokeStyle = alpha(hex(conceptColor(tr.payload)), 0.85);
      ctx.lineWidth = 1.3;
      if (tr.native) ctx.setLineDash([4, 2]);
      ctx.stroke();
      ctx.setLineDash([]);
    }
    for (const e of s.events) {
      if (!e.pos) continue;
      const [x, yy] = g.px(e.pos);
      ctx.lineWidth = 1.5;
      if (e.type === 'carrier-contact') {
        ctx.strokeStyle = e.detail === 'pierce' ? '#22d3ee' : '#facc15';
        ctx.beginPath();
        if (e.detail === 'pierce') { ctx.moveTo(x, yy - 4); ctx.lineTo(x + 4, yy); ctx.lineTo(x, yy + 4); ctx.lineTo(x - 4, yy); ctx.closePath(); } else ctx.arc(x, yy, 4, 0, Math.PI * 2);
        ctx.stroke();
      } else if (e.type === 'carrier-end') {
        ctx.strokeStyle = e.detail === 'expire' ? MUTED : '#ffffff';
        ctx.beginPath();
        if (e.detail === 'expire') ctx.arc(x, yy, 2.5, 0, Math.PI * 2);
        else { ctx.moveTo(x - 3, yy - 3); ctx.lineTo(x + 3, yy + 3); ctx.moveTo(x + 3, yy - 3); ctx.lineTo(x - 3, yy + 3); }
        ctx.stroke();
      } else if (e.type === 'fire') {
        ctx.fillStyle = '#fde68a';
        ctx.fillRect(x - 2, yy - 2, 4, 4);
      }
    }
    drawCaster(ctx, g, s.cast);
    ctx.restore();
    drawFrame(ctx, g, p);
    y += heights[i] + 4;
  });
  const r = s.result;
  const pct = Math.round((100 * r.delivered) / s.cast.budget);
  const bad = !r.done || r.error || r.adapterErrors || r.imbalance > 1e-9;
  const into = Object.entries(s.delivered).sort((a, b) => b[1] - a[1]).slice(0, 2).map(([k]) => signedName(k, Math.sign(s.net?.[k] ?? 1))).join(' + ');
  const tag = cell.querySelector('.tag');
  tag.textContent = `${cell.dataset.world ? `${cell.dataset.world} · ` : ''}${bad ? '⚠ ' : ''}${pct}% ${into}`;
  tag.className = `tag${bad ? ' bad' : ''}`;
}

init();
