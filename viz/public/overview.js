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
  ['composed', 'Composed Magics', (e) => e.kind === 'composed'],
  ['wand', 'Classic Wands', (e) => e.kind === 'wand'],
  ['fixture', 'Fixtures', (e) => e.kind === 'fixture'],
  ['blend', 'Tensor Blends', (e) => e.kind === 'blend'],
  ['all', 'All Presets', () => true],
];

async function init() {
  catalogue = await (await fetch('/api/catalogue')).json();
  const sel = $('kind');
  sel.innerHTML = KIND_SPECS.map(([val, lbl, fn]) => {
    const n = catalogue.entries.filter(fn).length;
    return `<option value="${val}">${lbl} (${n})</option>`;
  }).join('');
  const wanted = params.get('kind');
  sel.value = KIND_SPECS.some(([v]) => v === wanted) ? wanted : 'noita:featured';
  sel.onchange = () => { params.set('kind', sel.value); params.set('page', '0'); go(); };
  $('page').onchange = () => { params.set('page', $('page').value); go(); };
  $('ov-search').oninput = () => { params.set('page', '0'); render(); };
  if (params.get('id')) sheet(params.get('id'));
  else render();
}

function sheet(id) {
  const all = catalogue.entries;
  const i = all.findIndex((e) => e.id === id);
  const e = all[i];
  if (!e) return render();
  document.querySelector('.ov-head header').innerHTML =
    `<a href="?id=${encodeURIComponent(all[(i - 1 + all.length) % all.length].id)}">◂</a><strong>${e.title}</strong><span style="color:var(--muted)">${e.what}</span><a href="?id=${encodeURIComponent(all[(i + 1) % all.length].id)}" style="margin-left:auto">▸</a>`;
  const grid = $('grid');
  grid.style.gridTemplateColumns = 'repeat(4, minmax(0, 1fr))';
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
  for (const j of jobs) {
    fetch(`/api/summary?id=${encodeURIComponent(e.id)}&world=${j.w}`)
      .then((r) => r.json())
      .then((s) => paintCell(j.cv, j.cell, s, Math.floor(j.cell.clientWidth)));
  }
}

function go() {
  history.replaceState(null, '', `?${params}`);
  render();
}

function render() {
  const seq = ++renderSeq;
  const kind = $('kind').value;
  const spec = KIND_SPECS.find(([v]) => v === kind) ?? KIND_SPECS[0];
  const q = ($('ov-search')?.value ?? '').trim().toLowerCase();
  const list = catalogue.entries.filter((e) => {
    if (!spec[2](e)) return false;
    if (!q) return true;
    return (
      e.title.toLowerCase().includes(q)
      || (e.noita ?? []).some((n) => n.toLowerCase().includes(q))
      || (e.technique ?? '').toLowerCase().includes(q)
      || (e.group ?? '').toLowerCase().includes(q)
      || (e.lexicon ?? '').toLowerCase().includes(q)
    );
  });
  const pages = Math.max(1, Math.ceil(list.length / PER_PAGE));
  $('page').innerHTML = Array.from({ length: pages }, (_, i) => `<option value="${i}">${i * PER_PAGE + 1}–${Math.min(list.length, (i + 1) * PER_PAGE)} / ${list.length}</option>`).join('');
  const page = Math.min(+(params.get('page') ?? 0), pages - 1);
  $('page').value = String(page);
  const rows = list.slice(page * PER_PAGE, (page + 1) * PER_PAGE);
  const grid = $('grid');
  grid.style.gridTemplateColumns = `118px repeat(${catalogue.worlds.length}, minmax(0, 1fr))`;
  grid.innerHTML = `<div class="colhead">Preset (${list.length})</div>${catalogue.worlds.map((w) => `<div class="colhead">${w}</div>`).join('')}`;
  const jobs = [];
  for (const e of rows) {
    const head = document.createElement('div');
    head.className = 'rowhead';
    head.title = [e.title, e.what, e.technique ? `OGMR: ${e.technique}` : '', e.noita?.length ? `Noita: ${e.noita.join(', ')}` : ''].filter(Boolean).join('\n');
    head.innerHTML = `<b>${e.title}</b><span class="muted">${e.technique ?? e.what}</span>`;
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
  const total = jobs.length;
  $('status').textContent = total ? `0/${total}` : 'empty';
  const worker = async () => {
    while (jobs.length) {
      if (seq !== renderSeq) return;
      const j = jobs.shift();
      const s = await (await fetch(`/api/summary?id=${encodeURIComponent(j.e.id)}&world=${j.w}`)).json();
      if (seq !== renderSeq) return;
      paintCell(j.cv, j.cell, s);
      done++;
      $('status').textContent = done < total ? `${done}/${total}` : '';
    }
  };
  for (let k = 0; k < 4; k++) worker();
}

function paintCell(cv, cell, s, W = 196) {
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
    if (!p.isGraph) drawWorld(ctx, g, p, s.first, { ghost: true, detail: false });
    drawWorld(ctx, g, p, s.last, { detail: false, castActorId: s.cast.actorId });
    if (!p.isGraph) {
      for (const a of s.areas) {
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
      for (const tr of s.paths) {
        if (tr.pts.length < 2) continue;
        ctx.beginPath();
        tr.pts.forEach((q, k) => { const [x, yy] = g.px(q); k ? ctx.lineTo(x, yy) : ctx.moveTo(x, yy); });
        ctx.strokeStyle = alpha(hex(conceptColor(tr.payload)), 0.85);
        ctx.lineWidth = 1.25;
        ctx.stroke();
      }
      for (const e of s.events) {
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
      drawCaster(ctx, g, s.cast);
    }
    ctx.restore();
    drawFrame(ctx, g, p);
    y += heights[i] + 2;
  });
  const r = s.result;
  const pct = Math.round((100 * r.delivered) / s.cast.budget);
  const bad = !r.done || r.error || r.adapterErrors || r.imbalance > 1e-9;
  const into = Object.entries(s.delivered).sort((a, b) => b[1] - a[1]).slice(0, 2).map(([k]) => signedName(k, Math.sign(s.net?.[k] ?? 1))).join('+');
  const tag = cell.querySelector('.tag');
  tag.textContent = `${cell.dataset.world ? `${cell.dataset.world} · ` : ''}${bad ? '⚠ ' : ''}${pct}% ${into}`;
  tag.className = `tag${bad ? ' bad' : ''}`;
}

init();
