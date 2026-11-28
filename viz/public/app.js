import { SURFACE, INK, MUTED, alpha, conceptColor, drawCaster, drawFrame, drawMagic, drawWorld, geom, shortName, signedName } from './render.js';
import { drawGraph, layoutGraph } from './graph.js';

const $ = (id) => document.getElementById(id);
const params = new URLSearchParams(location.search);
let catalogue;
let trace = null;
let idx = 0;
let playing = false;
let lastStamp = 0;
let clockT = 0;

async function init() {
  catalogue = await (await fetch('/api/catalogue')).json();
  const groups = {};
  for (const e of catalogue.entries) (groups[e.kind] ??= []).push(e);
  for (const [kind, list] of Object.entries(groups)) {
    const og = document.createElement('optgroup');
    og.label = kind === 'use case' ? 'Use cases' : kind === 'wand' ? 'Wands (deck compiler)' : kind === 'composed' ? 'Composed magic (graphs of spells)' : kind === 'blend' ? 'Blends in tensor space (codec)' : 'Fixture magics';
    for (const e of list) og.append(new Option(e.title, e.id));
    $('entry').append(og);
  }
  for (const w of catalogue.worlds) $('world').append(new Option(w, w));
  for (const a of catalogue.aims) $('aim').append(new Option(a, a));
  $('aim').value = params.get('aim') ?? '';
  $('aim').onchange = () => load();
  for (const c of catalogue.cards) $('cardList').append(new Option(c));
  $('entry').value = params.get('id') ?? catalogue.entries[0].id;
  $('world').value = params.get('world') ?? 'rpg';
  if (params.get('cards')) $('cards').value = params.get('cards').replace(/,/g, ' ');
  $('entry').onchange = () => { $('cards').value = ''; load(); };
  $('world').onchange = () => load();
  $('cardsForm').onsubmit = (ev) => { ev.preventDefault(); load(); };
  $('play').onclick = () => setPlaying(!playing);
  $('scrub').oninput = () => { setPlaying(false); seek(+$('scrub').value); };
  $('stripBtn').onclick = () => drawStrip(true);
  addEventListener('keydown', (ev) => {
    if (ev.target.tagName === 'INPUT' && ev.target.type !== 'range') return;
    if (ev.key === ' ') { ev.preventDefault(); setPlaying(!playing); }
    if (ev.key === 'ArrowRight') seek(Math.min(idx + 1, trace.frames.length - 1));
    if (ev.key === 'ArrowLeft') seek(Math.max(idx - 1, 0));
  });
  await load(params.get('t') !== null ? +params.get('t') : null);
  if (params.get('strip') === '1') drawStrip(true);
}

async function load(atT = null) {
  setPlaying(false);
  const cards = $('cards').value.trim();
  const q = new URLSearchParams({ world: $('world').value });
  if ($('aim').value) q.set('aim', $('aim').value);
  if (cards) q.set('cards', cards.split(/\s+/).join(','));
  else q.set('id', $('entry').value);
  history.replaceState(null, '', `?${q}`);
  $('title').textContent = 'running…';
  const r = await fetch(`/api/trace?${q}`);
  trace = await r.json();
  if (trace.error) { $('title').textContent = trace.error; return; }
  layout();
  trace.graph = layoutGraph(trace.magic);
  info();
  $('scrub').max = String(trace.frames.length - 1);
  const k = atT === null ? trace.frames.length - 1 : nearest(atT);
  seek(k);
  $('strip').height = 0;
}

function nearest(t) {
  let best = 0;
  trace.frames.forEach((f, i) => { if (Math.abs(f.t - t) < Math.abs(trace.frames[best].t - t)) best = i; });
  return best;
}

/** Stack the world's panels vertically in the main canvas. */
function layout() {
  const cv = $('view');
  const W = cv.width;
  const heights = trace.panels.map((p) => {
    const [u0, u1, v0, v1] = p.bounds;
    return Math.min(520, Math.max(160, (W - 16) * (v1 - v0) / (u1 - u0)));
  });
  cv.height = Math.round(heights.reduce((a, b) => a + b + 8, 8));
  let y = 8;
  trace.geoms = trace.panels.map((p, i) => {
    const g = geom(p, 8, y, W - 16, heights[i]);
    y += heights[i] + 8;
    return g;
  });
  $('legend').innerHTML = [
    ...trace.key.map(([c, n]) => `<span><i class="sw" style="background:${c}"></i>${n}</span>`),
    '<span>◯ bounce</span><span>◇ pierce</span><span>✕ end on contact</span><span>○ expired</span><span>★ react fired</span><span>dashed trail: native carrier</span>',
  ].join('');
}

function seek(k) {
  idx = k;
  clockT = trace.frames[k].t;
  $('scrub').value = String(k);
  draw();
}

function setPlaying(on) {
  playing = on && !!trace;
  $('play').textContent = playing ? '❚❚' : '▶';
  if (playing) {
    if (idx >= trace.frames.length - 1) seek(0);
    lastStamp = performance.now();
    requestAnimationFrame(tick);
  }
}

function tick(now) {
  if (!playing) return;
  clockT += ((now - lastStamp) / 1000) * +$('speed').value;
  lastStamp = now;
  let k = idx;
  while (k < trace.frames.length - 1 && trace.frames[k + 1].t <= clockT) k++;
  if (k !== idx) { idx = k; $('scrub').value = String(k); draw(); }
  if (k >= trace.frames.length - 1) return setPlaying(false);
  requestAnimationFrame(tick);
}

function paint(ctx, g, panel, k, opts = {}) {
  const f = trace.frames[k];
  ctx.save();
  ctx.beginPath();
  ctx.rect(g.x, g.y, g.w, g.h);
  ctx.clip();
  ctx.fillStyle = SURFACE;
  ctx.fillRect(g.x, g.y, g.w, g.h);
  drawWorld(ctx, g, panel, f.draw, { detail: !opts.small });
  drawCaster(ctx, g, trace.cast);
  drawMagic(ctx, g, trace, f, f.t, opts);
  ctx.restore();
  drawFrame(ctx, g, panel);
}

function draw() {
  const cv = $('view');
  const ctx = cv.getContext('2d');
  ctx.fillStyle = '#0b1016';
  ctx.fillRect(0, 0, cv.width, cv.height);
  trace.panels.forEach((p, i) => paint(ctx, trace.geoms[i], p, idx));
  $('clock').textContent = `${trace.frames[idx].t.toFixed(2)} s`;
  energy();
  events();
  drawGraph($('graph'), trace, trace.graph, trace.frames[idx], trace.frames[idx].t, pickSpell);
}

/** Scroll the tree to a spell picked in the graph. */
function pickSpell(i) {
  const pre = $('tree');
  const lines = pre.textContent.split('\n');
  const at = lines.findIndex((l) => l.startsWith(`spell ${i} `));
  if (at >= 0) pre.scrollTop = (at / lines.length) * pre.scrollHeight;
}

/** Six moments, side by side per panel, for comparing a run at a glance. */
function drawStrip(show) {
  const cv = $('strip');
  if (!show) { cv.height = 0; return; }
  const N = 6;
  const W = cv.width;
  const cw = (W - 8 * (N + 1)) / N;
  const rows = trace.panels.map((p) => { const [u0, u1, v0, v1] = p.bounds; return Math.max(70, cw * (v1 - v0) / (u1 - u0)); });
  cv.height = Math.round(rows.reduce((a, b) => a + b + 22, 8));
  const ctx = cv.getContext('2d');
  ctx.fillStyle = '#0b1016';
  ctx.fillRect(0, 0, cv.width, cv.height);
  const last = trace.frames.length - 1;
  let y = 8;
  trace.panels.forEach((p, r) => {
    for (let i = 0; i < N; i++) {
      const k = Math.round((i * last) / (N - 1));
      const g = geom(p, 8 + i * (cw + 8), y + 14, cw, rows[r]);
      paint(ctx, g, p, k, { small: true });
      ctx.fillStyle = MUTED;
      ctx.font = '11px system-ui, sans-serif';
      ctx.textAlign = 'left';
      ctx.fillText(`t = ${trace.frames[k].t.toFixed(2)} s`, 8 + i * (cw + 8), y + 10);
    }
    y += rows[r] + 22;
  });
}

function info() {
  const e = trace.entry;
  $('title').textContent = `${e.title} · ${trace.world}`;
  if (!$('aim').value) $('aim').options[0].textContent = `as the example says (${e.aim})`;
  $('what').textContent = e.what;
  $('cardsLine').innerHTML = e.cards ? `Cards: <code>${e.cards.join(' → ')}</code>${e.dropped?.length ? ` <span class="badge bad">dropped: ${e.dropped.join(', ')}</span>` : ''}` : '';
  const r = trace.result;
  const b = trace.cast.budget;
  const m = trace.magic;
  const badges = [
    [`${m.spells.length} spell${m.spells.length === 1 ? '' : 's'}, ${m.links.length} link${m.links.length === 1 ? '' : 's'}`, ''],
    [`delivered ${(100 * r.delivered / b).toFixed(0)}% of ${b}`, ''],
    [r.done ? `finished at ${r.t.toFixed(2)} s` : 'did not finish', r.done ? 'good' : 'bad'],
    [`ledger off by ${r.imbalance.toExponential(1)}`, r.imbalance < 1e-9 ? 'good' : 'bad'],
    ...(r.adapterErrors ? [[`${r.adapterErrors} adapter errors`, 'bad']] : []),
    ...(r.limitHits ? [[`${r.limitHits} limit hits`, 'bad']] : []),
    ...(r.error ? [[r.error, 'bad']] : []),
    [trace.nativeCarriers ? 'world moves carriers natively' : 'Performer moves carriers', ''],
  ];
  $('badges').innerHTML = badges.map(([t, c]) => `<span class="badge ${c}">${t}</span>`).join('');
  $('tree').textContent = treeText(trace.magic);
}

function energy() {
  const f = trace.frames[idx];
  const b = trace.cast.budget;
  const delivered = Object.entries(f.delivered).sort((a, c) => c[1] - a[1]);
  const dissipated = Object.entries(f.dissipated).sort((a, c) => c[1] - a[1]);
  const totalDis = dissipated.reduce((s, [, v]) => s + v, 0);
  const segs = [
    ...delivered.map(([k, v]) => ({ name: signedName(k, Math.sign(f.net[k] ?? 1)), v, c: conceptColor(k, Math.sign(f.net[k] ?? 1)), kind: 'delivered' })),
    { name: 'in flight', v: f.held, c: '#475569', kind: 'held' },
    { name: 'dissipated', v: totalDis, c: '#2b3440', kind: 'dissipated' },
  ].filter((s) => s.v > b * 1e-4);
  const cv = $('energy');
  const ctx = cv.getContext('2d');
  ctx.clearRect(0, 0, cv.width, cv.height);
  let x = 0;
  for (const s of segs) {
    const w = (cv.width * s.v) / b;
    ctx.fillStyle = s.c.startsWith('#') ? s.c : s.c;
    ctx.beginPath();
    ctx.roundRect(x, 4, Math.max(0, w - 2), 22, 3);
    ctx.fill();
    if (w > 46) {
      ctx.fillStyle = s.kind === 'delivered' ? '#0b1016' : INK;
      ctx.font = '11px system-ui, sans-serif';
      ctx.textAlign = 'left';
      ctx.fillText(`${s.name} ${Math.round((100 * s.v) / b)}%`, x + 5, 19);
    }
    x += w;
  }
  $('energyAt').textContent = `at ${f.t.toFixed(2)} s`;
  const pct = (v) => `${((100 * v) / b).toFixed(1)}%`;
  $('energyTable').innerHTML = [
    ...delivered.map(([k, v]) => `<tr><td><i class="sw" style="background:${conceptColor(k, Math.sign(f.net[k] ?? 1))}"></i>delivered as ${signedName(k, Math.sign(f.net[k] ?? 1))}${Math.abs(f.net[k] ?? v) < v - 1e-9 ? ' (both signs)' : ''}</td><td>${pct(v)}</td></tr>`),
    `<tr><td><i class="sw" style="background:#475569"></i>in flight (held)</td><td>${pct(f.held)}</td></tr>`,
    ...dissipated.map(([k, v]) => `<tr><td><i class="sw" style="background:#2b3440"></i>dissipated: ${k}</td><td>${pct(v)}</td></tr>`),
  ].join('');
}

function events() {
  const t = trace.frames[idx].t;
  const list = $('events');
  if (list.dataset.for !== trace.world + trace.entry.id) {
    list.dataset.for = trace.world + trace.entry.id;
    list.innerHTML = trace.events.filter((e) => e.type !== 'arrive').map((e) => {
      const what = e.type === 'activate' ? `activate ${e.role}${e.node?.concepts?.length ? ` (${e.node.concepts.map(([c]) => shortName(c)).join(', ')})` : ''}` : `${e.type}${e.detail ? ` ${e.detail.replace(/[a-z.]+:/g, '')}` : ''}`;
      return `<li data-t="${e.t}">${e.t.toFixed(2)}s · s${e.spell ?? '-'} · ${what}${e.energy !== undefined ? ` · ${e.energy.toFixed(1)}` : ''}</li>`;
    }).join('');
  }
  let lastPast = null;
  for (const li of list.children) {
    const past = +li.dataset.t <= t + 1e-9;
    li.className = past ? 'past' : '';
    if (past) lastPast = li;
  }
  if (lastPast) { lastPast.className = 'past now'; if (playing) lastPast.scrollIntoView({ block: 'nearest' }); }
}

/** A short number: up to 2 decimals, trailing decimal zeros dropped (never the zeros of a whole number). */
const f2 = (x) => {
  const s = Math.abs(x) >= 100 ? x.toFixed(0) : Math.abs(x) >= 10 ? x.toFixed(1) : x.toFixed(2);
  return s.includes('.') ? s.replace(/\.?0+$/, '') : s;
};
const chans = (cs) => cs.map((c) => `${shortName(c.concept)}${c.value < 0 ? '−' : ''}×${f2(c.weight)}`).join(' + ');

function treeText(m) {
  const out = [];
  let at = 0; // the spell being printed
  const node = (n, d) => {
    const pad = '  '.repeat(d);
    const head = `${pad}${n.when !== 'start' || d ? `[${n.when}${n.onset ? ` +${f2(n.onset)}s` : ''}${d ? ` share ${f2(n.share)}` : ''}] ` : ''}`;
    if (n.role === 'emit') out.push(`${head}EMIT ${chans(n.channels)}  r ${f2(n.radius)} m${n.coneCos > -0.9999 ? ` cone ${f2((Math.acos(n.coneCos) * 180) / Math.PI)}°` : ''}${n.duration > 0.001 ? ` over ${f2(n.duration)} s` : ''}${n.growth !== 1 ? ` grow ×${f2(n.growth)}` : ''}`);
    else if (n.role === 'modify') out.push(`${head}MODIFY ${n.channels.map((c) => `${shortName(c.concept)} ${c.value > 0 ? '+' : ''}${f2(c.value)}`).join(', ')}  r ${f2(n.radius)} m for ${f2(n.duration)} s`);
    else if (n.role === 'relay') {
      const wires = (m.links ?? []).filter((l) => l.from.spell === at && l.from.port === n.port).map((l) => `spell ${l.to}${l.weight < 1 ? ` ×${f2(l.weight)}` : ''}`);
      out.push(`${head}RELAY port ${n.port} → ${wires.join(', ') || 'open'}`);
    }
    else if (n.role === 'carrier') {
      const extra = [
        n.bounces ? `bounce ${f2(n.bounces)}` : '', n.pierce ? `pierce ${f2(n.pierce)}` : '', n.steer ? `steer ${f2(n.steer)} → ${n.seek ? shortName(n.seek) : 'caster'}` : '',
        n.fan ? `fan ${f2(n.fan)}` : '', n.accel ? `accel ${f2(n.accel)}` : '', n.gravityScale !== 1 ? `gravity ×${f2(n.gravityScale)}` : '', n.modifiers.length ? `mods ${chans(n.modifiers)}` : '',
      ].filter(Boolean).join(', ');
      out.push(`${head}CARRIER ×${f2(n.count)} at ${f2(n.speed)} m/s for ${f2(n.duration)} s${n.spread ? ` spread ${f2((n.spread * 180) / Math.PI)}°` : ''}${n.yaw ? ` yaw ${f2((n.yaw * 180) / Math.PI)}°` : ''}${n.pitch ? ` pitch ${f2((n.pitch * 180) / Math.PI)}°` : ''}${extra ? `  (${extra})` : ''}`);
      n.children.forEach((c) => node(c, d + 1));
    } else if (n.role === 'react') {
      out.push(`${head}REACT ${n.trigger}${n.sensor ? ` ${shortName(n.sensor)} ${n.polarity > 0 ? '>' : '<'} ${f2(n.threshold)}` : ''} every ${f2(n.cooldown)} s for ${f2(n.duration)} s${n.sweep ? `, aim sweeping ${f2(n.sweep)} rad/s` : ''}, ${f2(n.perFire * 100)}% per fire, r ${f2(n.radius)} m`);
      n.children.forEach((c) => node(c, d + 1));
    }
  };
  m.spells.forEach((s, i) => {
    at = i;
    out.push(`spell ${i}  entry ${f2(m.entry[i] ?? 0)}${s.join ? `  join ${s.join}` : ''}`);
    if (s.root) node(s.root, 1);
    else out.push('  (empty)');
  });
  return out.join('\n');
}

init();
