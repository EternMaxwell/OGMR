// Magic instance graph (`ogmr/0.8`): renders `instances` pointing to shared `defs` and wired via `links`.
import { INK, MUTED, alpha, conceptColor, shortName } from './render.js';

const NS = 'http://www.w3.org/2000/svg';
const W = 92;
const H = 34;
const GX = 16;
const GY = 34;

export function layoutGraph(m) {
  const n = m.instances.length;
  const preds = m.instances.map(() => []);
  for (const l of m.links) preds[l.to].push(l.from.instance);
  const layer = new Array(n).fill(0);
  for (let i = 0; i < n; i++) for (const p of preds[i]) layer[i] = Math.max(layer[i], layer[p] + 1);
  const rows = [];
  for (let i = 0; i < n; i++) (rows[layer[i]] ??= []).push(i);
  const x = new Array(n).fill(0);
  rows.forEach((row) => {
    const key = (i) => (preds[i].length ? preds[i].reduce((s, p) => s + x[p], 0) / preds[i].length : i);
    row.sort((a, b) => key(a) - key(b) || a - b);
    row.forEach((i, k) => (x[i] = k - (row.length - 1) / 2));
  });
  const widest = Math.max(1, ...rows.map((r) => r.length));
  const width = widest * (W + GX) + GX;
  const pos = m.instances.map((_, i) => ({ x: width / 2 + x[i] * (W + GX), y: 18 + layer[i] * (H + GY) }));
  return { pos, width, height: 18 + rows.length * (H + GY) - GY + 16 };
}

function el(tag, attrs = {}, text) {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, String(v));
  if (text !== undefined) e.textContent = text;
  return e;
}

function summary(trace, instIdx) {
  const inst = trace.magic.instances[instIdx];
  const def = trace.magic.defs[inst.spell];
  const info = trace.nodes[`${instIdx}:0`];
  if (!def?.nodes.length || !info) return { word: 'empty', concept: null };
  const concept = info.payload ?? (info.role === 'emit' || info.role === 'modulate' ? info.concepts?.[0]?.[0] : null) ?? null;
  const ports = trace.magic.links.some((l) => l.from.instance === instIdx);
  const word = concept ? `${info.role} ${shortName(concept)}` : ports ? `${info.role} → port` : `${info.role} (${def.nodes.length}n)`;
  return { word, concept };
}

export function drawGraph(svg, trace, layout, frame, t, onPick) {
  const m = trace.magic;
  const b = trace.cast.budget;
  const reached = new Set();
  const carried = new Map();
  for (const e of trace.events) {
    if (e.t > t + 1e-9) break;
    if ((e.type === 'activate' && e.instance !== undefined) || e.type === 'join') reached.add(e.instance);
    if (e.type === 'arrive' && e.from) {
      const k = `${e.from.instance}:${e.from.port}>${e.instance}`;
      carried.set(k, (carried.get(k) ?? 0) + (e.flux ?? 0));
    }
  }
  const acting = new Set();
  const v = frame.view;
  for (const list of [v.carriers, v.emitters, v.modifiers, v.gates ?? [], v.joins]) {
    for (const x of list) acting.add(x.instance);
  }

  svg.replaceChildren();
  svg.setAttribute('viewBox', `0 0 ${layout.width} ${layout.height}`);
  svg.setAttribute('width', String(layout.width));
  svg.setAttribute('height', String(layout.height));
  const P = layout.pos;
  const portsOf = (i) => new Set(m.links.filter((l) => l.from.instance === i).map((l) => l.from.port)).size;

  for (const l of m.links) {
    const a = P[l.from.instance];
    const c = P[l.to];
    const e = carried.get(`${l.from.instance}:${l.from.port}>${l.to}`) ?? 0;
    const lit = e > 0;
    const x0 = a.x + (portsOf(l.from.instance) > 1 ? (l.from.port - (portsOf(l.from.instance) - 1) / 2) * 14 : 0);
    const y0 = a.y + H;
    const mid = (y0 + c.y) / 2;
    const path = el('path', {
      d: `M${x0},${y0} C${x0},${mid} ${c.x},${mid} ${c.x},${c.y}`,
      fill: 'none', stroke: lit ? INK : MUTED, 'stroke-opacity': lit ? 0.9 : 0.35,
      'stroke-width': lit ? 1.2 + 5 * Math.sqrt(e / b) : 1 + 2 * l.weight,
    });
    path.append(el('title', {}, `inst ${l.from.instance} port ${l.from.port} → inst ${l.to}, weight ${+l.weight.toFixed(3)}${lit ? `, carried ${(100 * e / b).toFixed(1)}%` : ''}`));
    svg.append(path);
    if (l.weight < 0.999) {
      const u = 0.75;
      const bx = (1 - u) ** 3 * x0 + 3 * (1 - u) ** 2 * u * x0 + 3 * (1 - u) * u * u * c.x + u ** 3 * c.x;
      const by = (1 - u) ** 3 * y0 + 3 * (1 - u) ** 2 * u * mid + 3 * (1 - u) * u * u * mid + u ** 3 * c.y;
      svg.append(el('text', { x: bx + 3, y: by, fill: MUTED, 'font-size': 8.5 }, `×${+l.weight.toFixed(2)}`));
    }
  }

  m.entry.forEach((w, i) => {
    if (!(w > 0)) return;
    const p = P[i];
    svg.append(el('path', { d: `M${p.x},${p.y - 14} L${p.x},${p.y - 2}`, stroke: INK, 'stroke-width': 1.5 }));
    svg.append(el('path', { d: `M${p.x - 3},${p.y - 6} L${p.x},${p.y - 1} L${p.x + 3},${p.y - 6}`, fill: 'none', stroke: INK, 'stroke-width': 1.5 }));
    if (w < 0.999) svg.append(el('text', { x: p.x + 5, y: p.y - 6, fill: MUTED, 'font-size': 9 }, `${+w.toFixed(2)}`));
  });

  m.instances.forEach((inst, i) => {
    const p = P[i];
    const { word, concept } = summary(trace, i);
    const colour = concept ? conceptColor(concept) : MUTED;
    const g = el('g', { transform: `translate(${p.x - W / 2},${p.y})`, style: 'cursor:pointer' });
    g.append(el('rect', {
      width: W, height: H, rx: 6,
      fill: reached.has(i) ? alpha(colour, acting.has(i) ? 0.55 : 0.28) : '#0b1016',
      stroke: acting.has(i) ? INK : reached.has(i) ? colour : '#3b4c63',
      'stroke-width': acting.has(i) ? 2.2 : 1,
    }));
    g.append(el('text', { x: 6, y: 13, fill: INK, 'font-size': 9.5, 'font-weight': 600 }, `i${i}→d${inst.spell}${inst.join === 'all' ? ' ∧ all' : ''}`));
    g.append(el('text', { x: 6, y: 26, fill: reached.has(i) ? INK : MUTED, 'font-size': 9 }, word.length > 16 ? `${word.slice(0, 15)}…` : word));
    g.append(el('title', {}, `instance ${i} (def ${inst.spell}): ${word}${inst.join === 'all' ? ' [join: all]' : ''}`));
    g.addEventListener('click', () => onPick?.(inst.spell));
    svg.append(g);
  });
}
