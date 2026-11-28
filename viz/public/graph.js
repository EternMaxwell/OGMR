// The magic as a graph of spells: spells in layers by depth (entry spells on top), links from ports
// to spells. At each moment of the run it shows which spells have been reached, which are acting,
// and how much energy each link has carried.
import { INK, MUTED, alpha, conceptColor, shortName } from './render.js';

const NS = 'http://www.w3.org/2000/svg';
const W = 78;
const H = 30;
const GX = 16;
const GY = 34;

/** Layer = longest path from a spell without incoming links; order in a layer by the mean x of its sources. */
export function layoutGraph(m) {
  const n = m.spells.length;
  const preds = m.spells.map(() => []);
  for (const l of m.links) preds[l.to].push(l.from.spell);
  const layer = new Array(n).fill(0);
  for (let i = 0; i < n; i++) for (const p of preds[i]) layer[i] = Math.max(layer[i], layer[p] + 1); // links point forward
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
  const pos = m.spells.map((_, i) => ({ x: width / 2 + x[i] * (W + GX), y: 18 + layer[i] * (H + GY) }));
  return { pos, width, height: 18 + rows.length * (H + GY) - GY + 16 };
}

function el(tag, attrs = {}, text) {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, String(v));
  if (text !== undefined) e.textContent = text;
  return e;
}

/** A spell's one-word summary and the concept it is about, from the trace's node info. */
function summary(trace, i) {
  const s = trace.magic.spells[i];
  const info = trace.nodes[`${i}:0`];
  if (!s?.root || !info) return { word: 'empty', concept: null };
  const concept = info.payload ?? (info.role === 'emit' || info.role === 'modify' ? info.concepts?.[0]?.[0] : null) ?? null;
  const ports = trace.magic.links.some((l) => l.from.spell === i);
  const word = concept ? `${info.role} ${shortName(concept)}` : ports ? `${info.role} → link` : info.role;
  return { word, concept };
}

/**
 * Draw the graph at time t: reached spells are filled with their concept's colour, acting ones get a
 * bright ring, and each link thickens with the energy it has carried so far.
 */
export function drawGraph(svg, trace, layout, frame, t, onPick) {
  const m = trace.magic;
  const b = trace.cast.budget;
  const reached = new Set();
  const carried = new Map();
  for (const e of trace.events) {
    if (e.t > t + 1e-9) break;
    if ((e.type === 'activate' && e.slot === 0) || e.type === 'join') reached.add(e.spell);
    if (e.type === 'arrive' && e.from) {
      const k = `${e.from.spell}:${e.from.port}>${e.spell}`;
      carried.set(k, (carried.get(k) ?? 0) + e.energy);
    }
  }
  const acting = new Set();
  const v = frame.view;
  for (const list of [v.carriers, v.emitters, v.modifiers, v.reacts, v.joins]) for (const x of list) acting.add(x.spell);

  svg.replaceChildren();
  svg.setAttribute('viewBox', `0 0 ${layout.width} ${layout.height}`);
  svg.setAttribute('width', String(layout.width));
  svg.setAttribute('height', String(layout.height));
  const P = layout.pos;
  const portsOf = (i) => new Set(m.links.filter((l) => l.from.spell === i).map((l) => l.from.port)).size;

  // Links: from the bottom of the source to the top of the target.
  for (const l of m.links) {
    const a = P[l.from.spell];
    const c = P[l.to];
    const e = carried.get(`${l.from.spell}:${l.from.port}>${l.to}`) ?? 0;
    const lit = e > 0;
    const x0 = a.x + (portsOf(l.from.spell) > 1 ? (l.from.port - (portsOf(l.from.spell) - 1) / 2) * 12 : 0);
    const y0 = a.y + H;
    const mid = (y0 + c.y) / 2;
    const path = el('path', {
      d: `M${x0},${y0} C${x0},${mid} ${c.x},${mid} ${c.x},${c.y}`,
      fill: 'none', stroke: lit ? INK : MUTED, 'stroke-opacity': lit ? 0.9 : 0.35,
      'stroke-width': lit ? 1.2 + 5 * Math.sqrt(e / b) : 1 + 2 * l.weight,
    });
    path.append(el('title', {}, `spell ${l.from.spell} port ${l.from.port} → spell ${l.to}, weight ${+l.weight.toFixed(3)}${lit ? `, carried ${(100 * e / b).toFixed(1)}% of the cast` : ''}`));
    svg.append(path);
    if (l.weight < 0.999) {
      // Three quarters of the way along the curve, so a fan-out's labels spread out with its targets.
      const u = 0.75;
      const bx = (1 - u) ** 3 * x0 + 3 * (1 - u) ** 2 * u * x0 + 3 * (1 - u) * u * u * c.x + u ** 3 * c.x;
      const by = (1 - u) ** 3 * y0 + 3 * (1 - u) ** 2 * u * mid + 3 * (1 - u) * u * u * mid + u ** 3 * c.y;
      svg.append(el('text', { x: bx + 3, y: by, fill: MUTED, 'font-size': 8.5 }, `×${+l.weight.toFixed(2)}`));
    }
  }

  // Entry arrows.
  m.entry.forEach((w, i) => {
    if (!(w > 0)) return;
    const p = P[i];
    svg.append(el('path', { d: `M${p.x},${p.y - 14} L${p.x},${p.y - 2}`, stroke: INK, 'stroke-width': 1.5 }));
    svg.append(el('path', { d: `M${p.x - 3},${p.y - 6} L${p.x},${p.y - 1} L${p.x + 3},${p.y - 6}`, fill: 'none', stroke: INK, 'stroke-width': 1.5 }));
    if (w < 0.999) svg.append(el('text', { x: p.x + 5, y: p.y - 6, fill: MUTED, 'font-size': 9 }, `${+w.toFixed(2)}`));
  });

  // Spells.
  m.spells.forEach((s, i) => {
    const p = P[i];
    const { word, concept } = summary(trace, i);
    const colour = concept ? conceptColor(concept) : MUTED;
    const g = el('g', { transform: `translate(${p.x - W / 2},${p.y})`, style: 'cursor:pointer' });
    g.append(el('rect', {
      width: W, height: H, rx: 6,
      fill: reached.has(i) ? alpha(colour, acting.has(i) ? 0.55 : 0.28) : '#0b1016',
      stroke: acting.has(i) ? INK : reached.has(i) ? colour : '#3b4c63', 'stroke-width': acting.has(i) ? 2.2 : 1,
    }));
    g.append(el('text', { x: 6, y: 12, fill: INK, 'font-size': 10, 'font-weight': 600 }, `s${i}${s.join === 'all' ? ' ∧ all' : ''}`));
    g.append(el('text', { x: 6, y: 24, fill: reached.has(i) ? INK : MUTED, 'font-size': 9.5 }, word.length > 14 ? `${word.slice(0, 13)}…` : word));
    g.append(el('title', {}, `spell ${i}: ${word}${s.join === 'all' ? ' (waits for every incoming link)' : ''}${m.entry[i] > 0 ? `, entry ${+m.entry[i].toFixed(3)}` : ''}`));
    g.addEventListener('click', () => onPick?.(i));
    svg.append(g);
  });
}
