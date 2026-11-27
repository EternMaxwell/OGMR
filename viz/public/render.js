// Shared drawing for the OGMR viewer: world drawables, the magic in flight, trails and event markers.
// Everything arrives in world metres; a panel projects axis u to the right and axis v upward.

export const SURFACE = '#0f141b';
export const INK = '#e6edf3';
export const MUTED = '#8b98a5';

/** Concept colours carry meaning (heat is orange, frost is pale blue), so they are fixed by name. */
const CONCEPT = {
  heat: '#ff7a1a', thermal: '#ff7a1a', burn: '#ff7a1a', scorching: '#ff7a1a', burning: '#ff7a1a',
  frost: '#7dd3fc', frozen: '#7dd3fc',
  kinetic: '#e5e7eb', force: '#e5e7eb',
  cohesion: '#c2956b', breakage: '#c2956b',
  liquid: '#3b82f6', solid: '#9ca3af', granular: '#d6b26b',
  gravity: '#a78bfa', lift: '#a78bfa', drag: '#94a3b8',
  electricity: '#facc15', poison: '#4ade80', healing: '#f472b6', vigor: '#f472b6', radiance: '#fef3c7',
  oil: '#b45309', acid: '#bef264', fear: '#c084fc', afraid: '#c084fc', haste: '#22d3ee',
  creature: '#84cc16', wave: '#f0abfc', orbit: '#f0abfc',
};
export const shortName = (ref) => (ref ? String(ref).slice(String(ref).indexOf(':') + 1) : '');
/** Colours and words for a concept delivered with a negative amount, where the sign changes its meaning. */
const NEGATIVE = { heat: ['#7dd3fc', 'cooling'], thermal: ['#7dd3fc', 'cooling'], burn: ['#7dd3fc', 'cooling'], breakage: ['#86efac', 'repair'], gravity: ['#c4b5fd', 'lighter gravity'], lift: ['#c4b5fd', 'sinking'] };
const POSITIVE = { cohesion: ['#86efac', 'repair'] };
export function conceptColor(ref, sign = 1) {
  const n = shortName(ref);
  const over = (sign < 0 ? NEGATIVE : POSITIVE)[n];
  if (over) return over[0];
  if (n === 'cohesion') return '#c2956b'; // negative cohesion: structural damage
  if (CONCEPT[n]) return CONCEPT[n];
  let h = 0;
  for (const ch of n) h = (h * 31 + ch.charCodeAt(0)) >>> 0;
  return `hsl(${h % 360} 70% 65%)`;
}

/** A concept's name with what its sign means: "heat" or "cooling", "cohesion damage" or "repair". */
export function signedName(ref, sign = 1) {
  const n = shortName(ref);
  const over = (sign < 0 ? NEGATIVE : POSITIVE)[n];
  if (over) return `${over[1]} (${sign < 0 ? '−' : '+'}${n})`;
  if (n === 'cohesion' && sign < 0) return 'damage (−cohesion)';
  return sign < 0 ? `−${n}` : n;
}

export function alpha(hex, a) {
  if (hex.startsWith('hsl')) return hex.replace(')', ` / ${a})`);
  const n = parseInt(hex.slice(1), 16);
  return `rgba(${(n >> 16) & 255},${(n >> 8) & 255},${n & 255},${a})`;
}

/** Fit a panel's bounds into a pixel rectangle with one uniform scale. */
export function geom(panel, x, y, w, h) {
  const [u0, u1, v0, v1] = panel.bounds;
  const s = Math.min(w / (u1 - u0), h / (v1 - v0));
  const ox = x + (w - s * (u1 - u0)) / 2;
  const oy = y + (h - s * (v1 - v0)) / 2;
  return {
    s, x: ox, y: oy, w: s * (u1 - u0), h: s * (v1 - v0),
    px: (p) => [ox + (p[panel.u] - u0) * s, oy + (v1 - p[panel.v]) * s],
    pu: (u) => ox + (u - u0) * s,
    pv: (v) => oy + (v1 - v) * s,
    dir: (d) => [d[panel.u], -d[panel.v]],
  };
}

function hull(pts) {
  const p = [...pts].sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const cross = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]);
  const lo = [];
  for (const q of p) {
    while (lo.length >= 2 && cross(lo.at(-2), lo.at(-1), q) <= 0) lo.pop();
    lo.push(q);
  }
  const up = [];
  for (const q of p.reverse()) {
    while (up.length >= 2 && cross(up.at(-2), up.at(-1), q) <= 0) up.pop();
    up.push(q);
  }
  return lo.slice(0, -1).concat(up.slice(0, -1));
}

function shade(hex, k) {
  const n = parseInt(hex.slice(1), 16);
  const f = (c) => Math.round(Math.max(0, Math.min(255, c * k)));
  return `rgb(${f((n >> 16) & 255)},${f((n >> 8) & 255)},${f(n & 255)})`;
}

/** Draw the world. `ghost` draws it faint (the starting state under the final one). */
export function drawWorld(ctx, g, panel, drawables, opts = {}) {
  const ghost = !!opts.ghost;
  const detail = opts.detail !== false;
  ctx.save();
  ctx.globalAlpha = ghost ? 0.28 : 1;
  for (const d of drawables) {
    if (d.k === 'grid2') {
      const c = d.cell * g.s;
      for (let j = 0; j < d.h; j++)
        for (let i = 0; i < d.w; i++) {
          const m = d.data.charCodeAt(j * d.w + i) - 48;
          const x = g.pu(d.o[0] + i * d.cell);
          const y = g.pv(d.o[1] + (j + 1) * d.cell);
          if (m > 0 && d.pal[m]) {
            ctx.fillStyle = d.pal[m];
            ctx.fillRect(x, y, c + 0.5, c + 0.5);
          }
          if (d.heat && !ghost) {
            const hl = d.heat.charCodeAt(j * d.w + i) - 48;
            if (hl > 0) {
              ctx.fillStyle = `rgba(255,90,26,${0.12 + 0.07 * hl})`;
              ctx.fillRect(x, y, c + 0.5, c + 0.5);
            }
          }
        }
    } else if (d.k === 'vox') {
      const [nx, ny, nz] = d.n;
      const at = (x, y, z) => d.data.charCodeAt(x + nx * (y + ny * z)) - 48;
      const mark = (x, y, z) => d.marks && d.marks.charCodeAt(x + nx * (y + ny * z)) === 49;
      const c = d.cell * g.s;
      const depthAxis = 3 - panel.u - panel.v; // 1 (y) for the side view, 2 (z) for the top view
      const [A, B, D] = [d.n[panel.u], d.n[panel.v], d.n[depthAxis]];
      for (let a = 0; a < A; a++)
        for (let b = 0; b < B; b++) {
          let hit = -1;
          let depth = 0;
          for (let k = 0; k < D; k++) {
            const kk = depthAxis === 2 ? D - 1 - k : k; // top view looks down from the highest z
            const xyz = [0, 0, 0];
            xyz[panel.u] = a;
            xyz[panel.v] = b;
            xyz[depthAxis] = kk;
            const m = at(...xyz);
            if (m > 0) {
              hit = m;
              depth = k / Math.max(1, D - 1);
              if (mark(...xyz) && !ghost) {
                ctx.strokeStyle = '#f97316';
              }
              break;
            }
          }
          if (hit <= 0) continue;
          const x = g.pu(d.o[panel.u] + a * d.cell);
          const y = g.pv(d.o[panel.v] + (b + 1) * d.cell);
          ctx.fillStyle = shade(d.pal[hit], 1.1 - 0.55 * depth);
          ctx.fillRect(x, y, c - 0.6, c - 0.6);
        }
      if (!ghost && d.marks)
        for (let i = 0; i < d.marks.length; i++) {
          if (d.marks.charCodeAt(i) !== 49 || d.data.charCodeAt(i) === 48) continue;
          const xyz = [i % nx, Math.floor(i / nx) % ny, Math.floor(i / (nx * ny))];
          ctx.strokeStyle = 'rgba(249,115,22,0.9)';
          ctx.lineWidth = 1.5;
          ctx.strokeRect(g.pu(xyz[panel.u]) + 1, g.pv(xyz[panel.v] + 1) + 1, c - 2.6, c - 2.6);
        }
    } else if (d.k === 'solid') {
      const h = hull(d.pts.map((p) => g.px(p)));
      ctx.beginPath();
      h.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y)));
      ctx.closePath();
      ctx.fillStyle = d.c;
      ctx.fill();
      ctx.strokeStyle = 'rgba(0,0,0,0.5)';
      ctx.lineWidth = 1;
      ctx.stroke();
      if (detail && !ghost && d.hp !== undefined && d.hp < 0.999) bar(ctx, h, d.hp);
    } else if (d.k === 'ball') {
      const [x, y] = g.px(d.p);
      const r = Math.max(2, d.r * g.s);
      ctx.beginPath();
      ctx.arc(x, y, r, 0, Math.PI * 2);
      ctx.fillStyle = d.c;
      ctx.fill();
      if (detail && !ghost) {
        if (d.hp !== undefined && d.hp < 0.999) {
          ctx.fillStyle = '#111827';
          ctx.fillRect(x - r, y - r - 6, 2 * r, 3);
          ctx.fillStyle = d.hp > 0.5 ? '#4ade80' : d.hp > 0.2 ? '#facc15' : '#ef4444';
          ctx.fillRect(x - r, y - r - 6, 2 * r * Math.max(0, d.hp), 3);
        }
        if (d.tags && d.tags.length) {
          ctx.font = '10px system-ui, sans-serif';
          ctx.fillStyle = INK;
          ctx.textAlign = 'center';
          ctx.fillText(d.tags.join(', '), x, y + r + 11);
        }
      }
    } else if (d.k === 'zone') {
      const [x, y] = g.px(d.p);
      ctx.beginPath();
      ctx.arc(x, y, d.r * g.s, 0, Math.PI * 2);
      ctx.fillStyle = alpha(d.c, 0.1);
      ctx.fill();
      ctx.setLineDash([4, 3]);
      ctx.strokeStyle = d.c;
      ctx.lineWidth = 1.5;
      ctx.stroke();
      ctx.setLineDash([]);
      if (detail && !ghost) {
        ctx.font = '10px system-ui, sans-serif';
        ctx.fillStyle = INK;
        ctx.textAlign = 'center';
        ctx.fillText(d.label, x, y - d.r * g.s - 4);
      }
    }
  }
  ctx.restore();
}

function bar(ctx, h, hp) {
  const xs = h.map((p) => p[0]);
  const ys = h.map((p) => p[1]);
  const x0 = Math.min(...xs);
  const w = Math.max(...xs) - x0;
  const y0 = Math.min(...ys) - 5;
  ctx.fillStyle = '#111827';
  ctx.fillRect(x0, y0, w, 3);
  ctx.fillStyle = hp > 0.5 ? '#4ade80' : hp > 0.2 ? '#facc15' : '#ef4444';
  ctx.fillRect(x0, y0, w * Math.max(0, hp), 3);
}

/** A disc or a cone (coneCos > -1) of the given radius around a point, pointing along forward. */
export function region(ctx, g, p, forward, radius, coneCos, fill, stroke, dash) {
  const [x, y] = g.px(p);
  const r = Math.max(1.5, radius * g.s);
  ctx.beginPath();
  if (coneCos > -0.999 && forward) {
    const [fx, fy] = g.dir(forward);
    const a = Math.atan2(fy, fx);
    const half = Math.acos(Math.max(-1, Math.min(1, coneCos)));
    ctx.moveTo(x, y);
    ctx.arc(x, y, r, a - half, a + half);
    ctx.closePath();
  } else ctx.arc(x, y, r, 0, Math.PI * 2);
  if (fill) {
    ctx.fillStyle = fill;
    ctx.fill();
  }
  if (stroke) {
    if (dash) ctx.setLineDash(dash);
    ctx.strokeStyle = stroke;
    ctx.lineWidth = 1.5;
    ctx.stroke();
    ctx.setLineDash([]);
  }
}

const INSTANT = 1e-3;

/** Carrier trails up to time t, keyed by carrier id, coloured by the carrier node's payload. */
export function trails(trace, t) {
  const out = new Map();
  const get = (id, spell, slot, native) => {
    let tr = out.get(id);
    if (!tr) {
      const info = trace.nodes[`${spell}:${slot}`];
      tr = { at: [], color: info && info.payload ? conceptColor(info.payload) : INK, native };
      out.set(id, tr);
    }
    return tr;
  };
  for (const f of trace.frames) {
    if (f.t > t + 1e-9) break;
    for (const c of f.view.carriers) get(c.id, c.spell, c.slot, c.native).at.push([f.t, c.pos]);
  }
  // Spawns, contacts and ends fall between recorded frames: put them on the trail in time order.
  for (const e of trace.events) {
    if (e.t > t + 1e-9) break;
    if ((e.type === 'carrier-spawn' || e.type === 'carrier-end' || e.type === 'carrier-contact') && e.pos && e.id !== undefined)
      get(e.id, e.spell, e.slot, e.detail === 'native').at.push([e.t - 1e-6, e.pos]); // during the tick, before its frame
  }
  for (const tr of out.values()) tr.pts = tr.at.sort((a, b) => a[0] - b[0]).map((x) => x[1]);
  return out;
}

/** The magic at time t: trails, live carriers / emitters / modifiers / reacts / joins, and event markers. */
export function drawMagic(ctx, g, trace, frame, t, opts = {}) {
  const small = !!opts.small;
  ctx.save();
  // Trails.
  for (const tr of trails(trace, t).values()) {
    if (tr.pts.length < 2) continue;
    ctx.beginPath();
    tr.pts.forEach((p, i) => {
      const [x, y] = g.px(p);
      i ? ctx.lineTo(x, y) : ctx.moveTo(x, y);
    });
    ctx.strokeStyle = alpha(tr.color.startsWith('#') ? tr.color : '#e6edf3', 0.75);
    ctx.lineWidth = small ? 1.2 : 2;
    if (tr.native) ctx.setLineDash([5, 3]);
    ctx.stroke();
    ctx.setLineDash([]);
  }
  // Flashes of instant emits and markers of events so far.
  for (const e of trace.events) {
    if (e.t > t + 1e-9) break;
    if (!e.pos) continue;
    const age = t - e.t;
    const [x, y] = g.px(e.pos);
    if (e.type === 'activate' && e.role === 'emit' && e.node && (e.node.duration ?? 0) <= INSTANT) {
      const col = conceptColor(e.node.concepts?.[0]?.[0], Math.sign(e.node.concepts?.[0]?.[1] ?? 1));
      const fresh = Math.max(0, 1 - age / 0.5);
      region(ctx, g, e.pos, e.forward, e.node.radius, e.node.coneCos, alpha(col.startsWith('#') ? col : '#ffffff', 0.08 + 0.35 * fresh), alpha(col.startsWith('#') ? col : '#ffffff', 0.35 + 0.5 * fresh), fresh > 0 ? null : [2, 3]);
    } else if (e.type === 'carrier-contact') {
      ctx.strokeStyle = e.detail === 'pierce' ? '#22d3ee' : '#facc15';
      ctx.lineWidth = 2;
      ctx.beginPath();
      if (e.detail === 'pierce') {
        ctx.moveTo(x, y - 5); ctx.lineTo(x + 5, y); ctx.lineTo(x, y + 5); ctx.lineTo(x - 5, y); ctx.closePath();
      } else ctx.arc(x, y, 5, 0, Math.PI * 2);
      ctx.stroke();
    } else if (e.type === 'carrier-end') {
      ctx.strokeStyle = e.detail === 'expire' ? MUTED : '#ffffff';
      ctx.lineWidth = 2;
      ctx.beginPath();
      if (e.detail === 'expire') ctx.arc(x, y, 3.5, 0, Math.PI * 2);
      else { ctx.moveTo(x - 4, y - 4); ctx.lineTo(x + 4, y + 4); ctx.moveTo(x + 4, y - 4); ctx.lineTo(x - 4, y + 4); }
      ctx.stroke();
    } else if (e.type === 'fire') {
      star(ctx, x, y, small ? 4 : 6, '#fde68a');
    } else if (e.type === 'join') {
      ctx.strokeStyle = '#fde68a';
      ctx.lineWidth = 2;
      ctx.strokeRect(x - 5, y - 5, 10, 10);
    }
  }
  if (frame) {
    const v = frame.view;
    for (const em of v.emitters) {
      const col = conceptColor(em.parts[0]?.concept, em.parts[0]?.sign);
      const c = col.startsWith('#') ? col : '#ffffff';
      region(ctx, g, em.pos, em.forward, em.radius, em.coneCos, alpha(c, 0.22), alpha(c, 0.9), em.emulated ? [6, 3] : null);
    }
    for (const m of v.modifiers) {
      const col = conceptColor(m.concept);
      const c = col.startsWith('#') ? col : '#ffffff';
      region(ctx, g, m.pos, m.forward, m.radius, m.coneCos, alpha(c, 0.1), c, [6, 4]);
      if (!small) label(ctx, g, m.pos, m.radius, `${shortName(m.concept)} ${m.strength > 0 ? '+' : ''}${m.strength.toFixed(2)}`);
    }
    for (const r of v.reacts) {
      const [x, y] = g.px(r.pos);
      region(ctx, g, r.pos, r.forward, r.radius, r.coneCos, null, alpha('#fde68a', 0.7), [2, 3]);
      ctx.beginPath();
      ctx.arc(x, y, 9, -Math.PI / 2, -Math.PI / 2 + 2 * Math.PI * r.ready);
      ctx.strokeStyle = '#fde68a';
      ctx.lineWidth = 3;
      ctx.stroke();
      if (!small) label(ctx, g, r.pos, r.radius, `react: ${r.trigger}`);
    }
    for (const j of v.joins) {
      const [x, y] = g.px(j.pos);
      ctx.strokeStyle = '#fde68a';
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.moveTo(x, y - 7); ctx.lineTo(x + 7, y); ctx.lineTo(x, y + 7); ctx.lineTo(x - 7, y); ctx.closePath();
      ctx.stroke();
    }
    for (const c of v.carriers) {
      const [x, y] = g.px(c.pos);
      const info = trace.nodes[`${c.spell}:${c.slot}`];
      const col = info && info.payload ? conceptColor(info.payload) : '#ffffff';
      const r = Math.max(small ? 2.5 : 3.5, c.radius * g.s);
      ctx.beginPath();
      ctx.arc(x, y, r + 3, 0, Math.PI * 2);
      ctx.fillStyle = alpha(col.startsWith('#') ? col : '#ffffff', 0.25);
      ctx.fill();
      ctx.beginPath();
      ctx.arc(x, y, r, 0, Math.PI * 2);
      ctx.fillStyle = col;
      ctx.fill();
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth = 1;
      ctx.stroke();
    }
  }
  ctx.restore();
}

function label(ctx, g, p, radius, text) {
  const [x, y] = g.px(p);
  ctx.font = '10px system-ui, sans-serif';
  ctx.fillStyle = INK;
  ctx.textAlign = 'center';
  ctx.fillText(text, x, y - Math.max(8, radius * g.s) - 4);
}

function star(ctx, x, y, r, color) {
  ctx.beginPath();
  for (let i = 0; i < 10; i++) {
    const a = -Math.PI / 2 + (i * Math.PI) / 5;
    const rr = i % 2 ? r * 0.45 : r;
    i ? ctx.lineTo(x + rr * Math.cos(a), y + rr * Math.sin(a)) : ctx.moveTo(x + rr * Math.cos(a), y + rr * Math.sin(a));
  }
  ctx.closePath();
  ctx.fillStyle = color;
  ctx.fill();
}

/** The caster: a small figure at the cast origin with an arrow along the aim. */
export function drawCaster(ctx, g, cast) {
  const [x, y] = g.px(cast.origin);
  const [fx, fy] = g.dir(cast.forward);
  const l = Math.hypot(fx, fy);
  ctx.save();
  ctx.strokeStyle = INK;
  ctx.fillStyle = INK;
  ctx.lineWidth = 1.5;
  ctx.beginPath();
  ctx.arc(x, y, 4, 0, Math.PI * 2);
  ctx.stroke();
  if (l > 1e-6) {
    const ux = fx / l;
    const uy = fy / l;
    ctx.beginPath();
    ctx.moveTo(x + ux * 6, y + uy * 6);
    ctx.lineTo(x + ux * 16, y + uy * 16);
    ctx.stroke();
    ctx.beginPath();
    ctx.moveTo(x + ux * 19, y + uy * 19);
    ctx.lineTo(x + ux * 14 - uy * 3.5, y + uy * 14 + ux * 3.5);
    ctx.lineTo(x + ux * 14 + uy * 3.5, y + uy * 14 - ux * 3.5);
    ctx.closePath();
    ctx.fill();
  }
  ctx.restore();
}

/** Ground line and a 1 m scale bar, so sizes read in metres. */
export function drawFrame(ctx, g, panel) {
  ctx.save();
  ctx.strokeStyle = '#2a3441';
  ctx.lineWidth = 1;
  ctx.strokeRect(g.x + 0.5, g.y + 0.5, g.w - 1, g.h - 1);
  if (panel.v === 2 || panel.name === 'side') {
    ctx.strokeStyle = '#3b4756';
    ctx.beginPath();
    ctx.moveTo(g.x, g.pv(0));
    ctx.lineTo(g.x + g.w, g.pv(0));
    ctx.stroke();
  }
  const m = g.s;
  ctx.fillStyle = MUTED;
  ctx.fillRect(g.x + 8, g.y + g.h - 10, m, 2);
  ctx.font = '10px system-ui, sans-serif';
  ctx.textAlign = 'left';
  ctx.fillText('1 m', g.x + 12 + m, g.y + g.h - 6);
  ctx.fillText(panel.name, g.x + 8, g.y + 14);
  ctx.restore();
}
