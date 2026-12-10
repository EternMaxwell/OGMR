// Shared drawing for the OGMR 0013 Interactive Game Sandbox & Overview Matrix:
// supports all 6 spatial worlds (2D/3D) AND both native 0D graph worlds (`social` & `occult`).

export const SURFACE = '#0d1117';
export const INK = '#e6edf3';
export const MUTED = '#8b98a5';

const CONCEPT = {
  // physical / wand / frostfire / voxel
  heat: '#ff7a1a', thermal: '#ff7a1a', burn: '#ff7a1a', scorching: '#ff7a1a', burning: '#ff7a1a',
  frost: '#7dd3fc', frozen: '#7dd3fc',
  kinetic: '#e5e7eb', force: '#e5e7eb',
  cohesion: '#c2956b', breakage: '#c2956b',
  liquid: '#3b82f6', solid: '#9ca3af', granular: '#d6b26b',
  gravity: '#a78bfa', lift: '#a78bfa', drag: '#94a3b8',
  electricity: '#facc15', poison: '#4ade80', toxic: '#22c55e', healing: '#f472b6', vigor: '#f472b6', radiance: '#fef3c7',
  freeze: '#67e8f9', slime: '#84cc16', glue: '#f5f5f4', lava: '#fb923c', gunpowder: '#a1a1aa', blood: '#dc2626',
  oil: '#b45309', alcohol: '#fbbf24', acid: '#bef264', cement: '#cbd5e1', gold: '#eab308', smoke: '#94a3b8', swamp: '#65a30d',
  curse: '#a855f7', charm: '#f472b6', polymorph: '#ec4899', teleport: '#38bdf8', shield: '#22d3ee', vision: '#fde047',
  transmute: '#c084fc', 'convert-spell': '#818cf8',
  fear: '#c084fc', afraid: '#c084fc', haste: '#22d3ee',
  creature: '#84cc16', wave: '#f0abfc', orbit: '#f0abfc', 'true-orbit': '#e879f9', 'ping-pong': '#38bdf8', spiral: '#e879f9',
  phase: '#67e8f9', 'float-arc': '#7dd3fc', 'arc-link': '#facc15', recoil: '#fb7185', 'motion-trigger': '#34d399',
  // social (0D)
  rumor: '#f97316', attention: '#facc15', trust: '#34d399', reputation: '#38bdf8', influence: '#f472b6',
  silence: '#94a3b8', amplify: '#fde047', viral: '#fb923c', stealth: '#818cf8', echo: '#2dd4bf',
  // occult (0D)
  spirit: '#38bdf8', corruption: '#f43f5e', resonance: '#c084fc', omen: '#facc15', vitality: '#4ade80',
  'ward-seal': '#22d3ee', conceal: '#a78bfa', sympathy: '#f472b6', 'fate-tether': '#fb7185', 'hex-drift': '#e879f9',
};

export const shortName = (ref) => (ref ? String(ref).slice(String(ref).indexOf(':') + 1) : '');

const NEGATIVE = {
  heat: ['#7dd3fc', 'cooling'],
  thermal: ['#7dd3fc', 'cooling'],
  burn: ['#7dd3fc', 'cooling'],
  breakage: ['#86efac', 'repair'],
  gravity: ['#c4b5fd', 'lighter gravity'],
  lift: ['#c4b5fd', 'sinking'],
  corruption: ['#4ade80', 'purification'],
  trust: ['#f43f5e', 'distrust'],
  reputation: ['#fb7185', 'scandal'],
  fear: ['#34d399', 'calm'],
  vitality: ['#f43f5e', 'drain'],
};
const POSITIVE = { cohesion: ['#86efac', 'repair'] };

export function conceptColor(ref, sign = 1) {
  const n = shortName(ref);
  const over = (sign < 0 ? NEGATIVE : POSITIVE)[n];
  if (over) return over[0];
  if (n === 'cohesion') return '#c2956b';
  if (CONCEPT[n]) return CONCEPT[n];
  let h = 0;
  for (const ch of n) h = (h * 31 + ch.charCodeAt(0)) >>> 0;
  return `hsl(${h % 360} 70% 65%)`;
}

export function signedName(ref, sign = 1) {
  const n = shortName(ref);
  const over = (sign < 0 ? NEGATIVE : POSITIVE)[n];
  if (over) return `${over[1]} (${sign < 0 ? '−' : '+'}${n})`;
  if (n === 'cohesion' && sign < 0) return 'damage (−cohesion)';
  return sign < 0 ? `−${n}` : n;
}

export function alpha(hex, a) {
  if (!hex) return `rgba(230,237,243,${a})`;
  if (hex.startsWith('hsl')) return hex.replace(')', ` / ${a})`);
  const n = parseInt(hex.slice(1), 16);
  return `rgba(${(n >> 16) & 255},${(n >> 8) & 255},${n & 255},${a})`;
}

export function geom(panel, x, y, w, h) {
  const [u0, u1, v0, v1] = panel.bounds;
  if (panel.isGraph) {
    const padX = Math.min(52, Math.max(26, w * 0.08));
    const padY = Math.min(46, Math.max(28, h * 0.1));
    const gw = Math.max(40, w - 2 * padX);
    const gh = Math.max(40, h - 2 * padY);
    return {
      s: Math.min(gw, gh),
      x, y, w, h, isGraph: true,
      px: (p) => [x + padX + (p[0] - u0) * gw / (u1 - u0), y + padY + (v1 - p[1]) * gh / (v1 - v0)],
      pu: (u) => x + padX + (u - u0) * gw / (u1 - u0),
      pv: (v) => y + padY + (v1 - v) * gh / (v1 - v0),
      unpx: (cx, cy) => [u0 + ((cx - x - padX) / gw) * (u1 - u0), v1 - ((cy - y - padY) / gh) * (v1 - v0)],
      dir: (d) => [d[0], -d[1]],
    };
  }
  const s = Math.min(w / (u1 - u0), h / (v1 - v0));
  const ox = x + (w - s * (u1 - u0)) / 2;
  const oy = y + (h - s * (v1 - v0)) / 2;
  return {
    s, x: ox, y: oy, w: s * (u1 - u0), h: s * (v1 - v0), isGraph: false,
    px: (p) => [ox + (p[panel.u] - u0) * s, oy + (v1 - p[panel.v]) * s],
    pu: (u) => ox + (u - u0) * s,
    pv: (v) => oy + (v1 - v) * s,
    unpx: (cx, cy) => [u0 + (cx - ox) / s, v1 - (cy - oy) / s],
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

export function drawWorld(ctx, g, panel, drawables, opts = {}) {
  const ghost = !!opts.ghost;
  const detail = opts.detail !== false;
  ctx.save();
  ctx.globalAlpha = ghost ? 0.28 : 1;
  for (const d of drawables) {
    if (d.k === 'graph0d') {
      drawGraph0D(ctx, g, d, { ghost, detail, castActorId: opts.castActorId, hoverActorId: opts.hoverActorId, now: opts.now });
    } else if (d.k === 'grid2') {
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
      const c = d.cell * g.s;
      const depthAxis = 3 - panel.u - panel.v;
      const [A, B, D] = [d.n[panel.u], d.n[panel.v], d.n[depthAxis]];
      for (let a = 0; a < A; a++)
        for (let b = 0; b < B; b++) {
          let hit = -1;
          let depth = 0;
          for (let k = 0; k < D; k++) {
            const kk = depthAxis === 2 ? D - 1 - k : k;
            const xyz = [0, 0, 0];
            xyz[panel.u] = a;
            xyz[panel.v] = b;
            xyz[depthAxis] = kk;
            const m = at(...xyz);
            if (m > 0) {
              hit = m;
              depth = k / Math.max(1, D - 1);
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
      ctx.fillStyle = alpha(d.c, 0.11);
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

function drawGraph0D(ctx, g, d, opts = {}) {
  const { ghost, detail, castActorId, hoverActorId, now = 0 } = opts;
  const byId = new Map(d.nodes.map((n) => [n.id, n]));
  const posOf = (n) => g.px([n.x, n.y, 0]);

  // Subtle edges
  for (const e of d.edges) {
    const a = byId.get(e.from);
    const b = byId.get(e.to);
    if (!a || !b) continue;
    const [x1, y1] = posOf(a);
    const [x2, y2] = posOf(b);
    ctx.beginPath();
    ctx.moveTo(x1, y1);
    ctx.lineTo(x2, y2);
    if (!e.active) ctx.setLineDash([4, 5]);
    ctx.strokeStyle = e.active ? alpha(e.color, 0.28 + 0.55 * e.weight) : 'rgba(100,116,139,0.2)';
    ctx.lineWidth = e.active ? 1 + 2.2 * e.weight : 1;
    ctx.stroke();
    ctx.setLineDash([]);
  }

  // Animated propagating threads gliding along edges
  if (!ghost) {
    for (const th of d.threads ?? []) {
      const a = byId.get(th.from);
      const b = byId.get(th.to);
      if (!a || !b) continue;
      const [x1, y1] = posOf(a);
      const [x2, y2] = posOf(b);
      const tx = x1 + (x2 - x1) * th.progress;
      const ty = y1 + (y2 - y1) * th.progress;
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.lineTo(tx, ty);
      ctx.strokeStyle = th.stealth > 0.3 ? 'rgba(167,139,250,0.85)' : 'rgba(250,204,21,0.9)';
      ctx.lineWidth = detail ? 3.2 : 1.6;
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(tx, ty, detail ? 6 : 3, 0, Math.PI * 2);
      ctx.fillStyle = th.stealth > 0.3 ? '#c084fc' : '#fde047';
      ctx.fill();
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth = 1.4;
      ctx.stroke();
    }
  }

  // Nodes
  const R = detail ? 17 : 6.5;
  const pulse = 0.5 + 0.5 * Math.sin(now * 0.005);
  for (const n of d.nodes) {
    const [x, y] = posOf(n);
    const isCast = !ghost && castActorId && castActorId === n.id;
    const isHover = !ghost && hoverActorId && hoverActorId === n.id;

    // Modulation halos
    if (!ghost) {
      n.halos.forEach((h, i) => {
        ctx.beginPath();
        ctx.arc(x, y, R + 6 + i * 5, 0, Math.PI * 2);
        ctx.setLineDash([4, 3]);
        ctx.strokeStyle = alpha(h.color, 0.5 + 0.45 * h.strength);
        ctx.lineWidth = detail ? 2.2 : 1.2;
        ctx.stroke();
        ctx.setLineDash([]);
      });
    }

    // Hover highlight
    if (isHover) {
      ctx.beginPath();
      ctx.arc(x, y, R + 7, 0, Math.PI * 2);
      ctx.fillStyle = alpha(n.color, 0.16);
      ctx.fill();
    }

    // Active cast origin pulsing ring
    if (isCast) {
      ctx.beginPath();
      ctx.arc(x, y, R + 4 + pulse * 3, 0, Math.PI * 2);
      ctx.strokeStyle = `rgba(56,189,248,${0.55 + 0.4 * pulse})`;
      ctx.lineWidth = 2.2;
      ctx.stroke();
    }

    ctx.beginPath();
    ctx.arc(x, y, R, 0, Math.PI * 2);
    ctx.fillStyle = '#111824';
    ctx.fill();
    ctx.fillStyle = alpha(n.color, isCast ? 0.42 : 0.25);
    ctx.fill();
    ctx.strokeStyle = isCast ? '#ffffff' : n.color;
    ctx.lineWidth = detail ? (isCast ? 2.6 : 2.1) : 1.3;
    ctx.stroke();

    if (detail && !ghost) {
      // Initial monogram inside node circle (never collides with border!)
      ctx.font = '700 10.5px system-ui, sans-serif';
      ctx.fillStyle = INK;
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      const mono = n.name.split(/\s+/).map((w) => w[0]).join('').slice(0, 2).toUpperCase();
      ctx.fillText(mono, x, y + 0.5);
      ctx.textBaseline = 'alphabetic';

      // Crisp name pill above node
      ctx.font = '600 11px system-ui, sans-serif';
      const tw = ctx.measureText(n.name).width;
      ctx.fillStyle = 'rgba(13,17,23,0.82)';
      ctx.fillRect(x - tw / 2 - 4, y - R - 19, tw + 8, 14);
      ctx.fillStyle = isCast ? '#7dd3fc' : INK;
      ctx.fillText(n.name, x, y - R - 8);

      // 3 compact live signal bars below node
      const bw = 44;
      n.bars.forEach((b, k) => {
        const by = y + R + 5 + k * 5;
        ctx.fillStyle = '#18212c';
        ctx.fillRect(x - bw / 2, by, bw, 3.5);
        const frac = Math.max(0, Math.min(1, b.value / b.max));
        ctx.fillStyle = b.color;
        ctx.fillRect(x - bw / 2, by, bw * frac, 3.5);
      });
    }
  }
}

/** Live Game Sandbox overlays: caster reticle, aim line, carrier trails, ripples, active emitters/modifiers/gates. */
export function drawLiveOverlays(ctx, g, panel, frame, opts = {}) {
  const { mouseWorld = null, now = 0 } = opts;
  ctx.save();

  // 1. Expanding animated ripples (emit, contact, fire, join, spawn, modulate)
  for (const r of frame.ripples ?? []) {
    const [x, y] = g.px(r.pos);
    const p = Math.max(0, Math.min(1, r.age / Math.max(0.05, r.ttl)));
    const fade = 1 - p;
    const baseR = g.isGraph ? 20 + p * 26 : Math.max(5, r.radius * g.s * (0.45 + 0.65 * p));
    const col =
      r.kind === 'emit' ? conceptColor(r.concept, r.sign ?? 1)
      : r.kind === 'contact' ? '#22d3ee'
      : r.kind === 'fire' ? '#fde047'
      : r.kind === 'join' ? '#f472b6'
      : r.kind === 'spawn' ? '#4ade80'
      : '#a78bfa';
    const hex = col.startsWith('#') ? col : '#e6edf3';
    ctx.beginPath();
    ctx.arc(x, y, baseR, 0, Math.PI * 2);
    ctx.fillStyle = alpha(hex, 0.22 * fade);
    ctx.fill();
    ctx.strokeStyle = alpha(hex, 0.9 * fade);
    ctx.lineWidth = r.kind === 'join' ? 3 : 2;
    ctx.stroke();
    if (r.label) {
      ctx.font = '600 10px system-ui, sans-serif';
      ctx.fillStyle = alpha(hex, fade);
      ctx.textAlign = 'center';
      ctx.fillText(r.label, x, y - baseR - 4);
    }
  }

  // 2. Active continuous emitters, modifiers, gates, joins
  const v = frame.view;
  for (const em of v.emitters ?? []) {
    if (!em.pos) continue;
    const col = conceptColor(em.parts?.[0]?.concept, em.parts?.[0]?.sign ?? 1);
    const c = col.startsWith('#') ? col : '#ffffff';
    region(ctx, g, em.pos, em.forward, em.radius ?? 1, em.coneCos ?? -1, alpha(c, 0.22), alpha(c, 0.9), null);
  }
  for (const m of v.modifiers ?? []) {
    if (!m.pos || g.isGraph) continue;
    const col = conceptColor(m.concept);
    const c = col.startsWith('#') ? col : '#ffffff';
    region(ctx, g, m.pos, m.forward, m.radius ?? 1, m.coneCos ?? -1, alpha(c, 0.12), c, [6, 4]);
    // Skip duplicate label when world snapshot already drew a `zone` label at this position (e.g. gravity zones)
    const hasWorldZone = (frame.draw ?? []).some((d) => d.k === 'zone' && d.p && Math.hypot(d.p[0] - m.pos[0], d.p[1] - m.pos[1]) < 0.25);
    if (!hasWorldZone) {
      label(ctx, g, m.pos, m.radius ?? 1, `${shortName(m.concept)} ${m.strength > 0 ? '+' : ''}${m.strength.toFixed(2)}`);
    }
  }
  for (const gt of v.gates ?? []) {
    if (!gt.pos) continue;
    const [x, y] = g.px(gt.pos);
    if (!g.isGraph) region(ctx, g, gt.pos, gt.forward, gt.radius ?? 1, gt.coneCos ?? -1, alpha('#fde047', 0.05), alpha('#fde68a', 0.75), [2, 3]);
    ctx.beginPath();
    ctx.arc(x, y, g.isGraph ? 24 : 10, -Math.PI / 2, -Math.PI / 2 + 2 * Math.PI * gt.ready);
    ctx.strokeStyle = '#fde68a';
    ctx.lineWidth = 3;
    ctx.stroke();
    if (!g.isGraph) label(ctx, g, gt.pos, gt.radius ?? 1, `gate:${gt.trigger}`);
  }
  for (const j of v.joins ?? []) {
    if (!j.pos) continue;
    const [x, y] = g.px(j.pos);
    ctx.strokeStyle = '#f472b6';
    ctx.lineWidth = 2.2;
    ctx.beginPath();
    ctx.moveTo(x, y - 9); ctx.lineTo(x + 9, y); ctx.lineTo(x, y + 9); ctx.lineTo(x - 9, y); ctx.closePath();
    ctx.stroke();
  }

  // 3. Spatial carriers with glowing fading trails
  if (!g.isGraph) {
    for (const c of v.carriers ?? []) {
      const col = c.concept ? conceptColor(c.concept) : '#fde047';
      const hex = col.startsWith('#') ? col : '#fde047';
      if (c.trail && c.trail.length > 1) {
        for (let i = 1; i < c.trail.length; i++) {
          const [x1, y1] = g.px(c.trail[i - 1]);
          const [x2, y2] = g.px(c.trail[i]);
          const frac = i / c.trail.length;
          ctx.beginPath();
          ctx.moveTo(x1, y1);
          ctx.lineTo(x2, y2);
          ctx.strokeStyle = alpha(hex, 0.15 + 0.75 * frac);
          ctx.lineWidth = 1.5 + 2.5 * frac;
          ctx.stroke();
        }
      }
      if (!c.pos) continue;
      const [x, y] = g.px(c.pos);
      const r = Math.max(4, (c.radius ?? 0.14) * g.s);
      ctx.beginPath();
      ctx.arc(x, y, r + 4, 0, Math.PI * 2);
      ctx.fillStyle = alpha(hex, 0.3);
      ctx.fill();
      ctx.beginPath();
      ctx.arc(x, y, r, 0, Math.PI * 2);
      ctx.fillStyle = hex;
      ctx.fill();
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth = 1.2;
      ctx.stroke();
    }

    // 4. Playable Spatial Caster Avatar + Aim Sightline + Cursor Crosshair
    if (frame.caster?.pos) {
      const [cx, cy] = g.px(frame.caster.pos);
      const pulse = 0.5 + 0.5 * Math.sin(now * 0.006);
      // Aim sightline
      if (mouseWorld) {
        const [mx, my] = [g.pu(mouseWorld[0]), g.pv(mouseWorld[1])];
        ctx.beginPath();
        ctx.moveTo(cx, cy);
        ctx.lineTo(mx, my);
        ctx.setLineDash([5, 5]);
        ctx.strokeStyle = 'rgba(56,189,248,0.45)';
        ctx.lineWidth = 1.4;
        ctx.stroke();
        ctx.setLineDash([]);
        // Crosshair reticle
        ctx.strokeStyle = 'rgba(56,189,248,0.85)';
        ctx.lineWidth = 1.4;
        ctx.beginPath();
        ctx.arc(mx, my, 8, 0, Math.PI * 2);
        ctx.moveTo(mx - 12, my); ctx.lineTo(mx - 4, my);
        ctx.moveTo(mx + 4, my); ctx.lineTo(mx + 12, my);
        ctx.moveTo(mx, my - 12); ctx.lineTo(mx, my - 4);
        ctx.moveTo(mx, my + 4); ctx.lineTo(mx, my + 12);
        ctx.stroke();
      } else if (frame.caster.forward) {
        const [fx, fy] = g.dir(frame.caster.forward);
        const l = Math.hypot(fx, fy) || 1;
        ctx.beginPath();
        ctx.moveTo(cx, cy);
        ctx.lineTo(cx + (fx / l) * 34, cy + (fy / l) * 34);
        ctx.strokeStyle = 'rgba(56,189,248,0.75)';
        ctx.lineWidth = 2;
        ctx.stroke();
      }
      // Caster ring
      ctx.beginPath();
      ctx.arc(cx, cy, 8 + pulse * 2.5, 0, Math.PI * 2);
      ctx.strokeStyle = `rgba(56,189,248,${0.55 + 0.35 * pulse})`;
      ctx.lineWidth = 2;
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(cx, cy, 4.5, 0, Math.PI * 2);
      ctx.fillStyle = '#38bdf8';
      ctx.fill();
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth = 1.4;
      ctx.stroke();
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

export function region(ctx, g, p, forward, radius, coneCos, fill, stroke, dash) {
  if (!p) return;
  const [x, y] = g.px(p);
  const r = g.isGraph ? 24 : Math.max(1.5, radius * g.s);
  ctx.beginPath();
  if (!g.isGraph && coneCos > -0.999 && forward) {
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

export function trails(trace, t) {
  const out = new Map();
  const get = (id, instance, node) => {
    let tr = out.get(id);
    if (!tr) {
      const info = trace.nodes[`${instance}:${node}`];
      tr = { at: [], color: info && info.payload ? conceptColor(info.payload) : INK };
      out.set(id, tr);
    }
    return tr;
  };
  for (const f of trace.frames) {
    if (f.t > t + 1e-9) break;
    for (const c of f.view.carriers) if (c.pos) get(c.id, c.instance, c.node).at.push([f.t, c.pos]);
  }
  for (const e of trace.events) {
    if (e.t > t + 1e-9) break;
    if ((e.type === 'carrier-spawn' || e.type === 'carrier-end' || e.type === 'carrier-contact') && e.pos && e.id !== undefined) {
      get(e.id, e.instance ?? 0, e.nodeIdx ?? 0).at.push([e.t - 1e-6, e.pos]);
    }
  }
  for (const tr of out.values()) tr.pts = tr.at.sort((a, b) => a[0] - b[0]).map((x) => x[1]);
  return out;
}

export function drawMagic(ctx, g, trace, frame, t, opts = {}) {
  const small = !!opts.small;
  ctx.save();
  if (!g.isGraph) {
    for (const tr of trails(trace, t).values()) {
      if (tr.pts.length < 2) continue;
      ctx.beginPath();
      tr.pts.forEach((p, i) => {
        const [x, y] = g.px(p);
        i ? ctx.lineTo(x, y) : ctx.moveTo(x, y);
      });
      ctx.strokeStyle = alpha(tr.color.startsWith('#') ? tr.color : '#e6edf3', 0.75);
      ctx.lineWidth = small ? 1.2 : 2;
      ctx.stroke();
    }
  }
  for (const e of trace.events) {
    if (e.t > t + 1e-9 || !e.pos) continue;
    const age = t - e.t;
    const [x, y] = g.px(e.pos);
    if (e.type === 'activate' && e.role === 'emit' && e.node && (e.node.duration ?? 0) <= INSTANT) {
      const col = conceptColor(e.node.concepts?.[0]?.[0], Math.sign(e.node.concepts?.[0]?.[1] ?? 1));
      const fresh = Math.max(0, 1 - age / 0.55);
      const c = col.startsWith('#') ? col : '#ffffff';
      if (g.isGraph) {
        if (fresh > 0) {
          ctx.beginPath();
          ctx.arc(x, y, 20 + (1 - fresh) * 24, 0, Math.PI * 2);
          ctx.strokeStyle = alpha(c, 0.85 * fresh);
          ctx.lineWidth = 2.5;
          ctx.stroke();
        }
      } else {
        region(ctx, g, e.pos, e.forward, e.node.radius ?? 1, e.node.coneCos ?? -1, alpha(c, 0.08 + 0.35 * fresh), alpha(c, 0.35 + 0.5 * fresh), fresh > 0 ? null : [2, 3]);
      }
    } else if (e.type === 'carrier-contact') {
      ctx.strokeStyle = e.detail === 'body' ? '#22d3ee' : '#facc15';
      ctx.lineWidth = 2;
      ctx.beginPath();
      if (g.isGraph) {
        if (age < 0.7) ctx.arc(x, y, 22 + age * 14, 0, Math.PI * 2);
      } else if (e.detail === 'body') {
        ctx.moveTo(x, y - 5); ctx.lineTo(x + 5, y); ctx.lineTo(x, y + 5); ctx.lineTo(x - 5, y); ctx.closePath();
      } else ctx.arc(x, y, 5, 0, Math.PI * 2);
      ctx.stroke();
    } else if (e.type === 'fire') {
      star(ctx, x, y, small ? 4 : 7, '#fde68a');
    } else if (e.type === 'join') {
      ctx.strokeStyle = '#fde68a';
      ctx.lineWidth = 2;
      ctx.strokeRect(x - 7, y - 7, 14, 14);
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

export function drawCaster(ctx, g, cast) {
  if (g.isGraph || !cast.origin || !cast.forward) return;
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

export function drawFrame(ctx, g, panel) {
  ctx.save();
  ctx.strokeStyle = '#263140';
  ctx.lineWidth = 1;
  ctx.strokeRect(g.x + 0.5, g.y + 0.5, g.w - 1, g.h - 1);
  if (!panel.isGraph && (panel.v === 2 || panel.name === 'side')) {
    ctx.strokeStyle = '#3b4756';
    ctx.beginPath();
    ctx.moveTo(g.x, g.pv(0));
    ctx.lineTo(g.x + g.w, g.pv(0));
    ctx.stroke();
  }
  ctx.fillStyle = MUTED;
  ctx.font = '10px system-ui, sans-serif';
  ctx.textAlign = 'left';
  if (!panel.isGraph) {
    const m = g.s;
    ctx.fillRect(g.x + 8, g.y + g.h - 10, m, 2);
    ctx.fillText('1 m', g.x + 12 + m, g.y + g.h - 6);
  }
  ctx.fillText(panel.name, g.x + 8, g.y + 13);
  ctx.restore();
}
