// Shared flat minimalist geometric canvas renderer for the OGMR v1.0.0
// Interactive Sandbox & Overview Matrix:
// supports flat-shaded 3D perspective worlds with exact ray picking,
// crisp 2D physical/alchemy worlds, and native 0D graph worlds (`social` & `occult`).

export const SURFACE = '#0d1117';
export const INK = '#e6edf3';
export const MUTED = '#8b98a5';

const DEFAULT_CAM = { yaw: -0.62, pitch: 0.42, zoom: 1.0, pan: [0, 0, 0] };

// Complete color table covering all 44 domain measures + all 85 v1.0.0 concepts + ledger buckets.
const CONCEPT = {
  // --- Physical measures (10) ---
  mana: '#60a5fa',
  kinetic: '#e5e7eb',
  damage: '#ef4444',
  cohesion: '#86efac',
  heat: '#ff7a1a',
  frost: '#7dd3fc',
  electric: '#facc15',
  radiance: '#fef08a',
  stone: '#9ca3af',
  water: '#3b82f6',

  // --- Alchemy extra measures (10) ---
  ice: '#67e8f9',
  wood: '#b7791f',
  metal: '#cbd5e1',
  oil: '#b45309',
  lava: '#f97316',
  acid: '#bef264',
  poison: '#22c55e',
  gunpowder: '#a1a1aa',
  blood: '#dc2626',
  slime: '#84cc16',

  // --- Social measures (12) ---
  attention: '#fde047',
  trust: '#34d399',
  distrust: '#fb7185',
  rumor: '#f97316',
  reputation: '#38bdf8',
  scandal: '#f43f5e',
  influence: '#f472b6',
  fear: '#c084fc',
  morale: '#22d3ee',
  legitimacy: '#facc15',
  solidarity: '#4ade80',
  grievance: '#fb923c',

  // --- Occult measures (12; `blood` shared above) ---
  spirit: '#38bdf8',
  vitality: '#4ade80',
  resonance: '#c084fc',
  omen: '#facc15',
  corruption: '#f43f5e',
  faith: '#fef08a',
  aether: '#818cf8',
  hex: '#ec4899',
  dread: '#a855f7',
  memory: '#67e8f9',
  vow: '#60a5fa',

  // --- Core concepts (3) ---
  hold: '#94a3b8',
  pulse_repeat: '#fbbf24',
  split_echo: '#e879f9',

  // --- Physical extra concepts (37) ---
  manifest: '#f59e0b',
  transmute: '#c084fc',
  excavate: '#d97706',
  dispel: '#67e8f9',
  teleport: '#38bdf8',
  swap: '#2dd4bf',
  tether: '#22d3ee',
  launch: '#f8fafc',
  projectile: '#38bdf8',
  boomerang: '#60a5fa',
  orbit: '#f0abfc',
  chain: '#facc15',
  wave: '#e879f9',
  barrier: '#22d3ee',
  attract: '#818cf8',
  repel: '#fb7185',
  vortex: '#c084fc',
  levitate: '#a78bfa',
  accelerate: '#22d3ee',
  damp: '#94a3b8',
  weaken: '#f43f5e',
  anchor: '#f59e0b',
  cloak: '#6366f1',
  area_polygon: '#a78bfa',
  area_cone: '#fb923c',
  area_wall: '#94a3b8',
  area_ring: '#f0abfc',
  scatter: '#fbbf24',
  raycast: '#fde047',
  bind_caster: '#38bdf8',
  bind_surface: '#9ca3af',
  sense_entity: '#34d399',
  sense_hostile: '#ef4444',
  sense_ally: '#84cc16',
  sense_substance: '#22d3ee',
  sense_vitality: '#f472b6',
  sense_motion: '#facc15',

  // --- Alchemy extra concepts (4) ---
  imbue: '#a3e635',
  catalyze: '#ff5a1f',
  distill: '#2dd4bf',
  alloy: '#cbd5e1',

  // --- Social extra concepts (19) ---
  express: '#f59e0b',
  propagate: '#fb923c',
  debate: '#38bdf8',
  leak: '#f43f5e',
  mobilize: '#4ade80',
  censor: '#94a3b8',
  amplify: '#fde047',
  forge_pact: '#22c55e',
  ostracize: '#f43f5e',
  polarize: '#fb923c',
  scope_neighbors: '#60a5fa',
  scope_faction: '#f59e0b',
  scope_rivals: '#ef4444',
  scope_city: '#22d3ee',
  scope_bridge: '#2dd4bf',
  bind_speaker: '#f472b6',
  sense_measure: '#a78bfa',
  sense_leader: '#facc15',
  sense_swing: '#c084fc',

  // --- Occult extra concepts (22) ---
  channel: '#38bdf8',
  purge: '#fef08a',
  mark_true_name: '#f472b6',
  transfuse: '#dc2626',
  sever_tie: '#fb7185',
  walk_bloodline: '#dc2626',
  walk_covenant: '#3b82f6',
  walk_resonance: '#a855f7',
  walk_curse: '#ec4899',
  ward: '#22d3ee',
  veil: '#818cf8',
  summon: '#2dd4bf',
  bind_vow: '#60a5fa',
  consecrate: '#facc15',
  scope_sanctum: '#a78bfa',
  scope_bloodline: '#dc2626',
  scope_covenant: '#3b82f6',
  scope_relic: '#f472b6',
  bind_ritualist: '#38bdf8',
  divine_entity: '#67e8f9',
  divine_measure: '#c084fc',
  divine_tie: '#fbbf24',

  // --- Ledger / display aliases ---
  dissipated: '#64748b',
  unhandled: '#94a3b8',
  buffered: '#818cf8',
  cancelled: '#f59e0b',
  held: '#a78bfa',
  fire: '#ff5a1f',
  sand: '#d6b26b',
  steam: '#cbd5e1',
  dirt: '#8b5e34',
  explosive: '#ef4444',
  electricity: '#facc15',
};

const VOX_PAL_NAME = {
  '#6b7280': 'stone',
  '#8b5e34': 'dirt',
  '#b7791f': 'wood',
  '#3b82f6': 'water',
  '#67e8f9': 'ice',
  '#f97316': 'lava',
  '#94a3b8': 'metal',
  '#78350f': 'oil',
  '#bef264': 'acid',
  '#52525b': 'gunpowder',
  '#84cc16': 'slime',
  '#dc2626': 'blood',
  '#22c55e': 'poison',
};

export const shortName = (ref) => {
  if (!ref) return '';
  const s = String(ref);
  const idx = s.indexOf(':');
  return idx >= 0 ? s.slice(idx + 1) : s;
};

export function conceptColor(ref, _sign = 1) {
  const n = shortName(ref);
  if (CONCEPT[n]) return CONCEPT[n];
  let h = 0;
  for (const ch of n) h = (h * 31 + ch.charCodeAt(0)) >>> 0;
  return `hsl(${h % 360} 70% 65%)`;
}

export function signedName(ref, sign = 1) {
  const n = shortName(ref);
  return sign < 0 ? `-${n}` : n;
}

export function alpha(hex, a) {
  if (!hex) return `rgba(230,237,243,${a})`;
  if (hex.startsWith('hsl')) return hex.replace(')', ` / ${a})`);
  if (hex.startsWith('rgb')) return hex;
  const n = parseInt(hex.slice(1), 16);
  return `rgba(${(n >> 16) & 255},${(n >> 8) & 255},${n & 255},${a})`;
}

function asHex(col, fallback = '#e6edf3') {
  return col && col.startsWith('#') && col.length === 7 ? col : fallback;
}

function decodeMatIndex(str, idx) {
  return str.charCodeAt(idx) - 48;
}

function clamp(v, lo, hi) {
  return v < lo ? lo : v > hi ? hi : v;
}

function shade(hex, k) {
  const h = asHex(hex, '#94a3b8');
  const n = parseInt(h.slice(1), 16);
  const f = (c) => Math.round(clamp(c * k, 0, 255));
  return `rgb(${f((n >> 16) & 255)},${f((n >> 8) & 255)},${f(n & 255)})`;
}

function mixHex(a, b, t) {
  const ha = asHex(a, '#94a3b8');
  const hb = asHex(b, '#ffffff');
  const f = clamp(t, 0, 1);
  const na = parseInt(ha.slice(1), 16);
  const nb = parseInt(hb.slice(1), 16);
  const r = Math.round(((na >> 16) & 255) + (((nb >> 16) & 255) - ((na >> 16) & 255)) * f);
  const g = Math.round(((na >> 8) & 255) + (((nb >> 8) & 255) - ((na >> 8) & 255)) * f);
  const bl = Math.round((na & 255) + ((nb & 255) - (na & 255)) * f);
  return `#${((1 << 24) | (r << 16) | (g << 8) | bl).toString(16).slice(1)}`;
}

// ---- 3D Vector Math & Exact Ray Intersection ----
function vSub(a, b) {
  return [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
}
function vDot(a, b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}
function vCross(a, b) {
  return [
    a[1] * b[2] - a[2] * b[1],
    a[2] * b[0] - a[0] * b[2],
    a[0] * b[1] - a[1] * b[0],
  ];
}
function vNorm(v) {
  const l = Math.hypot(v[0], v[1], v[2]) || 1;
  return [v[0] / l, v[1] / l, v[2] / l];
}

const LIGHT_DIR_3D = vNorm([0.45, -0.35, 0.82]);
const NEAR_Z = 0.25;

// Exact 6 quad faces with outward normals for Rapier 8-corner cubes
// Corner indexing: idx = (dx>0 ? 4 : 0) | (dy>0 ? 2 : 0) | (dz>0 ? 1 : 0)
const SOLID_FACES = [
  [0, 1, 3, 2], // -X
  [4, 6, 7, 5], // +X
  [0, 4, 5, 1], // -Y
  [2, 3, 7, 6], // +Y
  [0, 2, 6, 4], // -Z
  [1, 5, 7, 3], // +Z
];

const BOX_EDGES = [
  [0, 4], [1, 5], [2, 6], [3, 7],
  [0, 2], [1, 3], [4, 6], [5, 7],
  [0, 1], [2, 3], [4, 5], [6, 7],
];

function perpVec3(v) {
  const axis = Math.abs(v[2]) < 0.9 ? [0, 0, 1] : [1, 0, 0];
  return vNorm(vCross(axis, v));
}

function makeSpatialBasis3D(forwardIn, normalIn) {
  const f = (forwardIn && forwardIn.length === 3 && Math.hypot(forwardIn[0], forwardIn[1], forwardIn[2]) > 1e-6)
    ? vNorm(forwardIn)
    : [1, 0, 0];
  const nRaw = (normalIn && normalIn.length === 3 && Math.hypot(normalIn[0], normalIn[1], normalIn[2]) > 1e-6)
    ? vNorm(normalIn)
    : [0, 0, 1];
  const nf = vDot(nRaw, f);
  let n = [nRaw[0] - nf * f[0], nRaw[1] - nf * f[1], nRaw[2] - nf * f[2]];
  n = Math.hypot(n[0], n[1], n[2]) > 1e-6 ? vNorm(n) : perpVec3(f);
  const sRaw = vCross(n, f);
  const s = Math.hypot(sRaw[0], sRaw[1], sRaw[2]) > 1e-6 ? vNorm(sRaw) : perpVec3(f);
  return { forward: f, side: s, normal: n };
}

export function clipSegNear3D(g, a, b, nearZ = NEAR_Z) {
  if (!a || !b) return null;
  if (!g.is3d) return [a, b];
  const da = g.depth(a);
  const db = g.depth(b);
  if (da < nearZ && db < nearZ) return null;
  if (da >= nearZ && db >= nearZ) return [a, b];
  const denom = db - da;
  if (Math.abs(denom) < 1e-9) return null;
  const t = clamp((nearZ - da) / denom, 0, 1);
  const mid = [
    a[0] + (b[0] - a[0]) * t,
    a[1] + (b[1] - a[1]) * t,
    a[2] + (b[2] - a[2]) * t,
  ];
  return da < nearZ ? [mid, b] : [a, mid];
}

function clipPolyNear3D(g, pts, nearZ = NEAR_Z) {
  if (!pts || pts.length === 0) return [];
  if (!g.is3d) return pts;
  const out = [];
  const n = pts.length;
  for (let i = 0; i < n; i++) {
    const cur = pts[i];
    const prev = pts[(i + n - 1) % n];
    const dCur = g.depth(cur);
    const dPrev = g.depth(prev);
    const curIn = dCur >= nearZ;
    const prevIn = dPrev >= nearZ;
    if (curIn !== prevIn) {
      const denom = dCur - dPrev;
      if (Math.abs(denom) > 1e-9) {
        const t = clamp((nearZ - dPrev) / denom, 0, 1);
        out.push([
          prev[0] + (cur[0] - prev[0]) * t,
          prev[1] + (cur[1] - prev[1]) * t,
          prev[2] + (cur[2] - prev[2]) * t,
        ]);
      }
    }
    if (curIn) out.push(cur);
  }
  return out;
}

function strokePolyline3D(ctx, g, pts, closed = false) {
  if (!pts || pts.length < 2) return false;
  const count = closed ? pts.length : pts.length - 1;
  ctx.beginPath();
  let drawn = false;
  for (let i = 0; i < count; i++) {
    const a = pts[i];
    const b = pts[(i + 1) % pts.length];
    const seg = clipSegNear3D(g, a, b, NEAR_Z);
    if (!seg) continue;
    const [x1, y1] = g.px(seg[0]);
    const [x2, y2] = g.px(seg[1]);
    ctx.moveTo(x1, y1);
    ctx.lineTo(x2, y2);
    drawn = true;
  }
  if (drawn) ctx.stroke();
  return drawn;
}

function isNonCircularShape(shape) {
  if (!shape || !shape.kind || shape.kind === 'point') return false;
  if (shape.kind === 'wall' || shape.kind === 'ring' || shape.kind === 'cone') return true;
  if (shape.kind === 'polygon') {
    const sides = Math.floor(shape.sides ?? 0);
    return sides >= 3 && sides < 16;
  }
  return false;
}

function drawBarrierHpBar(ctx, cx, topY, hp, width = 34) {
  if (typeof hp !== 'number' || !Number.isFinite(hp)) return;
  const bw = Math.max(22, Math.min(54, width));
  const bx = cx - bw * 0.5;
  const by = topY - 6;
  ctx.save();
  ctx.fillStyle = '#0d1117';
  ctx.fillRect(bx, by, bw, 3.5);
  ctx.fillStyle = hp > 0.5 ? '#22d3ee' : hp > 0.2 ? '#facc15' : '#ef4444';
  ctx.fillRect(bx, by, bw * clamp(hp, 0, 1), 3.5);
  ctx.strokeStyle = 'rgba(255,255,255,0.28)';
  ctx.lineWidth = 0.6;
  ctx.strokeRect(bx, by, bw, 3.5);
  ctx.restore();
}

function drawWallBox3D(ctx, g, pos, basis, ht, hw, hh, fillCol, strokeCol, dash) {
  const { forward: f, side: s, normal: n } = basis;
  const corners = [];
  for (const df of [-ht, ht]) {
    for (const ds of [-hw, hw]) {
      for (const dn of [-hh, hh]) {
        corners.push([
          pos[0] + f[0] * df + s[0] * ds + n[0] * dn,
          pos[1] + f[1] * df + s[1] * ds + n[1] * dn,
          pos[2] + f[2] * df + s[2] * ds + n[2] * dn,
        ]);
      }
    }
  }
  let anyInFront = false;
  for (const c of corners) {
    if (g.depth(c) >= NEAR_Z) { anyInFront = true; break; }
  }
  if (!anyInFront) return null;

  let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
  const trackProj = (pt) => {
    if (pt[0] < minX) minX = pt[0];
    if (pt[0] > maxX) maxX = pt[0];
    if (pt[1] < minY) minY = pt[1];
    if (pt[1] > maxY) maxY = pt[1];
  };

  ctx.save();
  if (fillCol) {
    ctx.fillStyle = fillCol;
    for (const face of SOLID_FACES) {
      const v0 = corners[face[0]];
      const v1 = corners[face[1]];
      const v2 = corners[face[2]];
      const v3 = corners[face[3]];
      const fc = [
        (v0[0] + v1[0] + v2[0] + v3[0]) * 0.25,
        (v0[1] + v1[1] + v2[1] + v3[1]) * 0.25,
        (v0[2] + v1[2] + v2[2] + v3[2]) * 0.25,
      ];
      const fn = vNorm(vCross(vSub(v1, v0), vSub(v2, v0)));
      if (vDot(fn, vSub(g.eye, fc)) <= 0) continue;
      const clipped = clipPolyNear3D(g, [v0, v1, v2, v3], NEAR_Z);
      if (clipped.length < 3) continue;
      ctx.beginPath();
      clipped.forEach((p, idx) => {
        const sp = g.px(p);
        trackProj(sp);
        if (idx === 0) ctx.moveTo(sp[0], sp[1]);
        else ctx.lineTo(sp[0], sp[1]);
      });
      ctx.closePath();
      ctx.fill();
    }
  }
  if (strokeCol) {
    if (dash) ctx.setLineDash(dash);
    ctx.strokeStyle = strokeCol;
    ctx.lineWidth = 1.35;
    ctx.beginPath();
    for (const [aIdx, bIdx] of BOX_EDGES) {
      const seg = clipSegNear3D(g, corners[aIdx], corners[bIdx], NEAR_Z);
      if (!seg) continue;
      const p1 = g.px(seg[0]);
      const p2 = g.px(seg[1]);
      trackProj(p1);
      trackProj(p2);
      ctx.moveTo(p1[0], p1[1]);
      ctx.lineTo(p2[0], p2[1]);
    }
    ctx.stroke();
    ctx.setLineDash([]);
  }
  ctx.restore();
  return Number.isFinite(minY) ? { cx: (minX + maxX) * 0.5, minY, width: maxX - minX } : null;
}

function drawCone3D(ctx, g, pos, forward, normal, range, halfAngle, fillCol, strokeCol, dash) {
  const { forward: f, side: s, normal: n } = makeSpatialBasis3D(forward, normal);
  const rad = Math.max(0.15, range ?? 1);
  const half = clamp(halfAngle, 0.05, Math.PI);
  const segs = 16;

  // Primary pitched cone fan in the (forward, side) plane
  const fanH = [pos];
  const fanV = [pos];
  for (let i = 0; i <= segs; i++) {
    const a = -half + (2 * half * i) / segs;
    const ca = Math.cos(a) * rad;
    const sa = Math.sin(a) * rad;
    fanH.push([
      pos[0] + f[0] * ca + s[0] * sa,
      pos[1] + f[1] * ca + s[1] * sa,
      pos[2] + f[2] * ca + s[2] * sa,
    ]);
    fanV.push([
      pos[0] + f[0] * ca + n[0] * sa,
      pos[1] + f[1] * ca + n[1] * sa,
      pos[2] + f[2] * ca + n[2] * sa,
    ]);
  }

  const clipH = clipPolyNear3D(g, fanH, NEAR_Z);
  const clipV = clipPolyNear3D(g, fanV, NEAR_Z);
  if (clipH.length < 3 && clipV.length < 3) return null;

  let minX = Infinity, maxX = -Infinity, minY = Infinity;
  const track = (sp) => {
    if (sp[0] < minX) minX = sp[0];
    if (sp[0] > maxX) maxX = sp[0];
    if (sp[1] < minY) minY = sp[1];
  };

  ctx.save();
  if (clipH.length >= 3) {
    ctx.beginPath();
    clipH.forEach((pt, idx) => {
      const sp = g.px(pt);
      track(sp);
      if (idx === 0) ctx.moveTo(sp[0], sp[1]);
      else ctx.lineTo(sp[0], sp[1]);
    });
    ctx.closePath();
    if (fillCol) { ctx.fillStyle = fillCol; ctx.fill(); }
    if (strokeCol) {
      if (dash) ctx.setLineDash(dash);
      ctx.strokeStyle = strokeCol;
      ctx.lineWidth = 1.35;
      ctx.stroke();
      ctx.setLineDash([]);
    }
  }

  if (clipV.length >= 3 && half < Math.PI - 0.05) {
    ctx.beginPath();
    clipV.forEach((pt, idx) => {
      const sp = g.px(pt);
      track(sp);
      if (idx === 0) ctx.moveTo(sp[0], sp[1]);
      else ctx.lineTo(sp[0], sp[1]);
    });
    ctx.closePath();
    if (fillCol) {
      ctx.save();
      ctx.globalAlpha *= 0.55;
      ctx.fillStyle = fillCol;
      ctx.fill();
      ctx.restore();
    }
    if (strokeCol) {
      ctx.strokeStyle = alpha(asHex(strokeCol, '#fb923c'), 0.55);
      if (dash) ctx.setLineDash(dash);
      ctx.lineWidth = 1.05;
      ctx.stroke();
      ctx.setLineDash([]);
    }
  }

  // Circular mouth rim perpendicular to pitched forward axis
  if (strokeCol && half > 0.06 && half < Math.PI - 0.06) {
    const rimDist = rad * Math.cos(half);
    const rimRad = rad * Math.sin(half);
    const rimCenter = [
      pos[0] + f[0] * rimDist,
      pos[1] + f[1] * rimDist,
      pos[2] + f[2] * rimDist,
    ];
    const rimPts = [];
    for (let k = 0; k < 24; k++) {
      const phi = (2 * Math.PI * k) / 24;
      const cp = Math.cos(phi) * rimRad;
      const sp = Math.sin(phi) * rimRad;
      rimPts.push([
        rimCenter[0] + s[0] * cp + n[0] * sp,
        rimCenter[1] + s[1] * cp + n[1] * sp,
        rimCenter[2] + s[2] * cp + n[2] * sp,
      ]);
    }
    ctx.strokeStyle = alpha(asHex(strokeCol, '#fb923c'), 0.72);
    if (dash) ctx.setLineDash(dash);
    ctx.lineWidth = 1.1;
    strokePolyline3D(ctx, g, rimPts, true);
    ctx.setLineDash([]);
  }
  ctx.restore();

  return Number.isFinite(minY) ? { cx: (minX + maxX) * 0.5, minY, width: maxX - minX } : null;
}

function rayTriIntersect(origin, dir, v0, v1, v2) {
  const e1x = v1[0] - v0[0];
  const e1y = v1[1] - v0[1];
  const e1z = v1[2] - v0[2];
  const e2x = v2[0] - v0[0];
  const e2y = v2[1] - v0[1];
  const e2z = v2[2] - v0[2];
  const hx = dir[1] * e2z - dir[2] * e2y;
  const hy = dir[2] * e2x - dir[0] * e2z;
  const hz = dir[0] * e2y - dir[1] * e2x;
  const a = e1x * hx + e1y * hy + e1z * hz;
  if (a > -1e-8 && a < 1e-8) return null;
  const invA = 1 / a;
  const sx = origin[0] - v0[0];
  const sy = origin[1] - v0[1];
  const sz = origin[2] - v0[2];
  const u = invA * (sx * hx + sy * hy + sz * hz);
  if (u < -1e-5 || u > 1 + 1e-5) return null;
  const qx = sy * e1z - sz * e1y;
  const qy = sz * e1x - sx * e1z;
  const qz = sx * e1y - sy * e1x;
  const v = invA * (dir[0] * qx + dir[1] * qy + dir[2] * qz);
  if (v < -1e-5 || u + v > 1 + 1e-5) return null;
  const t = invA * (e2x * qx + e2y * qy + e2z * qz);
  return t >= 0.05 ? t : null;
}

function rayAabbIntersect(origin, dir, minB, maxB, tMinInit = 0.05, tMaxInit = Infinity) {
  let tEnter = tMinInit;
  let tExit = tMaxInit;
  let enterAxis = -1;
  let enterSign = 0;

  for (let a = 0; a < 3; a++) {
    const d = dir[a];
    if (Math.abs(d) < 1e-9) {
      if (origin[a] < minB[a] || origin[a] > maxB[a]) return null;
    } else {
      const invD = 1 / d;
      let t1 = (minB[a] - origin[a]) * invD;
      let t2 = (maxB[a] - origin[a]) * invD;
      let sign = -1;
      if (t1 > t2) {
        const tmp = t1;
        t1 = t2;
        t2 = tmp;
        sign = 1;
      }
      if (t1 > tEnter) {
        tEnter = t1;
        enterAxis = a;
        enterSign = sign;
      }
      if (t2 < tExit) tExit = t2;
      if (tEnter > tExit) return null;
    }
  }
  return { tEnter, tExit, enterAxis, enterSign };
}

function rayVoxelDda(origin, dir, vox, maxT) {
  const [nx, ny, nz] = vox.n;
  const cell = vox.cell || 1;
  const [ox, oy, oz] = vox.o;
  const minB = [ox, oy, oz];
  const maxB = [ox + nx * cell, oy + ny * cell, oz + nz * cell];

  const boxHit = rayAabbIntersect(origin, dir, minB, maxB, 0.05, maxT);
  if (!boxHit) return null;

  const eps = 1e-5 * cell;
  const tStart = Math.max(0.05, boxHit.tEnter);
  const startX = origin[0] + dir[0] * (tStart + eps);
  const startY = origin[1] + dir[1] * (tStart + eps);
  const startZ = origin[2] + dir[2] * (tStart + eps);

  let ix = clamp(Math.floor((startX - ox) / cell), 0, nx - 1);
  let iy = clamp(Math.floor((startY - oy) / cell), 0, ny - 1);
  let iz = clamp(Math.floor((startZ - oz) / cell), 0, nz - 1);

  const stepX = dir[0] > 1e-9 ? 1 : dir[0] < -1e-9 ? -1 : 0;
  const stepY = dir[1] > 1e-9 ? 1 : dir[1] < -1e-9 ? -1 : 0;
  const stepZ = dir[2] > 1e-9 ? 1 : dir[2] < -1e-9 ? -1 : 0;

  const tDeltaX = stepX !== 0 ? Math.abs(cell / dir[0]) : Infinity;
  const tDeltaY = stepY !== 0 ? Math.abs(cell / dir[1]) : Infinity;
  const tDeltaZ = stepZ !== 0 ? Math.abs(cell / dir[2]) : Infinity;

  let tMaxX = stepX !== 0 ? (ox + (ix + (stepX > 0 ? 1 : 0)) * cell - origin[0]) / dir[0] : Infinity;
  let tMaxY = stepY !== 0 ? (oy + (iy + (stepY > 0 ? 1 : 0)) * cell - origin[1]) / dir[1] : Infinity;
  let tMaxZ = stepZ !== 0 ? (oz + (iz + (stepZ > 0 ? 1 : 0)) * cell - origin[2]) / dir[2] : Infinity;

  let tCur = tStart;
  let lastNorm = boxHit.enterAxis >= 0
    ? [
      boxHit.enterAxis === 0 ? boxHit.enterSign : 0,
      boxHit.enterAxis === 1 ? boxHit.enterSign : 0,
      boxHit.enterAxis === 2 ? boxHit.enterSign : 0,
    ]
    : vNorm([-dir[0], -dir[1], -dir[2]]);

  const data = vox.data;
  const pal = vox.pal;
  const maxSteps = nx + ny + nz + 4;

  for (let s = 0; s < maxSteps; s++) {
    const idx = ix + nx * (iy + ny * iz);
    if (idx >= 0 && idx < data.length) {
      const m = decodeMatIndex(data, idx);
      if (m > 0 && m < pal.length && pal[m]) {
        const tHit = Math.max(0.05, tCur);
        if (tHit >= maxT) return null;
        const pos = [
          origin[0] + dir[0] * tHit,
          origin[1] + dir[1] * tHit,
          origin[2] + dir[2] * tHit,
        ];
        const palHex = String(pal[m]).toLowerCase();
        const mat = VOX_PAL_NAME[palHex] ?? 'voxel';
        return {
          t: tHit,
          pos,
          voxel: [ix, iy, iz],
          hitKind: 'vox',
          label: `${mat} block`,
          mat,
          hp: undefined,
          normal: lastNorm,
        };
      }
    }

    if (tMaxX <= tMaxY && tMaxX <= tMaxZ) {
      tCur = tMaxX;
      ix += stepX;
      tMaxX += tDeltaX;
      lastNorm = [-stepX, 0, 0];
    } else if (tMaxY <= tMaxZ) {
      tCur = tMaxY;
      iy += stepY;
      tMaxY += tDeltaY;
      lastNorm = [0, -stepY, 0];
    } else {
      tCur = tMaxZ;
      iz += stepZ;
      tMaxZ += tDeltaZ;
      lastNorm = [0, 0, -stepZ];
    }

    if (
      tCur > boxHit.tExit + 1e-4
      || tCur >= maxT
      || ix < 0 || ix >= nx
      || iy < 0 || iy >= ny
      || iz < 0 || iz >= nz
    ) {
      break;
    }
  }
  return null;
}

function parseBounds3d(panel) {
  const b3 = panel.bounds3d;
  if (Array.isArray(b3) && b3.length === 6) {
    return [b3[0], b3[1], b3[2], b3[3], b3[4], b3[5]];
  }
  if (Array.isArray(b3) && b3.length === 3 && Array.isArray(b3[0])) {
    return [b3[0][0], b3[0][1], b3[1][0], b3[1][1], b3[2][0], b3[2][1]];
  }
  const [u0, u1, v0, v1] = panel.bounds ?? [0, 16, 0, 10];
  if (panel.v === 2) return [u0, u1, -6, 6, v0, v1];
  return [u0, u1, v0, v1, 0, 8];
}

function inferBackdrop(panel, drawables) {
  if (panel?.backdrop) return panel.backdrop;
  const name = String(panel?.name ?? '').toLowerCase();
  if (panel?.isGraph) {
    if (name.includes('occult') || name.includes('sanctum')) return 'occult';
    const gd = drawables?.find((d) => d.k === 'graph0d');
    if (gd?.world === 'occult') return 'occult';
    return 'social';
  }
  if (panel?.is3d) {
    if (name.includes('voxel')) return 'voxel3d';
    if (name.includes('tower') || name.includes('rapier')) return 'tower3d';
    if (name.includes('orbital') || name.includes('kinematic')) return 'orbital3d';
    if (drawables?.some((d) => d.k === 'vox')) return 'voxel3d';
    if (drawables?.some((d) => d.k === 'solid')) return 'tower3d';
    return 'orbital3d';
  }
  if (name.includes('top-down') || name.includes('rpg')) return 'rpg';
  const g2 = drawables?.find((d) => d.k === 'grid2');
  if (g2) {
    return g2.cell >= 0.45 ? 'rpg' : 'sand';
  }
  if (name.includes('side')) return 'rigid2d';
  return 'rpg';
}

function inferFieldKind(d) {
  if (d?.fieldKind) return String(d.fieldKind).toLowerCase();
  const lbl = String(d?.label ?? '').toLowerCase();
  for (const kind of ['vortex', 'attract', 'repel', 'levitate', 'barrier', 'accelerate', 'damp', 'weaken', 'anchor', 'cloak', 'gravity']) {
    if (lbl.startsWith(kind) || lbl.includes(kind)) return kind;
  }
  return null;
}

function inferLinkKind(d) {
  if (d?.style) return String(d.style).toLowerCase();
  if (d?.kind) return String(d.kind).toLowerCase();
  const lbl = String(d?.label ?? '').toLowerCase();
  if (lbl.includes('chain') || lbl.includes('lightning') || lbl.includes('arc')) return 'chain';
  if (lbl.includes('beam') || lbl.includes('laser') || lbl.includes('ray')) return 'beam';
  return 'tether';
}

function inferMaterialKind(d) {
  if (d?.mat) return String(d.mat).toLowerCase();
  const tags = d?.tags ?? [];
  for (const t of tags) {
    const tl = String(t).toLowerCase();
    if (tl === 'explosive' || tl === 'keg' || tl === 'powder') return 'explosive';
    if (tl === 'ice' || tl === 'frost' || tl === 'frozen') return 'ice';
    if (tl === 'metal') return 'metal';
  }
  return null;
}

function drawRoundedRectPath(ctx, x, y, w, h, r) {
  const rr = Math.min(r, w * 0.5, h * 0.5);
  ctx.beginPath();
  ctx.moveTo(x + rr, y);
  ctx.lineTo(x + w - rr, y);
  ctx.quadraticCurveTo(x + w, y, x + w, y + rr);
  ctx.lineTo(x + w, y + h - rr);
  ctx.quadraticCurveTo(x + w, y + h, x + w - rr, y + h);
  ctx.lineTo(x + rr, y + h);
  ctx.quadraticCurveTo(x, y + h, x, y + h - rr);
  ctx.lineTo(x, y + rr);
  ctx.quadraticCurveTo(x, y, x + rr, y);
  ctx.closePath();
}

function camDiffers(a, b) {
  if (!a || !b) return true;
  if (a.yaw !== b.yaw || a.pitch !== b.pitch || a.zoom !== b.zoom) return true;
  const ap = a.pan ?? [0, 0, 0];
  const bp = b.pan ?? [0, 0, 0];
  return ap[0] !== bp[0] || ap[1] !== bp[1] || ap[2] !== bp[2];
}

export function geom(panel, x, y, w, h, cam) {
  if (panel.is3d) {
    const b3 = parseBounds3d(panel);
    const [x0, x1, y0, y1, z0, z1] = b3;
    const rawPan = Array.isArray(cam?.pan) && cam.pan.length === 3 ? cam.pan : DEFAULT_CAM.pan;
    const pan = [
      Number.isFinite(rawPan[0]) ? rawPan[0] : 0,
      Number.isFinite(rawPan[1]) ? rawPan[1] : 0,
      Number.isFinite(rawPan[2]) ? rawPan[2] : 0,
    ];
    const cx = (x0 + x1) * 0.5 + pan[0];
    const cy = (y0 + y1) * 0.5 + pan[1];
    const cz = (z0 + z1) * 0.5 + pan[2];
    const dx = Math.max(1, x1 - x0);
    const dy = Math.max(1, y1 - y0);
    const dz = Math.max(1, z1 - z0);
    const radius = Math.max(2, Math.hypot(dx, dy, dz) * 0.5);

    const yaw = Number.isFinite(cam?.yaw) ? cam.yaw : DEFAULT_CAM.yaw;
    const pitch = clamp(Number.isFinite(cam?.pitch) ? cam.pitch : DEFAULT_CAM.pitch, -0.2, 1.45);
    const zoom = clamp(Number.isFinite(cam?.zoom) ? cam.zoom : DEFAULT_CAM.zoom, 0.4, 3.5);

    const cosY = Math.cos(yaw);
    const sinY = Math.sin(yaw);
    const cosP = Math.cos(pitch);
    const sinP = Math.sin(pitch);

    // Right-handed Z-up orthonormal camera basis:
    // At yaw = 0, camera sits along -Y looking toward +Y (+X right, +Z up).
    const F = [-sinY * cosP, cosY * cosP, -sinP];
    const R = [cosY, sinY, 0];
    const U = [-sinY * sinP, cosY * sinP, cosP];

    // Horizontal movement basis derived strictly from camera yaw
    const camBasis = {
      forwardXY: [-sinY, cosY],
      rightXY: [cosY, sinY],
    };

    const dist = radius * 2.35;
    const eye = [cx - F[0] * dist, cy - F[1] * dist, cz - F[2] * dist];

    const maxHoriz = Math.hypot(dx, dy);
    const maxVert = Math.hypot(dz, 0.5 * maxHoriz);
    const fW = (w * 0.44 * dist) / Math.max(1, maxHoriz * 0.52);
    const fH = (h * 0.40 * dist) / Math.max(1, maxVert * 0.52);
    const f = Math.max(40, Math.min(fW, fH) * zoom);

    const scx = x + w * 0.5;
    const scy = y + h * 0.53;
    const groundZ = z0;
    const midZ = Number.isFinite(panel.castZ) ? panel.castZ : (z0 + z1) * 0.5;
    const uAxis = panel.u ?? 0;
    const vAxis = panel.v ?? 1;

    const project = (p) => {
      const rx = (p[0] - eye[0]) * R[0] + (p[1] - eye[1]) * R[1] + (p[2] - eye[2]) * R[2];
      const ry = (p[0] - eye[0]) * U[0] + (p[1] - eye[1]) * U[1] + (p[2] - eye[2]) * U[2];
      const rz = (p[0] - eye[0]) * F[0] + (p[1] - eye[1]) * F[1] + (p[2] - eye[2]) * F[2];
      const safeZ = Math.max(0.35, rz);
      return [scx + (rx / safeZ) * f, scy - (ry / safeZ) * f];
    };

    const depthOf = (p) =>
      (p[0] - eye[0]) * F[0] + (p[1] - eye[1]) * F[1] + (p[2] - eye[2]) * F[2];

    const scaleAt = (p) => {
      const rz = Math.max(0.35, depthOf(p));
      return f / rz;
    };

    const rayAt = (sx, sy) => {
      const ndcX = (sx - scx) / f;
      const ndcY = -(sy - scy) / f;
      const dir = vNorm([
        F[0] + ndcX * R[0] + ndcY * U[0],
        F[1] + ndcX * R[1] + ndcY * U[1],
        F[2] + ndcX * R[2] + ndcY * U[2],
      ]);
      return { origin: [eye[0], eye[1], eye[2]], dir };
    };

    const pick3d = (sx, sy, drawables = [], fallbackZ = midZ) => {
      const { origin, dir } = rayAt(sx, sy);
      let best = null;
      let bestT = Infinity;

      for (const d of drawables) {
        if (!d) continue;

        if (d.k === 'ball' && d.p) {
          const rad = Math.max(0.15, (d.r ?? 0.35) + 0.15);
          const ocx = origin[0] - d.p[0];
          const ocy = origin[1] - d.p[1];
          const ocz = origin[2] - d.p[2];
          const b = ocx * dir[0] + ocy * dir[1] + ocz * dir[2];
          const c = ocx * ocx + ocy * ocy + ocz * ocz - rad * rad;
          const disc = b * b - c;
          if (disc >= 0) {
            const sq = Math.sqrt(disc);
            let t = -b - sq;
            if (t < 0.05) t = -b + sq;
            if (t >= 0.05 && t < bestT) {
              bestT = t;
              const hitPt = [
                origin[0] + dir[0] * t,
                origin[1] + dir[1] * t,
                origin[2] + dir[2] * t,
              ];
              const lbl = d.label
                || (d.mat && d.kind ? `${d.mat} ${d.kind}` : (d.mat || d.kind || 'body'));
              best = {
                pos: hitPt,
                hitKind: 'ball',
                id: d.id,
                label: lbl,
                mat: d.mat,
                hp: d.hp,
                tags: d.tags,
                normal: vNorm(vSub(hitPt, d.p)),
              };
            }
          }
        } else if (d.k === 'solid' && d.pts && d.pts.length >= 4) {
          const pts = d.pts;
          // Fast AABB reject before exact oriented face triangles
          let minX = Infinity, minY = Infinity, minZ = Infinity;
          let maxX = -Infinity, maxY = -Infinity, maxZ = -Infinity;
          for (const p of pts) {
            if (p[0] < minX) minX = p[0];
            if (p[1] < minY) minY = p[1];
            if (p[2] < minZ) minZ = p[2];
            if (p[0] > maxX) maxX = p[0];
            if (p[1] > maxY) maxY = p[1];
            if (p[2] > maxZ) maxZ = p[2];
          }
          const aabbHit = rayAabbIntersect(origin, dir, [minX, minY, minZ], [maxX, maxY, maxZ], 0.05, bestT);
          if (!aabbHit) continue;

          if (pts.length === 8) {
            let localT = bestT;
            let localNorm = null;
            for (const face of SOLID_FACES) {
              const v0 = pts[face[0]];
              const v1 = pts[face[1]];
              const v2 = pts[face[2]];
              const v3 = pts[face[3]];
              const tA = rayTriIntersect(origin, dir, v0, v1, v2);
              const tB = rayTriIntersect(origin, dir, v0, v2, v3);
              const tHit = tA !== null && tB !== null ? Math.min(tA, tB) : (tA ?? tB);
              if (tHit !== null && tHit < localT) {
                localT = tHit;
                const n = vNorm(vCross(vSub(v1, v0), vSub(v2, v0)));
                localNorm = vDot(n, dir) > 0 ? [-n[0], -n[1], -n[2]] : n;
              }
            }
            if (localNorm !== null && localT < bestT) {
              bestT = localT;
              const hitPt = [
                origin[0] + dir[0] * localT,
                origin[1] + dir[1] * localT,
                origin[2] + dir[2] * localT,
              ];
              const lbl = d.label
                || (d.mat && d.kind ? `${d.mat} ${d.kind}` : (d.mat || d.kind || 'solid'));
              best = {
                pos: hitPt,
                hitKind: 'solid',
                id: d.id,
                label: lbl,
                mat: d.mat,
                hp: d.hp,
                tags: d.tags,
                normal: localNorm,
              };
            }
          } else if (aabbHit.tEnter < bestT) {
            const tHit = Math.max(0.05, aabbHit.tEnter);
            bestT = tHit;
            const hitPt = [
              origin[0] + dir[0] * tHit,
              origin[1] + dir[1] * tHit,
              origin[2] + dir[2] * tHit,
            ];
            const normal = aabbHit.enterAxis >= 0
              ? [
                aabbHit.enterAxis === 0 ? aabbHit.enterSign : 0,
                aabbHit.enterAxis === 1 ? aabbHit.enterSign : 0,
                aabbHit.enterAxis === 2 ? aabbHit.enterSign : 0,
              ]
              : vNorm([-dir[0], -dir[1], -dir[2]]);
            const lbl = d.label
              || (d.mat && d.kind ? `${d.mat} ${d.kind}` : (d.mat || d.kind || 'solid'));
            best = {
              pos: hitPt,
              hitKind: 'solid',
              id: d.id,
              label: lbl,
              mat: d.mat,
              hp: d.hp,
              tags: d.tags,
              normal,
            };
          }
        } else if (d.k === 'vox' && d.data && d.n) {
          const vHit = rayVoxelDda(origin, dir, d, bestT);
          if (vHit && vHit.t < bestT) {
            bestT = vHit.t;
            best = {
              pos: vHit.pos,
              voxel: vHit.voxel,
              hitKind: 'vox',
              label: vHit.label,
              mat: vHit.mat,
              hp: vHit.hp,
              normal: vHit.normal,
            };
          }
        }
      }

      if (best) return best;

      // Open space fallback: intersect ray with horizontal plane z = fallbackZ
      // (or floor z = z0 when looking steeply down and floor lies inside bounds3d).
      const targetZ = clamp(Number.isFinite(fallbackZ) ? fallbackZ : midZ, z0, z1);
      let planePt = null;
      const inBoundsXY = (px, py) => px >= x0 && px <= x1 && py >= y0 && py <= y1;

      if (Math.abs(dir[2]) > 1e-4) {
        const tCaster = (targetZ - origin[2]) / dir[2];
        const tFloor = (z0 - origin[2]) / dir[2];
        const steepDown = pitch > 0.85 && dir[2] < -0.75;

        if (steepDown && tFloor > 0.1 && tFloor < dist * 6) {
          const fx = origin[0] + dir[0] * tFloor;
          const fy = origin[1] + dir[1] * tFloor;
          if (inBoundsXY(fx, fy)) {
            planePt = [fx, fy, z0];
          }
        }

        if (!planePt && tCaster > 0.1 && tCaster < dist * 6) {
          const hx = origin[0] + dir[0] * tCaster;
          const hy = origin[1] + dir[1] * tCaster;
          if (inBoundsXY(hx, hy) || !(tFloor > 0.1 && tFloor < dist * 6)) {
            planePt = [clamp(hx, x0, x1), clamp(hy, y0, y1), targetZ];
          } else {
            const fx = origin[0] + dir[0] * tFloor;
            const fy = origin[1] + dir[1] * tFloor;
            planePt = inBoundsXY(fx, fy)
              ? [fx, fy, z0]
              : [clamp(hx, x0, x1), clamp(hy, y0, y1), targetZ];
          }
        } else if (!planePt && tFloor > 0.1 && tFloor < dist * 6) {
          const fx = origin[0] + dir[0] * tFloor;
          const fy = origin[1] + dir[1] * tFloor;
          planePt = [clamp(fx, x0, x1), clamp(fy, y0, y1), z0];
        }
      }

      if (!planePt) {
        const box = rayAabbIntersect(origin, dir, [x0, y0, z0], [x1, y1, z1], 0.05, dist * 6);
        const tUse = box ? (box.tEnter + box.tExit) * 0.5 : dist;
        planePt = [
          clamp(origin[0] + dir[0] * tUse, x0, x1),
          clamp(origin[1] + dir[1] * tUse, y0, y1),
          clamp(origin[2] + dir[2] * tUse, z0, z1),
        ];
      }

      return {
        pos: planePt,
        hitKind: 'plane',
        label: null,
        mat: null,
        hp: undefined,
        normal: [0, 0, 1],
      };
    };

    const unpx3d = (sx, sy, planeZ = midZ) => {
      const { origin, dir } = rayAt(sx, sy);
      let hit;
      if (Math.abs(dir[2]) > 1e-4) {
        const tHit = (planeZ - origin[2]) / dir[2];
        if (tHit > 0.1 && tHit < dist * 6) {
          hit = [origin[0] + dir[0] * tHit, origin[1] + dir[1] * tHit, planeZ];
        }
      }
      if (!hit) {
        hit = [origin[0] + dir[0] * dist, origin[1] + dir[1] * dist, planeZ];
      }
      const padX = dx * 0.4;
      const padY = dy * 0.4;
      return [
        clamp(hit[0], x0 - padX, x1 + padX),
        clamp(hit[1], y0 - padY, y1 + padY),
        planeZ,
      ];
    };

    const [bu0, bu1, bv0, bv1] = panel.bounds ?? [x0, x1, y0, y1];
    return {
      s: f / dist,
      f,
      scx,
      scy,
      x,
      y,
      w,
      h,
      isGraph: false,
      is3d: true,
      bounds3d: b3,
      groundZ,
      midZ,
      target: [cx, cy, cz],
      eye,
      F,
      R,
      U,
      cam: { yaw, pitch, zoom, pan },
      basis: { R, U, F },
      camBasis,
      px: project,
      depth: depthOf,
      scaleAt,
      rayAt,
      pick3d,
      unpx3d,
      pu: (u) => {
        const pt = [cx, cy, midZ];
        pt[uAxis] = u;
        return project(pt)[0];
      },
      pv: (v) => {
        const pt = [cx, cy, midZ];
        pt[vAxis] = v;
        return project(pt)[1];
      },
      unpx: (sx, sy) => {
        const hit = unpx3d(sx, sy, midZ);
        if (uAxis === 0 && vAxis === 1) return [hit[0], hit[1]];
        const fallbackU = clamp(hit[uAxis], bu0 - 4, bu1 + 4);
        const fallbackV = clamp(hit[vAxis], bv0 - 4, bv1 + 4);
        return [fallbackU, fallbackV];
      },
      dir: (d) => [vDot(d, R), -vDot(d, U)],
    };
  }

  const [u0, u1, v0, v1] = panel.bounds;
  if (panel.isGraph) {
    const padX = Math.min(54, Math.max(26, w * 0.085));
    const padY = Math.min(48, Math.max(28, h * 0.105));
    const gw = Math.max(40, w - 2 * padX);
    const gh = Math.max(40, h - 2 * padY);
    return {
      s: Math.min(gw, gh),
      x, y, w, h, isGraph: true, is3d: false,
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
    s, x: ox, y: oy, w: s * (u1 - u0), h: s * (v1 - v0), isGraph: false, is3d: false,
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

// =========================================================================
// Clean Flat Backdrops & 3D Perspective Ground Grid
// =========================================================================

function drawBackdrop2D(ctx, g, panel, backdrop, detail) {
  const { x, y, w, h } = g;
  const [u0, u1, v0, v1] = panel.bounds;

  ctx.fillStyle = backdrop === 'sand' ? SURFACE : '#111722';
  ctx.fillRect(x, y, w, h);

  if (!detail) return;

  const spanU = Math.max(1, u1 - u0);
  const step = backdrop === 'rpg' ? (spanU > 18 ? 1 : 0.5) : spanU > 18 ? 2 : 1;
  ctx.save();
  ctx.lineWidth = 1;
  const startU = Math.ceil(u0 / step) * step;
  const startV = Math.ceil(v0 / step) * step;
  for (let u = startU; u <= u1; u += step) {
    const px = Math.round(g.pu(u)) + 0.5;
    const isMajor = Math.abs(Math.round(u / (step * 4)) * step * 4 - u) < 1e-4;
    ctx.strokeStyle = isMajor ? 'rgba(71, 85, 105, 0.24)' : 'rgba(51, 65, 85, 0.12)';
    ctx.beginPath();
    ctx.moveTo(px, y);
    ctx.lineTo(px, y + h);
    ctx.stroke();
  }
  for (let v = startV; v <= v1; v += step) {
    const py = Math.round(g.pv(v)) + 0.5;
    const isMajor = Math.abs(Math.round(v / (step * 4)) * step * 4 - v) < 1e-4;
    ctx.strokeStyle = isMajor ? 'rgba(71, 85, 105, 0.24)' : 'rgba(51, 65, 85, 0.12)';
    ctx.beginPath();
    ctx.moveTo(x, py);
    ctx.lineTo(x + w, py);
    ctx.stroke();
  }

  // Flat solid ground floor slab for side-view worlds (`rigid2d`)
  if (backdrop === 'rigid2d' && v0 < 0.05 && v1 > 0) {
    const gy = g.pv(0);
    ctx.fillStyle = '#18202e';
    ctx.fillRect(x, gy, w, y + h - gy);
    ctx.strokeStyle = '#475569';
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(x, gy + 0.5);
    ctx.lineTo(x + w, gy + 0.5);
    ctx.stroke();
  } else {
    ctx.strokeStyle = '#243042';
    ctx.lineWidth = 1;
    ctx.strokeRect(x + 0.5, y + 0.5, w - 1, h - 1);
  }
  ctx.restore();
}

function drawBackdrop3D(ctx, g, backdrop, detail) {
  const { x, y, w, h, bounds3d, groundZ } = g;
  const [x0, x1, y0, y1, , z1] = bounds3d;

  ctx.save();
  ctx.fillStyle = SURFACE;
  ctx.fillRect(x, y, w, h);

  // Flat ground plane quad at z = groundZ (clipped against near plane)
  const floorQuad = clipPolyNear3D(g, [
    [x0, y0, groundZ],
    [x1, y0, groundZ],
    [x1, y1, groundZ],
    [x0, y1, groundZ],
  ], NEAR_Z);

  if (floorQuad.length >= 3) {
    ctx.beginPath();
    floorQuad.forEach((pt, idx) => {
      const [px, py] = g.px(pt);
      if (idx === 0) ctx.moveTo(px, py);
      else ctx.lineTo(px, py);
    });
    ctx.closePath();
    ctx.fillStyle = backdrop === 'voxel3d' ? '#121b1a' : '#111722';
    ctx.fill();
  }

  // Crisp 1px perspective gridlines on floor z = groundZ (near-plane clipped)
  const dx = x1 - x0;
  const step = dx > 20 ? 2 : 1;
  const gridCol = 'rgba(71, 85, 105, 0.22)';
  const majorCol = 'rgba(100, 116, 139, 0.38)';

  ctx.lineWidth = detail ? 1 : 0.7;
  const sxStart = Math.ceil(x0 / step) * step;
  for (let gx = sxStart; gx <= x1 + 1e-4; gx += step) {
    const seg = clipSegNear3D(g, [gx, y0, groundZ], [gx, y1, groundZ], NEAR_Z);
    if (!seg) continue;
    const p1 = g.px(seg[0]);
    const p2 = g.px(seg[1]);
    const isMaj = Math.abs(Math.round(gx / (step * 4)) * step * 4 - gx) < 1e-3;
    ctx.strokeStyle = isMaj ? majorCol : gridCol;
    ctx.beginPath();
    ctx.moveTo(p1[0], p1[1]);
    ctx.lineTo(p2[0], p2[1]);
    ctx.stroke();
  }
  const syStart = Math.ceil(y0 / step) * step;
  for (let gy = syStart; gy <= y1 + 1e-4; gy += step) {
    const seg = clipSegNear3D(g, [x0, gy, groundZ], [x1, gy, groundZ], NEAR_Z);
    if (!seg) continue;
    const p1 = g.px(seg[0]);
    const p2 = g.px(seg[1]);
    const isMaj = Math.abs(Math.round(gy / (step * 4)) * step * 4 - gy) < 1e-3;
    ctx.strokeStyle = isMaj ? majorCol : gridCol;
    ctx.beginPath();
    ctx.moveTo(p1[0], p1[1]);
    ctx.lineTo(p2[0], p2[1]);
    ctx.stroke();
  }

  // Crisp 1px floor border (near-plane clipped)
  if (floorQuad.length >= 3) {
    ctx.beginPath();
    floorQuad.forEach((pt, idx) => {
      const [px, py] = g.px(pt);
      if (idx === 0) ctx.moveTo(px, py);
      else ctx.lineTo(px, py);
    });
    ctx.closePath();
    ctx.strokeStyle = '#334155';
    ctx.lineWidth = 1;
    ctx.stroke();
  }

  // Simple 3D axis indicator triad at (x0, y0, groundZ)
  if (detail) {
    const axisLen = Math.min(2.4, Math.max(1.2, (x1 - x0) * 0.11));
    const orig = [x0, y0, groundZ];
    const axes = [
      { to: [x0 + axisLen, y0, groundZ], col: '#f87171', lbl: 'X' },
      { to: [x0, y0 + axisLen, groundZ], col: '#4ade80', lbl: 'Y' },
      { to: [x0, y0, Math.min(z1, groundZ + axisLen)], col: '#38bdf8', lbl: 'Z' },
    ];
    ctx.font = '700 9px system-ui, sans-serif';
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    for (const ax of axes) {
      const seg = clipSegNear3D(g, orig, ax.to, NEAR_Z);
      if (!seg) continue;
      const po = g.px(seg[0]);
      const pe = g.px(seg[1]);
      ctx.beginPath();
      ctx.moveTo(po[0], po[1]);
      ctx.lineTo(pe[0], pe[1]);
      ctx.strokeStyle = ax.col;
      ctx.lineWidth = 1.25;
      ctx.stroke();
      if (g.depth(ax.to) >= NEAR_Z) {
        ctx.fillStyle = ax.col;
        ctx.fillText(ax.lbl, pe[0] + (pe[0] - po[0]) * 0.22, pe[1] + (pe[1] - po[1]) * 0.22);
      }
    }
    ctx.textBaseline = 'alphabetic';
  }
  ctx.restore();
}

// =========================================================================
// Clean Flat OGMR Overlays (Links, Force Field Arrows, Pills, Callouts)
// =========================================================================

function drawStyledLink(ctx, g, a, b, color, opts = {}) {
  const { dashed = false, width = 1.5, label = null, detail = true, kind = 'tether' } = opts;
  const seg = g.is3d ? clipSegNear3D(g, a, b, NEAR_Z) : [a, b];
  if (!seg) return;
  const [x1, y1] = g.px(seg[0]);
  const [x2, y2] = g.px(seg[1]);
  const dx = x2 - x1;
  const dy = y2 - y1;
  const len = Math.hypot(dx, dy);
  if (len < 1) return;
  const ux = dx / len;
  const uy = dy / len;
  const nx = -uy;
  const ny = ux;
  const hex = asHex(color, '#38bdf8');

  ctx.save();
  if (kind === 'chain') {
    const segs = Math.max(4, Math.min(12, Math.round(len / 18)));
    ctx.beginPath();
    ctx.moveTo(x1, y1);
    for (let i = 1; i < segs; i++) {
      const t = i / segs;
      const side = i % 2 === 0 ? 1 : -1;
      const amp = Math.min(5, len * 0.06) * side;
      ctx.lineTo(x1 + dx * t + nx * amp, y1 + dy * t + ny * amp);
    }
    ctx.lineTo(x2, y2);
    ctx.strokeStyle = hex;
    ctx.lineWidth = Math.max(1.8, width);
    ctx.stroke();
  } else if (kind === 'beam') {
    ctx.lineCap = 'round';
    ctx.beginPath();
    ctx.moveTo(x1, y1);
    ctx.lineTo(x2, y2);
    ctx.strokeStyle = hex;
    ctx.lineWidth = Math.max(2.0, width) + 1.2;
    ctx.stroke();
    ctx.beginPath();
    ctx.moveTo(x1, y1);
    ctx.lineTo(x2, y2);
    ctx.strokeStyle = 'rgba(255,255,255,0.82)';
    ctx.lineWidth = Math.max(0.9, Math.min(2.6, width * 0.36));
    ctx.stroke();
    ctx.lineCap = 'butt';
  } else {
    // Simple clean tether line
    ctx.beginPath();
    ctx.moveTo(x1, y1);
    ctx.lineTo(x2, y2);
    if (dashed || kind === 'tether') ctx.setLineDash([5, 4]);
    ctx.strokeStyle = hex;
    ctx.lineWidth = width;
    ctx.stroke();
    ctx.setLineDash([]);
  }

  // Flat endpoint dots
  ctx.fillStyle = hex;
  ctx.beginPath();
  ctx.arc(x1, y1, detail ? 2.5 : 1.8, 0, Math.PI * 2);
  ctx.arc(x2, y2, detail ? 2.5 : 1.8, 0, Math.PI * 2);
  ctx.fill();

  if (detail && label) {
    ctx.font = '600 9px system-ui, sans-serif';
    ctx.fillStyle = INK;
    ctx.textAlign = 'center';
    ctx.fillText(label, (x1 + x2) * 0.5, (y1 + y2) * 0.5 - 5);
  }
  ctx.restore();
}

function drawFlatArrow(ctx, x1, y1, x2, y2, head = 4) {
  const dx = x2 - x1;
  const dy = y2 - y1;
  const len = Math.hypot(dx, dy);
  if (len < 1) return;
  const ux = dx / len;
  const uy = dy / len;
  ctx.beginPath();
  ctx.moveTo(x1, y1);
  ctx.lineTo(x2, y2);
  ctx.lineTo(x2 - ux * head - uy * (head * 0.6), y2 - uy * head + ux * (head * 0.6));
  ctx.moveTo(x2, y2);
  ctx.lineTo(x2 - ux * head + uy * (head * 0.6), y2 - uy * head - ux * (head * 0.6));
  ctx.stroke();
}

function drawFieldMotif2D(ctx, cx, cy, r, hex, fieldKind, detail) {
  if (!fieldKind || !detail || r < 10) return;
  ctx.save();
  ctx.strokeStyle = alpha(hex, 0.72);
  ctx.lineWidth = 1.2;

  if (fieldKind === 'vortex') {
    // Clean tangential directional arcs
    const arms = 4;
    const rr = r * 0.58;
    for (let k = 0; k < arms; k++) {
      const a0 = (k * Math.PI * 2) / arms;
      const a1 = a0 + 0.9;
      ctx.beginPath();
      ctx.arc(cx, cy, rr, a0, a1);
      ctx.stroke();
      const ex = cx + Math.cos(a1) * rr;
      const ey = cy + Math.sin(a1) * rr;
      const tx = -Math.sin(a1);
      const ty = Math.cos(a1);
      drawFlatArrow(ctx, ex - tx * 5, ey - ty * 5, ex, ey, 3.8);
    }
  } else if (fieldKind === 'attract') {
    const spokes = 4;
    for (let k = 0; k < spokes; k++) {
      const a = (k * Math.PI * 2) / spokes + Math.PI / 4;
      drawFlatArrow(
        ctx,
        cx + Math.cos(a) * r * 0.78,
        cy + Math.sin(a) * r * 0.78,
        cx + Math.cos(a) * r * 0.34,
        cy + Math.sin(a) * r * 0.34,
        4,
      );
    }
  } else if (fieldKind === 'repel') {
    const spokes = 4;
    for (let k = 0; k < spokes; k++) {
      const a = (k * Math.PI * 2) / spokes + Math.PI / 4;
      drawFlatArrow(
        ctx,
        cx + Math.cos(a) * r * 0.32,
        cy + Math.sin(a) * r * 0.32,
        cx + Math.cos(a) * r * 0.78,
        cy + Math.sin(a) * r * 0.78,
        4,
      );
    }
  } else if (fieldKind === 'levitate' || fieldKind === 'gravity') {
    const cols = [-0.36, 0, 0.36];
    for (const c of cols) {
      const px = cx + c * r;
      drawFlatArrow(ctx, px, cy + r * 0.34, px, cy - r * 0.34, 4);
    }
  } else if (fieldKind === 'barrier') {
    // Crisp flat inner hexagon outline
    ctx.beginPath();
    for (let k = 0; k <= 6; k++) {
      const a = (k * Math.PI * 2) / 6;
      const px = cx + Math.cos(a) * (r * 0.88);
      const py = cy + Math.sin(a) * (r * 0.88);
      if (k === 0) ctx.moveTo(px, py);
      else ctx.lineTo(px, py);
    }
    ctx.stroke();
  }
  ctx.restore();
}

function drawPolygonDrawable(ctx, g, pts, strokeCol, fillCol, dash, labelText, detail, opts = {}) {
  const hex = asHex(strokeCol, '#a78bfa');

  // True 3D wall slab & pitched 3D cone rendering when shape metadata is present
  if (g.is3d && opts.shape && opts.center) {
    const sh = opts.shape;
    if (sh.kind === 'wall') {
      const basis = makeSpatialBasis3D(opts.forward, opts.normal);
      const ht = Math.max(0.1, (sh.thickness ?? 1) * 0.5);
      const hw = Math.max(0.2, (sh.width ?? 4) * 0.5);
      const bounds = drawWallBox3D(
        ctx, g, opts.center, basis, ht, hw, hw,
        fillCol ?? alpha(hex, 0.12), hex, opts.fieldKind === 'barrier' ? null : dash,
      );
      if (bounds && detail) {
        let labelY = bounds.minY - 4;
        if (opts.hp !== undefined && opts.fieldKind === 'barrier') {
          drawBarrierHpBar(ctx, bounds.cx, bounds.minY - 2, opts.hp, bounds.width * 0.7);
          labelY -= 7;
        }
        if (labelText) {
          ctx.save();
          ctx.font = '600 9.5px system-ui, sans-serif';
          ctx.fillStyle = INK;
          ctx.textAlign = 'center';
          ctx.fillText(labelText, bounds.cx, labelY);
          ctx.restore();
        }
      }
      return;
    }
    if (sh.kind === 'cone') {
      const half = clamp((sh.angle ?? 1.0) * 0.5, 0.05, Math.PI);
      const bounds = drawCone3D(
        ctx, g, opts.center, opts.forward, opts.normal,
        sh.range ?? opts.radius ?? 4, half,
        fillCol ?? alpha(hex, 0.12), hex, opts.fieldKind === 'barrier' ? null : dash,
      );
      if (bounds && detail) {
        let labelY = bounds.minY - 4;
        if (opts.hp !== undefined && opts.fieldKind === 'barrier') {
          drawBarrierHpBar(ctx, bounds.cx, bounds.minY - 2, opts.hp, bounds.width * 0.7);
          labelY -= 7;
        }
        if (labelText) {
          ctx.save();
          ctx.font = '600 9.5px system-ui, sans-serif';
          ctx.fillStyle = INK;
          ctx.textAlign = 'center';
          ctx.fillText(labelText, bounds.cx, labelY);
          ctx.restore();
        }
      }
      return;
    }
  }

  if (!pts || pts.length < 2) return;
  let clipped;
  if (g.is3d) {
    if (pts.length === 2) {
      const seg = clipSegNear3D(g, pts[0], pts[1], NEAR_Z);
      if (!seg) return;
      clipped = seg;
    } else {
      clipped = clipPolyNear3D(g, pts, NEAR_Z);
      if (clipped.length < 3) return;
    }
  } else {
    clipped = pts;
  }

  const proj = clipped.map((p) => g.px(p));
  let holeProj = null;
  if (opts.holePts && opts.holePts.length >= 3) {
    const holeClip = g.is3d ? clipPolyNear3D(g, opts.holePts, NEAR_Z) : opts.holePts;
    if (holeClip.length >= 3) {
      holeProj = holeClip.map((p) => g.px(p));
    }
  }

  ctx.save();
  ctx.beginPath();
  proj.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y)));
  if (proj.length >= 3) ctx.closePath();
  if (holeProj) {
    holeProj.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y)));
    ctx.closePath();
  }
  ctx.fillStyle = fillCol ?? alpha(hex, 0.11);
  if (proj.length >= 3) ctx.fill(holeProj ? 'evenodd' : 'nonzero');
  const useDash = opts.fieldKind === 'barrier' ? null : dash;
  if (useDash) ctx.setLineDash(useDash);
  ctx.strokeStyle = hex;
  ctx.lineWidth = opts.fieldKind === 'barrier' ? 1.6 : 1.35;
  ctx.stroke();
  ctx.setLineDash([]);

  let cx = 0;
  let cy = 0;
  let minY = Infinity;
  let minX = Infinity;
  let maxX = -Infinity;
  let maxDist = 0;
  for (const [x, y] of proj) {
    cx += x;
    cy += y;
    if (y < minY) minY = y;
    if (x < minX) minX = x;
    if (x > maxX) maxX = x;
  }
  cx /= proj.length;
  cy /= proj.length;
  for (const [x, y] of proj) {
    const dd = Math.hypot(x - cx, y - cy);
    if (dd > maxDist) maxDist = dd;
  }

  if (opts.fieldKind && opts.fieldKind !== 'barrier' && detail && !holeProj) {
    drawFieldMotif2D(ctx, cx, cy, maxDist * 0.75, hex, opts.fieldKind, detail);
  }

  if (detail) {
    let labelY = minY - 4;
    if (opts.hp !== undefined && opts.fieldKind === 'barrier') {
      drawBarrierHpBar(ctx, cx, minY - 2, opts.hp, (maxX - minX) * 0.7);
      labelY -= 7;
    }
    if (labelText) {
      ctx.font = '600 9.5px system-ui, sans-serif';
      ctx.fillStyle = INK;
      ctx.textAlign = 'center';
      ctx.fillText(labelText, cx, labelY);
    }
  }
  ctx.restore();
}

function formatStatusPill(rawTag) {
  const s = String(rawTag).trim();
  const l = s.toLowerCase();
  if (l === 'burning' || l === 'burn') return { text: 'BURN', bg: '#431407', fg: '#fdba74', bd: '#f97316' };
  if (l === 'wet') return { text: 'WET', bg: '#172554', fg: '#93c5fd', bd: '#3b82f6' };
  if (l === 'oiled' || l === 'oil') return { text: 'OIL', bg: '#451a03', fg: '#fcd34d', bd: '#b45309' };
  if (l === 'frozen' || l === 'frost' || l === 'ice') return { text: 'FRZ', bg: '#083344', fg: '#a5f3fc', bd: '#22d3ee' };
  if (l.startsWith('vuln')) return { text: 'VULN', bg: '#4c0519', fg: '#fda4af', bd: '#f43f5e' };
  if (l.startsWith('poison')) return { text: 'PSN', bg: '#052e16', fg: '#86efac', bd: '#22c55e' };
  if (l === 'acid') return { text: 'ACID', bg: '#1a2e05', fg: '#d9f99d', bd: '#84cc16' };
  if (l === 'charged') return { text: 'ZAP', bg: '#422006', fg: '#fef08a', bd: '#facc15' };
  if (l.startsWith('shield')) return { text: s.replace(/^shield\s*/i, 'SHD '), bg: '#083344', fg: '#67e8f9', bd: '#22d3ee' };
  if (l === 'anchored') return { text: 'ANCH', bg: '#451a03', fg: '#fde68a', bd: '#f59e0b' };
  if (l === 'cloaked') return { text: 'CLK', bg: '#1e1b4b', fg: '#c7d2fe', bd: '#6366f1' };
  if (l === 'levitate' || l.startsWith('lift')) return { text: 'LEV', bg: '#2e1065', fg: '#ddd6fe', bd: '#a78bfa' };
  if (l.startsWith('haste')) return { text: 'HAST', bg: '#083344', fg: '#67e8f9', bd: '#06b6d4' };
  if (l.startsWith('slow')) return { text: 'SLOW', bg: '#1e293b', fg: '#cbd5e1', bd: '#64748b' };
  if (l === 'powder' || l === 'keg' || l === 'explosive') return { text: 'BOOM', bg: '#450a0a', fg: '#fca5a5', bd: '#ef4444' };
  if (l === 'bleed') return { text: 'BLD', bg: '#450a0a', fg: '#fca5a5', bd: '#dc2626' };
  if (l === 'slimed' || l === 'slime') return { text: 'SLM', bg: '#1a2e05', fg: '#bef264', bd: '#84cc16' };
  if (l.startsWith('imbue:')) return { text: s.slice(6).toUpperCase().slice(0, 5), bg: '#1a2e05', fg: '#d9f99d', bd: '#a3e635' };
  return { text: s.toUpperCase().slice(0, 6), bg: '#1e293b', fg: '#e2e8f0', bd: '#475569' };
}

function drawStatusPills(ctx, x, y, tags) {
  if (!tags || !tags.length) return;
  ctx.save();
  ctx.font = '700 8px system-ui, sans-serif';
  const maxShow = 3;
  const shown = tags.slice(0, maxShow).map(formatStatusPill);
  if (tags.length > maxShow) {
    shown.push({ text: `+${tags.length - maxShow}`, bg: '#1e293b', fg: '#94a3b8', bd: '#475569' });
  }
  const gap = 2.5;
  const padX = 3.5;
  const h = 11;
  const widths = shown.map((p) => ctx.measureText(p.text).width + padX * 2);
  const totalW = widths.reduce((a, b) => a + b, 0) + gap * (shown.length - 1);
  let curX = x - totalW * 0.5;
  ctx.textAlign = 'left';
  ctx.textBaseline = 'middle';
  for (let i = 0; i < shown.length; i++) {
    const p = shown[i];
    const pw = widths[i];
    ctx.fillStyle = p.bg;
    ctx.fillRect(curX, y, pw, h);
    ctx.strokeStyle = p.bd;
    ctx.lineWidth = 0.8;
    ctx.strokeRect(curX + 0.4, y + 0.4, pw - 0.8, h - 0.8);
    ctx.fillStyle = p.fg;
    ctx.fillText(p.text, curX + padX, y + h * 0.5 + 0.5);
    curX += pw + gap;
  }
  ctx.restore();
}

function drawCalloutBadge(ctx, sx, sy, text, color, progress = 0) {
  if (!text) return;
  const p = clamp(progress, 0, 1);
  const fade = p < 0.72 ? 1 : clamp((1 - p) / 0.28, 0, 1);
  if (fade <= 0.02) return;
  const hex = asHex(color, '#fde047');
  const cy = sy - 12 - p * 18;

  ctx.save();
  ctx.globalAlpha *= fade;
  ctx.font = '700 9.5px system-ui, sans-serif';
  const tw = ctx.measureText(text).width;
  const pw = tw + 10;
  const ph = 15;
  const bx = sx - pw * 0.5;
  const by = cy - ph * 0.5;

  drawRoundedRectPath(ctx, bx, by, pw, ph, 3);
  ctx.fillStyle = 'rgba(13, 17, 23, 0.92)';
  ctx.fill();
  ctx.strokeStyle = hex;
  ctx.lineWidth = 1;
  ctx.stroke();

  ctx.fillStyle = mixHex(hex, '#ffffff', 0.25);
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.fillText(text, sx, cy + 0.5);
  ctx.restore();
}

// =========================================================================
// Flat-Shaded 3D Perspective Drawables (Ball, Solid, Voxel, Zone)
// =========================================================================

function draw3DDropShadow(ctx, g, p, radius) {
  const h = Math.max(0, p[2] - g.groundZ);
  const foot = [p[0], p[1], g.groundZ];
  if (g.depth(foot) < NEAR_Z) return;
  const [sx, sy] = g.px(foot);
  const sr = Math.max(2, radius * g.scaleAt(foot) * clamp(1 - h * 0.04, 0.45, 1.0));

  ctx.save();
  ctx.beginPath();
  ctx.ellipse(sx, sy, sr, sr * 0.44, 0, 0, Math.PI * 2);
  ctx.fillStyle = 'rgba(0, 0, 0, 0.34)';
  ctx.fill();

  if (h > 0.6) {
    const seg = clipSegNear3D(g, p, foot, NEAR_Z);
    if (seg) {
      const [bx, by] = g.px(seg[0]);
      const [fx, fy] = g.px(seg[1]);
      ctx.beginPath();
      ctx.moveTo(bx, by);
      ctx.lineTo(fx, fy);
      ctx.setLineDash([2, 3]);
      ctx.strokeStyle = 'rgba(148, 163, 184, 0.22)';
      ctx.lineWidth = 1;
      ctx.stroke();
      ctx.setLineDash([]);
    }
  }
  ctx.restore();
}

function drawBall3D(ctx, g, d, opts) {
  const { ghost, detail } = opts;
  if (g.depth(d.p) < 0.25) return;
  const [x, y] = g.px(d.p);
  const r = Math.max(2.4, d.r * g.scaleAt(d.p));
  const hex = asHex(d.c, '#e5e7eb');
  const mat = inferMaterialKind(d);

  ctx.save();
  if (d.alpha !== undefined) ctx.globalAlpha *= clamp(d.alpha, 0.18, 1);

  if (d.ring && !ghost) {
    const ringHex = asHex(d.ring, '#22d3ee');
    ctx.beginPath();
    ctx.arc(x, y, r + 3.2, 0, Math.PI * 2);
    ctx.strokeStyle = ringHex;
    ctx.lineWidth = 1.6;
    ctx.stroke();
  }

  // Clean flat circle fill + crisp 1px dark border
  ctx.beginPath();
  ctx.arc(x, y, r, 0, Math.PI * 2);
  ctx.fillStyle = mat === 'ice' ? alpha(hex, 0.85) : hex;
  ctx.fill();
  ctx.strokeStyle = mat === 'ice' ? '#a5f3fc' : 'rgba(11, 15, 22, 0.78)';
  ctx.lineWidth = 1;
  ctx.stroke();
  ctx.restore();

  if (detail && !ghost) {
    if (d.hp !== undefined && d.hp < 0.999) {
      const bw = Math.max(16, 2.0 * r);
      ctx.fillStyle = '#0d1117';
      ctx.fillRect(x - bw * 0.5, y - r - 7, bw, 3);
      ctx.fillStyle = d.hp > 0.5 ? '#4ade80' : d.hp > 0.2 ? '#facc15' : '#ef4444';
      ctx.fillRect(x - bw * 0.5, y - r - 7, bw * clamp(d.hp, 0, 1), 3);
    }
    if (d.tags && d.tags.length) {
      drawStatusPills(ctx, x, y + r + 4, d.tags);
    }
  }
}

function drawSolid3D(ctx, g, d, opts) {
  const { ghost, detail } = opts;
  if (!d.pts || d.pts.length === 0) return;

  if (d.pts.length !== 8) {
    const inFront = d.pts.filter((p) => g.depth(p) >= NEAR_Z);
    if (inFront.length < 3) return;
    const h = hull(inFront.map((p) => g.px(p)));
    if (h.length < 3) return;
    ctx.beginPath();
    h.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y)));
    ctx.closePath();
    ctx.fillStyle = d.c;
    ctx.fill();
    ctx.strokeStyle = 'rgba(11, 15, 22, 0.75)';
    ctx.lineWidth = 1;
    ctx.stroke();
    return;
  }

  const pts = d.pts;
  let anyInFront = false;
  for (const p of pts) {
    if (g.depth(p) >= NEAR_Z) { anyInFront = true; break; }
  }
  if (!anyInFront) return;

  const hex = asHex(d.c, '#b7791f');
  const mat = inferMaterialKind(d);
  const dmg = d.hp !== undefined ? clamp(1 - d.hp, 0, 1) : 0;

  // Back-face cull & sort visible faces back-to-front with crisp 3-tone flat shading
  const visible = [];
  for (const f of SOLID_FACES) {
    const v0 = pts[f[0]];
    const v1 = pts[f[1]];
    const v2 = pts[f[2]];
    const v3 = pts[f[3]];
    const fc = [
      (v0[0] + v1[0] + v2[0] + v3[0]) * 0.25,
      (v0[1] + v1[1] + v2[1] + v3[1]) * 0.25,
      (v0[2] + v1[2] + v2[2] + v3[2]) * 0.25,
    ];
    const n = vNorm(vCross(vSub(v1, v0), vSub(v2, v0)));
    const toCam = vSub(g.eye, fc);
    if (vDot(n, toCam) <= 0) continue;
    const clipped = clipPolyNear3D(g, [v0, v1, v2, v3], NEAR_Z);
    if (clipped.length < 3) continue;
    const ndotl = Math.max(0, vDot(n, LIGHT_DIR_3D));
    const lit = ndotl > 0.65 ? 1.08 : ndotl > 0.24 ? 0.85 : 0.64;
    visible.push({ clipped, depth: g.depth(fc), lit });
  }
  if (visible.length === 0) return;
  visible.sort((a, b) => b.depth - a.depth);

  let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
  ctx.save();
  for (const vf of visible) {
    ctx.beginPath();
    vf.clipped.forEach((pt, idx) => {
      const [px, py] = g.px(pt);
      if (px < minX) minX = px;
      if (px > maxX) maxX = px;
      if (py < minY) minY = py;
      if (py > maxY) maxY = py;
      if (idx === 0) ctx.moveTo(px, py);
      else ctx.lineTo(px, py);
    });
    ctx.closePath();

    const faceCol = dmg > 0.15 ? mixHex(hex, '#1f2937', dmg * 0.35) : hex;
    ctx.fillStyle = mat === 'ice' ? alpha(shade(faceCol, vf.lit), 0.82) : shade(faceCol, vf.lit);
    ctx.fill();

    ctx.strokeStyle = mat === 'ice' ? 'rgba(165, 243, 252, 0.55)' : 'rgba(11, 15, 22, 0.72)';
    ctx.lineWidth = detail ? 1 : 0.6;
    ctx.stroke();
  }

  const cx = (minX + maxX) * 0.5;
  const cy = (minY + maxY) * 0.5;

  if (d.ring && !ghost) {
    const ringHex = asHex(d.ring, '#22d3ee');
    const rr = Math.hypot(maxX - minX, maxY - minY) * 0.54 + 3;
    ctx.beginPath();
    ctx.arc(cx, cy, rr, 0, Math.PI * 2);
    ctx.strokeStyle = ringHex;
    ctx.lineWidth = 1.6;
    ctx.stroke();
  }
  ctx.restore();

  if (detail && !ghost) {
    if (d.hp !== undefined && d.hp < 0.999) {
      const bw = Math.max(16, maxX - minX);
      ctx.fillStyle = '#0d1117';
      ctx.fillRect(cx - bw * 0.5, minY - 6, bw, 3);
      ctx.fillStyle = d.hp > 0.5 ? '#4ade80' : d.hp > 0.2 ? '#facc15' : '#ef4444';
      ctx.fillRect(cx - bw * 0.5, minY - 6, bw * clamp(d.hp, 0, 1), 3);
    }
    if (d.tags && d.tags.length) {
      drawStatusPills(ctx, cx, maxY + 4, d.tags);
    }
  }
}

function drawZone3D(ctx, g, d, opts) {
  const { ghost, detail } = opts;
  const [px, py, pz] = d.p;
  const r = Math.max(0.2, d.r);
  if (g.depth(d.p) < NEAR_Z - r) return;
  const hex = asHex(d.c, '#a78bfa');
  const fieldKind = inferFieldKind(d);
  const segs = detail ? 28 : 16;

  const sampleRing = (fn) => {
    const pts = [];
    for (let i = 0; i < segs; i++) {
      pts.push(fn((i * Math.PI * 2) / segs));
    }
    return pts;
  };

  const eqPts = sampleRing((a) => [px + Math.cos(a) * r, py + Math.sin(a) * r, pz]);
  const eqClip = clipPolyNear3D(g, eqPts, NEAR_Z);
  if (eqClip.length < 3) return;

  ctx.save();
  ctx.beginPath();
  eqClip.forEach((pt, idx) => {
    const [sx, sy] = g.px(pt);
    if (idx === 0) ctx.moveTo(sx, sy);
    else ctx.lineTo(sx, sy);
  });
  ctx.closePath();
  ctx.fillStyle = alpha(hex, 0.08);
  ctx.fill();
  ctx.strokeStyle = alpha(hex, 0.85);
  ctx.lineWidth = detail ? (fieldKind === 'barrier' ? 1.55 : 1.3) : 1;
  ctx.stroke();

  // Two subtle meridian rings for 3D spherical volume legibility (near-plane clipped)
  ctx.setLineDash([4, 4]);
  ctx.strokeStyle = alpha(hex, 0.42);
  ctx.lineWidth = detail ? 1 : 0.7;
  strokePolyline3D(ctx, g, sampleRing((a) => [px + Math.cos(a) * r, py, pz + Math.sin(a) * r]), true);
  strokePolyline3D(ctx, g, sampleRing((a) => [px, py + Math.cos(a) * r, pz + Math.sin(a) * r]), true);
  ctx.setLineDash([]);

  // Clean flat directional arrows for 3D force fields (near-plane clipped)
  if (detail && !ghost && fieldKind) {
    ctx.strokeStyle = alpha(hex, 0.78);
    ctx.lineWidth = 1.2;
    const arrow3D = (ptA, ptB) => {
      const seg = clipSegNear3D(g, ptA, ptB, NEAR_Z);
      if (!seg) return;
      const s1 = g.px(seg[0]);
      const s2 = g.px(seg[1]);
      drawFlatArrow(ctx, s1[0], s1[1], s2[0], s2[1], 4);
    };
    if (fieldKind === 'vortex') {
      for (let k = 0; k < 4; k++) {
        const a0 = (k * Math.PI * 2) / 4;
        const a1 = a0 + 0.75;
        arrow3D(
          [px + Math.cos(a0) * r * 0.6, py + Math.sin(a0) * r * 0.6, pz],
          [px + Math.cos(a1) * r * 0.6, py + Math.sin(a1) * r * 0.6, pz],
        );
      }
    } else if (fieldKind === 'levitate' || fieldKind === 'gravity') {
      for (let k = 0; k < 4; k++) {
        const a = (k * Math.PI * 2) / 4;
        const rx = px + Math.cos(a) * r * 0.4;
        const ry = py + Math.sin(a) * r * 0.4;
        arrow3D([rx, ry, pz - r * 0.35], [rx, ry, pz + r * 0.35]);
      }
    } else if (fieldKind === 'attract' || fieldKind === 'repel') {
      const rIn = r * 0.32;
      const rOut = r * 0.78;
      for (let k = 0; k < 4; k++) {
        const a = (k * Math.PI * 2) / 4 + Math.PI / 4;
        const pIn = [px + Math.cos(a) * rIn, py + Math.sin(a) * rIn, pz];
        const pOut = [px + Math.cos(a) * rOut, py + Math.sin(a) * rOut, pz];
        if (fieldKind === 'attract') arrow3D(pOut, pIn);
        else arrow3D(pIn, pOut);
      }
    }
  }

  const topPt = [px, py, pz + r];
  if (detail && !ghost && g.depth(topPt) >= NEAR_Z) {
    const top = g.px(topPt);
    let labelY = top[1] - 4;
    if (d.hp !== undefined && fieldKind === 'barrier') {
      const approxW = Math.max(24, Math.min(52, r * g.scaleAt(d.p) * 1.1));
      drawBarrierHpBar(ctx, top[0], top[1] - 2, d.hp, approxW);
      labelY -= 7;
    }
    if (d.label) {
      ctx.font = '600 9.5px system-ui, sans-serif';
      ctx.fillStyle = INK;
      ctx.textAlign = 'center';
      ctx.fillText(d.label, top[0], labelY);
    }
  }
  ctx.restore();
}

function enqueueVoxels3D(queue, g, d, opts) {
  const { ghost, detail } = opts;
  const [nx, ny, nz] = d.n;
  const total = nx * ny * nz;
  const mats = new Uint8Array(total);
  for (let i = 0; i < total && i < d.data.length; i++) {
    const m = decodeMatIndex(d.data, i);
    mats[i] = m > 0 ? m : 0;
  }

  const isTranslucent = new Uint8Array(d.pal.length);
  for (let m = 1; m < d.pal.length; m++) {
    const col = String(d.pal[m] ?? '').toLowerCase();
    if (col === '#3b82f6' || col === '#67e8f9') isTranslucent[m] = 1;
  }

  const at = (vx, vy, vz) => {
    if (vx < 0 || vy < 0 || vz < 0 || vx >= nx || vy >= ny || vz >= nz) return 0;
    return mats[vx + nx * (vy + ny * vz)];
  };

  const isFaceExposed = (m, nb) => {
    if (nb === 0) return true;
    if (isTranslucent[m]) return nb !== m && isTranslucent[nb] === 1;
    return isTranslucent[nb] === 1;
  };

  const ox = d.o[0];
  const oy = d.o[1];
  const oz = d.o[2];
  const cell = d.cell;
  const eye = g.eye;

  const drawQuad = (ctx, q0, q1, q2, q3, fill, stroke) => {
    const d0 = g.depth(q0);
    const d1 = g.depth(q1);
    const d2 = g.depth(q2);
    const d3 = g.depth(q3);
    if (d0 < NEAR_Z && d1 < NEAR_Z && d2 < NEAR_Z && d3 < NEAR_Z) return;
    ctx.beginPath();
    if (d0 >= NEAR_Z && d1 >= NEAR_Z && d2 >= NEAR_Z && d3 >= NEAR_Z) {
      const p0 = g.px(q0);
      const p1 = g.px(q1);
      const p2 = g.px(q2);
      const p3 = g.px(q3);
      ctx.moveTo(p0[0], p0[1]);
      ctx.lineTo(p1[0], p1[1]);
      ctx.lineTo(p2[0], p2[1]);
      ctx.lineTo(p3[0], p3[1]);
    } else {
      const clipped = clipPolyNear3D(g, [q0, q1, q2, q3], NEAR_Z);
      if (clipped.length < 3) return;
      clipped.forEach((pt, idx) => {
        const sp = g.px(pt);
        if (idx === 0) ctx.moveTo(sp[0], sp[1]);
        else ctx.lineTo(sp[0], sp[1]);
      });
    }
    ctx.closePath();
    ctx.fillStyle = fill;
    ctx.fill();
    if (stroke) {
      ctx.strokeStyle = stroke;
      ctx.lineWidth = 0.75;
      ctx.stroke();
    }
  };

  for (let vz = 0; vz < nz; vz++) {
    const z0 = oz + vz * cell;
    const z1 = z0 + cell;
    const wz = z0 + cell * 0.5;
    const dzCam = eye[2] - wz;
    for (let vy = 0; vy < ny; vy++) {
      const y0 = oy + vy * cell;
      const y1 = y0 + cell;
      const wy = y0 + cell * 0.5;
      const dyCam = eye[1] - wy;
      const rowBase = nx * (vy + ny * vz);
      for (let vx = 0; vx < nx; vx++) {
        const idx = vx + rowBase;
        const m = mats[idx];
        if (m <= 0 || m >= d.pal.length || !d.pal[m]) continue;

        const x0 = ox + vx * cell;
        const x1 = x0 + cell;
        const wx = x0 + cell * 0.5;
        const dxCam = eye[0] - wx;

        const showPX = dxCam > 0 && isFaceExposed(m, at(vx + 1, vy, vz));
        const showNX = dxCam < 0 && isFaceExposed(m, at(vx - 1, vy, vz));
        const showPY = dyCam > 0 && isFaceExposed(m, at(vx, vy + 1, vz));
        const showNY = dyCam < 0 && isFaceExposed(m, at(vx, vy - 1, vz));
        const showPZ = dzCam > 0 && isFaceExposed(m, at(vx, vy, vz + 1));
        const showNZ = dzCam < 0 && isFaceExposed(m, at(vx, vy, vz - 1));

        if (!showPX && !showNX && !showPY && !showNY && !showPZ && !showNZ) continue;

        const depth = g.depth([wx, wy, wz]);
        if (depth < 0.25) continue;

        const baseHex = d.pal[m];
        const mk = !ghost && d.marks ? decodeMatIndex(d.marks, idx) : 0;
        const trans = isTranslucent[m] === 1;
        const edgeStroke = detail
          ? (mk === 2 ? 'rgba(103,232,249,0.85)'
            : mk === 3 ? 'rgba(190,242,100,0.85)'
            : mk === 1 ? 'rgba(249,115,22,0.85)'
            : trans ? 'rgba(186,230,253,0.35)'
            : 'rgba(11,15,22,0.48)')
          : null;

        queue.push({
          depth,
          draw: (ctx) => {
            ctx.save();
            if (trans) ctx.globalAlpha *= 0.78;

            if (showNZ) {
              drawQuad(ctx, [x0, y0, z0], [x0, y1, z0], [x1, y1, z0], [x1, y0, z0], shade(baseHex, 0.50), edgeStroke);
            }
            if (showNX) {
              drawQuad(ctx, [x0, y0, z0], [x0, y0, z1], [x0, y1, z1], [x0, y1, z0], shade(baseHex, 0.64), edgeStroke);
            }
            if (showPY) {
              drawQuad(ctx, [x0, y1, z0], [x0, y1, z1], [x1, y1, z1], [x1, y1, z0], shade(baseHex, 0.64), edgeStroke);
            }
            if (showNY) {
              drawQuad(ctx, [x0, y0, z0], [x1, y0, z0], [x1, y0, z1], [x0, y0, z1], shade(baseHex, 0.84), edgeStroke);
            }
            if (showPX) {
              drawQuad(ctx, [x1, y0, z0], [x1, y1, z0], [x1, y1, z1], [x1, y0, z1], shade(baseHex, 0.86), edgeStroke);
            }
            if (showPZ) {
              drawQuad(ctx, [x0, y0, z1], [x1, y0, z1], [x1, y1, z1], [x0, y1, z1], shade(baseHex, 1.08), edgeStroke);
            }
            ctx.restore();
          },
        });
      }
    }
  }
}

// =========================================================================
// Main World Drawing (2D Spatial, 3D Perspective, 0D Graph)
// =========================================================================

function findMatchingModifierForZone(d, modifiers) {
  if (!modifiers || !modifiers.length || !d) return null;
  if (d.cid !== undefined) {
    const byId = modifiers.find((m) => m.node === d.cid);
    if (byId) return byId;
  }
  if (!d.p) return null;
  const fk = inferFieldKind(d);
  for (const m of modifiers) {
    if (!m.pos) continue;
    const dist2 = Math.hypot(d.p[0] - m.pos[0], d.p[1] - m.pos[1], (d.p[2] ?? 0) - (m.pos[2] ?? 0));
    if (dist2 < 0.35 && (!fk || fk === shortName(m.concept))) {
      return m;
    }
  }
  return null;
}

export function drawWorld(ctx, g, panel, drawables, opts = {}) {
  if (panel?.is3d && opts.cam && camDiffers(g.cam, opts.cam)) {
    g = geom(panel, g.x, g.y, g.w, g.h, opts.cam);
  }
  const ghost = !!opts.ghost;
  const detail = opts.detail !== false;
  const now = opts.now ?? 0;
  const nodeOffsets = opts.nodeOffsets ?? null;
  const modifiers = opts.modifiers ?? opts.view?.modifiers ?? null;
  const baseAlpha = ghost ? 0.28 : 1;
  const backdrop = inferBackdrop(panel, drawables);

  ctx.save();
  ctx.globalAlpha = baseAlpha;

  // ---- 1. Flat-Shaded 3D Perspective Pipeline ----
  if (g.is3d) {
    if (!ghost) {
      drawBackdrop3D(ctx, g, backdrop, detail);
    }

    if (!ghost) {
      for (const d of drawables) {
        if (d.k === 'ball') {
          draw3DDropShadow(ctx, g, d.p, d.r);
        } else if (d.k === 'solid' && d.pts && d.pts.length >= 4) {
          let sx = 0, sy = 0, sz = 0;
          for (const p of d.pts) { sx += p[0]; sy += p[1]; sz += p[2]; }
          const n = d.pts.length;
          const center = [sx / n, sy / n, sz / n];
          const rad = Math.hypot(d.pts[0][0] - center[0], d.pts[0][1] - center[1]);
          draw3DDropShadow(ctx, g, center, Math.max(0.25, rad * 0.85));
        }
      }
    }

    const queue = [];
    const callouts = [];

    for (const d of drawables) {
      if (d.k === 'callout') {
        callouts.push(d);
      } else if (d.k === 'vox') {
        enqueueVoxels3D(queue, g, d, { ghost, detail });
      } else if (d.k === 'ball') {
        queue.push({
          depth: g.depth(d.p),
          draw: (c) => drawBall3D(c, g, d, { ghost, detail }),
        });
      } else if (d.k === 'solid') {
        let sx = 0, sy = 0, sz = 0;
        for (const p of d.pts) { sx += p[0]; sy += p[1]; sz += p[2]; }
        const n = Math.max(1, d.pts.length);
        queue.push({
          depth: g.depth([sx / n, sy / n, sz / n]),
          draw: (c) => drawSolid3D(c, g, d, { ghost, detail }),
        });
      } else if (d.k === 'zone') {
        const matchedMod = !ghost ? findMatchingModifierForZone(d, modifiers) : null;
        if (matchedMod && isNonCircularShape(matchedMod.shape)) continue;
        queue.push({
          depth: g.depth(d.p) + 0.05,
          draw: (c) => drawZone3D(c, g, d, { ghost, detail }),
        });
      } else if (d.k === 'poly' && d.pts?.length) {
        let sx = 0, sy = 0, sz = 0;
        for (const p of d.pts) { sx += p[0]; sy += p[1]; sz += p[2]; }
        const n = d.pts.length;
        const center = d.center ?? [sx / n, sy / n, sz / n];
        queue.push({
          depth: g.depth(center) + 0.04,
          draw: (c) => drawPolygonDrawable(c, g, d.pts, d.c, d.fill, [5, 3], !ghost ? d.label : null, detail, {
            fieldKind: inferFieldKind(d),
            holePts: d.holePts,
            hp: !ghost ? d.hp : undefined,
            shape: d.shape,
            forward: d.forward,
            normal: d.normal,
            center,
            radius: d.radius,
          }),
        });
      } else if (d.k === 'link') {
        const mid = [(d.a[0] + d.b[0]) * 0.5, (d.a[1] + d.b[1]) * 0.5, (d.a[2] + d.b[2]) * 0.5];
        queue.push({
          depth: g.depth(mid),
          draw: (c) => drawStyledLink(c, g, d.a, d.b, d.c, {
            dashed: !!d.dashed,
            label: !ghost ? d.label : null,
            detail,
            kind: inferLinkKind(d),
          }),
        });
      }
    }

    queue.sort((a, b) => b.depth - a.depth);
    for (const item of queue) item.draw(ctx);

    if (!ghost && detail) {
      for (const co of callouts) {
        const pt = co.p ?? co.pos;
        if (!pt || g.depth(pt) < 0.25) continue;
        const [sx, sy] = g.px(pt);
        const prog = co.progress !== undefined
          ? co.progress
          : (co.age !== undefined && co.ttl ? co.age / Math.max(0.05, co.ttl) : 0);
        drawCalloutBadge(ctx, sx, sy, co.text ?? co.label, co.c ?? co.color, prog);
      }
    }

    ctx.restore();
    return;
  }

  // ---- 2. Flat 2D Spatial & 0D Graph Pipeline ----
  if (!ghost && !g.isGraph) {
    drawBackdrop2D(ctx, g, panel, backdrop, detail);
  }

  const callouts = [];
  let graph0dRef = null;

  for (const d of drawables) {
    if (d.k === 'callout') {
      callouts.push(d);
    } else if (d.k === 'graph0d') {
      graph0dRef = d;
      drawGraph0D(ctx, g, d, {
        ghost,
        detail,
        castActorId: opts.castActorId,
        hoverActorId: opts.hoverActorId,
        nodeOffsets,
        now,
      });
    } else if (d.k === 'grid2') {
      drawGrid2D(ctx, g, d, { ghost, detail });
    } else if (d.k === 'vox') {
      const [nx, ny, nz] = d.n;
      const at = (x, y, z) => decodeMatIndex(d.data, x + nx * (y + ny * z));
      const c = d.cell * g.s;
      const depthAxis = 3 - panel.u - panel.v;
      const [A, B, D] = [d.n[panel.u], d.n[panel.v], d.n[depthAxis]];
      for (let a = 0; a < A; a++) {
        for (let b = 0; b < B; b++) {
          let hit = -1;
          let depth = 0;
          for (let k = 0; k < D; k++) {
            const kk = depthAxis === 2 ? D - 1 - k : k;
            const xyz = [0, 0, 0];
            xyz[panel.u] = a;
            xyz[panel.v] = b;
            xyz[depthAxis] = kk;
            const m = at(xyz[0], xyz[1], xyz[2]);
            if (m > 0) {
              hit = m;
              depth = k / Math.max(1, D - 1);
              break;
            }
          }
          if (hit <= 0 || hit >= d.pal.length || !d.pal[hit]) continue;
          const x = g.pu(d.o[panel.u] + a * d.cell);
          const y = g.pv(d.o[panel.v] + (b + 1) * d.cell);
          ctx.fillStyle = shade(d.pal[hit], 1.08 - 0.45 * depth);
          ctx.fillRect(x, y, c - 0.6, c - 0.6);
        }
      }
      if (!ghost && d.marks) {
        for (let i = 0; i < d.marks.length; i++) {
          const mk = decodeMatIndex(d.marks, i);
          if (mk <= 0 || decodeMatIndex(d.data, i) <= 0) continue;
          const xyz = [i % nx, Math.floor(i / nx) % ny, Math.floor(i / (nx * ny))];
          ctx.strokeStyle =
            mk === 2
              ? 'rgba(103,232,249,0.9)'
              : mk === 3
                ? 'rgba(190,242,100,0.9)'
                : 'rgba(249,115,22,0.9)';
          ctx.lineWidth = 1.2;
          ctx.strokeRect(g.pu(xyz[panel.u]) + 1, g.pv(xyz[panel.v] + 1) + 1, c - 2.4, c - 2.4);
        }
      }
    } else if (d.k === 'poly') {
      drawPolygonDrawable(ctx, g, d.pts, d.c, d.fill, [5, 3], !ghost ? d.label : null, detail, {
        fieldKind: inferFieldKind(d),
        holePts: d.holePts,
        hp: !ghost ? d.hp : undefined,
        shape: d.shape,
        forward: d.forward,
        normal: d.normal,
        center: d.center,
        radius: d.radius,
      });
    } else if (d.k === 'link') {
      drawStyledLink(ctx, g, d.a, d.b, d.c, {
        dashed: !!d.dashed,
        label: !ghost ? d.label : null,
        detail,
        kind: inferLinkKind(d),
      });
    } else if (d.k === 'solid') {
      const h = hull(d.pts.map((p) => g.px(p)));
      ctx.beginPath();
      h.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y)));
      ctx.closePath();
      ctx.fillStyle = d.c;
      ctx.fill();
      ctx.strokeStyle = d.ring && !ghost ? d.ring : 'rgba(11, 15, 22, 0.72)';
      ctx.lineWidth = d.ring && !ghost ? 1.8 : 1;
      ctx.stroke();
      if (detail && !ghost && d.hp !== undefined && d.hp < 0.999) bar(ctx, h, d.hp);
    } else if (d.k === 'ball') {
      drawBall2D(ctx, g, d, { ghost, detail });
    } else if (d.k === 'zone') {
      const matchedMod = !ghost ? findMatchingModifierForZone(d, modifiers) : null;
      if (matchedMod && isNonCircularShape(matchedMod.shape)) continue;
      const [x, y] = g.px(d.p);
      const r = Math.max(2, d.r * g.s);
      const hex = asHex(d.c, '#a78bfa');
      const fieldKind = inferFieldKind(d);
      ctx.beginPath();
      ctx.arc(x, y, r, 0, Math.PI * 2);
      ctx.fillStyle = alpha(hex, 0.09);
      ctx.fill();
      ctx.setLineDash(fieldKind === 'barrier' ? [] : [5, 3]);
      ctx.strokeStyle = hex;
      ctx.lineWidth = fieldKind === 'barrier' ? 1.6 : 1.25;
      ctx.stroke();
      ctx.setLineDash([]);
      if (!ghost && fieldKind) {
        drawFieldMotif2D(ctx, x, y, r, hex, fieldKind, detail);
      }
      if (detail && !ghost) {
        let labelY = y - r - 4;
        if (d.hp !== undefined && fieldKind === 'barrier') {
          drawBarrierHpBar(ctx, x, y - r - 2, d.hp, r * 1.3);
          labelY -= 7;
        }
        if (d.label) {
          ctx.font = '600 9.5px system-ui, sans-serif';
          ctx.fillStyle = INK;
          ctx.textAlign = 'center';
          ctx.fillText(d.label, x, labelY);
        }
      }
    }
  }

  if (!ghost && detail && callouts.length > 0) {
    const nodeById = graph0dRef ? new Map(graph0dRef.nodes.map((n) => [n.id, n])) : null;
    for (const co of callouts) {
      let pt = co.p ?? co.pos;
      if (nodeById && (co.nodeId || co.actorId)) {
        const nid = co.nodeId ?? co.actorId;
        const ov = nodeOffsets?.get(nid);
        if (ov) pt = [ov[0], ov[1], 0];
        else if (!pt) {
          const nd = nodeById.get(nid);
          if (nd) pt = [nd.x, nd.y, 0];
        }
      }
      if (!pt) continue;
      const [sx, sy] = g.px(pt);
      const prog = co.progress !== undefined
        ? co.progress
        : (co.age !== undefined && co.ttl ? co.age / Math.max(0.05, co.ttl) : 0);
      drawCalloutBadge(ctx, sx, sy - (g.isGraph ? 22 : 4), co.text ?? co.label, co.c ?? co.color, prog);
    }
  }

  ctx.restore();
}

function drawGrid2D(ctx, g, d, { ghost, detail }) {
  const c = d.cell * g.s;
  const isTileGrid = c >= 10 && d.w * d.h <= 900;

  const isWallMat = new Uint8Array(d.pal.length);
  for (let m = 1; m < d.pal.length; m++) {
    const col = String(d.pal[m] ?? '').toLowerCase();
    if (col === '#6b7280' || col === '#92400e' || col === '#94a3b8' || col === '#67e8f9') {
      isWallMat[m] = 1;
    }
  }

  for (let j = 0; j < d.h; j++) {
    const y = g.pv(d.o[1] + (j + 1) * d.cell);
    const row = j * d.w;
    for (let i = 0; i < d.w; i++) {
      const idx = row + i;
      const m = decodeMatIndex(d.data, idx);
      const x = g.pu(d.o[0] + i * d.cell);

      if (m > 0 && m < d.pal.length && d.pal[m]) {
        ctx.fillStyle = d.pal[m];
        ctx.fillRect(x, y, c + 0.5, c + 0.5);

        if (detail && !ghost && isTileGrid && isWallMat[m]) {
          ctx.strokeStyle = 'rgba(11, 15, 22, 0.55)';
          ctx.lineWidth = 1;
          ctx.strokeRect(x + 0.5, y + 0.5, c - 1, c - 1);
        }
      }

      if (!ghost) {
        if (d.heat) {
          const hl = decodeMatIndex(d.heat, idx);
          if (hl > 0) {
            ctx.fillStyle = `rgba(255,90,26,${0.10 + 0.06 * hl})`;
            ctx.fillRect(x, y, c + 0.5, c + 0.5);
          }
        }
        if (d.cold) {
          const cl = decodeMatIndex(d.cold, idx);
          if (cl > 0) {
            ctx.fillStyle = `rgba(56,189,248,${0.10 + 0.06 * cl})`;
            ctx.fillRect(x, y, c + 0.5, c + 0.5);
          }
        }
      }
    }
  }
}

function drawBall2D(ctx, g, d, { ghost, detail }) {
  const [x, y] = g.px(d.p);
  const r = Math.max(2.2, d.r * g.s);
  const hex = asHex(d.c, '#e5e7eb');
  const isCaster = d.label === 'caster';
  const prevAlpha = ctx.globalAlpha;

  if (d.alpha !== undefined) ctx.globalAlpha *= clamp(d.alpha, 0.18, 1);

  if (detail && !ghost && r >= 5) {
    ctx.beginPath();
    ctx.ellipse(x, y + r * 0.86, r * 0.82, r * 0.28, 0, 0, Math.PI * 2);
    ctx.fillStyle = 'rgba(0, 0, 0, 0.28)';
    ctx.fill();
  }

  if (isCaster && detail && !ghost) {
    ctx.save();
    ctx.beginPath();
    ctx.arc(x, y, r + 4.5, 0, Math.PI * 2);
    ctx.setLineDash([4, 3]);
    ctx.strokeStyle = 'rgba(56, 189, 248, 0.8)';
    ctx.lineWidth = 1.2;
    ctx.stroke();
    ctx.setLineDash([]);
    ctx.restore();
  }

  if (d.ring && !ghost) {
    const ringHex = asHex(d.ring, '#22d3ee');
    ctx.beginPath();
    ctx.arc(x, y, r + 3, 0, Math.PI * 2);
    ctx.strokeStyle = ringHex;
    ctx.lineWidth = 1.6;
    ctx.stroke();
  }

  // Clean solid flat circle fill + crisp 1px border
  ctx.beginPath();
  ctx.arc(x, y, r, 0, Math.PI * 2);
  ctx.fillStyle = hex;
  ctx.fill();
  if (detail && r >= 3.5) {
    ctx.strokeStyle = isCaster ? '#e0f2fe' : 'rgba(11, 15, 22, 0.78)';
    ctx.lineWidth = isCaster ? 1.4 : 1;
    ctx.stroke();
  }

  ctx.globalAlpha = prevAlpha;

  if (detail && !ghost) {
    if (d.hp !== undefined && d.hp < 0.999) {
      const bw = Math.max(16, 2.1 * r);
      ctx.fillStyle = '#0d1117';
      ctx.fillRect(x - bw * 0.5, y - r - 7, bw, 3);
      ctx.fillStyle = d.hp > 0.5 ? '#4ade80' : d.hp > 0.2 ? '#facc15' : '#ef4444';
      ctx.fillRect(x - bw * 0.5, y - r - 7, bw * clamp(d.hp, 0, 1), 3);
    }
    if (d.tags && d.tags.length) {
      drawStatusPills(ctx, x, y + r + 4, d.tags);
    }
  }
}

// =========================================================================
// Clean Flat 0D Graph World Renderer (`social` & `occult`)
// =========================================================================

function graphEdgeControlPoint(x1, y1, x2, y2, e) {
  const mx = (x1 + x2) * 0.5;
  const my = (y1 + y2) * 0.5;
  // Canonical orientation so parallel ties between the same pair bend consistently regardless of direction
  const flipped = String(e.from ?? '') > String(e.to ?? '');
  const dx = flipped ? x1 - x2 : x2 - x1;
  const dy = flipped ? y1 - y2 : y2 - y1;
  const len = Math.hypot(dx, dy) || 1;
  const nx = -dy / len;
  const ny = dx / len;

  // Distinct signed Bezier bends per Occult TieKind so multi-layer ties separate cleanly
  if (e.kind === 'bloodline') {
    const bend = Math.min(26, Math.max(10, len * 0.12));
    return [mx + nx * bend, my + ny * bend];
  }
  if (e.kind === 'covenant') {
    const bend = -Math.min(24, Math.max(9, len * 0.11));
    return [mx + nx * bend, my + ny * bend];
  }
  if (e.kind === 'curse') {
    const bend = Math.min(40, Math.max(18, len * 0.21));
    return [mx + nx * bend, my + ny * bend];
  }
  if (e.kind === 'resonance') {
    const bend = -Math.min(38, Math.max(16, len * 0.19));
    return [mx + nx * bend, my + ny * bend];
  }

  // Distinct signed bends for Social edge kinds
  if (e.kind === 'pact') {
    const bend = Math.min(18, Math.max(7, len * 0.08));
    return [mx + nx * bend, my + ny * bend];
  }
  if (e.kind === 'bridge') {
    const bend = -Math.min(20, Math.max(8, len * 0.09));
    return [mx + nx * bend, my + ny * bend];
  }
  if (e.kind === 'faction') {
    const bend = -Math.min(14, len * 0.06);
    return [mx + nx * bend, my + ny * bend];
  }
  const hash = (String(e.from ?? '').charCodeAt(0) * 13 + String(e.to ?? '').charCodeAt(0) * 7) % 3;
  const dir = hash === 0 ? 1 : hash === 1 ? -1 : 0.45;
  const bend = e.kind === 'trust' ? Math.min(16, len * 0.08) * dir : 0;
  return [mx + nx * bend, my + ny * bend];
}

function evalQuadBezier(x1, y1, cx, cy, x2, y2, t) {
  const u = 1 - t;
  return [
    u * u * x1 + 2 * u * t * cx + t * t * x2,
    u * u * y1 + 2 * u * t * cy + t * t * y2,
  ];
}

function drawGraph0D(ctx, g, d, opts = {}) {
  const { ghost, detail, castActorId, hoverActorId, nodeOffsets = null } = opts;
  const isOccult = d.world === 'occult';

  // Clean flat muted surface
  if (!ghost) {
    ctx.fillStyle = isOccult ? '#0f0e17' : SURFACE;
    ctx.fillRect(g.x, g.y, g.w, g.h);

    if (detail) {
      const cx = g.x + g.w * 0.5;
      const cy = g.y + g.h * 0.5;
      const ringR = Math.min(g.w, g.h) * 0.42;
      ctx.save();
      ctx.strokeStyle = 'rgba(71, 85, 105, 0.16)';
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.arc(cx, cy, ringR, 0, Math.PI * 2);
      ctx.stroke();
      ctx.restore();
    }
  }

  const byId = new Map(d.nodes.map((n) => [n.id, n]));
  const posOf = (n) => {
    const ov = nodeOffsets?.get(n.id);
    return g.px([ov ? ov[0] : n.x, ov ? ov[1] : n.y, 0]);
  };
  const edgeLookup = new Map();

  // Crisp flat edges
  for (const e of d.edges) {
    const a = byId.get(e.from);
    const b = byId.get(e.to);
    if (!a || !b) continue;
    const [x1, y1] = posOf(a);
    const [x2, y2] = posOf(b);
    const [cx, cy] = graphEdgeControlPoint(x1, y1, x2, y2, e);
    if (e.kind) {
      edgeLookup.set(`${e.from}|${e.to}|${e.kind}`, { x1, y1, cx, cy, x2, y2, e });
      edgeLookup.set(`${e.to}|${e.from}|${e.kind}`, { x1: x2, y1: y2, cx, cy, x2: x1, y2: y1, e });
    }
    if (!edgeLookup.has(`${e.from}|${e.to}`)) {
      edgeLookup.set(`${e.from}|${e.to}`, { x1, y1, cx, cy, x2, y2, e });
      edgeLookup.set(`${e.to}|${e.from}`, { x1: x2, y1: y2, cx, cy, x2: x1, y2: y1, e });
    }

    const colHex = asHex(e.color, '#475569');
    const w = Math.min(1, e.weight ?? 0.5);

    ctx.save();
    if (!e.active) {
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.quadraticCurveTo(cx, cy, x2, y2);
      ctx.setLineDash([3, 5]);
      ctx.strokeStyle = 'rgba(100,116,139,0.22)';
      ctx.lineWidth = 1;
      ctx.stroke();
      ctx.restore();
      continue;
    }

    if (e.kind === 'pact') {
      const dx = x2 - x1;
      const dy = y2 - y1;
      const len = Math.hypot(dx, dy) || 1;
      const nx = (-dy / len) * 1.8;
      const ny = (dx / len) * 1.8;
      ctx.strokeStyle = '#34d399';
      ctx.lineWidth = 1.25;
      ctx.beginPath();
      ctx.moveTo(x1 + nx, y1 + ny);
      ctx.quadraticCurveTo(cx + nx, cy + ny, x2 + nx, y2 + ny);
      ctx.moveTo(x1 - nx, y1 - ny);
      ctx.quadraticCurveTo(cx - nx, cy - ny, x2 - nx, y2 - ny);
      ctx.stroke();
    } else if (e.kind === 'bridge') {
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.quadraticCurveTo(cx, cy, x2, y2);
      ctx.setLineDash([6, 4]);
      ctx.strokeStyle = '#22d3ee';
      ctx.lineWidth = 1.5;
      ctx.stroke();
    } else if (e.kind === 'bloodline') {
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.quadraticCurveTo(cx, cy, x2, y2);
      ctx.setLineDash([6, 3]);
      ctx.strokeStyle = '#ef4444';
      ctx.lineWidth = 1.3 + 1.1 * w;
      ctx.stroke();
    } else if (e.kind === 'covenant') {
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.quadraticCurveTo(cx, cy, x2, y2);
      ctx.strokeStyle = '#60a5fa';
      ctx.lineWidth = 1.4 + 1.2 * w;
      ctx.stroke();
    } else if (e.kind === 'resonance') {
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.quadraticCurveTo(cx, cy, x2, y2);
      ctx.strokeStyle = '#c084fc';
      ctx.lineWidth = 1.3 + 1.1 * w;
      ctx.stroke();
    } else if (e.kind === 'curse') {
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.quadraticCurveTo(cx, cy, x2, y2);
      ctx.setLineDash([4, 3]);
      ctx.strokeStyle = '#f43f5e';
      ctx.lineWidth = 1.5;
      ctx.stroke();
    } else {
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.quadraticCurveTo(cx, cy, x2, y2);
      ctx.strokeStyle = alpha(colHex, 0.35 + 0.45 * w);
      ctx.lineWidth = 1 + 1.4 * w;
      ctx.stroke();
    }
    ctx.restore();
  }

  // Simple crisp moving dots for hop packets along edges
  if (!ghost) {
    for (const th of d.threads ?? []) {
      const a = byId.get(th.from);
      const b = byId.get(th.to);
      if (!a || !b) continue;
      const edgeInfo = (th.kind ? edgeLookup.get(`${th.from}|${th.to}|${th.kind}`) : null)
        ?? edgeLookup.get(`${th.from}|${th.to}`);
      const [x1, y1] = posOf(a);
      const [x2, y2] = posOf(b);
      const cx = edgeInfo ? edgeInfo.cx : (x1 + x2) * 0.5;
      const cy = edgeInfo ? edgeInfo.cy : (y1 + y2) * 0.5;
      const prog = clamp(th.progress ?? 0, 0, 1);

      const thHex = th.color
        ? asHex(th.color, '#fde047')
        : th.stealth > 0.3
          ? '#c084fc'
          : th.kind
            ? asHex(conceptColor(th.kind), '#fde047')
            : '#fde047';

      // Short clean tail line
      const tTail = Math.max(0, prog - 0.14);
      const pTail = evalQuadBezier(x1, y1, cx, cy, x2, y2, tTail);
      const [tx, ty] = evalQuadBezier(x1, y1, cx, cy, x2, y2, prog);

      ctx.beginPath();
      ctx.moveTo(pTail[0], pTail[1]);
      ctx.lineTo(tx, ty);
      ctx.strokeStyle = alpha(thHex, 0.65);
      ctx.lineWidth = detail ? 2 : 1.2;
      ctx.stroke();

      // Simple crisp dot
      const headR = detail ? 4.5 : 2.6;
      ctx.beginPath();
      ctx.arc(tx, ty, headR, 0, Math.PI * 2);
      ctx.fillStyle = thHex;
      ctx.fill();
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth = 1;
      ctx.stroke();
    }
  }

  // Clean flat 0D nodes
  const R = detail ? 16 : 6;

  for (const n of d.nodes) {
    const [x, y] = posOf(n);
    const isCast = !ghost && castActorId && castActorId === n.id;
    const isHover = !ghost && hoverActorId && hoverActorId === n.id;
    const isSummon = !!n.isSummon || n.group === 'summon';
    const nodeR = isSummon ? R * 0.9 : R;
    const colHex = asHex(n.color, '#e5e7eb');

    if (!ghost) {
      (n.halos ?? []).forEach((h, i) => {
        const hl = String(h.label ?? '').toLowerCase();
        const hHex = asHex(h.color, '#22d3ee');
        const hr = nodeR + 5.5 + i * 4;
        const str = clamp(h.strength ?? 0.6, 0.25, 1);

        ctx.save();
        if (hl.includes('ward')) {
          ctx.beginPath();
          for (let k = 0; k <= 6; k++) {
            const a = -Math.PI / 6 + (k * Math.PI * 2) / 6;
            const px = x + Math.cos(a) * hr;
            const py = y + Math.sin(a) * hr;
            if (k === 0) ctx.moveTo(px, py);
            else ctx.lineTo(px, py);
          }
          ctx.strokeStyle = alpha(hHex, 0.65 + 0.35 * str);
          ctx.lineWidth = detail ? 1.6 : 1;
          ctx.stroke();
        } else if (hl.includes('veil')) {
          ctx.beginPath();
          ctx.arc(x, y, hr, 0, Math.PI * 2);
          ctx.setLineDash([4, 3]);
          ctx.strokeStyle = alpha('#818cf8', 0.8);
          ctx.lineWidth = detail ? 1.5 : 1;
          ctx.stroke();
        } else if (hl.includes('censor')) {
          ctx.beginPath();
          ctx.arc(x, y, hr, 0, Math.PI * 2);
          ctx.setLineDash([2, 3]);
          ctx.strokeStyle = alpha(hHex, 0.75 + 0.25 * str);
          ctx.lineWidth = detail ? 1.6 : 1;
          ctx.stroke();
        } else {
          ctx.beginPath();
          ctx.arc(x, y, hr, 0, Math.PI * 2);
          ctx.strokeStyle = alpha(hHex, 0.65 + 0.3 * str);
          ctx.lineWidth = detail ? 1.6 : 1;
          ctx.stroke();
        }
        ctx.restore();
      });
    }

    if (isSummon && !ghost) {
      const dr = nodeR + 5;
      ctx.beginPath();
      ctx.moveTo(x, y - dr);
      ctx.lineTo(x + dr, y);
      ctx.lineTo(x, y + dr);
      ctx.lineTo(x - dr, y);
      ctx.closePath();
      ctx.strokeStyle = colHex;
      ctx.lineWidth = 1.3;
      ctx.stroke();
    }

    if (isHover) {
      ctx.beginPath();
      ctx.arc(x, y, nodeR + 5, 0, Math.PI * 2);
      ctx.strokeStyle = alpha(colHex, 0.65);
      ctx.lineWidth = 1.2;
      ctx.stroke();
    }

    if (isCast) {
      ctx.beginPath();
      ctx.arc(x, y, nodeR + 4, 0, Math.PI * 2);
      ctx.strokeStyle = '#38bdf8';
      ctx.lineWidth = 1.8;
      ctx.stroke();
    }

    // Flat solid node disc + crisp ring
    ctx.beginPath();
    ctx.arc(x, y, nodeR, 0, Math.PI * 2);
    ctx.fillStyle = isCast ? '#1b283a' : '#141b26';
    ctx.fill();
    ctx.strokeStyle = isCast ? '#ffffff' : colHex;
    ctx.lineWidth = detail ? (isCast ? 2.2 : 1.8) : 1.2;
    ctx.stroke();

    if (detail && !ghost) {
      ctx.font = '700 10px system-ui, sans-serif';
      ctx.fillStyle = INK;
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      const mono = n.name.split(/\s+/).map((w) => w[0]).join('').slice(0, 2).toUpperCase();
      ctx.fillText(mono, x, y + 0.5);
      ctx.textBaseline = 'alphabetic';

      const roleStr = n.role ? String(n.role) : '';
      ctx.font = '700 10px system-ui, sans-serif';
      const nameW = ctx.measureText(n.name).width;
      ctx.font = '500 8.5px system-ui, sans-serif';
      const roleW = roleStr ? ctx.measureText(roleStr).width : 0;
      const cardW = Math.max(nameW, roleW) + 10;
      const cardH = roleStr ? 21 : 13;
      const cardY = y - nodeR - cardH - 4;

      ctx.fillStyle = 'rgba(13, 17, 23, 0.92)';
      ctx.fillRect(x - cardW * 0.5, cardY, cardW, cardH);
      ctx.strokeStyle = isCast ? '#38bdf8' : '#263140';
      ctx.lineWidth = 1;
      ctx.strokeRect(x - cardW * 0.5 + 0.5, cardY + 0.5, cardW - 1, cardH - 1);

      ctx.font = '700 10px system-ui, sans-serif';
      ctx.fillStyle = isCast ? '#7dd3fc' : isSummon ? '#5eead4' : INK;
      ctx.textAlign = 'center';
      ctx.fillText(n.name, x, cardY + 10);

      if (roleStr) {
        ctx.font = '500 8.5px system-ui, sans-serif';
        ctx.fillStyle = MUTED;
        ctx.fillText(roleStr, x, cardY + 18.5);
      }

      const bw = 44;
      const bars = n.bars ?? [];
      const barH = bars.length > 3 ? 2.5 : 3;
      const stride = bars.length > 3 ? 3.8 : 4.5;
      bars.forEach((b, k) => {
        const by = y + nodeR + 5 + k * stride;
        ctx.fillStyle = '#18212c';
        ctx.fillRect(x - bw / 2, by, bw, barH);
        const frac = clamp(b.value / Math.max(1e-6, b.max), 0, 1);
        ctx.fillStyle = b.color;
        ctx.fillRect(x - bw / 2, by, bw * frac, barH);
      });
    }
  }
}

// =========================================================================
// Live Sandbox Overlays (Ripples, Beams, Tethers, Waves, Fields, Carriers, Caster, 3D Aim)
// =========================================================================

export function drawShapedOverlay(ctx, g, item, fillCol, strokeCol, dash) {
  if (item.pts && item.pts.length >= 2) {
    drawPolygonDrawable(ctx, g, item.pts, strokeCol, fillCol, dash, null, false, {
      holePts: item.holePts,
      shape: item.shape,
      forward: item.forward,
      normal: item.normal,
      center: item.pos,
      radius: item.radius,
    });
    return;
  }
  const shape = item.shape;
  if (!g.isGraph && g.is3d && shape && item.pos) {
    const basis = makeSpatialBasis3D(item.forward, item.normal);
    const { forward: f, side: s, normal: n } = basis;
    const pos = item.pos;

    if (shape.kind === 'wall') {
      const ht = Math.max(0.1, (shape.thickness ?? 1) * 0.5);
      const hw = Math.max(0.2, (shape.width ?? 4) * 0.5);
      drawWallBox3D(ctx, g, pos, basis, ht, hw, hw, fillCol, strokeCol, dash);
      return;
    }

    if (shape.kind === 'ring') {
      const rOut = Math.max(0.2, shape.outerRadius ?? item.radius ?? 2);
      const rIn = Math.max(0, Math.min(rOut - 0.05, shape.innerRadius ?? 0.5));
      const segs = 32;
      const outer3d = [];
      const inner3d = [];
      for (let k = 0; k < segs; k++) {
        const a = (2 * Math.PI * k) / segs;
        const ca = Math.cos(a);
        const sa = Math.sin(a);
        outer3d.push([
          pos[0] + (f[0] * ca + s[0] * sa) * rOut,
          pos[1] + (f[1] * ca + s[1] * sa) * rOut,
          pos[2] + (f[2] * ca + s[2] * sa) * rOut,
        ]);
        if (rIn > 0.05) {
          inner3d.push([
            pos[0] + (f[0] * ca + s[0] * sa) * rIn,
            pos[1] + (f[1] * ca + s[1] * sa) * rIn,
            pos[2] + (f[2] * ca + s[2] * sa) * rIn,
          ]);
        }
      }
      const outerClip = clipPolyNear3D(g, outer3d, NEAR_Z);
      if (outerClip.length < 3) return;
      const innerClip = inner3d.length >= 3 ? clipPolyNear3D(g, inner3d, NEAR_Z) : [];
      ctx.save();
      ctx.beginPath();
      outerClip.forEach((pt, idx) => {
        const [px, py] = g.px(pt);
        if (idx === 0) ctx.moveTo(px, py);
        else ctx.lineTo(px, py);
      });
      ctx.closePath();
      if (innerClip.length >= 3) {
        innerClip.forEach((pt, idx) => {
          const [px, py] = g.px(pt);
          if (idx === 0) ctx.moveTo(px, py);
          else ctx.lineTo(px, py);
        });
        ctx.closePath();
      }
      if (fillCol) { ctx.fillStyle = fillCol; ctx.fill('evenodd'); }
      if (strokeCol) {
        if (dash) ctx.setLineDash(dash);
        ctx.strokeStyle = strokeCol;
        ctx.lineWidth = 1.4;
        ctx.stroke();
        ctx.setLineDash([]);
      }
      ctx.restore();
      return;
    }

    if (shape.kind === 'polygon') {
      const sides = Math.floor(shape.sides ?? 0);
      const rad = Math.max(0.2, shape.radius ?? item.radius ?? 2);
      if (sides >= 3 && sides < 16) {
        const verts = [];
        for (let k = 0; k < sides; k++) {
          const a = (2 * Math.PI * k) / sides;
          const ca = Math.cos(a) * rad;
          const sa = Math.sin(a) * rad;
          verts.push([
            pos[0] + f[0] * ca + s[0] * sa,
            pos[1] + f[1] * ca + s[1] * sa,
            pos[2] + f[2] * ca + s[2] * sa,
          ]);
        }
        const clipped = clipPolyNear3D(g, verts, NEAR_Z);
        if (clipped.length < 3) return;
        ctx.save();
        ctx.beginPath();
        clipped.forEach((pt, idx) => {
          const [px, py] = g.px(pt);
          if (idx === 0) ctx.moveTo(px, py);
          else ctx.lineTo(px, py);
        });
        ctx.closePath();
        if (fillCol) { ctx.fillStyle = fillCol; ctx.fill(); }
        if (strokeCol) {
          if (dash) ctx.setLineDash(dash);
          ctx.strokeStyle = strokeCol;
          ctx.lineWidth = 1.4;
          ctx.stroke();
          // Subtle dashed upper/lower slab outline for 3D prism readability
          const slab = rad * 0.28;
          ctx.strokeStyle = alpha(asHex(strokeCol, '#a78bfa'), 0.35);
          ctx.lineWidth = 0.9;
          ctx.setLineDash([3, 3]);
          for (const dir of [-1, 1]) {
            const cap = verts.map((v) => [
              v[0] + n[0] * slab * dir,
              v[1] + n[1] * slab * dir,
              v[2] + n[2] * slab * dir,
            ]);
            strokePolyline3D(ctx, g, cap, true);
          }
          ctx.setLineDash([]);
        }
        ctx.restore();
        return;
      }
    }

    if (shape.kind === 'cone') {
      const coneRange = shape.range ?? item.radius ?? 4;
      const halfAngle = clamp((shape.angle ?? 1.0) * 0.5, 0.05, Math.PI);
      drawCone3D(ctx, g, pos, item.forward, item.normal, coneRange, halfAngle, fillCol, strokeCol, dash);
      return;
    }
  }

  if (!g.isGraph && !g.is3d && shape && item.pos) {
    const [cx, cy] = g.px(item.pos);
    const [fx, fy] = item.forward ? g.dir(item.forward) : [1, 0];
    const fl = Math.hypot(fx, fy) || 1;
    const ux = fx / fl;
    const uy = fy / fl;
    const sx = -uy;
    const sy = ux;

    if (shape.kind === 'wall') {
      const ht = Math.max(0.1, (shape.thickness ?? 1) * 0.5) * g.s;
      const hw = Math.max(0.2, (shape.width ?? 4) * 0.5) * g.s;
      ctx.save();
      ctx.beginPath();
      ctx.moveTo(cx - ux * ht - sx * hw, cy - uy * ht - sy * hw);
      ctx.lineTo(cx + ux * ht - sx * hw, cy + uy * ht - sy * hw);
      ctx.lineTo(cx + ux * ht + sx * hw, cy + uy * ht + sy * hw);
      ctx.lineTo(cx - ux * ht + sx * hw, cy - uy * ht + sy * hw);
      ctx.closePath();
      if (fillCol) { ctx.fillStyle = fillCol; ctx.fill(); }
      if (strokeCol) {
        if (dash) ctx.setLineDash(dash);
        ctx.strokeStyle = strokeCol;
        ctx.lineWidth = 1.4;
        ctx.stroke();
        ctx.setLineDash([]);
      }
      ctx.restore();
      return;
    }

    if (shape.kind === 'ring') {
      const rOut = Math.max(2, (shape.outerRadius ?? item.radius ?? 2) * g.s);
      const rIn = Math.max(0, Math.min(rOut - 1, (shape.innerRadius ?? 0.5) * g.s));
      ctx.save();
      ctx.beginPath();
      ctx.arc(cx, cy, rOut, 0, Math.PI * 2);
      if (rIn > 0.5) {
        ctx.moveTo(cx + rIn, cy);
        ctx.arc(cx, cy, rIn, 0, Math.PI * 2, true);
      }
      if (fillCol) { ctx.fillStyle = fillCol; ctx.fill('evenodd'); }
      if (strokeCol) {
        if (dash) ctx.setLineDash(dash);
        ctx.strokeStyle = strokeCol;
        ctx.lineWidth = 1.4;
        ctx.stroke();
        ctx.setLineDash([]);
      }
      ctx.restore();
      return;
    }

    if (shape.kind === 'polygon') {
      const sides = Math.floor(shape.sides ?? 0);
      const rad = Math.max(2, (shape.radius ?? item.radius ?? 2) * g.s);
      if (sides >= 3 && sides < 16) {
        const baseA = Math.atan2(uy, ux);
        ctx.save();
        ctx.beginPath();
        for (let k = 0; k < sides; k++) {
          const a = baseA + (2 * Math.PI * k) / sides;
          const px = cx + Math.cos(a) * rad;
          const py = cy + Math.sin(a) * rad;
          if (k === 0) ctx.moveTo(px, py);
          else ctx.lineTo(px, py);
        }
        ctx.closePath();
        if (fillCol) { ctx.fillStyle = fillCol; ctx.fill(); }
        if (strokeCol) {
          if (dash) ctx.setLineDash(dash);
          ctx.strokeStyle = strokeCol;
          ctx.lineWidth = 1.4;
          ctx.stroke();
          ctx.setLineDash([]);
        }
        ctx.restore();
        return;
      }
    }

    if (shape.kind === 'cone') {
      const coneRange = shape.range ?? item.radius ?? 4;
      const halfAngle = Math.max(0.05, Math.min(Math.PI, (shape.angle ?? 1.0) * 0.5));
      region(ctx, g, item.pos, item.forward, coneRange, Math.cos(halfAngle), fillCol, strokeCol, dash);
      return;
    }
  }

  region(ctx, g, item.pos, item.forward, item.radius ?? 1, item.coneCos ?? -1, fillCol, strokeCol, dash);
}

function drawRing3D(ctx, g, center, radius, segs = 28) {
  const pts = [];
  for (let i = 0; i < segs; i++) {
    const a = (i * Math.PI * 2) / segs;
    pts.push([center[0] + Math.cos(a) * radius, center[1] + Math.sin(a) * radius, center[2]]);
  }
  const clipped = clipPolyNear3D(g, pts, NEAR_Z);
  ctx.beginPath();
  if (clipped.length < 3) return false;
  clipped.forEach((pt, idx) => {
    const [sx, sy] = g.px(pt);
    if (idx === 0) ctx.moveTo(sx, sy);
    else ctx.lineTo(sx, sy);
  });
  ctx.closePath();
  return true;
}

/** Live Game Sandbox overlays: crisp flat ripples, beams, tethers, waves, fields, carriers, caster & 3D aim reticle. */
export function drawLiveOverlays(ctx, g, panel, frame, opts = {}) {
  if (panel?.is3d && opts.cam && camDiffers(g.cam, opts.cam)) {
    g = geom(panel, g.x, g.y, g.w, g.h, opts.cam);
  }
  const { mouseWorld = null, mouse3d = null, nodeOffsets = null } = opts;
  const resolveOverlayPos = (item) => {
    if (g.isGraph && nodeOffsets && item?.actorId && nodeOffsets.has(item.actorId)) {
      const ov = nodeOffsets.get(item.actorId);
      return [ov[0], ov[1], 0];
    }
    return item?.pos ?? null;
  };
  ctx.save();

  // 1. Clean crisp expanding ripples
  for (const r of frame.ripples ?? []) {
    const rPos = resolveOverlayPos(r);
    if (!rPos) continue;
    if (g.is3d && g.depth(rPos) < NEAR_Z) continue;
    const [x, y] = g.px(rPos);
    const p = clamp(r.age / Math.max(0.05, r.ttl), 0, 1);
    const fade = 1 - p;
    const kind = String(r.kind ?? '');
    const worldRad = Math.max(0.2, (r.radius ?? 1) * (0.45 + 0.65 * p));
    const localScale = g.is3d ? g.scaleAt(rPos) : g.s;
    const baseR = g.isGraph ? 18 + p * 24 : Math.max(4, worldRad * localScale);

    const col =
      kind === 'teleport' ? '#38bdf8'
      : kind === 'match' || kind === 'contact' ? '#34d399'
      : kind === 'rest' || kind === 'join' ? '#f59e0b'
      : kind === 'lif' || kind === 'fire' ? '#818cf8'
      : kind === 'emit' || kind === 'pulse' ? conceptColor(r.concept, r.sign ?? 1)
      : kind === 'spawn' ? '#4ade80'
      : '#a78bfa';
    const hex = asHex(col, '#e6edf3');

    if (g.is3d) {
      if (drawRing3D(ctx, g, rPos, worldRad, 24)) {
        ctx.fillStyle = alpha(hex, 0.10 * fade);
        ctx.fill();
        ctx.strokeStyle = alpha(hex, 0.88 * fade);
        ctx.lineWidth = kind === 'rest' || kind === 'join' ? 2 : 1.4;
        ctx.stroke();
      }
    } else {
      ctx.beginPath();
      ctx.arc(x, y, baseR, 0, Math.PI * 2);
      ctx.fillStyle = alpha(hex, 0.12 * fade);
      ctx.fill();
      ctx.strokeStyle = alpha(hex, 0.9 * fade);
      ctx.lineWidth = kind === 'rest' || kind === 'join' ? 2 : 1.4;
      ctx.stroke();
      if (kind === 'teleport') {
        ctx.beginPath();
        ctx.arc(x, y, baseR * 0.6, 0, Math.PI * 2);
        ctx.strokeStyle = `rgba(255,255,255,${0.7 * fade})`;
        ctx.lineWidth = 1;
        ctx.stroke();
      }
    }

    if (r.label) {
      drawCalloutBadge(ctx, x, y - baseR * 0.4, r.label, hex, p);
    }
  }

  const v = frame.view ?? {};

  // 2. Active raycast / chain beams & tethers & waves
  if (!g.isGraph) {
    for (const bm of v.beams ?? []) {
      const from = bm.from ?? bm.a ?? bm.pos;
      const to = bm.to ?? bm.b ?? bm.end;
      if (!from || !to) continue;
      const seg = g.is3d ? clipSegNear3D(g, from, to, NEAR_Z) : [from, to];
      if (!seg) continue;
      const mid = [
        (seg[0][0] + seg[1][0]) * 0.5,
        (seg[0][1] + seg[1][1]) * 0.5,
        (seg[0][2] + seg[1][2]) * 0.5,
      ];
      const localScale = g.is3d ? g.scaleAt(mid) : g.s;
      const rawW = Number.isFinite(bm.width) ? bm.width : 0.14;
      const pxWidth = Math.max(2.0, Math.min(8, rawW * localScale));
      const hex = asHex(bm.color ?? conceptColor(bm.measure ?? bm.concept ?? 'electric'), '#fde047');
      const a = bm.alpha !== undefined ? clamp(bm.alpha, 0.15, 1) : 0.9;
      const isChain = String(bm.concept ?? '').includes('chain') || bm.kind === 'chain';
      ctx.save();
      ctx.globalAlpha *= a;
      drawStyledLink(ctx, g, seg[0], seg[1], hex, {
        width: pxWidth,
        kind: isChain ? 'chain' : 'beam',
        detail: true,
      });
      ctx.restore();
    }

    for (const th of v.tethers ?? []) {
      const a = th.a ?? th.from;
      const b = th.b ?? th.to;
      if (!a || !b) continue;
      const seg = g.is3d ? clipSegNear3D(g, a, b, NEAR_Z) : [a, b];
      if (!seg) continue;
      const hex = asHex(th.color ?? conceptColor(th.measure ?? th.concept ?? 'tether'), '#22d3ee');
      drawStyledLink(ctx, g, seg[0], seg[1], hex, {
        dashed: true,
        label: th.label ?? null,
        detail: true,
        kind: 'tether',
      });
    }

    for (const wv of v.waves ?? []) {
      const center = wv.pos ?? wv.center;
      if (!center) continue;
      const worldRad = Math.max(0.15, wv.radius ?? 1);
      if (g.is3d && g.depth(center) < NEAR_Z - worldRad) continue;
      const maxR = Math.max(wv.maxRadius ?? wv.radius ?? 1, 0.1);
      const frac = clamp((wv.radius ?? 0) / maxR, 0, 1);
      const fade = Math.max(0.25, 1 - 0.65 * frac);
      const hex = asHex(wv.color ?? conceptColor(wv.measure ?? wv.concept ?? 'wave'), '#e879f9');

      if (g.is3d) {
        if (drawRing3D(ctx, g, center, worldRad, 32)) {
          ctx.strokeStyle = alpha(hex, 0.92 * fade);
          ctx.lineWidth = 1.8;
          ctx.stroke();
        }
      } else {
        const [x, y] = g.px(center);
        const rad = Math.max(3, worldRad * g.s);
        ctx.beginPath();
        ctx.arc(x, y, rad, 0, Math.PI * 2);
        ctx.strokeStyle = alpha(hex, 0.92 * fade);
        ctx.lineWidth = 1.8;
        ctx.stroke();
      }
    }
  }

  // 3. Active emitters, modifiers, gates, joins
  for (const em of v.emitters ?? []) {
    const pos = resolveOverlayPos(em);
    if (!pos) continue;
    const col = conceptColor(em.parts?.[0]?.concept ?? em.measure ?? em.concept, em.parts?.[0]?.sign ?? 1);
    const c = asHex(col, '#ffffff');
    drawShapedOverlay(ctx, g, pos === em.pos ? em : { ...em, pos }, alpha(c, 0.14), alpha(c, 0.88), null);
  }
  for (const m of v.modifiers ?? []) {
    if (!m.pos || g.isGraph) continue;
    const mConcept = shortName(m.concept);
    const matchedDraw = (frame.draw ?? []).find((d) => {
      if (d.k !== 'zone' && d.k !== 'poly') return false;
      if (d.cid !== undefined && m.node !== undefined && d.cid === m.node) return true;
      const dp = d.k === 'zone' ? d.p : d.center;
      if (dp && Math.hypot(dp[0] - m.pos[0], dp[1] - m.pos[1], (dp[2] ?? 0) - (m.pos[2] ?? 0)) < 0.35) {
        const dk = inferFieldKind(d);
        return !dk || dk === mConcept;
      }
      return d.k === 'poly' && d.label && d.label.startsWith(mConcept);
    });
    // Skip duplicate overlay when drawWorld already rendered this exact shaped poly or matching circular zone
    if (matchedDraw && (matchedDraw.k === 'poly' || !isNonCircularShape(m.shape))) {
      continue;
    }

    const drawPos = matchedDraw?.p ?? m.pos;
    const col = mConcept === 'barrier' && m.measure
      ? conceptColor(m.measure)
      : conceptColor(m.concept);
    const c = asHex(col, '#ffffff');
    const isBarrier = mConcept === 'barrier';
    drawShapedOverlay(
      ctx,
      g,
      drawPos === m.pos ? m : { ...m, pos: drawPos },
      alpha(c, 0.09),
      c,
      isBarrier ? null : [5, 4],
    );
    if (!g.is3d || g.depth(drawPos) >= NEAR_Z) {
      if (matchedDraw?.hp !== undefined && isBarrier) {
        const [sx, sy] = g.px(drawPos);
        const sc = g.is3d ? g.scaleAt(drawPos) : g.s;
        const topOff = Math.max(8, (m.radius ?? 1) * sc);
        drawBarrierHpBar(ctx, sx, sy - topOff - 2, matchedDraw.hp, topOff * 1.1);
        const lbl = matchedDraw.label ?? `barrier(${m.measure ?? 'mana'})`;
        ctx.font = '600 9.5px system-ui, sans-serif';
        ctx.fillStyle = INK;
        ctx.textAlign = 'center';
        ctx.fillText(lbl, sx, sy - topOff - 10);
      } else {
        const strText = Number.isFinite(m.strength)
          ? ` ${m.strength > 0 ? '+' : ''}${m.strength.toFixed(2)}`
          : '';
        label(ctx, g, drawPos, m.radius ?? 1, matchedDraw?.label ?? `${mConcept}${strText}`);
      }
    }
  }
  for (const gt of v.gates ?? []) {
    const pos = resolveOverlayPos(gt);
    if (!pos) continue;
    if (g.is3d && g.depth(pos) < NEAR_Z && !gt.shape) continue;
    if (!g.isGraph) {
      drawShapedOverlay(ctx, g, pos === gt.pos ? gt : { ...gt, pos }, alpha('#fde047', 0.04), alpha('#fde68a', 0.72), [2, 3]);
    }
    if (!g.is3d || g.depth(pos) >= NEAR_Z) {
      const [x, y] = g.px(pos);
      ctx.beginPath();
      ctx.arc(x, y, g.isGraph ? 22 : 9, -Math.PI / 2, -Math.PI / 2 + 2 * Math.PI * (gt.ready ?? 1));
      ctx.strokeStyle = '#fde68a';
      ctx.lineWidth = 2;
      ctx.stroke();
      if (!g.isGraph) label(ctx, g, pos, gt.radius ?? 1, `gate:${gt.trigger}`);
    }
  }
  for (const j of v.joins ?? []) {
    const pos = resolveOverlayPos(j);
    if (!pos) continue;
    if (g.is3d && g.depth(pos) < NEAR_Z) continue;
    const [x, y] = g.px(pos);
    ctx.strokeStyle = '#f472b6';
    ctx.lineWidth = 1.6;
    ctx.beginPath();
    ctx.moveTo(x, y - 7);
    ctx.lineTo(x + 7, y);
    ctx.lineTo(x, y + 7);
    ctx.lineTo(x - 7, y);
    ctx.closePath();
    ctx.stroke();
  }

  // 4. Spatial carriers with clean thin trails & crisp flat dots
  if (!g.isGraph) {
    for (const c of v.carriers ?? []) {
      const col = c.concept ? conceptColor(c.concept) : '#fde047';
      const hex = asHex(col, '#fde047');
      if (c.trail && c.trail.length > 1) {
        ctx.lineCap = 'round';
        for (let i = 1; i < c.trail.length; i++) {
          const seg = g.is3d ? clipSegNear3D(g, c.trail[i - 1], c.trail[i], NEAR_Z) : [c.trail[i - 1], c.trail[i]];
          if (!seg) continue;
          const [x1, y1] = g.px(seg[0]);
          const [x2, y2] = g.px(seg[1]);
          const frac = i / c.trail.length;
          ctx.beginPath();
          ctx.moveTo(x1, y1);
          ctx.lineTo(x2, y2);
          ctx.strokeStyle = alpha(hex, 0.16 + 0.78 * frac);
          ctx.lineWidth = 1 + 1.8 * frac;
          ctx.stroke();
        }
        ctx.lineCap = 'butt';
      }
      if (!c.pos) continue;
      if (g.is3d && g.depth(c.pos) < NEAR_Z) continue;
      if (g.is3d) {
        draw3DDropShadow(ctx, g, c.pos, Math.max(0.16, c.radius ?? 0.16));
      }
      const [x, y] = g.px(c.pos);
      const localS = g.is3d ? g.scaleAt(c.pos) : g.s;
      const r = Math.max(3.6, Math.min(8, (c.radius ?? 0.15) * localS));

      ctx.beginPath();
      ctx.arc(x, y, r, 0, Math.PI * 2);
      ctx.fillStyle = hex;
      ctx.fill();
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth = 1;
      ctx.stroke();
    }

    // 5. Playable Spatial Caster + Immediate 60 FPS 2D / 3D Aim Indicator
    if (frame.caster?.pos) {
      const cPos = frame.caster.pos;
      const casterVisible = !g.is3d || g.depth(cPos) > 0.25;
      const [cx, cy] = casterVisible ? g.px(cPos) : [0, 0];

      if (g.is3d && casterVisible) {
        draw3DDropShadow(ctx, g, cPos, 0.36);
      }

      if (g.is3d && mouse3d?.pos && g.depth(mouse3d.pos) >= NEAR_Z) {
        // ---- Immediate 60 FPS 3D Aim Reticle + Ground Drop-Line ----
        const aimPos = mouse3d.pos;
        const isLocked = Boolean(mouse3d.hitKind && mouse3d.hitKind !== 'plane');
        const aimCol = isLocked ? '#34d399' : '#38bdf8';
        const [mx, my] = g.px(aimPos);
        const footPos = [aimPos[0], aimPos[1], g.groundZ];

        // Vertical drop-line straight down to ground grid z = z0
        if (Math.abs(aimPos[2] - g.groundZ) > 0.04) {
          const dropSeg = clipSegNear3D(g, aimPos, footPos, NEAR_Z);
          if (dropSeg) {
            const [d1x, d1y] = g.px(dropSeg[0]);
            const [d2x, d2y] = g.px(dropSeg[1]);
            ctx.beginPath();
            ctx.moveTo(d1x, d1y);
            ctx.lineTo(d2x, d2y);
            ctx.setLineDash([3, 3]);
            ctx.strokeStyle = alpha(aimCol, 0.7);
            ctx.lineWidth = 1;
            ctx.stroke();
            ctx.setLineDash([]);
          }
        }

        // Small flat ground cross (`+`) on floor grid for instant 3D depth perception
        const crossR = 0.35;
        const crossSegX = clipSegNear3D(
          g,
          [aimPos[0] - crossR, aimPos[1], g.groundZ],
          [aimPos[0] + crossR, aimPos[1], g.groundZ],
          NEAR_Z,
        );
        const crossSegY = clipSegNear3D(
          g,
          [aimPos[0], aimPos[1] - crossR, g.groundZ],
          [aimPos[0], aimPos[1] + crossR, g.groundZ],
          NEAR_Z,
        );
        if (crossSegX || crossSegY) {
          ctx.beginPath();
          if (crossSegX) {
            const gx1 = g.px(crossSegX[0]);
            const gx2 = g.px(crossSegX[1]);
            ctx.moveTo(gx1[0], gx1[1]); ctx.lineTo(gx2[0], gx2[1]);
          }
          if (crossSegY) {
            const gy1 = g.px(crossSegY[0]);
            const gy2 = g.px(crossSegY[1]);
            ctx.moveTo(gy1[0], gy1[1]); ctx.lineTo(gy2[0], gy2[1]);
          }
          ctx.strokeStyle = alpha(aimCol, 0.85);
          ctx.lineWidth = 1.25;
          ctx.stroke();
        }

        // Thin crisp dashed sightline from caster.pos directly to mouse3d.pos
        if (casterVisible) {
          ctx.beginPath();
          ctx.moveTo(cx, cy);
          ctx.lineTo(mx, my);
          ctx.setLineDash([5, 4]);
          ctx.strokeStyle = alpha(aimCol, 0.72);
          ctx.lineWidth = 1.25;
          ctx.stroke();
          ctx.setLineDash([]);

          const adx = mx - cx;
          const ady = my - cy;
          const al = Math.hypot(adx, ady);
          if (al > 14) {
            const ux = adx / al;
            const uy = ady / al;
            const tipX = cx + ux * 15;
            const tipY = cy + uy * 15;
            ctx.beginPath();
            ctx.moveTo(tipX, tipY);
            ctx.lineTo(tipX - ux * 5 - uy * 3.5, tipY - uy * 5 + ux * 3.5);
            ctx.lineTo(tipX - ux * 5 + uy * 3.5, tipY - uy * 5 - ux * 3.5);
            ctx.closePath();
            ctx.fillStyle = aimCol;
            ctx.fill();
          }
        }

        // Crisp target lock reticle (`◇` diamond when locked on body/mob/voxel, crosshair on plane)
        ctx.strokeStyle = aimCol;
        ctx.lineWidth = 1.5;
        if (isLocked) {
          const dR = 8.5;
          ctx.beginPath();
          ctx.moveTo(mx, my - dR);
          ctx.lineTo(mx + dR, my);
          ctx.lineTo(mx, my + dR);
          ctx.lineTo(mx - dR, my);
          ctx.closePath();
          ctx.stroke();

          ctx.lineWidth = 1.1;
          ctx.beginPath();
          ctx.moveTo(mx - 13, my); ctx.lineTo(mx - 6, my);
          ctx.moveTo(mx + 6, my); ctx.lineTo(mx + 13, my);
          ctx.moveTo(mx, my - 13); ctx.lineTo(mx, my - 6);
          ctx.moveTo(mx, my + 6); ctx.lineTo(mx, my + 13);
          ctx.stroke();
        } else {
          if (drawRing3D(ctx, g, aimPos, 0.42, 20)) {
            ctx.strokeStyle = alpha(aimCol, 0.65);
            ctx.lineWidth = 1.1;
            ctx.stroke();
          }

          ctx.strokeStyle = aimCol;
          ctx.lineWidth = 1.3;
          ctx.beginPath();
          ctx.moveTo(mx - 9, my); ctx.lineTo(mx - 3, my);
          ctx.moveTo(mx + 3, my); ctx.lineTo(mx + 9, my);
          ctx.moveTo(mx, my - 9); ctx.lineTo(mx, my - 3);
          ctx.moveTo(mx, my + 3); ctx.lineTo(mx, my + 9);
          ctx.stroke();
        }
        ctx.beginPath();
        ctx.arc(mx, my, 2, 0, Math.PI * 2);
        ctx.fillStyle = aimCol;
        ctx.fill();
      } else if (!g.is3d && mouseWorld && casterVisible) {
        // ---- Immediate 60 FPS 2D Aim Crosshair + Sightline ----
        const [mx, my] = [g.pu(mouseWorld[0]), g.pv(mouseWorld[1])];
        ctx.beginPath();
        ctx.moveTo(cx, cy);
        ctx.lineTo(mx, my);
        ctx.setLineDash([5, 4]);
        ctx.strokeStyle = 'rgba(56,189,248,0.52)';
        ctx.lineWidth = 1.2;
        ctx.stroke();
        ctx.setLineDash([]);

        ctx.strokeStyle = 'rgba(56,189,248,0.9)';
        ctx.lineWidth = 1.25;
        ctx.beginPath();
        ctx.arc(mx, my, 7, 0, Math.PI * 2);
        ctx.moveTo(mx - 11, my); ctx.lineTo(mx - 4, my);
        ctx.moveTo(mx + 4, my); ctx.lineTo(mx + 11, my);
        ctx.moveTo(mx, my - 11); ctx.lineTo(mx, my - 4);
        ctx.moveTo(mx, my + 4); ctx.lineTo(mx, my + 11);
        ctx.stroke();

        const adx = mx - cx;
        const ady = my - cy;
        const al = Math.hypot(adx, ady);
        if (al > 14) {
          const ux = adx / al;
          const uy = ady / al;
          const tipX = cx + ux * 15;
          const tipY = cy + uy * 15;
          ctx.beginPath();
          ctx.moveTo(tipX, tipY);
          ctx.lineTo(tipX - ux * 5 - uy * 3.5, tipY - uy * 5 + ux * 3.5);
          ctx.lineTo(tipX - ux * 5 + uy * 3.5, tipY - uy * 5 - ux * 3.5);
          ctx.closePath();
          ctx.fillStyle = '#7dd3fc';
          ctx.fill();
        }
      } else if (casterVisible && frame.caster.forward) {
        const [fx, fy] = g.dir(frame.caster.forward);
        const l = Math.hypot(fx, fy) || 1;
        const ux = fx / l;
        const uy = fy / l;
        ctx.beginPath();
        ctx.moveTo(cx, cy);
        ctx.lineTo(cx + ux * 28, cy + uy * 28);
        ctx.strokeStyle = 'rgba(56,189,248,0.75)';
        ctx.lineWidth = 1.5;
        ctx.stroke();
        const tipX = cx + ux * 16;
        const tipY = cy + uy * 16;
        ctx.beginPath();
        ctx.moveTo(tipX, tipY);
        ctx.lineTo(tipX - ux * 5 - uy * 3.5, tipY - uy * 5 + ux * 3.5);
        ctx.lineTo(tipX - ux * 5 + uy * 3.5, tipY - uy * 5 - ux * 3.5);
        ctx.closePath();
        ctx.fillStyle = '#7dd3fc';
        ctx.fill();
      }

      if (casterVisible) {
        ctx.beginPath();
        ctx.arc(cx, cy, 8, 0, Math.PI * 2);
        ctx.strokeStyle = 'rgba(56,189,248,0.85)';
        ctx.lineWidth = 1.4;
        ctx.stroke();
        ctx.beginPath();
        ctx.arc(cx, cy, 4, 0, Math.PI * 2);
        ctx.fillStyle = '#38bdf8';
        ctx.fill();
        ctx.strokeStyle = '#ffffff';
        ctx.lineWidth = 1.2;
        ctx.stroke();
      }
    }
  }

  // 6. Optional top-level `frame.callouts` or `frame.view.callouts`
  const extraCallouts = [...(frame.callouts ?? []), ...(v.callouts ?? [])];
  if (extraCallouts.length > 0) {
    const gd = (frame.draw ?? []).find((d) => d.k === 'graph0d');
    const nodeById = gd ? new Map(gd.nodes.map((n) => [n.id, n])) : null;
    for (const co of extraCallouts) {
      let pt = co.p ?? co.pos;
      if (nodeById && (co.nodeId || co.actorId)) {
        const nid = co.nodeId ?? co.actorId;
        const ov = nodeOffsets?.get(nid);
        if (ov) pt = [ov[0], ov[1], 0];
        else if (!pt) {
          const nd = nodeById.get(nid);
          if (nd) pt = [nd.x, nd.y, 0];
        }
      }
      if (!pt) continue;
      if (g.is3d && g.depth(pt) < 0.25) continue;
      const [sx, sy] = g.px(pt);
      const prog = co.progress !== undefined
        ? co.progress
        : (co.age !== undefined && co.ttl ? co.age / Math.max(0.05, co.ttl) : 0);
      drawCalloutBadge(ctx, sx, sy - (g.isGraph ? 22 : 4), co.text ?? co.label, co.c ?? co.color, prog);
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
  ctx.fillStyle = '#0d1117';
  ctx.fillRect(x0, y0, w, 3);
  ctx.fillStyle = hp > 0.5 ? '#4ade80' : hp > 0.2 ? '#facc15' : '#ef4444';
  ctx.fillRect(x0, y0, w * Math.max(0, hp), 3);
}

export function region(ctx, g, p, forward, radius, coneCos, fill, stroke, dash) {
  if (!p) return;
  if (g.is3d) {
    const rad = Math.max(0.15, radius ?? 1);
    if (g.depth(p) < NEAR_Z - rad) return;
    if (coneCos > -0.999 && forward) {
      const half = Math.acos(clamp(coneCos, -1, 1));
      drawCone3D(ctx, g, p, forward, null, rad, half, fill, stroke, dash);
      return;
    }
    ctx.save();
    if (drawRing3D(ctx, g, p, rad, 24)) {
      if (fill) { ctx.fillStyle = fill; ctx.fill(); }
      if (stroke) {
        if (dash) ctx.setLineDash(dash);
        ctx.strokeStyle = stroke;
        ctx.lineWidth = 1.3;
        ctx.stroke();
        ctx.setLineDash([]);
      }
    }
    ctx.restore();
    return;
  }

  const [x, y] = g.px(p);
  const r = g.isGraph ? 22 : Math.max(1.5, radius * g.s);
  ctx.beginPath();
  if (!g.isGraph && coneCos > -0.999 && forward) {
    const [fx, fy] = g.dir(forward);
    const a = Math.atan2(fy, fx);
    const half = Math.acos(clamp(coneCos, -1, 1));
    ctx.moveTo(x, y);
    ctx.arc(x, y, r, a - half, a + half);
    ctx.closePath();
  } else {
    ctx.arc(x, y, r, 0, Math.PI * 2);
  }
  if (fill) {
    ctx.fillStyle = fill;
    ctx.fill();
  }
  if (stroke) {
    if (dash) ctx.setLineDash(dash);
    ctx.strokeStyle = stroke;
    ctx.lineWidth = 1.3;
    ctx.stroke();
    ctx.setLineDash([]);
  }
}

function label(ctx, g, p, radius, text) {
  if (!p) return;
  if (g.is3d && g.depth(p) < NEAR_Z) return;
  const [x, y] = g.px(p);
  const scale = g.is3d ? g.scaleAt(p) : g.s;
  ctx.font = '600 9.5px system-ui, sans-serif';
  ctx.fillStyle = INK;
  ctx.textAlign = 'center';
  ctx.fillText(text, x, y - Math.max(8, radius * scale) - 4);
}

export function drawCaster(ctx, g, cast) {
  if (g.isGraph || !cast?.origin || !cast?.forward) return;
  if (g.is3d && g.depth(cast.origin) < 0.25) return;
  const [x, y] = g.px(cast.origin);
  const [fx, fy] = g.dir(cast.forward);
  const l = Math.hypot(fx, fy);
  ctx.save();
  ctx.strokeStyle = INK;
  ctx.fillStyle = INK;
  ctx.lineWidth = 1.4;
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

export function drawFrame(ctx, g, panel, opts = {}) {
  const cam = opts?.cam ?? g.cam ?? DEFAULT_CAM;
  ctx.save();
  ctx.strokeStyle = '#263140';
  ctx.lineWidth = 1;
  ctx.strokeRect(g.x + 0.5, g.y + 0.5, g.w - 1, g.h - 1);

  if (!panel.isGraph && !g.is3d && (panel.v === 2 || panel.name === 'side')) {
    ctx.strokeStyle = '#3b4756';
    ctx.beginPath();
    ctx.moveTo(g.x, g.pv(0));
    ctx.lineTo(g.x + g.w, g.pv(0));
    ctx.stroke();
  }

  ctx.fillStyle = MUTED;
  ctx.font = '600 10px system-ui, sans-serif';
  ctx.textAlign = 'left';
  if (!panel.isGraph && !g.is3d) {
    const m = g.s;
    ctx.fillRect(g.x + 8, g.y + g.h - 10, m, 2);
    ctx.fillText('1 m', g.x + 12 + m, g.y + g.h - 6);
  } else if (g.is3d && g.w > 180) {
    const degYaw = Math.round(((cam.yaw ?? DEFAULT_CAM.yaw) * 180) / Math.PI);
    const degPitch = Math.round(((cam.pitch ?? DEFAULT_CAM.pitch) * 180) / Math.PI);
    const zm = (cam.zoom ?? 1).toFixed(2);
    ctx.fillStyle = MUTED;
    ctx.fillText(`3D  yaw ${degYaw} deg · pitch ${degPitch} deg · ${zm}x`, g.x + 8, g.y + g.h - 7);
  }
  ctx.fillStyle = MUTED;
  ctx.fillText(panel.name, g.x + 8, g.y + 13);
  ctx.restore();
}
