/**
 * Spatial World Helper Kit (`kits/spatial.ts` — NOT part of OGMR core!).
 *
 * Defines `SpatialLocus` and all 2D/3D geometry helpers so spatial adapters stay thin while the
 * OGMR core remains 100% dimension-agnostic:
 * - `SpatialLocus`: `{ pos, vel, forward, normal, subject?, home? }`
 * - `resolveSpatialRegion`: decodes `sphere`/`cone`/`line`/`wall`/`shell` scopes + `growth`/`sweep`/`dir-*` aspects
 * - `launchSpatialInstance`: computes smooth 2D/3D launch velocity & bodyRadius from `ogmr.physical:ballistic`
 * - `mergeSpatialLoci`: energy-weighted centroid/forward merger for Magic `join: 'all'`
 * - `spatialCostScale`: M2 modifier costScale (2D area for dims=2, 3D volume for dims=3)
 */
import { clamp } from './util.ts';
import { add, addScaled, cross, dist, dot, isFiniteVec, len, norm, perpendicular, rejectFrom, rotate, scale, sub, type Vec3, ZERO } from './vec.ts';

/** Symbolic concept identifier (e.g. "ogmr.physical:sphere"). */
export type ConceptRef = string;

/** Structural scope descriptor: concept identifier plus numeric arguments. */
export interface ScopeUse {
  concept: ConceptRef;
  args: Record<string, number>;
}

/** Resolved continuous modulation aspect or carrier modifier. */
export interface ResolvedAspect {
  concept: ConceptRef;
  /** Value in the modulation's algebra (multiplicative factor or offset). */
  value: number;
  /** Effective normalised strength in [-1, 1]. */
  strength: number;
}

const P = (n: string): ConceptRef => `ogmr.physical:${n}`;

export const SPATIAL_SCOPES = {
  sphere: P('sphere'),
  cone: P('cone'),
  line: P('line'),
  wall: P('wall'),
  shell: P('shell'),
  ballistic: P('ballistic'),
} as const;

export const ALL_PHYSICAL_SCOPES: ConceptRef[] = Object.values(SPATIAL_SCOPES);

export const SPATIAL_ASPECTS = {
  growth: P('growth'),
  sweep: P('sweep'),
  dirRadial: P('dir-radial'),
  dirForward: P('dir-forward'),
  dirVortex: P('dir-vortex'),
} as const;

export const ALL_SPATIAL_ASPECTS: ConceptRef[] = Object.values(SPATIAL_ASPECTS);

/** Opaque locus type used by 2D and 3D spatial worlds. */
export interface SpatialLocus {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
  /** Struck body id (when born at a body contact), so senses target it alone and child carriers skip it. */
  subject?: unknown;
  /** Original cast origin (fallback target for `recall` in worlds without a caster body). */
  home?: Vec3;
}

/** Resolved geometric region interpreted by spatial adapters. */
export interface SpatialRegion {
  center: Vec3;
  radius: number;
  coneCos: number;
  falloff: number;
  forward: Vec3;
  normal: Vec3;
  dir: [number, number, number];
  /** Optional specialised shape (`line`, `wall`, `shell`) and its args. */
  shape?: ScopeUse;
}

/** Hit reported by a world's internal swept-sphere probe. */
export interface Hit {
  point: Vec3;
  normal: Vec3;
  t: number;
  kind?: 'surface' | 'body';
  id?: unknown;
}

const GOLDEN = Math.PI * (3 - Math.sqrt(5));

/** Construct a normalised SpatialLocus (optionally flattened into a 2D plane orthogonal to `normal`). */
export function makeSpatialLocus(
  origin: Vec3,
  forwardIn: Vec3,
  normalIn: Vec3,
  dims: 2 | 3 = 3,
  vel: Vec3 = ZERO,
  subject?: unknown,
  home?: Vec3,
): SpatialLocus {
  const pos: Vec3 = isFiniteVec(origin) ? [...origin] : [0, 0, 0];
  let forward = norm(isFiniteVec(forwardIn) ? forwardIn : [1, 0, 0]);
  let normal = norm(isFiniteVec(normalIn) ? normalIn : [0, 0, 1], perpendicular(forward));
  if (dims === 2) {
    forward = norm(rejectFrom(forward, normal), perpendicular(normal));
  } else {
    normal = norm(rejectFrom(normal, forward), perpendicular(forward));
  }
  return {
    pos,
    vel: dims === 2 ? rejectFrom(vel, normal) : [...vel],
    forward,
    normal,
    ...(subject !== undefined ? { subject } : {}),
    home: home ? [...home] : [...pos],
  };
}

function rotateBySweep(forward: Vec3, normal: Vec3, sweep: number, elapsed: number, dims: 2 | 3): Vec3 {
  const fwd = norm(forward);
  if (sweep === 0 || elapsed === 0) return fwd;
  const rot = rotate(fwd, normal, sweep * elapsed);
  return norm(dims === 2 ? rejectFrom(rot, normal) : rot, fwd);
}

/**
 * Decode a node's `(locus, scope, aspects, progress, elapsed)` into a concrete `SpatialRegion`.
 * Handles `sphere`, `cone`, `line`, `wall`, `shell`, plus continuous `growth`, `sweep`, and `dir-*` aspects.
 */
export function resolveSpatialRegion(
  locus: SpatialLocus,
  scope?: ScopeUse,
  aspects: readonly ResolvedAspect[] = [],
  progress = 0,
  elapsed = 0,
  dims: 2 | 3 = 3,
): SpatialRegion {
  let radius = 1;
  let falloff = 1;
  let coneCos = -1;
  let shape: ScopeUse | undefined;

  if (scope) {
    const a = scope.args;
    if (typeof a.radius === 'number' && Number.isFinite(a.radius)) radius = a.radius;
    if (typeof a.falloff === 'number' && Number.isFinite(a.falloff)) falloff = a.falloff;
    if (scope.concept === SPATIAL_SCOPES.cone && typeof a.coneCos === 'number' && Number.isFinite(a.coneCos)) coneCos = a.coneCos;
    if (scope.concept === SPATIAL_SCOPES.line || scope.concept === SPATIAL_SCOPES.wall || scope.concept === SPATIAL_SCOPES.shell) {
      shape = scope;
    }
  }

  let growth = 1;
  let sweep = 0;
  const dir: [number, number, number] = [0, 0, 0];
  for (const asp of aspects) {
    if (!Number.isFinite(asp.value)) continue;
    if (asp.concept === SPATIAL_ASPECTS.growth) growth *= asp.value;
    else if (asp.concept === SPATIAL_ASPECTS.sweep) sweep += asp.value;
    else if (asp.concept === SPATIAL_ASPECTS.dirRadial) dir[0] = clamp(dir[0] + asp.value, -1, 1);
    else if (asp.concept === SPATIAL_ASPECTS.dirForward) dir[1] = clamp(dir[1] + asp.value, -1, 1);
    else if (asp.concept === SPATIAL_ASPECTS.dirVortex) dir[2] = clamp(dir[2] + asp.value, -1, 1);
  }

  const grownR = growth !== 1 && progress > 0 ? radius * growth ** clamp(progress, 0, 1) : radius;
  const fwd = rotateBySweep(locus.forward, locus.normal, sweep, elapsed, dims);
  return {
    center: locus.pos,
    radius: grownR,
    coneCos,
    falloff,
    forward: fwd,
    normal: locus.normal,
    dir,
    ...(shape ? { shape } : {}),
  };
}

/**
 * Compute launch position, velocity, forward and bodyRadius for instance `index` of `count`
 * from a `ogmr.physical:ballistic` scope (or stationary default if absent).
 */
export function launchSpatialInstance(
  locus: SpatialLocus,
  index: number,
  count: number,
  scope: ScopeUse | undefined,
  dims: 2 | 3,
  up?: Vec3,
): { pos: Vec3; vel: Vec3; forward: Vec3; normal: Vec3; bodyRadius: number; home: Vec3; ignore: unknown[] } {
  const a = scope?.concept === SPATIAL_SCOPES.ballistic ? scope.args : {};
  const speed = a.speed ?? 0;
  const yaw = a.yaw ?? 0;
  const pitch = a.pitch ?? 0;
  const spread = a.spread ?? 0;
  const fan = a.fan ?? 0;
  const bodyRadius = a.bodyRadius ?? 0.1;

  const n = norm(locus.normal, [0, 0, 1]);
  const flatV = (v: Vec3): Vec3 => (dims === 2 ? rejectFrom(v, n) : v);
  let f = rotate(norm(locus.forward), n, yaw);
  if (pitch !== 0) {
    let upAxis: Vec3 | null = null;
    if (dims === 3) {
      upAxis = norm(rejectFrom(n, f), perpendicular(f));
    } else if (up && isFiniteVec(up)) {
      const u = flatV(up);
      if (len(u) > 1e-9) {
        const side = cross(n, f);
        upAxis = norm(rejectFrom(u, f), dot(side, u) >= 0 ? side : scale(side, -1));
      }
    }
    if (upAxis) f = norm(add(scale(f, Math.cos(pitch)), scale(upAxis, Math.sin(pitch))));
  }
  f = norm(flatV(f), locus.forward);

  let dir = f;
  if (spread >= 1e-9) {
    const c = Math.max(count, 1);
    const t = spread / Math.PI;
    if (dims === 2) {
      const ang = (1 - t) * spread * ((2 * index + 1) / c - 1) + t * ((2 * Math.PI * index) / c);
      dir = rotate(f, n, ang);
    } else {
      const u = norm(rejectFrom(n, f), perpendicular(f));
      const v = cross(f, u);
      const z = 1 - ((index + 0.5) / c) * (1 - Math.cos(spread));
      const r = Math.sqrt(Math.max(0, 1 - z * z));
      const phi = index * GOLDEN;
      const cone = norm(add(scale(f, z), add(scale(u, r * Math.cos(phi)), scale(v, r * Math.sin(phi)))));
      if (fan > 0) {
        const flat = rotate(f, n, (1 - t) * spread * ((2 * index + 1) / c - 1) + t * ((2 * Math.PI * index) / c));
        dir = norm(add(scale(cone, 1 - fan), scale(flat, fan)), flat);
      } else {
        dir = cone;
      }
    }
  }
  dir = norm(flatV(dir), f);
  return {
    pos: [...locus.pos],
    vel: flatV(scale(dir, speed)),
    forward: dir,
    normal: n,
    bodyRadius,
    home: locus.home ? [...locus.home] : [...locus.pos],
    ignore: locus.subject === undefined ? [] : [locus.subject],
  };
}

/** Apply spatial gate aspects (currently `sweep`) to evolve a SpatialLocus forward direction. */
export function evolveSpatialLocus(
  locus: SpatialLocus,
  aspects: readonly ResolvedAspect[],
  elapsed: number,
  dims: 2 | 3 = 3,
): SpatialLocus {
  let sweep = 0;
  for (const a of aspects) {
    if (a.concept === SPATIAL_ASPECTS.sweep && Number.isFinite(a.value)) sweep += a.value;
  }
  if (sweep === 0 || elapsed === 0) return locus;
  return { ...locus, forward: rotateBySweep(locus.forward, locus.normal, sweep, elapsed, dims) };
}

/** Flux-weighted centroid merger for spatial Magic `join: 'all'` barriers. */
export function mergeSpatialLoci(entries: ReadonlyArray<{ locus: SpatialLocus; weight: number }>): SpatialLocus {
  if (!entries.length) throw new RangeError('mergeSpatialLoci: entries must be non-empty');
  const first = entries[0]!.locus;
  const last = entries.at(-1)!.locus;
  let total = 0;
  let pos: Vec3 = ZERO;
  let vel: Vec3 = ZERO;
  let fwd: Vec3 = ZERO;
  for (const { locus, weight } of entries) {
    if (!(weight > 0)) continue;
    total += weight;
    pos = addScaled(pos, locus.pos, weight);
    vel = addScaled(vel, locus.vel, weight);
    fwd = addScaled(fwd, locus.forward, weight);
  }
  if (!(total > 0)) return last;
  return {
    pos: scale(pos, 1 / total),
    vel: scale(vel, 1 / total),
    forward: norm(fwd, last.forward),
    normal: first.normal,
    home: first.home ?? first.pos,
  };
}

/** Distance-from-centre test including cone constraint. Returns -1 when outside. */
export function regionDistance(r: SpatialRegion, p: Vec3, padding = 0): number {
  const d = dist(r.center, p);
  if (d > r.radius + padding) return -1;
  if (r.coneCos > -1 && d > 1e-9) {
    const c = dot(norm(sub(p, r.center)), norm(r.forward));
    if (c < r.coneCos) return -1;
  }
  return d;
}

/** Falloff weight (1 - d/R)^p, clamped to [0, 1]. */
export function falloffWeight(d: number, radius: number, p: number): number {
  if (d < 0) return 0;
  const x = Math.max(0, 1 - d / Math.max(radius, 1e-9));
  return p <= 0 ? 1 : x ** p;
}

/** Combined unit direction at point p for [radial, forward, vortex] mix; defaults to radial when mix is zero. */
export function directionAt(r: SpatialRegion, p: Vec3): Vec3 {
  const fwd = norm(r.forward);
  const radial = norm(sub(p, r.center), fwd);
  const vortex = norm(cross(r.normal, radial), fwd);
  const v: Vec3 = [
    r.dir[0] * radial[0] + r.dir[1] * fwd[0] + r.dir[2] * vortex[0],
    r.dir[0] * radial[1] + r.dir[1] * fwd[1] + r.dir[2] * vortex[1],
    r.dir[0] * radial[2] + r.dir[1] * fwd[2] + r.dir[2] * vortex[2],
  ];
  return norm(v, radial);
}

/** M2 `costScale` for spatial worlds: 2D sector area for dims=2, 3D cone/sphere volume for dims=3. */
export function spatialCostScale(r: SpatialRegion, dims: 2 | 3): number {
  if (dims === 2) {
    const frac2d = Math.acos(clamp(r.coneCos, -1, 1)) / Math.PI;
    return Math.PI * r.radius ** 2 * Math.max(frac2d, 1e-3);
  }
  const frac3d = (1 - r.coneCos) / 2;
  return ((4 / 3) * Math.PI * r.radius ** 3) * Math.max(frac3d, 1e-3);
}

/** Distribute a total over weighted targets (always returns an array matching `weights.length`). */
export function distribute(total: number, weights: readonly number[]): number[] {
  let s = 0;
  for (let i = 0; i < weights.length; i++) s += weights[i]!;
  if (!(s > 0)) return weights.map(() => 0);
  return weights.map((w) => (total * w) / s);
}

// ---- Ergonomic spatial authoring helpers (scopes & aspects) --------------------------------

export const spatial = {
  sphere: (radius = 1, falloff = 1): ScopeUse => ({ concept: SPATIAL_SCOPES.sphere, args: { radius, falloff } }),
  cone: (radius = 1, coneCos = 0, falloff = 1): ScopeUse => ({ concept: SPATIAL_SCOPES.cone, args: { radius, falloff, coneCos } }),
  line: (radius = 5, width = 0.5, falloff = 1): ScopeUse => ({ concept: SPATIAL_SCOPES.line, args: { radius, falloff, width } }),
  wall: (radius = 3, thickness = 0.5, falloff = 1): ScopeUse => ({ concept: SPATIAL_SCOPES.wall, args: { radius, falloff, thickness } }),
  shell: (radius = 3, width = 1, falloff = 1): ScopeUse => ({ concept: SPATIAL_SCOPES.shell, args: { radius, falloff, width } }),
  ballistic: (o: { speed?: number; yaw?: number; pitch?: number; spread?: number; fan?: number; bodyRadius?: number } = {}): ScopeUse => ({
    concept: SPATIAL_SCOPES.ballistic,
    args: {
      speed: o.speed ?? 0,
      yaw: o.yaw ?? 0,
      pitch: o.pitch ?? 0,
      spread: o.spread ?? 0,
      fan: o.fan ?? 0,
      bodyRadius: o.bodyRadius ?? 0.1,
    },
  }),
  growth: (ratio: number, weight = 0.01) => ({
    concept: SPATIAL_ASPECTS.growth,
    weight,
    value: clamp(Math.log(Math.max(0.1, Math.min(10, ratio))) / Math.log(10), -1, 1),
  }),
  sweep: (radPerSec: number, weight = 0.01) => ({
    concept: SPATIAL_ASPECTS.sweep,
    weight,
    value: clamp(radPerSec / 6, -1, 1),
  }),
  dir: (mix: readonly [number, number, number], weight = 0.005) => {
    const out: Array<{ concept: ConceptRef; weight: number; value: number }> = [];
    if (mix[0] !== 0) out.push({ concept: SPATIAL_ASPECTS.dirRadial, weight, value: clamp(mix[0], -1, 1) });
    if (mix[1] !== 0) out.push({ concept: SPATIAL_ASPECTS.dirForward, weight, value: clamp(mix[1], -1, 1) });
    if (mix[2] !== 0) out.push({ concept: SPATIAL_ASPECTS.dirVortex, weight, value: clamp(mix[2], -1, 1) });
    return out;
  },
};
