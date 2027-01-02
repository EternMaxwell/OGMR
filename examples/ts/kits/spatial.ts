/**
 * Pure 2D/3D Spatial Geometry & Aim Kit (`kits/spatial.ts` -- NOT part of OGMR core).
 *
 * Provides stateless orthonormal frame construction, 2D plane projection, aim rotation,
 * multi-ray scatter fans, angular steering, weight distribution, and swept ballistic step
 * solving with zero legacy v0.x concept/scope dependencies.
 */
import { clamp } from './util.ts';
import {
  add,
  addScaled,
  cross,
  dot,
  isFiniteVec,
  len,
  norm,
  perpendicular,
  rejectFrom,
  rotate,
  scale,
  sub,
  type Vec3,
  ZERO,
} from './vec.ts';

/** Hit reported by a world's internal swept-sphere or ray probe. */
export interface Hit {
  point: Vec3;
  normal: Vec3;
  /** Parametric fraction along the swept segment in `[0, 1]`. */
  t: number;
  kind?: 'surface' | 'body';
  id?: string | number;
  /** Optional world surface tag (e.g. `'stone'`, `'wall'`, `'barrier'`, `'boundary'`). */
  surfaceTag?: string;
}

/**
 * Right-handed orthonormal frame `(forward, side, normal)`:
 * - `forward`: unit aim direction (projected into the plane orthogonal to `normal` in 2D).
 * - `side`: `norm(cross(normal, forward))`, so rotating `forward` around `normal` by `+theta`
 *   yields `cos(theta) * forward + sin(theta) * side`.
 * - `normal`: unit plane normal / up axis orthogonal to `forward` and `side`.
 */
export interface SpatialFrame {
  forward: Vec3;
  side: Vec3;
  normal: Vec3;
}

const GOLDEN_ANGLE = Math.PI * (3 - Math.sqrt(5));

/** Construct a right-handed orthonormal `SpatialFrame` in 2D or 3D. */
export function makeSpatialFrame(
  forwardIn: Vec3,
  normalIn: Vec3 = [0, 0, 1],
  dims: 2 | 3 = 3,
): SpatialFrame {
  let forward = norm(isFiniteVec(forwardIn) ? forwardIn : [1, 0, 0], [1, 0, 0]);
  let normal = norm(isFiniteVec(normalIn) ? normalIn : [0, 0, 1], perpendicular(forward));
  if (dims === 2) {
    forward = norm(rejectFrom(forward, normal), perpendicular(normal));
  } else {
    normal = norm(rejectFrom(normal, forward), perpendicular(forward));
  }
  const side = norm(cross(normal, forward), perpendicular(forward));
  return { forward, side, normal };
}

/** Project vector `v` into the plane orthogonal to `normal` when `dims === 2`, or copy in 3D. */
export function flattenVec(v: Vec3, normal: Vec3, dims: 2 | 3): Vec3 {
  if (dims === 3) return [v[0], v[1], v[2]];
  const n = norm(normal, [0, 0, 1]);
  return rejectFrom(v, n);
}

/** Project point `p` onto the plane through `origin` orthogonal to `normal` when `dims === 2`. */
export function flattenPos(p: Vec3, origin: Vec3, normal: Vec3, dims: 2 | 3): Vec3 {
  if (dims === 3) return [p[0], p[1], p[2]];
  const n = norm(normal, [0, 0, 1]);
  return add(origin, rejectFrom(sub(p, origin), n));
}

/** Rotate unit `forward` around `normal` by `angleRad` radians (projected into 2D plane if `dims === 2`). */
export function rotateAim(
  forward: Vec3,
  normal: Vec3,
  angleRad: number,
  dims: 2 | 3 = 3,
): Vec3 {
  const frame = makeSpatialFrame(forward, normal, dims);
  if (!Number.isFinite(angleRad) || angleRad === 0) return frame.forward;
  const rot = rotate(frame.forward, frame.normal, angleRad);
  return norm(dims === 2 ? rejectFrom(rot, frame.normal) : rot, frame.forward);
}

/**
 * Compute `Math.floor(count)` cleanly fanned unit directions centered on `forward`.
 *
 * - `spreadAngle` is the full angular aperture in radians (`>= 2 * Math.PI` yields a full
 *   non-overlapping 2D ring or 3D Fibonacci sphere).
 * - In 2D (`dims === 2`), directions lie strictly in the plane orthogonal to `normal`.
 * - In 3D (`dims === 3`), directions form an evenly spaced Fibonacci spherical cap of half-angle
 *   `min(spreadAngle * 0.5, Math.PI)` around `forward`.
 */
export function scatterDirections(
  forward: Vec3,
  normal: Vec3,
  count: number,
  spreadAngle: number,
  dims: 2 | 3 = 3,
): Vec3[] {
  const n = Math.floor(Number.isFinite(count) ? count : 1);
  if (n <= 0) return [];
  const frame = makeSpatialFrame(forward, normal, dims);
  if (n === 1) return [frame.forward];

  const spread = Number.isFinite(spreadAngle) ? Math.max(0, spreadAngle) : 0;
  if (spread <= 1e-12) {
    return Array.from({ length: n }, (): Vec3 => [...frame.forward]);
  }

  const out: Vec3[] = [];
  const fullCircle = spread >= Math.PI * 2 - 1e-3;
  if (dims === 2) {
    for (let i = 0; i < n; i++) {
      const ang = fullCircle
        ? (2 * Math.PI * i) / n
        : spread * (i / (n - 1) - 0.5);
      const dir = add(scale(frame.forward, Math.cos(ang)), scale(frame.side, Math.sin(ang)));
      out.push(norm(dir, frame.forward));
    }
    return out;
  }

  if (fullCircle) {
    if (n === 2) {
      return [frame.forward, scale(frame.forward, -1)];
    }
    for (let i = 0; i < n; i++) {
      const z = 1 - (2 * i) / (n - 1);
      const r = Math.sqrt(Math.max(0, 1 - z * z));
      const phi = i * GOLDEN_ANGLE;
      const radial = add(
        scale(frame.side, r * Math.cos(phi)),
        scale(frame.normal, r * Math.sin(phi)),
      );
      out.push(norm(add(scale(frame.forward, z), radial), frame.forward));
    }
    return out;
  }

  const halfAngle = Math.min(spread * 0.5, Math.PI);
  if (n === 2) {
    for (const ang of [-halfAngle, halfAngle]) {
      const dir = add(scale(frame.forward, Math.cos(ang)), scale(frame.side, Math.sin(ang)));
      out.push(norm(dir, frame.forward));
    }
    return out;
  }
  if (n === 3) {
    out.push(frame.forward);
    for (const ang of [-halfAngle, halfAngle]) {
      const dir = add(scale(frame.forward, Math.cos(ang)), scale(frame.side, Math.sin(ang)));
      out.push(norm(dir, frame.forward));
    }
    return out;
  }

  const cosHalf = Math.cos(halfAngle);
  for (let i = 0; i < n; i++) {
    const z = 1 - (i / (n - 1)) * (1 - cosHalf);
    const r = Math.sqrt(Math.max(0, 1 - z * z));
    const phi = i * GOLDEN_ANGLE;
    const radial = add(scale(frame.side, r * Math.cos(phi)), scale(frame.normal, r * Math.sin(phi)));
    out.push(norm(add(scale(frame.forward, z), radial), frame.forward));
  }
  return out;
}

/**
 * Steer velocity `vel` toward `target` at angular rate `rate` (rad/s) over step `dt`.
 * Positive `rate` steers toward `target`; negative `rate` steers away.
 */
export function turnToward(
  vel: Vec3,
  pos: Vec3,
  target: Vec3,
  rate: number,
  dt: number,
  normal: Vec3 = [0, 0, 1],
  dims: 2 | 3 = 3,
): Vec3 {
  const speed = len(vel);
  if (speed < 1e-9 || !Number.isFinite(rate) || rate === 0 || !(dt > 0)) return vel;
  const cur = scale(vel, 1 / speed);
  const want = norm(flattenVec(sub(target, pos), normal, dims), cur);
  const angle = Math.acos(clamp(dot(cur, want), -1, 1));
  const raw = cross(cur, want);
  const fallbackAxis =
    dims === 2 ? norm(normal, [0, 0, 1]) : norm(rejectFrom(normal, cur), perpendicular(cur));
  const axis = len(raw) > 1e-9 ? norm(raw) : fallbackAxis;
  const turn = rate > 0 ? Math.min(angle, rate * dt) : -Math.min(Math.PI - angle, -rate * dt);
  return flattenVec(scale(norm(rotate(cur, axis, turn), cur), speed), normal, dims);
}

/** Falloff weight `(1 - dist / radius) ^ exponent`, clamped to `[0, 1]`. */
export function falloffWeight(d: number, radius: number, exponent = 1): number {
  if (d < 0) return 0;
  const x = Math.max(0, 1 - d / Math.max(radius, 1e-9));
  return exponent <= 0 ? 1 : x ** exponent;
}

/** Distribute `total` proportionally across `weights` (returns zeros when total weight <= 0). */
export function distribute(total: number, weights: readonly number[]): number[] {
  let sum = 0;
  for (let i = 0; i < weights.length; i++) {
    const w = weights[i]!;
    if (Number.isFinite(w) && w > 0) sum += w;
  }
  if (!(sum > 0)) return weights.map(() => 0);
  return weights.map((w) => (Number.isFinite(w) && w > 0 ? (total * w) / sum : 0));
}

export interface ProjectileStepInput {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
  origin: Vec3;
  dims: 2 | 3;
  dt: number;
  radius?: number;
  gravity?: Vec3;
  gravityScale?: number;
  drag?: number;
  thrust?: number;
  homingTarget?: Vec3 | null;
  homingRate?: number;
  bouncesLeft?: number;
  restitution?: number;
  piercesLeft?: number;
  ignore?: readonly (string | number)[];
  probe?: (
    from: Vec3,
    to: Vec3,
    radius: number,
    ignore?: readonly (string | number)[],
  ) => Hit | null;
}

export interface ProjectileStepContact {
  pos: Vec3;
  normal: Vec3;
  forward: Vec3;
  hit: Hit;
  kind: 'impact' | 'bounce' | 'pierce';
}

export interface ProjectileStepResult {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  bouncesLeft: number;
  piercesLeft: number;
  contacts: ProjectileStepContact[];
  ignoredAdded: Array<string | number>;
  stopped: boolean;
}

/**
 * Pure stateless ballistic integration + swept multi-hit probe solver for one timestep `dt`.
 * Supports homing steering, exponential thrust/drag, scaled gravity, surface bounces with
 * restitution, and multi-body piercing without tunneling past subsequent obstacles.
 */
export function solveProjectileStep(input: ProjectileStepInput): ProjectileStepResult {
  const { dims, dt, origin } = input;
  const nrm = norm(input.normal, [0, 0, 1]);
  const radius = Math.max(0, input.radius ?? 0.1);
  const gravity = input.gravity ?? ZERO;
  const gravityScale = input.gravityScale ?? 1;
  const drag = input.drag ?? 0;
  const thrust = input.thrust ?? 0;
  const restitution = clamp(input.restitution ?? 0.85, 0, 1.5);
  let bouncesLeft = Math.max(0, Math.floor(input.bouncesLeft ?? 0));
  let piercesLeft = Math.max(0, Math.floor(input.piercesLeft ?? 0));

  const contacts: ProjectileStepContact[] = [];
  const ignoredAdded: Array<string | number> = [];

  if (!(dt > 0)) {
    return {
      pos: [...input.pos],
      vel: [...input.vel],
      forward: norm(input.vel, norm(input.forward)),
      bouncesLeft,
      piercesLeft,
      contacts,
      ignoredAdded,
      stopped: false,
    };
  }

  let vel = flattenVec(input.vel, nrm, dims);
  if (input.homingTarget && isFiniteVec(input.homingTarget) && input.homingRate) {
    vel = turnToward(vel, input.pos, input.homingTarget, input.homingRate, dt, nrm, dims);
  }

  const speedFactor = Math.exp((thrust - drag) * dt);
  vel = scale(vel, Number.isFinite(speedFactor) ? speedFactor : 1);
  vel = flattenVec(addScaled(vel, gravity, gravityScale * dt), nrm, dims);

  let forward = len(vel) > 1e-9 ? norm(vel) : norm(flattenVec(input.forward, nrm, dims), [1, 0, 0]);
  const p1 = flattenPos(addScaled(input.pos, vel, dt), origin, nrm, dims);

  if (!input.probe) {
    return {
      pos: p1,
      vel,
      forward,
      bouncesLeft,
      piercesLeft,
      contacts,
      ignoredAdded,
      stopped: false,
    };
  }

  const ignoreList: Array<string | number> = input.ignore ? [...input.ignore] : [];
  let curPos: Vec3 = [...input.pos];

  for (let iter = 0; iter < 8; iter++) {
    const seg = sub(p1, curPos);
    if (len(seg) <= 1e-12) {
      return {
        pos: p1,
        vel,
        forward,
        bouncesLeft,
        piercesLeft,
        contacts,
        ignoredAdded,
        stopped: false,
      };
    }

    let hit: Hit | null = null;
    try {
      const h = input.probe(curPos, p1, radius, ignoreList);
      hit = h && isFiniteVec(h.point) && isFiniteVec(h.normal) ? h : null;
    } catch {
      hit = null;
    }

    if (!hit) {
      return {
        pos: p1,
        vel,
        forward,
        bouncesLeft,
        piercesLeft,
        contacts,
        ignoredAdded,
        stopped: false,
      };
    }

    const back = norm(hit.normal, scale(forward, -1));
    const at = flattenPos(addScaled(hit.point, back, radius + 1e-3), origin, nrm, dims);

    if (hit.kind === 'body' && piercesLeft >= 1) {
      piercesLeft--;
      if (hit.id !== undefined) {
        ignoreList.push(hit.id);
        ignoredAdded.push(hit.id);
      }
      contacts.push({ pos: at, normal: back, forward, hit, kind: 'pierce' });
      const segDir = norm(seg, forward);
      curPos = flattenPos(addScaled(hit.point, segDir, 1e-3), origin, nrm, dims);
      if (dot(sub(p1, curPos), segDir) <= 1e-9) {
        return {
          pos: p1,
          vel,
          forward,
          bouncesLeft,
          piercesLeft,
          contacts,
          ignoredAdded,
          stopped: false,
        };
      }
      continue;
    }

    if (hit.kind !== 'body' && bouncesLeft >= 1) {
      bouncesLeft--;
      const vn = dot(vel, back);
      if (vn < 0) {
        vel = flattenVec(scale(addScaled(vel, back, -2 * vn), restitution), nrm, dims);
      } else {
        vel = flattenVec(scale(vel, restitution), nrm, dims);
      }
      if (len(vel) > 1e-9) forward = norm(vel);
      contacts.push({ pos: at, normal: back, forward, hit, kind: 'bounce' });
      return {
        pos: at,
        vel,
        forward,
        bouncesLeft,
        piercesLeft,
        contacts,
        ignoredAdded,
        stopped: false,
      };
    }

    if (
      hit.kind !== 'body' &&
      piercesLeft >= 1 &&
      hit.surfaceTag !== 'boundary' &&
      hit.surfaceTag !== 'barrier'
    ) {
      piercesLeft--;
      const pierceAt = flattenPos(hit.point, origin, nrm, dims);
      contacts.push({ pos: pierceAt, normal: back, forward, hit, kind: 'pierce' });
      const segDir = norm(seg, forward);
      // Step past one masonry tile/voxel thickness so wall-boring carriers do not
      // exhaust all remaining pierces inside the first millimeter of a solid wall.
      const boreStride = Math.max(1.0, radius * 2);
      curPos = flattenPos(addScaled(hit.point, segDir, boreStride), origin, nrm, dims);
      if (dot(sub(p1, curPos), segDir) <= 1e-9) {
        return {
          pos: p1,
          vel,
          forward,
          bouncesLeft,
          piercesLeft,
          contacts,
          ignoredAdded,
          stopped: false,
        };
      }
      continue;
    }

    contacts.push({ pos: at, normal: back, forward, hit, kind: 'impact' });
    return {
      pos: at,
      vel,
      forward,
      bouncesLeft,
      piercesLeft,
      contacts,
      ignoredAdded,
      stopped: true,
    };
  }

  return {
    pos: p1,
    vel,
    forward,
    bouncesLeft,
    piercesLeft,
    contacts,
    ignoredAdded,
    stopped: false,
  };
}
