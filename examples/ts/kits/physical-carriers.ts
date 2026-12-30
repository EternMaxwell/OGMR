/**
 * Pure Stateless Spatial Carrier Physics Steppers (`kits/physical-carriers.ts`).
 *
 * Implements 4 zero-dependency, deterministic physics steppers for OGMR v1.0.0 spatial worlds:
 *   1. `projectile`: ballistic flight with gravity, drag/thrust, bounce, pierce, and homing.
 *   2. `boomerang`: smooth out-and-back curved flight returning cleanly to origin/anchor.
 *   3. `orbit`: exact parametric circular orbit around a stationary or moving anchor.
 *   4. `wave`: expanding annulus front producing typed `ring` `SpatialLocusData`.
 */
import { clamp } from './util.ts';
import {
  add,
  addScaled,
  isFiniteVec,
  len,
  norm,
  scale,
  sub,
  type Vec3,
  ZERO,
} from './vec.ts';
import { makeSpatialLocusData, type SpatialLocusData } from './locus.ts';
import {
  flattenPos,
  flattenVec,
  makeSpatialFrame,
  solveProjectileStep,
  type Hit,
  type ProjectileStepContact,
} from './spatial.ts';

/* ========================================================================= */
/* 1. Projectile Carrier (ballistic + gravity + bounce + pierce + homing)    */
/* ========================================================================= */

export interface ProjectileCarrierState {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
  origin: Vec3;
  elapsed: number;
  bouncesLeft: number;
  piercesLeft: number;
  ignoredIds: ReadonlyArray<string | number>;
  stopped: boolean;
}

export interface ProjectileCarrierParams {
  dims: 2 | 3;
  radius?: number;
  gravity?: Vec3;
  gravityScale?: number;
  drag?: number;
  thrust?: number;
  restitution?: number;
  homingTarget?: Vec3 | null;
  homingRate?: number;
  maxTime?: number;
  probe?: (
    from: Vec3,
    to: Vec3,
    radius: number,
    ignore?: readonly (string | number)[],
  ) => Hit | null;
}

export interface ProjectileCarrierStepResult {
  state: ProjectileCarrierState;
  contacts: ProjectileStepContact[];
  expired: boolean;
}

/** Initialise a stateless `ProjectileCarrierState` from a `SpatialLocusData` and launch speed. */
export function createProjectileState(
  locus: SpatialLocusData,
  speed: number,
  opts: {
    dims?: 2 | 3;
    bounces?: number;
    pierces?: number;
    ignoreIds?: ReadonlyArray<string | number>;
  } = {},
): ProjectileCarrierState {
  const dims = opts.dims ?? 3;
  const frame = makeSpatialFrame(locus.forward, locus.normal, dims);
  const safeSpeed = Number.isFinite(speed) ? Math.max(0, speed) : 0;
  const ignoredIds: Array<string | number> = opts.ignoreIds ? [...opts.ignoreIds] : [];
  if (locus.sourceId !== undefined && !ignoredIds.includes(locus.sourceId)) {
    ignoredIds.push(locus.sourceId);
  }
  return {
    pos: [...locus.pos],
    vel: scale(frame.forward, safeSpeed),
    forward: frame.forward,
    normal: frame.normal,
    origin: [...locus.pos],
    elapsed: 0,
    bouncesLeft: Math.max(0, Math.floor(opts.bounces ?? 0)),
    piercesLeft: Math.max(0, Math.floor(opts.pierces ?? 0)),
    ignoredIds,
    stopped: false,
  };
}

/** Advance a ballistic projectile by `dt` seconds without mutating `state`. */
export function stepProjectileCarrier(
  state: ProjectileCarrierState,
  dt: number,
  params: ProjectileCarrierParams,
): ProjectileCarrierStepResult {
  if (state.stopped || !(dt > 0)) {
    return { state, contacts: [], expired: false };
  }

  const nextElapsed = state.elapsed + dt;
  const step = solveProjectileStep({
    pos: state.pos,
    vel: state.vel,
    forward: state.forward,
    normal: state.normal,
    origin: state.origin,
    dims: params.dims,
    dt,
    radius: params.radius,
    gravity: params.gravity,
    gravityScale: params.gravityScale,
    drag: params.drag,
    thrust: params.thrust,
    homingTarget: params.homingTarget,
    homingRate: params.homingRate,
    bouncesLeft: state.bouncesLeft,
    restitution: params.restitution,
    piercesLeft: state.piercesLeft,
    ignore: state.ignoredIds,
    probe: params.probe,
  });

  const expired = params.maxTime !== undefined && nextElapsed >= params.maxTime;
  const ignoredIds =
    step.ignoredAdded.length > 0 ? [...state.ignoredIds, ...step.ignoredAdded] : state.ignoredIds;

  return {
    state: {
      pos: step.pos,
      vel: step.vel,
      forward: step.forward,
      normal: state.normal,
      origin: state.origin,
      elapsed: nextElapsed,
      bouncesLeft: step.bouncesLeft,
      piercesLeft: step.piercesLeft,
      ignoredIds,
      stopped: step.stopped || expired,
    },
    contacts: step.contacts,
    expired,
  };
}

/** Project a `ProjectileCarrierState` into a typed `SpatialLocusData`. */
export function projectileStateToLocus(
  state: ProjectileCarrierState,
  opts: Omit<SpatialLocusData, 'kind' | 'pos' | 'forward' | 'normal'> = {},
): SpatialLocusData {
  return makeSpatialLocusData(state.pos, state.forward, state.normal, opts);
}

/* ========================================================================= */
/* 2. Boomerang Carrier (smooth out-and-back return curve)                   */
/* ========================================================================= */

export interface BoomerangCarrierState {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
  origin: Vec3;
  launchForward: Vec3;
  elapsed: number;
  returned: boolean;
}

export interface BoomerangCarrierParams {
  dims: 2 | 3;
  /** Maximum outbound distance along `launchForward` at `progress = 0.5` (metres). */
  maxRange: number;
  /** Total out-and-back flight duration (seconds). */
  duration: number;
  /** Lateral curve amplitude perpendicular to `launchForward` (metres, default `0.10 * maxRange`). */
  curveWidth?: number;
  /** Optional live return anchor (defaults to `state.origin`). */
  anchor?: Vec3;
  /** Probe radius when `probe` is supplied. */
  radius?: number;
  ignore?: readonly (string | number)[];
  probe?: (
    from: Vec3,
    to: Vec3,
    radius: number,
    ignore?: readonly (string | number)[],
  ) => Hit | null;
}

export interface BoomerangCarrierStepResult {
  state: BoomerangCarrierState;
  /** Normalised flight progress in `[0, 1]` (`0.5` = apex, `1.0` = returned to anchor). */
  progress: number;
  /** True during the return leg (`progress > 0.5`). */
  returning: boolean;
  hit: Hit | null;
}

/** Initialise a `BoomerangCarrierState` from a launch `SpatialLocusData`. */
export function createBoomerangState(
  locus: SpatialLocusData,
  dims: 2 | 3 = 3,
): BoomerangCarrierState {
  const frame = makeSpatialFrame(locus.forward, locus.normal, dims);
  return {
    pos: [...locus.pos],
    vel: ZERO,
    forward: frame.forward,
    normal: frame.normal,
    origin: [...locus.pos],
    launchForward: frame.forward,
    elapsed: 0,
    returned: false,
  };
}

/**
 * Advance a boomerang carrier along a C-infinity closed out-and-back loop:
 * - `x(tau) = maxRange * sin(pi * tau)` (strikes `anchor + maxRange * launchForward` at `tau = 0.5`).
 * - `y(tau) = 0.5 * curveWidth * sin(2 * pi * tau)` (smooth lateral arc without stopping at apex).
 * - Smoothly interpolates the return base from `origin` to live `anchor` so moving casters catch it cleanly.
 */
export function stepBoomerangCarrier(
  state: BoomerangCarrierState,
  dt: number,
  params: BoomerangCarrierParams,
): BoomerangCarrierStepResult {
  const duration = Math.max(1e-6, Number.isFinite(params.duration) ? params.duration : 1);
  if (state.returned || !(dt > 0)) {
    const progress = clamp(state.elapsed / duration, 0, 1);
    return { state, progress, returning: progress > 0.5, hit: null };
  }

  const nextElapsed = Math.min(duration, state.elapsed + dt);
  const tau = clamp(nextElapsed / duration, 0, 1);
  const frame = makeSpatialFrame(state.launchForward, state.normal, params.dims);

  const maxRange = Math.max(0, Number.isFinite(params.maxRange) ? params.maxRange : 0);
  const curveWidth =
    params.curveWidth !== undefined && Number.isFinite(params.curveWidth)
      ? params.curveWidth
      : 0.1 * maxRange;

  const anchor = params.anchor && isFiniteVec(params.anchor) ? params.anchor : state.origin;
  const base = add(scale(state.origin, 1 - tau), scale(anchor, tau));

  const x = maxRange * Math.sin(Math.PI * tau);
  const y = 0.5 * curveWidth * Math.sin(2 * Math.PI * tau);
  const offset = add(scale(frame.forward, x), scale(frame.side, y));
  const nextPos = flattenPos(add(base, offset), state.origin, frame.normal, params.dims);

  // Analytical tangent velocity (with fallback to finite difference if needed).
  const dxDt = (maxRange * Math.PI * Math.cos(Math.PI * tau)) / duration;
  const dyDt = (curveWidth * Math.PI * Math.cos(2 * Math.PI * tau)) / duration;
  const anchorVel = scale(sub(anchor, state.origin), 1 / duration);
  const rawVel = add(anchorVel, add(scale(frame.forward, dxDt), scale(frame.side, dyDt)));
  const vel = flattenVec(rawVel, frame.normal, params.dims);
  const disp = sub(nextPos, state.pos);
  const forward = len(vel) > 1e-9 ? norm(vel) : len(disp) > 1e-9 ? norm(disp) : state.forward;

  let hit: Hit | null = null;
  if (params.probe && len(disp) > 1e-12) {
    try {
      const h = params.probe(state.pos, nextPos, Math.max(0, params.radius ?? 0.15), params.ignore);
      hit = h && isFiniteVec(h.point) && isFiniteVec(h.normal) ? h : null;
    } catch {
      hit = null;
    }
  }

  return {
    state: {
      pos: nextPos,
      vel,
      forward,
      normal: frame.normal,
      origin: state.origin,
      launchForward: frame.forward,
      elapsed: nextElapsed,
      returned: tau >= 1 - 1e-9,
    },
    progress: tau,
    returning: tau > 0.5,
    hit,
  };
}

/** Project a `BoomerangCarrierState` into a typed `SpatialLocusData`. */
export function boomerangStateToLocus(
  state: BoomerangCarrierState,
  opts: Omit<SpatialLocusData, 'kind' | 'pos' | 'forward' | 'normal'> = {},
): SpatialLocusData {
  return makeSpatialLocusData(state.pos, state.forward, state.normal, opts);
}

/* ========================================================================= */
/* 3. Orbit Carrier (exact parametric circular orbit around anchor)          */
/* ========================================================================= */

export interface OrbitCarrierState {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
  anchor: Vec3;
  /** Reference zero-angle unit axis in the orbit plane. */
  axisX: Vec3;
  /** Current orbital angle in radians. */
  angle: number;
  elapsed: number;
}

export interface OrbitCarrierParams {
  dims: 2 | 3;
  /** Orbit radius around `anchor` (metres). */
  radius: number;
  /** Angular speed in rad/s (positive = CCW around `normal`, negative = CW). */
  angularSpeed: number;
  /** Optional updated moving anchor (defaults to `state.anchor`). */
  anchor?: Vec3;
  /** Probe radius when `probe` is supplied. */
  probeRadius?: number;
  ignore?: readonly (string | number)[];
  probe?: (
    from: Vec3,
    to: Vec3,
    radius: number,
    ignore?: readonly (string | number)[],
  ) => Hit | null;
}

export interface OrbitCarrierStepResult {
  state: OrbitCarrierState;
  hit: Hit | null;
}

/** Initialise an `OrbitCarrierState` on a circle of `radius` around `locus.pos`. */
export function createOrbitState(
  locus: SpatialLocusData,
  radius: number,
  initialAngle = 0,
  dims: 2 | 3 = 3,
): OrbitCarrierState {
  const frame = makeSpatialFrame(locus.forward, locus.normal, dims);
  const r = Math.max(0, Number.isFinite(radius) ? radius : 0);
  const ang = Number.isFinite(initialAngle) ? initialAngle : 0;
  const c = Math.cos(ang);
  const s = Math.sin(ang);
  const radial = add(scale(frame.forward, c), scale(frame.side, s));
  const tangent = norm(add(scale(frame.forward, -s), scale(frame.side, c)), frame.side);
  const pos = addScaled(locus.pos, radial, r);
  return {
    pos,
    vel: ZERO,
    forward: tangent,
    normal: frame.normal,
    anchor: [...locus.pos],
    axisX: frame.forward,
    angle: ang,
    elapsed: 0,
  };
}

/** Advance a parametric circular orbit carrier around `anchor` with zero radial drift. */
export function stepOrbitCarrier(
  state: OrbitCarrierState,
  dt: number,
  params: OrbitCarrierParams,
): OrbitCarrierStepResult {
  if (!(dt > 0)) {
    return { state, hit: null };
  }

  const frame = makeSpatialFrame(state.axisX, state.normal, params.dims);
  const omega = Number.isFinite(params.angularSpeed) ? params.angularSpeed : 0;
  const r = Math.max(0, Number.isFinite(params.radius) ? params.radius : 0);
  const anchor = params.anchor && isFiniteVec(params.anchor) ? params.anchor : state.anchor;

  const nextAngle = state.angle + omega * dt;
  const c = Math.cos(nextAngle);
  const s = Math.sin(nextAngle);
  const radial = add(scale(frame.forward, c), scale(frame.side, s));
  const tangent = norm(add(scale(frame.forward, -s), scale(frame.side, c)), frame.side);
  const nextPos = addScaled(anchor, radial, r);

  const vel = scale(tangent, r * omega);
  const forward = omega < 0 ? scale(tangent, -1) : tangent;

  let hit: Hit | null = null;
  if (params.probe && len(sub(nextPos, state.pos)) > 1e-12) {
    try {
      const h = params.probe(
        state.pos,
        nextPos,
        Math.max(0, params.probeRadius ?? 0.15),
        params.ignore,
      );
      hit = h && isFiniteVec(h.point) && isFiniteVec(h.normal) ? h : null;
    } catch {
      hit = null;
    }
  }

  return {
    state: {
      pos: nextPos,
      vel,
      forward,
      normal: frame.normal,
      anchor: [...anchor],
      axisX: frame.forward,
      angle: nextAngle,
      elapsed: state.elapsed + dt,
    },
    hit,
  };
}

/** Project an `OrbitCarrierState` into a typed `SpatialLocusData`. */
export function orbitStateToLocus(
  state: OrbitCarrierState,
  opts: Omit<SpatialLocusData, 'kind' | 'pos' | 'forward' | 'normal'> = {},
): SpatialLocusData {
  return makeSpatialLocusData(state.pos, state.forward, state.normal, opts);
}

/* ========================================================================= */
/* 4. Wave Carrier (expanding annulus front)                                 */
/* ========================================================================= */

export interface WaveCarrierState {
  origin: Vec3;
  forward: Vec3;
  normal: Vec3;
  /** Current outer front radius (metres). */
  radius: number;
  /** Outer front radius at the previous step (metres). */
  prevRadius: number;
  /** Active annulus band width (metres). */
  bandWidth: number;
  elapsed: number;
  finished: boolean;
}

export interface WaveCarrierParams {
  /** Radial expansion speed (m/s). */
  speed: number;
  /** Maximum outer radius before the wave completes (metres). */
  maxRadius: number;
  /** Optional override for the annulus front thickness (metres). */
  bandWidth?: number;
}

export interface WaveCarrierStepResult {
  state: WaveCarrierState;
  innerRadius: number;
  outerRadius: number;
  /** Ready-to-use `SpatialLocusData` carrying `{ kind: 'ring', innerRadius, outerRadius }`. */
  locus: SpatialLocusData;
}

/** Initialise a `WaveCarrierState` expanding outward from `locus.pos`. */
export function createWaveState(
  locus: SpatialLocusData,
  bandWidth = 0.75,
  initialRadius = 0,
): WaveCarrierState {
  const safeBand = Number.isFinite(bandWidth) ? Math.max(0.05, bandWidth) : 0.75;
  const safeInit = Number.isFinite(initialRadius) ? Math.max(0, initialRadius) : 0;
  return {
    origin: [...locus.pos],
    forward: norm(locus.forward),
    normal: norm(locus.normal, [0, 0, 1]),
    radius: safeInit,
    prevRadius: safeInit,
    bandWidth: safeBand,
    elapsed: 0,
    finished: false,
  };
}

/** Project a `WaveCarrierState` into a typed `ring` `SpatialLocusData`. */
export function waveStateToLocus(
  state: WaveCarrierState,
  opts: Omit<SpatialLocusData, 'kind' | 'pos' | 'forward' | 'normal' | 'shape'> = {},
): SpatialLocusData {
  const innerRadius = Math.max(0, Math.min(state.radius - state.bandWidth, state.prevRadius));
  const outerRadius = Math.max(innerRadius, state.radius);
  return makeSpatialLocusData(state.origin, state.forward, state.normal, {
    ...opts,
    shape: { kind: 'ring', innerRadius, outerRadius },
  });
}

/**
 * Advance an expanding radial wave front by `dt` seconds.
 * Guarantees continuous sweep coverage (no target tunneling even when `speed * dt > bandWidth`)
 * by bounding `innerRadius <= prevRadius`.
 */
export function stepWaveCarrier(
  state: WaveCarrierState,
  dt: number,
  params: WaveCarrierParams,
): WaveCarrierStepResult {
  const band =
    params.bandWidth !== undefined && Number.isFinite(params.bandWidth)
      ? Math.max(0.05, params.bandWidth)
      : state.bandWidth;
  const maxRadius = Math.max(0, Number.isFinite(params.maxRadius) ? params.maxRadius : 0);

  if (state.finished || !(dt > 0)) {
    const innerRadius = Math.max(0, Math.min(state.radius - band, state.prevRadius));
    const outerRadius = Math.max(innerRadius, state.radius);
    return {
      state,
      innerRadius,
      outerRadius,
      locus: makeSpatialLocusData(state.origin, state.forward, state.normal, {
        shape: { kind: 'ring', innerRadius, outerRadius },
      }),
    };
  }

  const speed = Math.max(0, Number.isFinite(params.speed) ? params.speed : 0);
  const prevRadius = state.radius;
  const nextRadius = Math.min(maxRadius, prevRadius + speed * dt);
  const innerRadius = Math.max(0, Math.min(nextRadius - band, prevRadius));
  const finished = nextRadius >= maxRadius - 1e-9;

  const nextState: WaveCarrierState = {
    origin: state.origin,
    forward: state.forward,
    normal: state.normal,
    radius: nextRadius,
    prevRadius,
    bandWidth: band,
    elapsed: state.elapsed + dt,
    finished,
  };

  return {
    state: nextState,
    innerRadius,
    outerRadius: nextRadius,
    locus: makeSpatialLocusData(state.origin, state.forward, state.normal, {
      shape: { kind: 'ring', innerRadius, outerRadius: nextRadius },
    }),
  };
}
