/**
 * Adapter kit: geometry helpers shipped with the Performer so adapters stay thin.
 * Nothing here knows about any engine; it only interprets the port's region/falloff/direction semantics.
 */
import type { Region } from './port.ts';
import { cross, dist, dot, norm, sub, type Vec3 } from '../util/vec.ts';

/** Distance-from-centre test including the cone constraint. Returns -1 when outside. */
export function regionDistance(r: Region, p: Vec3, padding = 0): number {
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

/**
 * Combined unit direction at point p for a [radial, forward, vortex] mix plus an optional
 * world-space bias (Delivery.bias); falls back to radial when the mix is zero.
 */
export function directionAt(r: Region, p: Vec3, mix: readonly [number, number, number], normal: Vec3, bias?: Vec3): Vec3 {
  const fwd = norm(r.forward);
  const radial = norm(sub(p, r.center), fwd);
  const vortex = norm(cross(normal, radial), fwd);
  const b = bias ?? [0, 0, 0];
  const v: Vec3 = [
    mix[0] * radial[0] + mix[1] * fwd[0] + mix[2] * vortex[0] + b[0],
    mix[0] * radial[1] + mix[1] * fwd[1] + mix[2] * vortex[1] + b[1],
    mix[0] * radial[2] + mix[1] * fwd[2] + mix[2] * vortex[2] + b[2],
  ];
  return norm(v, radial);
}

/** Canonical (3D) region volume in m^3, used for modifier costs so cost never depends on the world. */
export function regionVolume(radius: number, coneCos: number): number {
  return ((4 / 3) * Math.PI * radius ** 3 * (1 - coneCos)) / 2;
}

/**
 * Distribute a total over weighted targets. Returns per-target shares that sum to `total`
 * (or an empty array when there is nothing to receive it).
 */
export function distribute(total: number, weights: readonly number[]): number[] {
  const s = weights.reduce((a, b) => a + b, 0);
  if (!(s > 0)) return [];
  return weights.map((w) => (total * w) / s);
}
