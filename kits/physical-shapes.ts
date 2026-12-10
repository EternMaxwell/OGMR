/**
 * Geometry of `ogmr.physical` shaped scopes (`line`, `wall`, `shell`), for spatial adapters.
 */
import { clamp } from '../src/util/math.ts';
import { dot, len, norm, scale, sub, type Vec3 } from './vec.ts';
import { regionDistance, SPATIAL_SCOPES, type SpatialRegion } from './spatial.ts';

export const SHAPES = { line: SPATIAL_SCOPES.line, wall: SPATIAL_SCOPES.wall, shell: SPATIAL_SCOPES.shell } as const;

/** Distance test inside a SpatialRegion, applying `line`, `wall` or `shell` shape constraints when present. */
export function shapeDistance(r: SpatialRegion, p: Vec3, padding = 0): number {
  if (r.shape?.concept === SHAPES.shell) {
    const halfW = (r.shape.args.width ?? 1) / 2;
    const d = regionDistance(r, p, padding + halfW);
    if (d < 0) return -1;
    const radial = Math.abs(d - r.radius);
    return radial <= halfW + padding ? radial : -1;
  }
  const d = regionDistance(r, p, padding);
  if (d < 0 || !r.shape) return d;
  const a = r.shape.args;
  const f = norm(r.forward, [1, 0, 0]);
  const off = sub(p, r.center);
  switch (r.shape.concept) {
    case SHAPES.line: {
      const t = clamp(dot(off, f), 0, r.radius);
      return len(sub(off, scale(f, t))) <= (a.width ?? 0.5) / 2 + padding ? d : -1;
    }
    case SHAPES.wall:
      return Math.abs(dot(off, f)) <= (a.thickness ?? 0.5) / 2 + padding ? d : -1;
    default:
      return d;
  }
}
