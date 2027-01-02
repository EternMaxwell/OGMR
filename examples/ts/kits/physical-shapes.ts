/**
 * Spatial Shape Containment, Bounding, Tessellation & Grid Sampling (`kits/physical-shapes.ts`).
 *
 * Operates directly on typed `SpatialLocusData` and its embedded `SpatialShape` (`point`,
 * `polygon`, `cone`, `wall`, `ring`) in both 2D and 3D with zero legacy v0.x scope dependencies.
 */
import { clamp } from './util.ts';
import { add, addScaled, dot, len, rejectFrom, scale, sub, type Vec3 } from './vec.ts';
import { locusEffectiveRadius, type SpatialLocusData } from './locus.ts';
import { makeSpatialFrame } from './spatial.ts';

export interface SpatialContainment {
  inside: boolean;
  /** Smooth falloff weight in `[0, 1]`: 1 at core/center, 0 outside or at boundary. */
  falloff: number;
  /** Euclidean distance from `loc.pos` (in-plane for `dims === 2`, 3D for `dims === 3`). */
  dist: number;
}

export interface SpatialBounds {
  min: Vec3;
  max: Vec3;
  /** Bounding sphere radius around `loc.pos`. */
  radius: number;
}

const EPS = 1e-9;
const AXES: readonly Vec3[] = [
  [1, 0, 0],
  [0, 1, 0],
  [0, 0, 1],
];

/**
 * Exact point containment test against all 5 `SpatialShape` variants in 2D or 3D:
 * - `point`: `dist <= 0.9 + (padRadius ?? 0)`.
 * - `polygon`: if `Math.floor(sides) < 3 || Math.floor(sides) >= 16`, disk (2D) / sphere (3D) of
 *   `radius`; otherwise exact regular N-gon in the plane orthogonal to `loc.normal` (with 3D slab
 *   thickness `radius` along `loc.normal`).
 * - `cone`: `dist <= range` and angle from `loc.forward` <= `angle * 0.5`.
 * - `wall`: box centered at `loc.pos` spanning `width` perpendicular to `loc.forward` (and
 *   `loc.normal`), `thickness` along `loc.forward`, and `width` along `loc.normal` in 3D.
 * - `ring`: `innerRadius <= dist <= outerRadius`.
 *
 * When `padRadius` is supplied for non-point shapes, it pads the shape boundary (e.g. body radius).
 */
export function pointInSpatialLocus(
  p: Vec3,
  loc: SpatialLocusData,
  dims: 2 | 3,
  padRadius?: number,
): SpatialContainment {
  const { forward: f, side, normal: n } = makeSpatialFrame(loc.forward, loc.normal, dims);
  const off = sub(p, loc.pos);
  const u = dot(off, f);
  const v = dot(off, side);
  const w = dot(off, n);
  const r2d = Math.hypot(u, v);
  const d = dims === 2 ? r2d : Math.hypot(u, v, w);

  const shape = loc.shape;
  const pad = padRadius !== undefined && Number.isFinite(padRadius) ? Math.max(0, padRadius) : 0;

  if (!shape || shape.kind === 'point') {
    const r = 0.9 + pad;
    const inside = d <= r + EPS;
    const falloff = inside ? (r > EPS ? clamp(1 - d / r, 0, 1) : 1) : 0;
    return { inside, falloff, dist: d };
  }

  switch (shape.kind) {
    case 'polygon': {
      const sides = Math.floor(shape.sides);
      const R = Math.max(0, shape.radius);
      if (sides < 3 || sides >= 16) {
        const re = R + pad;
        const inside = d <= re + EPS;
        const falloff = inside ? (re > EPS ? clamp(1 - d / re, 0, 1) : 1) : 0;
        return { inside, falloff, dist: d };
      }

      const halfSlab = R * 0.5 + pad;
      if (dims === 3 && Math.abs(w) > halfSlab + EPS) {
        return { inside: false, falloff: 0, dist: d };
      }
      if (r2d > R + pad + EPS) {
        return { inside: false, falloff: 0, dist: d };
      }

      const sector = (2 * Math.PI) / sides;
      const halfSector = Math.PI / sides;
      const apothem = R * Math.cos(halfSector);
      const effApothem = apothem + pad;
      let edgeProj = 0;
      if (r2d > EPS) {
        const alpha = Math.atan2(v, u);
        const rel = ((alpha % sector) + sector) % sector;
        const delta = rel - halfSector;
        edgeProj = r2d * Math.cos(delta);
      }

      if (edgeProj > effApothem + EPS) {
        return { inside: false, falloff: 0, dist: d };
      }

      const rho2d = effApothem > EPS ? edgeProj / effApothem : 0;
      const rhoZ = dims === 3 && halfSlab > EPS ? Math.abs(w) / halfSlab : 0;
      const falloff = clamp(1 - Math.max(rho2d, rhoZ), 0, 1);
      return { inside: true, falloff, dist: d };
    }

    case 'cone': {
      const R = Math.max(0, shape.range) + pad;
      if (d > R + EPS) {
        return { inside: false, falloff: 0, dist: d };
      }
      const halfAngle = clamp(shape.angle * 0.5, 0, Math.PI);
      if (d > EPS) {
        const cosTheta = clamp(u / d, -1, 1);
        const theta = Math.acos(cosTheta);
        const angularPad = pad > 0 ? Math.asin(clamp(pad / d, 0, 1)) : 0;
        if (theta > halfAngle + angularPad + EPS) {
          return { inside: false, falloff: 0, dist: d };
        }
      }
      const falloff = R > EPS ? clamp(1 - d / R, 0, 1) : 1;
      return { inside: true, falloff, dist: d };
    }

    case 'wall': {
      const halfT = Math.max(0, shape.thickness) * 0.5 + pad;
      const halfW = Math.max(0, shape.width) * 0.5 + pad;
      const halfH = halfW;
      if (
        Math.abs(u) > halfT + EPS ||
        Math.abs(v) > halfW + EPS ||
        (dims === 3 && Math.abs(w) > halfH + EPS)
      ) {
        return { inside: false, falloff: 0, dist: d };
      }
      const ru = halfT > EPS ? Math.abs(u) / halfT : 0;
      const rv = halfW > EPS ? Math.abs(v) / halfW : 0;
      const rw = dims === 3 && halfH > EPS ? Math.abs(w) / halfH : 0;
      const falloff = clamp(1 - Math.max(ru, rv, rw), 0, 1);
      return { inside: true, falloff, dist: d };
    }

    case 'ring': {
      const rIn = Math.max(0, shape.innerRadius);
      const rOut = Math.max(0, shape.outerRadius);
      if (rIn > rOut + EPS) {
        return { inside: false, falloff: 0, dist: d };
      }
      const minR = Math.max(0, rIn - pad);
      const maxR = rOut + pad;
      if (d < minR - EPS || d > maxR + EPS) {
        return { inside: false, falloff: 0, dist: d };
      }
      let falloff = 1;
      if (minR <= EPS) {
        falloff = maxR > EPS ? clamp(1 - d / maxR, 0, 1) : 1;
      } else {
        const midR = (minR + maxR) * 0.5;
        const halfBand = (maxR - minR) * 0.5;
        falloff = halfBand > EPS ? clamp(1 - Math.abs(d - midR) / halfBand, 0, 1) : 1;
      }
      return { inside: true, falloff, dist: d };
    }
  }
}

/**
 * Generate ordered boundary vertices in the locus plane orthogonal to `loc.normal` for rendering
 * polygon zones (and clean outlines for disks, walls, cones, and rings).
 */
export function polygonVertices(loc: SpatialLocusData, dims: 2 | 3 = 2): Vec3[] {
  const { forward: f, side } = makeSpatialFrame(loc.forward, loc.normal, dims);
  const shape = loc.shape;

  if (!shape || shape.kind === 'point') {
    return [[loc.pos[0], loc.pos[1], loc.pos[2]]];
  }

  switch (shape.kind) {
    case 'polygon': {
      const rawSides = Math.floor(shape.sides);
      const count = rawSides >= 3 && rawSides < 16 ? rawSides : rawSides >= 16 ? Math.min(48, rawSides) : 24;
      const R = Math.max(0, shape.radius);
      const verts: Vec3[] = [];
      for (let k = 0; k < count; k++) {
        const theta = (2 * Math.PI * k) / count;
        const pt = add(loc.pos, add(scale(f, R * Math.cos(theta)), scale(side, R * Math.sin(theta))));
        verts.push(pt);
      }
      return verts;
    }

    case 'wall': {
      const ht = Math.max(0, shape.thickness) * 0.5;
      const hw = Math.max(0, shape.width) * 0.5;
      return [
        add(loc.pos, add(scale(f, -ht), scale(side, -hw))),
        add(loc.pos, add(scale(f, ht), scale(side, -hw))),
        add(loc.pos, add(scale(f, ht), scale(side, hw))),
        add(loc.pos, add(scale(f, -ht), scale(side, hw))),
      ];
    }

    case 'cone': {
      const R = Math.max(0, shape.range);
      const halfAngle = clamp(shape.angle * 0.5, 0, Math.PI);
      const segs = Math.max(6, Math.ceil((halfAngle * 2) / (Math.PI / 8)));
      const verts: Vec3[] = [[loc.pos[0], loc.pos[1], loc.pos[2]]];
      for (let i = 0; i <= segs; i++) {
        const theta = -halfAngle + (2 * halfAngle * i) / segs;
        const pt = add(loc.pos, add(scale(f, R * Math.cos(theta)), scale(side, R * Math.sin(theta))));
        verts.push(pt);
      }
      return verts;
    }

    case 'ring': {
      const rIn = Math.max(0, shape.innerRadius);
      const rOut = Math.max(0, shape.outerRadius);
      if (rIn > rOut + EPS) return [];
      if (rOut <= EPS) return [[loc.pos[0], loc.pos[1], loc.pos[2]]];
      const count = 24;
      const verts: Vec3[] = [];
      for (let k = 0; k < count; k++) {
        const theta = (2 * Math.PI * k) / count;
        verts.push(add(loc.pos, add(scale(f, rOut * Math.cos(theta)), scale(side, rOut * Math.sin(theta)))));
      }
      return verts;
    }
  }
}

/**
 * Generate explicit outer (CCW) and inner (CW) perimeter loops for a `ring` locus in the locus's
 * 2D or 3D tangent plane `(forward, side)` for hollow even-odd fills and 3D ring rendering.
 */
export function ringLoops(
  loc: SpatialLocusData,
  dims: 2 | 3 = 2,
  segments = 24,
): { outer: Vec3[]; inner: Vec3[] } {
  const shape = loc.shape;
  if (!shape || shape.kind !== 'ring') {
    return { outer: polygonVertices(loc, dims), inner: [] };
  }
  const rIn = Math.max(0, shape.innerRadius);
  const rOut = Math.max(0, shape.outerRadius);
  if (rIn > rOut + EPS || rOut <= EPS) {
    return { outer: [], inner: [] };
  }
  const { forward: f, side } = makeSpatialFrame(loc.forward, loc.normal, dims);
  const count = Math.max(8, Math.floor(Number.isFinite(segments) ? segments : 24));
  const outer: Vec3[] = [];
  for (let k = 0; k < count; k++) {
    const theta = (2 * Math.PI * k) / count;
    outer.push(add(loc.pos, add(scale(f, rOut * Math.cos(theta)), scale(side, rOut * Math.sin(theta)))));
  }
  const inner: Vec3[] = [];
  if (rIn > EPS && rIn < rOut - EPS) {
    for (let k = count - 1; k >= 0; k--) {
      const theta = (2 * Math.PI * k) / count;
      inner.push(add(loc.pos, add(scale(f, rIn * Math.cos(theta)), scale(side, rIn * Math.sin(theta)))));
    }
  }
  return { outer, inner };
}

function diskHalfExtents(radius: number, normal: Vec3, dims: 2 | 3): Vec3 {
  if (dims === 3) return [radius, radius, radius];
  return [
    radius * Math.sqrt(Math.max(0, 1 - normal[0] * normal[0])),
    radius * Math.sqrt(Math.max(0, 1 - normal[1] * normal[1])),
    radius * Math.sqrt(Math.max(0, 1 - normal[2] * normal[2])),
  ];
}

/**
 * Compute tight world-space axis-aligned bounding box `{ min, max }` and bounding radius for
 * any `SpatialLocusData`. Defaults to `dims = 3` when `dims` is omitted.
 */
export function spatialLocusBounds(loc: SpatialLocusData, dims: 2 | 3 = 3): SpatialBounds {
  const { forward: f, side, normal: n } = makeSpatialFrame(loc.forward, loc.normal, dims);
  const p = loc.pos;
  const shape = loc.shape;

  if (!shape || shape.kind === 'point') {
    const r = locusEffectiveRadius(loc);
    const h = diskHalfExtents(r, n, dims);
    return {
      min: [p[0] - h[0], p[1] - h[1], p[2] - h[2]],
      max: [p[0] + h[0], p[1] + h[1], p[2] + h[2]],
      radius: r,
    };
  }

  switch (shape.kind) {
    case 'polygon': {
      const sides = Math.floor(shape.sides);
      const R = Math.max(0, shape.radius);
      if (sides < 3 || sides >= 16) {
        const h = diskHalfExtents(R, n, dims);
        return {
          min: [p[0] - h[0], p[1] - h[1], p[2] - h[2]],
          max: [p[0] + h[0], p[1] + h[1], p[2] + h[2]],
          radius: R,
        };
      }

      const verts = polygonVertices(loc, dims);
      const halfSlab = dims === 3 ? R * 0.5 : 0;
      let minX = p[0];
      let minY = p[1];
      let minZ = p[2];
      let maxX = p[0];
      let maxY = p[1];
      let maxZ = p[2];
      const dz = [Math.abs(n[0]) * halfSlab, Math.abs(n[1]) * halfSlab, Math.abs(n[2]) * halfSlab] as const;
      for (const v of verts) {
        minX = Math.min(minX, v[0] - dz[0]);
        minY = Math.min(minY, v[1] - dz[1]);
        minZ = Math.min(minZ, v[2] - dz[2]);
        maxX = Math.max(maxX, v[0] + dz[0]);
        maxY = Math.max(maxY, v[1] + dz[1]);
        maxZ = Math.max(maxZ, v[2] + dz[2]);
      }
      return {
        min: [minX, minY, minZ],
        max: [maxX, maxY, maxZ],
        radius: dims === 3 ? Math.hypot(R, halfSlab) : R,
      };
    }

    case 'cone': {
      const R = Math.max(0, shape.range);
      const halfAngle = clamp(shape.angle * 0.5, 0, Math.PI);
      const minArr: [number, number, number] = [p[0], p[1], p[2]];
      const maxArr: [number, number, number] = [p[0], p[1], p[2]];

      for (let i = 0; i < 3; i++) {
        for (const sign of [-1, 1] as const) {
          const dir = sign === 1 ? AXES[i]! : scale(AXES[i]!, -1);
          const a = dims === 2 ? rejectFrom(dir, n) : dir;
          const aLen = len(a);
          let ext = 0;
          if (aLen > 1e-12) {
            const aUnit = scale(a, 1 / aLen);
            const phi = Math.acos(clamp(dot(f, aUnit), -1, 1));
            if (phi <= halfAngle) {
              ext = aLen * R;
            } else {
              const diff = phi - halfAngle;
              ext = diff < Math.PI * 0.5 ? aLen * R * Math.cos(diff) : 0;
            }
          }
          if (sign === -1) minArr[i] = p[i]! - ext;
          else maxArr[i] = p[i]! + ext;
        }
      }
      return { min: minArr, max: maxArr, radius: R };
    }

    case 'wall': {
      const hx = Math.max(0, shape.thickness) * 0.5;
      const hy = Math.max(0, shape.width) * 0.5;
      const hz = dims === 3 ? hy : 0;
      const halfX = Math.abs(f[0]) * hx + Math.abs(side[0]) * hy + Math.abs(n[0]) * hz;
      const halfY = Math.abs(f[1]) * hx + Math.abs(side[1]) * hy + Math.abs(n[1]) * hz;
      const halfZ = Math.abs(f[2]) * hx + Math.abs(side[2]) * hy + Math.abs(n[2]) * hz;
      return {
        min: [p[0] - halfX, p[1] - halfY, p[2] - halfZ],
        max: [p[0] + halfX, p[1] + halfY, p[2] + halfZ],
        radius: Math.hypot(hx, hy, hz),
      };
    }

    case 'ring': {
      const R = Math.max(0, shape.outerRadius);
      const h = diskHalfExtents(R, n, dims);
      return {
        min: [p[0] - h[0], p[1] - h[1], p[2] - h[2]],
        max: [p[0] + h[0], p[1] + h[1], p[2] + h[2]],
        radius: R,
      };
    }
  }
}

/**
 * Deterministic grid/cell point sampling inside any `SpatialShape` (`point`, `polygon`, `cone`,
 * `wall`, `ring`) in 2D or 3D. Every returned point is strictly contained in `loc` according to
 * `pointInSpatialLocus(pt, loc, dims)`.
 */
export function samplePointsInSpatialLocus(
  loc: SpatialLocusData,
  step: number,
  dims: 2 | 3,
  maxSamples = 2048,
): Vec3[] {
  const limit = Math.max(1, Math.floor(Number.isFinite(maxSamples) ? maxSamples : 2048));
  const h = Number.isFinite(step) && step > 1e-6 ? step : 1;
  const shape = loc.shape;

  if (!shape || shape.kind === 'point') {
    return [[loc.pos[0], loc.pos[1], loc.pos[2]]];
  }

  const { forward: f, side, normal: n } = makeSpatialFrame(loc.forward, loc.normal, dims);

  // Thin wall: sample directly in the wall's local (forward, side, normal) frame so rotated walls
  // narrower than `step` never develop gaps between world grid lines.
  if (shape.kind === 'wall' && shape.thickness < h) {
    const hw = Math.max(0, shape.width) * 0.5;
    const countV = Math.max(1, Math.floor((2 * hw) / h) + 1);
    const countW = dims === 3 ? countV : 1;
    const total = countV * countW;
    const stride = total > limit ? Math.ceil(dims === 3 ? Math.sqrt(total / limit) : total / limit) : 1;
    const sv = h * stride;
    const out: Vec3[] = [];
    const maxIv = Math.floor(hw / sv);
    const maxIw = dims === 3 ? maxIv : 0;
    for (let iw = -maxIw; iw <= maxIw; iw++) {
      for (let iv = -maxIv; iv <= maxIv; iv++) {
        if (out.length >= limit) return out;
        const pt = add(loc.pos, add(scale(side, iv * sv), scale(n, iw * sv)));
        if (pointInSpatialLocus(pt, loc, dims).inside) out.push(pt);
      }
    }
    return out.length > 0 ? out : [[loc.pos[0], loc.pos[1], loc.pos[2]]];
  }

  // Thin 2D ring: sample uniformly around the mid-radius circumference to avoid grid dropouts.
  if (shape.kind === 'ring' && dims === 2 && shape.outerRadius >= shape.innerRadius && shape.outerRadius - shape.innerRadius < h) {
    const midR = (shape.innerRadius + shape.outerRadius) * 0.5;
    const circ = 2 * Math.PI * midR;
    const count = Math.min(limit, Math.max(1, Math.round(circ / h)));
    const out: Vec3[] = [];
    for (let i = 0; i < count; i++) {
      const theta = (2 * Math.PI * i) / count;
      const pt = add(loc.pos, add(scale(f, midR * Math.cos(theta)), scale(side, midR * Math.sin(theta))));
      if (pointInSpatialLocus(pt, loc, 2).inside) out.push(pt);
    }
    return out;
  }

  const bounds = spatialLocusBounds(loc, dims);
  const out: Vec3[] = [];

  if (dims === 3) {
    const spanX = Math.max(0, bounds.max[0] - bounds.min[0]);
    const spanY = Math.max(0, bounds.max[1] - bounds.min[1]);
    const spanZ = Math.max(0, bounds.max[2] - bounds.min[2]);
    const est = (spanX / h + 1) * (spanY / h + 1) * (spanZ / h + 1);
    const s = est > limit * 4 ? h * Math.ceil(Math.cbrt(est / (limit * 4))) : h;

    const ix0 = Math.floor(bounds.min[0] / s);
    const ix1 = Math.ceil(bounds.max[0] / s);
    const iy0 = Math.floor(bounds.min[1] / s);
    const iy1 = Math.ceil(bounds.max[1] / s);
    const iz0 = Math.floor(bounds.min[2] / s);
    const iz1 = Math.ceil(bounds.max[2] / s);

    for (let iz = iz0; iz <= iz1; iz++) {
      const z = iz * s;
      for (let iy = iy0; iy <= iy1; iy++) {
        const y = iy * s;
        for (let ix = ix0; ix <= ix1; ix++) {
          if (out.length >= limit) return out;
          const pt: Vec3 = [ix * s, y, z];
          if (pointInSpatialLocus(pt, loc, 3).inside) out.push(pt);
        }
      }
    }
  } else {
    // 2D plane sampling: use world-aligned grid when normal aligns with a cardinal axis.
    const axisZ = Math.abs(n[2]) > 0.999;
    const axisY = Math.abs(n[1]) > 0.999;
    const axisX = Math.abs(n[0]) > 0.999;

    if (axisZ || axisY || axisX) {
      const a0 = axisX ? 1 : 0;
      const a1 = axisZ ? 1 : 2;
      const fixedAxis = axisZ ? 2 : axisY ? 1 : 0;
      const fixedVal = loc.pos[fixedAxis]!;

      const span0 = Math.max(0, bounds.max[a0]! - bounds.min[a0]!);
      const span1 = Math.max(0, bounds.max[a1]! - bounds.min[a1]!);
      const est = (span0 / h + 1) * (span1 / h + 1);
      const s = est > limit * 4 ? h * Math.ceil(Math.sqrt(est / (limit * 4))) : h;

      const i0Start = Math.floor(bounds.min[a0]! / s);
      const i0End = Math.ceil(bounds.max[a0]! / s);
      const i1Start = Math.floor(bounds.min[a1]! / s);
      const i1End = Math.ceil(bounds.max[a1]! / s);

      for (let i1 = i1Start; i1 <= i1End; i1++) {
        const c1 = i1 * s;
        for (let i0 = i0Start; i0 <= i0End; i0++) {
          if (out.length >= limit) return out;
          const coords: [number, number, number] = [0, 0, 0];
          coords[a0] = i0 * s;
          coords[a1] = c1;
          coords[fixedAxis] = fixedVal;
          if (pointInSpatialLocus(coords, loc, 2).inside) out.push(coords);
        }
      }
    } else {
      // Arbitrary tilted 2D plane in 3D space: sample along local (forward, side) lattice.
      const rad = bounds.radius;
      const est = ((2 * rad) / h + 1) ** 2;
      const s = est > limit * 4 ? h * Math.ceil(Math.sqrt(est / (limit * 4))) : h;
      const maxI = Math.ceil(rad / s);
      for (let iv = -maxI; iv <= maxI; iv++) {
        for (let iu = -maxI; iu <= maxI; iu++) {
          if (out.length >= limit) return out;
          const pt = add(loc.pos, add(scale(f, iu * s), scale(side, iv * s)));
          if (pointInSpatialLocus(pt, loc, 2).inside) out.push(pt);
        }
      }
    }
  }

  if (out.length === 0) {
    if (pointInSpatialLocus(loc.pos, loc, dims).inside) {
      out.push([loc.pos[0], loc.pos[1], loc.pos[2]]);
    } else if (shape.kind === 'ring' && shape.outerRadius >= shape.innerRadius) {
      const midR = (shape.innerRadius + shape.outerRadius) * 0.5;
      const pt = addScaled(loc.pos, f, midR);
      if (pointInSpatialLocus(pt, loc, dims).inside) out.push(pt);
    }
  }
  return out;
}
