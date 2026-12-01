/**
 * Geometry of the `ogmr.physical` root shapes (line, wall, shell), for adapters. A companion of the
 * root lexicon, not part of the OGMR core: the format only says that a region may name a shape a
 * world lays out, and the Performer passes it on without interpreting it.
 */
import type { ConceptRef } from '../src/format/types.ts';
import { regionDistance } from '../src/performer/kit.ts';
import type { Region } from '../src/performer/port.ts';
import { clamp } from '../src/util/math.ts';
import { dot, len, norm, scale, sub, type Vec3 } from '../src/util/vec.ts';

const P = (n: string): ConceptRef => `ogmr.physical:${n}`;

export const SHAPES = { line: P('line'), wall: P('wall'), shell: P('shell') } as const;
/** The root shapes, for a world's `capabilities().shapes`. */
export const PHYSICAL_SHAPES: ConceptRef[] = Object.values(SHAPES);

/**
 * Like the kit's `regionDistance` (the distance from the region's centre, or -1 outside), but laying
 * out the root shapes inside the sphere/cone. A region with no shape, or a shape this helper does not
 * know, is the sphere/cone itself.
 */
export function shapeDistance(r: Region, p: Vec3, padding = 0): number {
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
    case SHAPES.shell:
      return Math.abs(len(off) - r.radius) <= (a.width ?? 1) / 2 + padding ? d : -1;
    default:
      return d;
  }
}
