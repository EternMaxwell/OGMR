/** (d) Minimal constrained 3D kinematic scene: point masses, gravity along -z, a ground plane. Nothing else. */
import type { Vec3 } from '../../src/util/vec.ts';

export interface Point {
  id: number;
  pos: [number, number, number];
  vel: [number, number, number];
  r: number;
  m: number;
}

export class KinematicWorld {
  readonly g = 9.81;
  readonly points: Point[] = [];
  t = 0;
  /** Gravity at a point, as a multiple of g. The adapter changes it to realise gravity modifiers. */
  gravityAt: (p: Point) => number = () => 1;
  private nextId = 1;

  add(pos: Vec3, m = 50, r = 0.3): Point {
    const p: Point = { id: this.nextId++, pos: [pos[0], pos[1], pos[2]], vel: [0, 0, 0], r, m };
    this.points.push(p);
    return p;
  }

  step(dt: number): void {
    for (const p of this.points) {
      p.vel[2] -= this.g * this.gravityAt(p) * dt;
      for (let k = 0; k < 3; k++) p.pos[k]! += p.vel[k]! * dt;
      if (p.pos[2] < p.r) {
        p.pos[2] = p.r;
        if (p.vel[2] < 0) p.vel[2] = -p.vel[2] * 0.3;
        p.vel[0] *= 0.95;
        p.vel[1] *= 0.95;
      }
    }
    this.t += dt;
  }
}
