/**
 * (b) 2D rigid-body scene (side view): circles with mass, restitution, integrity and temperature,
 * a ground plane, side walls, gravity, and breakable bodies that split into fragments.
 */
export interface Body {
  id: number;
  x: number;
  y: number;
  vx: number;
  vy: number;
  r: number;
  m: number;
  integrity: number;
  maxIntegrity: number;
  /** Temperature above ambient, K. */
  temp: number;
  fixed: boolean;
  alive: boolean;
}

export interface GravityZone {
  id: number;
  x: number;
  y: number;
  r: number;
  value: number;
}

export const SPECIFIC_HEAT = 500; // J/(kg K)

export class RigidWorld {
  readonly width: number;
  readonly g = 9.81;
  readonly bodies: Body[] = [];
  readonly zones: GravityZone[] = [];
  t = 0;
  broken = 0;
  private nextId = 1;

  constructor(width = 30) {
    this.width = width;
  }

  addBody(x: number, y: number, r: number, m: number, opts: { fixed?: boolean; integrity?: number } = {}): Body {
    const integrity = opts.integrity ?? m * 50;
    const b: Body = { id: this.nextId++, x, y, vx: 0, vy: 0, r, m, integrity, maxIntegrity: integrity, temp: 0, fixed: opts.fixed ?? false, alive: true };
    this.bodies.push(b);
    return b;
  }

  live(): Body[] {
    return this.bodies.filter((b) => b.alive);
  }

  gravityFactorAt(x: number, y: number): number {
    let f = 1;
    for (const z of this.zones) if (Math.hypot(x - z.x, y - z.y) <= z.r) f += z.value;
    return f;
  }

  step(dt: number): void {
    const sub = 4;
    const h = dt / sub;
    for (let s = 0; s < sub; s++) {
      const live = this.live();
      for (const b of live) {
        if (b.fixed) continue;
        b.vy -= this.g * this.gravityFactorAt(b.x, b.y) * h;
        b.x += b.vx * h;
        b.y += b.vy * h;
        if (b.y - b.r < 0) {
          b.y = b.r;
          if (b.vy < 0) b.vy = -b.vy * 0.3;
          b.vx *= 0.995; // rolling friction per substep
        }
        if (b.x - b.r < 0) {
          b.x = b.r;
          b.vx = Math.abs(b.vx) * 0.3;
        }
        if (b.x + b.r > this.width) {
          b.x = this.width - b.r;
          b.vx = -Math.abs(b.vx) * 0.3;
        }
      }
      for (let i = 0; i < live.length; i++)
        for (let j = i + 1; j < live.length; j++) this.collide(live[i]!, live[j]!);
    }
    for (const b of this.live()) {
      b.temp *= Math.exp(-0.1 * dt);
      if (b.temp > 400) b.integrity -= (b.temp - 400) * 2 * dt;
      if (b.integrity <= 0) this.shatter(b);
    }
    this.t += dt;
  }

  private collide(a: Body, b: Body): void {
    const dx = b.x - a.x;
    const dy = b.y - a.y;
    const d = Math.hypot(dx, dy);
    const overlap = a.r + b.r - d;
    if (overlap <= 0 || d < 1e-9) return;
    const nx = dx / d;
    const ny = dy / d;
    const ia = a.fixed ? 0 : 1 / a.m;
    const ib = b.fixed ? 0 : 1 / b.m;
    if (ia + ib === 0) return;
    const corr = overlap / (ia + ib);
    a.x -= nx * corr * ia;
    a.y -= ny * corr * ia;
    b.x += nx * corr * ib;
    b.y += ny * corr * ib;
    const vrel = (b.vx - a.vx) * nx + (b.vy - a.vy) * ny;
    if (vrel >= 0) return;
    const j = (-(1 + 0.2) * vrel) / (ia + ib);
    a.vx -= j * nx * ia;
    a.vy -= j * ny * ia;
    b.vx += j * nx * ib;
    b.vy += j * ny * ib;
  }

  private shatter(b: Body): void {
    b.alive = false;
    this.broken++;
    if (b.r < 0.12 || b.fixed) return;
    const r = (b.r / Math.sqrt(3)) * 0.95;
    for (let k = 0; k < 3; k++) {
      const a = (2 * Math.PI * k) / 3;
      const p = this.addBody(b.x + Math.cos(a) * r, b.y + Math.sin(a) * r, r, b.m / 3, { integrity: b.maxIntegrity / 3 });
      p.vx = b.vx + Math.cos(a) * 2;
      p.vy = b.vy + Math.sin(a) * 2;
      p.temp = b.temp;
    }
  }
}
