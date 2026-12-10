/**
 * (c) Falling-sand cellular world (side view) with a continuous heat field, phase changes,
 * crumbling stone, ballistic particles and a spatially varying gravity field.
 */
import { Rng } from '../../src/util/prng.ts';

export const CELL = 0.25; // metres per cell
export const AIR = 0;
export const SAND = 1;
export const WATER = 2;
export const STONE = 3;
export const STEAM = 4;
/** Heat capacity per cell, J/K, and mass per cell, kg (for air, sand, water, stone, steam). */
export const CAPACITY = [19, 21000, 65000, 33000, 10] as const;
export const MASS = [0.02, 25, 15.6, 40.6, 0.01] as const;
const STONE_INTEGRITY = 400; // J of binding energy per stone cell

export interface Particle {
  x: number;
  y: number;
  vx: number;
  vy: number;
  mat: number;
  temp: number;
}

export interface Zone {
  id: number;
  x: number;
  y: number;
  r: number;
  value: number;
}

export class SandWorld {
  readonly w: number;
  readonly h: number;
  readonly mat: Uint8Array;
  readonly temp: Float64Array;
  readonly integ: Float64Array;
  readonly particles: Particle[] = [];
  readonly zones: Zone[] = [];
  readonly g = 9.81 / CELL; // cells/s^2
  t = 0;
  crumbled = 0;
  private readonly rng: Rng;

  constructor(w = 80, h = 48, seed = 7) {
    this.w = w;
    this.h = h;
    this.mat = new Uint8Array(w * h);
    this.temp = new Float64Array(w * h);
    this.integ = new Float64Array(w * h);
    this.rng = new Rng(seed);
  }

  idx(x: number, y: number): number {
    return y * this.w + x;
  }
  inside(x: number, y: number): boolean {
    return x >= 0 && y >= 0 && x < this.w && y < this.h;
  }
  get(x: number, y: number): number {
    return this.inside(x, y) ? this.mat[this.idx(x, y)]! : STONE;
  }
  set(x: number, y: number, m: number): void {
    if (!this.inside(x, y)) return;
    const i = this.idx(x, y);
    this.mat[i] = m;
    this.integ[i] = m === STONE ? STONE_INTEGRITY : 0;
  }
  fill(x0: number, y0: number, x1: number, y1: number, m: number): void {
    for (let y = y0; y <= y1; y++) for (let x = x0; x <= x1; x++) this.set(x, y, m);
  }
  count(m: number): number {
    let n = 0;
    for (const v of this.mat) if (v === m) n++;
    return n;
  }
  gravityFactor(x: number, y: number): number {
    let f = 1;
    for (const z of this.zones) if (Math.hypot(x - z.x, y - z.y) <= z.r) f += z.value;
    return f;
  }

  private swap(a: number, b: number): void {
    const m = this.mat[a]!;
    this.mat[a] = this.mat[b]!;
    this.mat[b] = m;
    const t = this.temp[a]!;
    this.temp[a] = this.temp[b]!;
    this.temp[b] = t;
    const g = this.integ[a]!;
    this.integ[a] = this.integ[b]!;
    this.integ[b] = g;
  }

  private tryMove(x: number, y: number, dy: number, into: (m: number) => boolean): boolean {
    const i = this.idx(x, y);
    const order = this.rng.next() < 0.5 ? [0, -1, 1] : [0, 1, -1];
    for (const dx of order) {
      const nx = x + dx;
      const ny = y + dy;
      if (this.inside(nx, ny) && into(this.mat[this.idx(nx, ny)]!)) {
        this.swap(i, this.idx(nx, ny));
        return true;
      }
    }
    return false;
  }

  step(dt: number): void {
    const { w, h } = this;
    // Heat: explicit diffusion (alpha*dt <= 0.2) plus slow loss to ambient.
    const a = Math.min(0.2, 4 * dt);
    const next = new Float64Array(this.temp);
    for (let y = 0; y < h; y++)
      for (let x = 0; x < w; x++) {
        const i = this.idx(x, y);
        let lap = 0;
        let n = 0;
        for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
          if (!this.inside(x + dx, y + dy)) continue;
          lap += this.temp[this.idx(x + dx, y + dy)]! - this.temp[i]!;
          n++;
        }
        next[i] = (this.temp[i]! + (a * lap) / Math.max(n, 1)) * Math.exp(-0.05 * dt);
      }
    this.temp.set(next);
    // Phase changes and heat damage.
    for (let i = 0; i < w * h; i++) {
      const m = this.mat[i]!;
      if (m === WATER && this.temp[i]! > 80) this.mat[i] = STEAM;
      else if (m === STEAM && this.temp[i]! < 60) this.mat[i] = WATER;
      else if (m === STONE) {
        if (this.temp[i]! > 600) this.integ[i]! -= (this.temp[i]! - 600) * 10 * dt;
        if (this.integ[i]! <= 0) {
          this.mat[i] = SAND;
          this.crumbled++;
        }
      }
    }
    // Cellular motion, bottom-up for falling matter.
    for (let y = 0; y < h; y++)
      for (let x = 0; x < w; x++) {
        const m = this.mat[this.idx(x, y)]!;
        const gf = this.gravityFactor(x, y);
        const dir = gf > 0.2 ? -1 : gf < -0.2 ? 1 : 0;
        if (m === SAND && dir) this.tryMove(x, y, dir, (o) => o === AIR || o === WATER || o === STEAM);
        else if (m === WATER && dir) {
          if (!this.tryMove(x, y, dir, (o) => o === AIR || o === STEAM)) this.tryMove(x, y, 0, (o) => o === AIR);
        }
      }
    for (let y = h - 1; y >= 0; y--)
      for (let x = 0; x < w; x++) if (this.mat[this.idx(x, y)] === STEAM && this.rng.next() < 0.5) this.tryMove(x, y, 1, (o) => o === AIR);
    // Ballistic particles re-deposit where they land.
    const keep: Particle[] = [];
    for (const p of this.particles) {
      p.vy -= this.g * this.gravityFactor(p.x, p.y) * dt;
      const nx = p.x + p.vx * dt;
      const ny = p.y + p.vy * dt;
      const cx = Math.floor(nx);
      const cy = Math.floor(ny);
      if (!this.inside(cx, cy)) continue; // left the world
      if (this.mat[this.idx(cx, cy)] !== AIR) {
        const px = Math.floor(p.x);
        const py = Math.floor(p.y);
        if (this.inside(px, py) && this.mat[this.idx(px, py)] === AIR) {
          this.set(px, py, p.mat);
          this.temp[this.idx(px, py)] = p.temp;
        }
        continue;
      }
      p.x = nx;
      p.y = ny;
      keep.push(p);
    }
    this.particles.length = 0;
    this.particles.push(...keep);
    this.t += dt;
  }
}
