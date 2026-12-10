/**
 * (f) A voxel sandbox: a 3D grid of 1 m blocks (stone, dirt, wood, water) with a few wandering
 * mobs. Unlike every other world it is grounded in the `demo.voxel` lexicon, not the physical
 * root: physical magic reaches it only through the physical -> voxel bridge.
 * - blocks have hardness; breakage removes them (wood burns away once hot enough);
 * - water flows down and sideways one cell per step;
 * - mobs have health, are pushed by force, and fall under (liftable) gravity.
 * z is up.
 */
import type { Vec3 } from '../../kits/vec.ts';

export const AIR = 0;
export const STONE = 1;
export const DIRT = 2;
export const WOOD = 3;
export const WATER = 4;
/** Breakage (J) a block absorbs before it breaks. Water and air do not break. */
export const HARDNESS: Record<number, number> = { [STONE]: 3000, [DIRT]: 800, [WOOD]: 1200 };
/** Heat (J) that sets a wood block burning away. */
export const WOOD_IGNITES = 2000;

export interface Mob {
  id: number;
  pos: [number, number, number];
  vel: [number, number, number];
  hp: number;
  mass: number;
  lift: number;
}

export class VoxelWorld {
  readonly nx: number;
  readonly ny: number;
  readonly nz: number;
  readonly cells: Uint8Array;
  readonly damage: Float64Array;
  readonly heat: Float64Array;
  readonly mobs: Mob[] = [];
  readonly g = 9.81;
  broken = 0;
  burned = 0;
  private nextId = 1;

  constructor(nx: number, ny: number, nz: number) {
    this.nx = nx;
    this.ny = ny;
    this.nz = nz;
    this.cells = new Uint8Array(nx * ny * nz);
    this.damage = new Float64Array(nx * ny * nz);
    this.heat = new Float64Array(nx * ny * nz);
  }

  idx(x: number, y: number, z: number): number {
    return x + this.nx * (y + this.ny * z);
  }
  inside(x: number, y: number, z: number): boolean {
    return x >= 0 && y >= 0 && z >= 0 && x < this.nx && y < this.ny && z < this.nz;
  }
  at(x: number, y: number, z: number): number {
    return this.inside(x, y, z) ? this.cells[this.idx(x, y, z)]! : STONE;
  }
  solidAt(p: Vec3): boolean {
    const c = this.at(Math.floor(p[0]), Math.floor(p[1]), Math.floor(p[2]));
    return c !== AIR && c !== WATER;
  }

  fill(x0: number, y0: number, z0: number, x1: number, y1: number, z1: number, m: number): void {
    for (let z = z0; z <= z1; z++) for (let y = y0; y <= y1; y++) for (let x = x0; x <= x1; x++) if (this.inside(x, y, z)) this.cells[this.idx(x, y, z)] = m;
  }

  addMob(pos: Vec3, hp = 200, mass = 60): Mob {
    const m: Mob = { id: this.nextId++, pos: [pos[0], pos[1], pos[2]], vel: [0, 0, 0], hp, mass, lift: 0 };
    this.mobs.push(m);
    return m;
  }
  alive(): Mob[] {
    return this.mobs.filter((m) => m.hp > 0);
  }

  /** Breakage on a block; returns what it absorbed. */
  breakBlock(i: number, joules: number): number {
    const c = this.cells[i]!;
    const hard = HARDNESS[c];
    if (hard === undefined || !(joules > 0)) return 0;
    const used = Math.min(joules, hard - this.damage[i]!);
    this.damage[i]! += used;
    if (this.damage[i]! >= hard - 1e-9) {
      this.cells[i] = AIR;
      this.damage[i] = 0;
      this.broken++;
    }
    return used;
  }

  heatBlock(i: number, joules: number): number {
    if (this.cells[i] === AIR) return 0;
    this.heat[i]! += joules;
    if (this.cells[i] === WOOD && this.heat[i]! >= WOOD_IGNITES) {
      this.cells[i] = AIR;
      this.burned++;
    }
    if (this.cells[i] === WATER && this.heat[i]! >= 5000) this.cells[i] = AIR; // boils away
    return joules;
  }

  /** Cool a block down to a floor of -2000 J (negative thermal / frost). */
  coolBlock(i: number, joules: number): number {
    if (this.cells[i] === AIR || !(joules > 0)) return 0;
    const used = Math.min(joules, Math.max(0, this.heat[i]! + 2000));
    this.heat[i]! -= used;
    return used;
  }

  step(dt: number): void {
    if (!(dt > 0)) return;
    // Water: down if it can, else to a random-free (deterministic) side cell.
    for (let z = 1; z < this.nz; z++)
      for (let y = 0; y < this.ny; y++)
        for (let x = 0; x < this.nx; x++) {
          const i = this.idx(x, y, z);
          if (this.cells[i] !== WATER) continue;
          const below = this.idx(x, y, z - 1);
          if (this.cells[below] === AIR) {
            this.cells[below] = WATER;
            this.cells[i] = AIR;
            continue;
          }
          for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
            if (!this.inside(x + dx, y + dy, z)) continue;
            const j = this.idx(x + dx, y + dy, z);
            if (this.cells[j] === AIR && this.cells[this.idx(x + dx, y + dy, z - 1)] !== AIR) {
              this.cells[j] = WATER;
              this.cells[i] = AIR;
              break;
            }
          }
        }
    for (const m of this.alive()) {
      m.vel[2] -= this.g * (1 + m.lift) * dt;
      for (let k = 0; k < 3; k++) {
        const next = [...m.pos] as [number, number, number];
        next[k]! += m.vel[k]! * dt;
        if (this.solidAt(next)) m.vel[k] = k === 2 ? 0 : -m.vel[k]! * 0.3;
        else m.pos[k] = next[k]!;
      }
      m.vel[0] *= 0.9;
      m.vel[1] *= 0.9;
    }
  }
}
