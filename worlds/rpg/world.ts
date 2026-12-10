/**
 * (a) Discrete entity / stat / tag RPG scene on a tile grid (top-down 2D).
 * Statuses are realised from the lexicon's declared predicates ("discreteness lives in the world").
 */
import type { Lexicon } from '../../src/format/types.ts';

export interface StatusRule {
  name: string;
  field: StatField;
  threshold: number;
  above: boolean;
}

export const TILE = 1.5; // metres per tile

export interface Entity {
  id: number;
  name: string;
  /** Position and knock-back velocity in tiles, tiles/s. */
  x: number;
  y: number;
  vx: number;
  vy: number;
  /** Walking velocity (tiles/s) from the last step: the creature's own motion, apart from knock-back. */
  walkX: number;
  walkY: number;
  radius: number;
  mass: number;
  hp: number;
  maxHp: number;
  /** Allegiance: the caster and allies are team 1, goblins team 2. */
  team: number;
  /** Water soaked up, kg (standing in a puddle, or liquid delivered). Dries slowly. */
  wet: number;
  burn: number;
  frost: number;
  fear: number;
  haste: Map<number, number>;
  statuses: Set<string>;
  goal: { x: number; y: number } | null;
}

export type StatField = 'burn' | 'frost' | 'fear';

export class RpgWorld {
  readonly w: number;
  readonly h: number;
  readonly walls = new Map<string, number>();
  /** Puddle tiles. */
  readonly water = new Set<string>();
  readonly entities: Entity[] = [];
  readonly predicates: StatusRule[];
  t = 0;
  private nextId = 1;

  constructor(w: number, h: number, lexicon: Lexicon) {
    this.w = w;
    this.h = h;
    // Realise status thresholds from lexicon signal metadata (falling back to RPG defaults).
    const rules: StatusRule[] = [];
    for (const c of lexicon.concepts) {
      if (c.kind !== 'signal') continue;
      if (c.name !== 'burn' && c.name !== 'frost' && c.name !== 'fear') continue;
      const st = c.meta?.status as { name?: unknown; threshold?: unknown; above?: unknown } | undefined;
      if (st && typeof st.name === 'string' && typeof st.threshold === 'number') {
        rules.push({ name: st.name, field: c.name, threshold: st.threshold, above: st.above !== false });
      }
    }
    this.predicates = rules.length
      ? rules
      : [
          { name: 'burning', field: 'burn', threshold: 5, above: true },
          { name: 'frozen', field: 'frost', threshold: 20, above: true },
          { name: 'afraid', field: 'fear', threshold: 0.5, above: true },
        ];
  }

  addEntity(name: string, x: number, y: number, hp = 100, goal: { x: number; y: number } | null = null): Entity {
    const e: Entity = { id: this.nextId++, name, x, y, vx: 0, vy: 0, walkX: 0, walkY: 0, radius: 0.4, mass: 80, hp, maxHp: hp, team: name === 'goblin' ? 2 : 1, wet: 0, burn: 0, frost: 0, fear: 0, haste: new Map(), statuses: new Set(), goal };
    this.entities.push(e);
    return e;
  }

  addWall(x: number, y: number, hp = 200): void {
    this.walls.set(`${x},${y}`, hp);
  }

  addWater(x: number, y: number): void {
    this.water.add(`${x},${y}`);
  }

  isWater(x: number, y: number): boolean {
    return this.water.has(`${Math.floor(x)},${Math.floor(y)}`);
  }

  isWall(x: number, y: number): boolean {
    if (x < 0 || y < 0 || x >= this.w || y >= this.h) return true;
    return (this.walls.get(`${Math.floor(x)},${Math.floor(y)}`) ?? 0) > 0;
  }

  alive(): Entity[] {
    return this.entities.filter((e) => e.hp > 0);
  }

  speedFactor(e: Entity): number {
    let f = 1;
    for (const v of e.haste.values()) f *= v;
    return e.statuses.has('frozen') ? f * 0.25 : f;
  }

  step(dt: number): void {
    for (const e of this.alive()) {
      e.hp = Math.max(0, e.hp - e.burn * 0.5 * dt);
      e.burn *= Math.exp(-0.3 * dt);
      e.frost *= Math.exp(-0.2 * dt);
      e.fear *= Math.exp(-0.5 * dt);
      e.wet = this.isWater(e.x, e.y) ? Math.min(10, e.wet + 5 * dt) : e.wet * Math.exp(-0.05 * dt);
      for (const p of this.predicates) {
        const v = e[p.field];
        if (p.above ? v > p.threshold : v < p.threshold) e.statuses.add(p.name);
        else e.statuses.delete(p.name);
      }
      let wx = 0;
      let wy = 0;
      if (e.goal) {
        const dx = e.goal.x - e.x;
        const dy = e.goal.y - e.y;
        const d = Math.hypot(dx, dy);
        const dirSign = e.statuses.has('afraid') ? -1 : 1;
        if (d > 0.1) {
          wx = (dirSign * dx * 1.2) / d;
          wy = (dirSign * dy * 1.2) / d;
        }
      }
      const f = this.speedFactor(e);
      const nx = e.x + (e.vx + wx * f) * dt;
      const ny = e.y + (e.vy + wy * f) * dt;
      e.walkX = wx * f;
      e.walkY = wy * f;
      if (!this.isWall(nx, e.y)) e.x = nx;
      else (e.vx = 0), (e.walkX = 0);
      if (!this.isWall(e.x, ny)) e.y = ny;
      else (e.vy = 0), (e.walkY = 0);
      const damp = Math.exp(-4 * dt);
      e.vx *= damp;
      e.vy *= damp;
    }
    this.t += dt;
  }
}
