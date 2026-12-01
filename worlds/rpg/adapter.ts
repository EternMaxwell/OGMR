/** Thin OGMR adapter for the RPG grid world. */
import { directionAt, distribute, falloffWeight } from '../../src/performer/kit.ts';
import type { Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, Hit, LocateQuery, ModifierApplication, Receipt, Region, SenseQuery, WorldCapabilities } from '../../src/performer/port.ts';
import { PhysicalCarriers } from '../../lexicons/physical-carriers.ts';
import { PHYSICAL_SHAPES, shapeDistance } from '../../lexicons/physical-shapes.ts';
import { norm, sub, type Vec3 } from '../../src/util/vec.ts';
import { clamp } from '../../src/util/math.ts';
import { TILE, type Entity, type RpgWorld } from './world.ts';

const F = (n: string): string => `demo.frostfire:${n}`;
const P = (n: string): string => `ogmr.physical:${n}`;
const J_PER_HP = 100;

export class RpgAdapter implements Adapter {
  readonly carriers: PhysicalCarriers;
  private readonly world: RpgWorld;
  private readonly mods = new Map<number, Entity[]>();
  private nextHandle = 1;
  constructor(world: RpgWorld) {
    this.world = world;
    // Carriers move with the root lexicon's kit (gravity, thrust, bounce, pierce, homing, ...).
    this.carriers = new PhysicalCarriers({ dims: 2, gravity: [0, 0, 0], probe: (a, b, r, src, ig) => this.probe(a, b, r, src, ig), locate: (q) => this.locate(q) });
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'rpg-grid', dims: 2, metersPerUnit: TILE, gravity: [0, 0, 0],
      groundings: [
        { concept: F('burn'), fidelity: 'native' }, { concept: F('frost'), fidelity: 'native' },
        { concept: F('vigor'), fidelity: 'native' }, { concept: F('fear'), fidelity: 'native' },
        { concept: P('kinetic'), fidelity: 'approx' }, { concept: P('cohesion'), fidelity: 'approx' },
        { concept: F('haste'), fidelity: 'native' }, { concept: P('creature'), fidelity: 'native' },
        { concept: P('liquid'), fidelity: 'approx' },
      ],
      senses: [P('kinetic'), F('burn'), F('vigor'), P('creature'), P('liquid')],
      carrierModifiers: this.carriers.concepts,
      shapes: PHYSICAL_SHAPES,
    };
  }

  private pos(e: Entity): Vec3 {
    return [e.x * TILE, e.y * TILE, 0];
  }

  private targets(r: Region, falloff: number): Array<{ e: Entity; w: number }> {
    return this.world.alive().flatMap((e) => {
      const d = shapeDistance(r, this.pos(e), e.radius * TILE);
      return d < 0 ? [] : [{ e, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) }];
    });
  }

deliver(d: Delivery): Receipt {    if (d.concept === P('creature')) return this.summon(d);    const ts = this.targets(d.region, d.falloff);
    const shares = distribute(d.amount, ts.map((t) => t.w));
    let absorbed = 0;
    const field = (c: string): 'burn' | 'frost' | 'fear' | 'hp' | null =>
      c === F('burn') ? 'burn' : c === F('frost') ? 'frost' : c === F('fear') ? 'fear' : c === F('vigor') ? 'hp' : null;
    const f = field(d.concept);
    ts.forEach(({ e }, i) => {
      const a = shares[i]!;
      if (f) {
        const [lo, hi] = f === 'hp' ? [0, e.maxHp] : f === 'fear' ? [0, 1] : [0, 100];
        const before = e[f];
        e[f] = clamp(before + a, lo, hi);
        absorbed += Math.abs(e[f] - before);
      } else if (d.concept === P('kinetic')) {
        const dv = Math.sqrt((2 * Math.abs(a)) / e.mass) / TILE;
        const dir = directionAt(d.region, this.pos(e), d.dir, d.normal, d.bias);
        e.vx += dir[0] * dv;
        e.vy += dir[1] * dv;
        absorbed += Math.abs(a);
      } else if (d.concept === P('liquid')) {
        // Liquid soaks whoever it reaches, up to 10 kg each.
        const before = e.wet;
        e.wet = clamp(e.wet + a, 0, 10);
        absorbed += Math.abs(e.wet - before);
      } else if (d.concept === P('cohesion')) {
        const before = e.hp;
        e.hp = clamp(e.hp + a / J_PER_HP, 0, e.maxHp);
        absorbed += Math.abs(e.hp - before) * J_PER_HP;
      }
    });
    if (d.concept === P('cohesion') && d.amount < 0) absorbed += this.damageWalls(d.region, -d.amount - absorbed);
    return { absorbed: Math.min(absorbed, Math.abs(d.amount)) };
  }


  /** Creatures: each whole creature delivered appears as an ally at the region centre. */
  private summon(d: Delivery): Receipt {
    const n = Math.floor(Math.abs(d.amount) + 1e-9);
    if (d.amount <= 0 || n < 1) return { absorbed: 0 };
    for (let k = 0; k < n; k++) this.world.addEntity('ally', d.region.center[0] / TILE + 0.3 * k, d.region.center[1] / TILE, 80);
    return { absorbed: n };
  }
  private damageWalls(r: Region, joules: number): number {
    if (!(joules > 0)) return 0;
    const hits: string[] = [];
    for (const [k, hp] of this.world.walls) {
      if (hp <= 0) continue;
      const [x, y] = k.split(',').map(Number) as [number, number];
      if (shapeDistance(r, [(x + 0.5) * TILE, (y + 0.5) * TILE, 0], TILE * 0.5) >= 0) hits.push(k);
    }
    if (!hits.length) return 0;
    const each = joules / hits.length / J_PER_HP;
    let used = 0;
    for (const k of hits) {
      const hp = this.world.walls.get(k)!;
      const dmg = Math.min(hp, each);
      this.world.walls.set(k, hp - dmg);
      used += dmg * J_PER_HP;
    }
    return used;
  }

  sense(q: SenseQuery): number {
    // A subject (the entity a carrier struck) is sensed alone, wherever the region is.
    const ts = q.subject !== undefined ? this.world.alive().filter((e) => e.id === q.subject).map((e) => ({ e, w: 1 })) : this.targets(q.region, 0);
    if (q.concept === P('creature')) return ts.length;
    // Kinetic energy of everything in the region: knock-back plus the creatures' own walking.
    if (q.concept === P('kinetic')) return ts.reduce((s, { e }) => s + 0.5 * e.mass * (Math.hypot(e.vx + e.walkX, e.vy + e.walkY) * TILE) ** 2, 0);
    if (q.concept === F('burn')) return ts.reduce((s, { e }) => s + e.burn, 0);
    if (q.concept === F('vigor')) return ts.reduce((s, { e }) => s + e.hp, 0);
    if (q.concept === P('liquid')) return ts.reduce((s, { e }) => s + e.wet, 0);
    return 0;
  }

  probe(from: Vec3, to: Vec3, radius: number, source?: unknown, ignore: readonly unknown[] = []): Hit | null {
    // The caster's own magic passes through the caster and the caster's allies (this world's allegiance).
    const team = this.world.alive().find((e) => e.id === source)?.team;
    const L = Math.hypot(to[0] - from[0], to[1] - from[1]);
    const steps = Math.max(1, Math.ceil(L / 0.1));
    const back = norm(sub(from, to));
    for (let i = 1; i <= steps; i++) {
      const t = i / steps;
      const p: Vec3 = [from[0] + (to[0] - from[0]) * t, from[1] + (to[1] - from[1]) * t, 0];
      if (this.world.isWall(p[0] / TILE, p[1] / TILE)) return { point: p, normal: this.wallNormal(p, back), t, kind: 'surface' };
      for (const e of this.world.alive())
        if (e.id !== source && e.team !== team && !ignore.includes(e.id) && Math.hypot(p[0] - e.x * TILE, p[1] - e.y * TILE) <= radius + e.radius * TILE)
          return { point: p, normal: back, t, kind: 'body', id: e.id };
    }
    return null;
  }

  /** Normal of the wall tile face that the point entered (so bouncing carriers reflect off the face). */
  private wallNormal(p: Vec3, back: Vec3): Vec3 {
    const fx = p[0] / TILE - Math.floor(p[0] / TILE);
    const fy = p[1] / TILE - Math.floor(p[1] / TILE);
    const dx = Math.min(fx, 1 - fx);
    const dy = Math.min(fy, 1 - fy);
    return dx < dy ? [fx < 0.5 ? -1 : 1, 0, 0] : dy < dx ? [0, fy < 0.5 ? -1 : 1, 0] : back;
  }

  /**
   * Nearest creature or burning entity in the region; with concept null, the caster. Allegiance is
   * this world's knowledge: a caster's magic never seeks the caster's own team.
   */
  locate(q: LocateQuery): Vec3 | null {
    const ignore = q.ignore ?? [];
    const self = this.world.alive().find((e) => e.id === q.source);
    if (q.concept === null) return self ? this.pos(self) : null;
    const want = q.concept === P('creature') ? (): boolean => true : q.concept === F('burn') ? (e: Entity): boolean => e.burn > 0 : null;
    if (!want) return null;
    let best: { d: number; p: Vec3 } | null = null;
    for (const e of this.world.alive()) {
      if (e.id === q.source || (self && e.team === self.team) || ignore.includes(e.id) || !want(e)) continue;
      const p = this.pos(e);
      const d = shapeDistance(q.region, p, e.radius * TILE);
      if (d >= 0 && (!best || d < best.d)) best = { d, p };
    }
    return best?.p ?? null;
  }

  applyModifier(m: ModifierApplication): number | null {
    if (m.concept !== F('haste')) return null;
    const h = this.nextHandle++;
    const affected = this.targets(m.region, 0).map((t) => t.e);
    for (const e of affected) e.haste.set(h, m.value);
    this.mods.set(h, affected);
    return h;
  }

  revokeModifier(h: number): void {
    for (const e of this.mods.get(h) ?? []) e.haste.delete(h);
    this.mods.delete(h);
  }

  launchCarrier(l: CarrierLaunch): CarrierHandle | null {
    return this.carriers.launch(l);
  }

  trackCarrier(h: CarrierHandle): CarrierState | null {
    return this.carriers.track(h);
  }

  releaseCarrier(h: CarrierHandle): void {
    this.carriers.release(h);
  }
}
