/** Thin OGMR adapter for the RPG 2D top-down grid world (`0013` / SpatialLocus + M2 costScale). */
import {
  ALL_PHYSICAL_SCOPES, ALL_SPATIAL_ASPECTS, directionAt, distribute, falloffWeight,
  evolveSpatialLocus, mergeSpatialLoci, resolveSpatialRegion, type Hit, type SpatialLocus, type SpatialRegion,
} from '../../kits/spatial.ts';
import { PhysicalCarriers, type LocateQuery } from '../../kits/physical-carriers.ts';
import { shapeDistance } from '../../kits/physical-shapes.ts';
import type {
  Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, ModifierApplication,
  ModifierResult, Receipt, ResolvedAspect, SenseQuery, WorldCapabilities,
} from '../../src/performer/port.ts';
import { clamp } from '../../src/util/math.ts';
import { norm, sub, type Vec3 } from '../../src/util/vec.ts';
import { TILE, type Entity, type RpgWorld } from './world.ts';

const F = (n: string): string => `demo.frostfire:${n}`;
const P = (n: string): string => `ogmr.physical:${n}`;
const J_PER_HP = 100;

export class RpgAdapter implements Adapter<SpatialLocus> {
  readonly carriers: PhysicalCarriers;
  private readonly world: RpgWorld;
  private readonly mods = new Map<number, Entity[]>();
  private nextHandle = 1;

  constructor(world: RpgWorld) {
    this.world = world;
    this.carriers = new PhysicalCarriers({
      dims: 2,
      gravity: [0, 0, 0],
      probe: (a, b, r, src, ig) => this.probe(a, b, r, src, ig),
      locate: (q) => this.locate(q),
    });
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'rpg-grid',
      groundings: [
        { concept: F('burn'), fidelity: 'native' },
        { concept: F('frost'), fidelity: 'native' },
        { concept: F('vigor'), fidelity: 'native' },
        { concept: F('fear'), fidelity: 'native' },
        { concept: P('kinetic'), fidelity: 'approx' },
        { concept: P('cohesion'), fidelity: 'approx' },
        { concept: F('haste'), fidelity: 'native' },
        { concept: P('creature'), fidelity: 'native' },
        { concept: P('liquid'), fidelity: 'approx' },
      ],
      senses: [P('kinetic'), F('burn'), F('vigor'), P('creature'), P('liquid')],
      scopes: ALL_PHYSICAL_SCOPES,
      aspects: [...this.carriers.concepts, ...ALL_SPATIAL_ASPECTS],
    };
  }

  private pos(e: Entity): Vec3 {
    return [e.x * TILE, e.y * TILE, 0];
  }

  private targets(r: SpatialRegion, falloff: number): Array<{ e: Entity; w: number }> {
    return this.world.alive().flatMap((e) => {
      const d = shapeDistance(r, this.pos(e), e.radius * TILE);
      return d < 0 ? [] : [{ e, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) }];
    });
  }

  deliver(d: Delivery<SpatialLocus>): Receipt {
    const r = resolveSpatialRegion(d.locus, d.scope, d.aspects, d.progress, d.elapsed, 2);
    if (d.concept === P('creature')) return this.summon(r, d.amount);
    const directional = d.scope?.concept === P('cone') || d.scope?.concept === P('line');
    const hostile =
      d.concept === F('fear') ||
      (d.concept === F('burn') && d.amount > 0) ||
      (d.concept === F('frost') && d.amount > 0) ||
      (d.concept === P('cohesion') && d.amount < 0) ||
      (d.concept === F('vigor') && d.amount < 0);
    const skipSelf = directional && hostile && d.source !== undefined;
    const ts = this.targets(r, r.falloff).filter((t) => !(skipSelf && t.e.id === d.source));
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
        const dir = directionAt(r, this.pos(e));
        e.vx += dir[0] * dv;
        e.vy += dir[1] * dv;
        absorbed += Math.abs(a);
      } else if (d.concept === P('liquid')) {
        const before = e.wet;
        e.wet = clamp(e.wet + a, 0, 10);
        absorbed += Math.abs(e.wet - before);
      } else if (d.concept === P('cohesion')) {
        const before = e.hp;
        e.hp = clamp(e.hp + a / J_PER_HP, 0, e.maxHp);
        absorbed += Math.abs(e.hp - before) * J_PER_HP;
      }
    });
    if (d.concept === P('cohesion') && d.amount < 0) absorbed += this.damageWalls(r, -d.amount - absorbed);
    return { absorbed: Math.min(absorbed, Math.abs(d.amount)) };
  }

  private summon(r: SpatialRegion, amount: number): Receipt {
    const n = Math.floor(Math.abs(amount) + 1e-9);
    if (amount <= 0 || n < 1) return { absorbed: 0 };
    for (let k = 0; k < n; k++) this.world.addEntity('ally', r.center[0] / TILE + 0.3 * k, r.center[1] / TILE, 80);
    return { absorbed: n };
  }

  private damageWalls(r: SpatialRegion, joules: number): number {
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

  sense(q: SenseQuery<SpatialLocus>): number {
    const r = resolveSpatialRegion(q.locus, q.scope, q.aspects, 0, q.elapsed, 2);
    const ts =
      q.locus.subject !== undefined
        ? this.world.alive().filter((e) => e.id === q.locus.subject).map((e) => ({ e, w: 1 }))
        : this.targets(r, 0);
    if (q.concept === P('creature')) return ts.length;
    if (q.concept === P('kinetic'))
      return ts.reduce((s, { e }) => s + 0.5 * e.mass * (Math.hypot(e.vx + e.walkX, e.vy + e.walkY) * TILE) ** 2, 0);
    if (q.concept === F('burn')) return ts.reduce((s, { e }) => s + e.burn, 0);
    if (q.concept === F('vigor')) return ts.reduce((s, { e }) => s + e.hp, 0);
    if (q.concept === P('liquid')) return ts.reduce((s, { e }) => s + e.wet, 0);
    return 0;
  }

  probe(from: Vec3, to: Vec3, radius: number, source?: unknown, ignore: readonly unknown[] = []): Hit | null {
    const team = this.world.alive().find((e) => e.id === source)?.team;
    const L = Math.hypot(to[0] - from[0], to[1] - from[1]);
    const steps = Math.max(1, Math.ceil(L / 0.1));
    const back = norm(sub(from, to));
    for (let i = 1; i <= steps; i++) {
      const t = i / steps;
      const p: Vec3 = [from[0] + (to[0] - from[0]) * t, from[1] + (to[1] - from[1]) * t, 0];
      if (this.world.isWall(p[0] / TILE, p[1] / TILE)) return { point: p, normal: this.wallNormal(p, back), t, kind: 'surface' };
      for (const e of this.world.alive()) {
        if (e.id !== source && e.team !== team && !ignore.includes(e.id) && Math.hypot(p[0] - e.x * TILE, p[1] - e.y * TILE) <= radius + e.radius * TILE) {
          return { point: p, normal: back, t, kind: 'body', id: e.id };
        }
      }
    }
    return null;
  }

  private wallNormal(p: Vec3, back: Vec3): Vec3 {
    const fx = p[0] / TILE - Math.floor(p[0] / TILE);
    const fy = p[1] / TILE - Math.floor(p[1] / TILE);
    const dx = Math.min(fx, 1 - fx);
    const dy = Math.min(fy, 1 - fy);
    return dx < dy ? [fx < 0.5 ? -1 : 1, 0, 0] : dy < dx ? [0, fy < 0.5 ? -1 : 1, 0] : back;
  }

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

  applyModifier(m: ModifierApplication<SpatialLocus>): ModifierResult | null {
    if (m.concept !== F('haste')) return null;
    const r = resolveSpatialRegion(m.locus, m.scope, [], 0, 0, 2);
    const h = this.nextHandle++;
    const affected = this.targets(r, 0).map((t) => t.e);
    for (const e of affected) e.haste.set(h, m.value);
    this.mods.set(h, affected);
    // M2: RPG bills per affected entity (at least 1).
    return { handle: h, costScale: Math.max(1, affected.length) };
  }

  revokeModifier(h: number): void {
    for (const e of this.mods.get(h) ?? []) e.haste.delete(h);
    this.mods.delete(h);
  }

  launchCarrier(l: CarrierLaunch<SpatialLocus>): CarrierHandle | null {
    return this.carriers.launch(l);
  }

  trackCarrier(h: CarrierHandle): CarrierState<SpatialLocus> | null {
    return this.carriers.track(h);
  }

  releaseCarrier(h: CarrierHandle): void {
    this.carriers.release(h);
  }

  mergeLoci(entries: ReadonlyArray<{ locus: SpatialLocus; weight: number }>): SpatialLocus {
    return mergeSpatialLoci(entries);
  }

  evolveLocus(locus: SpatialLocus, aspects: readonly ResolvedAspect[], elapsed: number): SpatialLocus {
    return evolveSpatialLocus(locus, aspects, elapsed, 2);
  }
}
