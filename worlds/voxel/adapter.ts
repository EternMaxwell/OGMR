/** Thin OGMR adapter for the voxel 3D sandbox (`0013` / SpatialLocus + M2 3D volume costScale). */
import {
  ALL_PHYSICAL_SCOPES, ALL_SPATIAL_ASPECTS, directionAt, distribute, falloffWeight,
  evolveSpatialLocus, mergeSpatialLoci, resolveSpatialRegion, spatialCostScale, type Hit, type SpatialLocus, type SpatialRegion,
} from '../../kits/spatial.ts';
import { PhysicalCarriers, type LocateQuery } from '../../kits/physical-carriers.ts';
import { shapeDistance } from '../../kits/physical-shapes.ts';
import type {
  Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, ModifierApplication,
  ModifierResult, Receipt, ResolvedAspect, SenseQuery, WorldCapabilities,
} from '../../src/performer/port.ts';
import type { Vec3 } from '../../kits/vec.ts';
import { AIR, STONE, WATER, type Mob, type VoxelWorld } from './world.ts';

const V = (n: string): string => `demo.voxel:${n}`;
const J_PER_HP = 100;

export class VoxelAdapter implements Adapter<SpatialLocus> {
  readonly carriers: PhysicalCarriers;
  private readonly world: VoxelWorld;
  private readonly zones = new Map<number, { mobs: Mob[]; value: number }>();
  private nextHandle = 1;

  constructor(world: VoxelWorld) {
    this.world = world;
    this.carriers = new PhysicalCarriers({
      dims: 3,
      gravity: [0, 0, -world.g],
      probe: (a, b, r, src, ig) => this.probe(a, b, r, src, ig),
      locate: (q) => this.locate(q),
    });
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'voxel3d',
      groundings: [V('thermal'), V('force'), V('breakage'), V('lift')].map((concept) => ({ concept, fidelity: 'native' as const })),
      senses: [V('force'), V('thermal')],
      scopes: [...ALL_PHYSICAL_SCOPES, V('volume'), V('throw')],
      aspects: [...this.carriers.concepts, ...ALL_SPATIAL_ASPECTS],
    };
  }

  private blocksIn(r: SpatialRegion, falloff: number, solidOnly: boolean): Array<{ i: number; w: number }> {
    const w = this.world;
    const out: Array<{ i: number; w: number }> = [];
    const shellPad = r.shape?.concept === 'ogmr.physical:shell' ? (r.shape.args.width ?? 1) / 2 : 0;
    const R = Math.ceil(r.radius + shellPad) + 1;
    const [cx, cy, cz] = r.center.map(Math.floor) as [number, number, number];
    for (let z = cz - R; z <= cz + R; z++) {
      for (let y = cy - R; y <= cy + R; y++) {
        for (let x = cx - R; x <= cx + R; x++) {
          if (!w.inside(x, y, z)) continue;
          const c = w.cells[w.idx(x, y, z)]!;
          if (c === AIR || (solidOnly && c === WATER)) continue;
          const d = shapeDistance(r, [x + 0.5, y + 0.5, z + 0.5], 0.5);
          if (d >= 0) out.push({ i: w.idx(x, y, z), w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) });
        }
      }
    }
    return out;
  }

  private mobsIn(r: SpatialRegion, falloff: number): Array<{ m: Mob; w: number }> {
    return this.world.alive().flatMap((m) => {
      const d = shapeDistance(r, m.pos, 0.4);
      return d < 0 ? [] : [{ m, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) }];
    });
  }

  deliver(d: Delivery<SpatialLocus>): Receipt {
    const r = resolveSpatialRegion(d.locus, d.scope, d.aspects, d.progress, d.elapsed, 3);
    const E = Math.abs(d.amount);
    if (d.concept === V('force')) {
      const ts = this.mobsIn(r, r.falloff);
      const shares = distribute(E, ts.map((t) => t.w));
      ts.forEach(({ m }, k) => {
        const dir = directionAt(r, m.pos);
        const along = m.vel[0] * dir[0] + m.vel[1] * dir[1] + m.vel[2] * dir[2];
        const q = along * Math.abs(along) + (2 * shares[k]!) / m.mass;
        const dv = Math.sign(q) * Math.sqrt(Math.abs(q)) - along;
        for (let j = 0; j < 3; j++) m.vel[j]! += dir[j]! * dv;
      });
      return { absorbed: ts.length ? E : 0 };
    }
    if (d.concept === V('breakage') && d.amount < 0) {
      const blocks = this.blocksIn(r, r.falloff, true);
      const mobs = this.mobsIn(r, r.falloff);
      const shares = distribute(E, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w)]);
      let absorbed = 0;
      blocks.forEach((b, k) => {
        const mend = Math.min(this.world.damage[b.i]!, shares[k]!);
        this.world.damage[b.i]! -= mend;
        absorbed += mend;
      });
      mobs.forEach(({ m }, k) => {
        const heal = Math.min(200 - m.hp, shares[blocks.length + k]! / J_PER_HP);
        m.hp += Math.max(0, heal);
        absorbed += Math.max(0, heal) * J_PER_HP;
      });
      // Remaining negative breakage (e.g. `solid` -> `-breakage`, `Summon Wall`) builds stone blocks in air cells.
      const rem = E - absorbed;
      if (rem >= 20) {
        const w = this.world;
        const shellPad = r.shape?.concept === 'ogmr.physical:shell' ? (r.shape.args.width ?? 1) / 2 : 0;
        const R = Math.ceil(r.radius + shellPad) + 1;
        const [cx, cy, cz] = r.center.map(Math.floor) as [number, number, number];
        const air: Array<{ i: number; d: number }> = [];
        for (let z = cz - R; z <= cz + R; z++) {
          for (let y = cy - R; y <= cy + R; y++) {
            for (let x = cx - R; x <= cx + R; x++) {
              if (!w.inside(x, y, z) || z < 1) continue;
              const i = w.idx(x, y, z);
              if (w.cells[i] !== AIR) continue;
              const dist = shapeDistance(r, [x + 0.5, y + 0.5, z + 0.5], 0.5);
              if (dist >= 0) air.push({ i, d: dist });
            }
          }
        }
        air.sort((a, b) => a.d - b.d);
        const placeCost = 40;
        const n = Math.min(air.length, Math.floor(rem / placeCost));
        for (let k = 0; k < n; k++) {
          const i = air[k]!.i;
          w.cells[i] = STONE;
          w.damage[i] = 0;
        }
        absorbed += n * placeCost;
      }
      return { absorbed: Math.min(absorbed, E) };
    }
    if (d.concept === V('thermal') && d.amount < 0) {
      const blocks = this.blocksIn(r, r.falloff, false);
      const shares = distribute(E, blocks.map((b) => b.w));
      let absorbed = 0;
      blocks.forEach((b, k) => (absorbed += this.world.coolBlock(b.i, shares[k]!)));
      return { absorbed: Math.min(absorbed, E) };
    }
    if (d.concept === V('thermal') || d.concept === V('breakage')) {
      const blocks = this.blocksIn(r, r.falloff, d.concept === V('breakage'));
      const mobs = this.mobsIn(r, r.falloff);
      const shares = distribute(E, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w)]);
      let absorbed = 0;
      blocks.forEach((b, k) => (absorbed += d.concept === V('thermal') ? this.world.heatBlock(b.i, shares[k]!) : this.world.breakBlock(b.i, shares[k]!)));
      mobs.forEach(({ m }, k) => {
        const hurt = Math.min(m.hp, shares[blocks.length + k]! / J_PER_HP);
        m.hp -= hurt;
        absorbed += hurt * J_PER_HP;
      });
      return { absorbed: Math.min(absorbed, E) };
    }
    return { absorbed: 0 };
  }

  sense(q: SenseQuery<SpatialLocus>): number {
    const r = resolveSpatialRegion(q.locus, q.scope, q.aspects, 0, q.elapsed, 3);
    const mobs =
      q.locus.subject !== undefined
        ? this.world.alive().filter((m) => m.id === q.locus.subject).map((m) => ({ m, w: 1 }))
        : this.mobsIn(r, 0);
    if (q.concept === V('force')) return mobs.reduce((s, { m }) => s + 0.5 * m.mass * (m.vel[0] ** 2 + m.vel[1] ** 2 + m.vel[2] ** 2), 0);
    if (q.concept === V('thermal')) return this.blocksIn(r, 0, false).reduce((s, b) => s + this.world.heat[b.i]!, 0);
    return 0;
  }

  probe(from: Vec3, to: Vec3, radius: number, _source?: unknown, ignore: readonly unknown[] = []): Hit | null {
    const L = Math.hypot(to[0] - from[0], to[1] - from[1], to[2] - from[2]);
    const steps = Math.max(1, Math.ceil(L / 0.2));
    let prev: Vec3 = [...from];
    for (let k = 1; k <= steps; k++) {
      const t = k / steps;
      const p: Vec3 = [from[0] + (to[0] - from[0]) * t, from[1] + (to[1] - from[1]) * t, from[2] + (to[2] - from[2]) * t];
      for (const m of this.world.alive()) {
        if (!ignore.includes(m.id) && Math.hypot(p[0] - m.pos[0], p[1] - m.pos[1], p[2] - m.pos[2]) <= radius + 0.4) {
          return { point: p, normal: faceNormal(prev, p), t, kind: 'body', id: m.id };
        }
      }
      if (this.world.solidAt(p)) return { point: prev, normal: faceNormal(prev, p), t: (k - 1) / steps, kind: 'surface' };
      prev = p;
    }
    return null;
  }

  locate(q: LocateQuery): Vec3 | null {
    if (q.concept !== 'ogmr.physical:creature') return null;
    let best: { d: number; p: Vec3 } | null = null;
    for (const m of this.world.alive()) {
      if ((q.ignore ?? []).includes(m.id)) continue;
      const d = shapeDistance(q.region, m.pos, 0.4);
      if (d >= 0 && (!best || d < best.d)) best = { d, p: [...m.pos] };
    }
    return best?.p ?? null;
  }

  applyModifier(m: ModifierApplication<SpatialLocus>): ModifierResult | null {
    if (m.concept !== V('lift')) return null;
    const r = resolveSpatialRegion(m.locus, m.scope, [], 0, 0, 3);
    const h = this.nextHandle++;
    const mobs = this.mobsIn(r, 0).map((t) => t.m);
    for (const mob of mobs) mob.lift -= m.value;
    this.zones.set(h, { mobs, value: m.value });
    return { handle: h, costScale: spatialCostScale(r, 3) };
  }

  revokeModifier(h: number): void {
    const z = this.zones.get(h);
    for (const mob of z?.mobs ?? []) mob.lift += z!.value;
    this.zones.delete(h);
  }

  launchCarrier(l: CarrierLaunch<SpatialLocus>): CarrierHandle | null {
    const scope = l.scope?.concept === V('throw') ? { concept: 'ogmr.physical:ballistic', args: l.scope.args } : l.scope;
    return this.carriers.launch(scope ? { ...l, scope } : l);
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
    return evolveSpatialLocus(locus, aspects, elapsed, 3);
  }
}

function faceNormal(a: Vec3, b: Vec3): Vec3 {
  for (let k = 0; k < 3; k++) {
    if (Math.floor(a[k]!) !== Math.floor(b[k]!)) {
      const n: [number, number, number] = [0, 0, 0];
      n[k] = b[k]! > a[k]! ? -1 : 1;
      return n;
    }
  }
  const d: Vec3 = [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const l = Math.hypot(...d) || 1;
  return [d[0] / l, d[1] / l, d[2] / l];
}
