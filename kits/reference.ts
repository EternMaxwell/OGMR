/**
 * The reference adapter (`0013` / Edition 11, Appendix B) — a minimal deterministic 3D spatial world
 * implementing `Adapter<SpatialLocus>` for conformance vectors and core Performer tests.
 */
import type { ConceptRef } from '../src/format/types.ts';
import type {
  Adapter, CarrierContact, CarrierHandle, CarrierLaunch, CarrierState, Delivery,
  ModifierApplication, ModifierHandle, ModifierResult, Receipt, ResolvedAspect, SenseQuery, WorldCapabilities,
} from '../src/performer/port.ts';
import { len, norm, sub, type Vec3 } from './vec.ts';
import {
  ALL_SPATIAL_ASPECTS, SPATIAL_SCOPES, evolveSpatialLocus, launchSpatialInstance, mergeSpatialLoci,
  resolveSpatialRegion, spatialCostScale, type Hit, type SpatialLocus, type SpatialRegion,
} from './spatial.ts';

const P = (n: string): string => `ogmr.physical:${n}`;

type Probe = (from: Vec3, to: Vec3, radius: number, source?: unknown, ignore?: readonly unknown[]) => Hit | null;

/** Simplest spatial carriers: constant gravity, stops at first contact. */
export class ReferenceCarriers {
  private readonly live = new Map<
    CarrierHandle,
    {
      pos: Vec3;
      vel: Vec3;
      lastForward: Vec3;
      normal: Vec3;
      home: Vec3;
      radius: number;
      ignore: readonly unknown[];
      source: unknown;
      contacts: CarrierContact<SpatialLocus>[];
      stopped: boolean;
    }
  >();
  private next = 1;
  private readonly gravity: Vec3;
  private readonly probe: Probe | null;
  private readonly dims: 2 | 3;

  constructor(gravity: Vec3, probe: Probe | null, dims: 2 | 3 = 3) {
    this.gravity = gravity;
    this.probe = probe;
    this.dims = dims;
  }

  launch(l: CarrierLaunch<SpatialLocus>, precomputed?: ReturnType<typeof launchSpatialInstance>): CarrierHandle {
    const h = this.next++;
    const sp = precomputed ?? launchSpatialInstance(l.locus, l.index, l.count, l.scope, this.dims);
    this.live.set(h, {
      pos: sp.pos,
      vel: sp.vel,
      lastForward: sp.forward,
      normal: sp.normal,
      home: sp.home,
      radius: sp.bodyRadius,
      ignore: sp.ignore,
      source: l.source,
      contacts: [],
      stopped: false,
    });
    return h;
  }

  track(h: CarrierHandle): CarrierState<SpatialLocus> | null {
    const c = this.live.get(h);
    if (!c) return null;
    const contacts = c.contacts;
    c.contacts = [];
    const locus: SpatialLocus = { pos: [...c.pos], vel: [...c.vel], forward: norm(c.vel, c.lastForward), normal: c.normal, home: c.home };
    return { locus, contacts, stopped: c.stopped };
  }

  release(h: CarrierHandle): void {
    this.live.delete(h);
  }

  step(dt: number): void {
    if (!(dt > 0)) return;
    const g = this.gravity;
    for (const c of this.live.values()) {
      if (c.stopped) continue;
      const v1: Vec3 = [c.vel[0] + g[0] * dt, c.vel[1] + g[1] * dt, c.vel[2] + g[2] * dt];
      const p1: Vec3 = [c.pos[0] + v1[0] * dt, c.pos[1] + v1[1] * dt, c.pos[2] + v1[2] * dt];
      const hit = this.probe && len(sub(p1, c.pos)) > 1e-12 ? this.probe(c.pos, p1, c.radius, c.source, c.ignore) : null;
      c.vel = v1;
      if (len(v1) > 1e-9) c.lastForward = norm(v1);
      if (hit) {
        c.pos = [...hit.point];
        const hitLocus: SpatialLocus = {
          pos: [...hit.point],
          vel: [...c.vel],
          forward: norm(c.vel, c.lastForward),
          normal: c.normal,
          home: c.home,
          ...(hit.id !== undefined ? { subject: hit.id } : {}),
        };
        c.contacts.push({ locus: hitLocus, detail: hit.kind ?? 'surface' });
        c.stopped = true;
      } else {
        c.pos = p1;
      }
    }
  }
}

export interface ReferenceOptions {
  wallX?: number;
  sensed?: number;
  absorb?: Record<string, number>;
  bodies?: Array<{ id: number; center: Vec3; radius: number }>;
  subjectSensed?: Record<number, number>;
  sourcePos?: Vec3;
  carriers?: boolean;
  /** Optional override for M2 modifier costScale ('volume' = 3D sphere volume, 'unit' = 1). Default 'volume'. */
  costScaleMode?: 'volume' | 'unit';
}

export type ReferenceCall =
  | { call: 'deliver'; concept: string; amount: number; absorbed: number; center: Vec3; radius: number }
  | { call: 'sense'; concept: string; value: number }
  | { call: 'probe'; hit: boolean; kind?: string; id?: unknown }
  | { call: 'locate'; concept: string | null; found: boolean }
  | { call: 'apply'; concept: string; value: number; handle: number; costScale: number }
  | { call: 'revoke'; handle: number }
  | { call: 'launch'; handle: number; pos: Vec3; vel: Vec3 }
  | { call: 'release'; handle: number };

export class ReferenceAdapter implements Adapter<SpatialLocus> {
  readonly gravity: Vec3 = [0, 0, -9.81];
  readonly wallX: number;
  readonly sensed: number;
  readonly absorb: Record<string, number>;
  readonly bodies: Array<{ id: number; center: Vec3; radius: number }>;
  readonly subjectSensed: Record<number, number>;
  readonly sourcePos: Vec3 | null;
  readonly costScaleMode: 'volume' | 'unit';
  readonly carriers: ReferenceCarriers | null;
  readonly log: ReferenceCall[] = [];
  readonly dims = 3 as const;
  launchCarrier?: (l: CarrierLaunch<SpatialLocus>) => CarrierHandle | null;
  trackCarrier?: (h: CarrierHandle) => CarrierState<SpatialLocus> | null;
  releaseCarrier?: (h: CarrierHandle) => void;
  private nextHandle = 1;

  constructor(opts: ReferenceOptions = {}) {
    this.wallX = opts.wallX ?? 10;
    this.sensed = opts.sensed ?? 0;
    this.absorb = { [P('heat')]: 0.5, ...opts.absorb };
    this.bodies = opts.bodies ?? [];
    this.subjectSensed = opts.subjectSensed ?? {};
    this.sourcePos = opts.sourcePos ?? null;
    this.costScaleMode = opts.costScaleMode ?? 'volume';
    const carriers = opts.carriers === false ? null : new ReferenceCarriers(this.gravity, (a, b, r, s, i) => this.probe(a, b, r, s, i), 3);
    this.carriers = carriers;
    if (carriers) {
      this.launchCarrier = (l) => {
        const sp = launchSpatialInstance(l.locus, l.index, l.count, l.scope, 3);
        const handle = carriers.launch(l, sp);
        this.log.push({ call: 'launch', handle, pos: sp.pos, vel: sp.vel });
        return handle;
      };
      this.trackCarrier = (h) => carriers.track(h);
      this.releaseCarrier = (h) => {
        carriers.release(h);
        this.log.push({ call: 'release', handle: h });
      };
    }
  }

  step(dt: number): void {
    this.carriers?.step(dt);
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'reference',
      groundings: [P('heat'), P('kinetic'), P('cohesion'), P('gravity')].map((concept) => ({ concept, fidelity: 'native' as const })),
      senses: [P('kinetic'), P('liquid')],
      scopes: [SPATIAL_SCOPES.sphere, SPATIAL_SCOPES.cone, SPATIAL_SCOPES.ballistic],
      aspects: ALL_SPATIAL_ASPECTS,
    };
  }

  deliver(d: Delivery<SpatialLocus>): Receipt {
    const r = resolveSpatialRegion(d.locus, d.scope, d.aspects, d.progress, d.elapsed, 3);
    const absorbed = Math.abs(d.amount) * (this.absorb[d.concept] ?? 1);
    this.log.push({ call: 'deliver', concept: d.concept, amount: d.amount, absorbed, center: [...r.center], radius: r.radius });
    return { absorbed };
  }

  sense(q: SenseQuery<SpatialLocus>): number {
    const subj = q.locus.subject;
    const value = typeof subj === 'number' && subj in this.subjectSensed ? this.subjectSensed[subj]! : this.sensed;
    this.log.push({ call: 'sense', concept: q.concept, value });
    return value;
  }

  probe(from: Vec3, to: Vec3, radius: number, _source?: unknown, ignore: readonly unknown[] = []): Hit | null {
    let best: Hit | null = null;
    const along = (t: number): Vec3 => [from[0] + (to[0] - from[0]) * t, from[1] + (to[1] - from[1]) * t, from[2] + (to[2] - from[2]) * t];
    const wall = this.wallX - radius;
    if (from[0] < wall && to[0] >= wall) {
      const t = (wall - from[0]) / (to[0] - from[0]);
      const c = along(t);
      best = { point: [c[0] + radius, c[1], c[2]], normal: [-1, 0, 0], t, kind: 'surface' };
    }
    if (from[2] - radius >= 0 && to[2] - radius < 0) {
      const t = (from[2] - radius) / (from[2] - to[2]);
      const c = along(t);
      if (!best || t < best.t) best = { point: [c[0], c[1], c[2] - radius], normal: [0, 0, 1], t, kind: 'surface' };
    }
    const d: Vec3 = [to[0] - from[0], to[1] - from[1], to[2] - from[2]];
    for (const b of this.bodies) {
      if (ignore.includes(b.id)) continue;
      const f: Vec3 = [from[0] - b.center[0], from[1] - b.center[1], from[2] - b.center[2]];
      const R = b.radius + radius;
      const A = d[0] ** 2 + d[1] ** 2 + d[2] ** 2;
      const B = 2 * (f[0] * d[0] + f[1] * d[1] + f[2] * d[2]);
      const C = f[0] ** 2 + f[1] ** 2 + f[2] ** 2 - R * R;
      const disc = B * B - 4 * A * C;
      if (A < 1e-12 || disc < 0 || C <= 0) continue;
      const t = (-B - Math.sqrt(disc)) / (2 * A);
      if (t < 0 || t > 1 || (best && best.t <= t)) continue;
      const c = along(t);
      const n: Vec3 = [(c[0] - b.center[0]) / R, (c[1] - b.center[1]) / R, (c[2] - b.center[2]) / R];
      best = { point: [c[0] - n[0] * radius, c[1] - n[1] * radius, c[2] - n[2] * radius], normal: n, t, kind: 'body', id: b.id };
    }
    this.log.push({ call: 'probe', hit: best !== null, ...(best ? { kind: best.kind, ...(best.id !== undefined ? { id: best.id } : {}) } : {}) });
    return best;
  }

  locate(q: { concept: ConceptRef | null; region: SpatialRegion; ignore?: readonly unknown[] }): Vec3 | null {
    let found: Vec3 | null = null;
    if (q.concept === null) found = this.sourcePos ? [...this.sourcePos] : null;
    else if (q.concept === P('creature')) {
      let best = Infinity;
      for (const b of this.bodies) {
        if ((q.ignore ?? []).includes(b.id)) continue;
        const dist = Math.hypot(b.center[0] - q.region.center[0], b.center[1] - q.region.center[1], b.center[2] - q.region.center[2]) - b.radius;
        if (dist <= q.region.radius && dist < best) {
          best = dist;
          found = [...b.center];
        }
      }
    }
    this.log.push({ call: 'locate', concept: q.concept, found: found !== null });
    return found;
  }

  applyModifier(m: ModifierApplication<SpatialLocus>): ModifierResult {
    const handle = this.nextHandle++;
    const r = resolveSpatialRegion(m.locus, m.scope, [], 0, 0, 3);
    const costScale = this.costScaleMode === 'volume' ? spatialCostScale(r, 3) : 1;
    this.log.push({ call: 'apply', concept: m.concept, value: m.value, handle, costScale });
    return { handle, costScale };
  }

  revokeModifier(h: ModifierHandle): void {
    this.log.push({ call: 'revoke', handle: h });
  }

  mergeLoci(entries: ReadonlyArray<{ locus: SpatialLocus; weight: number }>): SpatialLocus {
    return mergeSpatialLoci(entries);
  }

  evolveLocus(locus: SpatialLocus, aspects: readonly ResolvedAspect[], elapsed: number): SpatialLocus {
    return evolveSpatialLocus(locus, aspects, elapsed, 3);
  }
}
