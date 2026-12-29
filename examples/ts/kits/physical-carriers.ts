/**
 * Spatial Carrier Kit for `ogmr.physical` (`0013` / SpatialLocus).
 * Realises `ogmr.physical:ballistic` launch geometry and the root's flight modulations
 * (`gravity`, `drag`, `thrust`, `bounce`, `restitution`, `pierce`, `homing`, `recall`, `jitter`)
 * using the world's own `probe` and `locate`.
 */
import { clamp, Rng } from './util.ts';
import { addScaled, cross, dot, isFiniteVec, len, norm, perpendicular, rejectFrom, rotate, scale, sub, type Vec3 } from './vec.ts';
import {
  launchSpatialInstance,
  type ConceptRef,
  type Hit,
  type ResolvedAspect,
  type ScopeUse,
  type SpatialLocus,
  type SpatialRegion,
} from './spatial.ts';

export interface CarrierLaunch<L = unknown> {
  /** Parent opaque locus from which this propagating instance starts. */
  locus: L;
  /** Zero-based instance index among the `count` instances launched. */
  index: number;
  /** Continuous `count` parameter (so spatial kits compute smooth spread/fan directions). */
  count: number;
  /** Resolved launch/propagation scope (e.g. `ogmr.physical:ballistic`). */
  scope?: ScopeUse;
  /** Resolved modulations realised on this carrier. */
  modifiers: readonly ResolvedAspect[];
  source?: unknown;
}

export interface CarrierContact<L = unknown> {
  /** Opaque contact locus (e.g. hit point + struck body in 3D). */
  locus: L;
  /** Optional world-defined contact label (e.g. `'surface'`, `'body'`). */
  detail?: string;
}

export interface CarrierState<L = unknown> {
  /** Current opaque locus of the live carrier. */
  locus: L;
  /** Contacts reported since the last `track` call, in order. */
  contacts: readonly CarrierContact<L>[];
  /** True when the world terminated/absorbed/stopped the carrier. */
  stopped: boolean;
}

export type CarrierHandle = number;

const P = (n: string): ConceptRef => `ogmr.physical:${n}`;

export const MOTION = {
  gravity: P('gravity'),
  drag: P('drag'),
  thrust: P('thrust'),
  bounce: P('bounce'),
  restitution: P('restitution'),
  pierce: P('pierce'),
  homing: P('homing'),
  recall: P('recall'),
  jitter: P('jitter'),
} as const;

export interface Motion {
  gravityScale: number;
  drag: number;
  thrust: number;
  bounces: number;
  restitution: number;
  pierces: number;
  homing: number;
  recall: number;
  jitter: number;
}

export function readMotion(mods: readonly ResolvedAspect[]): Motion {
  const m: Motion = { gravityScale: 1, drag: 0, thrust: 0, bounces: 0, restitution: 1, pierces: 0, homing: 0, recall: 0, jitter: 0 };
  for (const a of mods) {
    if (!Number.isFinite(a.value)) continue;
    if (a.concept === MOTION.gravity) m.gravityScale *= 1 + a.value;
    else if (a.concept === MOTION.drag) m.drag += a.value;
    else if (a.concept === MOTION.thrust) m.thrust += a.value;
    else if (a.concept === MOTION.bounce) m.bounces += a.value;
    else if (a.concept === MOTION.restitution) m.restitution *= a.value;
    else if (a.concept === MOTION.pierce) m.pierces += a.value;
    else if (a.concept === MOTION.homing) m.homing += a.value;
    else if (a.concept === MOTION.recall) m.recall += a.value;
    else if (a.concept === MOTION.jitter) m.jitter += a.value;
  }
  m.bounces = Math.max(0, Math.floor(m.bounces + 1e-9));
  m.pierces = Math.max(0, Math.floor(m.pierces + 1e-9));
  return m;
}

export function turnToward(vel: Vec3, pos: Vec3, target: Vec3, rate: number, dt: number, level: Vec3, flat: (v: Vec3) => Vec3 = (v) => v): Vec3 {
  const speed = len(vel);
  if (speed < 1e-9 || rate === 0) return vel;
  const cur = scale(vel, 1 / speed);
  const want = norm(flat(sub(target, pos)), cur);
  const angle = Math.acos(clamp(dot(cur, want), -1, 1));
  const raw = cross(cur, want);
  const axis = len(raw) > 1e-9 ? norm(raw) : level;
  const turn = rate > 0 ? Math.min(angle, rate * dt) : -Math.min(Math.PI - angle, -rate * dt);
  return flat(scale(norm(rotate(cur, axis, turn), cur), speed));
}

export interface LocateQuery {
  concept: ConceptRef | null;
  region: SpatialRegion;
  source?: unknown;
  ignore?: readonly unknown[];
}

export interface CarrierWorld {
  dims: 2 | 3;
  gravity: Vec3;
  /** Optional 2D side-view up direction (for `ballistic.pitch`). */
  up?: Vec3;
  probe(from: Vec3, to: Vec3, radius: number, source?: unknown, ignore?: readonly unknown[]): Hit | null;
  locate?(q: LocateQuery): Vec3 | null;
}

export interface CarrierKitOptions {
  seed?: number;
  seekers?: Record<ConceptRef, ConceptRef | null>;
  seekRange?: number;
}

interface Flight {
  pos: Vec3;
  vel: Vec3;
  lastForward: Vec3;
  normal: Vec3;
  origin: Vec3;
  radius: number;
  motion: Motion;
  seeks: Array<{ concept: ConceptRef | null; rate: number }>;
  bouncesLeft: number;
  piercesLeft: number;
  ignore: unknown[];
  home: Vec3;
  source: unknown;
  contacts: CarrierContact<SpatialLocus>[];
  stopped: boolean;
  rng: Rng;
}

const DEFAULT_SEEKERS: Record<ConceptRef, ConceptRef | null> = { [MOTION.homing]: P('creature'), [MOTION.recall]: null };

export class PhysicalCarriers {
  readonly concepts: ConceptRef[];
  private readonly world: CarrierWorld;
  private readonly flights = new Map<CarrierHandle, Flight>();
  private readonly seekers: Record<ConceptRef, ConceptRef | null>;
  private readonly seekRange: number;
  private readonly seed: number;
  private next = 1;

  constructor(world: CarrierWorld, opts: CarrierKitOptions = {}) {
    this.world = world;
    this.seekers = opts.seekers ?? DEFAULT_SEEKERS;
    this.seekRange = opts.seekRange ?? 15;
    this.seed = opts.seed ?? 1;
    this.concepts = [...new Set([...Object.values(MOTION), ...Object.keys(this.seekers)])];
  }

  launch(l: CarrierLaunch<SpatialLocus>): CarrierHandle {
    const h = this.next++;
    const launch = launchSpatialInstance(l.locus, l.index, l.count, l.scope, this.world.dims, this.world.up);
    const motion = readMotion(l.modifiers);
    const seeks = l.modifiers
      .filter((m) => m.concept in this.seekers && Number.isFinite(m.value) && m.value !== 0)
      .map((m) => ({ concept: this.seekers[m.concept]!, rate: m.value }));
    this.flights.set(h, {
      pos: launch.pos,
      vel: launch.vel,
      lastForward: launch.forward,
      normal: launch.normal,
      origin: [...launch.pos],
      radius: launch.bodyRadius,
      motion,
      seeks,
      bouncesLeft: motion.bounces,
      piercesLeft: motion.pierces,
      ignore: launch.ignore,
      home: launch.home,
      source: l.source,
      contacts: [],
      stopped: false,
      rng: new Rng((this.seed * 0x9e3779b1 + h) >>> 0),
    });
    return h;
  }

  track(h: CarrierHandle): CarrierState<SpatialLocus> | null {
    const f = this.flights.get(h);
    if (!f) return null;
    const locus: SpatialLocus = {
      pos: [...f.pos],
      vel: [...f.vel],
      forward: norm(f.vel, f.lastForward),
      normal: f.normal,
      home: f.home,
    };
    return { locus, contacts: f.contacts.splice(0), stopped: f.stopped };
  }

  release(h: CarrierHandle): void {
    this.flights.delete(h);
  }

  step(dt: number): void {
    if (!(dt > 0)) return;
    for (const f of this.flights.values()) if (!f.stopped) this.move(f, dt);
  }

  private move(f: Flight, dt: number): void {
    const flatV = (v: Vec3): Vec3 => (this.world.dims === 2 ? rejectFrom(v, f.normal) : v);
    const flatP = (p: Vec3): Vec3 => (this.world.dims === 2 ? sub(p, scale(f.normal, dot(sub(p, f.origin), f.normal))) : p);
    const cur = norm(f.vel, f.lastForward);
    const level = this.world.dims === 2 ? f.normal : norm(rejectFrom(f.normal, cur), perpendicular(cur));
    for (const s of f.seeks) {
      let target: Vec3 | null = null;
      try {
        const reg: SpatialRegion = { center: f.pos, radius: this.seekRange, coneCos: -1, falloff: 0, forward: cur, normal: f.normal, dir: [0, 0, 0] };
        const t = this.world.locate?.({ concept: s.concept, region: reg, source: f.source, ignore: f.ignore }) ?? null;
        target = t && isFiniteVec(t) ? t : null;
      } catch {
        target = null;
      }
      if (!target && s.concept === null) target = f.home;
      if (target) f.vel = turnToward(f.vel, f.pos, target, s.rate, dt, level, flatV);
    }
    if (f.motion.jitter > 0 && len(f.vel) > 1e-9) f.vel = flatV(rotate(f.vel, level, (f.rng.next() * 2 - 1) * f.motion.jitter * dt));
    const v0 = scale(f.vel, Math.exp((f.motion.thrust - f.motion.drag) * dt));
    const v1 = flatV(addScaled(v0, this.world.gravity, f.motion.gravityScale * dt));
    const p1 = flatP(addScaled(f.pos, v1, dt));
    if (len(v1) > 1e-9) f.lastForward = norm(v1);
    f.vel = v1;

    // Step along `[curPos, p1]`, re-probing after each pierced body so fast piercing carriers
    // never tunnel past a second body or surface wall in the same tick.
    let curPos = f.pos;
    for (let iter = 0; iter < 8; iter++) {
      if (len(sub(p1, curPos)) <= 1e-12) {
        f.pos = p1;
        return;
      }
      let hit: Hit | null = null;
      try {
        const h = this.world.probe(curPos, p1, f.radius, f.source, f.ignore);
        hit = h && isFiniteVec(h.point) && isFiniteVec(h.normal) ? h : null;
      } catch {
        hit = null;
      }
      if (!hit) {
        f.pos = p1;
        return;
      }
      const back = norm(hit.normal, scale(f.lastForward, -1));
      const at = flatP(addScaled(hit.point, back, f.radius + 1e-3));
      const contactLocus: SpatialLocus = {
        pos: at,
        vel: [...f.vel],
        forward: norm(f.vel, f.lastForward),
        normal: f.normal,
        home: f.home,
        ...(hit.id !== undefined ? { subject: hit.id } : {}),
      };
      f.contacts.push({ locus: contactLocus, detail: hit.kind ?? 'surface' });
      if (hit.kind === 'body' && f.piercesLeft >= 1) {
        f.piercesLeft--;
        if (hit.id !== undefined) f.ignore.push(hit.id);
        curPos = at;
        continue;
      }
      if (hit.kind !== 'body' && f.bouncesLeft >= 1) {
        f.bouncesLeft--;
        f.vel = flatV(scale(addScaled(f.vel, back, -2 * dot(f.vel, back)), f.motion.restitution));
        if (len(f.vel) > 1e-9) f.lastForward = norm(f.vel);
        f.pos = at;
        return;
      }
      f.pos = at;
      f.stopped = true;
      return;
    }
    f.pos = p1;
  }
}

export const motion = {
  gravity: (s: number, weight = 0.01) => ({ concept: MOTION.gravity, weight, value: clamp((s - 1) / 2, -1, 1) }),
  drag: (perSecond: number, weight = 0.01) => ({ concept: MOTION.drag, weight, value: clamp(perSecond / 5, 0, 1) }),
  thrust: (perSecond: number, weight = 0.01) => ({ concept: MOTION.thrust, weight, value: clamp(perSecond / 5, -1, 1) }),
  bounce: (n: number, weight = 0.01) => ({ concept: MOTION.bounce, weight, value: clamp(n / 16, 0, 1) }),
  restitution: (r: number, weight = 0.01) => ({ concept: MOTION.restitution, weight, value: clamp(r - 1, -1, 0) }),
  pierce: (n: number, weight = 0.01) => ({ concept: MOTION.pierce, weight, value: clamp(n / 16, 0, 1) }),
  homing: (radPerSecond: number, weight = 0.01) => ({ concept: MOTION.homing, weight, value: clamp(radPerSecond / 6, -1, 1) }),
  recall: (radPerSecond: number, weight = 0.01) => ({ concept: MOTION.recall, weight, value: clamp(radPerSecond / 6, -1, 1) }),
  jitter: (radPerSecond: number, weight = 0.01) => ({ concept: MOTION.jitter, weight, value: clamp(radPerSecond / 6, 0, 1) }),
};

export interface CarrierWorldProbe {
  region: SpatialRegion;
  hitSegment: [Vec3, Vec3];
  missSegment: [Vec3, Vec3];
}

export function checkCarrierWorld(world: Pick<CarrierWorld, 'probe' | 'locate'>, probe: CarrierWorldProbe, concepts: readonly ConceptRef[] = []): string[] {
  const errs: string[] = [];
  const hit = world.probe(probe.hitSegment[0], probe.hitSegment[1], 0.1);
  if (!hit) errs.push('probe along hitSegment found nothing');
  else if (!isFiniteVec(hit.point) || !isFiniteVec(hit.normal) || !(hit.t >= 0 && hit.t <= 1)) errs.push('probe returned a malformed hit');
  else if (hit.kind !== undefined && hit.kind !== 'surface' && hit.kind !== 'body') errs.push(`probe returned an unknown hit kind '${String(hit.kind)}'`);
  else if (hit.kind === 'body' && hit.id !== undefined) {
    const again = world.probe(probe.hitSegment[0], probe.hitSegment[1], 0.1, undefined, [hit.id]);
    if (again && again.id === hit.id) errs.push('probe reported a body it was asked to ignore');
  }
  if (world.probe(probe.missSegment[0], probe.missSegment[1], 0.1)) errs.push('probe along missSegment reported a hit');
  if (world.locate) {
    for (const concept of [null, ...concepts]) {
      const at = world.locate({ concept, region: probe.region });
      if (at !== null && !isFiniteVec(at)) errs.push(`locate(${String(concept)}) returned a non-finite point`);
    }
  }
  return errs;
}
