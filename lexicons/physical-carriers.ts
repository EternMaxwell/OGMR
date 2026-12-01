/**
 * Carrier kit for the `ogmr.physical` root lexicon: carriers for any adapter, realising the
 * root's carrier modifiers (gravity, drag, thrust, bounce, restitution, pierce, homing, recall,
 * jitter). Like the root lexicon it is a companion, not part of the OGMR core: the format and the
 * Performer know nothing about how carriers move. A world that has its own physics realises these
 * concepts itself (the Rapier world does); a world without any uses this kit, which moves carriers
 * with the world's own `probe` and `locate`. These two are the kit's requirements on a world, not
 * part of the Adapter port: `checkCarrierWorld` checks them.
 *
 * Usage, inside an adapter:
 *   readonly carriers = new PhysicalCarriers({ dims, gravity, probe: (...a) => this.probe(...a), locate: (q) => this.locate(q) });
 *   capabilities(): { ..., carrierModifiers: this.carriers.concepts }
 *   launchCarrier(l) { return this.carriers.launch(l); }   // and trackCarrier, releaseCarrier
 * and step the kit with the world: `carriers.step(dt)`.
 */
import type { ConceptRef } from '../src/format/types.ts';
import type { CarrierHandle, CarrierLaunch, CarrierState, Hit, ModifierApplication, Region } from '../src/performer/port.ts';
import { clamp } from '../src/util/math.ts';
import { Rng } from '../src/util/prng.ts';
import { addScaled, cross, dot, isFiniteVec, len, norm, perpendicular, rejectFrom, rotate, scale, sub, type Vec3 } from '../src/util/vec.ts';

const P = (n: string): ConceptRef => `ogmr.physical:${n}`;

/** The root lexicon's carrier modifiers. */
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

/** What the root's carrier modifiers ask of one carrier. */
export interface Motion {
  /** Multiplies world gravity (gravity: g x (1 + value)). */
  gravityScale: number;
  /** Extra linear damping per second. */
  drag: number;
  /** Speed growth per second. */
  thrust: number;
  bounces: number;
  restitution: number;
  pierces: number;
  /** Turn rates, rad/s. */
  homing: number;
  recall: number;
  jitter: number;
}

/** Read a launch's carrier modifiers (values in each modifier's algebra) as one motion. */
export function readMotion(mods: readonly ModifierApplication[]): Motion {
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
  m.bounces = Math.floor(m.bounces + 1e-9);
  m.pierces = Math.floor(m.pierces + 1e-9);
  return m;
}

/**
 * Turn a velocity toward (rate > 0) or away from (rate < 0) a target by at most |rate| x dt: toward
 * never overshoots, away stops at pointing straight away. Speed is kept. A target dead ahead or
 * behind turns about `level` (the plane normal in 2D, a level axis in 3D).
 */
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

/** What the kit asks a world to locate: the nearest instance of a concept in a region, or (concept null) the caster. */
export interface LocateQuery {
  concept: ConceptRef | null;
  region: Region;
  source?: unknown;
  /** Bodies to skip (already struck or pierced by this carrier). */
  ignore?: readonly unknown[];
}

/** What the kit needs from a world: its gravity, a swept-sphere probe and, for homing, locate. */
export interface CarrierWorld {
  dims: 2 | 3;
  /** World gravity, m/s^2. */
  gravity: Vec3;
  probe(from: Vec3, to: Vec3, radius: number, source?: unknown, ignore?: readonly unknown[]): Hit | null;
  locate?(q: LocateQuery): Vec3 | null;
}

export interface CarrierKitOptions {
  /** Seed of the jitter's randomness; the same seed repeats a run. */
  seed?: number;
  /** What each homing modifier looks for (null: the caster). Default: `homing` seeks creatures, `recall` the caster. */
  seekers?: Record<ConceptRef, ConceptRef | null>;
  /** How far a homing carrier looks, in metres. */
  seekRange?: number;
}

interface Flight {
  pos: Vec3;
  vel: Vec3;
  lastForward: Vec3;
  normal: Vec3;
  /** A point of the plane a 2D world lives in. */
  origin: Vec3;
  radius: number;
  motion: Motion;
  /** Turn rates by what they seek (null: the caster). */
  seeks: Array<{ concept: ConceptRef | null; rate: number }>;
  bouncesLeft: number;
  piercesLeft: number;
  ignore: unknown[];
  home: Vec3;
  source: unknown;
  contacts: Hit[];
  stopped: boolean;
  rng: Rng;
}

const DEFAULT_SEEKERS: Record<ConceptRef, ConceptRef | null> = { [MOTION.homing]: P('creature'), [MOTION.recall]: null };

export class PhysicalCarriers {
  /** The carrier modifiers this kit realises (a world lists them as `carrierModifiers`). */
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

  launch(l: CarrierLaunch): CarrierHandle {
    const h = this.next++;
    const motion = readMotion(l.modifiers);
    const seeks = l.modifiers.filter((m) => m.concept in this.seekers && m.value !== 0).map((m) => ({ concept: this.seekers[m.concept]!, rate: m.value }));
    this.flights.set(h, {
      pos: [...l.pos], vel: [...l.vel], lastForward: norm(l.vel, [1, 0, 0]), normal: norm(l.normal, [0, 0, 1]), origin: [...l.pos], radius: l.bodyRadius,
      motion, seeks, bouncesLeft: motion.bounces, piercesLeft: motion.pierces, ignore: [...l.ignore], home: [...l.home], source: l.source,
      contacts: [], stopped: false, rng: new Rng((this.seed * 0x9e3779b1 + h) >>> 0),
    });
    return h;
  }

  track(h: CarrierHandle): CarrierState | null {
    const f = this.flights.get(h);
    if (!f) return null;
    return { pos: [...f.pos], vel: [...f.vel], contacts: f.contacts.splice(0), stopped: f.stopped };
  }

  release(h: CarrierHandle): void {
    this.flights.delete(h);
  }

  /** Move every flying carrier by dt, as part of the world's own step. */
  step(dt: number): void {
    if (!(dt > 0)) return;
    for (const f of this.flights.values()) if (!f.stopped) this.move(f, dt);
  }

  private move(f: Flight, dt: number): void {
    const flatV = (v: Vec3): Vec3 => (this.world.dims === 2 ? rejectFrom(v, f.normal) : v);
    const flatP = (p: Vec3): Vec3 => (this.world.dims === 2 ? sub(p, scale(f.normal, dot(sub(p, f.origin), f.normal))) : p);
    const cur = norm(f.vel, f.lastForward);
    const level = this.world.dims === 2 ? f.normal : norm(rejectFrom(f.normal, cur), perpendicular(cur));
    // Steering: each seek turns toward what the world locates there (the caster falls back to home).
    for (const s of f.seeks) {
      let target: Vec3 | null = null;
      try {
        const t = this.world.locate?.({ concept: s.concept, region: { center: f.pos, radius: this.seekRange, coneCos: -1, forward: cur }, source: f.source, ignore: f.ignore }) ?? null;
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
    let hit: Hit | null = null;
    if (len(sub(p1, f.pos)) > 1e-12) {
      try {
        const h = this.world.probe(f.pos, p1, f.radius, f.source, f.ignore);
        hit = h && isFiniteVec(h.point) && isFiniteVec(h.normal) ? h : null;
      } catch {
        hit = null;
      }
    }
    if (len(v1) > 1e-9) f.lastForward = norm(v1);
    f.vel = v1;
    if (!hit) {
      f.pos = p1;
      return;
    }
    // A contact: report it just off the struck surface, then pierce, bounce or stop.
    const back = norm(hit.normal, scale(f.lastForward, -1));
    const at = flatP(addScaled(hit.point, back, f.radius + 1e-3));
    f.contacts.push({ ...hit, point: at });
    if (hit.kind === 'body' && f.piercesLeft >= 1) {
      f.piercesLeft--;
      if (hit.id !== undefined) f.ignore.push(hit.id);
      f.pos = p1;
    } else if (hit.kind !== 'body' && f.bouncesLeft >= 1) {
      f.bouncesLeft--;
      f.vel = flatV(scale(addScaled(f.vel, back, -2 * dot(f.vel, back)), f.motion.restitution));
      if (len(f.vel) > 1e-9) f.lastForward = norm(f.vel);
      f.pos = at;
    } else {
      f.pos = at;
      f.stopped = true;
    }
  }
}

/**
 * Carrier-modifier channels for authoring: strengths that ask the root lexicon's modifiers for a
 * given value. Each takes a small weight of the carrier's energy (physics costs essence like any
 * concept); pass another weight where it should cost more.
 */
export const motion = {
  /** Gravity scale s: g x s (gravity's value is s - 1, its strength half that). */
  gravity: (s: number, weight = 0.01) => ({ concept: MOTION.gravity, weight, value: clamp((s - 1) / 2, -1, 1) }),
  thrust: (perSecond: number, weight = 0.01) => ({ concept: MOTION.thrust, weight, value: clamp(perSecond / 5, -1, 1) }),
  bounce: (n: number, weight = 0.01) => ({ concept: MOTION.bounce, weight, value: clamp(n / 16, 0, 1) }),
  /** Restitution r in [0, 1] (its neutral is 1, so its strength is r - 1). */
  restitution: (r: number, weight = 0.01) => ({ concept: MOTION.restitution, weight, value: clamp(r - 1, -1, 0) }),
  pierce: (n: number, weight = 0.01) => ({ concept: MOTION.pierce, weight, value: clamp(n / 16, 0, 1) }),
  homing: (radPerSecond: number, weight = 0.01) => ({ concept: MOTION.homing, weight, value: clamp(radPerSecond / 6, -1, 1) }),
  recall: (radPerSecond: number, weight = 0.01) => ({ concept: MOTION.recall, weight, value: clamp(radPerSecond / 6, -1, 1) }),
  jitter: (radPerSecond: number, weight = 0.01) => ({ concept: MOTION.jitter, weight, value: clamp(radPerSecond / 6, 0, 1) }),
};

/** Probe segments for `checkCarrierWorld`: one that should hit something, one that should not. */
export interface CarrierWorldProbe {
  region: Region;
  hitSegment: [Vec3, Vec3];
  missSegment: [Vec3, Vec3];
}

/**
 * Check what the kit relies on in a world: a probe hits along the hit segment and misses along the
 * miss segment; a hit has a known kind; a struck body passed back as ignored is not reported again
 * (piercing relies on this); locate, when present, returns a finite point or null.
 */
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
