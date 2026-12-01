/**
 * The reference adapter (specification Appendix B). A deliberately simple, fully specified world
 * used by the Performer test vectors, so another Performer implementation can be checked against
 * this one without reproducing any game:
 *
 * - 3D, z up, gravity (0, 0, -9.81), metres.
 * - Grounds ogmr.physical heat, kinetic and cohesion (quantities) and gravity (modifier), in that
 *   order; senses kinetic and liquid.
 * - deliver() absorbs `absorb[concept]` (default 1) of |amount|, for any region; it never fails.
 * - sense() returns the constant `sensed`, or `subjectSensed[id]` when it targets one struck body.
 * - Its carriers fly under its gravity and stop at their first contact (`ReferenceCarriers`). It
 *   realises no carrier modifiers. With `carriers: false` it moves no carriers at all.
 * - probe() hits the wall plane x = `wallX` (from the low-x side) and the ground plane z = 0 (from
 *   above), when the probe sphere touches it; the earliest hit wins, and the reported point is on
 *   the plane (the contact point), with the plane's normal.
 * - Optional spherical `bodies`: probes report them as bodies (kind body, with id) and skip ignored
 *   ones; locate() finds the nearest for ogmr.physical:creature, and returns `sourcePos` for null.
 *   probe() and locate() are the world's own: its carriers use probe(), and a carrier kit may use both.
 * - applyModifier() returns handles 1, 2, 3, ... and revokeModifier() accepts any handle.
 * Every port call, and every probe, is recorded in `log`, so the call sequence itself can be compared.
 */
import type { ConceptRef } from '../format/types.ts';
import type { Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, Hit, ModifierApplication, ModifierHandle, Receipt, Region, SenseQuery, WorldCapabilities } from './port.ts';
import { len, sub, type Vec3 } from '../util/vec.ts';

const P = (n: string): string => `ogmr.physical:${n}`;

type Probe = (from: Vec3, to: Vec3, radius: number, source?: unknown, ignore?: readonly unknown[]) => Hit | null;

/**
 * The simplest carriers a world can have: each flies under a constant gravity and stops at its first
 * contact. Each `step(dt)`: v += g dt, then the world probes from p to p + v dt; a hit stops the
 * carrier at the hit's point and is reported once. The reference world uses them; so do test worlds
 * that need carriers and nothing more.
 */
export class ReferenceCarriers {
  private readonly live = new Map<CarrierHandle, { pos: Vec3; vel: Vec3; radius: number; ignore: readonly unknown[]; source: unknown; contacts: Hit[]; stopped: boolean }>();
  private next = 1;
  private readonly gravity: Vec3;
  private readonly probe: Probe | null;

  constructor(gravity: Vec3, probe: Probe | null) {
    this.gravity = gravity;
    this.probe = probe;
  }

  launch(l: CarrierLaunch): CarrierHandle {
    const h = this.next++;
    this.live.set(h, { pos: [...l.pos], vel: [...l.vel], radius: l.bodyRadius, ignore: [...l.ignore], source: l.source, contacts: [], stopped: false });
    return h;
  }

  track(h: CarrierHandle): CarrierState | null {
    const c = this.live.get(h);
    if (!c) return null;
    const contacts = c.contacts;
    c.contacts = [];
    return { pos: [...c.pos], vel: [...c.vel], contacts, stopped: c.stopped };
  }

  release(h: CarrierHandle): void {
    this.live.delete(h);
  }

  step(dt: number): void {
    const g = this.gravity;
    for (const c of this.live.values()) {
      if (c.stopped) continue;
      const v1: Vec3 = [c.vel[0] + g[0] * dt, c.vel[1] + g[1] * dt, c.vel[2] + g[2] * dt];
      const p1: Vec3 = [c.pos[0] + v1[0] * dt, c.pos[1] + v1[1] * dt, c.pos[2] + v1[2] * dt];
      const hit = this.probe && len(sub(p1, c.pos)) > 1e-12 ? this.probe(c.pos, p1, c.radius, c.source, c.ignore) : null;
      c.vel = v1;
      if (hit) {
        c.pos = [...hit.point];
        c.contacts.push(hit);
        c.stopped = true;
      } else c.pos = p1;
    }
  }
}

export interface ReferenceOptions {
  wallX?: number;
  sensed?: number;
  absorb?: Record<string, number>;
  /** Spherical bodies (creatures): probes report them as bodies with their id; locate finds them. */
  bodies?: Array<{ id: number; center: Vec3; radius: number }>;
  /** Sensed value when a sense targets one struck body (by id); otherwise `sensed` applies. */
  subjectSensed?: Record<number, number>;
  /** Where the caster is (what locate returns for concept null). */
  sourcePos?: Vec3;
  /** false: the world moves no carriers (it has no launchCarrier). Default true. */
  carriers?: boolean;
}

export type ReferenceCall =
  | { call: 'deliver'; concept: string; amount: number; absorbed: number; center: Vec3; radius: number }
  | { call: 'sense'; concept: string; value: number }
  | { call: 'probe'; hit: boolean; kind?: string; id?: unknown }
  | { call: 'locate'; concept: string | null; found: boolean }
  | { call: 'apply'; concept: string; value: number; handle: number }
  | { call: 'revoke'; handle: number }
  | { call: 'launch'; handle: number; pos: Vec3; vel: Vec3 }
  | { call: 'release'; handle: number };

export class ReferenceAdapter implements Adapter {
  readonly gravity: Vec3 = [0, 0, -9.81];
  readonly wallX: number;
  readonly sensed: number;
  readonly absorb: Record<string, number>;
  readonly bodies: Array<{ id: number; center: Vec3; radius: number }>;
  readonly subjectSensed: Record<number, number>;
  readonly sourcePos: Vec3 | null;
  readonly carriers: ReferenceCarriers | null;
  readonly log: ReferenceCall[] = [];
  launchCarrier?: (l: CarrierLaunch) => CarrierHandle | null;
  trackCarrier?: (h: CarrierHandle) => CarrierState | null;
  releaseCarrier?: (h: CarrierHandle) => void;
  private nextHandle = 1;

  constructor(opts: ReferenceOptions = {}) {
    this.wallX = opts.wallX ?? 10;
    this.sensed = opts.sensed ?? 0;
    this.absorb = { [P('heat')]: 0.5, ...opts.absorb };
    this.bodies = opts.bodies ?? [];
    this.subjectSensed = opts.subjectSensed ?? {};
    this.sourcePos = opts.sourcePos ?? null;
    const carriers = opts.carriers === false ? null : new ReferenceCarriers(this.gravity, (a, b, r, s, i) => this.probe(a, b, r, s, i));
    this.carriers = carriers;
    if (carriers) {
      this.launchCarrier = (l) => {
        const handle = carriers.launch(l);
        this.log.push({ call: 'launch', handle, pos: [...l.pos], vel: [...l.vel] });
        return handle;
      };
      this.trackCarrier = (h) => carriers.track(h);
      this.releaseCarrier = (h) => {
        carriers.release(h);
        this.log.push({ call: 'release', handle: h });
      };
    }
  }

  /** Advance the world: move its carriers. */
  step(dt: number): void {
    this.carriers?.step(dt);
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'reference', dims: 3, metersPerUnit: 1,
      groundings: [P('heat'), P('kinetic'), P('cohesion'), P('gravity')].map((concept) => ({ concept, fidelity: 'native' as const })),
      senses: [P('kinetic'), P('liquid')],
    };
  }

  deliver(d: Delivery): Receipt {
    const absorbed = Math.abs(d.amount) * (this.absorb[d.concept] ?? 1);
    this.log.push({ call: 'deliver', concept: d.concept, amount: d.amount, absorbed, center: [...d.region.center], radius: d.region.radius });
    return { absorbed };
  }

  sense(q: SenseQuery): number {
    const value = typeof q.subject === 'number' && q.subject in this.subjectSensed ? this.subjectSensed[q.subject]! : this.sensed;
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
    // Bodies: the first touch of the probe sphere with a body sphere (bodies already inside are skipped).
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

  /** Concept null: the caster (`sourcePos`). Creatures: the nearest body whose sphere reaches into the region. */
  locate(q: { concept: ConceptRef | null; region: Region; ignore?: readonly unknown[] }): Vec3 | null {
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

  applyModifier(m: ModifierApplication): ModifierHandle {
    const handle = this.nextHandle++;
    this.log.push({ call: 'apply', concept: m.concept, value: m.value, handle });
    return handle;
  }

  revokeModifier(h: ModifierHandle): void {
    this.log.push({ call: 'revoke', handle: h });
  }
}
