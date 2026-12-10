/**
 * Stateful Live Interactive Game Sandbox Session (`viz/session.ts`).
 *
 * Replaces static replay-only traces with a real-time 30 Hz playable world session:
 * - Multiple overlapping casts can fly, trigger wards, and interact simultaneously.
 * - Live player controls: WASD movement, mouse aim, click-to-cast, Shift+Click spawn,
 *   world interactive actions, pause/step/slow-mo, and live custom Blueprint Magic casting.
 * - Streams compact live frames (world drawables, active carriers/emitters/modifiers/gates,
 *   fading trails & ripples, live Blueprint node execution pulses, metrics, and events) via SSE.
 */
import type { ServerResponse } from 'node:http';
import { randomBytes } from 'node:crypto';
import type { DomainKind } from '../harness/types.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { pin } from '../src/format/compose.ts';
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import { projectMagic } from '../src/format/magic.ts';
import type { Magic, ScopeUse } from '../src/format/types.ts';
import { Performer, type MagicRun, type PerformerEvent } from '../src/performer/performer.ts';
import { clamp } from '../src/util/math.ts';
import { norm, type Vec3 } from '../kits/vec.ts';
import { makeSpatialLocus, type SpatialLocus } from '../kits/spatial.ts';
import type { KinematicWorld } from '../worlds/kinematic/world.ts';
import type { OccultWorld } from '../worlds/occult/world.ts';
import type { RapierWorld } from '../worlds/rapier/world.ts';
import type { RigidWorld } from '../worlds/rigid2d/world.ts';
import { TILE, type RpgWorld } from '../worlds/rpg/world.ts';
import { CELL, SAND, SandWorld, WATER } from '../worlds/sand/world.ts';
import type { SocialWorld } from '../worlds/social/world.ts';
import type { VoxelWorld } from '../worlds/voxel/world.ts';
import type { Scene } from '../worlds/scenes.ts';
import { createWorld, WORLD_META } from './catalogue.ts';
import { lookOf, type Drawable, type Panel, type WorldLook } from './draw.ts';

interface LiveRipple {
  t: number;
  ttl: number;
  pos: Vec3;
  radius: number;
  kind: 'emit' | 'contact' | 'fire' | 'join' | 'spawn' | 'modulate';
  concept?: string;
  sign?: number;
  label?: string;
}

interface LiveEventLog {
  t: number;
  run: number;
  type: string;
  detail: string;
  instance?: number;
  node?: number;
}

interface ActiveRunEntry {
  run: MagicRun<unknown>;
  magic: Magic;
  startedAt: number;
  finishedAt?: number;
}

export interface LiveFramePacket {
  sessionId: string;
  world: string;
  domain: DomainKind;
  t: number;
  paused: boolean;
  timeScale: number;
  panels: Panel[];
  key: Array<[string, string]>;
  actions: Array<{ id: string; label: string; description?: string }>;
  caster: {
    pos?: Vec3;
    forward?: Vec3;
    actorId?: string;
  };
  draw: Drawable[];
  view: {
    carriers: Array<{ id: number; run: number; instance: number; node: number; pos?: Vec3; actorId?: string; radius: number; trail?: Vec3[]; concept?: string }>;
    emitters: Array<{ id: number; run: number; instance: number; node: number; pos?: Vec3; forward?: Vec3; actorId?: string; radius: number; coneCos: number; parts: unknown[]; progress: number }>;
    modifiers: Array<{ id: number; run: number; instance: number; node: number; pos?: Vec3; forward?: Vec3; actorId?: string; radius: number; coneCos: number; concept: string; strength: number }>;
    gates: Array<{ id: number; run: number; instance: number; node: number; pos?: Vec3; forward?: Vec3; actorId?: string; radius: number; coneCos: number; trigger: string; ready: number }>;
    joins: Array<{ run: number; instance: number; pos?: Vec3; actorId?: string; arrivals: number; held: number }>;
  };
  ripples: Array<{ age: number; ttl: number; pos: Vec3; radius: number; kind: string; concept?: string; sign?: number; label?: string }>;
  /** Active node pulses for highlighting live execution inside the Blueprint Node Editor! */
  pulses: Array<{ key: string; defKey: string; kind: string; intensity: number }>;
  metrics: Record<string, number>;
  baselineMetrics: Record<string, number>;
  stats: {
    activeRuns: number;
    totalCasts: number;
    delivered: Record<string, number>;
    net: Record<string, number>;
    dissipated: Record<string, number>;
    held: number;
    maxImbalance: number;
  };
  events: LiveEventLog[];
}

function locusPoint(locus: unknown, coords?: Record<string, [number, number, number]>): { pos?: Vec3; forward?: Vec3; actorId?: string } {
  if (!locus || typeof locus !== 'object') return {};
  const sp = locus as Partial<SpatialLocus>;
  if (Array.isArray(sp.pos) && sp.pos.length === 3) {
    return { pos: [sp.pos[0], sp.pos[1], sp.pos[2]], ...(Array.isArray(sp.forward) && sp.forward.length === 3 ? { forward: [sp.forward[0], sp.forward[1], sp.forward[2]] } : {}) };
  }
  const g = locus as { actorId?: string; entityId?: string };
  const id = g.actorId ?? g.entityId;
  if (id && coords?.[id]) return { pos: coords[id], actorId: id };
  return id ? { actorId: id } : {};
}

function topConceptOfNode(m: Magic, instance: number, nodeIdx: number): string | undefined {
  const inst = m.instances[instance];
  const def = inst ? m.defs[inst.spell] : undefined;
  const n = def?.nodes[nodeIdx];
  if (!n) return undefined;
  if (n.role === 'emit' || n.role === 'modulate') return n.channels[0]?.concept;
  if (n.role === 'propagate') {
    const e = def?.edges.find((x) => x.from === nodeIdx);
    if (e) return topConceptOfNode(m, instance, e.to);
    return n.modifiers[0]?.concept;
  }
  if (n.role === 'gate') return n.sensor ?? undefined;
  return undefined;
}

const IMPORTANT_EVENTS = new Set([
  'activate', 'carrier-spawn', 'carrier-contact', 'carrier-end', 'fire', 'modifier-apply', 'modifier-revoke', 'join', 'done', 'cancel',
]);

export class LiveSession {
  readonly id: string;
  private readonly reg: LexiconRegistry;
  worldId: string;
  scene!: Scene<any, any>;
  look!: WorldLook;
  performer!: Performer<unknown>;
  runs: ActiveRunEntry[] = [];
  paused = false;
  timeScale = 1;
  t = 0;
  totalCasts = 0;
  lastTouched = Date.now();

  casterPos: Vec3 = [3.9, 9, 0];
  casterForward: Vec3 = [1, 0, 0];
  casterNormal: Vec3 = [0, 0, 1];
  casterDims: 2 | 3 = 2;
  casterActorId = 'tavern';

  private baselineMetrics: Record<string, number> = {};
  private cumDelivered = new Map<string, number>();
  private cumNet = new Map<string, number>();
  private cumDissipated = new Map<string, number>();
  private maxImbalance = 0;
  private trails = new Map<string, Vec3[]>();
  private ripples: LiveRipple[] = [];
  private pulses = new Map<string, { defKey: string; kind: string; at: number }>();
  private events: LiveEventLog[] = [];
  private subscribers = new Set<ServerResponse>();
  private runById = new Map<number, ActiveRunEntry>();
  private pendingMagic: Magic | null = null;
  private timer: ReturnType<typeof setInterval> | null = null;

  get subscriberCount(): number {
    return this.subscribers.size;
  }

  constructor(id: string, reg: LexiconRegistry, worldId = 'rpg') {
    this.id = id;
    this.reg = reg;
    this.worldId = worldId;
    this.initWorld(worldId);
  }

  private initWorld(worldId: string): void {
    this.scene?.dispose?.();
    const sc = createWorld(worldId) ?? createWorld('rpg')!;
    this.worldId = sc.id;
    this.scene = sc;
    this.look = lookOf(sc);
    this.runs = [];
    this.runById.clear();
    this.t = 0;
    this.totalCasts = 0;
    this.cumDelivered.clear();
    this.cumNet.clear();
    this.cumDissipated.clear();
    this.maxImbalance = 0;
    this.trails.clear();
    this.ripples = [];
    this.pulses.clear();
    this.events = [];
    this.baselineMetrics = sc.metrics();

    // Initialize default live caster locus from the scene's own default cast
    const defCast = sc.cast(300);
    const l = defCast.locus as Partial<SpatialLocus> & { actorId?: string; entityId?: string };
    if (Array.isArray(l?.pos) && l.pos.length === 3) {
      this.casterPos = [l.pos[0], l.pos[1], l.pos[2]];
      this.casterForward = Array.isArray(l.forward) ? norm([l.forward[0], l.forward[1], l.forward[2]]) : [1, 0, 0];
      this.casterNormal = Array.isArray(l.normal) ? norm([l.normal[0], l.normal[1], l.normal[2]]) : [0, 0, 1];
      this.casterDims = sc.domain === 'spatial-3d' ? 3 : 2;
      this.casterActorId = '';
    } else {
      this.casterActorId = l?.actorId ?? l?.entityId ?? (worldId === 'social' ? 'tavern' : 'chalice');
    }

    this.performer = new Performer<unknown>({
      registry: this.reg,
      adapter: sc.adapter,
      limits: { maxDuration: 60 },
      onEvent: (ev) => this.onPerformerEvent(ev),
    });
  }

  private onPerformerEvent(ev: PerformerEvent<unknown>): void {
    const entry = this.runById.get(ev.run);
    const magic = entry?.magic ?? this.pendingMagic;
    const coords = this.look.nodeCoords?.();
    const pt = locusPoint(ev.locus, coords);

    if (magic && ev.instance !== undefined && ev.node !== undefined) {
      const inst = magic.instances[ev.instance];
      const defIdx = inst?.spell ?? 0;
      const key = `${ev.instance}:${ev.node}`;
      const defKey = `${defIdx}:${ev.node}`;
      this.pulses.set(key, { defKey, kind: ev.type, at: this.t });
    } else if (magic && ev.instance !== undefined) {
      const inst = magic.instances[ev.instance];
      const defIdx = inst?.spell ?? 0;
      this.pulses.set(`i:${ev.instance}`, { defKey: `d:${defIdx}`, kind: ev.type, at: this.t });
    }

    if (pt.pos && magic) {
      if (ev.type === 'activate' && ev.role === 'emit' && ev.instance !== undefined && ev.node !== undefined) {
        const inst = magic.instances[ev.instance];
        const n = inst ? magic.defs[inst.spell]?.nodes[ev.node] : undefined;
        const r = n && 'scope' in n && typeof n.scope?.args?.radius === 'number' ? n.scope.args.radius : 1.2;
        const ch0 = n?.role === 'emit' ? n.channels[0] : undefined;
        this.ripples.push({
          t: this.t,
          ttl: 0.55,
          pos: pt.pos,
          radius: this.scene.domain === 'graph-0d' ? 0.09 : r,
          kind: 'emit',
          ...(ch0 ? { concept: ch0.concept, sign: ch0.value } : {}),
        });
      } else if (ev.type === 'carrier-contact') {
        this.ripples.push({ t: this.t, ttl: 0.45, pos: pt.pos, radius: this.scene.domain === 'graph-0d' ? 0.07 : 0.7, kind: 'contact', label: ev.detail });
      } else if (ev.type === 'fire') {
        this.ripples.push({ t: this.t, ttl: 0.5, pos: pt.pos, radius: this.scene.domain === 'graph-0d' ? 0.08 : 1.1, kind: 'fire' });
      } else if (ev.type === 'join') {
        this.ripples.push({ t: this.t, ttl: 0.75, pos: pt.pos, radius: this.scene.domain === 'graph-0d' ? 0.11 : 1.8, kind: 'join', label: 'JOIN' });
      } else if (ev.type === 'modifier-apply') {
        this.ripples.push({ t: this.t, ttl: 0.5, pos: pt.pos, radius: this.scene.domain === 'graph-0d' ? 0.1 : 1.6, kind: 'modulate' });
      }
    }

    if (IMPORTANT_EVENTS.has(ev.type)) {
      const detail =
        ev.type === 'activate' ? `${ev.role ?? ''} (${(ev.flux ?? 0).toFixed(0)} flux)`
        : ev.type === 'carrier-contact' ? `hit ${ev.detail ?? 'target'}${pt.actorId ? ` @${pt.actorId}` : ''}`
        : ev.type === 'carrier-end' ? `ended (${ev.detail ?? ''})`
        : ev.type === 'join' ? `all-join fired (${(ev.flux ?? 0).toFixed(0)} flux)`
        : ev.detail ?? '';
      this.events.push({
        t: this.t,
        run: ev.run,
        type: ev.type,
        detail,
        ...(ev.instance !== undefined ? { instance: ev.instance } : {}),
        ...(ev.node !== undefined ? { node: ev.node } : {}),
      });
      if (this.events.length > 45) this.events.splice(0, this.events.length - 45);
    }
  }

  private ensureLoop(): void {
    if (this.timer) return;
    this.timer = setInterval(() => {
      if (this.subscribers.size === 0) {
        this.stopLoop();
        return;
      }
      if (!this.paused) {
        this.stepInternal((1 / 30) * this.timeScale);
      }
      this.broadcast();
    }, 33);
  }

  private stopLoop(): void {
    if (this.timer) {
      clearInterval(this.timer);
      this.timer = null;
    }
  }

  addSubscriber(res: ServerResponse): void {
    this.lastTouched = Date.now();
    this.subscribers.add(res);
    this.sendPacket(res, this.buildFrame());
    this.ensureLoop();
  }

  removeSubscriber(res: ServerResponse): void {
    this.subscribers.delete(res);
    if (this.subscribers.size === 0) this.stopLoop();
  }

  private safeWrite(res: ServerResponse, payload: string): void {
    if (res.writableEnded || res.destroyed) {
      this.subscribers.delete(res);
      return;
    }
    try {
      res.write(payload);
    } catch {
      this.subscribers.delete(res);
    }
  }

  private sendPacket(res: ServerResponse, frame: LiveFramePacket): void {
    this.safeWrite(res, `data: ${JSON.stringify(frame)}\n\n`);
  }

  broadcast(): void {
    if (this.subscribers.size === 0) return;
    const frame = this.buildFrame();
    const payload = `data: ${JSON.stringify(frame)}\n\n`;
    for (const res of [...this.subscribers]) this.safeWrite(res, payload);
  }

  private stepInternal(dt: number): void {
    if (!(dt > 0)) return;
    const subSteps = dt > 1 / 25 ? 2 : 1;
    const h = dt / subSteps;
    for (let s = 0; s < subSteps; s++) {
      try {
        this.performer.tick(h);
        this.scene.step(h);
      } catch {
        // Never kill the live session timer on a weird world state
      }
      this.t += h;
    }

    // Sync RPG caster entity position if pushed by a spell!
    if (this.worldId === 'rpg') {
      const w = this.scene.world as RpgWorld;
      const c = w.entities.find((e) => e.name === 'caster');
      if (c && c.hp > 0) {
        this.casterPos = [c.x * TILE, c.y * TILE, 0];
      }
    }

    // Record live projectile trails & archive finished runs
    const coords = this.look.nodeCoords?.();
    const liveCarrierKeys = new Set<string>();
    for (const entry of this.runs) {
      const view = entry.run.view();
      for (const c of view.carriers) {
        const key = `${entry.run.id}:${c.id}`;
        liveCarrierKeys.add(key);
        const pt = locusPoint(c.locus, coords);
        if (pt.pos) {
          let tr = this.trails.get(key);
          if (!tr) this.trails.set(key, (tr = []));
          const last = tr.at(-1);
          if (!last || Math.hypot(pt.pos[0] - last[0], pt.pos[1] - last[1], pt.pos[2] - last[2]) > 0.04) {
            tr.push(pt.pos);
            if (tr.length > 26) tr.shift();
          }
        }
      }
      this.maxImbalance = Math.max(this.maxImbalance, entry.run.maxImbalance);
      if (entry.run.done && entry.finishedAt === undefined) {
        entry.finishedAt = this.t;
        for (const [k, v] of entry.run.ledger.delivered) this.cumDelivered.set(k, (this.cumDelivered.get(k) ?? 0) + v);
        for (const [k, v] of entry.run.ledger.net) this.cumNet.set(k, (this.cumNet.get(k) ?? 0) + v);
        for (const [k, v] of entry.run.ledger.dissipated) this.cumDissipated.set(k, (this.cumDissipated.get(k) ?? 0) + v);
      }
    }
    for (const k of [...this.trails.keys()]) {
      if (!liveCarrierKeys.has(k)) this.trails.delete(k);
    }
    this.runs = this.runs.filter((r) => r.finishedAt === undefined || this.t - r.finishedAt < 0.2);
    for (const [id, r] of [...this.runById.entries()]) {
      if (r.finishedAt !== undefined && this.t - r.finishedAt >= 1.5) this.runById.delete(id);
    }

    // Expire ripples and pulses
    this.ripples = this.ripples.filter((r) => this.t - r.t < r.ttl);
    for (const [k, p] of [...this.pulses.entries()]) {
      if (this.t - p.at > 0.65) this.pulses.delete(k);
    }
  }

  cast(rawMagic: unknown, opts: { budget?: number; aimPos?: [number, number]; panelIdx?: number; actorId?: string } = {}): { ok: boolean; runId?: number; error?: string; magic?: Magic } {
    this.lastTouched = Date.now();
    try {
      const budget = clamp(Number(opts.budget ?? 300), 10, 5000);
      const pinned = pin(projectMagic(rawMagic, this.reg), this.reg);

      let locus: unknown;
      let source: unknown;
      if (this.scene.domain === 'graph-0d') {
        const targetId = opts.actorId || this.casterActorId || (this.worldId === 'social' ? 'tavern' : 'chalice');
        this.casterActorId = targetId;
        locus = this.worldId === 'social'
          ? { actorId: targetId, topic: 'live-cast' }
          : { entityId: targetId, mark: 'live-rite' };
      } else {
        if (opts.aimPos && Array.isArray(opts.aimPos) && opts.aimPos.length === 2) {
          this.aimAtPanel(opts.aimPos[0], opts.aimPos[1], opts.panelIdx ?? 0);
        }
        locus = makeSpatialLocus(this.casterPos, this.casterForward, this.casterNormal, this.casterDims);
        if (this.worldId === 'rpg') {
          const c = (this.scene.world as RpgWorld).entities.find((e) => e.name === 'caster');
          if (c) source = c.id;
        }
      }

      // Provide canonical magic before perform() so t=0 activations generate ripples & Blueprint pulses!
      const canon = canonicalizeMagic(pinned, this.reg);
      let run: MagicRun<unknown>;
      this.pendingMagic = canon;
      try {
        run = this.performer.perform(canon, { locus, budget, ...(source !== undefined ? { source } : {}) });
      } finally {
        this.pendingMagic = null;
      }
      const entry: ActiveRunEntry = { run, magic: run.magic, startedAt: this.t };
      this.runs.push(entry);
      this.runById.set(run.id, entry);
      this.totalCasts++;
      this.maxImbalance = Math.max(this.maxImbalance, run.maxImbalance);

      // Pulse entry instances immediately so Blueprint lights up even for instant emits
      run.magic.instances.forEach((inst, i) => {
        if ((run.magic.entry[i] ?? 0) > 1e-6) {
          const def = run.magic.defs[inst.spell];
          def?.entry.forEach((w, ni) => {
            if (w > 1e-6) this.pulses.set(`${i}:${ni}`, { defKey: `${inst.spell}:${ni}`, kind: 'activate', at: this.t });
          });
        }
      });

      // If the cast finished instantaneously at t=0, record its ledger immediately
      if (run.done) {
        entry.finishedAt = this.t;
        for (const [k, v] of run.ledger.delivered) this.cumDelivered.set(k, (this.cumDelivered.get(k) ?? 0) + v);
        for (const [k, v] of run.ledger.net) this.cumNet.set(k, (this.cumNet.get(k) ?? 0) + v);
        for (const [k, v] of run.ledger.dissipated) this.cumDissipated.set(k, (this.cumDissipated.get(k) ?? 0) + v);
      }

      this.broadcast();
      return { ok: true, runId: run.id, magic: run.magic };
    } catch (e) {
      return { ok: false, error: String(e) };
    }
  }

  aimAtPanel(u: number, v: number, panelIdx = 0): void {
    const panel = this.look.panels[panelIdx] ?? this.look.panels[0];
    if (!panel || panel.isGraph) return;
    const target: [number, number, number] = [this.casterPos[0], this.casterPos[1], this.casterPos[2]];
    target[panel.u] = u;
    target[panel.v] = v;
    const diff: Vec3 = [target[0] - this.casterPos[0], target[1] - this.casterPos[1], target[2] - this.casterPos[2]];
    if (Math.hypot(diff[0], diff[1], diff[2]) > 1e-4) {
      this.casterForward = norm(diff);
    }
  }

  moveCaster(du: number, dv: number, panelIdx = 0): void {
    this.lastTouched = Date.now();
    const panel = this.look.panels[panelIdx] ?? this.look.panels[0];
    if (!panel || panel.isGraph) return;
    const [u0, u1, v0, v1] = panel.bounds;
    const next: [number, number, number] = [this.casterPos[0], this.casterPos[1], this.casterPos[2]];
    next[panel.u] = clamp(next[panel.u] + du, u0 + 0.5, u1 - 0.5);
    next[panel.v] = clamp(next[panel.v] + dv, v0 + 0.5, v1 - 0.5);
    this.casterPos = next;

    if (this.worldId === 'rpg') {
      const w = this.scene.world as RpgWorld;
      const c = w.entities.find((e) => e.name === 'caster');
      if (c && c.hp > 0) {
        const tx = clamp(next[0] / TILE, 0.8, w.w - 0.8);
        const ty = clamp(next[1] / TILE, 0.8, w.h - 0.8);
        if (!w.walls.has(`${Math.floor(tx)},${Math.floor(ty)}`)) {
          c.x = tx;
          c.y = ty;
        }
        this.casterPos = [c.x * TILE, c.y * TILE, 0];
      }
    }
    this.broadcast();
  }

  spawnAt(u: number, v: number, panelIdx = 0): void {
    this.lastTouched = Date.now();
    const panel = this.look.panels[panelIdx] ?? this.look.panels[0];
    if (!panel) return;
    if (this.worldId === 'rpg') {
      const w = this.scene.world as RpgWorld;
      const tx = clamp(u / TILE, 1, w.w - 1);
      const ty = clamp(v / TILE, 1, w.h - 1);
      w.addEntity('goblin', tx, ty, 260, { x: this.casterPos[0] / TILE, y: this.casterPos[1] / TILE });
      this.ripples.push({ t: this.t, ttl: 0.45, pos: [tx * TILE, ty * TILE, 0], radius: 1.2, kind: 'spawn', label: '+Goblin' });
    } else if (this.worldId === 'rigid2d') {
      const w = this.scene.world as RigidWorld;
      const x = clamp(u, 0.5, w.width - 0.5);
      const y = clamp(v, 0.4, 8.5);
      w.addBody(x, y, 0.3, 18);
      this.ripples.push({ t: this.t, ttl: 0.45, pos: [x, y, 0], radius: 0.8, kind: 'spawn', label: '+Crate' });
    } else if (this.worldId === 'sand') {
      const w = this.scene.world as SandWorld;
      const gx = clamp(Math.floor(u / CELL), 2, w.w - 3);
      const gy = clamp(Math.floor(v / CELL), 2, w.h - 3);
      const mat = this.t % 2 < 1 ? SAND : WATER;
      w.fill(gx - 2, gy - 2, gx + 2, gy + 2, mat);
      this.ripples.push({ t: this.t, ttl: 0.4, pos: [u, v, 0], radius: 0.8, kind: 'spawn', label: mat === SAND ? '+Sand' : '+Water' });
    } else if (this.worldId === 'kinematic3d') {
      const w = this.scene.world as KinematicWorld;
      const pos: [number, number, number] = [10, 0, 1];
      pos[panel.u] = u;
      pos[panel.v] = v;
      w.add(pos);
      this.ripples.push({ t: this.t, ttl: 0.45, pos, radius: 0.8, kind: 'spawn', label: '+Mass' });
    } else if (this.worldId === 'rapier3d') {
      const w = this.scene.world as RapierWorld;
      const pos: [number, number, number] = [10, 0, 1.5];
      pos[panel.u] = clamp(u, -2, 22);
      pos[panel.v] = clamp(v, panel.v === 2 ? 0.6 : -5, panel.v === 2 ? 6.5 : 5);
      w.addBox(pos, 0.45);
      this.ripples.push({ t: this.t, ttl: 0.45, pos, radius: 0.9, kind: 'spawn', label: '+Crate' });
    } else if (this.worldId === 'voxel3d') {
      const w = this.scene.world as VoxelWorld;
      const pos: [number, number, number] = [8, 3, 5];
      pos[panel.u] = clamp(u, 1, w.nx - 2);
      pos[panel.v] = clamp(v, 1, (panel.v === 2 ? w.nz : w.ny) - 2);
      w.addMob(pos, 180);
      this.ripples.push({ t: this.t, ttl: 0.45, pos, radius: 0.9, kind: 'spawn', label: '+Mob' });
    } else if (this.worldId === 'social') {
      const a = (this.scene.world as SocialWorld).recruitInformant();
      this.ripples.push({ t: this.t, ttl: 0.55, pos: [a.hint[0], 1 - a.hint[1], 0], radius: 0.08, kind: 'spawn', label: `+${a.name}` });
    } else if (this.worldId === 'occult') {
      const e = (this.scene.world as OccultWorld).inscribeSigil();
      this.ripples.push({ t: this.t, ttl: 0.55, pos: [e.hint[0], 1 - e.hint[1], 0], radius: 0.08, kind: 'spawn', label: `+${e.name}` });
    }
    this.broadcast();
  }

  control(cmd: Record<string, unknown>): { ok: boolean } {
    this.lastTouched = Date.now();
    const action = String(cmd.action ?? '');
    if (action === 'pause') {
      this.paused = Boolean(cmd.value);
    } else if (action === 'step') {
      this.paused = true;
      this.stepInternal((1 / 30) * this.timeScale);
    } else if (action === 'speed') {
      this.timeScale = clamp(Number(cmd.value ?? 1), 0.1, 3);
    } else if (action === 'reset') {
      this.initWorld(this.worldId);
    } else if (action === 'switch-world' && typeof cmd.world === 'string') {
      this.initWorld(cmd.world);
    } else if (action === 'world-action' && typeof cmd.id === 'string') {
      this.scene.act?.(cmd.id);
    } else if (action === 'move') {
      this.moveCaster(Number(cmd.du ?? 0), Number(cmd.dv ?? 0), Number(cmd.panel ?? 0));
      return { ok: true };
    } else if (action === 'aim') {
      this.aimAtPanel(Number(cmd.u ?? 0), Number(cmd.v ?? 0), Number(cmd.panel ?? 0));
    } else if (action === 'select-actor' && typeof cmd.actorId === 'string') {
      this.casterActorId = cmd.actorId;
    } else if (action === 'spawn') {
      this.spawnAt(Number(cmd.u ?? 0), Number(cmd.v ?? 0), Number(cmd.panel ?? 0));
      return { ok: true };
    } else if (action === 'cancel-all') {
      for (const r of this.runs) {
        if (!r.run.done) this.performer.cancel(r.run);
      }
    }
    this.broadcast();
    return { ok: true };
  }

  buildFrame(): LiveFramePacket {
    const coords = this.look.nodeCoords?.();
    const scopeMetrics = (sc?: ScopeUse) => ({
      radius: typeof sc?.args?.radius === 'number' ? sc.args.radius : typeof sc?.args?.bodyRadius === 'number' ? sc.args.bodyRadius : 0.25,
      coneCos: typeof sc?.args?.coneCos === 'number' ? sc.args.coneCos : -1,
    });

    const carriers: LiveFramePacket['view']['carriers'] = [];
    const emitters: LiveFramePacket['view']['emitters'] = [];
    const modifiers: LiveFramePacket['view']['modifiers'] = [];
    const gates: LiveFramePacket['view']['gates'] = [];
    const joins: LiveFramePacket['view']['joins'] = [];

    const delivered = new Map(this.cumDelivered);
    const net = new Map(this.cumNet);
    const dissipated = new Map(this.cumDissipated);
    let held = 0;
    let activeRuns = 0;

    for (const entry of this.runs) {
      if (!entry.run.done) {
        activeRuns++;
        held += entry.run.held();
        for (const [k, v] of entry.run.ledger.delivered) delivered.set(k, (delivered.get(k) ?? 0) + v);
        for (const [k, v] of entry.run.ledger.net) net.set(k, (net.get(k) ?? 0) + v);
        for (const [k, v] of entry.run.ledger.dissipated) dissipated.set(k, (dissipated.get(k) ?? 0) + v);
      }
      const v = entry.run.view();
      for (const c of v.carriers) {
        const def = entry.magic.defs[entry.magic.instances[c.instance]!.spell];
        const n = def?.nodes[c.node];
        const sc = n && 'scope' in n ? n.scope : undefined;
        const pt = locusPoint(c.locus, coords);
        carriers.push({
          id: c.id,
          run: entry.run.id,
          instance: c.instance,
          node: c.node,
          radius: typeof sc?.args?.bodyRadius === 'number' ? sc.args.bodyRadius : 0.16,
          trail: this.trails.get(`${entry.run.id}:${c.id}`),
          concept: topConceptOfNode(entry.magic, c.instance, c.node),
          ...pt,
        });
      }
      for (const em of v.emitters) {
        emitters.push({
          id: em.id, run: entry.run.id, instance: em.instance, node: em.node,
          parts: em.parts, progress: em.progress, ...scopeMetrics(em.scope), ...locusPoint(em.locus, coords),
        });
      }
      for (const m of v.modifiers) {
        modifiers.push({
          id: m.id, run: entry.run.id, instance: m.instance, node: m.node,
          concept: m.concept, strength: m.strength, ...scopeMetrics(m.scope), ...locusPoint(m.locus, coords),
        });
      }
      for (const g of v.gates) {
        gates.push({
          id: g.id, run: entry.run.id, instance: g.instance, node: g.node,
          trigger: g.trigger, ready: g.ready, ...scopeMetrics(g.scope), ...locusPoint(g.locus, coords),
        });
      }
      for (const j of v.joins) {
        joins.push({
          run: entry.run.id, instance: j.instance, arrivals: j.arrivals, held: j.held, ...locusPoint(j.locus, coords),
        });
      }
    }

    const meta = WORLD_META.find((w) => w.id === this.worldId);
    return {
      sessionId: this.id,
      world: this.worldId,
      domain: this.scene.domain,
      t: this.t,
      paused: this.paused,
      timeScale: this.timeScale,
      panels: this.look.panels,
      key: this.look.key,
      actions: [...(meta?.actions ?? [])],
      caster: this.scene.domain === 'graph-0d'
        ? { actorId: this.casterActorId }
        : { pos: this.casterPos, forward: this.casterForward },
      draw: this.look.draw(),
      view: { carriers, emitters, modifiers, gates, joins },
      ripples: this.ripples.map((r) => ({
        age: Math.max(0, this.t - r.t),
        ttl: r.ttl,
        pos: r.pos,
        radius: r.radius,
        kind: r.kind,
        ...(r.concept ? { concept: r.concept } : {}),
        ...(r.sign !== undefined ? { sign: r.sign } : {}),
        ...(r.label ? { label: r.label } : {}),
      })),
      pulses: [...this.pulses.entries()].map(([key, p]) => ({
        key,
        defKey: p.defKey,
        kind: p.kind,
        intensity: clamp(1 - (this.t - p.at) / 0.65, 0, 1),
      })),
      metrics: this.scene.metrics(),
      baselineMetrics: this.baselineMetrics,
      stats: {
        activeRuns,
        totalCasts: this.totalCasts,
        delivered: Object.fromEntries(delivered),
        net: Object.fromEntries(net),
        dissipated: Object.fromEntries(dissipated),
        held,
        maxImbalance: this.maxImbalance,
      },
      events: this.events.slice(-24),
    };
  }

  dispose(): void {
    this.stopLoop();
    for (const res of this.subscribers) {
      if (!res.writableEnded) res.end();
    }
    this.subscribers.clear();
    this.scene?.dispose?.();
  }
}

export class SessionManager {
  private readonly reg: LexiconRegistry;
  private readonly sessions = new Map<string, LiveSession>();
  private readonly gcTimer: ReturnType<typeof setInterval>;
  private readonly maxSessions = 32;

  constructor(reg: LexiconRegistry) {
    this.reg = reg;
    this.gcTimer = setInterval(() => {
      const now = Date.now();
      for (const [id, s] of [...this.sessions.entries()]) {
        // Never GC an actively subscribed session; quickly reclaim disconnected ones (90s TTL).
        if (s.subscriberCount > 0) continue;
        if (now - s.lastTouched > 90_000) {
          s.dispose();
          this.sessions.delete(id);
        }
      }
    }, 30_000);
    this.gcTimer.unref?.();
  }

  create(worldId = 'rpg'): LiveSession {
    if (this.sessions.size >= this.maxSessions) {
      let oldest: [string, LiveSession] | null = null;
      for (const entry of this.sessions.entries()) {
        if (entry[1].subscriberCount === 0 && (!oldest || entry[1].lastTouched < oldest[1].lastTouched)) oldest = entry;
      }
      const victim = oldest ?? this.sessions.entries().next().value;
      if (victim) {
        victim[1].dispose();
        this.sessions.delete(victim[0]);
      }
    }
    const id = randomBytes(6).toString('hex');
    const s = new LiveSession(id, this.reg, worldId);
    this.sessions.set(id, s);
    return s;
  }

  get(id: string): LiveSession | undefined {
    return this.sessions.get(id);
  }

  remove(id: string): void {
    const s = this.sessions.get(id);
    if (s) {
      s.dispose();
      this.sessions.delete(id);
    }
  }

  disposeAll(): void {
    clearInterval(this.gcTimer);
    for (const s of this.sessions.values()) s.dispose();
    this.sessions.clear();
  }
}
