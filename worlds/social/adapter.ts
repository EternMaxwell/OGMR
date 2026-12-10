/**
 * Thin 0D OGMR Adapter for `SocialWorld` (`worlds/social/adapter.ts`).
 *
 * Implements `Adapter<SocialLocus>` with ZERO coordinates or vectors:
 * - Scopes: `direct`, `hops`, `faction`, `broadcast`, `rumor-spread`
 * - M2 billing: `applyModifier` returns `costScale = affectedActors` (1 for direct, 3-4 for faction, 12 for broadcast)
 * - P3 propagation: `rumor-spread` threads traverse trust edges, modified by `viral`, `stealth`, `faction-bias`, `echo`
 * - 0D `mergeLoci`: finds the highest-centrality common neighbour (or highest-weight actor) for `join: 'all'`
 */
import type { ConceptRef, ScopeUse } from '../../src/format/types.ts';
import type {
  Adapter, CarrierContact, CarrierHandle, CarrierLaunch, CarrierState, Delivery,
  ModifierApplication, ModifierHandle, ModifierResult, Receipt, ResolvedAspect, SenseQuery,
  WorldCapabilities,
} from '../../src/performer/port.ts';
import { clamp } from '../../src/util/math.ts';
import { Rng } from '../../src/util/prng.ts';
import type { SocialActor, SocialWorld } from './world.ts';

const S = (n: string): ConceptRef => `ogmr.social:${n}`;

export const SOCIAL_SIGNALS: ConceptRef[] = [
  S('attention'), S('trust'), S('fear'), S('rumor'), S('reputation'), S('influence'),
];

export const SOCIAL_SCOPES: ConceptRef[] = [
  S('direct'), S('hops'), S('faction'), S('broadcast'), S('rumor-spread'),
];

export const SOCIAL_ASPECTS: ConceptRef[] = [
  S('viral'), S('stealth'), S('faction-bias'), S('echo'), S('amplify'),
];

/** Pure 0D social locus: an actor identifier (no positions, no velocities, no vectors). */
export interface SocialLocus {
  actorId: string;
  fromActor?: string;
  topic?: string;
}

interface RumorThread {
  id: number;
  currentId: string;
  fromId: string;
  nextId: string | null;
  topic?: string;
  hopDelay: number;
  timer: number;
  hopsLeft: number;
  minTrust: number;
  stealth: number;
  factionBias: number;
  echoLeft: number;
  visited: Set<string>;
  contacts: CarrierContact<SocialLocus>[];
  stopped: boolean;
  rng: Rng;
}

type SignalKey = 'attention' | 'trust' | 'fear' | 'rumor' | 'reputation' | 'influence';

const SIGNAL_MAP: Record<ConceptRef, { key: SignalKey; min: number; max: number }> = {
  [S('attention')]: { key: 'attention', min: 0, max: 200 },
  [S('trust')]: { key: 'trust', min: -100, max: 100 },
  [S('fear')]: { key: 'fear', min: 0, max: 200 },
  [S('rumor')]: { key: 'rumor', min: 0, max: 200 },
  [S('reputation')]: { key: 'reputation', min: -100, max: 100 },
  [S('influence')]: { key: 'influence', min: 0, max: 200 },
};

export class SocialAdapter implements Adapter<SocialLocus> {
  private readonly world: SocialWorld;
  private readonly seed: number;
  private readonly threads = new Map<CarrierHandle, RumorThread>();
  private readonly mods = new Map<ModifierHandle, { kind: 'silence' | 'amplify'; actors: SocialActor[] }>();
  private nextHandle = 1;

  constructor(world: SocialWorld, seed = 1) {
    this.world = world;
    this.seed = seed;
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'social-0d',
      groundings: [
        ...SOCIAL_SIGNALS.map((concept) => ({ concept, fidelity: 'native' as const })),
        { concept: S('silence'), fidelity: 'native' as const },
        { concept: S('amplify'), fidelity: 'native' as const },
      ],
      senses: [...SOCIAL_SIGNALS],
      scopes: [...SOCIAL_SCOPES],
      aspects: [...SOCIAL_ASPECTS],
    };
  }

  private resolveActors(locus: SocialLocus, scope?: ScopeUse): Array<{ actor: SocialActor; w: number }> {
    const start = this.world.actor(locus.actorId) ?? this.world.actorList()[0];
    if (!start) return [];
    const kind = scope?.concept ?? S('direct');
    const args = scope?.args ?? {};

    if (kind === S('broadcast')) {
      return this.world.actorList().map((actor) => ({ actor, w: actor.id === start.id ? 1 : 0.7 }));
    }
    if (kind === S('faction')) {
      const affinity = clamp(args.affinity ?? 0.5, 0, 1);
      return this.world.actorList().flatMap((actor) => {
        if (actor.faction === start.faction) return [{ actor, w: 1 }];
        if (affinity < 0.45) {
          const edge = this.world.neighbors(start.id).find((n) => n.actor.id === actor.id);
          if (edge && edge.trust >= affinity) return [{ actor, w: (1 - affinity) * edge.trust }];
        }
        return [];
      });
    }
    if (kind === S('hops')) {
      const maxDepth = Math.max(0, Math.round(args.depth ?? 1));
      const decay = clamp(args.decay ?? 0.6, 0.1, 1);
      const best = new Map<string, number>([[start.id, 1]]);
      const queue: Array<{ id: string; depth: number; weight: number }> = [{ id: start.id, depth: 0, weight: 1 }];
      while (queue.length) {
        const cur = queue.shift()!;
        if (cur.depth >= maxDepth) continue;
        for (const n of this.world.neighbors(cur.id)) {
          const nw = cur.weight * decay * Math.max(0.2, n.trust);
          if (nw > (best.get(n.actor.id) ?? 0)) {
            best.set(n.actor.id, nw);
            queue.push({ id: n.actor.id, depth: cur.depth + 1, weight: nw });
          }
        }
      }
      return [...best.entries()]
        .map(([id, w]) => ({ actor: this.world.actor(id)!, w }))
        .filter((x) => !!x.actor);
    }
    return [{ actor: start, w: 1 }];
  }

  private aspectAmplify(aspects: readonly ResolvedAspect[]): number {
    let f = 1;
    for (const a of aspects) {
      if (a.concept === S('amplify') && Number.isFinite(a.value)) f *= a.value;
    }
    return clamp(f, 0.25, 4);
  }

  deliver(d: Delivery<SocialLocus>): Receipt {
    const info = SIGNAL_MAP[d.concept];
    if (!info) return { absorbed: 0 };
    const targets = this.resolveActors(d.locus, d.scope);
    if (!targets.length) return { absorbed: 0 };
    const wsum = targets.reduce((s, t) => s + t.w, 0);
    if (!(wsum > 0)) return { absorbed: 0 };

    const sign = d.amount >= 0 ? 1 : -1;
    const mag = Math.abs(d.amount);
    const aspAmp = this.aspectAmplify(d.aspects);
    let absorbed = 0;

    for (const { actor, w } of targets) {
      const share = (mag * w) / wsum;
      // Silenced actors resist incoming rumours slightly unless negative calming signal
      const resistance = info.key === 'rumor' && sign > 0 ? 1 - 0.5 * this.world.silenceOf(actor) : 1;
      const amp = this.world.amplifyOf(actor) * aspAmp;
      const cur = actor[info.key];
      const desired = cur + sign * share * amp * resistance;
      const next = clamp(desired, info.min, info.max);
      const moved = Math.abs(next - cur);
      actor[info.key] = next;
      const used = amp * resistance > 1e-9 ? Math.min(share, moved / (amp * resistance)) : 0;
      absorbed += used;
    }
    return { absorbed: clamp(absorbed, 0, mag) };
  }

  sense(q: SenseQuery<SocialLocus>): number {
    const info = SIGNAL_MAP[q.concept];
    if (!info) return 0;
    const targets = this.resolveActors(q.locus, q.scope);
    return targets.reduce((sum, { actor, w }) => sum + actor[info.key] * w, 0);
  }

  applyModifier(m: ModifierApplication<SocialLocus>): ModifierResult | null {
    const kind = m.concept === S('silence') ? 'silence' : m.concept === S('amplify') ? 'amplify' : null;
    if (!kind) return null;
    const targets = this.resolveActors(m.locus, m.scope);
    if (!targets.length) return null;
    const h = this.nextHandle++;
    const actors = targets.map((t) => t.actor);
    for (const a of actors) {
      if (kind === 'silence') a.silence.set(h, clamp(m.value, 0, 1));
      else a.amplify.set(h, clamp(m.value, 0.25, 4));
    }
    this.mods.set(h, { kind, actors });
    // M2: costScale scales with the number of affected actors in the 0D scope!
    return { handle: h, costScale: Math.max(1, actors.length) };
  }

  revokeModifier(h: ModifierHandle): void {
    const rec = this.mods.get(h);
    if (!rec) return;
    for (const a of rec.actors) {
      if (rec.kind === 'silence') a.silence.delete(h);
      else a.amplify.delete(h);
    }
    this.mods.delete(h);
  }

  launchCarrier(l: CarrierLaunch<SocialLocus>): CarrierHandle | null {
    const start = this.world.actor(l.locus.actorId) ?? this.world.actorList()[0];
    if (!start) return null;
    const args = l.scope?.concept === S('rumor-spread') ? l.scope.args : {};
    const hopDelay = clamp(args.hopDelay ?? 0.5, 0.08, 5);
    let maxHops = Math.max(1, Math.round(args.maxHops ?? 4));
    const minTrust = clamp(args.minTrust ?? 0.2, 0, 1);

    let stealth = 0;
    let factionBias = 0;
    let echoLeft = 0;
    for (const mod of l.modifiers) {
      if (!Number.isFinite(mod.value)) continue;
      if (mod.concept === S('viral')) maxHops += Math.round(mod.value);
      else if (mod.concept === S('stealth')) stealth = clamp(stealth + mod.value, 0, 1);
      else if (mod.concept === S('faction-bias')) factionBias = clamp(factionBias + mod.value, -1, 1);
      else if (mod.concept === S('echo')) echoLeft += Math.round(mod.value);
    }

    const h = this.nextHandle++;
    const rng = new Rng(((this.seed * 0x9e3779b1 + h * 131 + l.index * 17) >>> 0) || 1);
    const thread: RumorThread = {
      id: h,
      currentId: start.id,
      fromId: start.id,
      nextId: null,
      ...(l.locus.topic ? { topic: l.locus.topic } : {}),
      hopDelay,
      timer: 0,
      hopsLeft: maxHops,
      minTrust,
      stealth,
      factionBias,
      echoLeft,
      visited: new Set([start.id]),
      contacts: [],
      stopped: false,
      rng,
    };
    thread.nextId = this.pickNext(thread);
    if (!thread.nextId) thread.stopped = true;
    this.threads.set(h, thread);
    this.syncViz(thread);
    return h;
  }

  private pickNext(t: RumorThread): string | null {
    const cur = this.world.actor(t.currentId);
    if (!cur) return null;
    // Censorship check on leaving current actor
    const sil = this.world.silenceOf(cur);
    if (sil > 0.1 && t.stealth < sil && t.rng.next() < sil - t.stealth) return null;

    const candidates = this.world.neighbors(cur.id, t.minTrust).filter((n) => {
      if (t.visited.has(n.actor.id)) return t.echoLeft > 0 && this.world.neighbors(n.actor.id).length >= 3;
      return true;
    });
    if (!candidates.length) return null;

    const scored = candidates.map((c) => {
      let score = 0.25 + c.trust;
      const sameFaction = c.actor.faction === cur.faction;
      if (t.factionBias > 0) score *= sameFaction ? 1 + 2.5 * t.factionBias : Math.max(0.05, 1 - 0.85 * t.factionBias);
      else if (t.factionBias < 0) score *= sameFaction ? Math.max(0.05, 1 + 0.85 * t.factionBias) : 1 + 2.5 * -t.factionBias;
      // Stealthy rumours prefer avoiding Watchmen
      if (c.actor.faction === 'watch' && t.stealth > 0.2) score *= Math.max(0.08, 1 - 0.85 * t.stealth);
      if (t.visited.has(c.actor.id)) score *= 0.35;
      return { id: c.actor.id, score: Math.max(1e-4, score) };
    });
    const total = scored.reduce((s, x) => s + x.score, 0);
    let pick = t.rng.next() * total;
    for (const s of scored) {
      pick -= s.score;
      if (pick <= 0) return s.id;
    }
    return scored.at(-1)!.id;
  }

  step(dt: number): void {
    if (!(dt > 0)) return;
    for (const t of this.threads.values()) {
      if (t.stopped) continue;
      t.timer += dt;
      while (!t.stopped && t.timer >= t.hopDelay) {
        t.timer -= t.hopDelay;
        if (!t.nextId || t.hopsLeft <= 0) {
          t.stopped = true;
          break;
        }
        const prev = t.currentId;
        const arrived = t.nextId;
        if (t.visited.has(arrived)) t.echoLeft = Math.max(0, t.echoLeft - 1);
        t.visited.add(arrived);
        t.fromId = prev;
        t.currentId = arrived;
        t.hopsLeft--;
        const locus: SocialLocus = { actorId: arrived, fromActor: prev, ...(t.topic ? { topic: t.topic } : {}) };
        t.contacts.push({ locus, detail: 'actor' });
        if (t.hopsLeft <= 0) {
          t.nextId = null;
          t.stopped = true;
        } else {
          t.nextId = this.pickNext(t);
          if (!t.nextId) t.stopped = true;
        }
      }
      this.syncViz(t);
    }
  }

  private syncViz(t: RumorThread): void {
    if (t.stopped) {
      this.world.activeThreads.delete(t.id);
      return;
    }
    this.world.activeThreads.set(t.id, {
      id: t.id,
      fromId: t.currentId,
      toId: t.nextId ?? t.currentId,
      progress: clamp(t.timer / Math.max(t.hopDelay, 1e-4), 0, 1),
      hops: t.visited.size - 1,
      stealth: t.stealth,
    });
  }

  trackCarrier(h: CarrierHandle): CarrierState<SocialLocus> | null {
    const t = this.threads.get(h);
    if (!t) return null;
    const locus: SocialLocus = { actorId: t.currentId, fromActor: t.fromId, ...(t.topic ? { topic: t.topic } : {}) };
    return { locus, contacts: t.contacts.splice(0), stopped: t.stopped };
  }

  releaseCarrier(h: CarrierHandle): void {
    this.threads.delete(h);
    this.world.activeThreads.delete(h);
  }

  mergeLoci(entries: ReadonlyArray<{ locus: SocialLocus; weight: number }>): SocialLocus {
    if (!entries.length) return { actorId: this.world.actorList()[0]?.id ?? 'tavern' };
    const unique = [...new Set(entries.map((e) => e.locus.actorId))];
    if (unique.length === 1) return entries[0]!.locus;
    // Pick the highest-degree common neighbour of the arriving actors (where two rumours intersect).
    const sets = unique.map((id) => new Set([id, ...this.world.neighbors(id).map((n) => n.actor.id)]));
    let bestId: string | null = null;
    let bestScore = -1;
    for (const candidate of sets[0]!) {
      if (sets.every((s) => s.has(candidate))) {
        const deg = this.world.neighbors(candidate).length;
        if (deg > bestScore) {
          bestScore = deg;
          bestId = candidate;
        }
      }
    }
    if (bestId) return { actorId: bestId };
    // Fallback: highest-weight arriving actor.
    let top = entries[0]!;
    for (const e of entries) if (e.weight > top.weight) top = e;
    return top.locus;
  }
}
