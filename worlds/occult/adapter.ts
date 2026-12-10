/**
 * Thin 0D OGMR Adapter for `OccultWorld` (`worlds/occult/adapter.ts`).
 *
 * Implements `Adapter<OccultLocus>` with zero spatial coordinates:
 * - Scopes: `true-name`, `bloodline`, `covenant`, `ritual-thread`
 * - M2 billing: `applyModifier` returns `costScale = affectedEntities`
 * - P3 propagation: `ritual-thread` follows bloodline/covenant/sympathy ties modified by
 *   `fate-tether`, `conceal`, `hex-drift`, and `sympathy`
 * - Ward & concealment interactions: `ward-seal` mitigates corruption and intercepts hostile
 *   threads unless concealed; `conceal` veils entities from divination (`sense`).
 */
import type { ConceptRef, ScopeUse } from '../../src/format/types.ts';
import type {
  Adapter, CarrierContact, CarrierHandle, CarrierLaunch, CarrierState, Delivery,
  ModifierApplication, ModifierHandle, ModifierResult, Receipt, ResolvedAspect, SenseQuery,
  WorldCapabilities,
} from '../../src/performer/port.ts';
import { clamp } from '../../src/util/math.ts';
import { Rng } from '../../src/util/prng.ts';
import type { OccultEntity, OccultWorld } from './world.ts';

const O = (n: string): ConceptRef => `ogmr.occult:${n}`;

export const OCCULT_SIGNALS: ConceptRef[] = [
  O('spirit'), O('corruption'), O('resonance'), O('omen'), O('vitality'),
];

export const OCCULT_SCOPES: ConceptRef[] = [
  O('true-name'), O('bloodline'), O('covenant'), O('ritual-thread'),
];

export const OCCULT_ASPECTS: ConceptRef[] = [
  O('fate-tether'), O('conceal'), O('hex-drift'), O('sympathy'),
];

/** Pure 0D occult locus: an entity/relic/altar binding. */
export interface OccultLocus {
  entityId: string;
  fromEntity?: string;
  rite?: string;
}

interface RitualThread {
  id: number;
  currentId: string;
  fromId: string;
  nextId: string | null;
  rite?: string;
  stepDelay: number;
  timer: number;
  stepsLeft: number;
  resonanceMin: number;
  conceal: number;
  hexDrift: number;
  sympathyAmp: number;
  visited: Set<string>;
  contacts: CarrierContact<OccultLocus>[];
  stopped: boolean;
  rng: Rng;
}

type SignalKey = 'spirit' | 'corruption' | 'resonance' | 'omen' | 'vitality';

const SIGNAL_MAP: Record<ConceptRef, { key: SignalKey; min: number; max: number }> = {
  [O('spirit')]: { key: 'spirit', min: 0, max: 500 },
  [O('corruption')]: { key: 'corruption', min: 0, max: 200 },
  [O('resonance')]: { key: 'resonance', min: 0, max: 300 },
  [O('omen')]: { key: 'omen', min: 0, max: 200 },
  [O('vitality')]: { key: 'vitality', min: 0, max: 250 },
};

export class OccultAdapter implements Adapter<OccultLocus> {
  private readonly world: OccultWorld;
  private readonly seed: number;
  private readonly threads = new Map<CarrierHandle, RitualThread>();
  private readonly mods = new Map<ModifierHandle, { kind: 'ward-seal' | 'conceal' | 'sympathy'; entities: OccultEntity[] }>();
  private nextHandle = 1;

  constructor(world: OccultWorld, seed = 1) {
    this.world = world;
    this.seed = seed;
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'occult-0d',
      groundings: [
        ...OCCULT_SIGNALS.map((concept) => ({ concept, fidelity: 'native' as const })),
        { concept: O('ward-seal'), fidelity: 'native' as const },
        { concept: O('conceal'), fidelity: 'native' as const },
        { concept: O('sympathy'), fidelity: 'native' as const },
      ],
      senses: [...OCCULT_SIGNALS],
      scopes: [...OCCULT_SCOPES],
      aspects: [...OCCULT_ASPECTS],
    };
  }

  private resolveEntities(locus: OccultLocus, scope?: ScopeUse): Array<{ entity: OccultEntity; w: number }> {
    const start = this.world.entity(locus.entityId) ?? this.world.entityList()[0];
    if (!start) return [];
    const kind = scope?.concept ?? O('true-name');
    const args = scope?.args ?? {};

    if (kind === O('covenant')) {
      const circle = Math.max(1, Math.round(args.circle ?? 1));
      return this.world.entityList().flatMap((entity) => {
        if (entity.id === start.id) return [{ entity, w: 1 }];
        if (entity.circle <= circle) return [{ entity, w: 1 / entity.circle }];
        return [];
      });
    }
    if (kind === O('bloodline')) {
      const maxGen = Math.max(0, Math.round(args.generations ?? 1));
      const best = new Map<string, number>([[start.id, 1]]);
      const queue: Array<{ id: string; depth: number; w: number }> = [{ id: start.id, depth: 0, w: 1 }];
      while (queue.length) {
        const cur = queue.shift()!;
        if (cur.depth >= maxGen) continue;
        for (const l of this.world.linksOf(cur.id, ['bloodline', 'sympathy'])) {
          const nw = cur.w * Math.max(0.25, l.resonance);
          if (nw > (best.get(l.entity.id) ?? 0)) {
            best.set(l.entity.id, nw);
            queue.push({ id: l.entity.id, depth: cur.depth + 1, w: nw });
          }
        }
      }
      return [...best.entries()]
        .map(([id, w]) => ({ entity: this.world.entity(id)!, w }))
        .filter((x) => !!x.entity);
    }
    return [{ entity: start, w: 1 }];
  }

  private aspectSympathy(aspects: readonly ResolvedAspect[]): { amp: number; conceal: number } {
    let amp = 1;
    let conceal = 0;
    for (const a of aspects) {
      if (!Number.isFinite(a.value)) continue;
      if (a.concept === O('sympathy')) amp *= a.value;
      else if (a.concept === O('conceal')) conceal = clamp(conceal + a.value, 0, 1);
    }
    return { amp: clamp(amp, 0.2, 4), conceal };
  }

  deliver(d: Delivery<OccultLocus>): Receipt {
    const info = SIGNAL_MAP[d.concept];
    if (!info) return { absorbed: 0 };
    const targets = this.resolveEntities(d.locus, d.scope);
    if (!targets.length) return { absorbed: 0 };
    const wsum = targets.reduce((s, t) => s + t.w, 0);
    if (!(wsum > 0)) return { absorbed: 0 };

    const sign = d.amount >= 0 ? 1 : -1;
    const mag = Math.abs(d.amount);
    const { amp: aspAmp, conceal } = this.aspectSympathy(d.aspects);
    let absorbed = 0;

    for (const { entity, w } of targets) {
      const share = (mag * w) / wsum;
      const ward = this.world.wardOf(entity);
      const isHostile = (info.key === 'corruption' && sign > 0) || (info.key === 'vitality' && sign < 0);
      const pass = isHostile ? clamp(1 - Math.max(0, ward - conceal * 0.7), 0.1, 1) : 1;
      const amp = this.world.sympathyOf(entity) * aspAmp;
      const cur = entity[info.key];
      const next = clamp(cur + sign * share * amp * pass, info.min, info.max);
      const moved = Math.abs(next - cur);
      entity[info.key] = next;
      const used = amp * pass > 1e-9 ? Math.min(share, moved / (amp * pass)) : 0;
      absorbed += used;
    }
    return { absorbed: clamp(absorbed, 0, mag) };
  }

  sense(q: SenseQuery<OccultLocus>): number {
    const info = SIGNAL_MAP[q.concept];
    if (!info) return 0;
    const targets = this.resolveEntities(q.locus, q.scope);
    return targets.reduce((sum, { entity, w }) => {
      const vis = 1 - 0.85 * this.world.concealOf(entity);
      return sum + entity[info.key] * w * vis;
    }, 0);
  }

  applyModifier(m: ModifierApplication<OccultLocus>): ModifierResult | null {
    const kind =
      m.concept === O('ward-seal') ? 'ward-seal' : m.concept === O('conceal') ? 'conceal' : m.concept === O('sympathy') ? 'sympathy' : null;
    if (!kind) return null;
    const targets = this.resolveEntities(m.locus, m.scope);
    if (!targets.length) return null;
    const h = this.nextHandle++;
    const entities = targets.map((t) => t.entity);
    for (const e of entities) {
      if (kind === 'ward-seal') e.wardSeal.set(h, clamp(m.value, 0, 1));
      else if (kind === 'conceal') e.conceal.set(h, clamp(m.value, 0, 1));
      else e.sympathy.set(h, clamp(m.value, 0.2, 4));
    }
    this.mods.set(h, { kind, entities });
    // M2: costScale scales with the number of affected entities in the 0D scope!
    return { handle: h, costScale: Math.max(1, entities.length) };
  }

  revokeModifier(h: ModifierHandle): void {
    const rec = this.mods.get(h);
    if (!rec) return;
    for (const e of rec.entities) {
      if (rec.kind === 'ward-seal') e.wardSeal.delete(h);
      else if (rec.kind === 'conceal') e.conceal.delete(h);
      else e.sympathy.delete(h);
    }
    this.mods.delete(h);
  }

  launchCarrier(l: CarrierLaunch<OccultLocus>): CarrierHandle | null {
    const start = this.world.entity(l.locus.entityId) ?? this.world.entityList()[0];
    if (!start) return null;
    const args = l.scope?.concept === O('ritual-thread') ? l.scope.args : {};
    const stepDelay = clamp(args.stepDelay ?? 0.4, 0.08, 5);
    let maxSteps = Math.max(1, Math.round(args.maxSteps ?? 4));
    const resonanceMin = clamp(args.resonanceMin ?? 0.15, 0, 1);

    let conceal = 0;
    let hexDrift = 0;
    let sympathyAmp = 1;
    for (const mod of l.modifiers) {
      if (!Number.isFinite(mod.value)) continue;
      if (mod.concept === O('fate-tether')) maxSteps += Math.round(mod.value);
      else if (mod.concept === O('conceal')) conceal = clamp(conceal + mod.value, 0, 1);
      else if (mod.concept === O('hex-drift')) hexDrift = clamp(hexDrift + mod.value, 0, 1);
      else if (mod.concept === O('sympathy')) sympathyAmp *= mod.value;
    }

    const h = this.nextHandle++;
    const rng = new Rng(((this.seed * 0x9e3779b1 + h * 197 + l.index * 29) >>> 0) || 1);
    const thread: RitualThread = {
      id: h,
      currentId: start.id,
      fromId: start.id,
      nextId: null,
      ...(l.locus.rite ? { rite: l.locus.rite } : {}),
      stepDelay,
      timer: 0,
      stepsLeft: maxSteps,
      resonanceMin,
      conceal,
      hexDrift,
      sympathyAmp: clamp(sympathyAmp, 0.25, 4),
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

  private pickNext(t: RitualThread): string | null {
    const cur = this.world.entity(t.currentId);
    if (!cur) return null;
    // Hex-drift may leap directly to an unvisited resonant relic!
    if (t.hexDrift > 0.1 && t.rng.next() < t.hexDrift * 0.45) {
      const relics = this.world.entityList().filter((e) => e.kind === 'relic' && !t.visited.has(e.id));
      if (relics.length) return relics[Math.floor(t.rng.next() * relics.length)]!.id;
    }

    const effectiveMin = t.resonanceMin / Math.max(t.sympathyAmp, 0.25);
    const links = this.world.linksOf(cur.id, undefined, effectiveMin).filter((l) => !t.visited.has(l.entity.id));
    if (!links.length) return null;
    const scored = links.map((l) => {
      const ward = this.world.wardOf(l.entity);
      const wardPenalty = Math.max(0.1, 1 - Math.max(0, ward - t.conceal));
      return { id: l.entity.id, score: Math.max(1e-4, l.resonance * wardPenalty * this.world.sympathyOf(l.entity)) };
    });
    const total = scored.reduce((s, x) => s + x.score, 0);
    let r = t.rng.next() * total;
    for (const s of scored) {
      r -= s.score;
      if (r <= 0) return s.id;
    }
    return scored.at(-1)!.id;
  }

  step(dt: number): void {
    if (!(dt > 0)) return;
    for (const t of this.threads.values()) {
      if (t.stopped) continue;
      t.timer += dt;
      while (!t.stopped && t.timer >= t.stepDelay) {
        t.timer -= t.stepDelay;
        if (!t.nextId || t.stepsLeft <= 0) {
          t.stopped = true;
          break;
        }
        const prev = t.currentId;
        const arrived = t.nextId;
        const target = this.world.entity(arrived);
        t.visited.add(arrived);
        t.fromId = prev;
        t.currentId = arrived;
        t.stepsLeft--;
        const locus: OccultLocus = { entityId: arrived, fromEntity: prev, ...(t.rite ? { rite: t.rite } : {}) };
        t.contacts.push({ locus, detail: target?.kind ?? 'entity' });
        // Strong ward seals without concealment halt hostile threads upon arrival.
        const ward = target ? this.world.wardOf(target) : 0;
        if (ward > 0.6 && t.conceal < ward * 0.7) {
          t.nextId = null;
          t.stopped = true;
        } else if (t.stepsLeft <= 0) {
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

  private syncViz(t: RitualThread): void {
    if (t.stopped) {
      this.world.activeThreads.delete(t.id);
      return;
    }
    this.world.activeThreads.set(t.id, {
      id: t.id,
      fromId: t.currentId,
      toId: t.nextId ?? t.currentId,
      progress: clamp(t.timer / Math.max(t.stepDelay, 1e-4), 0, 1),
      steps: t.visited.size - 1,
      concealed: t.conceal,
    });
  }

  trackCarrier(h: CarrierHandle): CarrierState<OccultLocus> | null {
    const t = this.threads.get(h);
    if (!t) return null;
    const locus: OccultLocus = { entityId: t.currentId, fromEntity: t.fromId, ...(t.rite ? { rite: t.rite } : {}) };
    return { locus, contacts: t.contacts.splice(0), stopped: t.stopped };
  }

  releaseCarrier(h: CarrierHandle): void {
    this.threads.delete(h);
    this.world.activeThreads.delete(h);
  }

  mergeLoci(entries: ReadonlyArray<{ locus: OccultLocus; weight: number }>): OccultLocus {
    if (!entries.length) return { entityId: this.world.entityList()[0]?.id ?? 'altar' };
    const unique = [...new Set(entries.map((e) => e.locus.entityId))];
    if (unique.length === 1) return entries[0]!.locus;
    // Prefer a common sympathetic anchor (such as the Covenant Altar) shared by arriving threads.
    const sets = unique.map((id) => new Set([id, ...this.world.linksOf(id).map((l) => l.entity.id)]));
    let bestId: string | null = null;
    let bestRes = -1;
    for (const cand of sets[0]!) {
      if (sets.every((s) => s.has(cand))) {
        const ent = this.world.entity(cand);
        const score = (ent?.resonance ?? 0) + (ent?.kind === 'altar' ? 50 : 0);
        if (score > bestRes) {
          bestRes = score;
          bestId = cand;
        }
      }
    }
    if (bestId) return { entityId: bestId };
    let top = entries[0]!;
    for (const e of entries) if (e.weight > top.weight) top = e;
    return top.locus;
  }
}
