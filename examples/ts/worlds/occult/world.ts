/**
 * Pure 0D Sympathetic Causal Graph World (`worlds/occult/world.ts` -- `ogmr.occult.v1`).
 *
 * ZERO spatial coordinates exist in state or simulation logic. Entities, relics, sanctums,
 * altars, and dynamic summons are connected by 4 distinct typed sympathetic tie layers
 * (`bloodline`, `covenant`, `resonance`, `curse`) with bounded `[0, 100]` levels across all
 * 12 native occult measures, real intercepting wards (with `brokenWards` reporting), real
 * divination-masking veils, dynamic summons, reversible vows, and sanctum consecrations.
 * `hint` exists strictly as `[0, 1] x [0, 1]` layout metadata for the visualiser.
 */
import { clamp } from '../../kits/util.ts';

export const OCCULT_MEASURE_NAMES = [
  'spirit',
  'vitality',
  'blood',
  'resonance',
  'omen',
  'corruption',
  'faith',
  'aether',
  'hex',
  'dread',
  'memory',
  'vow',
] as const;

export type OccultMeasureName = (typeof OCCULT_MEASURE_NAMES)[number];

const OCCULT_MEASURE_SET: ReadonlySet<string> = new Set(OCCULT_MEASURE_NAMES);

export function isOccultMeasure(name: string): name is OccultMeasureName {
  return OCCULT_MEASURE_SET.has(name);
}

export const HOSTILE_OCCULT_MEASURES: ReadonlySet<OccultMeasureName> = new Set([
  'corruption',
  'hex',
  'dread',
]);

export const SANCTIFIED_OCCULT_MEASURES: ReadonlySet<OccultMeasureName> = new Set([
  'spirit',
  'vitality',
  'faith',
  'aether',
  'vow',
  'memory',
  'resonance',
]);

export const PROFANE_CONSECRATION_MEASURES: ReadonlySet<string> = new Set([
  ...HOSTILE_OCCULT_MEASURES,
  'blood',
]);

export type OccultEntityKind = 'person' | 'relic' | 'altar' | 'summon' | 'sanctum';
export type TieKind = 'bloodline' | 'covenant' | 'resonance' | 'curse';
export type OccultScope = 'entity' | 'bloodline' | 'covenant' | 'sanctum' | 'relic' | 'pair';

export interface OccultEntity {
  id: string;
  name: string;
  role: string;
  kind: OccultEntityKind;
  /** Backwards-compatible alias kept synced with `bloodlineId`. */
  lineage: string;
  circle: number;
  bloodlineId: string;
  covenantId: string;
  sanctumId: string;
  relicId: string | null;
  isSummon?: boolean;
  summonChannelId?: number;
  /** True-name imprint strength (0..100); helps pierce veils and boosts resonance. */
  trueNameMark: number;
  /** Bounded [0, 100] levels for all 12 native occult measures. */
  stats: Record<OccultMeasureName, number>;
  /** Convenience accessors synchronized directly with `stats`. */
  spirit: number;
  vitality: number;
  blood: number;
  resonance: number;
  omen: number;
  corruption: number;
  faith: number;
  aether: number;
  hex: number;
  dread: number;
  memory: number;
  vow: number;
  /** Active modulations keyed by channel/modifier handle (kept synced for UI halos). */
  wardSeal: Map<number, number>;
  conceal: Map<number, number>;
  sympathy: Map<number, number>;
  /** Pure UI layout hint in [0, 1] x [0, 1] (NEVER read by simulation logic). */
  hint: [number, number];
}

export interface OccultTie {
  id: number;
  from: string;
  to: string;
  kind: TieKind;
  weight: number;
  /** Backwards-compatible alias synchronized with `weight`. */
  resonance: number;
  active: boolean;
  temporaryChannelId?: number;
}

/** Backwards-compatible alias for `OccultTie`. */
export type SympatheticTie = OccultTie;

export interface OccultWard {
  channelId: number;
  entityId: string;
  hp: number;
  maxHp: number;
  element: string;
}

export interface OccultVeil {
  channelId: number;
  entityId: string;
  strength: number;
}

export interface OccultConsecration {
  channelId: number;
  entityIds: string[];
  measure: string;
  multiplier: number;
}

export interface OccultVowBinding {
  channelId: number;
  fromId: string;
  toId: string;
  kind: TieKind;
  tieIds: number[];
  fromVowDelta: number;
  toVowDelta: number;
}

export interface RitualThreadViz {
  id: number;
  fromId: string;
  toId: string;
  progress: number;
  steps: number;
  concealed: number;
  tieKind?: TieKind;
}

export interface OccultEventLogEntry {
  entityId: string;
  text: string;
  color: string;
  ttl: number;
}

export interface OccultChannelResult {
  absorbed: number;
  saturated: boolean;
  intercepted: number;
  brokenWards: number[];
  affected: string[];
}

export interface OccultPurgeResult {
  absorbed: number;
  purged: number;
  snappedTies: number[];
  affected: string[];
}

export interface OccultTransfuseResult {
  absorbed: number;
  transferred: number;
}

export interface OccultSeverResult {
  absorbed: number;
  severedTie: OccultTie | null;
}

export interface OccultInterceptResult {
  intercepted: number;
  remaining: number;
  brokenWards: number[];
}

export interface OccultDivineEntityResult {
  revealedIds: string[];
  maskedIds: string[];
  entities: OccultEntity[];
}

export interface OccultDivineMeasureResult {
  triggered: boolean;
  max: number;
  sum: number;
  matchedIds: string[];
  maskedIds: string[];
}

export interface OccultConduitStepResult {
  nextId: string | null;
  tie: OccultTie | null;
  weight: number;
  candidates: Array<{ entityId: string; tie: OccultTie; weight: number }>;
}

function defaultOccultStats(init: Partial<Record<OccultMeasureName, number>> = {}): Record<OccultMeasureName, number> {
  return {
    spirit: clamp(init.spirit ?? 32, 0, 100),
    vitality: clamp(init.vitality ?? 68, 0, 100),
    blood: clamp(init.blood ?? 35, 0, 100),
    resonance: clamp(init.resonance ?? 28, 0, 100),
    omen: clamp(init.omen ?? 10, 0, 100),
    corruption: clamp(init.corruption ?? 4, 0, 100),
    faith: clamp(init.faith ?? 40, 0, 100),
    aether: clamp(init.aether ?? 30, 0, 100),
    hex: clamp(init.hex ?? 0, 0, 100),
    dread: clamp(init.dread ?? 6, 0, 100),
    memory: clamp(init.memory ?? 36, 0, 100),
    vow: clamp(init.vow ?? 30, 0, 100),
  };
}

function createEntity(opts: {
  id: string;
  name: string;
  role: string;
  kind: OccultEntityKind;
  bloodlineId: string;
  covenantId: string;
  sanctumId: string;
  relicId: string | null;
  circle: number;
  hint: [number, number];
  isSummon?: boolean;
  summonChannelId?: number;
  trueNameMark?: number;
  init?: Partial<Record<OccultMeasureName, number>>;
}): OccultEntity {
  const stats = defaultOccultStats(opts.init);
  return {
    id: opts.id,
    name: opts.name,
    role: opts.role,
    kind: opts.kind,
    lineage: opts.bloodlineId,
    circle: opts.circle,
    bloodlineId: opts.bloodlineId,
    covenantId: opts.covenantId,
    sanctumId: opts.sanctumId,
    relicId: opts.relicId,
    ...(opts.isSummon ? { isSummon: true } : {}),
    ...(opts.summonChannelId !== undefined ? { summonChannelId: opts.summonChannelId } : {}),
    trueNameMark: clamp(opts.trueNameMark ?? 0, 0, 100),
    stats,
    get spirit() { return stats.spirit; },
    set spirit(v: number) { stats.spirit = clamp(v, 0, 100); },
    get vitality() { return stats.vitality; },
    set vitality(v: number) { stats.vitality = clamp(v, 0, 100); },
    get blood() { return stats.blood; },
    set blood(v: number) { stats.blood = clamp(v, 0, 100); },
    get resonance() { return stats.resonance; },
    set resonance(v: number) { stats.resonance = clamp(v, 0, 100); },
    get omen() { return stats.omen; },
    set omen(v: number) { stats.omen = clamp(v, 0, 100); },
    get corruption() { return stats.corruption; },
    set corruption(v: number) { stats.corruption = clamp(v, 0, 100); },
    get faith() { return stats.faith; },
    set faith(v: number) { stats.faith = clamp(v, 0, 100); },
    get aether() { return stats.aether; },
    set aether(v: number) { stats.aether = clamp(v, 0, 100); },
    get hex() { return stats.hex; },
    set hex(v: number) { stats.hex = clamp(v, 0, 100); },
    get dread() { return stats.dread; },
    set dread(v: number) { stats.dread = clamp(v, 0, 100); },
    get memory() { return stats.memory; },
    set memory(v: number) { stats.memory = clamp(v, 0, 100); },
    get vow() { return stats.vow; },
    set vow(v: number) { stats.vow = clamp(v, 0, 100); },
    wardSeal: new Map(),
    conceal: new Map(),
    sympathy: new Map(),
    hint: opts.hint,
  };
}

function makeTie(
  id: number,
  from: string,
  to: string,
  kind: TieKind,
  weight: number,
  temporaryChannelId?: number,
): OccultTie {
  let wVal = clamp(weight, 0.05, 1);
  return {
    id,
    from,
    to,
    kind,
    get weight() { return wVal; },
    set weight(v: number) { wVal = clamp(v, 0.05, 1); },
    get resonance() { return wVal; },
    set resonance(v: number) { wVal = clamp(v, 0.05, 1); },
    active: true,
    ...(temporaryChannelId !== undefined ? { temporaryChannelId } : {}),
  };
}

export class OccultWorld {
  readonly entities = new Map<string, OccultEntity>();
  readonly ties: OccultTie[] = [];
  readonly wards = new Map<number, OccultWard>();
  readonly veils = new Map<number, OccultVeil>();
  readonly consecrations = new Map<number, OccultConsecration>();
  readonly vows = new Map<number, OccultVowBinding>();
  readonly summons = new Map<number, string>();
  readonly brokenWards: number[] = [];
  readonly brokenWardAttackers = new Map<number, string>();

  /** Live UI animation threads along sympathetic ties. */
  readonly threads: RitualThreadViz[] = [];
  /** Backwards-compatible map view of live ritual threads. */
  readonly activeThreads = new Map<number, RitualThreadViz>();
  readonly eventLog: OccultEventLogEntry[] = [];

  brokenWardsTotal = 0;
  t = 0;
  private nextTieId = 1;
  private extraCount = 0;

  constructor(stage = false) {
    this.buildSanctum(stage);
  }

  logEvent(entityId: string, text: string, color: string, ttl = 2.4): void {
    this.eventLog.push({ entityId, text, color, ttl });
    if (this.eventLog.length > 48) {
      this.eventLog.splice(0, this.eventLog.length - 48);
    }
  }

  private buildSanctum(stage: boolean): void {
    const add = (
      id: string,
      name: string,
      role: string,
      kind: OccultEntityKind,
      bloodlineId: string,
      covenantId: string,
      sanctumId: string,
      relicId: string | null,
      circle: number,
      hint: [number, number],
      init: Partial<Record<OccultMeasureName, number>> = {},
    ) => {
      this.entities.set(
        id,
        createEntity({ id, name, role, kind, bloodlineId, covenantId, sanctumId, relicId, circle, hint, init }),
      );
    };

    // Inner Circle (1): Covenant Altar & Core Relics
    add('altar', 'Covenant Altar', 'Sanctum Nexus', 'altar', 'covenant', 'inner_covenant', 'inner_sanctum', 'chalice', 1, [0.50, 0.48], {
      spirit: 64, resonance: 58, vitality: 86, faith: 72, aether: 62, vow: 68, corruption: stage ? 10 : 2,
    });
    add('chalice', 'Blood Chalice', 'Bloodline Relic', 'relic', 'ashford', 'ashford_oath', 'ashford_crypt', 'chalice', 1, [0.30, 0.36], {
      spirit: 48, blood: 66, resonance: 52, omen: stage ? 22 : 10, memory: 44, corruption: stage ? 14 : 6,
    });
    add('mirror', 'Mirror of Ash', 'Divination Relic', 'relic', 'vesper', 'vesper_order', 'vesper_archive', 'mirror', 1, [0.70, 0.36], {
      spirit: 52, aether: 58, resonance: 54, omen: stage ? 26 : 12, memory: 60,
    });

    // Circle 2: Bloodline Scions & Covenant Keepers
    add('archivist', 'Archivist', 'Keeper of Seals', 'person', 'vesper', 'vesper_order', 'vesper_archive', 'mirror', 2, [0.78, 0.60], {
      spirit: 46, vitality: 74, aether: 54, memory: 72, resonance: 42, faith: 48,
    });
    add('matriarch', 'Lady Ashford', 'House Matriarch', 'person', 'ashford', 'ashford_oath', 'ashford_crypt', 'chalice', 2, [0.22, 0.62], {
      spirit: 42, vitality: 76, blood: 62, corruption: stage ? 24 : 12, hex: stage ? 18 : 8, dread: stage ? 18 : 8, vow: 52,
    });
    add('heir', 'Young Heir', 'Bloodline Scion', 'person', 'ashford', 'ashford_oath', 'ashford_crypt', 'portrait', 2, [0.16, 0.24], {
      spirit: 30, vitality: 72, blood: 58, resonance: 40, dread: 12, hex: stage ? 14 : 6,
    });
    add('lantern', 'Lantern Keeper', 'Sanctum Guide', 'person', 'covenant', 'inner_covenant', 'inner_sanctum', 'seal', 2, [0.50, 0.78], {
      spirit: 46, vitality: 74, faith: 64, omen: 16, vow: 58,
    });
    add('warden', 'Sanctum Warden', 'Oath Sentinel', 'person', 'covenant', 'inner_covenant', 'inner_sanctum', 'seal', 2, [0.50, 0.18], {
      spirit: 44, vitality: 82, faith: 68, vow: 70, aether: 42,
    });

    // Circle 3: Outer Relics, Belfry & Crypts
    add('portrait', 'Old Portrait', 'Ancestral Effigy', 'relic', 'ashford', 'ashford_oath', 'ashford_crypt', 'portrait', 3, [0.34, 0.14], {
      spirit: 28, blood: 42, resonance: 46, memory: 66, corruption: 18, hex: 16, dread: 18,
    });
    add('bell', 'Bell Tower', 'Omen Belfry', 'altar', 'covenant', 'vesper_order', 'vesper_archive', 'mirror', 3, [0.84, 0.20], {
      spirit: 38, resonance: 54, omen: stage ? 28 : 14, aether: 48, dread: 12,
    });
    add('seal', 'Iron Seal', 'Warding Relic', 'relic', 'vesper', 'inner_covenant', 'vesper_archive', 'seal', 3, [0.72, 0.84], {
      spirit: 40, vitality: 88, faith: 62, vow: 64, resonance: 42,
    });
    add('reliquary', 'Ossuary Reliquary', 'Cursed Sanctum', 'sanctum', 'ashford', 'vesper_order', 'ashford_crypt', 'reliquary', 3, [0.26, 0.84], {
      spirit: 34, blood: 48, corruption: stage ? 32 : 20, hex: stage ? 26 : 16, dread: stage ? 28 : 16, memory: 58,
    });

    const tie = (a: string, b: string, kind: TieKind, weight: number) => {
      this.ties.push(makeTie(this.nextTieId++, a, b, kind, weight));
      this.ties.push(makeTie(this.nextTieId++, b, a, kind, weight));
    };

    // 1. Bloodline layer (rich connected Ashford, Vesper & Covenant cycles -- zero dead-ends)
    tie('matriarch', 'heir', 'bloodline', 0.92);
    tie('heir', 'portrait', 'bloodline', 0.80);
    tie('matriarch', 'chalice', 'bloodline', 0.88);
    tie('chalice', 'heir', 'bloodline', 0.76);
    tie('matriarch', 'reliquary', 'bloodline', 0.72);
    tie('reliquary', 'portrait', 'bloodline', 0.78);
    tie('chalice', 'reliquary', 'bloodline', 0.70);
    tie('archivist', 'seal', 'bloodline', 0.74);
    tie('archivist', 'mirror', 'bloodline', 0.72);
    tie('mirror', 'seal', 'bloodline', 0.68);
    tie('altar', 'warden', 'bloodline', 0.78);
    tie('warden', 'lantern', 'bloodline', 0.74);
    tie('lantern', 'bell', 'bloodline', 0.70);
    tie('bell', 'altar', 'bloodline', 0.72);

    // 2. Covenant layer (cross-linked sanctum oath network -- zero dead-ends)
    tie('altar', 'chalice', 'covenant', 0.88);
    tie('altar', 'mirror', 'covenant', 0.88);
    tie('altar', 'lantern', 'covenant', 0.84);
    tie('altar', 'warden', 'covenant', 0.86);
    tie('altar', 'matriarch', 'covenant', 0.64);
    tie('altar', 'archivist', 'covenant', 0.70);
    tie('chalice', 'lantern', 'covenant', 0.78);
    tie('chalice', 'matriarch', 'covenant', 0.74);
    tie('matriarch', 'heir', 'covenant', 0.76);
    tie('heir', 'portrait', 'covenant', 0.70);
    tie('portrait', 'reliquary', 'covenant', 0.68);
    tie('reliquary', 'chalice', 'covenant', 0.72);
    tie('mirror', 'archivist', 'covenant', 0.80);
    tie('mirror', 'bell', 'covenant', 0.74);
    tie('lantern', 'seal', 'covenant', 0.76);
    tie('lantern', 'warden', 'covenant', 0.68);
    tie('bell', 'archivist', 'covenant', 0.68);
    tie('warden', 'bell', 'covenant', 0.72);
    tie('matriarch', 'warden', 'covenant', 0.70);
    tie('seal', 'archivist', 'covenant', 0.72);

    // 3. Resonance layer (deep harmonic web connecting relics, altars, and keepers -- zero dead-ends)
    tie('chalice', 'portrait', 'resonance', 0.74);
    tie('heir', 'chalice', 'resonance', 0.72);
    tie('heir', 'portrait', 'resonance', 0.74);
    tie('archivist', 'mirror', 'resonance', 0.86);
    tie('archivist', 'bell', 'resonance', 0.78);
    tie('mirror', 'bell', 'resonance', 0.82);
    tie('mirror', 'altar', 'resonance', 0.78);
    tie('mirror', 'seal', 'resonance', 0.75);
    tie('bell', 'altar', 'resonance', 0.74);
    tie('altar', 'chalice', 'resonance', 0.80);
    tie('altar', 'seal', 'resonance', 0.76);
    tie('lantern', 'matriarch', 'resonance', 0.58);
    tie('portrait', 'lantern', 'resonance', 0.70);
    tie('warden', 'seal', 'resonance', 0.70);
    tie('warden', 'bell', 'resonance', 0.68);
    tie('reliquary', 'chalice', 'resonance', 0.68);
    tie('matriarch', 'reliquary', 'resonance', 0.72);
    tie('seal', 'reliquary', 'resonance', 0.66);

    // 4. Curse layer (active maledictions that can be walked, intercepted by wards, purged, or severed!)
    tie('reliquary', 'matriarch', 'curse', 0.80);
    tie('portrait', 'heir', 'curse', 0.76);
    tie('reliquary', 'portrait', 'curse', 0.72);
    tie('matriarch', 'chalice', 'curse', 0.66);
    tie('chalice', 'portrait', 'curse', 0.74);
    tie('heir', 'reliquary', 'curse', 0.70);
    tie('matriarch', 'heir', 'curse', 0.68);
  }

  entity(id: string): OccultEntity | undefined {
    return this.entities.get(id);
  }

  entityList(): OccultEntity[] {
    return [...this.entities.values()];
  }

  linksOf(
    id: string,
    kinds?: readonly TieKind[],
    minWeight = 0,
  ): Array<{ entity: OccultEntity; kind: TieKind; weight: number; resonance: number; tie: OccultTie }> {
    const out: Array<{ entity: OccultEntity; kind: TieKind; weight: number; resonance: number; tie: OccultTie }> = [];
    for (const t of this.ties) {
      if (!t.active || t.from !== id || t.weight < minWeight) continue;
      if (kinds && !kinds.includes(t.kind)) continue;
      const e = this.entities.get(t.to);
      if (e) out.push({ entity: e, kind: t.kind, weight: t.weight, resonance: t.weight, tie: t });
    }
    return out;
  }

  wardOf(e: OccultEntity): number {
    let w = 0;
    for (const v of e.wardSeal.values()) w += v;
    return clamp(w, 0, 1);
  }

  concealOf(e: OccultEntity): number {
    let c = 0;
    for (const v of e.conceal.values()) c += v;
    return clamp(c, 0, 1);
  }

  sympathyOf(e: OccultEntity): number {
    let s = 1;
    for (const v of e.sympathy.values()) s *= v;
    return clamp(s, 0.2, 5);
  }

  private syncEntityHalos(): void {
    for (const e of this.entities.values()) {
      e.wardSeal.clear();

      const manualConceal = e.conceal.get(-1);
      e.conceal.clear();
      if (manualConceal !== undefined) e.conceal.set(-1, manualConceal);

      const manualSymp = e.sympathy.get(-1);
      e.sympathy.clear();
      if (manualSymp !== undefined) e.sympathy.set(-1, manualSymp);
    }
    for (const w of this.wards.values()) {
      if (w.hp <= 0) continue;
      const e = this.entities.get(w.entityId);
      if (e) e.wardSeal.set(w.channelId, clamp(w.hp / Math.max(1, w.maxHp), 0.1, 1));
    }
    for (const v of this.veils.values()) {
      const e = this.entities.get(v.entityId);
      if (e) e.conceal.set(v.channelId, clamp(v.strength / 100, 0.1, 1));
    }
    for (const c of this.consecrations.values()) {
      for (const id of c.entityIds) {
        const e = this.entities.get(id);
        if (e) e.sympathy.set(c.channelId, c.multiplier);
      }
    }
  }

  // ---- Pure 0D Scope Resolution & Typed Conduit Walking -------------------------------

  resolveScope(scope: OccultScope, entityId: string, groupId?: string): string[] {
    const start = this.entities.get(entityId) ?? this.entityList()[0];
    if (!start) return [];

    switch (scope) {
      case 'entity':
        return [start.id];

      case 'pair': {
        if (groupId && this.entities.has(groupId)) {
          return groupId === start.id ? [start.id] : [start.id, groupId];
        }
        const firstLink = this.linksOf(start.id)[0];
        return firstLink ? [start.id, firstLink.entity.id] : [start.id];
      }

      case 'bloodline': {
        const target = groupId ?? start.bloodlineId;
        return this.entityList().filter((e) => e.bloodlineId === target).map((e) => e.id);
      }

      case 'covenant': {
        const target = groupId ?? start.covenantId;
        return this.entityList().filter((e) => e.covenantId === target).map((e) => e.id);
      }

      case 'sanctum': {
        const target = groupId ?? start.sanctumId;
        return this.entityList().filter((e) => e.sanctumId === target).map((e) => e.id);
      }

      case 'relic': {
        if (groupId) {
          return this.entityList().filter((e) => e.id === groupId || e.relicId === groupId).map((e) => e.id);
        }
        const byRelic = this.entityList().filter((e) => e.kind === 'relic' || (start.relicId && e.relicId === start.relicId));
        return byRelic.map((e) => e.id);
      }

      default:
        return [start.id];
    }
  }

  /** Walks ONLY edges matching `tieKind` (`bloodline` | `covenant` | `resonance` | `curse`). */
  stepConduit(
    fromId: string,
    tieKind: TieKind,
    visited: ReadonlySet<string> = new Set(),
    preferredIds?: ReadonlySet<string>,
  ): OccultConduitStepResult {
    if (!this.entities.has(fromId)) {
      return { nextId: null, tie: null, weight: 0, candidates: [] };
    }
    const raw: Array<{ entityId: string; tie: OccultTie; weight: number; hasOnward: boolean }> = [];
    for (const t of this.ties) {
      if (!t.active || t.from !== fromId || t.kind !== tieKind) continue;
      if (visited.has(t.to)) continue;
      const dst = this.entities.get(t.to);
      if (!dst) continue;
      let hasOnward = false;
      for (const nextTie of this.ties) {
        if (
          nextTie.active &&
          nextTie.kind === tieKind &&
          nextTie.from === dst.id &&
          nextTie.to !== fromId &&
          !visited.has(nextTie.to) &&
          this.entities.has(nextTie.to)
        ) {
          hasOnward = true;
          break;
        }
      }
      const prefBonus = preferredIds?.has(dst.id) ? 1.25 : 1;
      const score = t.weight * (1 + dst.trueNameMark * 0.005) * prefBonus;
      raw.push({ entityId: dst.id, tie: t, weight: score, hasOnward });
    }
    raw.sort((a, b) => Number(b.hasOnward) - Number(a.hasOnward) || b.weight - a.weight);
    const candidates = raw.map(({ entityId, tie, weight }) => ({ entityId, tie, weight }));
    const best = candidates[0] ?? null;
    return {
      nextId: best?.entityId ?? null,
      tie: best?.tie ?? null,
      weight: best?.tie.weight ?? 0,
      candidates,
    };
  }

  // ---- Real Wards, Broken Wards Queue, Veils, Summons, Vows, Consecration -------------

  setWard(channelId: number, entityId: string, hp: number, element = 'faith'): OccultWard | null {
    if (!this.entities.has(entityId)) return null;
    const maxHp = Math.max(1, hp);
    const ward: OccultWard = { channelId, entityId, hp: maxHp, maxHp, element };
    this.wards.set(channelId, ward);
    this.syncEntityHalos();
    return ward;
  }

  removeWard(channelId: number): boolean {
    const removed = this.wards.delete(channelId);
    this.brokenWardAttackers.delete(channelId);
    if (removed) this.syncEntityHalos();
    return removed;
  }

  drainBrokenWards(): number[] {
    return this.brokenWards.splice(0, this.brokenWards.length);
  }

  takeBrokenWardAttacker(channelId: number): string | undefined {
    const attacker = this.brokenWardAttackers.get(channelId);
    if (attacker !== undefined) this.brokenWardAttackers.delete(channelId);
    return attacker;
  }

  private pushBrokenWard(channelId: number, attackerId?: string): void {
    if (!this.brokenWards.includes(channelId)) {
      this.brokenWards.push(channelId);
    }
    if (attackerId && this.entities.has(attackerId)) {
      this.brokenWardAttackers.set(channelId, attackerId);
    }
    this.brokenWardsTotal++;
  }

  /**
   * Active wards on `entityId` intercept incoming hostile conduits/measures.
   * When a ward's HP drops to 0, its `channelId` is pushed to `brokenWards`.
   */
  interceptWard(
    entityId: string,
    measure: string,
    amount: number,
    attackerId?: string,
  ): OccultInterceptResult {
    if (!(amount > 0)) return { intercepted: 0, remaining: 0, brokenWards: [] };
    let remaining = amount;
    let intercepted = 0;
    const brokenWards: number[] = [];

    for (const [channelId, ward] of [...this.wards.entries()]) {
      if (ward.entityId !== entityId || ward.hp <= 0 || remaining <= 1e-12) continue;
      // Elemental ward efficiency: faith/aether/vow wards resist corruption/hex/dread strongly.
      const eff =
        (ward.element === 'faith' || ward.element === 'aether' || ward.element === 'vow') &&
        (measure === 'corruption' || measure === 'hex' || measure === 'dread')
          ? 1.15
          : 1.0;
      const incomingWardDmg = remaining / eff;
      const absorbedHp = Math.min(ward.hp, incomingWardDmg);
      ward.hp -= absorbedHp;
      const blockedAmount = Math.min(remaining, absorbedHp * eff);
      intercepted += blockedAmount;
      remaining -= blockedAmount;
      if (ward.hp <= 1e-9) {
        ward.hp = 0;
        this.wards.delete(channelId);
        brokenWards.push(channelId);
        this.pushBrokenWard(
          channelId,
          attackerId && attackerId !== entityId ? attackerId : undefined,
        );
        this.logEvent(entityId, 'WARD SHATTER!', '#22d3ee', 2.8);
      }
    }

    if (intercepted > 0) this.syncEntityHalos();
    return { intercepted, remaining: Math.max(0, remaining), brokenWards };
  }

  setVeil(channelId: number, entityId: string, strength: number): OccultVeil | null {
    if (!this.entities.has(entityId)) return null;
    const veil: OccultVeil = { channelId, entityId, strength: Math.max(1, strength) };
    this.veils.set(channelId, veil);
    this.syncEntityHalos();
    return veil;
  }

  removeVeil(channelId: number): boolean {
    const removed = this.veils.delete(channelId);
    if (removed) this.syncEntityHalos();
    return removed;
  }

  totalVeilOf(entityId: string): number {
    let total = 0;
    for (const v of this.veils.values()) {
      if (v.entityId === entityId) total += v.strength;
    }
    const e = this.entities.get(entityId);
    if (e && e.conceal.has(-1)) {
      total += (e.conceal.get(-1) ?? 0) * 50;
    }
    return total;
  }

  isMaskedByVeil(entityId: string, pierce = 0): boolean {
    const e = this.entities.get(entityId);
    if (!e) return true;
    const totalVeil = this.totalVeilOf(entityId);
    if (totalVeil <= 0) return false;
    return totalVeil - e.trueNameMark * 0.5 > pierce;
  }

  spawnSummon(
    channelId: number,
    anchorEntityId: string,
    measure: string,
    power = 40,
  ): OccultEntity | null {
    const anchor = this.entities.get(anchorEntityId);
    if (!anchor) return null;
    if (this.summons.has(channelId)) {
      this.banishSummon(channelId);
    }

    const cleanMeasure = isOccultMeasure(measure) ? measure : 'spirit';
    const id = `summon_${cleanMeasure}_${channelId}`;
    const angle = ((channelId * 1.73 + 0.5) % (Math.PI * 2));
    const spawnRadius = 0.17;
    let hx = clamp(anchor.hint[0] + spawnRadius * Math.cos(angle), 0.08, 0.92);
    let hy = clamp(anchor.hint[1] + spawnRadius * Math.sin(angle), 0.08, 0.92);
    let bestMinDist = -1;
    for (let k = 0; k < 8; k++) {
      const a = angle + k * (Math.PI / 4);
      const cx = clamp(anchor.hint[0] + spawnRadius * Math.cos(a), 0.08, 0.92);
      const cy = clamp(anchor.hint[1] + spawnRadius * Math.sin(a), 0.08, 0.92);
      let minDist = Infinity;
      for (const ent of this.entities.values()) {
        const d = Math.hypot(cx - ent.hint[0], cy - ent.hint[1]);
        if (d < minDist) minDist = d;
      }
      if (minDist > bestMinDist) {
        bestMinDist = minDist;
        hx = cx;
        hy = cy;
      }
    }
    const p = clamp(power, 10, 100);

    const init: Partial<Record<OccultMeasureName, number>> = {
      spirit: clamp(p * 0.9, 10, 100),
      vitality: clamp(p * 0.85, 10, 100),
      resonance: clamp(p * 0.8, 10, 100),
      aether: clamp(p * 0.7, 10, 100),
      [cleanMeasure]: clamp(p, 15, 100),
    };

    const summon = createEntity({
      id,
      name: `Summoned ${cleanMeasure[0]!.toUpperCase()}${cleanMeasure.slice(1)} #${channelId}`,
      role: 'Bound Manifestation',
      kind: 'summon',
      bloodlineId: anchor.bloodlineId,
      covenantId: anchor.covenantId,
      sanctumId: anchor.sanctumId,
      relicId: anchor.relicId,
      circle: anchor.circle,
      hint: [hx, hy],
      isSummon: true,
      summonChannelId: channelId,
      init,
    });

    this.entities.set(id, summon);
    this.summons.set(channelId, id);

    // Link summon to summoner via reversible covenant + resonance ties.
    this.ties.push(
      makeTie(this.nextTieId++, anchor.id, id, 'covenant', 0.88, channelId),
      makeTie(this.nextTieId++, id, anchor.id, 'covenant', 0.88, channelId),
      makeTie(this.nextTieId++, anchor.id, id, 'resonance', 0.84, channelId),
      makeTie(this.nextTieId++, id, anchor.id, 'resonance', 0.84, channelId),
    );
    this.logEvent(id, 'SUMMONED!', '#2dd4bf', 2.6);

    return summon;
  }

  banishSummon(channelId: number): boolean {
    const summonId = this.summons.get(channelId);
    if (!summonId) return false;
    this.summons.delete(channelId);
    this.entities.delete(summonId);
    for (let i = this.ties.length - 1; i >= 0; i--) {
      const t = this.ties[i]!;
      if (t.temporaryChannelId === channelId || t.from === summonId || t.to === summonId) {
        this.ties.splice(i, 1);
      }
    }
    for (const [wid, w] of [...this.wards.entries()]) {
      if (w.entityId === summonId) {
        this.wards.delete(wid);
        this.brokenWardAttackers.delete(wid);
      }
    }
    for (const [vid, v] of [...this.veils.entries()]) {
      if (v.entityId === summonId) this.veils.delete(vid);
    }
    this.syncEntityHalos();
    return true;
  }

  bindVow(
    channelId: number,
    fromId: string,
    toId: string,
    weight = 0.85,
    kind: TieKind = 'covenant',
  ): OccultVowBinding | null {
    const a = this.entities.get(fromId);
    const b = this.entities.get(toId);
    if (!a || !b || fromId === toId) return null;
    if (this.vows.has(channelId)) this.unbindVow(channelId);

    const t1 = makeTie(this.nextTieId++, fromId, toId, kind, weight, channelId);
    const t2 = makeTie(this.nextTieId++, toId, fromId, kind, weight, channelId);
    this.ties.push(t1, t2);
    const prevFromVow = a.stats.vow;
    const prevToVow = b.stats.vow;
    a.stats.vow = clamp(prevFromVow + 10, 0, 100);
    b.stats.vow = clamp(prevToVow + 10, 0, 100);
    const fromVowDelta = a.stats.vow - prevFromVow;
    const toVowDelta = b.stats.vow - prevToVow;

    const binding: OccultVowBinding = {
      channelId,
      fromId,
      toId,
      kind,
      tieIds: [t1.id, t2.id],
      fromVowDelta,
      toVowDelta,
    };
    this.vows.set(channelId, binding);
    this.logEvent(fromId, 'VOW BOUND!', '#3b82f6');
    return binding;
  }

  unbindVow(channelId: number): boolean {
    const binding = this.vows.get(channelId);
    if (!binding) return false;
    this.vows.delete(channelId);
    const a = this.entities.get(binding.fromId);
    if (a && binding.fromVowDelta > 0) {
      a.stats.vow = clamp(a.stats.vow - binding.fromVowDelta, 0, 100);
    }
    const b = this.entities.get(binding.toId);
    if (b && binding.toVowDelta > 0) {
      b.stats.vow = clamp(b.stats.vow - binding.toVowDelta, 0, 100);
    }
    const removeSet = new Set(binding.tieIds);
    for (let i = this.ties.length - 1; i >= 0; i--) {
      const t = this.ties[i]!;
      if (removeSet.has(t.id) || t.temporaryChannelId === channelId) {
        this.ties.splice(i, 1);
      }
    }
    return true;
  }

  setConsecration(
    channelId: number,
    entityIds: readonly string[],
    measure = 'faith',
    multiplier = 1.5,
  ): OccultConsecration {
    const valid = entityIds.filter((id) => this.entities.has(id));
    const rec: OccultConsecration = {
      channelId,
      entityIds: valid,
      measure,
      multiplier: clamp(multiplier, 1.05, 4.0),
    };
    this.consecrations.set(channelId, rec);
    this.syncEntityHalos();
    if (valid[0]) this.logEvent(valid[0], 'CONSECRATED!', '#fbbf24');
    return rec;
  }

  removeConsecration(channelId: number): boolean {
    const removed = this.consecrations.delete(channelId);
    if (removed) this.syncEntityHalos();
    return removed;
  }

  private consecrationMultiplierFor(entityId: string, measure: OccultMeasureName): number {
    let mult = 1;
    for (const c of this.consecrations.values()) {
      if (!c.entityIds.includes(entityId)) continue;
      const cIsProfane = PROFANE_CONSECRATION_MEASURES.has(c.measure);
      const cIsSanctified =
        isOccultMeasure(c.measure) && SANCTIFIED_OCCULT_MEASURES.has(c.measure);
      const aligned =
        c.measure === measure ||
        (cIsProfane && HOSTILE_OCCULT_MEASURES.has(measure)) ||
        (cIsSanctified && SANCTIFIED_OCCULT_MEASURES.has(measure));
      if (aligned) {
        mult *= c.multiplier;
      }
    }
    return clamp(mult, 1, 4);
  }

  // ---- Real Occult Mechanics (Strictly Honest Absorption) -----------------------------

  channel(
    entityIds: readonly string[],
    measure: string,
    amount: number,
    opts?: { hostile?: boolean; bypassWard?: boolean; attackerId?: string },
  ): OccultChannelResult {
    const brokenWards: number[] = [];
    const affected: string[] = [];
    if (!isOccultMeasure(measure) || !(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, saturated: true, intercepted: 0, brokenWards, affected };
    }
    const entities = entityIds
      .map((id) => this.entities.get(id))
      .filter((e): e is OccultEntity => e !== undefined);
    if (entities.length === 0) {
      return { absorbed: 0, saturated: true, intercepted: 0, brokenWards, affected };
    }

    const isHostile = opts?.hostile ?? HOSTILE_OCCULT_MEASURES.has(measure);
    const share = amount / entities.length;
    let absorbed = 0;
    let interceptedTotal = 0;
    let anyRoom = false;

    for (const e of entities) {
      let rem = share;
      if (isHostile && !opts?.bypassWard) {
        const inter = this.interceptWard(e.id, measure, rem, opts?.attackerId);
        interceptedTotal += inter.intercepted;
        absorbed += inter.intercepted;
        rem = inter.remaining;
        for (const wid of inter.brokenWards) brokenWards.push(wid);
      }
      if (rem <= 1e-12) continue;

      const mult = this.consecrationMultiplierFor(e.id, measure);
      const room = Math.max(0, 100 - e.stats[measure]);
      if (room > 1e-9) anyRoom = true;
      const delta = Math.min(room, rem * mult);
      if (delta > 0) {
        e.stats[measure] = clamp(e.stats[measure] + delta, 0, 100);
        const spent = Math.min(rem, delta / mult);
        absorbed += spent;
        affected.push(e.id);
      }
    }

    return {
      absorbed: clamp(absorbed, 0, amount),
      saturated: !anyRoom && interceptedTotal <= 1e-9 || absorbed < amount - 1e-6,
      intercepted: interceptedTotal,
      brokenWards,
      affected,
    };
  }

  purge(
    entityIds: readonly string[],
    _measure: string,
    amount: number,
    strength = 1.0,
  ): OccultPurgeResult {
    const snappedTies: number[] = [];
    const affected: string[] = [];
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, purged: 0, snappedTies, affected };
    }
    const entities = entityIds
      .map((id) => this.entities.get(id))
      .filter((e): e is OccultEntity => e !== undefined);
    if (entities.length === 0) return { absorbed: 0, purged: 0, snappedTies, affected };

    const eff = clamp(strength, 0.25, 4);
    const share = amount / entities.length;
    let absorbed = 0;
    let purged = 0;

    for (const e of entities) {
      let rem = share;

      // Snap active curse ties attached to `e` first so purge breaks active maledictions cleanly.
      for (const t of this.ties) {
        if (rem < 4) break;
        if (!t.active || t.kind !== 'curse') continue;
        if (t.from !== e.id && t.to !== e.id) continue;
        const cost = (t.weight * 12) / eff;
        if (rem < cost) continue;
        t.active = false;
        for (const rev of this.ties) {
          if (rev.active && rev.kind === 'curse' && rev.from === t.to && rev.to === t.from) {
            rev.active = false;
          }
        }
        rem -= cost;
        absorbed += cost;
        snappedTies.push(t.id);
        if (!affected.includes(e.id)) affected.push(e.id);
      }

      const impure = e.stats.corruption + e.stats.hex + e.stats.dread;
      if (rem > 1e-9 && impure > 1e-9) {
        const clean = Math.min(impure, rem * eff);
        const ratio = clean / impure;
        e.stats.corruption = clamp(e.stats.corruption * (1 - ratio), 0, 100);
        e.stats.hex = clamp(e.stats.hex * (1 - ratio), 0, 100);
        e.stats.dread = clamp(e.stats.dread * (1 - ratio), 0, 100);
        const spent = Math.min(rem, clean / eff);
        rem -= spent;
        absorbed += spent;
        purged += clean;
        if (!affected.includes(e.id)) affected.push(e.id);
      }
    }

    if ((purged > 0 || snappedTies.length > 0) && affected[0]) {
      this.logEvent(affected[0], 'PURGED!', '#facc15');
    }

    return { absorbed: clamp(absorbed, 0, amount), purged, snappedTies, affected };
  }

  markTrueName(
    entityId: string,
    _measure: string,
    amount: number,
    strength = 1.0,
  ): { absorbed: number; trueNameMark: number; resonance: number } {
    const e = this.entities.get(entityId);
    if (!e || !(amount > 0)) {
      return { absorbed: 0, trueNameMark: e?.trueNameMark ?? 0, resonance: e?.stats.resonance ?? 0 };
    }
    const eff = clamp(strength, 0.25, 4);
    const markRoom = Math.max(0, 100 - e.trueNameMark);
    const resRoom = Math.max(0, 100 - e.stats.resonance);
    if (markRoom <= 1e-9 && resRoom <= 1e-9) {
      return { absorbed: 0, trueNameMark: e.trueNameMark, resonance: e.stats.resonance };
    }
    const markGain = Math.min(markRoom, amount * eff * 0.8);
    e.trueNameMark = clamp(e.trueNameMark + markGain, 0, 100);
    let used = markGain / (eff * 0.8);
    const rem = Math.max(0, amount - used);
    if (rem > 0 && resRoom > 0) {
      const resGain = Math.min(resRoom, rem * eff * 0.6);
      e.stats.resonance = clamp(e.stats.resonance + resGain, 0, 100);
      used += resGain / (eff * 0.6);
    }
    return {
      absorbed: clamp(used, 0, amount),
      trueNameMark: e.trueNameMark,
      resonance: e.stats.resonance,
    };
  }

  transfuse(
    fromId: string,
    toId: string,
    measure: string,
    amount: number,
    ratio = 0.85,
  ): OccultTransfuseResult {
    const src = this.entities.get(fromId);
    const dst = this.entities.get(toId);
    if (!src || !dst || fromId === toId || !isOccultMeasure(measure) || !(amount > 0)) {
      return { absorbed: 0, transferred: 0 };
    }
    const effRatio = clamp(ratio, 0.1, 1.0);
    const avail = src.stats[measure];
    const room = Math.max(0, 100 - dst.stats[measure]);
    if (avail <= 1e-9 || room <= 1e-9) {
      return { absorbed: 0, transferred: 0 };
    }
    const maxDraw = Math.min(amount, avail, room / effRatio);
    if (maxDraw <= 1e-9) return { absorbed: 0, transferred: 0 };
    const delivered = maxDraw * effRatio;
    src.stats[measure] = clamp(src.stats[measure] - maxDraw, 0, 100);
    dst.stats[measure] = clamp(dst.stats[measure] + delivered, 0, 100);
    return { absorbed: clamp(maxDraw, 0, amount), transferred: delivered };
  }

  severTie(
    entityId: string,
    _measure: string,
    amount: number,
    strength = 1.0,
    kindFilter?: TieKind,
    preferredPeerId?: string,
  ): OccultSeverResult {
    if (!this.entities.has(entityId) || !(amount > 0)) {
      return { absorbed: 0, severedTie: null };
    }
    const priority: Record<TieKind, number> = { curse: 0, covenant: 1, resonance: 2, bloodline: 3 };
    const touchesPreferred = (t: OccultTie): number =>
      preferredPeerId !== undefined && (t.from === preferredPeerId || t.to === preferredPeerId) ? 0 : 1;
    const candidates = this.ties
      .filter((t) => t.active && (t.from === entityId || t.to === entityId) && (!kindFilter || t.kind === kindFilter))
      .sort(
        (a, b) =>
          priority[a.kind] - priority[b.kind] ||
          touchesPreferred(a) - touchesPreferred(b) ||
          b.weight - a.weight,
      );

    const target = candidates[0];
    if (!target) return { absorbed: 0, severedTie: null };
    const eff = clamp(strength, 0.25, 4);
    const cost = (target.weight * 22) / eff;
    if (amount < cost) return { absorbed: 0, severedTie: null };

    target.active = false;
    for (const rev of this.ties) {
      if (rev.active && rev.kind === target.kind && rev.from === target.to && rev.to === target.from) {
        rev.active = false;
      }
    }
    this.logEvent(entityId, 'TIE SEVERED!', '#f43f5e', 2.6);
    return { absorbed: clamp(cost, 0, amount), severedTie: target };
  }

  // ---- Pure 0D Divination (Respecting Veils & True-Name Marks) ------------------------

  divine_entity(entityIds: readonly string[], pierce = 0): OccultDivineEntityResult {
    const revealedIds: string[] = [];
    const maskedIds: string[] = [];
    const entities: OccultEntity[] = [];
    for (const id of entityIds) {
      const e = this.entities.get(id);
      if (!e) continue;
      if (this.isMaskedByVeil(id, pierce)) {
        maskedIds.push(id);
      } else {
        revealedIds.push(id);
        entities.push(e);
      }
    }
    return { revealedIds, maskedIds, entities };
  }

  divine_measure(
    entityIds: readonly string[],
    measure: OccultMeasureName,
    threshold: number,
    pierce = 0,
  ): OccultDivineMeasureResult {
    let max = 0;
    let sum = 0;
    const matchedIds: string[] = [];
    const maskedIds: string[] = [];
    for (const id of entityIds) {
      const e = this.entities.get(id);
      if (!e) continue;
      if (this.isMaskedByVeil(id, pierce)) {
        maskedIds.push(id);
        continue;
      }
      const v = e.stats[measure];
      if (v > max) max = v;
      sum += v;
      if (v >= threshold) matchedIds.push(id);
    }
    return { triggered: matchedIds.length > 0 || max >= threshold, max, sum, matchedIds, maskedIds };
  }

  // ---- Interactive World Actions ------------------------------------------------------

  toggleWards(): void {
    const active = this.wards.has(-1) || this.wards.has(-2);
    if (active) {
      this.removeWard(-1);
      this.removeWard(-2);
    } else {
      this.setWard(-1, 'altar', 60, 'faith');
      this.setWard(-2, 'heir', 50, 'faith');
    }
  }

  awakenRelics(): void {
    for (const id of ['chalice', 'mirror', 'portrait', 'seal']) {
      const e = this.entities.get(id);
      if (!e) continue;
      e.stats.spirit = clamp(e.stats.spirit + 25, 0, 100);
      e.stats.resonance = clamp(e.stats.resonance + 22, 0, 100);
      e.stats.omen = clamp(e.stats.omen + 15, 0, 100);
      e.stats.aether = clamp(e.stats.aether + 18, 0, 100);
    }
  }

  purifyAltar(): void {
    for (const e of this.entities.values()) {
      if (e.circle <= 2) {
        e.stats.corruption = Math.max(0, e.stats.corruption - 25);
        e.stats.hex = Math.max(0, e.stats.hex - 20);
        e.stats.dread = Math.max(0, e.stats.dread - 18);
        e.stats.vitality = clamp(e.stats.vitality + 14, 0, 100);
        e.stats.faith = clamp(e.stats.faith + 10, 0, 100);
      } else {
        e.stats.corruption = Math.max(0, e.stats.corruption - 20);
        e.stats.hex = Math.max(0, e.stats.hex - 18);
        e.stats.dread = Math.max(0, e.stats.dread - 16);
      }
    }
  }

  toggleBloodline(): void {
    for (const t of this.ties) {
      const isPair =
        (t.from === 'chalice' && t.to === 'heir') ||
        (t.from === 'heir' && t.to === 'chalice') ||
        (t.from === 'matriarch' && t.to === 'heir') ||
        (t.from === 'heir' && t.to === 'matriarch');
      if (isPair && t.kind === 'bloodline') t.active = !t.active;
    }
  }

  inscribeSigil(): OccultEntity {
    const n = ++this.extraCount;
    const id = `sigil_${n}`;
    const ang = (n * 1.9 + 0.4) % (Math.PI * 2);
    const e = createEntity({
      id,
      name: `Bound Sigil #${n}`,
      role: 'Inscribed Anchor',
      kind: 'relic',
      bloodlineId: 'covenant',
      covenantId: 'inner_covenant',
      sanctumId: 'inner_sanctum',
      relicId: id,
      circle: 2,
      hint: [clamp(0.5 + 0.28 * Math.cos(ang), 0.1, 0.9), clamp(0.5 + 0.28 * Math.sin(ang), 0.1, 0.9)],
      init: { spirit: 42, resonance: 48, aether: 44, omen: 10, vitality: 78 },
    });
    this.entities.set(id, e);
    for (const peer of ['altar', 'chalice', 'mirror']) {
      this.ties.push(makeTie(this.nextTieId++, id, peer, 'resonance', 0.74));
      this.ties.push(makeTie(this.nextTieId++, peer, id, 'resonance', 0.74));
    }
    return e;
  }

  syncThreadArray(): void {
    this.threads.length = 0;
    for (const th of this.activeThreads.values()) {
      this.threads.push(th);
    }
  }

  // ---- Organic 0D Simulation Step -----------------------------------------------------

  step(dt: number): void {
    if (!(dt > 0)) return;
    this.syncEntityHalos();

    // 1. Sympathetic omen echoes across resonance ties, and subtle dread bleed across curse ties.
    const addOmen = new Map<string, number>();
    const addDread = new Map<string, number>();
    for (const t of this.ties) {
      if (!t.active) continue;
      const a = this.entities.get(t.from);
      const b = this.entities.get(t.to);
      if (!a || !b) continue;
      if (t.kind === 'resonance' && t.weight >= 0.6 && a.stats.omen > 12 && a.stats.omen > b.stats.omen) {
        const diff = (a.stats.omen - b.stats.omen) * 0.04 * t.weight * dt;
        addOmen.set(b.id, (addOmen.get(b.id) ?? 0) + diff);
      }
      if (t.kind === 'curse' && a.stats.hex > 12 && a.stats.dread > b.stats.dread) {
        const bleed = (a.stats.dread - b.stats.dread) * 0.03 * t.weight * dt;
        addDread.set(b.id, (addDread.get(b.id) ?? 0) + bleed);
      }
    }

    for (const e of this.entities.values()) {
      e.stats.omen = clamp((e.stats.omen + (addOmen.get(e.id) ?? 0)) * Math.exp(-0.04 * dt), 0, 100);
      e.stats.dread = clamp((e.stats.dread + (addDread.get(e.id) ?? 0)) * Math.exp(-0.025 * dt), 0, 100);
      e.stats.resonance = clamp(e.stats.resonance * Math.exp(-0.02 * dt), 0, 100);
      if (e.stats.corruption > 25) {
        e.stats.vitality = clamp(e.stats.vitality - (e.stats.corruption - 25) * 0.08 * dt, 0, 100);
      }
      e.stats.corruption = clamp(e.stats.corruption * Math.exp(-0.015 * dt), 0, 100);
      e.stats.hex = clamp(e.stats.hex * Math.exp(-0.015 * dt), 0, 100);
    }

    for (let i = this.eventLog.length - 1; i >= 0; i--) {
      this.eventLog[i]!.ttl -= dt;
      if (this.eventLog[i]!.ttl <= 0) {
        this.eventLog.splice(i, 1);
      }
    }

    this.syncThreadArray();
    this.t += dt;
  }

  metrics(): Record<string, number> {
    const list = this.entityList();
    const activeTies = this.ties.filter((t) => t.active);
    return {
      entities: list.length,
      summonCount: this.summons.size,
      activeWards: this.wards.size,
      brokenWardsTotal: this.brokenWardsTotal,
      activeVeils: this.veils.size,
      activeConsecrations: this.consecrations.size,
      activeVows: this.vows.size,
      bloodlineTies: activeTies.filter((t) => t.kind === 'bloodline').length,
      covenantTies: activeTies.filter((t) => t.kind === 'covenant').length,
      resonanceTies: activeTies.filter((t) => t.kind === 'resonance').length,
      curseTies: activeTies.filter((t) => t.kind === 'curse').length,
      trueNameMarked: list.filter((e) => e.trueNameMark > 0).length,
      wardedEntities: list.filter((e) => this.wardOf(e) > 0.05).length,
      totalSpirit: list.reduce((s, e) => s + e.stats.spirit, 0),
      totalVitality: list.reduce((s, e) => s + e.stats.vitality, 0),
      totalBlood: list.reduce((s, e) => s + e.stats.blood, 0),
      totalResonance: list.reduce((s, e) => s + e.stats.resonance, 0),
      totalOmen: list.reduce((s, e) => s + e.stats.omen, 0),
      totalCorruption: list.reduce((s, e) => s + e.stats.corruption, 0),
      totalFaith: list.reduce((s, e) => s + e.stats.faith, 0),
      totalAether: list.reduce((s, e) => s + e.stats.aether, 0),
      totalHex: list.reduce((s, e) => s + e.stats.hex, 0),
      totalDread: list.reduce((s, e) => s + e.stats.dread, 0),
      totalMemory: list.reduce((s, e) => s + e.stats.memory, 0),
      totalVow: list.reduce((s, e) => s + e.stats.vow, 0),
    };
  }
}
