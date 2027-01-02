/**
 * Pure 0D Civic & Social Network World (`worlds/social/world.ts` -- `ogmr.social.v1`).
 *
 * ZERO spatial coordinates exist in state or simulation logic. Every interaction occurs
 * on an abstract civic graph of 12 named actors across 4 factions (`guild`, `court`,
 * `watch`, `shadow`), bounded `[0, 100]` levels for all 12 native social measures, dynamic
 * trust/faction/pact/bridge edges, and cleanly reversible civic institutions (`censor`,
 * `amplify`, `forge_pact`, `ostracize`, `polarize`).
 * `hint` exists strictly as `[0, 1] x [0, 1]` layout metadata for the visualiser.
 */
import { clamp } from '../../kits/util.ts';

export type Faction = 'guild' | 'court' | 'watch' | 'shadow';

export const SOCIAL_MEASURE_NAMES = [
  'attention',
  'trust',
  'distrust',
  'rumor',
  'reputation',
  'scandal',
  'influence',
  'fear',
  'morale',
  'legitimacy',
  'solidarity',
  'grievance',
] as const;

export type SocialMeasureName = (typeof SOCIAL_MEASURE_NAMES)[number];

const SOCIAL_MEASURE_SET: ReadonlySet<string> = new Set(SOCIAL_MEASURE_NAMES);

export function isSocialMeasure(name: string): name is SocialMeasureName {
  return SOCIAL_MEASURE_SET.has(name);
}

export const HOSTILE_SOCIAL_MEASURES: ReadonlySet<SocialMeasureName> = new Set([
  'distrust',
  'rumor',
  'scandal',
  'fear',
  'grievance',
]);

export const CONSTRUCTIVE_SOCIAL_MEASURES: ReadonlySet<SocialMeasureName> = new Set([
  'attention',
  'trust',
  'reputation',
  'influence',
  'morale',
  'legitimacy',
  'solidarity',
]);

export type SocialEdgeKind = 'trust' | 'faction' | 'pact' | 'bridge';
export type SocialScope = 'actor' | 'neighbors' | 'faction' | 'rivals' | 'city' | 'bridge' | 'edge';
export type SocialInstitutionKind = 'censor' | 'amplify' | 'forge_pact' | 'ostracize' | 'polarize';

export interface SocialActor {
  id: string;
  name: string;
  role: string;
  faction: Faction;
  originalFaction: Faction;
  /** Resistance to flipping allegiance during `mobilize` (0..100). */
  conviction: number;
  /** Scandal exposure / backlash level (0..100). */
  exposed: number;
  /** Bounded [0, 100] levels for all 12 native social measures. */
  stats: Record<SocialMeasureName, number>;
  /** Convenience accessors synchronized directly with `stats`. */
  attention: number;
  trust: number;
  distrust: number;
  rumor: number;
  reputation: number;
  scandal: number;
  influence: number;
  fear: number;
  morale: number;
  legitimacy: number;
  solidarity: number;
  grievance: number;
  /** Active reversible institution aggregates. */
  censored: number;
  amplified: number;
  ostracized: number;
  polarized: number;
  /** Active modulations keyed by channel/modifier handle (kept synced for UI halos). */
  silence: Map<number, number>;
  amplify: Map<number, number>;
  /** Pure UI layout hint in [0, 1] x [0, 1] (NEVER read by simulation logic). */
  hint: [number, number];
}

export interface SocialEdge {
  id: number;
  from: string;
  to: string;
  trust: number;
  baseTrust: number;
  kind: SocialEdgeKind;
  active: boolean;
  temporaryChannelId?: number;
}

export interface SocialThreadViz {
  id: number;
  fromId: string;
  toId: string;
  progress: number;
  hops: number;
  stealth: number;
  measure?: string;
}

export interface SocialEventLogEntry {
  actorId: string;
  text: string;
  color: string;
  ttl: number;
}

export interface SocialInstitutionSpec {
  actorIds?: readonly string[];
  fromId?: string;
  toId?: string;
  faction?: Faction;
  strength?: number;
  ownerRunId?: number;
}

interface ActiveInstitutionRecord {
  channelId: number;
  kind: SocialInstitutionKind;
  actorIds: string[];
  strength: number;
  ownerRunId?: number;
  edgeDeltas: Array<{ edgeId: number; delta: number }>;
  createdEdgeIds: number[];
  pactPairKey?: string;
}

export interface SocialExpressResult {
  absorbed: number;
  saturated: boolean;
  affected: string[];
  deltas: Record<string, number>;
}

export interface SocialDebateResult {
  absorbed: number;
  debunked: number;
  affected: string[];
}

export interface SocialLeakResult {
  absorbed: number;
  saturated: boolean;
  leaked: number;
  affected: string[];
}

export interface SocialMobilizeResult {
  absorbed: number;
  flippedIds: string[];
  ralliedIds: string[];
}

export interface SocialStepPropResult {
  nextId: string | null;
  edge: SocialEdge | null;
  deliveryFactor: number;
  blockedByCensor: boolean;
  candidates: Array<{ actorId: string; edge: SocialEdge; weight: number }>;
}

export interface SocialSenseMeasureResult {
  triggered: boolean;
  max: number;
  sum: number;
  matchedIds: string[];
}

export interface SocialSenseLeaderResult {
  leaderId: string | null;
  score: number;
  faction: Faction | null;
  actors: string[];
}

export interface SocialSenseSwingResult {
  triggered: boolean;
  swingIds: string[];
  lowestConvictionId: string | null;
  score: number;
}

function defaultStats(init: Partial<Record<SocialMeasureName, number>> = {}): Record<SocialMeasureName, number> {
  return {
    attention: clamp(init.attention ?? 12, 0, 100),
    trust: clamp(init.trust ?? 38, 0, 100),
    distrust: clamp(init.distrust ?? 10, 0, 100),
    rumor: clamp(init.rumor ?? 6, 0, 100),
    reputation: clamp(init.reputation ?? 35, 0, 100),
    scandal: clamp(init.scandal ?? 4, 0, 100),
    influence: clamp(init.influence ?? 24, 0, 100),
    fear: clamp(init.fear ?? 6, 0, 100),
    morale: clamp(init.morale ?? 48, 0, 100),
    legitimacy: clamp(init.legitimacy ?? 40, 0, 100),
    solidarity: clamp(init.solidarity ?? 42, 0, 100),
    grievance: clamp(init.grievance ?? 10, 0, 100),
  };
}

function createActor(
  id: string,
  name: string,
  role: string,
  faction: Faction,
  conviction: number,
  hint: [number, number],
  init: Partial<Record<SocialMeasureName, number>> = {},
): SocialActor {
  const stats = defaultStats(init);
  const actor: SocialActor = {
    id,
    name,
    role,
    faction,
    originalFaction: faction,
    conviction: clamp(conviction, 5, 100),
    exposed: 0,
    stats,
    get attention() { return stats.attention; },
    set attention(v: number) { stats.attention = clamp(v, 0, 100); },
    get trust() { return stats.trust; },
    set trust(v: number) { stats.trust = clamp(v, 0, 100); },
    get distrust() { return stats.distrust; },
    set distrust(v: number) { stats.distrust = clamp(v, 0, 100); },
    get rumor() { return stats.rumor; },
    set rumor(v: number) { stats.rumor = clamp(v, 0, 100); },
    get reputation() { return stats.reputation; },
    set reputation(v: number) { stats.reputation = clamp(v, 0, 100); },
    get scandal() { return stats.scandal; },
    set scandal(v: number) { stats.scandal = clamp(v, 0, 100); },
    get influence() { return stats.influence; },
    set influence(v: number) { stats.influence = clamp(v, 0, 100); },
    get fear() { return stats.fear; },
    set fear(v: number) { stats.fear = clamp(v, 0, 100); },
    get morale() { return stats.morale; },
    set morale(v: number) { stats.morale = clamp(v, 0, 100); },
    get legitimacy() { return stats.legitimacy; },
    set legitimacy(v: number) { stats.legitimacy = clamp(v, 0, 100); },
    get solidarity() { return stats.solidarity; },
    set solidarity(v: number) { stats.solidarity = clamp(v, 0, 100); },
    get grievance() { return stats.grievance; },
    set grievance(v: number) { stats.grievance = clamp(v, 0, 100); },
    censored: 0,
    amplified: 1,
    ostracized: 0,
    polarized: 0,
    silence: new Map(),
    amplify: new Map(),
    hint,
  };
  return actor;
}

export class SocialWorld {
  readonly actors = new Map<string, SocialActor>();
  readonly edges: SocialEdge[] = [];
  /** Live UI pulse animation threads along graph edges. */
  readonly threads: SocialThreadViz[] = [];
  /** Backwards-compatible map view of live propagating threads for UI animation. */
  readonly activeThreads = new Map<number, SocialThreadViz>();
  readonly institutions = new Map<number, ActiveInstitutionRecord>();
  readonly eventLog: SocialEventLogEntry[] = [];
  t = 0;

  private readonly pactPairOwners = new Map<
    string,
    { owners: Set<number>; edgeIds: [number, number] }
  >();
  private nextEdgeId = 1;
  private extraCount = 0;

  constructor(stage = false) {
    this.buildHarbourCity(stage);
  }

  logEvent(actorId: string, text: string, color: string, ttl = 2.4): void {
    this.eventLog.push({ actorId, text, color, ttl });
    if (this.eventLog.length > 48) {
      this.eventLog.splice(0, this.eventLog.length - 48);
    }
  }

  private buildHarbourCity(stage: boolean): void {
    const add = (
      id: string,
      name: string,
      role: string,
      faction: Faction,
      conviction: number,
      hint: [number, number],
      init: Partial<Record<SocialMeasureName, number>> = {},
    ) => {
      this.actors.set(id, createActor(id, name, role, faction, conviction, hint, init));
    };

    // Guild (merchants, dock brokers & tavern -- includes swing brokers)
    add('tavern', 'Tavern Keeper', 'Gossip Hub', 'guild', 30, [0.16, 0.56], {
      attention: stage ? 42 : 24, rumor: stage ? 24 : 10, fear: stage ? 20 : 6, influence: 24, morale: 52, solidarity: 44, grievance: 16,
    });
    add('broker', 'Harbour Broker', 'Swing Trade Envoy', 'guild', 26, [0.30, 0.34], {
      trust: 48, reputation: 42, fear: stage ? 14 : 6, influence: 36, legitimacy: 38, grievance: 14,
    });
    add('guildmaster', 'Guildmaster', 'Council Voice', 'guild', 76, [0.30, 0.68], {
      trust: 52, reputation: 58, influence: 54, legitimacy: 55, solidarity: 62,
    });

    // Court (nobles, heralds & judges)
    add('herald', 'Town Herald', 'Public Crier', 'court', 36, [0.54, 0.22], {
      attention: stage ? 45 : 32, fear: stage ? 16 : 6, influence: 40, reputation: 38, legitimacy: 46, rumor: 8,
    });
    add('magistrate', 'Magistrate', 'High Judge', 'court', 80, [0.74, 0.24], {
      trust: 54, reputation: 66, influence: 62, legitimacy: 74, solidarity: 50, scandal: stage ? 18 : 6,
    });
    add('duchess', 'Lady Veren', 'Court Patron', 'court', 68, [0.86, 0.42], {
      trust: 40, reputation: 62, influence: 58, legitimacy: 60, scandal: stage ? 20 : 8,
    });

    // Watch (city guards & censors)
    add('captain', 'Watch Captain', 'City Guard', 'watch', 72, [0.56, 0.50], {
      trust: 46, fear: 8, influence: 42, morale: 58, legitimacy: 56, solidarity: 60,
    });
    add('censor', 'Chief Censor', 'Info Warden', 'watch', 74, [0.74, 0.62], {
      trust: 34, attention: 32, influence: 46, distrust: 24, legitimacy: 48,
    });
    add('patrol', 'Dock Patrol', 'Swing Street Watch', 'watch', 30, [0.50, 0.68], {
      trust: 34, fear: 8, influence: 20, morale: 40, grievance: 22,
    });

    // Shadow (underground informants & pamphleteers)
    add('whisper', 'Whisper Broker', 'Informant', 'shadow', 70, [0.22, 0.84], {
      trust: 22, distrust: 34, attention: 28, rumor: stage ? 34 : 16, scandal: 14, influence: 38, grievance: 28,
    });
    add('smuggler', 'Dock Smuggler', 'Swing Courier', 'shadow', 28, [0.54, 0.86], {
      trust: 20, distrust: 28, rumor: 14, influence: 24, grievance: 26,
    });
    add('oracle', 'Alley Scribe', 'Pamphleteer', 'shadow', 54, [0.80, 0.82], {
      attention: 30, rumor: stage ? 26 : 14, scandal: 16, influence: 34, grievance: 30,
    });

    const link = (a: string, b: string, trust: number, kind: SocialEdgeKind) => {
      this.edges.push({ id: this.nextEdgeId++, from: a, to: b, trust, baseTrust: trust, kind, active: true });
      this.edges.push({ id: this.nextEdgeId++, from: b, to: a, trust, baseTrust: trust, kind, active: true });
    };

    // Intra-faction dense ties
    link('tavern', 'broker', 0.82, 'faction');
    link('tavern', 'guildmaster', 0.72, 'faction');
    link('broker', 'guildmaster', 0.88, 'faction');
    link('herald', 'magistrate', 0.85, 'faction');
    link('magistrate', 'duchess', 0.80, 'faction');
    link('herald', 'duchess', 0.65, 'faction');
    link('captain', 'censor', 0.86, 'faction');
    link('captain', 'patrol', 0.84, 'faction');
    link('censor', 'patrol', 0.62, 'faction');
    link('whisper', 'smuggler', 0.78, 'faction');
    link('smuggler', 'oracle', 0.74, 'faction');
    link('whisper', 'oracle', 0.68, 'faction');

    // Cross-faction bridges & civic trust links
    link('broker', 'herald', 0.66, 'bridge');
    link('guildmaster', 'magistrate', 0.54, 'bridge');
    link('tavern', 'whisper', 0.70, 'bridge');
    link('tavern', 'patrol', 0.50, 'trust');
    link('herald', 'captain', 0.72, 'bridge');
    link('magistrate', 'censor', 0.76, 'bridge');
    link('duchess', 'censor', 0.58, 'trust');
    link('duchess', 'oracle', 0.36, 'bridge');
    link('patrol', 'smuggler', 0.42, 'bridge');
    link('broker', 'captain', 0.55, 'trust');
  }

  actor(id: string): SocialActor | undefined {
    return this.actors.get(id);
  }

  actorList(): SocialActor[] {
    return [...this.actors.values()];
  }

  neighbors(id: string, minTrust = 0): Array<{ actor: SocialActor; trust: number; edge: SocialEdge }> {
    const out: Array<{ actor: SocialActor; trust: number; edge: SocialEdge }> = [];
    for (const e of this.edges) {
      if (!e.active || e.from !== id || e.trust < minTrust) continue;
      const to = this.actors.get(e.to);
      if (to) out.push({ actor: to, trust: e.trust, edge: e });
    }
    return out;
  }

  silenceOf(a: SocialActor, exemptRunId?: number): number {
    let s = 0;
    for (const [channelId, v] of a.silence.entries()) {
      if (exemptRunId !== undefined) {
        const inst = this.institutions.get(channelId);
        if (inst && inst.ownerRunId === exemptRunId) continue;
      }
      s += v;
    }
    return clamp(s, 0, 1);
  }

  amplifyOf(a: SocialActor): number {
    let f = 1;
    for (const v of a.amplify.values()) f *= v;
    return clamp(f, 0.2, 6);
  }

  private syncActorInstitutionFlags(): void {
    for (const a of this.actors.values()) {
      a.censored = this.silenceOf(a);
      a.amplified = this.amplifyOf(a);
      a.ostracized = 0;
      a.polarized = 0;
    }
    for (const inst of this.institutions.values()) {
      if (inst.kind === 'ostracize') {
        for (const id of inst.actorIds) {
          const a = this.actors.get(id);
          if (a) a.ostracized = clamp(a.ostracized + inst.strength, 0, 1);
        }
      } else if (inst.kind === 'polarize') {
        for (const id of inst.actorIds) {
          const a = this.actors.get(id);
          if (a) a.polarized = clamp(a.polarized + inst.strength, 0, 1);
        }
      }
    }
  }

  // ---- Pure 0D Scope Resolution -------------------------------------------------------

  resolveScope(scope: SocialScope, actorId: string, factionOrTargetId?: Faction | string, depth = 1): string[] {
    const start = this.actors.get(actorId) ?? this.actorList()[0];
    if (!start) return [];

    switch (scope) {
      case 'actor':
        return [start.id];

      case 'edge': {
        if (factionOrTargetId && this.actors.has(factionOrTargetId)) {
          return factionOrTargetId === start.id ? [start.id] : [start.id, factionOrTargetId];
        }
        const firstNbr = this.neighbors(start.id)[0];
        return firstNbr ? [start.id, firstNbr.actor.id] : [start.id];
      }

      case 'neighbors': {
        const maxDepth = Math.max(1, Math.floor(depth));
        const seen = new Set<string>([start.id]);
        const out: string[] = [];
        const queue: Array<{ id: string; d: number }> = [{ id: start.id, d: 0 }];
        while (queue.length > 0) {
          const cur = queue.shift()!;
          if (cur.d >= maxDepth) continue;
          for (const e of this.edges) {
            if (!e.active || e.from !== cur.id) continue;
            if (seen.has(e.to)) continue;
            seen.add(e.to);
            out.push(e.to);
            queue.push({ id: e.to, d: cur.d + 1 });
          }
        }
        return out;
      }

      case 'faction': {
        const targetFaction = (factionOrTargetId as Faction | undefined) ?? start.faction;
        return this.actorList().filter((a) => a.faction === targetFaction).map((a) => a.id);
      }

      case 'rivals': {
        const targetFaction = (factionOrTargetId as Faction | undefined) ?? start.faction;
        return this.actorList().filter((a) => a.faction !== targetFaction).map((a) => a.id);
      }

      case 'city':
        return this.actorList().map((a) => a.id);

      case 'bridge': {
        const ordered: string[] = [];
        const addUnique = (id: string) => {
          if (this.actors.has(id) && !ordered.includes(id)) ordered.push(id);
        };
        const bridgePeersOf = (id: string): string[] => {
          const peers: string[] = [];
          for (const e of this.edges) {
            if (!e.active) continue;
            if (e.kind !== 'bridge' && e.kind !== 'pact') continue;
            if (e.from === id && !peers.includes(e.to)) peers.push(e.to);
          }
          return peers;
        };

        addUnique(start.id);
        const hop1 = bridgePeersOf(start.id);
        for (const id of hop1) addUnique(id);

        // Expand 1 step along connected bridge/pact edges so cross-faction bridge networks cover >= 4 brokers.
        for (const id of hop1) {
          for (const peer of bridgePeersOf(id)) {
            if (ordered.length >= 6) break;
            addUnique(peer);
          }
        }
        // Include same-faction bridge brokers and their cross-faction peers up to 6 actors.
        if (ordered.length < 6) {
          for (const a of this.actorList()) {
            if (ordered.length >= 6) break;
            if (a.faction !== start.faction) continue;
            const peers = bridgePeersOf(a.id);
            if (peers.length === 0) continue;
            addUnique(a.id);
            for (const p of peers) {
              if (ordered.length >= 6) break;
              addUnique(p);
            }
          }
        }
        if (ordered.length >= 2) {
          return ordered;
        }
        const allBridges = new Set<string>();
        for (const e of this.edges) {
          if (e.active && (e.kind === 'bridge' || e.kind === 'pact')) {
            allBridges.add(e.from);
            allBridges.add(e.to);
          }
        }
        return [...allBridges];
      }

      default:
        return [start.id];
    }
  }

  // ---- Reversible Institutions --------------------------------------------------------

  setInstitution(
    channelId: number,
    kind: SocialInstitutionKind,
    spec: SocialInstitutionSpec = {},
  ): ActiveInstitutionRecord {
    // Replace any existing institution on the same channelId cleanly.
    if (this.institutions.has(channelId)) {
      this.removeInstitution(channelId);
    }

    const strength = clamp(spec.strength ?? 0.65, 0.05, 3);
    const actorIds =
      spec.actorIds && spec.actorIds.length > 0
        ? spec.actorIds.filter((id) => this.actors.has(id))
        : spec.fromId
          ? [spec.fromId, ...(spec.toId ? [spec.toId] : [])].filter((id) => this.actors.has(id))
          : spec.faction
            ? this.actorList().filter((a) => a.faction === spec.faction).map((a) => a.id)
            : this.actorList().map((a) => a.id);

    const edgeDeltas: Array<{ edgeId: number; delta: number }> = [];
    const createdEdgeIds: number[] = [];
    let pactPairKey: string | undefined;

    if (kind === 'censor') {
      const cStrength = clamp(strength, 0.05, 1);
      for (const id of actorIds) {
        const a = this.actors.get(id);
        if (a) a.silence.set(channelId, cStrength);
      }
    } else if (kind === 'amplify') {
      const factor = clamp(strength < 1 ? 1 + strength : strength, 1.05, 4);
      for (const id of actorIds) {
        const a = this.actors.get(id);
        if (a) a.amplify.set(channelId, factor);
      }
    } else if (kind === 'forge_pact') {
      const canonicalPairKey = (a: string, b: string): string => (a < b ? `${a}\0${b}` : `${b}\0${a}`);
      const hasEdge = (a: string, b: string): boolean =>
        this.edges.some((e) => e.active && e.from === a && e.to === b);
      const hasPact = (a: string, b: string): boolean =>
        this.pactPairOwners.has(canonicalPairKey(a, b));

      const pool: string[] = [];
      const pushPool = (id: string | undefined) => {
        if (id && this.actors.has(id) && !pool.includes(id)) pool.push(id);
      };
      pushPool(spec.fromId);
      pushPool(spec.toId);
      for (const id of actorIds) pushPool(id);

      let fromId: string | undefined;
      let toId: string | undefined;

      // 1. Honor explicit pair immediately if unlinked or not yet bound by a pact.
      if (
        spec.fromId &&
        spec.toId &&
        spec.fromId !== spec.toId &&
        this.actors.has(spec.fromId) &&
        this.actors.has(spec.toId) &&
        !hasEdge(spec.fromId, spec.toId)
      ) {
        fromId = spec.fromId;
        toId = spec.toId;
      }

      // 2. Otherwise prefer unlinked cross-faction -> unlinked any -> unpacted cross -> unpacted any.
      if (!fromId || !toId) {
        const searchPool = pool.length >= 2 ? pool : this.actorList().map((a) => a.id);
        let unlinkedCross: [string, string] | null = null;
        let unlinkedAny: [string, string] | null = null;
        let unpactedCross: [string, string] | null = null;
        let unpactedAny: [string, string] | null = null;
        let linkedCross: [string, string] | null = null;
        let linkedAny: [string, string] | null = null;

        for (let i = 0; i < searchPool.length; i++) {
          const aId = searchPool[i]!;
          const a = this.actors.get(aId);
          if (!a) continue;
          for (let j = i + 1; j < searchPool.length; j++) {
            const bId = searchPool[j]!;
            const b = this.actors.get(bId);
            if (!b) continue;
            const cross = a.faction !== b.faction;
            const linked = hasEdge(aId, bId);
            const pacted = hasPact(aId, bId);
            if (!linked && cross && !unlinkedCross) unlinkedCross = [aId, bId];
            else if (!linked && !unlinkedAny) unlinkedAny = [aId, bId];
            else if (!pacted && cross && !unpactedCross) unpactedCross = [aId, bId];
            else if (!pacted && !unpactedAny) unpactedAny = [aId, bId];
            else if (linked && cross && !linkedCross) linkedCross = [aId, bId];
            else if (linked && !linkedAny) linkedAny = [aId, bId];
          }
          if (unlinkedCross) break;
        }

        const chosen =
          unlinkedCross ??
          unlinkedAny ??
          unpactedCross ??
          unpactedAny ??
          (spec.fromId &&
          spec.toId &&
          spec.fromId !== spec.toId &&
          this.actors.has(spec.fromId) &&
          this.actors.has(spec.toId)
            ? ([spec.fromId, spec.toId] as [string, string])
            : null) ??
          linkedCross ??
          linkedAny;

        if (chosen) {
          fromId = chosen[0];
          toId = chosen[1];
        }
      }

      if (fromId && toId && fromId !== toId && this.actors.has(fromId) && this.actors.has(toId)) {
        const pKey = canonicalPairKey(fromId, toId);
        pactPairKey = pKey;
        const existingPact = this.pactPairOwners.get(pKey);
        if (existingPact) {
          // Deduplicate canonical unordered pair: join owner refcount instead of adding duplicate pact edges.
          existingPact.owners.add(channelId);
        } else {
          const pactTrust = clamp(Math.max(0.55, 0.35 + strength * 0.5), 0.55, 0.98);
          const existingFwd = this.edges.find(
            (e) => e.from === fromId && e.to === toId && e.active && e.kind !== 'pact',
          );
          const existingRev = this.edges.find(
            (e) => e.from === toId && e.to === fromId && e.active && e.kind !== 'pact',
          );
          if (existingFwd && existingRev) {
            const d1 = clamp(existingFwd.trust + 0.2 * strength, 0, 1) - existingFwd.trust;
            const d2 = clamp(existingRev.trust + 0.2 * strength, 0, 1) - existingRev.trust;
            existingFwd.trust += d1;
            existingRev.trust += d2;
            edgeDeltas.push({ edgeId: existingFwd.id, delta: d1 }, { edgeId: existingRev.id, delta: d2 });
          }

          // Materialize ONE reversible bidirectional `kind: 'pact'` bond per unordered actor pair.
          const [aId, bId] = fromId < toId ? [fromId, toId] : [toId, fromId];
          const e1: SocialEdge = {
            id: this.nextEdgeId++,
            from: aId,
            to: bId,
            trust: pactTrust,
            baseTrust: pactTrust,
            kind: 'pact',
            active: true,
            temporaryChannelId: channelId,
          };
          const e2: SocialEdge = {
            id: this.nextEdgeId++,
            from: bId,
            to: aId,
            trust: pactTrust,
            baseTrust: pactTrust,
            kind: 'pact',
            active: true,
            temporaryChannelId: channelId,
          };
          this.edges.push(e1, e2);
          this.pactPairOwners.set(pKey, {
            owners: new Set([channelId]),
            edgeIds: [e1.id, e2.id],
          });
          this.logEvent(fromId, 'PACT FORGED!', '#22c55e');
        }
      }
    } else if (kind === 'ostracize') {
      const targetSet = new Set(actorIds);
      const erosion = clamp(strength * 0.45, 0.08, 0.85);
      for (const e of this.edges) {
        if (!e.active) continue;
        if (targetSet.has(e.to) || targetSet.has(e.from)) {
          const next = clamp(e.trust - erosion, 0.02, 1);
          const delta = next - e.trust;
          if (Math.abs(delta) > 1e-9) {
            e.trust = next;
            edgeDeltas.push({ edgeId: e.id, delta });
          }
        }
      }
      if (actorIds[0]) this.logEvent(actorIds[0], 'OSTRACIZED!', '#fb7185');
    } else if (kind === 'polarize') {
      const affectedSet = new Set(actorIds);
      const intraBoost = clamp(strength * 0.22, 0.05, 0.35);
      const crossDrop = clamp(strength * 0.35, 0.08, 0.65);
      for (const e of this.edges) {
        if (!e.active) continue;
        if (!affectedSet.has(e.from) && !affectedSet.has(e.to)) continue;
        const src = this.actors.get(e.from);
        const dst = this.actors.get(e.to);
        if (!src || !dst) continue;
        const next =
          src.faction === dst.faction
            ? clamp(e.trust + intraBoost, 0, 0.99)
            : clamp(e.trust - crossDrop, 0.02, 1);
        const delta = next - e.trust;
        if (Math.abs(delta) > 1e-9) {
          e.trust = next;
          edgeDeltas.push({ edgeId: e.id, delta });
        }
      }
      if (actorIds[0]) this.logEvent(actorIds[0], 'POLARIZED!', '#fb923c');
    }

    const rec: ActiveInstitutionRecord = {
      channelId,
      kind,
      actorIds,
      strength,
      ...(spec.ownerRunId !== undefined ? { ownerRunId: spec.ownerRunId } : {}),
      edgeDeltas,
      createdEdgeIds,
      ...(pactPairKey !== undefined ? { pactPairKey } : {}),
    };
    this.institutions.set(channelId, rec);
    this.syncActorInstitutionFlags();
    return rec;
  }

  removeInstitution(channelId: number): boolean {
    const rec = this.institutions.get(channelId);
    if (!rec) return false;
    this.institutions.delete(channelId);

    if (rec.kind === 'censor') {
      for (const id of rec.actorIds) {
        this.actors.get(id)?.silence.delete(channelId);
      }
    } else if (rec.kind === 'amplify') {
      for (const id of rec.actorIds) {
        this.actors.get(id)?.amplify.delete(channelId);
      }
    }

    const removeSet = new Set(rec.createdEdgeIds);
    if (rec.pactPairKey !== undefined) {
      const entry = this.pactPairOwners.get(rec.pactPairKey);
      if (entry) {
        entry.owners.delete(channelId);
        if (entry.owners.size === 0) {
          this.pactPairOwners.delete(rec.pactPairKey);
          removeSet.add(entry.edgeIds[0]);
          removeSet.add(entry.edgeIds[1]);
        }
      }
    }
    if (removeSet.size > 0) {
      for (let i = this.edges.length - 1; i >= 0; i--) {
        const e = this.edges[i]!;
        if (removeSet.has(e.id)) {
          this.edges.splice(i, 1);
        }
      }
    }

    if (rec.edgeDeltas.length > 0) {
      for (const { edgeId, delta } of rec.edgeDeltas) {
        const e = this.edges.find((x) => x.id === edgeId);
        if (e) e.trust = clamp(e.trust - delta, 0.02, 1);
      }
    }

    this.syncActorInstitutionFlags();
    return true;
  }

  // ---- Real Social Mechanics (Strictly Honest Absorption) -----------------------------

  express(
    actorIds: readonly string[],
    measure: string,
    amount: number,
    opts?: { runId?: number },
  ): SocialExpressResult {
    const deltas: Record<string, number> = {};
    const affected: string[] = [];
    if (!isSocialMeasure(measure) || !(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, saturated: true, affected, deltas };
    }
    const actors = actorIds
      .map((id) => this.actors.get(id))
      .filter((a): a is SocialActor => a !== undefined);
    if (actors.length === 0) {
      return { absorbed: 0, saturated: true, affected, deltas };
    }

    const isHostile = HOSTILE_SOCIAL_MEASURES.has(measure);
    const share = amount / actors.length;
    let absorbed = 0;
    let anyUnsaturated = false;

    for (const a of actors) {
      const effectiveCensor =
        opts?.runId !== undefined ? this.silenceOf(a, opts.runId) : a.censored;
      const pass = isHostile ? Math.max(0, 1 - effectiveCensor) : 1;
      const deliverable = share * pass;
      if (deliverable <= 1e-12) continue;
      const amp = a.amplified;
      const room = Math.max(0, 100 - a.stats[measure]);
      if (room > 1e-9) anyUnsaturated = true;
      const delta = Math.min(room, deliverable * amp);
      if (delta > 0) {
        a.stats[measure] = clamp(a.stats[measure] + delta, 0, 100);
        const spent = Math.min(deliverable, delta / amp);
        absorbed += spent;
        affected.push(a.id);
        deltas[a.id] = delta;

        // Secondary realistic civic dynamics (do NOT inflate absorbed).
        if (measure === 'scandal' && a.stats.scandal > 35) {
          a.exposed = clamp(a.exposed + delta * 0.4, 0, 100);
        }
        if (measure === 'trust' && a.stats.distrust > 0) {
          a.stats.distrust = clamp(a.stats.distrust - delta * 0.25, 0, 100);
        }
      }
    }

    return {
      absorbed: clamp(absorbed, 0, amount),
      saturated: !anyUnsaturated || absorbed < amount - 1e-6,
      affected,
      deltas,
    };
  }

  debate(
    actorIds: readonly string[],
    measure: string,
    amount: number,
    pressure = 1.0,
  ): SocialDebateResult {
    const affected: string[] = [];
    if (!isSocialMeasure(measure) || !CONSTRUCTIVE_SOCIAL_MEASURES.has(measure) || !(amount > 0)) {
      return { absorbed: 0, debunked: 0, affected };
    }
    const actors = actorIds
      .map((id) => this.actors.get(id))
      .filter((a): a is SocialActor => a !== undefined);
    if (actors.length === 0) return { absorbed: 0, debunked: 0, affected };

    const effPressure = clamp(pressure, 0.2, 4);
    const hostileKeys: readonly SocialMeasureName[] = ['rumor', 'scandal', 'fear', 'distrust', 'grievance'];
    const share = amount / actors.length;
    let absorbed = 0;
    let debunked = 0;

    for (const a of actors) {
      const totalHostile = hostileKeys.reduce((s, k) => s + a.stats[k], 0);
      if (totalHostile <= 1e-9) continue;
      const rate = effPressure * a.amplified;
      const maxClear = share * rate;
      const actualClear = Math.min(totalHostile, maxClear);
      if (actualClear <= 0) continue;
      const ratio = actualClear / totalHostile;
      for (const k of hostileKeys) {
        a.stats[k] = clamp(a.stats[k] * (1 - ratio), 0, 100);
      }
      const spent = Math.min(share, actualClear / rate);
      absorbed += spent;
      debunked += actualClear;
      affected.push(a.id);
      // Successful debate modestly strengthens civic standing.
      a.stats[measure] = clamp(a.stats[measure] + actualClear * 0.15, 0, 100);
    }

    if (debunked > 0 && affected[0]) {
      this.logEvent(affected[0], 'DEBUNKED!', '#38bdf8');
    }

    return { absorbed: clamp(absorbed, 0, amount), debunked, affected };
  }

  leak(
    actorIds: readonly string[],
    measure: string,
    amount: number,
    virality = 1.2,
  ): SocialLeakResult {
    const affected: string[] = [];
    if (!isSocialMeasure(measure) || !(amount > 0)) {
      return { absorbed: 0, saturated: true, leaked: 0, affected };
    }
    const targetMeasure: SocialMeasureName = HOSTILE_SOCIAL_MEASURES.has(measure)
      ? measure
      : measure === 'attention'
        ? 'attention'
        : 'rumor';
    const actors = actorIds
      .map((id) => this.actors.get(id))
      .filter((a): a is SocialActor => a !== undefined);
    if (actors.length === 0) return { absorbed: 0, saturated: true, leaked: 0, affected };

    const effVirality = clamp(virality, 0.3, 3.5);
    const share = amount / actors.length;
    let absorbed = 0;
    let leaked = 0;
    let anyRoom = false;

    for (const a of actors) {
      // Covert leaks partially evade light censorship (only blocked above 0.5 censorship).
      const censorPenalty = Math.max(0, a.censored - 0.35);
      const pass = clamp(1 - censorPenalty, 0.15, 1);
      const deliverable = share * pass;
      const room = Math.max(0, 100 - a.stats[targetMeasure]);
      if (room > 1e-9) anyRoom = true;
      const delta = Math.min(room, deliverable * effVirality);
      if (delta > 0) {
        a.stats[targetMeasure] = clamp(a.stats[targetMeasure] + delta, 0, 100);
        const spent = Math.min(deliverable, delta / effVirality);
        absorbed += spent;
        leaked += delta;
        affected.push(a.id);
      }
    }

    if (leaked > 10 && affected[0]) {
      this.logEvent(affected[0], 'SCANDAL LEAK!', '#f43f5e');
    }

    return {
      absorbed: clamp(absorbed, 0, amount),
      saturated: !anyRoom || absorbed < amount - 1e-6,
      leaked,
      affected,
    };
  }

  mobilize(
    actorIds: readonly string[],
    measure: string,
    amount: number,
    threshold = 35,
    sourceFaction?: Faction,
  ): SocialMobilizeResult {
    const flippedIds: string[] = [];
    const ralliedIds: string[] = [];
    if (!isSocialMeasure(measure) || !(amount > 0)) {
      return { absorbed: 0, flippedIds, ralliedIds };
    }
    const actors = actorIds
      .map((id) => this.actors.get(id))
      .filter((a): a is SocialActor => a !== undefined);
    if (actors.length === 0) return { absorbed: 0, flippedIds, ralliedIds };

    const share = amount / actors.length;
    let absorbed = 0;

    for (const a of actors) {
      const pass = clamp(1 - a.censored * 0.5, 0.2, 1);
      const eff = share * pass * a.amplified;

      if (!sourceFaction || a.faction === sourceFaction) {
        // Rally existing faction solidarity & morale honestly up to 100.
        const solRoom = Math.max(0, 100 - a.stats.solidarity);
        const morRoom = Math.max(0, 100 - a.stats.morale);
        const totalRoom = solRoom + morRoom;
        if (totalRoom <= 1e-9) continue;
        const gain = Math.min(totalRoom, eff);
        const solGain = Math.min(solRoom, gain * 0.6);
        const morGain = Math.min(morRoom, gain - solGain);
        a.stats.solidarity = clamp(a.stats.solidarity + solGain, 0, 100);
        a.stats.morale = clamp(a.stats.morale + morGain, 0, 100);
        a.conviction = clamp(a.conviction + (solGain + morGain) * 0.2, 5, 100);
        absorbed += Math.min(share, (solGain + morGain) / (pass * a.amplified));
        ralliedIds.push(a.id);
      } else {
        // Pressure swing/low-conviction actor to flip faction!
        const susceptibility = 1 + (a.stats.grievance + a.stats.rumor + a.stats.distrust) * 0.006;
        const pressure = eff * susceptibility;
        const flipScore = pressure + (100 - a.conviction) * 0.45;
        const erode = Math.min(a.conviction - 5, pressure * 0.45);
        if (erode > 0) {
          a.conviction -= erode;
          absorbed += Math.min(share, erode / (0.45 * susceptibility * pass * a.amplified));
        }
        if (flipScore >= threshold && a.conviction <= Math.max(38, pressure + 15)) {
          a.faction = sourceFaction;
          a.conviction = 45;
          a.stats.solidarity = clamp(a.stats.solidarity + 18, 0, 100);
          a.stats.morale = clamp(a.stats.morale + 12, 0, 100);
          absorbed = Math.min(amount, absorbed + Math.max(0, share - (erode > 0 ? erode / 0.45 : 0)));
          flippedIds.push(a.id);
          this.logEvent(a.id, `FLIPPED -> ${sourceFaction.toUpperCase()}!`, '#f59e0b', 2.8);
        }
      }
    }

    return { absorbed: clamp(absorbed, 0, amount), flippedIds, ralliedIds };
  }

  stepPropagation(
    fromId: string,
    minTrust = 0.25,
    visited: ReadonlySet<string> = new Set(),
    opts?: { hostile?: boolean; preferFaction?: Faction },
  ): SocialStepPropResult {
    const src = this.actors.get(fromId);
    if (!src) {
      return { nextId: null, edge: null, deliveryFactor: 0, blockedByCensor: false, candidates: [] };
    }

    const hostile = opts?.hostile ?? true;
    const srcPass = hostile ? clamp(1 - src.censored, 0, 1) : clamp(1 - src.censored * 0.25, 0.2, 1);
    if (srcPass <= 0.1) {
      return { nextId: null, edge: null, deliveryFactor: 0, blockedByCensor: true, candidates: [] };
    }

    const candidates: Array<{ actorId: string; edge: SocialEdge; weight: number }> = [];
    let blockedCount = 0;

    for (const e of this.edges) {
      if (!e.active || e.from !== fromId || e.trust < minTrust) continue;
      if (visited.has(e.to)) continue;
      const dst = this.actors.get(e.to);
      if (!dst) continue;
      const dstPass = hostile ? clamp(1 - dst.censored * 0.75, 0, 1) : 1;
      if (dstPass <= 0.1) {
        blockedCount++;
        continue;
      }
      const factionBonus = opts?.preferFaction && dst.faction === opts.preferFaction ? 1.25 : 1;
      const weight = e.trust * srcPass * dstPass * src.amplified * factionBonus;
      candidates.push({ actorId: dst.id, edge: e, weight });
    }

    candidates.sort((a, b) => b.weight - a.weight);
    const best = candidates[0] ?? null;
    return {
      nextId: best?.actorId ?? null,
      edge: best?.edge ?? null,
      deliveryFactor: best ? clamp(srcPass * src.amplified, 0, 4) : 0,
      blockedByCensor: !best && blockedCount > 0,
      candidates,
    };
  }

  // ---- Pure 0D Sensors ----------------------------------------------------------------

  senseMeasure(actorIds: readonly string[], measure: SocialMeasureName, threshold: number): SocialSenseMeasureResult {
    let max = 0;
    let sum = 0;
    const matchedIds: string[] = [];
    for (const id of actorIds) {
      const a = this.actors.get(id);
      if (!a) continue;
      const v = a.stats[measure];
      if (v > max) max = v;
      sum += v;
      if (v >= threshold) matchedIds.push(a.id);
    }
    return { triggered: matchedIds.length > 0 || max >= threshold, max, sum, matchedIds };
  }

  senseLeader(actorIds: readonly string[]): SocialSenseLeaderResult {
    let leader: SocialActor | null = null;
    let bestScore = -1;
    const valid: string[] = [];
    for (const id of actorIds) {
      const a = this.actors.get(id);
      if (!a) continue;
      valid.push(a.id);
      if (a.ostracized >= 0.5) continue;
      const score = a.stats.influence + a.stats.reputation + a.stats.legitimacy - a.stats.scandal * 0.5;
      if (score >= 120 && score > bestScore) {
        bestScore = score;
        leader = a;
      }
    }
    return {
      leaderId: leader?.id ?? null,
      score: Math.max(0, bestScore),
      faction: leader?.faction ?? null,
      actors: valid,
    };
  }

  senseSwing(actorIds: readonly string[], maxConviction = 45): SocialSenseSwingResult {
    const swingIds: string[] = [];
    let lowestConvictionId: string | null = null;
    let lowestConviction = Infinity;
    let score = 0;
    for (const id of actorIds) {
      const a = this.actors.get(id);
      if (!a) continue;
      if (a.conviction < lowestConviction) {
        lowestConviction = a.conviction;
        lowestConvictionId = a.id;
      }
      const isSwing = a.conviction <= maxConviction || a.stats.grievance >= 35 || a.stats.distrust >= 35;
      if (isSwing) {
        swingIds.push(a.id);
        score += (100 - a.conviction) + a.stats.grievance * 0.5;
      }
    }
    return { triggered: swingIds.length > 0, swingIds, lowestConvictionId, score };
  }

  // ---- Interactive World Actions ------------------------------------------------------

  toggleCensorship(): void {
    const targets = ['captain', 'censor', 'herald'];
    if (this.institutions.has(-1)) {
      this.removeInstitution(-1);
    } else {
      this.setInstitution(-1, 'censor', { actorIds: targets, strength: 0.85 });
    }
  }

  sparkScandal(): void {
    const t = this.actors.get('tavern');
    const w = this.actors.get('whisper');
    if (t) {
      t.stats.rumor = clamp(t.stats.rumor + 30, 0, 100);
      t.stats.scandal = clamp(t.stats.scandal + 24, 0, 100);
      t.stats.attention = clamp(t.stats.attention + 22, 0, 100);
      t.stats.fear = clamp(t.stats.fear + 12, 0, 100);
    }
    if (w) {
      w.stats.rumor = clamp(w.stats.rumor + 26, 0, 100);
      w.stats.grievance = clamp(w.stats.grievance + 16, 0, 100);
      w.stats.influence = clamp(w.stats.influence + 10, 0, 100);
    }
  }

  calmSquare(): void {
    for (const a of this.actors.values()) {
      a.stats.fear *= 0.35;
      a.stats.rumor *= 0.6;
      a.stats.scandal *= 0.65;
      a.stats.distrust *= 0.7;
      a.stats.attention *= 0.65;
      a.stats.trust = clamp(a.stats.trust + 8, 0, 100);
      a.stats.morale = clamp(a.stats.morale + 6, 0, 100);
    }
  }

  toggleGuildCourtBridge(): void {
    for (const e of this.edges) {
      const pair =
        (e.from === 'broker' && e.to === 'herald') ||
        (e.from === 'herald' && e.to === 'broker') ||
        (e.from === 'guildmaster' && e.to === 'magistrate') ||
        (e.from === 'magistrate' && e.to === 'guildmaster');
      if (pair) e.active = !e.active;
    }
  }

  recruitInformant(): SocialActor {
    const n = ++this.extraCount;
    const id = `informant_${n}`;
    const angle = (n * 2.1) % (Math.PI * 2);
    const a = createActor(
      id,
      `Informant #${n}`,
      'Double Agent',
      'shadow',
      28,
      [clamp(0.42 + 0.16 * Math.cos(angle), 0.1, 0.9), clamp(0.5 + 0.2 * Math.sin(angle), 0.1, 0.9)],
      { attention: 24, trust: 26, rumor: 20, influence: 22, grievance: 20 },
    );
    this.actors.set(id, a);
    for (const peer of ['whisper', 'broker', 'patrol']) {
      this.edges.push({ id: this.nextEdgeId++, from: id, to: peer, trust: 0.65, baseTrust: 0.65, kind: 'bridge', active: true });
      this.edges.push({ id: this.nextEdgeId++, from: peer, to: id, trust: 0.65, baseTrust: 0.65, kind: 'bridge', active: true });
    }
    return a;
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
    this.syncActorInstitutionFlags();

    // 1. Dynamic trust edge evolution: fear/distrust erode trust; solidarity rebuilds intra-faction trust.
    for (const e of this.edges) {
      if (!e.active) continue;
      const src = this.actors.get(e.from);
      const dst = this.actors.get(e.to);
      if (!src || !dst) continue;
      const hostility = (src.stats.fear + dst.stats.fear + src.stats.distrust + dst.stats.distrust) * 0.25;
      if (hostility > 22) {
        e.trust = clamp(e.trust - (hostility - 22) * 0.0014 * dt, 0.05, 1);
      }
      if (src.faction === dst.faction) {
        const avgSol = (src.stats.solidarity + dst.stats.solidarity) * 0.5;
        if (avgSol > 35 && e.trust < Math.max(e.baseTrust, 0.92)) {
          e.trust = clamp(e.trust + (avgSol - 35) * 0.0009 * dt, 0.05, 0.95);
        }
      }
    }

    // 2. Organic rumor & scandal diffusion across high-trust uncensored edges.
    const deltaRumor = new Map<string, number>();
    const deltaScandal = new Map<string, number>();
    for (const e of this.edges) {
      if (!e.active || e.trust < 0.45) continue;
      const src = this.actors.get(e.from);
      const dst = this.actors.get(e.to);
      if (!src || !dst) continue;
      const pass = (1 - src.censored) * (1 - dst.censored * 0.6);
      if (pass <= 0.05) continue;
      if (src.stats.rumor > 14 && src.stats.rumor > dst.stats.rumor) {
        const flow = (src.stats.rumor - dst.stats.rumor) * 0.045 * e.trust * pass * src.amplified * dt;
        deltaRumor.set(dst.id, (deltaRumor.get(dst.id) ?? 0) + flow);
      }
      if (src.stats.scandal > 18 && src.stats.scandal > dst.stats.scandal) {
        const flow = (src.stats.scandal - dst.stats.scandal) * 0.03 * e.trust * pass * src.amplified * dt;
        deltaScandal.set(dst.id, (deltaScandal.get(dst.id) ?? 0) + flow);
      }
    }

    // 3. Natural civic relaxation & cross-stat coupling.
    for (const a of this.actors.values()) {
      a.stats.rumor = clamp((a.stats.rumor + (deltaRumor.get(a.id) ?? 0)) * Math.exp(-0.035 * dt), 0, 100);
      a.stats.scandal = clamp((a.stats.scandal + (deltaScandal.get(a.id) ?? 0)) * Math.exp(-0.025 * dt), 0, 100);
      a.stats.attention = clamp(a.stats.attention * Math.exp(-0.05 * dt), 0, 100);
      a.stats.fear = clamp(a.stats.fear * Math.exp(-0.06 * dt), 0, 100);
      a.exposed = clamp(a.exposed * Math.exp(-0.04 * dt), 0, 100);
      if (a.stats.scandal > 40) {
        a.stats.reputation = clamp(a.stats.reputation - (a.stats.scandal - 40) * 0.04 * dt, 0, 100);
        a.stats.legitimacy = clamp(a.stats.legitimacy - (a.stats.scandal - 40) * 0.03 * dt, 0, 100);
      }
      if (a.faction === 'watch' && a.stats.fear < 15) {
        a.stats.rumor = clamp(a.stats.rumor * Math.exp(-0.06 * dt), 0, 100);
      }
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
    const list = this.actorList();
    const activeEdges = this.edges.filter((e) => e.active);
    const pactEdges = activeEdges.filter((e) => e.kind === 'pact');
    return {
      actors: list.length,
      activeEdges: activeEdges.length,
      pactEdges: pactEdges.length,
      meanTrust: activeEdges.length > 0 ? activeEdges.reduce((s, e) => s + e.trust, 0) / activeEdges.length : 0,
      flippedActors: list.filter((a) => a.faction !== a.originalFaction).length,
      activeInstitutions: this.institutions.size,
      censoredActors: list.filter((a) => a.censored > 0.1).length,
      totalAttention: list.reduce((s, a) => s + a.stats.attention, 0),
      totalTrust: list.reduce((s, a) => s + a.stats.trust, 0),
      totalDistrust: list.reduce((s, a) => s + a.stats.distrust, 0),
      totalRumor: list.reduce((s, a) => s + a.stats.rumor, 0),
      totalReputation: list.reduce((s, a) => s + a.stats.reputation, 0),
      totalScandal: list.reduce((s, a) => s + a.stats.scandal, 0),
      totalInfluence: list.reduce((s, a) => s + a.stats.influence, 0),
      totalFear: list.reduce((s, a) => s + a.stats.fear, 0),
      totalMorale: list.reduce((s, a) => s + a.stats.morale, 0),
      totalLegitimacy: list.reduce((s, a) => s + a.stats.legitimacy, 0),
      totalSolidarity: list.reduce((s, a) => s + a.stats.solidarity, 0),
      totalGrievance: list.reduce((s, a) => s + a.stats.grievance, 0),
    };
  }
}
