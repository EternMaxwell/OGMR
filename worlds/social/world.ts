/**
 * 0D Social & Information-Network World (`worlds/social/world.ts`).
 *
 * Zero spatial coordinates in simulation physics — every interaction happens on an abstract
 * social graph of named actors, factions, and weighted trust edges. `hint` coordinates exist
 * strictly as layout metadata for the interactive visualiser.
 */
import { clamp } from '../../src/util/math.ts';

export type Faction = 'guild' | 'court' | 'watch' | 'shadow';

export interface SocialActor {
  id: string;
  name: string;
  role: string;
  faction: Faction;
  /** Signals (0D social state). */
  attention: number;
  trust: number;
  fear: number;
  rumor: number;
  reputation: number;
  influence: number;
  /** Active modulations keyed by modifier handle. */
  silence: Map<number, number>;
  amplify: Map<number, number>;
  /** Pure UI layout hint in [0, 1] x [0, 1] (never read by OGMR logic). */
  hint: [number, number];
}

export interface SocialEdge {
  from: string;
  to: string;
  trust: number;
  active: boolean;
}

export interface SocialThreadViz {
  id: number;
  fromId: string;
  toId: string;
  progress: number;
  hops: number;
  stealth: number;
}

export class SocialWorld {
  readonly actors = new Map<string, SocialActor>();
  readonly edges: SocialEdge[] = [];
  /** Active propagating threads exposed for UI animation only. */
  readonly activeThreads = new Map<number, SocialThreadViz>();
  t = 0;
  private extraCount = 0;

  constructor(stage = false) {
    this.buildHarbourCity(stage);
  }

  private buildHarbourCity(stage: boolean): void {
    const add = (
      id: string, name: string, role: string, faction: Faction, hint: [number, number],
      init: Partial<Pick<SocialActor, 'attention' | 'trust' | 'fear' | 'rumor' | 'reputation' | 'influence'>> = {},
    ) => {
      this.actors.set(id, {
        id, name, role, faction,
        attention: init.attention ?? 5,
        trust: init.trust ?? 20,
        fear: init.fear ?? 2,
        rumor: init.rumor ?? 1,
        reputation: init.reputation ?? 15,
        influence: init.influence ?? 10,
        silence: new Map(),
        amplify: new Map(),
        hint,
      });
    };

    // Guild (merchants & tavern — left/bottom-left cluster)
    add('tavern', 'Tavern Keeper', 'Gossip Hub', 'guild', [0.16, 0.56], { attention: 18, rumor: stage ? 14 : 4, influence: 14 });
    add('broker', 'Harbour Broker', 'Trade Envoy', 'guild', [0.30, 0.34], { trust: 28, reputation: 24, influence: 20 });
    add('guildmaster', 'Guildmaster', 'Council Voice', 'guild', [0.32, 0.72], { trust: 30, reputation: 35, influence: 28 });

    // Court (nobles & heralds — top-right cluster)
    add('herald', 'Town Herald', 'Public Crier', 'court', [0.54, 0.22], { attention: 25, influence: 24, reputation: 20 });
    add('magistrate', 'Magistrate', 'High Judge', 'court', [0.74, 0.24], { trust: 32, reputation: 40, influence: 36 });
    add('duchess', 'Lady Veren', 'Court Patron', 'court', [0.86, 0.42], { trust: 22, reputation: 38, influence: 34 });

    // Watch (guards & censors — centre/right)
    add('captain', 'Watch Captain', 'City Guard', 'watch', [0.56, 0.50], { trust: 26, fear: stage ? 10 : 3, influence: 22 });
    add('censor', 'Chief Censor', 'Info Warden', 'watch', [0.74, 0.62], { trust: 18, attention: 16, influence: 26 });
    add('patrol', 'Dock Patrol', 'Street Watch', 'watch', [0.46, 0.68], { trust: 15, fear: 4, influence: 10 });

    // Shadow (underground — bottom/right-bottom)
    add('whisper', 'Whisper Broker', 'Informant', 'shadow', [0.22, 0.84], { trust: 8, attention: 12, rumor: stage ? 18 : 6, influence: 18 });
    add('smuggler', 'Dock Smuggler', 'Courier', 'shadow', [0.54, 0.86], { trust: 6, rumor: 5, influence: 12 });
    add('oracle', 'Alley Scribe', 'Pamphleteer', 'shadow', [0.80, 0.82], { attention: 14, rumor: stage ? 12 : 5, influence: 16 });

    const link = (a: string, b: string, trust: number) => {
      this.edges.push({ from: a, to: b, trust, active: true });
      this.edges.push({ from: b, to: a, trust, active: true });
    };

    // Intra-faction dense ties
    link('tavern', 'broker', 0.82);
    link('tavern', 'guildmaster', 0.72);
    link('broker', 'guildmaster', 0.88);
    link('herald', 'magistrate', 0.85);
    link('magistrate', 'duchess', 0.80);
    link('herald', 'duchess', 0.65);
    link('captain', 'censor', 0.86);
    link('captain', 'patrol', 0.84);
    link('censor', 'patrol', 0.62);
    link('whisper', 'smuggler', 0.78);
    link('smuggler', 'oracle', 0.74);
    link('whisper', 'oracle', 0.68);

    // Cross-faction bridges
    link('broker', 'herald', 0.66);
    link('guildmaster', 'magistrate', 0.54);
    link('tavern', 'whisper', 0.70);
    link('tavern', 'patrol', 0.50);
    link('herald', 'captain', 0.72);
    link('magistrate', 'censor', 0.76);
    link('duchess', 'censor', 0.58);
    link('duchess', 'oracle', 0.36);
    link('patrol', 'smuggler', 0.42);
    link('broker', 'captain', 0.55);
  }

  actor(id: string): SocialActor | undefined {
    return this.actors.get(id);
  }

  actorList(): SocialActor[] {
    return [...this.actors.values()];
  }

  neighbors(id: string, minTrust = 0): Array<{ actor: SocialActor; trust: number }> {
    const out: Array<{ actor: SocialActor; trust: number }> = [];
    for (const e of this.edges) {
      if (!e.active || e.from !== id || e.trust < minTrust) continue;
      const to = this.actors.get(e.to);
      if (to) out.push({ actor: to, trust: e.trust });
    }
    return out;
  }

  silenceOf(a: SocialActor): number {
    let s = 0;
    for (const v of a.silence.values()) s += v;
    return clamp(s, 0, 1);
  }

  amplifyOf(a: SocialActor): number {
    let f = 1;
    for (const v of a.amplify.values()) f *= v;
    return clamp(f, 0.2, 6);
  }

  /** Interactive world actions. */
  toggleCensorship(): void {
    const targets = [this.actors.get('captain'), this.actors.get('censor'), this.actors.get('herald')].filter((x): x is SocialActor => !!x);
    const active = targets.some((a) => a.silence.has(-1));
    for (const a of targets) {
      if (active) a.silence.delete(-1);
      else a.silence.set(-1, 0.85);
    }
  }

  sparkScandal(): void {
    const t = this.actors.get('tavern');
    const w = this.actors.get('whisper');
    if (t) {
      t.rumor = clamp(t.rumor + 35, 0, 200);
      t.attention = clamp(t.attention + 25, 0, 200);
      t.fear = clamp(t.fear + 12, 0, 200);
    }
    if (w) {
      w.rumor = clamp(w.rumor + 30, 0, 200);
      w.influence = clamp(w.influence + 10, 0, 200);
    }
  }

  calmSquare(): void {
    for (const a of this.actors.values()) {
      a.fear *= 0.35;
      a.rumor *= 0.6;
      a.trust = clamp(a.trust + 8, -100, 100);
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
    const a: SocialActor = {
      id,
      name: `Informant #${n}`,
      role: 'Double Agent',
      faction: 'shadow',
      attention: 12,
      trust: 14,
      fear: 4,
      rumor: 10,
      reputation: 6,
      influence: 12,
      silence: new Map(),
      amplify: new Map(),
      hint: [clamp(0.42 + 0.16 * Math.cos(angle), 0.1, 0.9), clamp(0.5 + 0.2 * Math.sin(angle), 0.1, 0.9)],
    };
    this.actors.set(id, a);
    for (const peer of ['whisper', 'broker', 'patrol']) {
      this.edges.push({ from: id, to: peer, trust: 0.65, active: true });
      this.edges.push({ from: peer, to: id, trust: 0.65, active: true });
    }
    return a;
  }

  step(dt: number): void {
    if (!(dt > 0)) return;
    // Organic rumour diffusion across high-trust unsilenced ties
    const deltaRumor = new Map<string, number>();
    for (const e of this.edges) {
      if (!e.active || e.trust < 0.55) continue;
      const src = this.actors.get(e.from);
      const dst = this.actors.get(e.to);
      if (!src || !dst || src.rumor <= 12) continue;
      const pass = 1 - this.silenceOf(src);
      if (pass <= 0.05) continue;
      const flow = (src.rumor - dst.rumor) * 0.04 * e.trust * pass * dt;
      if (flow > 0) deltaRumor.set(dst.id, (deltaRumor.get(dst.id) ?? 0) + flow);
    }

    for (const a of this.actors.values()) {
      const addR = deltaRumor.get(a.id) ?? 0;
      a.rumor = clamp((a.rumor + addR) * Math.exp(-0.04 * dt), 0, 200);
      a.attention = clamp(a.attention * Math.exp(-0.06 * dt), 0, 200);
      a.fear = clamp(a.fear * Math.exp(-0.08 * dt), 0, 200);
      if (a.faction === 'watch' && a.fear < 12) a.rumor *= Math.exp(-0.08 * dt);
    }
    this.t += dt;
  }
}
