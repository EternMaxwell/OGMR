/**
 * 0D Occult / Sympathetic-Causality World (`worlds/occult/world.ts`).
 *
 * Entities, relics, and altars are connected by typed sympathetic ties (`bloodline`, `covenant`,
 * `sympathy`) with zero coordinates in simulation logic. `hint` exists solely for UI rendering.
 */
import { clamp } from '../../src/util/math.ts';

export type OccultEntityKind = 'person' | 'relic' | 'altar';
export type TieKind = 'bloodline' | 'covenant' | 'sympathy';

export interface OccultEntity {
  id: string;
  name: string;
  kind: OccultEntityKind;
  lineage: string;
  circle: number;
  /** Signals (0D occult state). */
  spirit: number;
  corruption: number;
  resonance: number;
  omen: number;
  vitality: number;
  /** Active modulations keyed by modifier handle. */
  wardSeal: Map<number, number>;
  conceal: Map<number, number>;
  sympathy: Map<number, number>;
  /** Pure UI layout hint in [0, 1] x [0, 1]. */
  hint: [number, number];
}

export interface SympatheticTie {
  from: string;
  to: string;
  kind: TieKind;
  resonance: number;
  active: boolean;
}

export interface RitualThreadViz {
  id: number;
  fromId: string;
  toId: string;
  progress: number;
  steps: number;
  concealed: number;
}

export class OccultWorld {
  readonly entities = new Map<string, OccultEntity>();
  readonly ties: SympatheticTie[] = [];
  readonly activeThreads = new Map<number, RitualThreadViz>();
  t = 0;
  private extraCount = 0;

  constructor(stage = false) {
    this.buildSanctum(stage);
  }

  private buildSanctum(stage: boolean): void {
    const add = (
      id: string, name: string, kind: OccultEntityKind, lineage: string, circle: number, hint: [number, number],
      init: Partial<Pick<OccultEntity, 'spirit' | 'corruption' | 'resonance' | 'omen' | 'vitality'>> = {},
    ) => {
      this.entities.set(id, {
        id, name, kind, lineage, circle,
        spirit: init.spirit ?? 20,
        corruption: init.corruption ?? (stage ? 6 : 2),
        resonance: init.resonance ?? 12,
        omen: init.omen ?? 2,
        vitality: init.vitality ?? 100,
        wardSeal: new Map(),
        conceal: new Map(),
        sympathy: new Map(),
        hint,
      });
    };

    // Inner Circle (1): Covenant Altar & core relics
    add('altar', 'Covenant Altar', 'altar', 'covenant', 1, [0.50, 0.48], { spirit: 60, resonance: 40, vitality: 160 });
    add('chalice', 'Blood Chalice', 'relic', 'ashford', 1, [0.30, 0.36], { spirit: 35, resonance: 32, omen: stage ? 8 : 3 });
    add('mirror', 'Mirror of Ash', 'relic', 'vesper', 1, [0.70, 0.36], { spirit: 38, resonance: 30, omen: stage ? 10 : 4 });

    // Circle 2: Bloodline & Keepers
    add('archivist', 'Archivist', 'person', 'vesper', 2, [0.78, 0.60], { spirit: 32, vitality: 95, resonance: 18 });
    add('matriarch', 'Lady Ashford', 'person', 'ashford', 2, [0.22, 0.62], { spirit: 28, vitality: 110, corruption: stage ? 12 : 3 });
    add('heir', 'Young Heir', 'person', 'ashford', 2, [0.16, 0.24], { spirit: 18, vitality: 90, resonance: 22 });
    add('lantern', 'Lantern Keeper', 'person', 'covenant', 2, [0.50, 0.78], { spirit: 30, vitality: 100, omen: 5 });

    // Circle 3: Outer Anchors & Relics
    add('portrait', 'Old Portrait', 'relic', 'ashford', 3, [0.36, 0.14], { spirit: 16, resonance: 26, corruption: 5 });
    add('bell', 'Bell Tower', 'altar', 'covenant', 3, [0.84, 0.20], { spirit: 24, resonance: 28, omen: stage ? 9 : 4 });
    add('seal', 'Iron Seal', 'relic', 'vesper', 3, [0.72, 0.84], { spirit: 26, vitality: 120, resonance: 20 });

    const tie = (a: string, b: string, kind: TieKind, resonance: number) => {
      this.ties.push({ from: a, to: b, kind, resonance, active: true });
      this.ties.push({ from: b, to: a, kind, resonance, active: true });
    };

    // Bloodline ties (House Ashford & Vesper)
    tie('matriarch', 'heir', 'bloodline', 0.90);
    tie('heir', 'portrait', 'bloodline', 0.76);
    tie('matriarch', 'chalice', 'bloodline', 0.85);
    tie('chalice', 'heir', 'sympathy', 0.78);
    tie('chalice', 'portrait', 'sympathy', 0.68);
    tie('archivist', 'mirror', 'sympathy', 0.84);
    tie('archivist', 'seal', 'bloodline', 0.74);

    // Covenant & Altar web
    tie('altar', 'chalice', 'covenant', 0.88);
    tie('altar', 'mirror', 'covenant', 0.88);
    tie('altar', 'lantern', 'covenant', 0.82);
    tie('altar', 'matriarch', 'covenant', 0.62);
    tie('altar', 'archivist', 'covenant', 0.68);
    tie('mirror', 'bell', 'sympathy', 0.79);
    tie('lantern', 'seal', 'covenant', 0.72);
    tie('lantern', 'matriarch', 'sympathy', 0.52);
    tie('bell', 'archivist', 'covenant', 0.64);
  }

  entity(id: string): OccultEntity | undefined {
    return this.entities.get(id);
  }

  entityList(): OccultEntity[] {
    return [...this.entities.values()];
  }

  linksOf(id: string, kinds?: readonly TieKind[], minResonance = 0): Array<{ entity: OccultEntity; kind: TieKind; resonance: number }> {
    const out: Array<{ entity: OccultEntity; kind: TieKind; resonance: number }> = [];
    for (const t of this.ties) {
      if (!t.active || t.from !== id || t.resonance < minResonance) continue;
      if (kinds && !kinds.includes(t.kind)) continue;
      const e = this.entities.get(t.to);
      if (e) out.push({ entity: e, kind: t.kind, resonance: t.resonance });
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

  // ---- Interactive actions ----

  toggleWards(): void {
    const list = [this.entities.get('altar'), this.entities.get('heir')].filter((x): x is OccultEntity => !!x);
    const active = list.some((e) => e.wardSeal.has(-1));
    for (const e of list) {
      if (active) e.wardSeal.delete(-1);
      else e.wardSeal.set(-1, 0.75);
    }
  }

  awakenRelics(): void {
    for (const id of ['chalice', 'mirror', 'portrait']) {
      const e = this.entities.get(id);
      if (!e) continue;
      e.spirit = clamp(e.spirit + 45, 0, 500);
      e.resonance = clamp(e.resonance + 35, 0, 300);
      e.omen = clamp(e.omen + 12, 0, 200);
    }
  }

  purifyAltar(): void {
    for (const e of this.entities.values()) {
      if (e.circle <= 2) {
        e.corruption = Math.max(0, e.corruption - 30);
        e.vitality = clamp(e.vitality + 15, 0, 250);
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
      if (isPair) t.active = !t.active;
    }
  }

  inscribeSigil(): OccultEntity {
    const n = ++this.extraCount;
    const id = `sigil_${n}`;
    const ang = (n * 1.9 + 0.4) % (Math.PI * 2);
    const e: OccultEntity = {
      id,
      name: `Bound Sigil #${n}`,
      kind: 'relic',
      lineage: 'covenant',
      circle: 2,
      spirit: 28,
      corruption: 0,
      resonance: 30,
      omen: 4,
      vitality: 80,
      wardSeal: new Map(),
      conceal: new Map(),
      sympathy: new Map(),
      hint: [clamp(0.5 + 0.28 * Math.cos(ang), 0.1, 0.9), clamp(0.5 + 0.28 * Math.sin(ang), 0.1, 0.9)],
    };
    this.entities.set(id, e);
    for (const peer of ['altar', 'chalice', 'mirror']) {
      this.ties.push({ from: id, to: peer, kind: 'sympathy', resonance: 0.72, active: true });
      this.ties.push({ from: peer, to: id, kind: 'sympathy', resonance: 0.72, active: true });
    }
    return e;
  }

  step(dt: number): void {
    if (!(dt > 0)) return;
    // Sympathetic omen echo across resonant links
    const addOmen = new Map<string, number>();
    for (const t of this.ties) {
      if (!t.active || t.resonance < 0.7) continue;
      const a = this.entities.get(t.from);
      const b = this.entities.get(t.to);
      if (!a || !b || a.omen <= 10) continue;
      const diff = (a.omen - b.omen) * 0.04 * t.resonance * dt;
      if (diff > 0) addOmen.set(b.id, (addOmen.get(b.id) ?? 0) + diff);
    }

    for (const e of this.entities.values()) {
      e.omen = clamp((e.omen + (addOmen.get(e.id) ?? 0)) * Math.exp(-0.05 * dt), 0, 200);
      e.resonance = clamp(e.resonance * Math.exp(-0.03 * dt), 0, 300);
      if (e.corruption > 20) e.vitality = Math.max(0, e.vitality - (e.corruption - 20) * 0.12 * dt);
      e.corruption = clamp(e.corruption * Math.exp(-0.02 * dt), 0, 200);
    }
    this.t += dt;
  }
}
