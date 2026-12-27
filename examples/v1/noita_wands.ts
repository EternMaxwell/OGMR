/**
 * OGMR v1.0.0 Noita Deck-Wand Compiler and iconic wand showcase suite.
 *
 * Translates linear Noita wand card sequences into real native OGMR v1.0 `Pattern`
 * and `Graph` objects compiled via `PatternBuilder` + `GraphBuilder`, executing every
 * wand on the shared stateless `Adapter<SimWorld>` backed by `ogmr.dll`.
 *
 * Supported cards (14):
 * - Projectiles: `spark`, `spark-trigger`, `spark-double-trigger`, `fireball`, `bomb`, `bolt`, `bubble`
 * - Structural:  `double` (multicast), `divide-3` (Pattern reuse x3), `add-trigger`
 * - Modifiers:   `fire-trail`, `orbit-ice`, `crit-on-wet`, `speed-up`
 */
import assert from "node:assert/strict";

import {
  Adapter,
  encodeJsonLocus,
  Execution,
  ExecutionState,
  ExitKind,
  Graph,
  GraphBuilder,
  Pattern,
  PatternBuilder,
  type InstanceId,
  type MeasureId,
  type NodeId,
} from "../../bindings/node/src/index.ts";
import type { ExampleReport } from "./gallery.ts";
import {
  emitParams,
  orbitParams,
  projectileParams,
  type ShowcaseLexicon,
} from "./lexicon.ts";
import {
  runToCompletion,
  SimWorld,
  type PointLocus,
} from "./world.ts";

/* ========================================================================= */
/* 1. Noita Card Catalog                                                     */
/* ========================================================================= */

export type NoitaCardId =
  | "spark"
  | "spark-trigger"
  | "spark-double-trigger"
  | "fireball"
  | "bomb"
  | "bolt"
  | "bubble"
  | "double"
  | "divide-3"
  | "add-trigger"
  | "fire-trail"
  | "orbit-ice"
  | "crit-on-wet"
  | "speed-up";

type MeasureKey = "mana" | "fire" | "ice" | "lightning" | "kinetic";

interface ProjectileCardDef {
  readonly kind: "projectile";
  readonly manaCost: number;
  readonly carrierMeasure: MeasureKey;
  readonly burstMeasure: MeasureKey;
  readonly speed: number;
  readonly upkeepRate: number;
  readonly maxRange: number;
  readonly pierceCount: number;
  readonly burstRadius: number;
  readonly payloadDraws: number;
}

interface MulticastCardDef {
  readonly kind: "multicast";
  readonly manaCost: number;
  readonly draws: number;
}

interface DivideCardDef {
  readonly kind: "divide";
  readonly manaCost: number;
  readonly copies: number;
}

interface ModifierCardDef {
  readonly kind: "modifier";
  readonly manaCost: number;
  readonly apply: (mods: ShotModifiers) => void;
}

type CardDef =
  | ProjectileCardDef
  | MulticastCardDef
  | DivideCardDef
  | ModifierCardDef;

interface ShotModifiers {
  speedScale: number;
  fireTrail: boolean;
  orbitIce: boolean;
  critOnWet: boolean;
  addTrigger: boolean;
  copies: number;
}

function defaultModifiers(): ShotModifiers {
  return {
    speedScale: 1,
    fireTrail: false,
    orbitIce: false,
    critOnWet: false,
    addTrigger: false,
    copies: 1,
  };
}

const CARDS: Record<NoitaCardId, CardDef> = {
  spark: {
    kind: "projectile",
    manaCost: 5,
    carrierMeasure: "mana",
    burstMeasure: "kinetic",
    speed: 28,
    upkeepRate: 4,
    maxRange: 25,
    pierceCount: 0,
    burstRadius: 1.5,
    payloadDraws: 0,
  },
  "spark-trigger": {
    kind: "projectile",
    manaCost: 10,
    carrierMeasure: "mana",
    burstMeasure: "kinetic",
    speed: 28,
    upkeepRate: 4,
    maxRange: 25,
    pierceCount: 0,
    burstRadius: 1.5,
    payloadDraws: 1,
  },
  "spark-double-trigger": {
    kind: "projectile",
    manaCost: 15,
    carrierMeasure: "mana",
    burstMeasure: "kinetic",
    speed: 28,
    upkeepRate: 4,
    maxRange: 25,
    pierceCount: 0,
    burstRadius: 1.5,
    payloadDraws: 2,
  },
  fireball: {
    kind: "projectile",
    manaCost: 40,
    carrierMeasure: "fire",
    burstMeasure: "fire",
    speed: 12,
    upkeepRate: 16,
    maxRange: 25,
    pierceCount: 0,
    burstRadius: 3.5,
    payloadDraws: 0,
  },
  bomb: {
    kind: "projectile",
    manaCost: 25,
    carrierMeasure: "kinetic",
    burstMeasure: "kinetic",
    speed: 8,
    upkeepRate: 4,
    maxRange: 8,
    pierceCount: 0,
    burstRadius: 5.0,
    payloadDraws: 0,
  },
  bolt: {
    kind: "projectile",
    manaCost: 15,
    carrierMeasure: "mana",
    burstMeasure: "lightning",
    speed: 24,
    upkeepRate: 4,
    maxRange: 25,
    pierceCount: 0,
    burstRadius: 2.0,
    payloadDraws: 0,
  },
  bubble: {
    kind: "projectile",
    manaCost: 6,
    carrierMeasure: "mana",
    burstMeasure: "kinetic",
    speed: 12,
    upkeepRate: 12,
    maxRange: 22,
    pierceCount: 0,
    burstRadius: 1.5,
    payloadDraws: 0,
  },
  double: { kind: "multicast", manaCost: 0, draws: 2 },
  "divide-3": { kind: "divide", manaCost: 35, copies: 3 },
  "add-trigger": {
    kind: "modifier",
    manaCost: 10,
    apply: (m) => {
      m.addTrigger = true;
    },
  },
  "fire-trail": {
    kind: "modifier",
    manaCost: 10,
    apply: (m) => {
      m.fireTrail = true;
    },
  },
  "orbit-ice": {
    kind: "modifier",
    manaCost: 20,
    apply: (m) => {
      m.orbitIce = true;
    },
  },
  "crit-on-wet": {
    kind: "modifier",
    manaCost: 10,
    apply: (m) => {
      m.critOnWet = true;
    },
  },
  "speed-up": {
    kind: "modifier",
    manaCost: 3,
    apply: (m) => {
      m.speedScale *= 1.75;
    },
  },
};

/* ========================================================================= */
/* 2. v1.0 Deck-Wand Compiler -> Native OGMR Graph                           */
/* ========================================================================= */

interface UnitEntry {
  readonly instanceId: InstanceId;
  readonly entryNodeId: NodeId;
}

export interface CompiledWand {
  readonly graph: Graph;
  readonly cards: readonly NoitaCardId[];
  readonly manaCost: number;
  readonly patternCount: number;
  readonly instanceCount: number;
}

interface CompileState {
  readonly cards: readonly NoitaCardId[];
  readonly launchThreshold: number;
  appliedRootThreshold: boolean;
  cursor: number;
  manaCost: number;
  instanceCount: number;
  readonly patterns: Pattern[];
  readonly gb: GraphBuilder;
  readonly lex: ShowcaseLexicon;
}

const DYADIC_SHARE_SCALE = 1125899906842624; // 2^50 (exact integer < 2^53)

/**
 * Returns an exact IEEE-754 dyadic rational <= budget / count so that
 * `count * w <= budget` holds in exact rational arithmetic for every count >= 1
 * (including non-dyadic denominators such as 3, 5, 7, 10, ...).
 */
function safeEqualShare(count: number, budget = 1): number {
  if (count <= 1) return budget;
  return Math.floor((budget * DYADIC_SHARE_SCALE) / count) / DYADIC_SHARE_SCALE;
}

function measureIdOf(lex: ShowcaseLexicon, key: MeasureKey): MeasureId {
  return lex.measures[key];
}

function compileProjectileUnit(
  def: ProjectileCardDef,
  mods: ShotModifiers,
  state: CompileState,
  isTopLevel: boolean,
): UnitEntry[] {
  const { lex, gb } = state;
  const { measures, concepts } = lex;
  const totalPayloadDraws = def.payloadDraws + (mods.addTrigger ? 1 : 0);

  // Build ONE compiled Pattern for this projectile unit (reused `mods.copies` times on Divide By 3!)
  using pb = new PatternBuilder(lex.lexicon);
  const entryThreshold =
    isTopLevel && mods.copies === 1 && !state.appliedRootThreshold ? state.launchThreshold : 0;
  if (entryThreshold > 0) {
    state.appliedRootThreshold = true;
  }
  const nIn = pb.addNode({ measureId: measures.mana, threshold: entryThreshold, leak: 0 });
  const nProj = pb.addNode({
    measureId: measureIdOf(lex, def.carrierMeasure),
    conceptId: concepts.projectile,
    params: projectileParams({
      speed: def.speed * mods.speedScale,
      upkeepRate: def.upkeepRate,
      maxRange: def.maxRange,
      pierceCount: def.pierceCount,
    }),
  });
  pb.addChannel({ fromNodeId: nIn, toNodeId: nProj, weight: 1, bandwidth: Infinity });

  // Optional FLOW modifiers (`fire-trail`, `orbit-ice`)
  if (mods.fireTrail) {
    const nTrail = pb.addNode({
      measureId: measures.fire,
      conceptId: concepts.emit,
      params: emitParams(1.5),
    });
    pb.addChannel({
      fromNodeId: nProj,
      toNodeId: nTrail,
      exitKind: ExitKind.FLOW,
      weight: 0.25,
      bandwidth: Infinity,
    });
  }
  if (mods.orbitIce) {
    const nOrbit = pb.addNode({
      measureId: measures.ice,
      conceptId: concepts.orbit,
      params: orbitParams(2.0, 4.0, 5.0),
    });
    pb.addChannel({
      fromNodeId: nProj,
      toNodeId: nOrbit,
      exitKind: ExitKind.FLOW,
      weight: mods.fireTrail ? 0.25 : 0.5,
      bandwidth: Infinity,
    });
  }

  // Impact burst or `crit-on-wet` wet_sensor branch
  if (mods.critOnWet) {
    const nSensor = pb.addNode({ conceptId: concepts.wetSensor }); // auto-inherits mana
    const nCrit = pb.addNode({
      measureId: measures.lightning,
      conceptId: concepts.emit,
      params: emitParams(def.burstRadius + 1.0),
    });
    const nDry = pb.addNode({
      measureId: measures.kinetic,
      conceptId: concepts.emit,
      params: emitParams(def.burstRadius),
    });
    pb.addChannel({
      fromNodeId: nProj,
      toNodeId: nSensor,
      exitKind: ExitKind.MATCH,
      weight: totalPayloadDraws > 0 ? 0.25 : 1.0,
      bandwidth: Infinity,
    });
    pb.addChannel({
      fromNodeId: nSensor,
      toNodeId: nCrit,
      exitKind: ExitKind.MATCH,
      weight: 1.0,
      bandwidth: Infinity,
    });
    pb.addChannel({
      fromNodeId: nSensor,
      toNodeId: nDry,
      exitKind: ExitKind.REST,
      weight: 1.0,
      bandwidth: Infinity,
    });
    pb.addChannel({
      fromNodeId: nProj,
      toNodeId: nDry,
      exitKind: ExitKind.REST,
      weight: 1.0,
      bandwidth: Infinity,
    });
  } else {
    const nBurst = pb.addNode({
      measureId: measureIdOf(lex, def.burstMeasure),
      conceptId: concepts.emit,
      params: emitParams(def.burstRadius),
    });
    pb.addChannel({
      fromNodeId: nProj,
      toNodeId: nBurst,
      exitKind: ExitKind.MATCH,
      weight: totalPayloadDraws > 0 ? 0.25 : 1.0,
      bandwidth: Infinity,
    });
    pb.addChannel({
      fromNodeId: nProj,
      toNodeId: nBurst,
      exitKind: ExitKind.REST,
      weight: 1.0,
      bandwidth: Infinity,
    });
  }

  const pat = pb.build();
  state.patterns.push(pat);

  const entries: UnitEntry[] = [];
  for (let c = 0; c < mods.copies; c++) {
    const instId = gb.addInstance(pat);
    state.instanceCount++;
    entries.push({ instanceId: instId, entryNodeId: nIn });
  }

  // Draw and wire contact trigger payload(s)
  if (totalPayloadDraws > 0) {
    const payloadEntries: UnitEntry[] = [];
    for (let d = 0; d < totalPayloadDraws; d++) {
      if (state.cursor >= state.cards.length) break;
      const drawn = compileNextUnit(state, defaultModifiers(), false);
      payloadEntries.push(...drawn);
    }

    if (payloadEntries.length > 0) {
      const share = safeEqualShare(payloadEntries.length, 0.75);
      for (const carrier of entries) {
        for (const payload of payloadEntries) {
          gb.addChannel({
            fromInstanceId: carrier.instanceId,
            fromNodeId: nProj,
            exitKind: ExitKind.MATCH,
            toInstanceId: payload.instanceId,
            toNodeId: payload.entryNodeId,
            weight: share,
            bandwidth: Infinity,
          });
        }
      }
    }
  }

  return entries;
}

function compileNextUnit(
  state: CompileState,
  inheritedMods: ShotModifiers,
  isTopLevel: boolean,
): UnitEntry[] {
  const mods: ShotModifiers = { ...inheritedMods };

  while (state.cursor < state.cards.length) {
    const cardId = state.cards[state.cursor++]!;
    const card = CARDS[cardId];
    state.manaCost += card.manaCost;

    if (card.kind === "modifier") {
      card.apply(mods);
      continue;
    }

    if (card.kind === "divide") {
      mods.copies *= card.copies;
      continue;
    }

    if (card.kind === "multicast") {
      const children: UnitEntry[] = [];
      for (let d = 0; d < card.draws; d++) {
        if (state.cursor >= state.cards.length) break;
        children.push(...compileNextUnit(state, mods, false));
      }
      return children;
    }

    return compileProjectileUnit(card, mods, state, isTopLevel);
  }

  return [];
}

/**
 * Compiles a Noita wand card sequence into an immutable OGMR v1.0 `Graph`
 * with one unified `IN(mana)` LIF cast-trigger entry delivering `FlowKind.PULSE`.
 */
export function compileNoitaWand(
  lex: ShowcaseLexicon,
  cards: readonly NoitaCardId[],
  launchThreshold = 100,
): CompiledWand {
  using gb = new GraphBuilder(lex.lexicon);
  const state: CompileState = {
    cards,
    launchThreshold,
    appliedRootThreshold: false,
    cursor: 0,
    manaCost: 0,
    instanceCount: 0,
    patterns: [],
    gb,
    lex,
  };

  try {
    const topEntries = compileNextUnit(state, defaultModifiers(), true);
    assert.ok(topEntries.length >= 1, `wand [${cards.join(", ")}] produced no castable unit`);

    if (topEntries.length > 1 || !state.appliedRootThreshold) {
      using pbRoot = new PatternBuilder(lex.lexicon);
      const rootNode = pbRoot.addNode({
        measureId: lex.measures.mana,
        threshold: launchThreshold,
        leak: 0,
      });
      const rootPat = pbRoot.build();
      state.patterns.push(rootPat);
      const rootInst = gb.addInstance(rootPat);
      state.instanceCount++;
      const share = safeEqualShare(topEntries.length);
      for (const entry of topEntries) {
        gb.addChannel({
          fromInstanceId: rootInst,
          fromNodeId: rootNode,
          toInstanceId: entry.instanceId,
          toNodeId: entry.entryNodeId,
          weight: share,
          bandwidth: Infinity,
        });
      }
    }

    const graph = gb.build();
    assert.equal(graph.getEntryCount(), 1, "compiled wand must expose 1 unified mana entry");

    return {
      graph,
      cards,
      manaCost: state.manaCost,
      patternCount: state.patterns.length,
      instanceCount: state.instanceCount,
    };
  } finally {
    for (const p of state.patterns) {
      p.release();
    }
  }
}

/* ========================================================================= */
/* 3. Iconic Noita Wand Showcase Suite (9 Wands Covering All 14 Cards)       */
/* ========================================================================= */

function originLocus(x = 0, y = 0, dirX = 1, dirY = 0): Uint8Array {
  const loc: PointLocus = { kind: "point", x, y, dirX, dirY, label: "wand" };
  return encodeJsonLocus(loc);
}

interface WandShowcaseSpec {
  readonly id: string;
  readonly name: string;
  readonly cards: readonly NoitaCardId[];
  readonly supply: number;
  readonly makeWorld: (lex: ShowcaseLexicon) => SimWorld;
  readonly verify: (world: SimWorld, compiled: CompiledWand) => string;
}

const WAND_SPECS: readonly WandShowcaseSpec[] = [
  {
    id: "noita-spark-bolt",
    name: "Spark Bolt",
    cards: ["spark"],
    supply: 60,
    makeWorld: (lex) =>
      new SimWorld({
        name: "noita-spark-bolt",
        supplyRules: [{ measureId: lex.measures.mana, pulses: [60], closeAfterLast: true }],
        targets: [
          { id: "hiisi-1", x: 10, y: 0, vx: 0, vy: 0, radius: 0.6, hp: 100, maxHp: 100, wet: false, ally: false },
        ],
      }),
    verify: (w) => {
      assert.equal(w.entitiesSpawned, 1);
      assert.equal(w.hits, 1);
      assert.ok(w.getDamage("kinetic") > 45);
      return `1 spark hit -> ${w.getDamage("kinetic").toFixed(1)} kinetic dmg`;
    },
  },
  {
    id: "noita-spark-trigger-bomb",
    name: "Spark Bolt With Trigger -> Bomb",
    cards: ["spark-trigger", "bomb"],
    supply: 100,
    makeWorld: (lex) =>
      new SimWorld({
        name: "noita-spark-trigger-bomb",
        supplyRules: [{ measureId: lex.measures.mana, pulses: [100], closeAfterLast: true }],
        targets: [
          { id: "front-hiisi", x: 10, y: 0, vx: 0, vy: 0, radius: 0.6, hp: 100, maxHp: 100, wet: false, ally: false },
          { id: "back-crate", x: 18, y: 0, vx: 0, vy: 0, radius: 0.8, hp: 150, maxHp: 150, wet: false, ally: false },
        ],
      }),
    verify: (w) => {
      assert.equal(w.entitiesSpawned, 2, "spark-trigger must spawn bomb payload on contact");
      assert.ok(w.hits >= 1);
      assert.ok(w.getDamage("kinetic") > 70);
      assert.ok(w.findTarget("back-crate")!.damageTaken > 40, "bomb payload must blast downrange target");
      return `trigger relayed bomb -> ${w.getDamage("kinetic").toFixed(1)} total kinetic dmg`;
    },
  },
  {
    id: "noita-spark-double-trigger",
    name: "Spark Bolt With Double Trigger",
    cards: ["spark-double-trigger", "spark", "bolt"],
    supply: 120,
    makeWorld: (lex) =>
      new SimWorld({
        name: "noita-spark-double-trigger",
        supplyRules: [{ measureId: lex.measures.mana, pulses: [120], closeAfterLast: true }],
        targets: [
          { id: "front-hiisi", x: 10, y: 0, vx: 0, vy: 0, radius: 0.6, hp: 120, maxHp: 120, wet: false, ally: false },
        ],
      }),
    verify: (w) => {
      assert.equal(w.entitiesSpawned, 3, "carrier + 2 payload projectiles (spark + bolt)");
      assert.ok(w.getDamage("kinetic") > 40);
      assert.ok(w.getDamage("lightning") > 25);
      return `double-trigger -> kinetic=${w.getDamage("kinetic").toFixed(1)}, lightning=${w.getDamage("lightning").toFixed(1)}`;
    },
  },
  {
    id: "noita-add-trigger-fireball-divide3-spark",
    name: "Add Trigger + Fireball + Divide By 3 + Spark",
    cards: ["add-trigger", "fireball", "divide-3", "spark"],
    supply: 160,
    makeWorld: (lex) =>
      new SimWorld({
        name: "noita-add-trigger-fireball-divide3-spark",
        supplyRules: [{ measureId: lex.measures.mana, pulses: [160], closeAfterLast: true }],
        fanSpreadRad: 0.4,
        targets: [
          { id: "front-ogre", x: 9, y: 0, vx: 0, vy: 0, radius: 0.7, hp: 200, maxHp: 200, wet: false, ally: false },
        ],
      }),
    verify: (w, compiled) => {
      assert.equal(compiled.patternCount, 2, "fireball Pattern + 1 shared spark Pattern reused x3");
      assert.equal(compiled.instanceCount, 4, "1 fireball + 3 spark instances");
      assert.equal(w.entitiesSpawned, 4, "1 fireball + 3 divided sparks spawned on contact");
      assert.ok(w.getDamage("fire") > 20);
      assert.ok(w.getDamage("kinetic") > 25);
      return `2 Patterns x 4 insts (Divide x3) -> fire=${w.getDamage("fire").toFixed(1)}, kinetic=${w.getDamage("kinetic").toFixed(1)}`;
    },
  },
  {
    id: "noita-orbiting-ice-fireball",
    name: "Orbiting Ice Fireball",
    cards: ["orbit-ice", "fireball"],
    supply: 120,
    makeWorld: (lex) =>
      new SimWorld({
        name: "noita-orbiting-ice-fireball",
        supplyRules: [{ measureId: lex.measures.mana, pulses: [120], closeAfterLast: true }],
        wallX: 16,
        targets: [
          { id: "flank-hiisi", x: 8, y: 1.5, vx: 0, vy: 0, radius: 1.0, hp: 100, maxHp: 100, wet: false, ally: false },
        ],
      }),
    verify: (w) => {
      assert.ok(w.orbitTicks >= 5, `expected >= 5 orbit ticks, got ${w.orbitTicks}`);
      assert.equal(w.orbitHostMatched, true);
      assert.ok(w.getAbsorbed("ice") > 3);
      assert.ok(w.getDamage("fire") > 55);
      return `orbitTicks=${w.orbitTicks}, ice=${w.getAbsorbed("ice").toFixed(1)}, fireDmg=${w.getDamage("fire").toFixed(1)}`;
    },
  },
  {
    id: "noita-fire-trail-speed-bubble",
    name: "Fire Trail + Speed Up + Bubble",
    cards: ["fire-trail", "speed-up", "bubble"],
    supply: 100,
    makeWorld: (lex) =>
      new SimWorld({
        name: "noita-fire-trail-speed-bubble",
        supplyRules: [{ measureId: lex.measures.mana, pulses: [100], closeAfterLast: true }],
        targets: [
          { id: "far-hiisi", x: 18, y: 0, vx: 0, vy: 0, radius: 0.7, hp: 120, maxHp: 120, wet: false, ally: false },
        ],
      }),
    verify: (w) => {
      assert.equal(w.entitiesSpawned, 1);
      assert.equal(w.hits, 1);
      assert.ok(w.getDamage("fire") > 2, "fire-trail must emit fire damage along flight");
      assert.ok(w.getDamage("kinetic") > 65, "boosted bubble must hit target with kinetic burst");
      return `speed x1.75 bubble -> fireTrail=${w.getDamage("fire").toFixed(1)}, kinetic=${w.getDamage("kinetic").toFixed(1)}`;
    },
  },
  {
    id: "noita-crit-on-wet-bolt",
    name: "Critical On Wet + Bolt",
    cards: ["crit-on-wet", "bolt"],
    supply: 100,
    makeWorld: (lex) =>
      new SimWorld({
        name: "noita-crit-on-wet-bolt",
        supplyRules: [{ measureId: lex.measures.mana, pulses: [100], closeAfterLast: true }],
        targets: [
          { id: "wet-hiisi", x: 10, y: 0, vx: 0, vy: 0, radius: 0.7, hp: 150, maxHp: 150, wet: true, ally: false },
        ],
      }),
    verify: (w) => {
      assert.equal(w.wetSensorHits, 1);
      assert.ok(w.getDamage("lightning") > 45, "wet target must trigger lightning crit via wet_sensor");
      assert.ok(w.getDamage("kinetic") > 20, "residual share routes to kinetic strike");
      return `wet crit triggered -> lightning=${w.getDamage("lightning").toFixed(1)}, kinetic=${w.getDamage("kinetic").toFixed(1)}`;
    },
  },
  {
    id: "noita-double-spark-bolt",
    name: "Double Cast: Spark + Bolt",
    cards: ["double", "spark", "bolt"],
    supply: 100,
    makeWorld: (lex) =>
      new SimWorld({
        name: "noita-double-spark-bolt",
        supplyRules: [{ measureId: lex.measures.mana, pulses: [100], closeAfterLast: true }],
        targets: [
          { id: "target-a", x: 10, y: 0, vx: 0, vy: 0, radius: 0.7, hp: 200, maxHp: 200, wet: false, ally: false },
        ],
      }),
    verify: (w) => {
      assert.equal(w.entitiesSpawned, 2, "double multicast spawns both spark and bolt");
      assert.ok(w.getDamage("kinetic") > 35);
      assert.ok(w.getDamage("lightning") > 30);
      return `multicast x2 -> kinetic=${w.getDamage("kinetic").toFixed(1)}, lightning=${w.getDamage("lightning").toFixed(1)}`;
    },
  },
  {
    id: "noita-multicast-5way",
    name: "5-Way Multicast: Divide x3 Spark + Double Spark",
    cards: ["double", "divide-3", "spark", "double", "spark", "spark"],
    supply: 150,
    makeWorld: (lex) =>
      new SimWorld({
        name: "noita-multicast-5way",
        supplyRules: [{ measureId: lex.measures.mana, pulses: [150], closeAfterLast: true }],
        targets: [
          { id: "heavy-hiisi", x: 10, y: 0, vx: 0, vy: 0, radius: 0.7, hp: 300, maxHp: 300, wet: false, ally: false },
        ],
      }),
    verify: (w, compiled) => {
      assert.equal(compiled.instanceCount, 6, "1 root + 5 spark instances");
      assert.equal(w.entitiesSpawned, 5, "5-way multicast spawns 5 sparks");
      assert.equal(w.hits, 5, "all 5 sparks hit target");
      assert.ok(w.getDamage("kinetic") > 90);
      return `multicast x5 (dyadic share) -> 5 hits, kinetic=${w.getDamage("kinetic").toFixed(1)}`;
    },
  },
];

const NON_DYADIC_SANITY_SPECS: readonly {
  readonly id: string;
  readonly cards: readonly NoitaCardId[];
  readonly expectedSpawned: number;
}[] = [
  {
    id: "noita-sanity-3way",
    cards: ["divide-3", "spark"],
    expectedSpawned: 3,
  },
  {
    id: "noita-sanity-7way",
    cards: ["double", "divide-3", "spark", "double", "divide-3", "spark", "spark"],
    expectedSpawned: 7,
  },
  {
    id: "noita-sanity-5way-trigger-payload",
    cards: ["spark-trigger", "double", "divide-3", "spark", "double", "spark", "spark"],
    expectedSpawned: 6,
  },
];

export function runNoitaWandExamples(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport[] {
  const reports: ExampleReport[] = [];

  for (const spec of WAND_SPECS) {
    const compiled = compileNoitaWand(lex, spec.cards, spec.supply);
    try {
      const world = spec.makeWorld(lex);
      using exec = new Execution(compiled.graph, adapter, { initialLocus: originLocus() });
      const ticks = runToCompletion(exec, world, 0.25);

      assert.equal(exec.getState(), ExecutionState.FINISHED, `${spec.id} must finish`);
      assert.equal(
        world.diagnostics.length,
        0,
        `${spec.id}: unexpected diagnostics ${JSON.stringify(world.diagnostics)}`,
      );
      assert.ok(
        world.totalAbsorbed() + world.totalUnhandled() <= world.totalInflow() + 1e-6,
        `${spec.id}: Lyapunov energy conservation bound`,
      );

      // Extra dry-target check on `crit-on-wet + bolt` reusing the exact same compiled Graph & Adapter!
      let extraNote = "";
      if (spec.id === "noita-crit-on-wet-bolt") {
        const dryWorld = new SimWorld({
          name: "noita-crit-on-wet-bolt-dry",
          supplyRules: [{ measureId: lex.measures.mana, pulses: [spec.supply], closeAfterLast: true }],
          targets: [
            { id: "dry-hiisi", x: 10, y: 0, vx: 0, vy: 0, radius: 0.7, hp: 150, maxHp: 150, wet: false, ally: false },
          ],
        });
        using dryExec = new Execution(compiled.graph, adapter, { initialLocus: originLocus() });
        runToCompletion(dryExec, dryWorld, 0.25);
        assert.equal(dryExec.getState(), ExecutionState.FINISHED);
        assert.equal(dryWorld.wetSensorDry, 1);
        assert.equal(dryWorld.getDamage("lightning"), 0, "dry target must NOT trigger lightning crit");
        assert.ok(dryWorld.getDamage("kinetic") > 75);
        extraNote = " (dry=0 lightning verified)";
      }

      const summary = spec.verify(world, compiled) + extraNote;
      reports.push({
        suite: "noita",
        id: spec.id,
        summary,
        ticks,
        inflow: world.totalInflow(),
        absorbed: world.totalAbsorbed(),
        unhandled: world.totalUnhandled(),
        damage: world.totalDamage(),
        healed: world.healed,
      });
    } finally {
      compiled.graph.release();
    }
  }

  // Non-dyadic multicast share sanity checks (3-way, 7-way, and 5-way trigger payload)
  for (const sanity of NON_DYADIC_SANITY_SPECS) {
    const compiled = compileNoitaWand(lex, sanity.cards, 210);
    try {
      const world = new SimWorld({
        name: sanity.id,
        supplyRules: [{ measureId: lex.measures.mana, pulses: [210], closeAfterLast: true }],
        targets: [
          { id: "dummy", x: 10, y: 0, vx: 0, vy: 0, radius: 0.7, hp: 500, maxHp: 500, wet: false, ally: false },
        ],
      });
      using exec = new Execution(compiled.graph, adapter, { initialLocus: originLocus() });
      runToCompletion(exec, world, 0.25);
      assert.equal(exec.getState(), ExecutionState.FINISHED, `${sanity.id} must finish`);
      assert.equal(world.diagnostics.length, 0, `${sanity.id} unexpected diagnostics`);
      assert.equal(world.entitiesSpawned, sanity.expectedSpawned, `${sanity.id} entity count`);
      assert.ok(
        world.totalAbsorbed() + world.totalUnhandled() <= world.totalInflow() + 1e-6,
        `${sanity.id}: Lyapunov energy conservation bound`,
      );
    } finally {
      compiled.graph.release();
    }
  }

  return reports;
}
