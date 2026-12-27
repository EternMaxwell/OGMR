/**
 * Shared OGMR v1.0.0 Lexicon for the real-world TypeScript showcase suite.
 *
 * Demonstrates:
 * - Domain-agnostic measures (`mana`, `fire`, `ice`, `lightning`, `kinetic`)
 * - Contractive Bellman-Ford no-arbitrage conversions compiling to canonical APSP routes
 *   (including 2-hop `fire -> mana -> ice` and `ice -> mana -> fire`)
 * - Static concept `allowedMeasures` whitelists (empty = any, 1 = unique bound, >=2 = whitelist)
 * - Named parameter descriptors with compile-time bounds
 * - Lossless `Lexicon.dumpJson() -> LexiconBuilder.loadJson()` round-trip verification
 */
import assert from "node:assert/strict";

import {
  Context,
  Lexicon,
  LexiconBuilder,
  type ConceptId,
  type MeasureId,
} from "../../bindings/node/src/index.ts";

export interface ShowcaseMeasures {
  readonly mana: MeasureId;
  readonly fire: MeasureId;
  readonly ice: MeasureId;
  readonly lightning: MeasureId;
  readonly kinetic: MeasureId;
}

export interface ShowcaseConcepts {
  readonly projectile: ConceptId;
  readonly orbit: ConceptId;
  readonly emit: ConceptId;
  readonly wetSensor: ConceptId;
  readonly shield: ConceptId;
  readonly mine: ConceptId;
}

export interface ShowcaseLexiconIds {
  readonly measures: ShowcaseMeasures;
  readonly concepts: ShowcaseConcepts;
  readonly measureNames: ReadonlyMap<MeasureId, string>;
  readonly conceptNames: ReadonlyMap<ConceptId, string>;
}

export interface ShowcaseLexicon extends ShowcaseLexiconIds {
  readonly lexicon: Lexicon;
}

/** Named parameter indices matching the Lexicon registration order. */
export const PROJECTILE_PARAM = {
  speed: 0,
  upkeepRate: 1,
  maxRange: 2,
  pierceCount: 3,
} as const;

export const ORBIT_PARAM = {
  radius: 0,
  angularSpeed: 1,
  duration: 2,
} as const;

export const EMIT_PARAM = {
  radius: 0,
} as const;

export const SHIELD_PARAM = {
  upkeepRate: 0,
} as const;

export const MINE_PARAM = {
  triggerRadius: 0,
} as const;

export interface ProjectileParams {
  readonly speed: number;
  readonly upkeepRate: number;
  readonly maxRange: number;
  readonly pierceCount: number;
}

export function projectileParams(p: ProjectileParams): readonly number[] {
  return [p.speed, p.upkeepRate, p.maxRange, p.pierceCount];
}

export function orbitParams(
  radius: number,
  angularSpeed: number,
  duration: number,
): readonly number[] {
  return [radius, angularSpeed, duration];
}

export function emitParams(radius: number): readonly number[] {
  return [radius];
}

export function shieldParams(upkeepRate: number): readonly number[] {
  return [upkeepRate];
}

export function mineParams(triggerRadius: number): readonly number[] {
  return [triggerRadius];
}

function approxEqual(actual: number, expected: number, eps = 1e-9): void {
  assert.ok(
    Math.abs(actual - expected) <= eps,
    `expected ${actual} to be within ${eps} of ${expected}`,
  );
}

/**
 * Verifies lossless `dumpJson() -> loadJson()` round-trip on the showcase Lexicon,
 * including measure/concept/conversion counts, parameter metadata, and 2-hop APSP routing.
 */
export function verifyLexiconJsonRoundTrip(ctx: Context, lexicon: Lexicon): void {
  const dumped = lexicon.dumpJson();
  using lb = new LexiconBuilder(ctx);
  lb.loadJson(dumped);
  using rt = lb.build();

  assert.equal(rt.getMeasureCount(), lexicon.getMeasureCount());
  assert.equal(rt.getConceptCount(), lexicon.getConceptCount());
  assert.equal(rt.getConversionCount(), lexicon.getConversionCount());

  const projInfo = lexicon.getConceptInfo(lexicon.findConcept("projectile"));
  const rtProjInfo = rt.getConceptInfo(rt.findConcept("projectile"));
  assert.deepEqual(rtProjInfo.params, projInfo.params);
  assert.equal(rtProjInfo.allowedMeasures.length, projInfo.allowedMeasures.length);

  const emitInfo = rt.getConceptInfo(rt.findConcept("emit"));
  assert.deepEqual(emitInfo.allowedMeasures, []);

  // Verify 2-hop APSP route: fire -> mana (0.5, loss 0.3) -> ice (0.8, loss 0.1)
  const route = rt.getConversionRoute(rt.findMeasure("fire"), rt.findMeasure("ice"));
  assert.equal(route.reachable, true);
  assert.equal(route.hops, 2);
  approxEqual(route.rate, 0.4);
  approxEqual(route.retention, 0.63);
}

/**
 * Builds the shared v1.0 showcase Lexicon and validates its lossless JSON round-trip.
 */
export function createShowcaseLexicon(ctx: Context): ShowcaseLexicon {
  using lb = new LexiconBuilder(ctx);

  const mana = lb.addMeasure("mana");
  const fire = lb.addMeasure("fire");
  const ice = lb.addMeasure("ice");
  const lightning = lb.addMeasure("lightning");
  const kinetic = lb.addMeasure("kinetic");

  // Contractive conversion graph (every cycle satisfies prod(rate / (1 - loss)) < 1).
  // `fire -> mana` enables 2-hop APSP `fire -> mana -> ice` and `fire -> mana -> kinetic`.
  // `ice -> mana` enables heterogeneous `fire + ice -> mana` convergence rituals.
  lb.addConversion(mana, fire, 0.8, 0.1);
  lb.addConversion(mana, ice, 0.8, 0.1);
  lb.addConversion(mana, lightning, 0.8, 0.1);
  lb.addConversion(mana, kinetic, 0.9, 0.05);
  lb.addConversion(fire, mana, 0.5, 0.3);
  lb.addConversion(ice, mana, 0.5, 0.3);

  const projectile = lb.addConcept({
    name: "projectile",
    allowedMeasures: [mana, fire, ice, lightning, kinetic],
    params: [
      { name: "speed", min: 0, max: 200 },
      { name: "upkeepRate", min: 0, max: 1000 },
      { name: "maxRange", min: 0, max: 500 },
      { name: "pierceCount", min: 0, max: 20 },
    ],
  });

  const orbit = lb.addConcept({
    name: "orbit",
    allowedMeasures: [fire, ice, lightning, mana],
    params: [
      { name: "radius", min: 0.1, max: 50 },
      { name: "angularSpeed", min: -50, max: 50 },
      { name: "duration", min: 0, max: 100 },
    ],
  });

  const emit = lb.addConcept({
    name: "emit",
    allowedMeasures: [],
    params: [{ name: "radius", min: 0, max: 100 }],
  });

  const wetSensor = lb.addConcept({
    name: "wet_sensor",
    allowedMeasures: [mana],
    params: [],
  });

  const shield = lb.addConcept({
    name: "shield",
    allowedMeasures: [mana],
    params: [{ name: "upkeepRate", min: 0, max: 1000 }],
  });

  const mine = lb.addConcept({
    name: "mine",
    allowedMeasures: [fire, ice, kinetic, lightning],
    params: [{ name: "triggerRadius", min: 0.1, max: 100 }],
  });

  const lexicon = lb.build();
  verifyLexiconJsonRoundTrip(ctx, lexicon);

  const measures: ShowcaseMeasures = { mana, fire, ice, lightning, kinetic };
  const concepts: ShowcaseConcepts = {
    projectile,
    orbit,
    emit,
    wetSensor,
    shield,
    mine,
  };

  const measureNames = new Map<MeasureId, string>([
    [mana, "mana"],
    [fire, "fire"],
    [ice, "ice"],
    [lightning, "lightning"],
    [kinetic, "kinetic"],
  ]);

  const conceptNames = new Map<ConceptId, string>([
    [projectile, "projectile"],
    [orbit, "orbit"],
    [emit, "emit"],
    [wetSensor, "wet_sensor"],
    [shield, "shield"],
    [mine, "mine"],
  ]);

  return { lexicon, measures, concepts, measureNames, conceptNames };
}
