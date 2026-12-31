/**
 * OGMR v1.0.0 4-Tier Multi-Domain Behavioral Audit Suite (`examples/ts/presets/audit.ts`).
 *
 * Uncompromising, fail-closed live verification of the 5-lexicon, 8-world,
 * 442-preset + 106-card + 30-wand architecture against the native OGMR runtime:
 *
 * - Tier A: Layered lexicon schema & `LexiconBuilder.import()` composition audit,
 *   zero arbitrary enum-dispatch parameter check, deliberate fail-closed
 *   `UNREACHABLE_CONVERSION` / `UNALLOWED_MEASURE` / layer-boundary tests,
 *   exhaustive compilation of all 442 presets + 106 solo cards + 30 named wands,
 *   zero legacy concept enforcement, and lossless native JSON round-trips.
 * - Tier B: Exhaustive live multi-domain execution of ALL 442 presets in their
 *   primary domain world (`rpg`, `social`, `occult`) verifying zero diagnostics,
 *   exact open-system conservation, and honest causal activity.
 * - Tier C: Cross-world matrix execution of 105 curated spatial presets (all 49
 *   Gallery + all 28 Composed + all 18 God-Wands + 10 selected Wands) across all
 *   6 spatial worlds (`rpg`, `rigid2d`, `sand`, `kinematic3d`, `rapier3d`,
 *   `voxel3d`), plus all 38 Social presets on `social` and all 38 Occult presets
 *   on `occult` (706 live runs) with strict disposal, zero diagnostics, and exact
 *   conservation.
 * - Tier D: 9 deep first-principles behavioral invariant & contrast checks:
 *   1. `FlowKind.PULSE` vs `FlowKind.CONTINUOUS` projectile/beam duality
 *   2. Honest non-absorption proof across `rpg`, `kinematic3d`, `rapier3d`,
 *      `social`, and `occult`
 *   3. Genuine `barrier` interception, `BY_WORLD` shatter -> `REST` discharge,
 *      and `cancelAll()` refund conservation
 *   4. Genuine `weaken` damage amplification contrast
 *   5. Genuine spatial kinematics (`teleport`, `swap`, `transmute(oil)`,
 *      `catalyze`) and typed binary `SpatialShape` geometry restriction
 *   6. Genuine alchemy & cellular reactions (`sand` lava+water, oil+heat, finite
 *      acid dissolution; `rpg` wet+electric damage contrast)
 *   7. Genuine native 0D Social dynamics (`forge_pact` + cancel, `censor` vs
 *      `propagate(rumor)` -> `REST`, `debate(legitimacy)`, `mobilize` flip,
 *      0D locus purity)
 *   8. Genuine native 0D Occult dynamics (`ward` intercept & `BY_WORLD -> REST`
 *      shatter backlash, `veil` vs weak/strong `divine_entity`, `summon(spirit)`
 *      + `cancelAll()` banishment, 0D locus purity)
 *   9. Studio / `inspectGraphForWorld` / `recordTrace` / `LiveSession` multi-lexicon
 *      integration
 *
 * Run via:
 *   node examples/ts/presets/audit.ts
 */
import fs from "node:fs";
import path from "node:path";
import Ajv2020Module from "ajv/dist/2020.js";
import type { ErrorObject, ValidateFunction } from "ajv/dist/2020.js";

import {
  Context,
  Graph,
  GraphBuilder,
  LexiconBuilder,
  OgmrError,
  ValidationErrorCode,
  VERSION,
} from "@ogmr/node";
import { resolveSchemasDir } from "../test/spec-paths.ts";
import {
  decodeLocus,
  encodeLocus,
  makeOccultLocusData,
  makeSocialLocusData,
  makeSpatialLocusData,
  type SpatialShape,
} from "../kits/locus.ts";
import {
  inspectGraphForWorld,
  type GraphValidatorAdapter,
} from "../viz/lexicons-api.ts";
import { SessionManager } from "../viz/session.ts";
import { hasContinuousJet, recordTrace } from "../viz/trace.ts";
import { createOccultAdapter } from "../worlds/occult/adapter.ts";
import type { OccultWorld } from "../worlds/occult/world.ts";
import type { RpgWorld } from "../worlds/rpg/world.ts";
import {
  ACID as SAND_ACID,
  FIRE as SAND_FIRE,
  OIL as SAND_OIL,
  STEAM as SAND_STEAM,
  STONE as SAND_STONE,
  type SandWorld,
} from "../worlds/sand/world.ts";
import {
  createScene,
  type SceneOptions,
  type WorldName,
} from "../worlds/scenes.ts";
import { createSocialAdapter } from "../worlds/social/adapter.ts";
import type { SocialWorld } from "../worlds/social/world.ts";
import { createSpatialAdapter } from "../worlds/spatial-adapter.ts";
import {
  composedGraph,
  directGraph,
  dyadicWeights,
  instEnd,
  makeChannel,
  makeConceptNode,
  makeEntryNode,
  makeLifNode,
  makeSubgraph,
} from "./builders.ts";
import {
  ALCHEMY_LEXICON_ID,
  ALL_PRESETS,
  CARD_NAMES,
  COMPOSED_PRESETS,
  GALLERY_PRESETS,
  GOD_WAND_PRESETS,
  LEXICON_DOCS,
  LEXICON_IDS,
  OCCULT_LEXICON_ID,
  OCCULT_PRESETS,
  PHYSICAL_LEXICON_ID,
  PRESET_BY_ID,
  PRESET_COUNTS,
  SOCIAL_LEXICON_ID,
  SOCIAL_PRESETS,
  WAND_PRESETS,
  WANDS,
  buildLexiconRegistry,
  compileGraphDoc,
  compileWand,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
  type LexiconId,
  type PresetEntry,
  type V1GraphDoc,
  type V1SubgraphDoc,
} from "./index.ts";

/* ========================================================================= */
/* 1. Constants, Reporting Structures & Ajv Bootstrap                        */
/* ========================================================================= */

const DT = 1 / 30;
const MAX_TICKS_B = 90; // 3.0s at 30 Hz
const MAX_TICKS_C = 45; // 1.5s at 30 Hz
const MIN_TICKS = 3;
const CONSERVATION_REL_TOL = 1e-6;
const ZERO_ABSORPTION_EPS = 1e-12;

const SPATIAL_WORLDS: readonly WorldName[] = [
  "rpg",
  "rigid2d",
  "sand",
  "kinematic3d",
  "rapier3d",
  "voxel3d",
];

const EXPECTED_LEXICON_COUNTS: Readonly<
  Record<LexiconId, { measures: number; concepts: number }>
> = Object.freeze({
  "ogmr.core.v1": { measures: 0, concepts: 3 },
  "ogmr.physical.v1": { measures: 10, concepts: 40 },
  "ogmr.alchemy.v1": { measures: 20, concepts: 44 },
  "ogmr.social.v1": { measures: 12, concepts: 22 },
  "ogmr.occult.v1": { measures: 12, concepts: 25 },
});

const FORBIDDEN_ENUM_PARAM_NAMES: ReadonlySet<string> = new Set([
  "kind",
  "mode",
  "shape",
  "dirmode",
  "pathmode",
  "holdmode",
  "scopemode",
  "tiekind",
  "targetmat",
  "sign",
  "orbitmode",
  "mod_kind",
  "sensor_kind",
  "scope",
]);

const LEGACY_CONCEPTS: ReadonlySet<string> = new Set([
  "emit",
  "modulate",
  "sensor",
  "periodic",
  "delay",
  "contact",
  "thread",
]);

const SELECTED_TIER_C_WAND_IDS: readonly string[] = [
  "wand:spark-bolt",
  "wand:trigger-fireball",
  "wand:double-trigger-alchemy",
  "wand:timer-ice-burst",
  "wand:oil-fire-catalysis",
  "wand:wet-lightning-lance",
  "wand:teleport-blink",
  "wand:homing-pierce-railgun",
  "wand:orbital-blade-cage",
  "wand:aegis-recoil-fortress",
];

/**
 * Documented allowlist of presets that legitimately finish with zero absorption
 * in the default staged arena because they are genuinely defensive/utility/
 * condition-gated/short-range/material-specific operations whose trigger condition
 * is honestly absent in the default starting setup (never faking absorption).
 */
const EXPECTED_ZERO_ABSORPTION_PRESETS: Readonly<Record<string, string>> = {
  "noita:luminous-drill":
    "short-range cutting raycast(maxRange=4.5) shorter than caster-to-goblin standoff distance",
  "noita:digging-bolt":
    "short-range digging raycast(maxRange=4.0) shorter than distance to walls or goblins",
  "noita:healing-bolt":
    "cohesion bolt hitting full-HP goblins honestly absorbs 0 and returns 100% unabsorbed",
  "noita:drilling-shot":
    "terrain excavator routing 100% FLOW into excavate hits fleshy goblins rather than solid walls",
  "noita:matter-eater":
    "terrain excavator hitting fleshy goblins rather than solid walls honestly absorbs 0",
  "noita:circle-of-unstable-metamorphosis":
    "local transmute(oil) + catalyze around caster (r=4) with no water/oil surfaces inside radius",
  "noita:projectile-transmutation-field":
    "defensive sense_motion(minSpeed=2) around caster with no incoming fast projectiles",
  "noita:spells-to-acid":
    "defensive sense_motion(minSpeed=1.5) around caster with no incoming fast projectiles",
  "noita:repulsion-ward":
    "defensive sense_motion(minSpeed=3) ring around caster with no incoming fast projectiles",
  "noita:alchemist-distillation-aura":
    "caster-bound distill(water) + dispel(water) (r=3.8) with no water puddles or fields in radius",
  "gallery:water-to-oil-transmute":
    "local transmute(oil) (r=4) centered at caster, short of the mid-field water puddle at x=8",
  "noita:formation-bifurcated":
    "2-way scatter(spreadAngle=0.85) fires symmetrically above/below the central goblin cluster",
  "noita:double-scatter-spell":
    "2-way scatter(spreadAngle=0.78) fires symmetrically above/below the central goblin cluster",
  "noita:warp-cast":
    "raycast(maxRange=26) --REST--> miss-warp hits foreground goblin on unwired MATCH instead of REST",
  "noita:spark-bolt-with-timer":
    "REST-only expiration payload; foreground goblin hit exits on unwired MATCH instead of expiring to REST",
  "noita:glitter-bomb":
    "REST-only expiration scatter payload; foreground goblin hit exits on unwired MATCH",
  "noita:fireworks":
    "REST-only expiration scatter payload; foreground goblin hit exits on unwired MATCH",
  "noita:downwards-bolt-bundle":
    "REST-only expiration scatter payload; foreground goblin hit exits on unwired MATCH",
  "noita:add-expiration-trigger":
    "REST-only expiration trigger payload; foreground goblin hit exits on unwired MATCH",
};

type TierName = "A" | "B" | "C" | "D";

interface CheckRecord {
  readonly tier: TierName;
  readonly id: string;
  readonly passed: boolean;
  readonly detail: string;
}

interface FindingRecord {
  readonly tier: TierName;
  readonly severity: "BUG" | "NOTE";
  readonly subject: string;
  readonly detail: string;
}

interface RunSummary {
  readonly presetId: string;
  readonly world: WorldName;
  readonly ticks: number;
  readonly activeRuns: number;
  readonly inflow: number;
  readonly absorbed: number;
  readonly unhandled: number;
  readonly held: number;
  readonly cancelled: number;
  readonly maxImbalance: number;
  readonly diagnostics: number;
  readonly causalDelta: number;
  readonly eventCount: number;
  readonly rippleCount: number;
}

interface AjvLike {
  compile(schema: object): ValidateFunction;
}
type AjvCtor = new (opts?: { strict?: boolean; allErrors?: boolean }) => AjvLike;

function createAjv2020(): AjvLike {
  const mod = Ajv2020Module as unknown as { default?: AjvCtor } | AjvCtor;
  const Ctor: AjvCtor = typeof mod === "function" ? mod : mod.default!;
  return new Ctor({ strict: true, allErrors: true });
}

/* ========================================================================= */
/* 2. Utility & Graph Inspection Helpers                                     */
/* ========================================================================= */

function sumRecord(rec: Readonly<Record<string, number>>): number {
  let total = 0;
  for (const v of Object.values(rec)) {
    if (Number.isFinite(v)) total += v;
  }
  return total;
}

function fmtNum(v: number, digits = 3): string {
  return Number.isFinite(v) ? v.toFixed(digits) : String(v);
}

function formatAjvErrors(errors: ErrorObject[] | null | undefined): string {
  if (!errors || errors.length === 0) return "unknown schema error";
  return errors
    .slice(0, 3)
    .map((e) => `${e.instancePath || "/"} ${e.message ?? e.keyword}`)
    .join("; ");
}

function maxMetricDiff(
  a: Readonly<Record<string, number>>,
  b: Readonly<Record<string, number>>,
): number {
  let maxAbs = 0;
  const keys = new Set([...Object.keys(a), ...Object.keys(b)]);
  for (const k of keys) {
    const d = Math.abs((a[k] ?? 0) - (b[k] ?? 0));
    if (d > maxAbs) maxAbs = d;
  }
  return maxAbs;
}

function collectGraphConcepts(doc: V1SubgraphDoc): string[] {
  const out: string[] = [];
  const seen = new Set<V1SubgraphDoc>();
  const walk = (scope: V1SubgraphDoc, depth: number): void => {
    if (seen.has(scope) || depth > 64) return;
    seen.add(scope);
    for (const n of scope.nodes ?? []) {
      if (typeof n.concept === "string" && n.concept.length > 0) {
        out.push(n.concept);
      }
    }
    for (const sub of Object.values(scope.subgraphs ?? {})) {
      walk(sub, depth + 1);
    }
    seen.delete(scope);
  };
  walk(doc, 0);
  return out;
}

function primaryWorldForPreset(entry: PresetEntry, doc: V1GraphDoc): WorldName {
  if (doc.lexicon === SOCIAL_LEXICON_ID || entry.domain === "social") return "social";
  if (doc.lexicon === OCCULT_LEXICON_ID || entry.domain === "occult") return "occult";
  return "rpg";
}

function runtimeLexiconForWorld(
  registry: CompiledLexiconRegistry,
  world: WorldName,
): CompiledLexicon {
  if (world === "social") return registry.social;
  if (world === "occult") return registry.occult;
  return registry.alchemy;
}

function expectValidationFailure(
  lexicon: CompiledLexicon,
  doc: V1GraphDoc,
  expectedCode: ValidationErrorCode,
): { ok: boolean; detail: string } {
  const gb = new GraphBuilder(lexicon.lexicon);
  try {
    gb.loadJson(JSON.stringify(doc));
    const g = gb.build();
    g.release();
    return {
      ok: false,
      detail: `expected ValidationErrorCode=${expectedCode} but build() succeeded`,
    };
  } catch (err) {
    if (err instanceof OgmrError) {
      const code = err.validationError?.code ?? gb.getLastError().code;
      if (code === expectedCode) {
        return { ok: true, detail: `rejected with ValidationErrorCode=${code}` };
      }
      return {
        ok: false,
        detail: `expected ValidationErrorCode=${expectedCode}, got code=${code} (${err.message})`,
      };
    }
    return {
      ok: false,
      detail: `unexpected non-OgmrError: ${err instanceof Error ? err.message : String(err)}`,
    };
  } finally {
    gb.release();
  }
}

function expectCompileRejected(
  lexicon: CompiledLexicon,
  doc: V1GraphDoc,
): { ok: boolean; detail: string } {
  const gb = new GraphBuilder(lexicon.lexicon);
  try {
    gb.loadJson(JSON.stringify(doc));
    const g = gb.build();
    g.release();
    return { ok: false, detail: `expected compilation failure on ${lexicon.id} but succeeded` };
  } catch (err) {
    if (err instanceof OgmrError) {
      const jCode = err.jsonError?.code ?? 0;
      const vCode = err.validationError?.code ?? gb.getLastError().code;
      return { ok: true, detail: `rejected (jsonCode=${jCode}, valCode=${vCode})` };
    }
    return {
      ok: false,
      detail: `unexpected non-OgmrError: ${err instanceof Error ? err.message : String(err)}`,
    };
  } finally {
    gb.release();
  }
}

class BaselineCache {
  private readonly cache = new Map<string, Record<string, number>[]>();
  private readonly ctx: Context;
  private readonly registry: CompiledLexiconRegistry;
  private readonly sharedAdapters: SceneOptions;

  constructor(
    ctx: Context,
    registry: CompiledLexiconRegistry,
    sharedAdapters: SceneOptions,
  ) {
    this.ctx = ctx;
    this.registry = registry;
    this.sharedAdapters = sharedAdapters;
  }

  get(world: WorldName, ticks: number, stage: boolean): Record<string, number> {
    const key = `${world}:${stage ? 1 : 0}`;
    let series = this.cache.get(key);
    if (!series) {
      series = [];
      const scene = createScene(world, this.ctx, this.registry, {
        ...this.sharedAdapters,
        stage,
        seed: 1,
      });
      try {
        series.push(scene.metrics());
        for (let i = 0; i < MAX_TICKS_B; i++) {
          scene.step(DT);
          series.push(scene.metrics());
        }
      } finally {
        scene.dispose();
      }
      this.cache.set(key, series);
    }
    const idx = Math.max(0, Math.min(ticks, series.length - 1));
    return series[idx]!;
  }
}

function executeGraphInScene(params: {
  presetId: string;
  doc: V1GraphDoc;
  graph: Graph;
  world: WorldName;
  budget: number;
  castPreset?: string;
  maxTicks: number;
  stage: boolean;
  ctx: Context;
  registry: CompiledLexiconRegistry;
  sharedAdapters: SceneOptions;
  baselines?: BaselineCache;
}): RunSummary {
  const lex = params.registry.forGraph(params.doc);
  const streamTicks = hasContinuousJet(params.doc, lex) ? 16 : 1;
  const scene = createScene(params.world, params.ctx, params.registry, {
    ...params.sharedAdapters,
    stage: params.stage,
    seed: 1,
  });

  try {
    const adapterErr = scene.validateGraph(params.graph);
    if (adapterErr !== null) {
      throw new Error(
        `adapter.validateGraph failed on ${params.presetId}@${params.world}: code=${adapterErr.code}, measureId=${adapterErr.measureId}, conceptId=${adapterErr.conceptId}`,
      );
    }

    scene.cast(params.graph, params.budget, {
      ...(params.castPreset !== undefined ? { preset: params.castPreset } : {}),
      streamTicks,
    });

    let ticks = 0;
    for (let i = 0; i < params.maxTicks; i++) {
      scene.step(DT);
      ticks = i + 1;
      if (ticks >= MIN_TICKS && scene.activeRunCount() === 0) break;
    }

    const ledger = scene.getLedger();
    const afterMetrics = scene.metrics();
    const causalDelta = params.baselines
      ? maxMetricDiff(afterMetrics, params.baselines.get(params.world, ticks, params.stage))
      : 0;

    return {
      presetId: params.presetId,
      world: params.world,
      ticks,
      activeRuns: scene.activeRunCount(),
      inflow: sumRecord(ledger.inflow),
      absorbed: sumRecord(ledger.absorbed),
      unhandled: sumRecord(ledger.unhandled),
      held: ledger.held,
      cancelled: ledger.cancelled,
      maxImbalance: ledger.maxImbalance,
      diagnostics: ledger.diagnostics,
      causalDelta,
      eventCount: scene.getEvents().length,
      rippleCount: scene.getRipples().length,
    };
  } finally {
    scene.dispose();
  }
}

function countSandMaterial(world: SandWorld, mat: number): number {
  let count = 0;
  for (let i = 0; i < world.mat.length; i++) {
    if (world.mat[i] === mat) count++;
  }
  return count;
}

/* ========================================================================= */
/* 3. Main 4-Tier Audit Runner                                               */
/* ========================================================================= */

function main(): void {
  const t0 = performance.now();
  const checks: CheckRecord[] = [];
  const findings: FindingRecord[] = [];

  const record = (
    tier: TierName,
    id: string,
    passed: boolean,
    detail: string,
    bugOnFail = true,
  ): void => {
    checks.push({ tier, id, passed, detail });
    if (!passed && bugOnFail) {
      findings.push({ tier, severity: "BUG", subject: `${tier}:${id}`, detail });
    }
  };

  const ajv = createAjv2020();
  const schemasDir = resolveSchemasDir();
  const lexiconSchema = JSON.parse(
    fs.readFileSync(path.join(schemasDir, "lexicon.schema.json"), "utf8"),
  ) as object;
  const graphSchema = JSON.parse(
    fs.readFileSync(path.join(schemasDir, "graph.schema.json"), "utf8"),
  ) as object;
  const validateLexiconDoc = ajv.compile(lexiconSchema);
  const validateGraphDoc = ajv.compile(graphSchema);

  const ctx = new Context({ maxActivationsPerStep: 50_000 });
  const registry = buildLexiconRegistry(ctx);
  const sharedSpatialAdapter = createSpatialAdapter(ctx, registry.alchemy);
  const sharedSocialAdapter = createSocialAdapter(ctx, registry.social);
  const sharedOccultAdapter = createOccultAdapter(ctx, registry.occult);
  const sharedAdapters: SceneOptions = {
    spatialAdapter: sharedSpatialAdapter,
    socialAdapter: sharedSocialAdapter,
    occultAdapter: sharedOccultAdapter,
  };
  const adapterForWorld = (world: WorldName): GraphValidatorAdapter => {
    if (world === "social") return sharedSocialAdapter;
    if (world === "occult") return sharedOccultAdapter;
    return sharedSpatialAdapter;
  };

  // Cache compiled graphs for reuse between Tier A, B, and C
  const presetDocs = new Map<string, V1GraphDoc>();
  const runtimeGraphs = new Map<string, Graph>();

  try {
    console.log(
      `=== OGMR v${VERSION.major}.${VERSION.minor}.${VERSION.patch} 4-Tier Multi-Domain Behavioral Audit ===`,
    );
    console.log(
      `Catalog: ${PRESET_COUNTS.total} presets (${PRESET_COUNTS.noita} noita + ${PRESET_COUNTS.extraNoita} extra + ${PRESET_COUNTS.gallery} gallery + ${PRESET_COUNTS.composed} composed + ${PRESET_COUNTS.social} social + ${PRESET_COUNTS.occult} occult + ${PRESET_COUNTS.wands} wands + ${PRESET_COUNTS.fixtures} fixtures), ${PRESET_COUNTS.cards} cards, ${WANDS.length} named wands`,
    );

    /* ===================================================================== */
    /* TIER A -- Layered Lexicon, Schema, Zero-Enum-Param & Compilation      */
    /* ===================================================================== */
    console.log("\n--- [Tier A] Layered Lexicon, Schema, Zero-Enum & Compilation Audit ---");

    // A1: All 5 LEXICON_DOCS validate against spec/schemas/lexicon.schema.json
    const lexSchemaErrors: string[] = [];
    for (const id of LEXICON_IDS) {
      const doc = LEXICON_DOCS[id];
      if (!validateLexiconDoc(doc)) {
        lexSchemaErrors.push(`${id}: ${formatAjvErrors(validateLexiconDoc.errors)}`);
      }
    }
    record(
      "A",
      "lexicon-schema-5",
      lexSchemaErrors.length === 0,
      lexSchemaErrors.length === 0
        ? `all 5 LEXICON_DOCS valid under lexicon.schema.json`
        : lexSchemaErrors.join(" | "),
    );

    // A2: Exact imported counts on native Lexicon handles
    const countMismatches: string[] = [];
    for (const id of LEXICON_IDS) {
      const compiled = registry.byId[id];
      const exp = EXPECTED_LEXICON_COUNTS[id];
      const mCount = compiled.lexicon.getMeasureCount();
      const cCount = compiled.lexicon.getConceptCount();
      if (mCount !== exp.measures || cCount !== exp.concepts) {
        countMismatches.push(
          `${id}: got (${mCount}M, ${cCount}C), expected (${exp.measures}M, ${exp.concepts}C)`,
        );
      }
    }
    record(
      "A",
      "lexicon-import-counts",
      countMismatches.length === 0,
      countMismatches.length === 0
        ? "core(0M,3C), physical(10M,40C), alchemy(20M,44C), social(12M,22C), occult(12M,25C)"
        : countMismatches.join(" | "),
    );

    // A3: Zero arbitrary enum-dispatch parameters across all 5 lexicons
    const enumParamHits: string[] = [];
    for (const id of LEXICON_IDS) {
      const doc = LEXICON_DOCS[id];
      for (const c of doc.concepts ?? []) {
        for (const p of c.params ?? []) {
          const pname = (p.name ?? "").trim().toLowerCase();
          if (FORBIDDEN_ENUM_PARAM_NAMES.has(pname)) {
            enumParamHits.push(`doc:${id}:${c.name}.${p.name}`);
          }
        }
      }
      const lex = registry.byId[id].lexicon;
      const cCount = lex.getConceptCount();
      for (let i = 0; i < cCount; i++) {
        const info = lex.getConceptAt(i);
        for (const p of info.params) {
          const pname = p.name.trim().toLowerCase();
          if (FORBIDDEN_ENUM_PARAM_NAMES.has(pname)) {
            enumParamHits.push(`native:${id}:${info.name}.${p.name}`);
          }
        }
      }
    }
    record(
      "A",
      "zero-enum-params",
      enumParamHits.length === 0,
      enumParamHits.length === 0
        ? "0 forbidden enum-dispatch parameters across all 5 lexicons (docs + native)"
        : enumParamHits.join(", "),
    );

    // A4a: Deliberate UNREACHABLE_CONVERSION fail-closed checks
    const unreachableCases: ReadonlyArray<{
      lexId: LexiconId;
      from: string;
      to: string;
    }> = [
      { lexId: PHYSICAL_LEXICON_ID, from: "damage", to: "cohesion" },
      { lexId: PHYSICAL_LEXICON_ID, from: "stone", to: "electric" },
      { lexId: ALCHEMY_LEXICON_ID, from: "blood", to: "mana" },
      { lexId: SOCIAL_LEXICON_ID, from: "scandal", to: "legitimacy" },
      { lexId: OCCULT_LEXICON_ID, from: "corruption", to: "faith" },
    ];
    const unreachableFailures: string[] = [];
    for (const tc of unreachableCases) {
      const comp = registry.byId[tc.lexId];
      const fromId = comp.lexicon.findMeasure(tc.from);
      const toId = comp.lexicon.findMeasure(tc.to);
      const route = comp.lexicon.getConversionRoute(fromId, toId);
      if (route.reachable) {
        unreachableFailures.push(`${tc.lexId} ${tc.from}->${tc.to}: route unexpectedly reachable`);
        continue;
      }
      const badDoc = directGraph(
        tc.lexId,
        [makeEntryNode("in", tc.from), makeEntryNode("out", tc.to)],
        [makeChannel("in", "out", { weight: 1 })],
      );
      const res = expectValidationFailure(
        comp,
        badDoc,
        ValidationErrorCode.UNREACHABLE_CONVERSION,
      );
      if (!res.ok) {
        unreachableFailures.push(`${tc.lexId} ${tc.from}->${tc.to}: ${res.detail}`);
      }
    }
    record(
      "A",
      "unreachable-conversion-fail-closed",
      unreachableFailures.length === 0,
      unreachableFailures.length === 0
        ? `all ${unreachableCases.length} unreachable pairs returned reachable=false & threw UNREACHABLE_CONVERSION`
        : unreachableFailures.join(" | "),
    );

    // A4b: Deliberate UNALLOWED_MEASURE fail-closed checks
    const unallowedCases: ReadonlyArray<{
      lexId: LexiconId;
      concept: string;
      measure: string;
    }> = [
      { lexId: PHYSICAL_LEXICON_ID, concept: "teleport", measure: "stone" },
      { lexId: PHYSICAL_LEXICON_ID, concept: "dispel", measure: "damage" },
      { lexId: SOCIAL_LEXICON_ID, concept: "debate", measure: "scandal" },
      { lexId: OCCULT_LEXICON_ID, concept: "purge", measure: "corruption" },
    ];
    const unallowedFailures: string[] = [];
    for (const tc of unallowedCases) {
      const comp = registry.byId[tc.lexId];
      const badDoc = directGraph(
        tc.lexId,
        [
          makeEntryNode("in", tc.measure),
          makeConceptNode("op", tc.concept, undefined, tc.measure),
        ],
        [makeChannel("in", "op", { weight: 1 })],
      );
      const res = expectValidationFailure(
        comp,
        badDoc,
        ValidationErrorCode.UNALLOWED_MEASURE,
      );
      if (!res.ok) {
        unallowedFailures.push(`${tc.lexId} ${tc.concept}(${tc.measure}): ${res.detail}`);
      }
    }
    record(
      "A",
      "unallowed-measure-fail-closed",
      unallowedFailures.length === 0,
      unallowedFailures.length === 0
        ? `all ${unallowedCases.length} disallowed concept/measure pairs threw UNALLOWED_MEASURE`
        : unallowedFailures.join(" | "),
    );

    // A4c: Layer boundary checks (alchemy terms inside physical, cross-domain isolation)
    const boundaryFailures: string[] = [];
    const boundaryTests: ReadonlyArray<{
      label: string;
      lexId: LexiconId;
      doc: V1GraphDoc;
    }> = [
      {
        label: "oil in physical",
        lexId: PHYSICAL_LEXICON_ID,
        doc: directGraph(
          PHYSICAL_LEXICON_ID,
          [makeEntryNode("in", "oil"), makeConceptNode("m", "manifest", undefined, "oil")],
          [makeChannel("in", "m", { weight: 1 })],
        ),
      },
      {
        label: "imbue in physical",
        lexId: PHYSICAL_LEXICON_ID,
        doc: directGraph(
          PHYSICAL_LEXICON_ID,
          [makeEntryNode("in", "water"), makeConceptNode("im", "imbue", { duration: 4 }, "water")],
          [makeChannel("in", "im", { weight: 1 })],
        ),
      },
      {
        label: "rumor in alchemy",
        lexId: ALCHEMY_LEXICON_ID,
        doc: directGraph(
          ALCHEMY_LEXICON_ID,
          [makeEntryNode("in", "rumor"), makeConceptNode("m", "manifest", undefined, "rumor")],
          [makeChannel("in", "m", { weight: 1 })],
        ),
      },
      {
        label: "walk_curse in social",
        lexId: SOCIAL_LEXICON_ID,
        doc: directGraph(
          SOCIAL_LEXICON_ID,
          [
            makeEntryNode("in", "rumor"),
            makeConceptNode("w", "walk_curse", { maxHops: 2, hopDelay: 0.2 }, "rumor"),
          ],
          [makeChannel("in", "w", { weight: 1 })],
        ),
      },
    ];
    for (const bt of boundaryTests) {
      const res = expectCompileRejected(registry.byId[bt.lexId], bt.doc);
      if (!res.ok) boundaryFailures.push(`${bt.label}: ${res.detail}`);
    }
    record(
      "A",
      "layer-boundary-isolation",
      boundaryFailures.length === 0,
      boundaryFailures.length === 0
        ? `all ${boundaryTests.length} cross-layer/cross-domain violations rejected natively`
        : boundaryFailures.join(" | "),
    );

    // A5 & A6: ALL 442 presets + ALL 106 solo cards + ALL 30 named wands
    record(
      "A",
      "catalog-inventory-counts",
      ALL_PRESETS.length === 442 && CARD_NAMES.length === 106 && WANDS.length === 30,
      `presets=${ALL_PRESETS.length}/442, cards=${CARD_NAMES.length}/106, wands=${WANDS.length}/30`,
    );

    const presetFailures: string[] = [];
    const legacyHits: string[] = [];
    for (const entry of ALL_PRESETS) {
      const doc = entry.graph();
      presetDocs.set(entry.id, doc);

      // Schema validation
      if (!validateGraphDoc(doc)) {
        presetFailures.push(`${entry.id} [schema]: ${formatAjvErrors(validateGraphDoc.errors)}`);
        continue;
      }

      // Legacy concept check
      for (const c of collectGraphConcepts(doc)) {
        if (LEGACY_CONCEPTS.has(c)) {
          legacyHits.push(`${entry.id}:${c}`);
        }
      }

      // Strict declared lexicon compilation + native adapter.validateGraph() pre-flight
      const declaredLex = registry.forGraph(doc);
      const world = primaryWorldForPreset(entry, doc);
      const runtimeLex = runtimeLexiconForWorld(registry, world);
      try {
        let rtG: Graph;
        if (runtimeLex.id === declaredLex.id) {
          rtG = compileGraphDoc(declaredLex.lexicon, doc);
        } else {
          const strictG = compileGraphDoc(declaredLex.lexicon, doc);
          strictG.release();
          rtG = compileGraphDoc(runtimeLex.lexicon, doc);
        }
        let transferred = false;
        try {
          const vErr = adapterForWorld(world).validateGraph(rtG);
          if (vErr !== null) {
            presetFailures.push(
              `${entry.id} [validateGraph@${world}]: code=${vErr.code} (m=${vErr.measureId}, c=${vErr.conceptId})`,
            );
            continue;
          }
          runtimeGraphs.set(entry.id, rtG);
          transferred = true;
        } finally {
          if (!transferred) {
            rtG.release();
          }
        }
      } catch (err) {
        presetFailures.push(
          `${entry.id} [${declaredLex.id}]: ${err instanceof Error ? err.message : String(err)}`,
        );
      }
    }
    record(
      "A",
      "all-442-presets-schema-compile",
      presetFailures.length === 0,
      presetFailures.length === 0
        ? `all ${ALL_PRESETS.length}/${ALL_PRESETS.length} presets passed Ajv2020 + strict doc.lexicon + runtime compile + adapter.validateGraph()`
        : `${presetFailures.length} failed: ${presetFailures.slice(0, 4).join(" | ")}`,
    );

    // A5b: Strict specialized adapter zero-global-fallback cross-domain isolation
    {
      const strictCodes = new Set<ValidationErrorCode>([
        ValidationErrorCode.UNHANDLED_IN_MEASURE,
        ValidationErrorCode.UNHANDLED_OUT_CONCEPT,
        ValidationErrorCode.UNHANDLED_OUT_NONE,
      ]);
      const gPhys = runtimeGraphs.get("fixture:firebolt");
      const gSoc = runtimeGraphs.get("fixture:social-rumor-debate");
      const gOcc = runtimeGraphs.get("fixture:occult-bloodline-ward");

      if (!gPhys || !gSoc || !gOcc) {
        const missing: string[] = [];
        if (!gPhys) missing.push("fixture:firebolt");
        if (!gSoc) missing.push("fixture:social-rumor-debate");
        if (!gOcc) missing.push("fixture:occult-bloodline-ward");
        record(
          "A",
          "specialized-adapter-strict-isolation",
          false,
          `missing compiled fixture(s) for cross-domain isolation: ${missing.join(", ")}`,
        );
      } else {
        const isoChecks: ReadonlyArray<{
          label: string;
          adapter: GraphValidatorAdapter;
          graph: Graph;
          expectNull: boolean;
        }> = [
          { label: "phys@spatial", adapter: sharedSpatialAdapter, graph: gPhys, expectNull: true },
          { label: "soc@social", adapter: sharedSocialAdapter, graph: gSoc, expectNull: true },
          { label: "occ@occult", adapter: sharedOccultAdapter, graph: gOcc, expectNull: true },
          { label: "soc@spatial", adapter: sharedSpatialAdapter, graph: gSoc, expectNull: false },
          { label: "occ@spatial", adapter: sharedSpatialAdapter, graph: gOcc, expectNull: false },
          { label: "phys@social", adapter: sharedSocialAdapter, graph: gPhys, expectNull: false },
          { label: "occ@social", adapter: sharedSocialAdapter, graph: gOcc, expectNull: false },
          { label: "phys@occult", adapter: sharedOccultAdapter, graph: gPhys, expectNull: false },
          { label: "soc@occult", adapter: sharedOccultAdapter, graph: gSoc, expectNull: false },
        ];

        const isoFailures: string[] = [];
        for (const ic of isoChecks) {
          const res = ic.adapter.validateGraph(ic.graph);
          if (ic.expectNull) {
            if (res !== null) isoFailures.push(`${ic.label} expected null, got code=${res.code}`);
          } else {
            if (res === null || !strictCodes.has(res.code)) {
              isoFailures.push(`${ic.label} expected strict UNHANDLED_* error, got ${res ? res.code : "null"}`);
            }
          }
        }
        record(
          "A",
          "specialized-adapter-strict-isolation",
          isoFailures.length === 0,
          isoFailures.length === 0
            ? "3/3 domain adapters accepted native graphs and rejected all 6 cross-domain graphs via validateGraph() (0 global fallbacks)"
            : isoFailures.join(" | "),
        );
      }
    }

    // All 106 solo cards + 30 named wands
    const cardWandFailures: string[] = [];
    for (const cardName of CARD_NAMES) {
      const compiled = compileWand([cardName], { id: `audit-solo:${cardName}` });
      if (compiled.dropped.length > 0) {
        cardWandFailures.push(`card:${cardName} dropped=[${compiled.dropped.join(",")}]`);
        continue;
      }
      if (!validateGraphDoc(compiled.graph)) {
        cardWandFailures.push(
          `card:${cardName} [schema]: ${formatAjvErrors(validateGraphDoc.errors)}`,
        );
        continue;
      }
      for (const c of collectGraphConcepts(compiled.graph)) {
        if (LEGACY_CONCEPTS.has(c)) legacyHits.push(`card:${cardName}:${c}`);
      }
      try {
        const g = compileGraphDoc(registry.alchemy.lexicon, compiled.graph);
        try {
          const vErr = sharedSpatialAdapter.validateGraph(g);
          if (vErr !== null) {
            cardWandFailures.push(`card:${cardName} [validateGraph]: code=${vErr.code}`);
          }
        } finally {
          g.release();
        }
      } catch (err) {
        cardWandFailures.push(
          `card:${cardName} [compile]: ${err instanceof Error ? err.message : String(err)}`,
        );
      }
    }
    for (const w of WANDS) {
      const compiled = compileWand(w.cards, {
        id: `audit-wand:${w.id}`,
        ...(w.spellsPerCast !== undefined ? { spellsPerCast: w.spellsPerCast } : {}),
      });
      if (compiled.dropped.length > 0) {
        cardWandFailures.push(`wand:${w.id} dropped=[${compiled.dropped.join(",")}]`);
        continue;
      }
      if (!validateGraphDoc(compiled.graph)) {
        cardWandFailures.push(
          `wand:${w.id} [schema]: ${formatAjvErrors(validateGraphDoc.errors)}`,
        );
        continue;
      }
      for (const c of collectGraphConcepts(compiled.graph)) {
        if (LEGACY_CONCEPTS.has(c)) legacyHits.push(`wand:${w.id}:${c}`);
      }
      try {
        const g = compileGraphDoc(registry.alchemy.lexicon, compiled.graph);
        try {
          const vErr = sharedSpatialAdapter.validateGraph(g);
          if (vErr !== null) {
            cardWandFailures.push(`wand:${w.id} [validateGraph]: code=${vErr.code}`);
          }
        } finally {
          g.release();
        }
      } catch (err) {
        cardWandFailures.push(
          `wand:${w.id} [compile]: ${err instanceof Error ? err.message : String(err)}`,
        );
      }
    }
    record(
      "A",
      "all-106-cards-30-wands-compile",
      cardWandFailures.length === 0,
      cardWandFailures.length === 0
        ? `all ${CARD_NAMES.length} solo cards + ${WANDS.length} named wands passed Ajv2020 + native compilation`
        : `${cardWandFailures.length} failed: ${cardWandFailures.slice(0, 4).join(" | ")}`,
    );

    record(
      "A",
      "zero-legacy-concepts",
      legacyHits.length === 0,
      legacyHits.length === 0
        ? "0 legacy concepts (emit/modulate/sensor/periodic/delay/contact/thread) across all 442 presets, 106 cards, 30 wands"
        : `${legacyHits.length} legacy hits: ${legacyHits.slice(0, 5).join(", ")}`,
    );

    // A7: Lossless native lexicon.dumpJson() & graph.dumpJson() round-trips
    const roundTripFailures: string[] = [];
    for (const id of LEXICON_IDS) {
      const comp = registry.byId[id];
      const dumped = comp.lexicon.dumpJson();
      const parsed = JSON.parse(dumped) as object;
      if (!validateLexiconDoc(parsed)) {
        roundTripFailures.push(`lexDump(${id}) schema: ${formatAjvErrors(validateLexiconDoc.errors)}`);
        continue;
      }
      const lb = new LexiconBuilder(ctx);
      try {
        lb.loadJson(dumped);
        const rebuilt = lb.build();
        try {
          if (
            rebuilt.getMeasureCount() !== comp.lexicon.getMeasureCount() ||
            rebuilt.getConceptCount() !== comp.lexicon.getConceptCount() ||
            rebuilt.getConversionCount() !== comp.lexicon.getConversionCount()
          ) {
            roundTripFailures.push(`lexDump(${id}) count mismatch after reload`);
          }
        } finally {
          rebuilt.release();
        }
      } finally {
        lb.release();
      }
    }

    // Nested subgraphs round-trip
    for (const nestedId of ["fixture:nested-subgraphs", "composed:dual-mode-fire-lance"]) {
      const doc = presetDocs.get(nestedId);
      if (!doc) {
        roundTripFailures.push(`missing preset ${nestedId}`);
        continue;
      }
      const lex = registry.forGraph(doc).lexicon;
      const g1 = compileGraphDoc(lex, doc);
      try {
        const dumped = g1.dumpJson();
        const parsed = JSON.parse(dumped) as object;
        if (!validateGraphDoc(parsed)) {
          roundTripFailures.push(`graphDump(${nestedId}) schema: ${formatAjvErrors(validateGraphDoc.errors)}`);
        } else {
          const gb = new GraphBuilder(lex);
          try {
            gb.loadJson(dumped);
            const g2 = gb.build();
            try {
              if (
                g2.getNodeCount() !== g1.getNodeCount() ||
                g2.getChannelCount() !== g1.getChannelCount() ||
                g2.getEntryCount() !== g1.getEntryCount()
              ) {
                roundTripFailures.push(`graphDump(${nestedId}) structural mismatch after reload`);
              }
            } finally {
              g2.release();
            }
          } finally {
            gb.release();
          }
        }
      } finally {
        g1.release();
      }
    }

    // 0-entry reusable subgraph + exact binary64 dyadic weights round-trip
    {
      const [wA, wB, wC] = dyadicWeights([1, 2, 4], 1);
      const exactWeightA = wA!;
      const exactWeightB = wB!;
      const exactWeightC = wC!;
      const zeroEntrySub = makeSubgraph(
        [makeConceptNode("burst", "manifest", undefined, "heat")],
        undefined,
        { id: "zero_entry_burst" },
      );
      const rtDoc = composedGraph(
        PHYSICAL_LEXICON_ID,
        { zero_entry_burst: zeroEntrySub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("spark", "manifest", undefined, "electric"),
        ],
        [
          { graph: "zero_entry_burst", name: "p1" },
          { graph: "zero_entry_burst", name: "p2" },
        ],
        [
          makeChannel("in", instEnd("p1", "burst"), { weight: exactWeightA }),
          makeChannel("in", instEnd("p2", "burst"), { weight: exactWeightB }),
          makeChannel("in", "spark", { weight: exactWeightC }),
        ],
        "audit:zero-entry-dyadic-roundtrip",
      );
      if (!validateGraphDoc(rtDoc)) {
        roundTripFailures.push(`zero-entry-dyadic schema: ${formatAjvErrors(validateGraphDoc.errors)}`);
      } else {
        const g1 = compileGraphDoc(registry.physical.lexicon, rtDoc);
        try {
          const dumped = g1.dumpJson();
          const parsed = JSON.parse(dumped) as object;
          if (!validateGraphDoc(parsed)) {
            roundTripFailures.push(`zero-entry-dyadic dump schema: ${formatAjvErrors(validateGraphDoc.errors)}`);
          }
          const gb = new GraphBuilder(registry.physical.lexicon);
          try {
            gb.loadJson(dumped);
            const g2 = gb.build();
            try {
              if (
                g2.getNodeCount() !== g1.getNodeCount() ||
                g2.getChannelCount() !== g1.getChannelCount() ||
                g2.getEntryCount() !== 1
              ) {
                roundTripFailures.push("zero-entry-dyadic structural mismatch after reload");
              } else {
                const chCount = g1.getChannelCount();
                for (let i = 0; i < chCount; i++) {
                  const c1 = g1.getChannelAt(i);
                  const c2 = g2.getChannelAt(i);
                  if (!Object.is(c1.weight, c2.weight)) {
                    roundTripFailures.push(
                      `binary64 weight drift on ch#${i}: ${c1.weight} !== ${c2.weight}`,
                    );
                  }
                }
              }
            } finally {
              g2.release();
            }
          } finally {
            gb.release();
          }
        } finally {
          g1.release();
        }
      }
    }

    record(
      "A",
      "lossless-native-json-roundtrips",
      roundTripFailures.length === 0,
      roundTripFailures.length === 0
        ? "all 5 lexicons + nested subgraphs + 0-entry reusable subgraph + exact binary64 dyadic weights round-tripped bit-for-bit"
        : roundTripFailures.join(" | "),
    );

    /* ===================================================================== */
    /* TIER B -- Exhaustive Live Multi-Domain Execution of ALL 442 Presets   */
    /* ===================================================================== */
    console.log("\n--- [Tier B] Exhaustive Live Execution of ALL 442 Presets ---");

    const baselines = new BaselineCache(ctx, registry, sharedAdapters);
    const tierBRuns: RunSummary[] = [];
    const tierBDiagErrors: string[] = [];
    const tierBImbalanceErrors: string[] = [];
    const tierBZeroInflowErrors: string[] = [];
    const tierBZeroAbsPresets: RunSummary[] = [];
    const tierBByWorld = new Map<WorldName, number>();

    for (const entry of ALL_PRESETS) {
      const doc = presetDocs.get(entry.id);
      const graph = runtimeGraphs.get(entry.id);
      if (!doc || !graph) continue;

      const world = primaryWorldForPreset(entry, doc);
      tierBByWorld.set(world, (tierBByWorld.get(world) ?? 0) + 1);

      const summary = executeGraphInScene({
        presetId: entry.id,
        doc,
        graph,
        world,
        budget: entry.budget ?? 100,
        ...(entry.preset !== undefined ? { castPreset: entry.preset } : {}),
        maxTicks: MAX_TICKS_B,
        stage: true,
        ctx,
        registry,
        sharedAdapters,
        baselines,
      });
      tierBRuns.push(summary);

      if (summary.diagnostics > 0) {
        tierBDiagErrors.push(`${entry.id}@${world}: diagnostics=${summary.diagnostics}`);
      }
      const tol = Math.max(1e-9, CONSERVATION_REL_TOL * Math.max(1, summary.inflow));
      if (summary.maxImbalance > tol) {
        tierBImbalanceErrors.push(
          `${entry.id}@${world}: maxImbalance=${summary.maxImbalance.toExponential(2)} > tol=${tol.toExponential(2)}`,
        );
      }
      const outTotal =
        summary.absorbed + summary.unhandled + summary.held + summary.cancelled;
      if (outTotal > summary.inflow + tol) {
        tierBImbalanceErrors.push(
          `${entry.id}@${world}: output(${fmtNum(outTotal, 6)}) > inflow(${fmtNum(summary.inflow, 6)})`,
        );
      }
      if (summary.inflow <= 1e-9) {
        tierBZeroInflowErrors.push(`${entry.id}@${world}: inflow=${summary.inflow}`);
      }
      if (summary.activeRuns === 0 && summary.absorbed <= ZERO_ABSORPTION_EPS) {
        tierBZeroAbsPresets.push(summary);
      }
    }

    const unexpectedZeroAbs = tierBZeroAbsPresets.filter(
      (r) => !Object.prototype.hasOwnProperty.call(EXPECTED_ZERO_ABSORPTION_PRESETS, r.presetId),
    );
    const allowlistedZeroAbs = tierBZeroAbsPresets.filter((r) =>
      Object.prototype.hasOwnProperty.call(EXPECTED_ZERO_ABSORPTION_PRESETS, r.presetId),
    );

    const worldBreakdownB = [...tierBByWorld.entries()]
      .map(([w, n]) => `${w}=${n}`)
      .join(", ");

    record(
      "B",
      "all-442-zero-diagnostics",
      tierBDiagErrors.length === 0 && tierBRuns.length === ALL_PRESETS.length,
      tierBDiagErrors.length === 0
        ? `0 diagnostics across all ${tierBRuns.length} primary-world runs (${worldBreakdownB})`
        : `${tierBDiagErrors.length} runs had diagnostics: ${tierBDiagErrors.slice(0, 5).join(" | ")}`,
    );
    record(
      "B",
      "all-442-conservation",
      tierBImbalanceErrors.length === 0 && tierBZeroInflowErrors.length === 0,
      tierBImbalanceErrors.length === 0 && tierBZeroInflowErrors.length === 0
        ? `exact conservation (<= 1e-6 * inflow) and positive inflow across all ${tierBRuns.length} runs`
        : [...tierBImbalanceErrors, ...tierBZeroInflowErrors].slice(0, 5).join(" | "),
    );
    record(
      "B",
      "all-442-causal-activity",
      unexpectedZeroAbs.length === 0,
      unexpectedZeroAbs.length === 0
        ? `all ${tierBRuns.length} presets active or cleanly allowlisted (${allowlistedZeroAbs.length} allowlisted honest non-absorption presets)`
        : `${unexpectedZeroAbs.length} unexpected finished-zero-absorption preset(s): ${unexpectedZeroAbs
            .map((r) => `${r.presetId}@${r.world}`)
            .join(", ")}`,
    );

    /* ===================================================================== */
    /* TIER C -- Cross-World Matrix Execution                                */
    /* ===================================================================== */
    console.log("\n--- [Tier C] Cross-World Matrix Execution (8 Worlds) ---");

    const selectedWands: PresetEntry[] = [];
    for (const id of SELECTED_TIER_C_WAND_IDS) {
      const found = PRESET_BY_ID.get(id);
      if (found) selectedWands.push(found);
    }
    if (selectedWands.length < 10) {
      for (const w of WAND_PRESETS) {
        if (selectedWands.length >= 10) break;
        if (!selectedWands.includes(w)) selectedWands.push(w);
      }
    }

    const curatedSpatialPresets: PresetEntry[] = [
      ...GALLERY_PRESETS,
      ...COMPOSED_PRESETS,
      ...GOD_WAND_PRESETS,
      ...selectedWands,
    ];

    let tierCRuns = 0;
    const tierCDiagErrors: string[] = [];
    const tierCImbErrors: string[] = [];
    const tierCWorldCounts = new Map<WorldName, number>();

    const runTierCEntry = (entry: PresetEntry, world: WorldName): void => {
      const doc = presetDocs.get(entry.id);
      const graph = runtimeGraphs.get(entry.id);
      if (!doc || !graph) return;
      const summary = executeGraphInScene({
        presetId: entry.id,
        doc,
        graph,
        world,
        budget: entry.budget ?? 100,
        ...(entry.preset !== undefined ? { castPreset: entry.preset } : {}),
        maxTicks: MAX_TICKS_C,
        stage: true,
        ctx,
        registry,
        sharedAdapters,
      });
      tierCRuns++;
      tierCWorldCounts.set(world, (tierCWorldCounts.get(world) ?? 0) + 1);
      if (summary.diagnostics > 0) {
        tierCDiagErrors.push(`${entry.id}@${world}: diag=${summary.diagnostics}`);
      }
      const tol = Math.max(1e-9, CONSERVATION_REL_TOL * Math.max(1, summary.inflow));
      if (summary.maxImbalance > tol) {
        tierCImbErrors.push(
          `${entry.id}@${world}: imb=${summary.maxImbalance.toExponential(2)}`,
        );
      }
    };

    for (const world of SPATIAL_WORLDS) {
      for (const entry of curatedSpatialPresets) {
        runTierCEntry(entry, world);
      }
    }
    for (const entry of SOCIAL_PRESETS) {
      runTierCEntry(entry, "social");
    }
    for (const entry of OCCULT_PRESETS) {
      runTierCEntry(entry, "occult");
    }

    const expectedTierCRuns =
      curatedSpatialPresets.length * SPATIAL_WORLDS.length +
      SOCIAL_PRESETS.length +
      OCCULT_PRESETS.length;
    const worldBreakdownC = [...tierCWorldCounts.entries()]
      .map(([w, n]) => `${w}=${n}`)
      .join(", ");

    record(
      "C",
      "cross-world-matrix-zero-diagnostics",
      tierCDiagErrors.length === 0 && tierCRuns === expectedTierCRuns,
      tierCDiagErrors.length === 0
        ? `0 diagnostics across all ${tierCRuns}/${expectedTierCRuns} matrix runs (${worldBreakdownC})`
        : `${tierCDiagErrors.length} failed: ${tierCDiagErrors.slice(0, 5).join(" | ")}`,
    );
    record(
      "C",
      "cross-world-matrix-conservation",
      tierCImbErrors.length === 0,
      tierCImbErrors.length === 0
        ? `exact conservation across all ${tierCRuns} cross-world runs (incl. rapier3d WASM disposal)`
        : `${tierCImbErrors.length} failed: ${tierCImbErrors.slice(0, 5).join(" | ")}`,
    );

    /* ===================================================================== */
    /* TIER D -- Deep First-Principles Behavioral Invariant & Contrast Suite */
    /* ===================================================================== */
    console.log("\n--- [Tier D] Deep First-Principles Behavioral Invariant & Contrast Suite ---");

    // -----------------------------------------------------------------------
    // D1: FlowKind.PULSE vs FlowKind.CONTINUOUS duality on projectile
    // -----------------------------------------------------------------------
    {
      const pulseDoc = directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "mana"),
          makeLifNode("lif", "mana", 25, 0),
          makeConceptNode(
            "proj",
            "projectile",
            { speed: 24, gravity: 0, bounce: 0, pierce: 0, homing: 0, radius: 0.2 },
            "mana",
          ),
          makeConceptNode("hit", "manifest", undefined, "damage"),
        ],
        [
          makeChannel("in", "lif", { weight: 1 }),
          makeChannel("lif", "proj", { weight: 1 }),
          makeChannel("proj", "hit", { exit: "match", weight: 1 }),
        ],
      );
      const beamDoc = directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "mana"),
          makeConceptNode(
            "proj",
            "projectile",
            { speed: 30, gravity: 0, bounce: 0, pierce: 0, homing: 0, radius: 0.2 },
            "mana",
          ),
          makeConceptNode("hit", "manifest", undefined, "heat"),
        ],
        [
          makeChannel("in", "proj", { weight: 1 }),
          makeChannel("proj", "hit", { exit: "match", weight: 1 }),
        ],
      );

      const gPulse = compileGraphDoc(registry.alchemy.lexicon, pulseDoc);
      const gBeam = compileGraphDoc(registry.alchemy.lexicon, beamDoc);
      try {
        // Run PULSE (aimed directly along caster-to-goblin line)
        const scPulse = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        let pulseCarriersMax = 0;
        let pulseBeamsMax = 0;
        let pulseDmg = 0;
        let pulseDiag = 0;
        try {
          const w = scPulse.world as RpgWorld;
          const caster = w.caster!;
          const aimLoc = makeSpatialLocusData([caster.x + 0.5, caster.y, 0], [1, 0, 0], [0, 0, 1], {
            sourceId: String(caster.id),
          });
          const hpBefore = w.goblins.reduce((s, g) => s + g.hp, 0);
          scPulse.cast(gPulse, 60, { locus: aimLoc, streamTicks: 1 });
          for (let i = 0; i < 45; i++) {
            scPulse.step(DT);
            const v = scPulse.getView();
            pulseCarriersMax = Math.max(pulseCarriersMax, v.carriers.length);
            pulseBeamsMax = Math.max(pulseBeamsMax, (v.beams ?? []).length);
            if (scPulse.activeRunCount() === 0 && i >= 3) break;
          }
          const hpAfter = w.goblins.reduce((s, g) => s + g.hp, 0);
          pulseDmg = hpBefore - hpAfter;
          pulseDiag = scPulse.getLedger().diagnostics;
        } finally {
          scPulse.dispose();
        }

        // Run CONTINUOUS (aimed along identical caster-to-goblin line)
        const scBeam = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        let beamBeamsMax = 0;
        let beamCarriersMax = 0;
        let beamAbsHeat = 0;
        let beamDiag = 0;
        try {
          const w = scBeam.world as RpgWorld;
          const caster = w.caster!;
          const aimLoc = makeSpatialLocusData([caster.x + 0.5, caster.y, 0], [1, 0, 0], [0, 0, 1], {
            sourceId: String(caster.id),
          });
          scBeam.cast(gBeam, 80, { locus: aimLoc, streamTicks: 16 });
          for (let i = 0; i < 30; i++) {
            scBeam.step(DT);
            const v = scBeam.getView();
            beamBeamsMax = Math.max(beamBeamsMax, (v.beams ?? []).length);
            beamCarriersMax = Math.max(beamCarriersMax, v.carriers.length);
            if (scBeam.activeRunCount() === 0 && i >= 3) break;
          }
          const l = scBeam.getLedger();
          beamAbsHeat = l.absorbed.heat ?? 0;
          beamDiag = l.diagnostics;
        } finally {
          scBeam.dispose();
        }

        const ok =
          pulseCarriersMax > 0 &&
          pulseBeamsMax === 0 &&
          pulseDmg > 0 &&
          beamBeamsMax > 0 &&
          beamCarriersMax === 0 &&
          beamAbsHeat > 0 &&
          pulseDiag === 0 &&
          beamDiag === 0;
        record(
          "D",
          "D1-pulse-vs-continuous-duality",
          ok,
          `PULSE(carriers=${pulseCarriersMax}, beams=${pulseBeamsMax}, goblinDmg=${fmtNum(pulseDmg, 1)}, diag=${pulseDiag}) vs CONTINUOUS(beams=${beamBeamsMax}, carriers=${beamCarriersMax}, absHeat=${fmtNum(beamAbsHeat, 1)}, diag=${beamDiag})`,
        );
      } finally {
        gPulse.release();
        gBeam.release();
      }
    }

    // -----------------------------------------------------------------------
    // D2: Honest Non-Absorption Proof across rpg, kinematic3d, rapier3d, social, occult
    // -----------------------------------------------------------------------
    {
      const subChecks: string[] = [];
      let allOk = true;

      // D2a: Full-HP heal in rpg returns 100% unabsorbed, while injured caster absorbs > 0
      const healDoc = directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "cohesion"),
          makeConceptNode("self", "bind_caster", undefined, "cohesion"),
          makeConceptNode("heal", "manifest", undefined, "cohesion"),
        ],
        [
          makeChannel("in", "self", { weight: 1 }),
          makeChannel("self", "heal", { exit: "flow", weight: 1 }),
        ],
      );
      const gHeal = compileGraphDoc(registry.alchemy.lexicon, healDoc);
      try {
        const scFull = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          scFull.cast(gHeal, 50);
          for (let i = 0; i < 15 && scFull.activeRunCount() > 0; i++) scFull.step(DT);
          const l = scFull.getLedger();
          const abs = sumRecord(l.absorbed);
          const unh = sumRecord(l.unhandled);
          const okFull = abs <= 1e-9 && unh >= 49.999 && l.diagnostics === 0 && l.maxImbalance <= 1e-9;
          if (!okFull) allOk = false;
          subChecks.push(`rpgFullHeal(abs=${fmtNum(abs, 4)}, unh=${fmtNum(unh, 2)})`);
        } finally {
          scFull.dispose();
        }

        const scInjured = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = scInjured.world as RpgWorld;
          const caster = w.caster!;
          caster.hp = caster.maxHp - 40;
          const hpBefore = caster.hp;
          scInjured.cast(gHeal, 50);
          for (let i = 0; i < 15 && scInjured.activeRunCount() > 0; i++) scInjured.step(DT);
          const l = scInjured.getLedger();
          const abs = sumRecord(l.absorbed);
          const okInj = abs >= 39.9 && abs <= 40.1 && caster.hp > hpBefore + 39 && l.diagnostics === 0;
          if (!okInj) allOk = false;
          subChecks.push(`rpgInjuredHeal(abs=${fmtNum(abs, 2)}, healed=${fmtNum(caster.hp - hpBefore, 2)})`);
        } finally {
          scInjured.dispose();
        }
      } finally {
        gHeal.release();
      }

      // D2b: Unsupported wood & blood in kinematic3d and rapier3d absorb 0 and cause 0 fake velocity
      for (const mat of ["wood", "blood"] as const) {
        const unsupDoc = directGraph(
          ALCHEMY_LEXICON_ID,
          [
            makeEntryNode("in", mat),
            makeConceptNode("zone", "area_polygon", { sides: 0, radius: 18 }, mat),
            makeConceptNode("m", "manifest", undefined, mat),
          ],
          [
            makeChannel("in", "zone", { weight: 1 }),
            makeChannel("zone", "m", { exit: "flow", weight: 1 }),
          ],
        );
        const gUnsup = compileGraphDoc(registry.alchemy.lexicon, unsupDoc);
        try {
          for (const worldName of ["kinematic3d", "rapier3d"] as const) {
            const scBase = createScene(worldName, ctx, registry, { ...sharedAdapters, stage: false });
            const scTest = createScene(worldName, ctx, registry, { ...sharedAdapters, stage: false });
            try {
              const targetLoc = makeSpatialLocusData([12, 0, 0.5], [1, 0, 0], [0, 0, 1]);
              scTest.cast(gUnsup, 80, { locus: targetLoc });
              for (let i = 0; i < 15; i++) {
                scBase.step(DT);
                scTest.step(DT);
              }
              const l = scTest.getLedger();
              const abs = sumRecord(l.absorbed);
              const unh = sumRecord(l.unhandled);
              const keBase = scBase.metrics().kineticEnergy ?? 0;
              const keTest = scTest.metrics().kineticEnergy ?? 0;
              const keDiff = Math.abs(keTest - keBase);
              const okU = abs <= 1e-9 && unh >= 79.99 && keDiff <= 1e-6 && l.diagnostics === 0;
              if (!okU) allOk = false;
              subChecks.push(
                `${worldName}:${mat}(abs=${fmtNum(abs, 4)}, unh=${fmtNum(unh, 1)}, dKE=${keDiff.toExponential(1)})`,
              );
            } finally {
              scBase.dispose();
              scTest.dispose();
            }
          }
        } finally {
          gUnsup.release();
        }
      }

      // D2c: Over-saturation in social (actor rumor=95, express 100 -> abs <= 5, unh >= 95)
      {
        const socSatDoc = directGraph(
          SOCIAL_LEXICON_ID,
          [
            makeEntryNode("in", "rumor"),
            makeConceptNode("e", "express", { rate: 0 }, "rumor"),
          ],
          [makeChannel("in", "e", { weight: 1 })],
        );
        const gSocSat = compileGraphDoc(registry.social.lexicon, socSatDoc);
        const scSoc = createScene("social", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = scSoc.world as SocialWorld;
          const tavern = w.actor("tavern")!;
          tavern.rumor = 95;
          scSoc.cast(gSocSat, 100, { preset: "tavern" });
          for (let i = 0; i < 10 && scSoc.activeRunCount() > 0; i++) scSoc.step(DT);
          const l = scSoc.getLedger();
          const abs = sumRecord(l.absorbed);
          const unh = sumRecord(l.unhandled);
          const okSoc =
            abs <= 5.5 &&
            unh >= 94.5 &&
            tavern.rumor <= 100 + 1e-9 &&
            l.diagnostics === 0 &&
            l.maxImbalance <= 1e-9;
          if (!okSoc) allOk = false;
          subChecks.push(`socialSat(abs=${fmtNum(abs, 2)}, unh=${fmtNum(unh, 2)})`);
        } finally {
          scSoc.dispose();
          gSocSat.release();
        }
      }

      // D2d: Over-saturation in occult + purge on uncorrupted occult entity absorbs 0
      {
        const occSatDoc = directGraph(
          OCCULT_LEXICON_ID,
          [
            makeEntryNode("in", "spirit"),
            makeConceptNode("c", "channel", { rate: 0 }, "spirit"),
          ],
          [makeChannel("in", "c", { weight: 1 })],
        );
        const occPurgeDoc = directGraph(
          OCCULT_LEXICON_ID,
          [
            makeEntryNode("in", "faith"),
            makeConceptNode("p", "purge", { strength: 20 }, "faith"),
          ],
          [makeChannel("in", "p", { weight: 1 })],
        );
        const gOccSat = compileGraphDoc(registry.occult.lexicon, occSatDoc);
        const gOccPurge = compileGraphDoc(registry.occult.lexicon, occPurgeDoc);
        try {
          const scOcc1 = createScene("occult", ctx, registry, { ...sharedAdapters, stage: false });
          try {
            const w = scOcc1.world as OccultWorld;
            const altar = w.entity("altar")!;
            altar.spirit = 96;
            scOcc1.cast(gOccSat, 100, { preset: "altar" });
            for (let i = 0; i < 10 && scOcc1.activeRunCount() > 0; i++) scOcc1.step(DT);
            const l = scOcc1.getLedger();
            const abs = sumRecord(l.absorbed);
            const unh = sumRecord(l.unhandled);
            const okOccSat =
              abs <= 4.5 &&
              unh >= 95.5 &&
              altar.spirit <= 100 + 1e-9 &&
              l.diagnostics === 0 &&
              l.maxImbalance <= 1e-9;
            if (!okOccSat) allOk = false;
            subChecks.push(`occultSat(abs=${fmtNum(abs, 2)}, unh=${fmtNum(unh, 2)})`);
          } finally {
            scOcc1.dispose();
          }

          const scOcc2 = createScene("occult", ctx, registry, { ...sharedAdapters, stage: false });
          try {
            const w = scOcc2.world as OccultWorld;
            const altar = w.entity("altar")!;
            altar.corruption = 0;
            altar.hex = 0;
            altar.dread = 0;
            scOcc2.cast(gOccPurge, 60, { preset: "altar" });
            for (let i = 0; i < 10 && scOcc2.activeRunCount() > 0; i++) scOcc2.step(DT);
            const l = scOcc2.getLedger();
            const abs = sumRecord(l.absorbed);
            const unh = sumRecord(l.unhandled);
            const okCleanPurge =
              abs <= 1e-9 && unh >= 59.999 && l.diagnostics === 0 && l.maxImbalance <= 1e-9;
            if (!okCleanPurge) allOk = false;
            subChecks.push(`occultCleanPurge(abs=${fmtNum(abs, 4)}, unh=${fmtNum(unh, 2)})`);
          } finally {
            scOcc2.dispose();
          }
        } finally {
          gOccSat.release();
          gOccPurge.release();
        }
      }

      record("D", "D2-honest-non-absorption", allOk, subChecks.join("; "));
    }

    // -----------------------------------------------------------------------
    // D3: Genuine barrier interception, BY_WORLD shatter -> REST, & Cancel refund
    // -----------------------------------------------------------------------
    {
      const barrierDoc = directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("self", "bind_caster", undefined, "mana"),
          makeConceptNode("dome", "area_polygon", { sides: 0, radius: 2.5 }, "mana"),
          makeConceptNode("shield", "barrier", { strength: 35, upkeep: 4 }, "mana"),
          makeConceptNode("blast", "area_polygon", { sides: 0, radius: 5.5 }, "heat"),
          makeConceptNode("recoil", "manifest", undefined, "heat"),
        ],
        [
          makeChannel("in", "self", { weight: 1 }),
          makeChannel("self", "dome", { exit: "flow", weight: 1 }),
          makeChannel("dome", "shield", { exit: "flow", weight: 1 }),
          makeChannel("shield", "blast", { exit: "rest", weight: 1 }),
          makeChannel("blast", "recoil", { exit: "flow", weight: 1 }),
        ],
      );
      const holdDoc = directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("wait", "hold", { duration: 4.0 }, "mana"),
          makeConceptNode("fin", "manifest", undefined, "heat"),
        ],
        [
          makeChannel("in", "wait", { weight: 1 }),
          makeChannel("wait", "fin", { exit: "rest", weight: 1 }),
        ],
      );

      const gBar = compileGraphDoc(registry.alchemy.lexicon, barrierDoc);
      const gHold = compileGraphDoc(registry.alchemy.lexicon, holdDoc);
      try {
        // Part 1: Interception & shatter BY_WORLD -> REST shockwave
        const scBar = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        let okShatter = false;
        let detailShatter = "";
        try {
          const w = scBar.world as RpgWorld;
          const caster = w.caster!;
          const nearbyGoblin = w.addEntity(
            "goblin",
            caster.x + 2.2,
            caster.y,
            200,
            { x: caster.x, y: caster.y },
            { team: "enemy" },
          );
          scBar.cast(gBar, 200);
          for (let i = 0; i < 4; i++) scBar.step(DT);
          const barCountBefore = w.barriers.size;

          // Strike caster for 20 (< barrier strength 35): caster HP MUST stay intact!
          w.damageCaster(20);
          const hpAfterIntercept = caster.hp;

          // Strike caster for 30 more to shatter the remaining barrier HP
          w.damageCaster(30);
          for (let i = 0; i < 12; i++) scBar.step(DT);

          const l = scBar.getLedger();
          const heatAbs = l.absorbed.heat ?? 0;
          okShatter =
            barCountBefore > 0 &&
            hpAfterIntercept === caster.maxHp &&
            w.barriersBrokenCount > 0 &&
            w.barriers.size === 0 &&
            (heatAbs > 0 || nearbyGoblin.burning > 0 || nearbyGoblin.hp < 200) &&
            l.diagnostics === 0 &&
            l.maxImbalance <= 1e-6;
          detailShatter = `barsBefore=${barCountBefore}, hpAfter20=${hpAfterIntercept}/${caster.maxHp}, broken=${w.barriersBrokenCount}, recoilHeatAbs=${fmtNum(heatAbs, 1)}, goblinBurn=${fmtNum(nearbyGoblin.burning, 1)}`;
        } finally {
          scBar.dispose();
        }

        // Part 2: Cancel refund on reversible barrier AND hold
        const scCanBar = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        let okCanBar = false;
        let detailCanBar = "";
        try {
          const w = scCanBar.world as RpgWorld;
          scCanBar.cast(gBar, 200);
          for (let i = 0; i < 5; i++) scCanBar.step(DT);
          const activeBefore = w.barriers.size;
          scCanBar.cancelAll();
          const l = scCanBar.getLedger();
          okCanBar =
            activeBefore > 0 &&
            w.barriers.size === 0 &&
            scCanBar.activeRunCount() === 0 &&
            l.cancelled > 150 &&
            l.maxImbalance <= 1e-9 &&
            l.diagnostics === 0;
          detailCanBar = `barCancel(before=${activeBefore}, after=${w.barriers.size}, cancelled=${fmtNum(l.cancelled, 2)}, imb=${l.maxImbalance.toExponential(1)})`;
        } finally {
          scCanBar.dispose();
        }

        const scCanHold = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        let okCanHold = false;
        let detailCanHold = "";
        try {
          scCanHold.cast(gHold, 100);
          for (let i = 0; i < 5; i++) scCanHold.step(DT);
          scCanHold.cancelAll();
          const l = scCanHold.getLedger();
          okCanHold =
            scCanHold.activeRunCount() === 0 &&
            l.cancelled >= 99.99 &&
            l.maxImbalance <= 1e-9 &&
            l.diagnostics === 0;
          detailCanHold = `holdCancel(cancelled=${fmtNum(l.cancelled, 2)}, imb=${l.maxImbalance.toExponential(1)})`;
        } finally {
          scCanHold.dispose();
        }

        record(
          "D",
          "D3-barrier-intercept-shatter-cancel",
          okShatter && okCanBar && okCanHold,
          `${detailShatter}; ${detailCanBar}; ${detailCanHold}`,
        );
      } finally {
        gBar.release();
        gHold.release();
      }
    }

    // -----------------------------------------------------------------------
    // D4: Genuine weaken damage amplification contrast
    // -----------------------------------------------------------------------
    {
      const dmgDoc = directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "damage"),
          makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.0 }, "damage"),
          makeConceptNode("hit", "manifest", undefined, "damage"),
        ],
        [
          makeChannel("in", "zone", { weight: 1 }),
          makeChannel("zone", "hit", { exit: "flow", weight: 1 }),
        ],
      );
      const weakenDoc = directGraph(
        ALCHEMY_LEXICON_ID,
        [
          makeEntryNode("in", "acid"),
          makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.5 }, "acid"),
          makeConceptNode("w", "weaken", { factor: 2.8, upkeep: 6 }, "acid"),
        ],
        [
          makeChannel("in", "zone", { weight: 1 }),
          makeChannel("zone", "w", { exit: "flow", weight: 1 }),
        ],
      );
      const gDmg = compileGraphDoc(registry.alchemy.lexicon, dmgDoc);
      const gWeaken = compileGraphDoc(registry.alchemy.lexicon, weakenDoc);
      try {
        const runContrast = (applyWeaken: boolean): { dmg: number; vuln: number; diag: number } => {
          const sc = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
          try {
            const w = sc.world as RpgWorld;
            w.entities.length = 0;
            w.addEntity("caster", 2, 6, 100, null, { team: "player" });
            const gob = w.addEntity("goblin", 8, 6, 300, null, { team: "enemy", armor: 0 });
            const locus = makeSpatialLocusData([8, 6, 0], [1, 0, 0], [0, 0, 1]);
            if (applyWeaken) {
              sc.cast(gWeaken, 100, { locus });
              for (let i = 0; i < 4; i++) sc.step(DT);
            }
            const vuln = gob.vulnerability;
            const hpBefore = gob.hp;
            sc.cast(gDmg, 50, { locus });
            for (let i = 0; i < 6; i++) sc.step(DT);
            return { dmg: hpBefore - gob.hp, vuln, diag: sc.getLedger().diagnostics };
          } finally {
            sc.dispose();
          }
        };

        const ctrl = runContrast(false);
        const weak = runContrast(true);
        const ok =
          weak.vuln > 1.2 &&
          weak.dmg > ctrl.dmg * 1.15 &&
          ctrl.diag === 0 &&
          weak.diag === 0;
        record(
          "D",
          "D4-weaken-damage-amplification",
          ok,
          `control(vuln=${fmtNum(ctrl.vuln, 2)}, dmg=${fmtNum(ctrl.dmg, 1)}) vs weakened(vuln=${fmtNum(weak.vuln, 2)}, dmg=${fmtNum(weak.dmg, 1)})`,
        );
      } finally {
        gDmg.release();
        gWeaken.release();
      }
    }

    // -----------------------------------------------------------------------
    // D5: Genuine Spatial Kinematics & Typed Binary Locus Shapes
    // -----------------------------------------------------------------------
    {
      const parts: string[] = [];
      let allOk = true;

      // D5a: teleport genuinely moves caster
      {
        const teleDoc = directGraph(
          PHYSICAL_LEXICON_ID,
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("tp", "teleport", { maxRange: 12 }, "mana"),
          ],
          [makeChannel("in", "tp", { weight: 1 })],
        );
        const gTele = compileGraphDoc(registry.alchemy.lexicon, teleDoc);
        const sc = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as RpgWorld;
          const caster = w.caster!;
          const x0 = caster.x;
          const targetLoc = makeSpatialLocusData([x0 + 5, caster.y, 0], [1, 0, 0], [0, 0, 1], {
            sourceId: String(caster.id),
          });
          sc.cast(gTele, 60, { locus: targetLoc });
          for (let i = 0; i < 8 && sc.activeRunCount() > 0; i++) sc.step(DT);
          const movedDist = Math.hypot(caster.x - x0, 0);
          const ok = movedDist >= 3.5 && sc.getLedger().diagnostics === 0;
          if (!ok) allOk = false;
          parts.push(`teleport(dx=${fmtNum(movedDist, 2)})`);
        } finally {
          sc.dispose();
          gTele.release();
        }
      }

      // D5b: swap genuinely swaps caster and target goblin positions
      {
        const swapDoc = directGraph(
          PHYSICAL_LEXICON_ID,
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("sw", "swap", { maxRange: 12 }, "mana"),
          ],
          [makeChannel("in", "sw", { weight: 1 })],
        );
        const gSwap = compileGraphDoc(registry.alchemy.lexicon, swapDoc);
        const sc = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as RpgWorld;
          const caster = w.caster!;
          const gob = w.goblins[0]!;
          const cx0 = caster.x;
          const gx0 = gob.x;
          const loc = makeSpatialLocusData([gob.x, gob.y, 0], [1, 0, 0], [0, 0, 1], {
            sourceId: String(caster.id),
            entityId: String(gob.id),
          });
          sc.cast(gSwap, 60, { locus: loc });
          for (let i = 0; i < 8 && sc.activeRunCount() > 0; i++) sc.step(DT);
          const ok =
            Math.abs(caster.x - gx0) < 0.8 &&
            Math.abs(gob.x - cx0) < 0.8 &&
            sc.getLedger().diagnostics === 0;
          if (!ok) allOk = false;
          parts.push(`swap(caster:${fmtNum(cx0, 1)}->${fmtNum(caster.x, 1)}, gob:${fmtNum(gx0, 1)}->${fmtNum(gob.x, 1)})`);
        } finally {
          sc.dispose();
          gSwap.release();
        }
      }

      // D5c: transmute(oil) converts water tiles to oil, and catalyze detonates oiled/gunpowder target
      {
        const transmuteOilDoc = directGraph(
          ALCHEMY_LEXICON_ID,
          [
            makeEntryNode("in", "oil"),
            makeConceptNode("z", "area_polygon", { sides: 0, radius: 3.0 }, "oil"),
            makeConceptNode("tr", "transmute", undefined, "oil"),
          ],
          [
            makeChannel("in", "z", { weight: 1 }),
            makeChannel("z", "tr", { exit: "flow", weight: 1 }),
          ],
        );
        const catalyzeDoc = directGraph(
          ALCHEMY_LEXICON_ID,
          [
            makeEntryNode("in", "heat"),
            makeConceptNode("z", "area_polygon", { sides: 0, radius: 3.5 }, "heat"),
            makeConceptNode("cat", "catalyze", { boost: 3.5 }, "heat"),
          ],
          [
            makeChannel("in", "z", { weight: 1 }),
            makeChannel("z", "cat", { exit: "flow", weight: 1 }),
          ],
        );
        const gTrans = compileGraphDoc(registry.alchemy.lexicon, transmuteOilDoc);
        const gCat = compileGraphDoc(registry.alchemy.lexicon, catalyzeDoc);
        const sc = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as RpgWorld;
          w.addPuddle(6, 6, 1.8);
          const loc = makeSpatialLocusData([6, 6, 0], [1, 0, 0], [0, 0, 1]);
          sc.cast(gTrans, 120, { locus: loc });
          for (let i = 0; i < 8 && sc.activeRunCount() > 0; i++) sc.step(DT);
          let oilTiles = 0;
          for (const s of w.surfaces.values()) {
            if (s.kind === "oil") oilTiles++;
          }
          // Add gunpowder & oiled goblin at (6, 6), then catalyze!
          w.addPowderKeg(6, 6);
          const victim = w.addEntity("goblin", 6.2, 6, 200, null, { team: "enemy" });
          victim.oiled = 80;
          victim.gunpowdered = 80;
          const reactBefore = w.reactionCount;
          sc.cast(gCat, 80, { locus: loc });
          for (let i = 0; i < 10; i++) sc.step(DT);
          const ok =
            oilTiles > 0 &&
            w.reactionCount > reactBefore &&
            (victim.hp < 200 || victim.burning > 0) &&
            sc.getLedger().diagnostics === 0;
          if (!ok) allOk = false;
          parts.push(
            `transmuteOil(tiles=${oilTiles}), catalyze(reactions=+${w.reactionCount - reactBefore}, victimHp=${fmtNum(victim.hp, 1)})`,
          );
        } finally {
          sc.dispose();
          gTrans.release();
          gCat.release();
        }
      }

      // D5d: Binary Locus SpatialShape round-trip & geometric restriction (polygon(5), cone, wall, ring)
      {
        const shapes: readonly SpatialShape[] = [
          { kind: "point" },
          { kind: "polygon", sides: 5, radius: 3.0 },
          { kind: "cone", angle: 1.0, range: 7.0 },
          { kind: "wall", width: 6.0, thickness: 1.2 },
          { kind: "ring", innerRadius: 2.5, outerRadius: 5.0 },
        ];
        let codecOk = true;
        for (const sh of shapes) {
          const orig = makeSpatialLocusData([4, 5, 0], [1, 0, 0], [0, 0, 1], { shape: sh });
          const dec = decodeLocus(encodeLocus(orig));
          if (!dec || dec.kind !== "spatial" || dec.shape?.kind !== sh.kind) {
            codecOk = false;
          }
        }
        if (!codecOk) allOk = false;

        const testShapeRestriction = (
          label: string,
          shaperConcept: "area_polygon" | "area_cone" | "area_wall" | "area_ring",
          shaperParams: Record<string, number>,
          insidePos: [number, number],
          outsidePos: [number, number],
        ): void => {
          const doc = directGraph(
            PHYSICAL_LEXICON_ID,
            [
              makeEntryNode("in", "damage"),
              makeConceptNode("sh", shaperConcept, shaperParams, "damage"),
              makeConceptNode("hit", "manifest", undefined, "damage"),
            ],
            [
              makeChannel("in", "sh", { weight: 1 }),
              makeChannel("sh", "hit", { exit: "flow", weight: 1 }),
            ],
          );
          const g = compileGraphDoc(registry.alchemy.lexicon, doc);
          const sc = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
          try {
            const w = sc.world as RpgWorld;
            w.entities.length = 0;
            w.addEntity("caster", 1, 1, 100, null, { team: "player" });
            const gIn = w.addEntity("goblin", insidePos[0], insidePos[1], 200, null, {
              team: "enemy",
              armor: 0,
            });
            const gOut = w.addEntity("goblin", outsidePos[0], outsidePos[1], 200, null, {
              team: "enemy",
              armor: 0,
            });
            const loc = makeSpatialLocusData([6, 6, 0], [1, 0, 0], [0, 0, 1]);
            sc.cast(g, 50, { locus: loc });
            for (let i = 0; i < 6 && sc.activeRunCount() > 0; i++) sc.step(DT);
            const ok = gIn.hp < 200 && gOut.hp === 200 && sc.getLedger().diagnostics === 0;
            if (!ok) allOk = false;
            parts.push(`${label}(inHp=${fmtNum(gIn.hp, 1)}, outHp=${fmtNum(gOut.hp, 1)})`);
          } finally {
            sc.dispose();
            g.release();
          }
        };

        testShapeRestriction("poly5", "area_polygon", { sides: 5, radius: 3.0 }, [7.5, 6], [11.5, 6]);
        testShapeRestriction("cone", "area_cone", { angle: 0.45, range: 6.0 }, [9.5, 6], [3.5, 6]);
        testShapeRestriction("wall", "area_wall", { width: 6.0, thickness: 1.2 }, [6, 8.2], [9.5, 6]);
        testShapeRestriction(
          "ring",
          "area_ring",
          { innerRadius: 2.2, outerRadius: 4.5 },
          [9.2, 6],
          [6.0, 6],
        );
      }

      record("D", "D5-spatial-kinematics-and-locus-shapes", allOk, parts.join("; "));
    }

    // -----------------------------------------------------------------------
    // D6: Genuine Alchemy & Sand Reactions + RPG Wet Electric Contrast
    // -----------------------------------------------------------------------
    {
      const parts: string[] = [];
      let allOk = true;

      // D6a: sand LAVA + WATER -> STONE + STEAM
      {
        const sc = createScene("sand", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as SandWorld;
          const stoneBefore = countSandMaterial(w, SAND_STONE);
          const lavaDoc = directGraph(
            ALCHEMY_LEXICON_ID,
            [
              makeEntryNode("in", "lava"),
              makeConceptNode("z", "area_polygon", { sides: 0, radius: 1.8 }, "lava"),
              makeConceptNode("m", "manifest", undefined, "lava"),
            ],
            [
              makeChannel("in", "z", { weight: 1 }),
              makeChannel("z", "m", { exit: "flow", weight: 1 }),
            ],
          );
          const gLava = compileGraphDoc(registry.alchemy.lexicon, lavaDoc);
          try {
            // Water pool is at cells x=40..49, y=4..6 -> world meters x=11.0, y=1.8
            const loc = makeSpatialLocusData([11.0, 2.2, 0], [0, -1, 0], [0, 0, 1]);
            sc.cast(gLava, 120, { locus: loc });
            let sawSteam = false;
            for (let i = 0; i < 60; i++) {
              sc.step(DT);
              if (countSandMaterial(w, SAND_STEAM) > 0) sawSteam = true;
            }
            const stoneAfter = countSandMaterial(w, SAND_STONE);
            const ok =
              stoneAfter > stoneBefore &&
              (sawSteam || w.reactionCount > 0) &&
              sc.getLedger().diagnostics === 0;
            if (!ok) allOk = false;
            parts.push(
              `sandLavaWater(stone:+${stoneAfter - stoneBefore}, steam=${sawSteam}, react=${w.reactionCount})`,
            );
          } finally {
            gLava.release();
          }
        } finally {
          sc.dispose();
        }
      }

      // D6b: sand OIL + heat -> FIRE
      {
        const sc = createScene("sand", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as SandWorld;
          w.fill(20, 10, 30, 14, SAND_OIL);
          const oilBefore = countSandMaterial(w, SAND_OIL);
          const heatDoc = directGraph(
            PHYSICAL_LEXICON_ID,
            [
              makeEntryNode("in", "heat"),
              makeConceptNode("z", "area_polygon", { sides: 0, radius: 1.0 }, "heat"),
              makeConceptNode("m", "manifest", undefined, "heat"),
            ],
            [
              makeChannel("in", "z", { weight: 1 }),
              makeChannel("z", "m", { exit: "flow", weight: 1 }),
            ],
          );
          const gHeat = compileGraphDoc(registry.alchemy.lexicon, heatDoc);
          try {
            // Focused thermal burst heats oil (CAPACITY=28000 J/K) past its 140 C ignition point
            const loc = makeSpatialLocusData([6.25, 3.0, 0], [1, 0, 0], [0, 0, 1]);
            sc.cast(gHeat, 600, { locus: loc });
            let maxFire = 0;
            for (let i = 0; i < 45; i++) {
              sc.step(DT);
              maxFire = Math.max(maxFire, countSandMaterial(w, SAND_FIRE));
            }
            const oilAfter = countSandMaterial(w, SAND_OIL);
            const ok =
              maxFire > 0 &&
              oilAfter < oilBefore &&
              w.reactionCount > 0 &&
              sc.getLedger().diagnostics === 0;
            if (!ok) allOk = false;
            parts.push(`sandOilHeat(maxFire=${maxFire}, oil:${oilBefore}->${oilAfter})`);
          } finally {
            gHeat.release();
          }
        } finally {
          sc.dispose();
        }
      }

      // D6c: sand ACID dissolves stone finitely without infinite runaway
      {
        const sc = createScene("sand", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as SandWorld;
          const stoneBefore = countSandMaterial(w, SAND_STONE);
          w.fill(57, 23, 59, 25, SAND_ACID); // 9 finite acid cells atop stone wall
          const acidStart = countSandMaterial(w, SAND_ACID);
          for (let i = 0; i < 150; i++) sc.step(DT);
          const stoneMid = countSandMaterial(w, SAND_STONE);
          const acidMid = countSandMaterial(w, SAND_ACID);
          // Step another 60 ticks to verify acid finished consuming itself (no runaway)
          for (let i = 0; i < 60; i++) sc.step(DT);
          const stoneEnd = countSandMaterial(w, SAND_STONE);
          const acidEnd = countSandMaterial(w, SAND_ACID);
          const dissolved = stoneBefore - stoneEnd;
          const ok =
            dissolved > 0 &&
            dissolved < stoneBefore * 0.5 &&
            acidEnd < acidStart &&
            acidEnd === 0 &&
            stoneEnd === stoneMid;
          if (!ok) allOk = false;
          parts.push(
            `sandAcidFinite(dissolved=${dissolved}, acid:${acidStart}->${acidMid}->${acidEnd})`,
          );
        } finally {
          sc.dispose();
        }
      }

      // D6d: rpg wet + electric deals strictly higher shock damage than dry electric
      {
        const elecDoc = directGraph(
          PHYSICAL_LEXICON_ID,
          [
            makeEntryNode("in", "electric"),
            makeConceptNode("z", "area_polygon", { sides: 0, radius: 2.5 }, "electric"),
            makeConceptNode("m", "manifest", undefined, "electric"),
          ],
          [
            makeChannel("in", "z", { weight: 1 }),
            makeChannel("z", "m", { exit: "flow", weight: 1 }),
          ],
        );
        const gElec = compileGraphDoc(registry.alchemy.lexicon, elecDoc);
        try {
          const runShock = (wetVal: number): { dmg: number; diag: number } => {
            const sc = createScene("rpg", ctx, registry, { ...sharedAdapters, stage: false });
            try {
              const w = sc.world as RpgWorld;
              w.entities.length = 0;
              w.addEntity("caster", 2, 6, 100, null, { team: "player" });
              const gob = w.addEntity("goblin", 8, 6, 300, null, { team: "enemy", armor: 0 });
              gob.wet = wetVal;
              const loc = makeSpatialLocusData([8, 6, 0], [1, 0, 0], [0, 0, 1]);
              sc.cast(gElec, 40, { locus: loc });
              for (let i = 0; i < 6 && sc.activeRunCount() > 0; i++) sc.step(DT);
              return { dmg: 300 - gob.hp, diag: sc.getLedger().diagnostics };
            } finally {
              sc.dispose();
            }
          };
          const dry = runShock(0);
          const wet = runShock(60);
          const ok = wet.dmg > dry.dmg * 1.4 && dry.diag === 0 && wet.diag === 0;
          if (!ok) allOk = false;
          parts.push(`rpgWetElectric(dry=${fmtNum(dry.dmg, 1)}, wet=${fmtNum(wet.dmg, 1)})`);
        } finally {
          gElec.release();
        }
      }

      record("D", "D6-alchemy-sand-and-wet-electric", allOk, parts.join("; "));
    }

    // -----------------------------------------------------------------------
    // D7: Genuine Native 0D Social Dynamics (ogmr.social.v1)
    // -----------------------------------------------------------------------
    {
      const parts: string[] = [];
      let allOk = true;

      // D7a: forge_pact adds a live trust edge/bond & cancelAll() removes it cleanly
      {
        const pactDoc = directGraph(
          SOCIAL_LEXICON_ID,
          [
            makeEntryNode("in", "trust"),
            makeConceptNode("p", "forge_pact", { strength: 0.7, upkeep: 6 }, "trust"),
          ],
          [makeChannel("in", "p", { weight: 1 })],
        );
        const gPact = compileGraphDoc(registry.social.lexicon, pactDoc);
        const sc = createScene("social", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as SocialWorld;
          const edgesBefore = w.edges.length;
          // Tavern & Duchess have no direct edge initially -> forge_pact creates a live pact edge!
          const pactLoc = makeSocialLocusData("tavern", {
            scope: "edge",
            targetActorId: "duchess",
          });
          sc.cast(gPact, 120, { locus: pactLoc });
          for (let i = 0; i < 4; i++) sc.step(DT);
          const edgesDuring = w.edges.length;
          const pactEdgesDuring = w.edges.filter((e) => e.kind === "pact").length;
          sc.cancelAll();
          const edgesAfter = w.edges.length;
          const l = sc.getLedger();
          const ok =
            edgesDuring > edgesBefore &&
            pactEdgesDuring >= 2 &&
            edgesAfter === edgesBefore &&
            w.institutions.size === 0 &&
            l.cancelled > 0 &&
            l.maxImbalance <= 1e-9 &&
            l.diagnostics === 0;
          if (!ok) allOk = false;
          parts.push(
            `forgePact(edges:${edgesBefore}->${edgesDuring}->${edgesAfter}, cancelled=${fmtNum(l.cancelled, 1)})`,
          );
        } finally {
          sc.dispose();
          gPact.release();
        }
      }

      // D7b: censor blocks/attenuates hostile propagate(rumor) and diverts blocked flow to REST
      {
        const propDoc = directGraph(
          SOCIAL_LEXICON_ID,
          [
            makeEntryNode("in", "rumor"),
            makeConceptNode("prop", "propagate", { maxHops: 3, minTrust: 0.2, hopDelay: 0.1 }, "rumor"),
            makeConceptNode("spread", "express", { rate: 0 }, "rumor"),
            makeConceptNode("rest_leak", "leak", { virality: 2.0 }, "scandal"),
          ],
          [
            makeChannel("in", "prop", { weight: 1 }),
            makeChannel("prop", "spread", { exit: "match", weight: 1 }),
            makeChannel("prop", "rest_leak", { exit: "rest", weight: 1 }),
          ],
        );
        const censorDoc = directGraph(
          SOCIAL_LEXICON_ID,
          [
            makeEntryNode("in", "influence"),
            makeConceptNode("city", "scope_city", undefined, "influence"),
            makeConceptNode("gag", "censor", { strength: 20, upkeep: 4 }, "influence"),
          ],
          [
            makeChannel("in", "city", { weight: 1 }),
            makeChannel("city", "gag", { exit: "flow", weight: 1 }),
          ],
        );
        const gProp = compileGraphDoc(registry.social.lexicon, propDoc);
        const gCensor = compileGraphDoc(registry.social.lexicon, censorDoc);
        try {
          const runProp = (withCensor: boolean): { rumorAbs: number; scandalAbs: number; diag: number } => {
            const sc = createScene("social", ctx, registry, { ...sharedAdapters, stage: false });
            try {
              if (withCensor) {
                sc.cast(gCensor, 150, { preset: "captain" });
                for (let i = 0; i < 3; i++) sc.step(DT);
              }
              sc.cast(gProp, 60, { preset: "tavern" });
              for (let i = 0; i < 35; i++) sc.step(DT);
              const l = sc.getLedger();
              return {
                rumorAbs: l.absorbed.rumor ?? 0,
                scandalAbs: l.absorbed.scandal ?? 0,
                diag: l.diagnostics,
              };
            } finally {
              sc.dispose();
            }
          };

          const open = runProp(false);
          const censored = runProp(true);
          const ok =
            open.rumorAbs > 10 &&
            censored.rumorAbs < open.rumorAbs * 0.25 &&
            censored.scandalAbs > open.scandalAbs + 5 &&
            open.diag === 0 &&
            censored.diag === 0;
          if (!ok) allOk = false;
          parts.push(
            `censorVsProp(openRumor=${fmtNum(open.rumorAbs, 1)}/restScandal=${fmtNum(open.scandalAbs, 1)}, censoredRumor=${fmtNum(censored.rumorAbs, 1)}/restScandal=${fmtNum(censored.scandalAbs, 1)})`,
          );
        } finally {
          gProp.release();
          gCensor.release();
        }
      }

      // D7c: debate(legitimacy) reduces rumor/scandal
      {
        const debateDoc = directGraph(
          SOCIAL_LEXICON_ID,
          [
            makeEntryNode("in", "legitimacy"),
            makeConceptNode("deb", "debate", { pressure: 25 }, "legitimacy"),
          ],
          [makeChannel("in", "deb", { weight: 1 })],
        );
        const gDeb = compileGraphDoc(registry.social.lexicon, debateDoc);
        const sc = createScene("social", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          sc.act("spark-scandal");
          const w = sc.world as SocialWorld;
          const tavern = w.actor("tavern")!;
          const hostileBefore = tavern.rumor + tavern.scandal;
          sc.cast(gDeb, 50, { preset: "tavern" });
          for (let i = 0; i < 6 && sc.activeRunCount() > 0; i++) sc.step(DT);
          const hostileAfter = tavern.rumor + tavern.scandal;
          const ok = hostileAfter < hostileBefore - 10 && sc.getLedger().diagnostics === 0;
          if (!ok) allOk = false;
          parts.push(`debate(hostile:${fmtNum(hostileBefore, 1)}->${fmtNum(hostileAfter, 1)})`);
        } finally {
          sc.dispose();
          gDeb.release();
        }
      }

      // D7d: mobilize flips a swing actor's faction
      {
        const mobDoc = directGraph(
          SOCIAL_LEXICON_ID,
          [
            makeEntryNode("in", "solidarity"),
            makeConceptNode("mob", "mobilize", { threshold: 10 }, "solidarity"),
          ],
          [makeChannel("in", "mob", { weight: 1 })],
        );
        const gMob = compileGraphDoc(registry.social.lexicon, mobDoc);
        const sc = createScene("social", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as SocialWorld;
          const broker = w.actor("broker")!; // guild swing actor (conviction=26)
          const origFaction = broker.faction;
          const loc = makeSocialLocusData("broker", {
            scope: "actor",
            fromActor: "whisper", // shadow speaker flipping guild swing broker
          });
          sc.cast(gMob, 90, { locus: loc });
          for (let i = 0; i < 6 && sc.activeRunCount() > 0; i++) sc.step(DT);
          const ok =
            broker.faction === "shadow" &&
            broker.faction !== origFaction &&
            sc.getLedger().diagnostics === 0;
          if (!ok) allOk = false;
          parts.push(`mobilize(broker:${origFaction}->${broker.faction})`);
        } finally {
          sc.dispose();
          gMob.release();
        }
      }

      // D7e: Zero spatial coordinates in encoded SocialLocusData
      {
        const orig = makeSocialLocusData("tavern", {
          scope: "neighbors",
          depth: 2,
          factionId: "guild",
          fromActor: "herald",
          topic: "harbour-tax",
        });
        const bytes = encodeLocus(orig);
        const dec = decodeLocus(bytes);
        const ok =
          bytes[0] === 0x02 &&
          dec !== null &&
          dec.kind === "social" &&
          dec.actorId === "tavern" &&
          dec.scope === "neighbors" &&
          dec.depth === 2 &&
          !("pos" in dec) &&
          !("forward" in dec) &&
          !("normal" in dec);
        if (!ok) allOk = false;
        parts.push(`socialLocus0D(tag=0x0${bytes[0]?.toString(16)}, bytes=${bytes.byteLength})`);
      }

      record("D", "D7-native-0d-social-dynamics", allOk, parts.join("; "));
    }

    // -----------------------------------------------------------------------
    // D8: Genuine Native 0D Occult Dynamics (ogmr.occult.v1)
    // -----------------------------------------------------------------------
    {
      const parts: string[] = [];
      let allOk = true;

      // D8a: ward intercepts hostile walk_curse and shattering triggers BY_WORLD -> REST backlash
      {
        const wardDoc = directGraph(
          OCCULT_LEXICON_ID,
          [
            makeEntryNode("in", "faith"),
            makeConceptNode("w", "ward", { strength: 30, upkeep: 4 }, "faith"),
            makeConceptNode("backlash", "channel", { rate: 0 }, "spirit"),
          ],
          [
            makeChannel("in", "w", { weight: 1 }),
            makeChannel("w", "backlash", { exit: "rest", weight: 1 }),
          ],
        );
        const curseDoc = directGraph(
          OCCULT_LEXICON_ID,
          [
            makeEntryNode("in", "hex"),
            makeConceptNode("wk", "walk_curse", { maxHops: 2, hopDelay: 0.1 }, "hex"),
            makeConceptNode("ch", "channel", { rate: 0 }, "hex"),
          ],
          [
            makeChannel("in", "wk", { weight: 1 }),
            makeChannel("wk", "ch", { exit: "match", weight: 1 }),
          ],
        );
        const gWard = compileGraphDoc(registry.occult.lexicon, wardDoc);
        const gCurse = compileGraphDoc(registry.occult.lexicon, curseDoc);
        const sc = createScene("occult", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as OccultWorld;
          const mat = w.entity("matriarch")!;
          const spiritBefore = mat.spirit;
          // Raise ward(strength=30) on matriarch
          sc.cast(gWard, 140, { locus: makeOccultLocusData("matriarch") });
          for (let i = 0; i < 3; i++) sc.step(DT);
          const wardsBefore = w.wards.size;
          const hpBefore = [...w.wards.values()][0]?.hp ?? 0;
          // First walk_curse from reliquary -> matriarch is intercepted without shattering
          sc.cast(gCurse, 90, { locus: makeOccultLocusData("reliquary") });
          for (let i = 0; i < 12; i++) sc.step(DT);
          const hpAfterFirst = [...w.wards.values()][0]?.hp ?? 0;
          // Second walk_curse shatters the weakened ward -> BY_WORLD triggers REST backlash
          sc.cast(gCurse, 90, { locus: makeOccultLocusData("reliquary") });
          for (let i = 0; i < 16; i++) sc.step(DT);
          const l = sc.getLedger();
          const spiritAbs = l.absorbed.spirit ?? 0;
          const ok =
            wardsBefore > 0 &&
            hpAfterFirst > 0 &&
            hpAfterFirst < hpBefore &&
            w.brokenWardsTotal > 0 &&
            w.wards.size === 0 &&
            (spiritAbs > 0 || mat.spirit > spiritBefore) &&
            l.diagnostics === 0 &&
            l.maxImbalance <= 1e-6;
          if (!ok) allOk = false;
          parts.push(
            `wardShatter(hp:${fmtNum(hpBefore, 1)}->${fmtNum(hpAfterFirst, 1)}->0, broken=${w.brokenWardsTotal}, restSpiritAbs=${fmtNum(spiritAbs, 1)})`,
          );
        } finally {
          sc.dispose();
          gWard.release();
          gCurse.release();
        }
      }

      // D8b: veil masks target from weak divine_entity(pierce=20) while strong divine_entity(pierce=120) pierces it
      {
        const veilDoc = directGraph(
          OCCULT_LEXICON_ID,
          [
            makeEntryNode("in", "aether"),
            makeConceptNode("v", "veil", { strength: 75, upkeep: 4 }, "aether"),
          ],
          [makeChannel("in", "v", { weight: 1 })],
        );
        const makeDivineDoc = (pierce: number): V1GraphDoc =>
          directGraph(
            OCCULT_LEXICON_ID,
            [
              makeEntryNode("in", "omen"),
              makeConceptNode("div", "divine_entity", { pierce, timeout: 0 }, "omen"),
              makeConceptNode("found", "channel", { rate: 0 }, "dread"),
              makeConceptNode("missed", "channel", { rate: 0 }, "omen"),
            ],
            [
              makeChannel("in", "div", { weight: 1 }),
              makeChannel("div", "found", { exit: "match", weight: 1 }),
              makeChannel("div", "missed", { exit: "rest", weight: 1 }),
            ],
          );
        const gVeil = compileGraphDoc(registry.occult.lexicon, veilDoc);
        const gWeak = compileGraphDoc(registry.occult.lexicon, makeDivineDoc(20));
        const gStrong = compileGraphDoc(registry.occult.lexicon, makeDivineDoc(120));
        const sc = createScene("occult", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as OccultWorld;
          const heir = w.entity("heir")!;
          heir.trueNameMark = 0;
          const heirLoc = makeOccultLocusData("heir");
          sc.cast(gVeil, 150, { locus: heirLoc });
          for (let i = 0; i < 3; i++) sc.step(DT);

          // Weak scry (pierce=20 < veil=75) -> MUST NOT fire MATCH (dread)
          const dreadBeforeWeak = sc.getLedger().absorbed.dread ?? 0;
          sc.cast(gWeak, 40, { locus: heirLoc });
          for (let i = 0; i < 6; i++) sc.step(DT);
          const dreadAfterWeak = sc.getLedger().absorbed.dread ?? 0;

          // Strong scry (pierce=120 > veil=75) -> MUST pierce & fire MATCH (dread)
          sc.cast(gStrong, 40, { locus: heirLoc });
          for (let i = 0; i < 6; i++) sc.step(DT);
          const dreadAfterStrong = sc.getLedger().absorbed.dread ?? 0;
          const l = sc.getLedger();

          const weakMatched = dreadAfterWeak - dreadBeforeWeak;
          const strongMatched = dreadAfterStrong - dreadAfterWeak;
          const ok =
            weakMatched <= 1e-9 && strongMatched > 5 && l.diagnostics === 0 && l.maxImbalance <= 1e-6;
          if (!ok) allOk = false;
          parts.push(
            `veilPierce(weakMatch=${fmtNum(weakMatched, 2)}, strongMatch=${fmtNum(strongMatched, 1)})`,
          );
        } finally {
          sc.dispose();
          gVeil.release();
          gWeak.release();
          gStrong.release();
        }
      }

      // D8c: summon(spirit) spawns live entity in occult.world.entities & cancelAll() banishes it cleanly
      {
        const summonDoc = directGraph(
          OCCULT_LEXICON_ID,
          [
            makeEntryNode("in", "spirit"),
            makeConceptNode("sum", "summon", { power: 55, upkeep: 5 }, "spirit"),
          ],
          [makeChannel("in", "sum", { weight: 1 })],
        );
        const gSum = compileGraphDoc(registry.occult.lexicon, summonDoc);
        const sc = createScene("occult", ctx, registry, { ...sharedAdapters, stage: false });
        try {
          const w = sc.world as OccultWorld;
          const countBefore = w.entities.size;
          sc.cast(gSum, 150, { preset: "altar" });
          for (let i = 0; i < 4; i++) sc.step(DT);
          const countDuring = w.entities.size;
          const summonsDuring = w.summons.size;
          sc.cancelAll();
          const countAfter = w.entities.size;
          const l = sc.getLedger();
          const ok =
            countDuring === countBefore + 1 &&
            summonsDuring === 1 &&
            countAfter === countBefore &&
            w.summons.size === 0 &&
            l.cancelled > 0 &&
            l.maxImbalance <= 1e-9 &&
            l.diagnostics === 0;
          if (!ok) allOk = false;
          parts.push(
            `summonCancel(entities:${countBefore}->${countDuring}->${countAfter}, cancelled=${fmtNum(l.cancelled, 1)})`,
          );
        } finally {
          sc.dispose();
          gSum.release();
        }
      }

      // D8d: Zero spatial coordinates in encoded OccultLocusData
      {
        const orig = makeOccultLocusData("chalice", {
          scope: "bloodline",
          groupId: "ashford",
          fromEntity: "matriarch",
          rite: "crimson-oath",
        });
        const bytes = encodeLocus(orig);
        const dec = decodeLocus(bytes);
        const ok =
          bytes[0] === 0x03 &&
          dec !== null &&
          dec.kind === "occult" &&
          dec.entityId === "chalice" &&
          dec.scope === "bloodline" &&
          dec.groupId === "ashford" &&
          !("pos" in dec) &&
          !("forward" in dec) &&
          !("normal" in dec);
        if (!ok) allOk = false;
        parts.push(`occultLocus0D(tag=0x0${bytes[0]?.toString(16)}, bytes=${bytes.byteLength})`);
      }

      record("D", "D8-native-0d-occult-dynamics", allOk, parts.join("; "));
    }

    // -----------------------------------------------------------------------
    // D9: Studio / inspectGraphForWorld / recordTrace / LiveSession integration
    // -----------------------------------------------------------------------
    {
      const parts: string[] = [];
      let allOk = true;

      const socialDoc = presetDocs.get("fixture:social-rumor-debate")!;
      const occultDoc = presetDocs.get("fixture:occult-bloodline-ward")!;
      const fireboltDoc = presetDocs.get("fixture:firebolt")!;

      const inspMismatch = inspectGraphForWorld(registry, "rpg", socialDoc);
      const inspSocOk = inspectGraphForWorld(registry, "social", socialDoc);
      const inspOccOk = inspectGraphForWorld(registry, "occult", occultDoc);

      const okInspect =
        inspMismatch.ok &&
        !inspMismatch.compatible &&
        inspMismatch.lexicon === SOCIAL_LEXICON_ID &&
        inspMismatch.worldLexicon === ALCHEMY_LEXICON_ID &&
        Boolean(inspMismatch.compatibilityWarning) &&
        inspSocOk.ok &&
        inspSocOk.compatible &&
        inspOccOk.ok &&
        inspOccOk.compatible;
      if (!okInspect) allOk = false;
      parts.push(
        `inspect(socOnRpgCompat=${inspMismatch.compatible}, socOk=${inspSocOk.ok}/${inspSocOk.compatible}, occOk=${inspOccOk.ok}/${inspOccOk.compatible})`,
      );

      for (const tc of [
        { world: "rpg", id: "fixture:firebolt" },
        { world: "social", id: "fixture:social-rumor-debate" },
        { world: "occult", id: "fixture:occult-bloodline-ward" },
      ] as const) {
        const tr = recordTrace(ctx, registry, tc.world, tc.id, {
          maxSeconds: 2.0,
          settle: 0.2,
          budget: 120,
          ...sharedAdapters,
        });
        const okTr =
          tr.compatible &&
          tr.result.done &&
          tr.result.error === null &&
          tr.diagnostics === 0 &&
          tr.maxImbalance <= 1e-6 * 120;
        if (!okTr) allOk = false;
        parts.push(`trace(${tc.world}:done=${tr.result.done},diag=${tr.diagnostics})`);
      }

      // LiveSession smoke check across spatial, social, and occult worlds
      const sm = new SessionManager(ctx, registry, sharedAdapters);
      try {
        const sess = sm.create("rpg");
        const c1 = sess.cast(fireboltDoc, { budget: 100 });
        for (let i = 0; i < 5; i++) sess.control({ action: "step" });
        const d1 = sess.buildFrame().ledger.diagnostics;
        sess.control({ action: "switch-world", world: "social" });
        const c2 = sess.cast(socialDoc, { budget: 100 });
        for (let i = 0; i < 5; i++) sess.control({ action: "step" });
        const d2 = sess.buildFrame().ledger.diagnostics;
        sess.control({ action: "switch-world", world: "occult" });
        const c3 = sess.cast(occultDoc, { budget: 100 });
        for (let i = 0; i < 5; i++) sess.control({ action: "step" });
        const d3 = sess.buildFrame().ledger.diagnostics;
        const okSess = c1.ok && c2.ok && c3.ok && d1 === 0 && d2 === 0 && d3 === 0;
        if (!okSess) allOk = false;
        parts.push(`session(rpg=${c1.ok}, social=${c2.ok}, occult=${c3.ok})`);
      } finally {
        sm.disposeAll();
      }

      record("D", "D9-studio-trace-multilexicon-integration", allOk, parts.join("; "));
    }

    /* ===================================================================== */
    /* 4. Summary Report & Fail-Closed BUG Gate                              */
    /* ===================================================================== */
    const elapsedSec = (performance.now() - t0) / 1000;
    const passedChecks = checks.filter((c) => c.passed).length;
    const failedChecks = checks.filter((c) => !c.passed);
    const bugs = findings.filter((f) => f.severity === "BUG");

    console.log("\n=== 4-Tier Audit Summary ===");
    for (const c of checks) {
      const mark = c.passed ? "PASS" : "FAIL";
      console.log(`  [${c.tier}] ${mark} ${c.id}: ${c.detail}`);
    }

    console.log(
      `\nResult: ${passedChecks}/${checks.length} checks passed, ${bugs.length} BUG finding(s), runtime=${elapsedSec.toFixed(2)}s`,
    );

    if (bugs.length > 0 || failedChecks.length > 0) {
      console.error("\n=== FAIL-CLOSED BUG FINDINGS ===");
      for (const b of bugs) {
        console.error(`  [BUG] ${b.subject}: ${b.detail}`);
      }
      process.exitCode = 1;
    } else {
      console.log("AUDIT_4TIER_PASS=OK");
    }
  } finally {
    for (const g of runtimeGraphs.values()) {
      try {
        g.release();
      } catch {
        // ignore cleanup error
      }
    }
    sharedSpatialAdapter.release();
    sharedSocialAdapter.release();
    sharedOccultAdapter.release();
    registry.dispose();
    ctx.release();
  }
}

main();
