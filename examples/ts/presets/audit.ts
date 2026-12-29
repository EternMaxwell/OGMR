/**
 * OGMR v1.0.0 4-Tier Behavioral Audit Suite (`examples/ts/presets/audit.ts`).
 *
 * Uncompromising, live audit against native `ogmr.dll`, all 8 simulation worlds
 * (`examples/ts/worlds/scenes.ts`), and the full 489-preset + 139-wand-deck library
 * (`examples/ts/presets/index.ts`):
 *
 * - Tier A: Schema validation (Ajv Draft 2020-12 strict), lossless Lexicon & unified
 *   Graph JSON round-trips (including 1-ULP IEEE-754 projection weights, Choice 2A
 *   omitted metadata, 0-entry reusable subgraphs, mixed glue+instance provenance,
 *   and nested subgraphs), full 489-preset + 139-wand-deck compilation on `ogmr.dll`,
 *   and strict 0 `projectile --MATCH-->` orthogonality verification.
 * - Tier B: Exhaustive live execution of ALL 489 presets in their designated primary
 *   world(s) (497 live runs) with 0-diagnostic, conservation, and tick-matched causal
 *   metric-delta accounting, plus fail-closed verification against an explicit documented
 *   allowlist (`EXPECTED_ZERO_ABSORPTION_PRESETS`) for short-range/defensive/utility
 *   presets in the default standoff arena.
 * - Tier C: Domain-filtered 8-world matrix execution across 107 curated presets (ALL 38
 *   Gallery presets, ALL 25 Composed presets, ALL 28 Named Wands, and ALL 16 God-Wands;
 *   578 live world runs covering `rpg`, `rigid2d`, `sand`, `kinematic3d`, `rapier3d`,
 *   `voxel3d`, `social`, and `occult`).
 * - Tier D: 11 behavioral contrast, semantic invariant, and fail-closed BUG gate checks
 *   (`FlowKind.PULSE` vs `FlowKind.CONTINUOUS`, plain kinetic 0% `MatchSpill` across all
 *   6 spatial worlds, positive + negative `contact(IMPACT|EXPIRE|PIERCE|BOUNCE)`
 *   collision-kind discrimination, dry vs wet-crit contrast, reversible shield natural
 *   shatter vs `cancelAll()` with `cancelled` conservation, explicit branch activation for
 *   all 12 new v1.0 Composed combos, strict 0D spatial-purity & reactive ward contrast on
 *   `social` and `occult`, Studio/trace/exception-safe teardown invariants, and the
 *   fail-closed zero-BUG gate).
 * - Fail-closed `BUG` gate: any registered `BUG` finding fails the audit with exit code 1.
 *
 * Run via:
 *   node examples/ts/presets/audit.ts
 */
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import Ajv2020Module from "ajv/dist/2020.js";
import type { ErrorObject, ValidateFunction } from "ajv/dist/2020.js";

import {
  Adapter,
  AdapterBuilder,
  Context,
  Execution,
  ExecutionState,
  FlowKind,
  Graph,
  GraphBuilder,
  INSTANCE_ID_NONE,
  LexiconBuilder,
  NODE_ID_NONE,
  OgmrError,
  Status,
  StepMode,
  VERSION,
  type FlowKind as FlowKindValue,
} from "../../../bindings/node/src/index.ts";
import { encodeLocus } from "../kits/locus.ts";
import { inspectGraphForWorld } from "../viz/lexicons-api.ts";
import { SessionManager } from "../viz/session.ts";
import { recordTrace } from "../viz/trace.ts";
import { createOccultAdapter } from "../worlds/occult/adapter.ts";
import type { RapierWorld } from "../worlds/rapier/world.ts";
import type { RpgWorld } from "../worlds/rpg/world.ts";
import {
  createScene,
  WORLD_NAMES,
  type Scene,
  type SceneOptions,
  type WorldName,
} from "../worlds/scenes.ts";
import { createSocialAdapter, type SocialSession } from "../worlds/social/adapter.ts";
import { createSpatialAdapter, type SpatialWorldSession } from "../worlds/spatial-adapter.ts";
import {
  directGraph,
  dyadicShare,
  eff,
  makeBoltGraph,
  makeConceptNode,
  makeEntryNode,
} from "./builders.ts";
import {
  ALL_PRESETS,
  CARD_NAMES,
  CARDS,
  COMPOSED_PRESETS,
  GALLERY_PRESETS,
  GOD_WAND_PRESETS,
  PRESET_BY_ID,
  PRESET_COUNTS,
  WAND_PRESETS,
  WANDS,
  buildSandboxLexicon,
  compileGraphDoc,
  compileWand,
  type PresetEntry,
  type V1GraphDoc,
} from "./index.ts";
import {
  SANDBOX_LEXICON_NAME,
  SENSOR_KIND,
  delayParams,
  emitParams,
  sensorParams,
  type SandboxLexicon,
} from "./lexicon.ts";
import type {
  V1EndpointDoc,
  V1NodeDoc,
  V1SubgraphDoc,
} from "./types.ts";

/* ========================================================================= */
/* 1. Constants, Ajv Bootstrap & Audit Reporting Types                       */
/* ========================================================================= */

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "../../..");

const DT = 1 / 30;
const MAX_TICKS = 135; // 4.5s at 30 Hz
const MIN_TICKS = 3;
const CONSERVATION_REL_TOL = 1e-6;
const SPATIAL_WORLDS: readonly WorldName[] = [
  "rpg",
  "rigid2d",
  "sand",
  "kinematic3d",
  "rapier3d",
  "voxel3d",
];

const V1_NEW_COMPOSED_IDS: readonly string[] = [
  "composed:finite-pipe-capacitor",
  "composed:dual-mode-fire-lance",
  "composed:beam-splitter-prism",
  "composed:contractive-echo-resonator",
  "composed:sealed-minefield-network",
  "composed:shatter-recoil-aegis",
  "composed:wet-crit-lightning-storm",
  "composed:orbiting-frost-battery",
  "composed:leaky-lif-metronome",
  "composed:three-world-alchemical-chain",
  "composed:coincidence-dual-ritual",
  "composed:vortex-implosion-cascade",
];

const ZERO_ABSORPTION_EPS = 1e-12;

/**
 * Documented allowlist of 12 short-range melee/beam, local defensive barrier, and
 * non-damaging transmuter Noita presets that legitimately finish with zero absorption
 * in the default open-arena `rpg` standoff scenario (caster at 12m standoff from
 * goblins, no adjacent walls or incoming hostile projectiles).
 *
 * Tier B computes finished-zero-absorption independently of `classifyPresetRuns`
 * (`activeAfter === 0 && totalAbsorbed <= 1e-12`) and FAILS CLOSED if ANY preset
 * outside this allowlist satisfies that condition.
 */
const EXPECTED_ZERO_ABSORPTION_PRESETS: Readonly<Record<string, string>> = {
  "noita:luminous-drill":
    "short-range melee cutting beam emitted at caster; reach is shorter than the 12m default rpg standoff distance",
  "noita:burst-of-air":
    "short-range point-blank knockback blast emitted at caster; reach is shorter than the 12m standoff distance",
  "noita:concentrated-light":
    "short-range focused light beam emitted at caster; reach is shorter than the 12m standoff distance",
  "noita:digging-blast":
    "point-blank digging pulse around caster with no nearby destructible walls or targets within reach",
  "noita:plasma-cutter":
    "short-range plasma cutting beam emitted at caster; reach is shorter than the 12m standoff distance",
  "noita:summon-tentacle":
    "short-range melee lash emitted at caster; reach is shorter than the 12m standoff distance",
  "noita:circle-of-shielding":
    "local defensive shield ring centered on full-HP caster with no incoming projectiles or enemies inside radius",
  "noita:muodonmuutos":
    "non-damaging local transmuter centered on caster with no walls or targets inside radius",
  "noita:projectile-transmutation-field":
    "defensive projectile transmuter centered on caster with no incoming projectiles inside radius",
  "noita:square-barrier":
    "local defensive barrier perimeter around caster; well short of the 12m standoff goblins",
  "noita:vertical-barrier":
    "local defensive vertical barrier near caster; well short of the 12m standoff goblins",
  "noita:energy-shield":
    "passive local defensive shield centered on full-HP caster with no enemies or projectiles in range",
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
  readonly severity: "BUG" | "ANOMALY" | "NOTE";
  readonly subject: string;
  readonly detail: string;
}

interface HeldBugRecord {
  readonly presetId: string;
  readonly world: WorldName;
  readonly activeRuns: number;
  readonly inflow: number;
  readonly absorbed: number;
  readonly unhandled: number;
  readonly held: number;
  readonly cancelled: number;
  readonly diff: number;
  readonly reason: string;
}

interface PresetRunSummary {
  readonly presetId: string;
  readonly group: string;
  readonly domain: PresetEntry["domain"];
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
  readonly scalarDiff: number;
  readonly rawMetricMaxDelta: number;
  readonly causalMetricMaxDelta: number;
  readonly causalMetricDeltas: Record<string, number>;
  readonly extendedDeltas: Record<string, number>;
  readonly eventCount: number;
  readonly rippleCount: number;
  readonly concepts: string[];
}

type LivenessClass =
  | "metric-delta"
  | "extended-only"
  | "armed-hold"
  | "absorbed-no-delta"
  | "dead-zero-absorbed";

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
/* 2. Pure Numeric, Graph-Inspection & World-Telemetry Helpers               */
/* ========================================================================= */

function sumRecord(rec: Record<string, number>): number {
  let total = 0;
  for (const v of Object.values(rec)) total += v;
  return total;
}

function fmtNum(v: number, digits = 2): string {
  return Number.isFinite(v) ? v.toFixed(digits) : String(v);
}

function formatAjvErrors(errors: ErrorObject[] | null | undefined): string {
  if (!errors || errors.length === 0) return "unknown schema error";
  return errors
    .slice(0, 3)
    .map((e) => `${e.instancePath || "/"} ${e.message ?? e.keyword}`)
    .join("; ");
}

function diffMetrics(
  after: Record<string, number>,
  baseline: Record<string, number>,
  eps = 1e-6,
): { maxAbs: number; deltas: Record<string, number> } {
  const deltas: Record<string, number> = {};
  let maxAbs = 0;
  const keys = new Set([...Object.keys(after), ...Object.keys(baseline)]);
  for (const k of keys) {
    const d = (after[k] ?? 0) - (baseline[k] ?? 0);
    const abs = Math.abs(d);
    if (abs > eps) {
      deltas[k] = Number(d.toFixed(4));
      if (abs > maxAbs) maxAbs = abs;
    }
  }
  return { maxAbs, deltas };
}

const MAX_SUBGRAPH_DEPTH = 64;

interface LexicalScopeFrame {
  readonly defPath: readonly string[];
  readonly subgraphs: Readonly<Record<string, V1SubgraphDoc>>;
}

function resolveLexicalSubgraph(
  curScopes: readonly LexicalScopeFrame[],
  graphName: string,
): { frameIdx: number; ownerFrame: LexicalScopeFrame; sub: V1SubgraphDoc } | null {
  for (let s = 0; s < curScopes.length; s++) {
    const subs = curScopes[s]!.subgraphs;
    if (Object.prototype.hasOwnProperty.call(subs, graphName)) {
      const sub = subs[graphName];
      if (sub) return { frameIdx: s, ownerFrame: curScopes[s]!, sub };
    }
  }
  return null;
}

function flattenSubgraphNodes(
  scope: V1SubgraphDoc,
  defPath: readonly string[],
  enclosingScopes: readonly LexicalScopeFrame[],
  visiting: Set<string>,
  depth: number,
): V1NodeDoc[] {
  if (depth > MAX_SUBGRAPH_DEPTH) return [];
  const curScopes: readonly LexicalScopeFrame[] = [
    { defPath, subgraphs: scope.subgraphs ?? {} },
    ...enclosingScopes,
  ];
  const out: V1NodeDoc[] = [...(scope.nodes ?? [])];
  for (const inst of scope.instances ?? []) {
    const resolved = resolveLexicalSubgraph(curScopes, inst.graph);
    if (!resolved) continue;
    const visitKey = `${resolved.ownerFrame.defPath.join("/")}\0${inst.graph}`;
    if (visiting.has(visitKey) || depth >= MAX_SUBGRAPH_DEPTH) continue;
    visiting.add(visitKey);
    const childNodes = flattenSubgraphNodes(
      resolved.sub,
      [...resolved.ownerFrame.defPath, inst.graph],
      curScopes.slice(resolved.frameIdx),
      visiting,
      depth + 1,
    );
    visiting.delete(visitKey);
    out.push(...childNodes);
  }
  return out;
}

function formatEndpoint(ep: V1EndpointDoc): string {
  if (typeof ep === "number" || typeof ep === "string") return String(ep);
  return `${String(ep.instance)}.${String(ep.node)}`;
}

function resolveEndpointNode(
  scope: V1SubgraphDoc,
  curScopes: readonly LexicalScopeFrame[],
  ep: V1EndpointDoc,
  depth: number,
): V1NodeDoc | undefined {
  const directNodes = scope.nodes ?? [];
  if (typeof ep === "number") return directNodes[ep - 1];
  if (typeof ep === "string") return directNodes.find((n) => n.name === ep);

  const instances = scope.instances ?? [];
  const inst =
    typeof ep.instance === "number"
      ? instances[ep.instance - 1]
      : instances.find((item) => item.name === ep.instance);
  if (!inst) return undefined;

  const resolved = resolveLexicalSubgraph(curScopes, inst.graph);
  if (!resolved) return undefined;

  if (typeof ep.node === "string") {
    return (resolved.sub.nodes ?? []).find((n) => n.name === ep.node);
  }
  const visitKey = `${resolved.ownerFrame.defPath.join("/")}\0${inst.graph}`;
  const flatNodes = flattenSubgraphNodes(
    resolved.sub,
    [...resolved.ownerFrame.defPath, inst.graph],
    curScopes.slice(resolved.frameIdx),
    new Set([visitKey]),
    depth + 1,
  );
  return flatNodes[ep.node - 1];
}

/** Recursively checks unified `V1GraphDoc` scopes for any `projectile --MATCH-->` violations. */
function findProjectileMatchViolations(label: string, doc: V1GraphDoc): string[] {
  const violations: string[] = [];
  const visitingScopes = new Set<V1SubgraphDoc>();

  const walk = (
    scope: V1SubgraphDoc,
    defPath: readonly string[],
    enclosingScopes: readonly LexicalScopeFrame[],
    depth: number,
  ): void => {
    if (visitingScopes.has(scope) || depth > MAX_SUBGRAPH_DEPTH) return;
    visitingScopes.add(scope);
    const curScopes: readonly LexicalScopeFrame[] = [
      { defPath, subgraphs: scope.subgraphs ?? {} },
      ...enclosingScopes,
    ];
    const scopeTag = defPath.length === 0 ? "root" : `subgraph:${defPath.join("/")}`;

    for (const ch of scope.channels ?? []) {
      if (ch.exit !== "match") continue;
      const src = resolveEndpointNode(scope, curScopes, ch.from, depth);
      if (src?.concept === "projectile") {
        violations.push(
          `${label} ${scopeTag}: ${formatEndpoint(ch.from)} --MATCH--> ${formatEndpoint(ch.to)}`,
        );
      }
    }

    for (const [subKey, subDoc] of Object.entries(scope.subgraphs ?? {})) {
      walk(subDoc, [...defPath, subKey], curScopes, depth + 1);
    }
    visitingScopes.delete(scope);
  };

  walk(doc, [], [], 0);
  return violations;
}

function extractConceptList(doc: V1GraphDoc): string[] {
  const out = new Set<string>();
  const visiting = new Set<V1SubgraphDoc>();

  const walk = (scope: V1SubgraphDoc, depth: number): void => {
    if (visiting.has(scope) || depth > MAX_SUBGRAPH_DEPTH) return;
    visiting.add(scope);
    for (const n of scope.nodes ?? []) {
      if (typeof n.concept === "string" && n.concept.length > 0) {
        out.add(`${n.concept}(${n.measure ?? "?"})`);
      }
    }
    for (const sub of Object.values(scope.subgraphs ?? {})) {
      walk(sub, depth + 1);
    }
    visiting.delete(scope);
  };

  walk(doc, 0);
  return [...out];
}

function hasLifNode(doc: V1SubgraphDoc): boolean {
  const visiting = new Set<V1SubgraphDoc>();

  const walk = (scope: V1SubgraphDoc, depth: number): boolean => {
    if (visiting.has(scope) || depth > MAX_SUBGRAPH_DEPTH) return false;
    visiting.add(scope);
    if ((scope.nodes ?? []).some((n) => (n.threshold ?? 0) > 0)) {
      visiting.delete(scope);
      return true;
    }
    for (const sub of Object.values(scope.subgraphs ?? {})) {
      if (walk(sub, depth + 1)) {
        visiting.delete(scope);
        return true;
      }
    }
    visiting.delete(scope);
    return false;
  };

  return walk(doc, 0);
}

function captureExtendedWorldState(scene: Scene): Record<string, number> {
  const view = scene.getView();
  const base: Record<string, number> = {
    activeModifiers: view.modifiers.length,
    activeGates: view.gates.length,
  };
  if (scene.name === "rpg") {
    const w = scene.world as RpgWorld;
    const caster = w.entities.find((e) => e.name === "caster");
    base.waterTiles = w.water.size;
    base.entityCount = w.entities.length;
    base.wetSum = w.entities.reduce((s, e) => s + e.wet, 0);
    base.casterX = caster ? caster.x : 0;
    base.casterY = caster ? caster.y : 0;
  }
  return base;
}

/**
 * Lazily records tick-by-tick no-cast baseline metrics (`0..MAX_TICKS`) for each
 * `(worldName, stage, seed)` configuration so every preset run is measured for
 * TRUE causal delta against an identical uncast simulation.
 */
class BaselineCache {
  private readonly cache = new Map<
    string,
    { metrics: Record<string, number>[]; extended: Record<string, number>[] }
  >();
  private readonly ctx: Context;
  private readonly lex: SandboxLexicon;
  private readonly sharedAdapters: SceneOptions;

  constructor(ctx: Context, lex: SandboxLexicon, sharedAdapters: SceneOptions) {
    this.ctx = ctx;
    this.lex = lex;
    this.sharedAdapters = sharedAdapters;
  }

  get(
    worldName: WorldName,
    ticks: number,
    stage = false,
    seed = 1,
  ): { metrics: Record<string, number>; extended: Record<string, number> } {
    const key = `${worldName}:${stage ? 1 : 0}:${seed}`;
    let entry = this.cache.get(key);
    if (!entry) {
      const metrics: Record<string, number>[] = [];
      const extended: Record<string, number>[] = [];
      const scene = createScene(worldName, this.ctx, this.lex, {
        ...this.sharedAdapters,
        stage,
        seed,
      });
      try {
        metrics.push(scene.metrics());
        extended.push(captureExtendedWorldState(scene));
        for (let i = 0; i < MAX_TICKS; i++) {
          scene.step(DT);
          metrics.push(scene.metrics());
          extended.push(captureExtendedWorldState(scene));
        }
      } finally {
        scene.dispose();
      }
      entry = { metrics, extended };
      this.cache.set(key, entry);
    }
    const idx = Math.max(0, Math.min(ticks, entry.metrics.length - 1));
    return {
      metrics: entry.metrics[idx]!,
      extended: entry.extended[idx]!,
    };
  }
}

/* ========================================================================= */
/* 3. Wand Deck Catalogue Builder (All 28 Named Wands + All 105 Cards + 6)   */
/* ========================================================================= */

interface WandDeckSpec {
  readonly id: string;
  readonly cards: readonly string[];
  readonly spellsPerCast?: number;
}

function buildAuditWandDecks(): WandDeckSpec[] {
  const decks: WandDeckSpec[] = [];

  // 1. All 28 named wands from `examples/ts/presets/wand/wands.ts`
  for (const w of WANDS) {
    decks.push({
      id: `named:${w.id}`,
      cards: w.cards,
      ...(w.spellsPerCast !== undefined ? { spellsPerCast: w.spellsPerCast } : {}),
    });
  }

  // 2. All 6 card-backed God-Wands from `examples/ts/presets/noita.ts`
  for (const gw of GOD_WAND_PRESETS) {
    if (gw.cards && gw.cards.length > 0) {
      decks.push({ id: `god:${gw.id}`, cards: gw.cards });
    }
  }

  // 3. All 105 individual cards from `examples/ts/presets/wand/compiler.ts` paired into valid decks
  for (const cardName of CARD_NAMES) {
    const card = CARDS[cardName]!;
    let cards: string[];
    let spellsPerCast: number | undefined;
    switch (card.kind) {
      case "projectile":
        if (card.trigger && (card.payloadDraws ?? 0) > 0) {
          cards = [cardName, ...Array.from({ length: card.payloadDraws ?? 1 }, () => "bomb")];
        } else {
          cards = [cardName];
        }
        break;
      case "static":
        cards = [cardName];
        break;
      case "modifier":
      case "divide":
        cards = [cardName, "spark"];
        break;
      case "add-trigger":
        cards = [cardName, "spark", "bomb"];
        break;
      case "multicast":
        cards = [cardName, ...Array.from({ length: Math.max(1, card.draws) }, () => "spark")];
        break;
      case "copy":
        cards = ["spark", cardName];
        spellsPerCast = 2;
        break;
    }
    decks.push({
      id: `card:${cardName}`,
      cards,
      ...(spellsPerCast !== undefined ? { spellsPerCast } : {}),
    });
  }

  return decks;
}

/* ========================================================================= */
/* 4. Single-Preset Live Execution Helper                                    */
/* ========================================================================= */

function executePresetInWorld(params: {
  preset: PresetEntry;
  doc: V1GraphDoc;
  graph: Graph;
  worldName: WorldName;
  ctx: Context;
  lex: SandboxLexicon;
  sharedAdapters: SceneOptions;
  baselines: BaselineCache;
  stage?: boolean;
  budgetOverride?: number;
  streamTicks?: number;
  maxTicks?: number;
}): PresetRunSummary {
  const stage = params.stage ?? false;
  const maxTicks = params.maxTicks ?? MAX_TICKS;
  const concepts = extractConceptList(params.doc);

  const scene = createScene(params.worldName, params.ctx, params.lex, {
    ...params.sharedAdapters,
    stage,
    seed: 1,
  });

  try {
    const beforeMetrics = scene.metrics();
    scene.cast(params.graph, params.budgetOverride ?? params.preset.budget ?? 100, {
      preset: params.preset.preset,
      ...(params.streamTicks !== undefined ? { streamTicks: params.streamTicks } : {}),
    });

    let ticks = 0;
    for (let i = 0; i < maxTicks; i++) {
      scene.step(DT);
      ticks = i + 1;
      if (ticks >= MIN_TICKS && scene.activeRunCount() === 0) break;
    }

    const afterMetrics = scene.metrics();
    const afterExtended = captureExtendedWorldState(scene);
    const ledger = scene.getLedger();
    const activeRuns = scene.activeRunCount();

    const inflow = sumRecord(ledger.inflow);
    const absorbed = sumRecord(ledger.absorbed);
    const unhandled = sumRecord(ledger.unhandled);
    const held = ledger.held;
    const cancelled = ledger.cancelled;
    const scalarDiff = inflow - (absorbed + unhandled + held + cancelled);

    const raw = diffMetrics(afterMetrics, beforeMetrics);
    const baseSnap = params.baselines.get(params.worldName, ticks, stage, 1);
    const causal = diffMetrics(afterMetrics, baseSnap.metrics);
    const extDiff = diffMetrics(afterExtended, baseSnap.extended);

    return {
      presetId: params.preset.id,
      group: params.preset.group,
      domain: params.preset.domain,
      world: params.worldName,
      ticks,
      activeRuns,
      inflow,
      absorbed,
      unhandled,
      held,
      cancelled,
      maxImbalance: ledger.maxImbalance,
      diagnostics: ledger.diagnostics,
      scalarDiff,
      rawMetricMaxDelta: raw.maxAbs,
      causalMetricMaxDelta: causal.maxAbs,
      causalMetricDeltas: causal.deltas,
      extendedDeltas: extDiff.deltas,
      eventCount: scene.getEvents().length,
      rippleCount: scene.getRipples().length,
      concepts,
    };
  } finally {
    scene.dispose();
  }
}

/**
 * Descriptive liveness classifier for Tier B summary reporting ONLY.
 * Never used to gate `EXPECTED_ZERO_ABSORPTION_PRESETS` (see `isFinishedZeroAbsorption`).
 */
function classifyPresetRuns(runs: readonly PresetRunSummary[]): {
  kind: LivenessClass;
  reason: string;
} {
  if (runs.some((r) => r.causalMetricMaxDelta > 1e-6)) {
    return { kind: "metric-delta", reason: "observable world metric delta" };
  }
  const extRun = runs.find((r) => Object.keys(r.extendedDeltas).length > 0);
  if (extRun) {
    const keys = Object.keys(extRun.extendedDeltas).join(", ");
    return {
      kind: "extended-only",
      reason: `extended state delta (${keys}) not captured in scene.metrics()`,
    };
  }
  if (runs.some((r) => r.activeRuns > 0)) {
    const r = runs.find((x) => x.activeRuns > 0)!;
    return {
      kind: "armed-hold",
      reason: `active at 4.5s (held/sustained, abs=${fmtNum(r.absorbed)}, unh=${fmtNum(r.unhandled)})`,
    };
  }
  const maxAbs = Math.max(...runs.map((r) => r.absorbed));
  if (maxAbs <= 1e-9) {
    const r = runs[0]!;
    return {
      kind: "dead-zero-absorbed",
      reason: diagnoseZeroEffectReason(r, true),
    };
  }
  return {
    kind: "absorbed-no-delta",
    reason: diagnoseZeroEffectReason(runs[0]!, false),
  };
}

interface TierBPresetRecord {
  readonly preset: PresetEntry;
  readonly runs: readonly PresetRunSummary[];
  readonly liveness: LivenessClass;
  readonly reason: string;
}

/**
 * Independent Tier B finished-zero-absorption predicate (`M-08`):
 * true iff all primary-world runs of the preset finished (`activeAfter === 0`) AND
 * total absorbed measure across those runs is zero (`totalAbsorbed <= 1e-12`),
 * strictly independent of `classifyPresetRuns`, `causalMetricMaxDelta`, and `extendedDeltas`.
 */
function isFinishedZeroAbsorption(runs: readonly PresetRunSummary[]): boolean {
  if (runs.length === 0) return false;
  let activeAfter = 0;
  let totalAbsorbed = 0;
  for (const r of runs) {
    activeAfter += r.activeRuns;
    totalAbsorbed += r.absorbed;
  }
  return activeAfter === 0 && totalAbsorbed <= ZERO_ABSORPTION_EPS;
}

function partitionFinishedZeroAbsorption(
  records: readonly TierBPresetRecord[],
  allowlist: Readonly<Record<string, string>> = EXPECTED_ZERO_ABSORPTION_PRESETS,
): {
  finishedZeroAbs: TierBPresetRecord[];
  allowlistedZeroAbs: TierBPresetRecord[];
  unexpectedZeroAbs: TierBPresetRecord[];
} {
  const finishedZeroAbs = records.filter((item) => isFinishedZeroAbsorption(item.runs));
  const allowlistedZeroAbs = finishedZeroAbs.filter((item) =>
    Object.prototype.hasOwnProperty.call(allowlist, item.preset.id),
  );
  const unexpectedZeroAbs = finishedZeroAbs.filter(
    (item) => !Object.prototype.hasOwnProperty.call(allowlist, item.preset.id),
  );
  return { finishedZeroAbs, allowlistedZeroAbs, unexpectedZeroAbs };
}

function diagnoseZeroEffectReason(r: PresetRunSummary, zeroAbs: boolean): string {
  const c = r.concepts.join(", ");
  if (zeroAbs) {
    if (c.includes("transmute")) {
      return `transmute emit centered at caster with no walls/targets in range [${c}]`;
    }
    if (c.includes("fear")) {
      return `cone/AoE radius shorter than 12m caster-to-goblin distance in default rpg [${c}]`;
    }
    if (c.includes("shield")) {
      return `shield/barrier emit reached no enemy/wall or caster already full HP [${c}]`;
    }
    return `short-range melee/beam emit missed 12m goblins in default rpg [${c}]`;
  }
  if (c.includes("healing") || c.includes("vitality")) {
    return `healing delivered to full-HP caster (no injured ally in non-stage rpg) [${c}]`;
  }
  if (c.includes("sensor")) {
    return `sensor condition unmet in default scene (e.g. dry target or no target in range) [${c}]`;
  }
  if (c.includes("projectile")) {
    return `projectile paid flight upkeep only; burst missed 12m goblins (trajectory/bounce/aim) [${c}]`;
  }
  return `absorbed energy produced no metric delta in default ${r.world} [${c}]`;
}

function verifyLedgerConservation(
  run: PresetRunSummary,
  heldBugs: HeldBugRecord[],
): {
  lyapunovOk: boolean;
  strictScalarExact: boolean;
  unexplainedError: boolean;
} {
  const tol = CONSERVATION_REL_TOL * Math.max(1, run.inflow);
  const lyapunovOk =
    run.maxImbalance <= tol &&
    run.absorbed + run.unhandled + run.cancelled <= run.inflow + tol;
  const strictScalarExact = Math.abs(run.scalarDiff) <= tol;

  let unexplainedError = !lyapunovOk;

  if (!strictScalarExact) {
    if (run.activeRuns === 0) {
      unexplainedError = true;
    } else {
      const reason =
        run.scalarDiff < -tol
          ? "active-run ledger over-counts held/cancelled relative to inflow"
          : run.held === 0
            ? "active-run ledger reports held=0 while execution remains active"
            : "active-run ledger fails exact scalar balance inflow === absorbed + unhandled + held + cancelled";
      heldBugs.push({
        presetId: run.presetId,
        world: run.world,
        activeRuns: run.activeRuns,
        inflow: run.inflow,
        absorbed: run.absorbed,
        unhandled: run.unhandled,
        held: run.held,
        cancelled: run.cancelled,
        diff: run.scalarDiff,
        reason,
      });
    }
  }

  return {
    lyapunovOk,
    strictScalarExact,
    unexplainedError,
  };
}

/* ========================================================================= */
/* 5. Main 4-Tier Audit Execution                                            */
/* ========================================================================= */

function main(): void {
  const tStart = performance.now();
  const checks: CheckRecord[] = [];
  const findings: FindingRecord[] = [];

  const record = (tier: TierName, id: string, passed: boolean, detail: string): void => {
    checks.push({ tier, id, passed, detail });
  };
  const noteFinding = (
    tier: TierName,
    severity: FindingRecord["severity"],
    subject: string,
    detail: string,
  ): void => {
    findings.push({ tier, severity, subject, detail });
  };

  console.log("================================================================================");
  console.log(
    `OGMR v${VERSION.major}.${VERSION.minor}.${VERSION.patch} 4-TIER BEHAVIORAL AUDIT SUITE`,
  );
  console.log("================================================================================");

  // Load Draft 2020-12 JSON Schemas with strict Ajv (lexicon + unified graph)
  const ajv = createAjv2020();
  const lexSchema = JSON.parse(
    fs.readFileSync(path.join(REPO_ROOT, "spec/schemas/lexicon.schema.json"), "utf8"),
  ) as object;
  const graphSchema = JSON.parse(
    fs.readFileSync(path.join(REPO_ROOT, "spec/schemas/graph.schema.json"), "utf8"),
  ) as object;

  const validateLexicon = ajv.compile(lexSchema);
  const validateGraph = ajv.compile(graphSchema);

  using ctx = new Context({ maxActivationsPerStep: 4096, quantumEpsilon: 1e-10 });
  const bundle = buildSandboxLexicon(ctx);
  const compiledPresetDocs = new Map<string, V1GraphDoc>();
  const compiledPresetGraphs = new Map<string, Graph>();

  try {
    /* --------------------------------------------------------------------- */
    /* TIER A — Full 489-Preset & Wand-Deck Compile, Schema & Orthogonality  */
    /* --------------------------------------------------------------------- */
    const tA0 = performance.now();
    console.log("\n[TIER A] Full 489-Preset & Wand-Deck Compile, Schema & Orthogonality Audit");

    // A1: Lexicon schema validation & lossless LexiconBuilder.loadJson() round-trip
    {
      const lexDoc = JSON.parse(bundle.json) as object;
      const schemaOk = Boolean(validateLexicon(lexDoc));
      const rawDump1 = bundle.lexicon.dumpJson();
      const rawDump1Obj = JSON.parse(rawDump1) as Record<string, unknown>;
      const rawSchemaOk = Boolean(validateLexicon(rawDump1Obj));
      const choice2AOmitId = !("id" in rawDump1Obj) && !rawDump1.includes("ogmr.lexicon");

      using lb = new LexiconBuilder(ctx);
      lb.loadJson(bundle.json);
      using lexRoundTrip = lb.build();
      const rawDump2 = lexRoundTrip.dumpJson();

      const countsMatch =
        bundle.lexicon.getMeasureCount() === lexRoundTrip.getMeasureCount() &&
        bundle.lexicon.getConceptCount() === lexRoundTrip.getConceptCount() &&
        bundle.lexicon.getConversionCount() === lexRoundTrip.getConversionCount();
      const exactDumpMatch = rawDump1 === rawDump2;

      const ok = schemaOk && rawSchemaOk && choice2AOmitId && countsMatch && exactDumpMatch;
      record(
        "A",
        "A1:lexicon-schema-and-roundtrip",
        ok,
        `schema=${schemaOk && rawSchemaOk}, choice2AOmitId=${choice2AOmitId}, measures=${bundle.lexicon.getMeasureCount()}, concepts=${bundle.lexicon.getConceptCount()}, convs=${bundle.lexicon.getConversionCount()}, exactDumpMatch=${exactDumpMatch}` +
          (schemaOk ? "" : ` (${formatAjvErrors(validateLexicon.errors)})`),
      );
    }

    // A2 & A3: All 489 ALL_PRESETS + 139 Wand Decks compile, unified graph schema, and 0 projectile--MATCH-->
    const wandDecks = buildAuditWandDecks();
    {
      const presetCountOk = ALL_PRESETS.length === 489 && PRESET_COUNTS.total === 489;
      let presetSchemaErrors = 0;
      let presetCompileErrors = 0;
      const presetErrSamples: string[] = [];
      const projMatchViolations: string[] = [];

      for (const preset of ALL_PRESETS) {
        let doc: V1GraphDoc;
        try {
          doc = preset.graph();
        } catch (err) {
          presetCompileErrors++;
          presetErrSamples.push(`${preset.id} graph(): ${String(err)}`);
          continue;
        }
        compiledPresetDocs.set(preset.id, doc);

        if (!validateGraph(doc)) {
          presetSchemaErrors++;
          if (presetErrSamples.length < 10) {
            presetErrSamples.push(
              `${preset.id} graph.schema: ${formatAjvErrors(validateGraph.errors)}`,
            );
          }
        }
        projMatchViolations.push(...findProjectileMatchViolations(preset.id, doc));

        try {
          const g = compileGraphDoc(bundle.lexicon, doc);
          if (g.getEntryCount() < 1) {
            presetCompileErrors++;
            presetErrSamples.push(`${preset.id}: getEntryCount() === 0`);
          }
          compiledPresetGraphs.set(preset.id, g);
        } catch (err) {
          presetCompileErrors++;
          if (presetErrSamples.length < 10) {
            presetErrSamples.push(`${preset.id} compile: ${String(err)}`);
          }
        }
      }

      let wandSchemaErrors = 0;
      let wandCompileErrors = 0;
      const wandErrSamples: string[] = [];

      for (const deck of wandDecks) {
        let doc: V1GraphDoc;
        try {
          doc = compileWand(deck.cards, deck.spellsPerCast).graph;
        } catch (err) {
          wandCompileErrors++;
          wandErrSamples.push(`${deck.id} compileWand: ${String(err)}`);
          continue;
        }
        if (!validateGraph(doc)) {
          wandSchemaErrors++;
          if (wandErrSamples.length < 10) {
            wandErrSamples.push(
              `${deck.id} graph.schema: ${formatAjvErrors(validateGraph.errors)}`,
            );
          }
        }
        projMatchViolations.push(...findProjectileMatchViolations(deck.id, doc));

        try {
          using g = compileGraphDoc(bundle.lexicon, doc);
          if (g.getEntryCount() < 1) {
            wandCompileErrors++;
            wandErrSamples.push(`${deck.id}: getEntryCount() === 0`);
          }
        } catch (err) {
          wandCompileErrors++;
          if (wandErrSamples.length < 10) {
            wandErrSamples.push(`${deck.id} compile: ${String(err)}`);
          }
        }
      }

      record(
        "A",
        "A2:presets-489-schema-and-compile",
        presetCountOk && presetSchemaErrors === 0 && presetCompileErrors === 0,
        `${compiledPresetGraphs.size}/${ALL_PRESETS.length} compiled, graphSchemaErr=${presetSchemaErrors}, compileErr=${presetCompileErrors}` +
          (presetErrSamples.length > 0 ? ` [${presetErrSamples.join(" | ")}]` : ""),
      );

      record(
        "A",
        "A2:wand-decks-schema-and-compile",
        wandDecks.length >= 139 && wandSchemaErrors === 0 && wandCompileErrors === 0,
        `${wandDecks.length} decks (28 named + 6 god + 105 card decks; >= 139 required), graphSchemaErr=${wandSchemaErrors}, compileErr=${wandCompileErrors}` +
          (wandErrSamples.length > 0 ? ` [${wandErrSamples.join(" | ")}]` : ""),
      );

      record(
        "A",
        "A3:zero-projectile-match-orthogonality",
        projMatchViolations.length === 0,
        `${projMatchViolations.length} projectile --MATCH--> violations across ${ALL_PRESETS.length} presets + ${wandDecks.length} wand decks` +
          (projMatchViolations.length > 0 ? ` [${projMatchViolations.slice(0, 5).join("; ")}]` : ""),
      );
    }

    // A4: Unified Graph.dumpJson() -> GraphBuilder.loadJson() lossless round-trip,
    //     1-ULP projection dust, Choice 2A omitted metadata, provenance, nested subgraphs,
    //     and 0-entry reusable subgraph rejection on Execution creation
    {
      const emitTestParams = {
        radius: 2,
        shape: 0,
        upkeepRate: 0,
        falloff: 1,
        sign: 1,
        length: 0,
        growth: 0,
        dirMode: 0,
      };

      interface GraphRoundTripCase {
        readonly label: string;
        readonly doc: V1GraphDoc;
        readonly checkWeights?: readonly number[];
        readonly expectEntryCount?: number;
        readonly expectInstanceCount?: number;
        readonly verifyProvenance?: (g: Graph) => string | null;
      }

      const roundTripCases: GraphRoundTripCase[] = [
        // 4 explicit 1-ULP IEEE-754 projection dust cases (unified direct ogmr-graph/1.0.0)
        {
          label: "ulp:0.1+0.1+0.8",
          checkWeights: [0.1, 0.1, 0.8],
          expectEntryCount: 1,
          expectInstanceCount: 0,
          doc: {
            format: "ogmr-graph/1.0.0",
            id: "audit_ulp_01_01_08",
            lexicon: SANDBOX_LEXICON_NAME,
            nodes: [
              { name: "in", measure: "mana" },
              { name: "a", measure: "heat", concept: "emit", params: emitTestParams },
              { name: "b", measure: "frost", concept: "emit", params: emitTestParams },
              { name: "c", measure: "kinetic", concept: "emit", params: emitTestParams },
            ],
            channels: [
              { from: "in", to: "a", weight: 0.1 },
              { from: "in", to: "b", weight: 0.1 },
              { from: "in", to: "c", weight: 0.8 },
            ],
          },
        },
        {
          label: "ulp:0.1+0.2+0.7",
          checkWeights: [0.1, 0.2, 0.7],
          expectEntryCount: 1,
          expectInstanceCount: 0,
          doc: {
            format: "ogmr-graph/1.0.0",
            id: "audit_ulp_01_02_07",
            lexicon: SANDBOX_LEXICON_NAME,
            nodes: [
              { name: "in", measure: "mana" },
              { name: "a", measure: "heat", concept: "emit", params: emitTestParams },
              { name: "b", measure: "frost", concept: "emit", params: emitTestParams },
              { name: "c", measure: "kinetic", concept: "emit", params: emitTestParams },
            ],
            channels: [
              { from: "in", to: "a", weight: 0.1 },
              { from: "in", to: "b", weight: 0.2 },
              { from: "in", to: "c", weight: 0.7 },
            ],
          },
        },
        {
          label: "ulp:0.3+0.3+0.4",
          checkWeights: [0.3, 0.3, 0.4],
          expectEntryCount: 1,
          expectInstanceCount: 0,
          doc: {
            format: "ogmr-graph/1.0.0",
            id: "audit_ulp_03_03_04",
            lexicon: SANDBOX_LEXICON_NAME,
            nodes: [
              { name: "in", measure: "mana" },
              { name: "a", measure: "heat", concept: "emit", params: emitTestParams },
              { name: "b", measure: "frost", concept: "emit", params: emitTestParams },
              { name: "c", measure: "kinetic", concept: "emit", params: emitTestParams },
            ],
            channels: [
              { from: "in", to: "a", weight: 0.3 },
              { from: "in", to: "b", weight: 0.3 },
              { from: "in", to: "c", weight: 0.4 },
            ],
          },
        },
        {
          label: "dyadic:3x(1/3)",
          checkWeights: [dyadicShare(1, 3), dyadicShare(1, 3), dyadicShare(1, 3)],
          expectEntryCount: 1,
          expectInstanceCount: 0,
          doc: {
            format: "ogmr-graph/1.0.0",
            id: "audit_dyadic_thirds",
            lexicon: SANDBOX_LEXICON_NAME,
            nodes: [
              { name: "in", measure: "mana" },
              { name: "a", measure: "heat", concept: "emit", params: emitTestParams },
              { name: "b", measure: "frost", concept: "emit", params: emitTestParams },
              { name: "c", measure: "kinetic", concept: "emit", params: emitTestParams },
            ],
            channels: [
              { from: "in", to: "a", weight: dyadicShare(1, 3) },
              { from: "in", to: "b", weight: dyadicShare(1, 3) },
              { from: "in", to: "c", weight: dyadicShare(1, 3) },
            ],
          },
        },
        // 0-entry reusable subgraph (all nodes have concepts -> entryCount === 0, rejected by Execution)
        {
          label: "reusable:zero-entry-subgraph",
          expectEntryCount: 0,
          expectInstanceCount: 0,
          doc: {
            format: "ogmr-graph/1.0.0",
            id: "audit_zero_entry_reusable",
            nodes: [
              makeConceptNode(
                "sense",
                "mana",
                "sensor",
                sensorParams({ kind: SENSOR_KIND.PROXIMITY, radius: 3.0, threshold: 1, holdMode: 0 }),
              ),
              makeConceptNode("burst", "heat", "emit", emitParams({ radius: 2.5 })),
            ],
            channels: [{ from: "sense", to: "burst", exit: "match", weight: 1, bandwidth: 25 }],
          },
        },
        // Mixed glue node + child instance graph with full node/channel/instance provenance check
        {
          label: "mixed:glue-plus-instance",
          expectEntryCount: 1,
          expectInstanceCount: 1,
          doc: {
            format: "ogmr-graph/1.0.0",
            id: "audit_mixed_glue_instance",
            lexicon: SANDBOX_LEXICON_NAME,
            subgraphs: {
              payload: {
                nodes: [
                  makeEntryNode("mana", { name: "sub_in" }),
                  makeConceptNode("sub_emit", "heat", "emit", emitParams({ radius: 2.5 })),
                ],
                channels: [{ from: "sub_in", to: "sub_emit", weight: 1, bandwidth: 30 }],
              },
            },
            nodes: [makeEntryNode("mana", { name: "root_in" })],
            instances: [{ graph: "payload", name: "p1" }],
            channels: [
              { from: "root_in", to: { instance: "p1", node: "sub_in" }, weight: 1, bandwidth: 40 },
            ],
          },
          verifyProvenance: (g: Graph): string | null => {
            if (g.getNodeCount() !== 3 || g.getChannelCount() !== 2 || g.getInstanceCount() !== 1) {
              return `unexpected counts nodes=${g.getNodeCount()}, ch=${g.getChannelCount()}, inst=${g.getInstanceCount()}`;
            }
            const instAt = g.getInstanceAt(0);
            using instAtGraph = instAt.graph;
            const instInfo = g.getInstanceInfo(1);
            using instInfoGraph = instInfo.graph;
            if (
              instAt.id !== 1 ||
              instAt.firstNodeId !== 2 ||
              instAt.nodeCount !== 2 ||
              instAtGraph.getNodeCount() !== 2 ||
              instInfo.id !== 1 ||
              instInfo.firstNodeId !== 2 ||
              instInfo.nodeCount !== 2 ||
              instInfoGraph.getNodeCount() !== 2
            ) {
              return `instance metadata mismatch: at=${JSON.stringify({ id: instAt.id, first: instAt.firstNodeId, cnt: instAt.nodeCount })}, info=${JSON.stringify({ id: instInfo.id, first: instInfo.firstNodeId, cnt: instInfo.nodeCount })}`;
            }
            const n1 = g.getNodeInfo(1);
            const n2 = g.getNodeInfo(2);
            const n3 = g.getNodeInfo(3);
            if (
              n1.instanceId !== INSTANCE_ID_NONE ||
              n1.sourceNodeId !== NODE_ID_NONE ||
              n2.instanceId !== 1 ||
              n2.sourceNodeId !== 1 ||
              n3.instanceId !== 1 ||
              n3.sourceNodeId !== 2
            ) {
              return `node provenance mismatch: n1=(${n1.instanceId},${n1.sourceNodeId}), n2=(${n2.instanceId},${n2.sourceNodeId}), n3=(${n3.instanceId},${n3.sourceNodeId})`;
            }
            const chs = [g.getChannelAt(0), g.getChannelAt(1)];
            const glueCh = chs.find((c) => c.fromNodeId === 1 && c.toNodeId === 2);
            const subCh = chs.find((c) => c.fromNodeId === 2 && c.toNodeId === 3);
            if (
              !glueCh ||
              !subCh ||
              glueCh.instanceId !== INSTANCE_ID_NONE ||
              subCh.instanceId !== 1
            ) {
              return `channel provenance mismatch: glue=${glueCh?.instanceId}, sub=${subCh?.instanceId}`;
            }
            return null;
          },
        },
        // 2-level nested inline subgraphs (Choice 2A: inner subgraphs omit format and lexicon)
        {
          label: "nested:two-level-subgraphs",
          expectEntryCount: 1,
          expectInstanceCount: 1,
          doc: {
            format: "ogmr-graph/1.0.0",
            id: "audit_nested_two_level",
            subgraphs: {
              mid: {
                subgraphs: {
                  leaf: {
                    nodes: [
                      makeConceptNode("act", "frost", "emit", emitParams({ radius: 2.0 })),
                    ],
                  },
                },
                nodes: [makeEntryNode("mana", { name: "relay" })],
                instances: [{ graph: "leaf", name: "leaf_inst" }],
                channels: [
                  { from: "relay", to: { instance: "leaf_inst", node: "act" }, weight: 1, bandwidth: 20 },
                ],
              },
            },
            nodes: [makeEntryNode("mana", { name: "root_in" })],
            instances: [{ graph: "mid", name: "stage" }],
            channels: [
              { from: "root_in", to: { instance: "stage", node: "relay" }, weight: 1, bandwidth: 32 },
            ],
          },
          verifyProvenance: (g: Graph): string | null => {
            if (g.getNodeCount() !== 3 || g.getChannelCount() !== 2 || g.getInstanceCount() !== 1) {
              return `unexpected counts nodes=${g.getNodeCount()}, ch=${g.getChannelCount()}, inst=${g.getInstanceCount()}`;
            }
            const midInfo = g.getInstanceInfo(1);
            using midGraph = midInfo.graph;
            if (
              midInfo.id !== 1 ||
              midInfo.firstNodeId !== 2 ||
              midInfo.nodeCount !== 2 ||
              midGraph.getNodeCount() !== 2 ||
              midGraph.getInstanceCount() !== 1
            ) {
              return `nested mid instance mismatch: first=${midInfo.firstNodeId}, cnt=${midInfo.nodeCount}, midInsts=${midGraph.getInstanceCount()}`;
            }
            const leafInfo = midGraph.getInstanceAt(0);
            using leafGraph = leafInfo.graph;
            if (
              leafInfo.id !== 1 ||
              leafInfo.firstNodeId !== 2 ||
              leafInfo.nodeCount !== 1 ||
              leafGraph.getNodeCount() !== 1
            ) {
              return `nested leaf instance mismatch: first=${leafInfo.firstNodeId}, cnt=${leafInfo.nodeCount}`;
            }
            const n1 = g.getNodeInfo(1);
            const n2 = g.getNodeInfo(2);
            const n3 = g.getNodeInfo(3);
            const m1 = midGraph.getNodeInfo(1);
            const m2 = midGraph.getNodeInfo(2);
            if (
              n1.instanceId !== INSTANCE_ID_NONE ||
              n1.sourceNodeId !== NODE_ID_NONE ||
              n2.instanceId !== 1 ||
              n2.sourceNodeId !== 1 ||
              n3.instanceId !== 1 ||
              n3.sourceNodeId !== 2 ||
              m1.instanceId !== INSTANCE_ID_NONE ||
              m1.sourceNodeId !== NODE_ID_NONE ||
              m2.instanceId !== 1 ||
              m2.sourceNodeId !== 1
            ) {
              return `nested node provenance mismatch`;
            }
            const chs = [g.getChannelAt(0), g.getChannelAt(1)];
            const rootCh = chs.find((c) => c.fromNodeId === 1 && c.toNodeId === 2);
            const midCh = chs.find((c) => c.fromNodeId === 2 && c.toNodeId === 3);
            if (
              !rootCh ||
              !midCh ||
              rootCh.instanceId !== INSTANCE_ID_NONE ||
              midCh.instanceId !== 1
            ) {
              return `nested channel provenance mismatch: root=${rootCh?.instanceId}, mid=${midCh?.instanceId}`;
            }
            return null;
          },
        },
      ];

      // Representative sandbox graphs covering all 8 concepts, LIF, finite bandwidth, and multi-instance topologies
      const repPresetIds = [
        "v1-fireball-pulse",
        "v1-flamethrower-continuous",
        "v1-orbiting-ice-fireball",
        "v1-reversible-arcane-shield",
        "v1-frostfire-wet-sensor",
        "composed:finite-pipe-capacitor",
        "composed:leaky-lif-metronome",
        "composed:vortex-implosion-cascade",
        "social-rumor-wave",
        "occult-bloodline-hex",
        "wand:trigger",
        "wand:bounce",
        "wand:pierce",
      ];
      for (const pid of repPresetIds) {
        const gdoc = compiledPresetDocs.get(pid);
        if (!gdoc) continue;
        roundTripCases.push({ label: pid, doc: gdoc });
      }

      // Minimal valid adapter for verifying 0-entry graph rejection on Execution creation
      using abZeroCheck = new AdapterBuilder<undefined>(ctx);
      abZeroCheck
        .setInChannelStep((_w, _info, inCtx) => {
          inCtx.close();
        })
        .setOutChannelOpen(() => {})
        .setOutChannelPulse(() => {})
        .setOutChannelStream(() => {})
        .setOutChannelClose(() => {});
      using zeroEntryProbeAdapter = abZeroCheck.build();

      let rtFailed = 0;
      let zeroEntryRejectOk = false;
      const rtErrs: string[] = [];

      for (const tc of roundTripCases) {
        try {
          if (!validateGraph(tc.doc)) {
            rtFailed++;
            rtErrs.push(`${tc.label}: input doc failed graph.schema (${formatAjvErrors(validateGraph.errors)})`);
            continue;
          }

          using gb1 = new GraphBuilder(bundle.lexicon);
          gb1.loadJson(JSON.stringify(tc.doc));
          using g1 = gb1.build();

          if (tc.expectEntryCount !== undefined && g1.getEntryCount() !== tc.expectEntryCount) {
            rtFailed++;
            rtErrs.push(`${tc.label}: expected entryCount=${tc.expectEntryCount}, got ${g1.getEntryCount()}`);
            continue;
          }
          if (
            tc.expectInstanceCount !== undefined &&
            g1.getInstanceCount() !== tc.expectInstanceCount
          ) {
            rtFailed++;
            rtErrs.push(
              `${tc.label}: expected instanceCount=${tc.expectInstanceCount}, got ${g1.getInstanceCount()}`,
            );
            continue;
          }
          if (tc.verifyProvenance) {
            const provErr = tc.verifyProvenance(g1);
            if (provErr !== null) {
              rtFailed++;
              rtErrs.push(`${tc.label}: provenance: ${provErr}`);
              continue;
            }
          }

          if (tc.expectEntryCount === 0) {
            let rejectedWithValidationFailed = false;
            try {
              using _exec = new Execution(g1, zeroEntryProbeAdapter);
            } catch (err) {
              rejectedWithValidationFailed =
                err instanceof OgmrError && err.status === Status.VALIDATION_FAILED;
            }
            if (!rejectedWithValidationFailed) {
              rtFailed++;
              rtErrs.push(`${tc.label}: 0-entry Graph was not rejected by Execution with VALIDATION_FAILED`);
              continue;
            }
            zeroEntryRejectOk = true;
          }

          const dump1 = g1.dumpJson();
          const parsedDump1 = JSON.parse(dump1) as Record<string, unknown>;
          if (!validateGraph(parsedDump1)) {
            rtFailed++;
            rtErrs.push(`${tc.label}: dump1 failed graph.schema (${formatAjvErrors(validateGraph.errors)})`);
            continue;
          }
          if ("lexicon" in parsedDump1 || "id" in parsedDump1) {
            rtFailed++;
            rtErrs.push(`${tc.label}: Choice 2A violation: dump1 must omit "lexicon" and "id"`);
            continue;
          }

          using gb2 = new GraphBuilder(bundle.lexicon);
          gb2.loadJson(dump1);
          using g2 = gb2.build();
          const dump2 = g2.dumpJson();

          if (dump1 !== dump2) {
            rtFailed++;
            rtErrs.push(`${tc.label}: dump1 !== dump2`);
            continue;
          }
          if (
            g1.getNodeCount() !== g2.getNodeCount() ||
            g1.getChannelCount() !== g2.getChannelCount() ||
            g1.getEntryCount() !== g2.getEntryCount()
          ) {
            rtFailed++;
            rtErrs.push(`${tc.label}: node/channel/entry count mismatch after round-trip`);
            continue;
          }
          if (tc.checkWeights) {
            const chs1 = Array.from({ length: g1.getChannelCount() }, (_, i) => g1.getChannelAt(i));
            const chs2 = Array.from({ length: g2.getChannelCount() }, (_, i) => g2.getChannelAt(i));
            for (let i = 0; i < tc.checkWeights.length; i++) {
              const w1 = chs1.find((c) => c.fromNodeId === 1 && c.toNodeId === i + 2)?.weight;
              const w2 = chs2.find((c) => c.fromNodeId === 1 && c.toNodeId === i + 2)?.weight;
              if (w1 !== tc.checkWeights[i] || w2 !== tc.checkWeights[i]) {
                rtFailed++;
                rtErrs.push(
                  `${tc.label}: weight[${i}] expected ${tc.checkWeights[i]} got ${String(w1)}/${String(w2)}`,
                );
              }
            }
          }
        } catch (err) {
          rtFailed++;
          rtErrs.push(`${tc.label}: ${String(err)}`);
        }
      }

      record(
        "A",
        "A4:graph-json-lossless-roundtrip",
        rtFailed === 0 && zeroEntryRejectOk,
        `${roundTripCases.length - rtFailed}/${roundTripCases.length} unified graphs lossless (4 1-ULP projection + 0-entry reusable [execRejected=${zeroEntryRejectOk}] + mixed glue+instance provenance + 2-level nested subgraphs + ${repPresetIds.length} sandbox presets; Choice 2A omitted lexicon/id)` +
          (rtErrs.length > 0 ? ` [${rtErrs.slice(0, 5).join("; ")}]` : ""),
      );
    }

    const tAMs = Math.round(performance.now() - tA0);
    for (const c of checks.filter((x) => x.tier === "A")) {
      console.log(`  [${c.passed ? "PASS" : "FAIL"}] ${c.id}: ${c.detail}`);
    }
    console.log(`  Tier A elapsed: ${tAMs} ms`);

    /* --------------------------------------------------------------------- */
    /* Shared Stateless Adapters & Tick-Matched No-Cast Baseline Cache       */
    /* --------------------------------------------------------------------- */
    using spatialAdapter = createSpatialAdapter(ctx, bundle);
    using socialAdapter = createSocialAdapter(ctx, bundle);
    using occultAdapter = createOccultAdapter(ctx, bundle);
    const sharedAdapters: SceneOptions = {
      spatialAdapter,
      socialAdapter,
      occultAdapter,
    };
    const baselines = new BaselineCache(ctx, bundle, sharedAdapters);

    /* --------------------------------------------------------------------- */
    /* TIER B — Exhaustive 489-Preset Live Execution & Conservation Audit    */
    /* --------------------------------------------------------------------- */
    const tB0 = performance.now();
    console.log("\n[TIER B] Exhaustive 489-Preset Live Execution & Conservation Audit on ogmr.dll");

    const tierBExceptions: string[] = [];
    const tierBDiagFails: string[] = [];
    const tierBZeroInflow: string[] = [];
    const tierBLyapunovFails: string[] = [];
    const tierBUnexplainedConserv: string[] = [];
    const tierBHeldBugs: HeldBugRecord[] = [];

    let tierBTotalRuns = 0;
    let tierBStrictScalarExact = 0;
    let tierBMaxImbalance = 0;

    const livenessBuckets: Record<
      LivenessClass,
      Array<{ preset: PresetEntry; runs: PresetRunSummary[]; reason: string }>
    > = {
      "metric-delta": [],
      "extended-only": [],
      "armed-hold": [],
      "absorbed-no-delta": [],
      "dead-zero-absorbed": [],
    };
    const tierBPresetRecords: TierBPresetRecord[] = [];

    for (const preset of ALL_PRESETS) {
      const doc = compiledPresetDocs.get(preset.id);
      const graph = compiledPresetGraphs.get(preset.id);
      if (!doc || !graph) {
        tierBExceptions.push(`${preset.id}: missing compiled graph`);
        continue;
      }

      const primaryWorlds: WorldName[] =
        preset.domain === "social"
          ? ["social"]
          : preset.domain === "occult"
            ? ["occult"]
            : preset.domain === "cross"
              ? ["rpg", "social", "occult"]
              : ["rpg"];

      const presetRuns: PresetRunSummary[] = [];

      for (const w of primaryWorlds) {
        tierBTotalRuns++;
        try {
          const run = executePresetInWorld({
            preset,
            doc,
            graph,
            worldName: w,
            ctx,
            lex: bundle,
            sharedAdapters,
            baselines,
          });
          presetRuns.push(run);

          if (run.maxImbalance > tierBMaxImbalance) tierBMaxImbalance = run.maxImbalance;
          if (run.diagnostics > 0) {
            tierBDiagFails.push(`${preset.id}@${w}: diagnostics=${run.diagnostics}`);
          }
          if (!(run.inflow > 0)) {
            tierBZeroInflow.push(`${preset.id}@${w}: inflow=${run.inflow}`);
          }

          const cRes = verifyLedgerConservation(run, tierBHeldBugs);
          if (!cRes.lyapunovOk) {
            tierBLyapunovFails.push(
              `${preset.id}@${w}: maxImb=${run.maxImbalance}, inf=${fmtNum(run.inflow)}, abs=${fmtNum(run.absorbed)}, unh=${fmtNum(run.unhandled)}, can=${fmtNum(run.cancelled)}`,
            );
          }
          if (cRes.strictScalarExact) {
            tierBStrictScalarExact++;
          } else if (cRes.unexplainedError) {
            tierBUnexplainedConserv.push(
              `${preset.id}@${w}: diff=${fmtNum(run.scalarDiff, 4)}, active=${run.activeRuns}`,
            );
          }
        } catch (err) {
          tierBExceptions.push(`${preset.id}@${w}: ${String(err)}`);
        }
      }

      if (presetRuns.length > 0) {
        const cls = classifyPresetRuns(presetRuns);
        livenessBuckets[cls.kind].push({ preset, runs: presetRuns, reason: cls.reason });
        tierBPresetRecords.push({
          preset,
          runs: presetRuns,
          liveness: cls.kind,
          reason: cls.reason,
        });
      }
    }

    const { finishedZeroAbs, allowlistedZeroAbs, unexpectedZeroAbs } =
      partitionFinishedZeroAbsorption(tierBPresetRecords);

    // M-08 invariant guard: mutating causalMetricMaxDelta or extendedDeltas on a finished
    // zero-absorption run changes descriptive classifyPresetRuns() to "metric-delta" /
    // "extended-only", yet MUST NEVER bypass EXPECTED_ZERO_ABSORPTION_PRESETS.
    const probePreset: PresetEntry = {
      ...ALL_PRESETS[0]!,
      id: "__audit_probe_unexpected_zero_abs__",
    };
    const probeBaseRun: PresetRunSummary = {
      presetId: probePreset.id,
      group: probePreset.group,
      domain: probePreset.domain,
      world: "rpg",
      ticks: MIN_TICKS,
      activeRuns: 0,
      inflow: 100,
      absorbed: 0,
      unhandled: 100,
      held: 0,
      cancelled: 0,
      maxImbalance: 0,
      diagnostics: 0,
      scalarDiff: 0,
      rawMetricMaxDelta: 0,
      causalMetricMaxDelta: 0,
      causalMetricDeltas: {},
      extendedDeltas: {},
      eventCount: 0,
      rippleCount: 0,
      concepts: ["emit"],
    };
    const metricSpoofRun: PresetRunSummary = {
      ...probeBaseRun,
      causalMetricMaxDelta: 42,
      causalMetricDeltas: { totalHp: -42 },
    };
    const extendedSpoofRun: PresetRunSummary = {
      ...probeBaseRun,
      extendedDeltas: { waterTiles: 3 },
    };
    const metricSpoofCls = classifyPresetRuns([metricSpoofRun]);
    const extendedSpoofCls = classifyPresetRuns([extendedSpoofRun]);
    const metricSpoofGate = partitionFinishedZeroAbsorption([
      {
        preset: probePreset,
        runs: [metricSpoofRun],
        liveness: metricSpoofCls.kind,
        reason: metricSpoofCls.reason,
      },
    ]);
    const extendedSpoofGate = partitionFinishedZeroAbsorption([
      {
        preset: probePreset,
        runs: [extendedSpoofRun],
        liveness: extendedSpoofCls.kind,
        reason: extendedSpoofCls.reason,
      },
    ]);
    const zeroAbsGateIndependentOk =
      metricSpoofCls.kind === "metric-delta" &&
      extendedSpoofCls.kind === "extended-only" &&
      isFinishedZeroAbsorption([metricSpoofRun]) &&
      isFinishedZeroAbsorption([extendedSpoofRun]) &&
      metricSpoofGate.unexpectedZeroAbs.length === 1 &&
      extendedSpoofGate.unexpectedZeroAbs.length === 1 &&
      allowlistedZeroAbs.length + unexpectedZeroAbs.length === finishedZeroAbs.length;

    record(
      "B",
      "B1:zero-exceptions-and-diagnostics",
      tierBExceptions.length === 0 &&
        tierBDiagFails.length === 0 &&
        tierBZeroInflow.length === 0 &&
        unexpectedZeroAbs.length === 0 &&
        zeroAbsGateIndependentOk,
      `${tierBTotalRuns} live runs across ${ALL_PRESETS.length} presets: exceptions=${tierBExceptions.length}, diagnostics=${tierBDiagFails.length}, zeroInflow=${tierBZeroInflow.length}, unexpectedZeroAbs=${unexpectedZeroAbs.length} (allowlistedStandoffZeroAbs=${allowlistedZeroAbs.length}/${Object.keys(EXPECTED_ZERO_ABSORPTION_PRESETS).length}, independentZeroAbsGate=${zeroAbsGateIndependentOk})` +
        (unexpectedZeroAbs.length > 0
          ? ` [unexpected: ${unexpectedZeroAbs.map((x) => `${x.preset.id}(${x.liveness})`).join(", ")}]`
          : ""),
    );

    record(
      "B",
      "B2:exact-scalar-and-lyapunov-conservation",
      tierBLyapunovFails.length === 0 &&
        tierBUnexplainedConserv.length === 0 &&
        tierBStrictScalarExact === tierBTotalRuns,
      `strictScalarExact=${tierBStrictScalarExact}/${tierBTotalRuns}, lyapunovFails=${tierBLyapunovFails.length}, unexplainedConserv=${tierBUnexplainedConserv.length}, maxImbalance=${tierBMaxImbalance.toExponential(2)}`,
    );

    record(
      "B",
      "B3:scene-held-ledger-scalar-balance",
      tierBHeldBugs.length === 0,
      tierBHeldBugs.length === 0
        ? `0 active-run held accounting discrepancies`
        : `${tierBHeldBugs.length} active-run held accounting discrepancies (worlds/scenes.ts buildSceneLedger & 0D getLedger held bug)`,
    );

    // B4: Exact scalar held/cancelled conservation, cancel-recast, & multi-entry / overlapping-measure regressions (MAJOR-R01/F01, MINOR-F01)
    {
      const manaInstantDoc = directGraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode("e", "mana", "emit", emitParams({ radius: 3.0 })),
        ],
        [{ from: "in", to: "e", weight: 1 }],
        { id: "audit_b4_mana_instant" },
      );
      const heatHoldDoc = directGraph(
        [
          makeEntryNode("heat", { name: "in" }),
          makeConceptNode("d", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
          makeConceptNode("e", "heat", "emit", emitParams({ radius: 3.0 })),
        ],
        [
          { from: "in", to: "d", weight: 1 },
          { from: "d", to: "e", exit: "rest", weight: 1 },
        ],
        { id: "audit_b4_heat_hold" },
      );
      const multiDirectDoc = directGraph(
        [
          makeEntryNode("mana", { name: "in_mana" }),
          makeConceptNode("e_mana", "mana", "emit", emitParams({ radius: 3.0 })),
          makeEntryNode("heat", { name: "in_heat" }),
          makeConceptNode("d_heat", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
          makeConceptNode("e_heat", "heat", "emit", emitParams({ radius: 3.0 })),
        ],
        [
          { from: "in_mana", to: "e_mana", weight: 1 },
          { from: "in_heat", to: "d_heat", weight: 1 },
          { from: "d_heat", to: "e_heat", exit: "rest", weight: 1 },
        ],
        { id: "audit_b4_multi_direct" },
      );
      const multiConvertDoc = directGraph(
        [
          makeEntryNode("mana", { name: "in_mana" }),
          makeConceptNode("e_frost", "frost", "emit", emitParams({ radius: 3.0 })),
          makeEntryNode("heat", { name: "in_heat" }),
          makeConceptNode("d_heat", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
          makeConceptNode("e_heat", "heat", "emit", emitParams({ radius: 3.0 })),
        ],
        [
          { from: "in_mana", to: "e_frost", weight: 1 },
          { from: "in_heat", to: "d_heat", weight: 1 },
          { from: "d_heat", to: "e_heat", exit: "rest", weight: 1 },
        ],
        { id: "audit_b4_multi_convert" },
      );
      // MAJOR-F01 overlapping-measure counterexamples:
      // mana IN 100 -> heat emit (87.5 heat + 12.5 mana waste) + heat IN 100 -> delay(2s) -> heat emit
      const overlapDelayDoc = directGraph(
        [
          makeEntryNode("mana", { name: "in_mana" }),
          makeConceptNode("e_conv_heat", "heat", "emit", emitParams({ radius: 3.0 })),
          makeEntryNode("heat", { name: "in_heat" }),
          makeConceptNode("d_heat", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
          makeConceptNode("e_held_heat", "heat", "emit", emitParams({ radius: 3.0 })),
        ],
        [
          { from: "in_mana", to: "e_conv_heat", weight: 1 },
          { from: "in_heat", to: "d_heat", weight: 1 },
          { from: "d_heat", to: "e_held_heat", exit: "rest", weight: 1 },
        ],
        { id: "audit_b4_overlap_delay" },
      );
      // Core-LIF variant (ZERO open adapter channels after tick 1; 100.00 held inside Core pipe + LIF(200)):
      // mana IN 100 -> heat emit + heat IN 100 --B=60--> LIF(200) -> heat emit
      const overlapLifDoc = directGraph(
        [
          makeEntryNode("mana", { name: "in_mana" }),
          makeConceptNode("e_conv_heat", "heat", "emit", emitParams({ radius: 3.0 })),
          makeEntryNode("heat", { name: "in_heat" }),
          makeEntryNode("heat", { name: "lif_heat", threshold: 200 }),
          makeConceptNode("e_lif_heat", "heat", "emit", emitParams({ radius: 3.0 })),
        ],
        [
          { from: "in_mana", to: "e_conv_heat", weight: 1 },
          { from: "in_heat", to: "lif_heat", weight: 1, bandwidth: 60 },
          { from: "lif_heat", to: "e_lif_heat", weight: 1 },
        ],
        { id: "audit_b4_overlap_lif" },
      );
      // Counterexample 2: 4096-unit cast with 2**-47 delayed branch = 2**-35 exact legitimate held balance
      const tinyDelayWeight = 2 ** -47;
      const expectedTinyHeld = 4096 * tinyDelayWeight; // 2 ** -35 === 2.9103830456733704e-11
      const tinyBranchDoc = directGraph(
        [
          makeEntryNode("heat", { name: "in" }),
          makeConceptNode("e_imm", "heat", "emit", emitParams({ radius: 3.0 })),
          makeConceptNode("d_tiny", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
          makeConceptNode("e_del", "heat", "emit", emitParams({ radius: 3.0 })),
        ],
        [
          { from: "in", to: "e_imm", weight: 1 - tinyDelayWeight },
          { from: "in", to: "d_tiny", weight: tinyDelayWeight },
          { from: "d_tiny", to: "e_del", exit: "rest", weight: 1 },
        ],
        { id: "audit_b4_tiny_branch" },
      );
      // MAJOR-02 ordinary non-dyadic split: 7-heat split 0.4 + 0.6 across two sealed delay(2s) channels
      const sevenSplitDoc = directGraph(
        [
          makeEntryNode("heat", { name: "in" }),
          makeConceptNode("d1", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
          makeConceptNode("d2", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
        ],
        [
          { from: "in", to: "d1", weight: 0.4 },
          { from: "in", to: "d2", weight: 0.6 },
        ],
        { id: "audit_b4_seven_split" },
      );
      using gManaInstant = compileGraphDoc(bundle.lexicon, manaInstantDoc);
      using gHeatHold = compileGraphDoc(bundle.lexicon, heatHoldDoc);
      using gMultiDirect = compileGraphDoc(bundle.lexicon, multiDirectDoc);
      using gMultiConvert = compileGraphDoc(bundle.lexicon, multiConvertDoc);
      using gOverlapDelay = compileGraphDoc(bundle.lexicon, overlapDelayDoc);
      using gOverlapLif = compileGraphDoc(bundle.lexicon, overlapLifDoc);
      using gTinyBranch = compileGraphDoc(bundle.lexicon, tinyBranchDoc);
      using gSevenSplit = compileGraphDoc(bundle.lexicon, sevenSplitDoc);

      const isExactCancelRecast = (
        inflow: Record<string, number>,
        cancelled: number,
        held: number,
        absorbed: Record<string, number>,
        unhandled: Record<string, number>,
        tol: number,
      ): boolean =>
        typeof held === "number" &&
        typeof cancelled === "number" &&
        Math.abs(sumRecord(inflow) - 200) <= tol &&
        Math.abs((inflow.heat ?? 0) - 200) <= tol &&
        Math.abs(cancelled - 100) <= tol &&
        Math.abs(held - 100) <= tol &&
        sumRecord(absorbed) <= tol &&
        sumRecord(unhandled) <= tol;

      // MINOR-F01 dual guardrail self-checks: BOTH skewed AND extra-measure balances MUST FAIL!
      const b4Failures: string[] = [];
      if (
        isExactCancelRecast(
          { heat: 200 },
          125,
          75,
          {},
          {},
          CONSERVATION_REL_TOL * 200,
        )
      ) {
        b4Failures.push("self-check: skewed cancelled=125/held=75 was not rejected");
      }
      if (
        isExactCancelRecast(
          { heat: 200, mana: 50 },
          125,
          125,
          {},
          {},
          CONSERVATION_REL_TOL * 250,
        )
      ) {
        b4Failures.push("self-check: extra-measure {heat:200,mana:50} cancelled=125/held=125 was not rejected");
      }

      const b4Worlds: readonly WorldName[] = ["rpg", "rapier3d", "social", "occult"];
      const b4Parts: string[] = [];

      for (const w of b4Worlds) {
        // 1. Two-measure isolation: completed 100 mana + active 100 heat (EXACT scalar held/cancelled)
        let isoHeld = -1;
        const sIso = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          sIso.cast(gManaInstant, 100);
          for (let i = 0; i < 6; i++) {
            sIso.step(DT);
            if (sIso.activeRunCount() === 0) break;
          }
          const activeAfterMana = sIso.activeRunCount();
          sIso.cast(gHeatHold, 100);
          sIso.step(DT);
          const l = sIso.getLedger();
          const inf = sumRecord(l.inflow);
          const absTot = sumRecord(l.absorbed);
          const unhTot = sumRecord(l.unhandled);
          isoHeld = l.held;
          const rhs = absTot + unhTot + l.held + l.cancelled;
          const tol = CONSERVATION_REL_TOL * Math.max(1, inf);
          const inflowMana = l.inflow.mana ?? 0;
          const inflowHeat = l.inflow.heat ?? 0;
          const manaSettled = (l.absorbed.mana ?? 0) + (l.unhandled.mana ?? 0);
          const isoOk =
            typeof l.held === "number" &&
            typeof l.cancelled === "number" &&
            activeAfterMana === 0 &&
            sIso.activeRunCount() === 1 &&
            Math.abs(inf - 200) <= tol &&
            Math.abs(inflowMana - 100) <= tol &&
            Math.abs(inflowHeat - 100) <= tol &&
            Math.abs(manaSettled - 100) <= tol &&
            Math.abs(l.held - 100) <= tol &&
            l.cancelled <= tol &&
            Math.abs(inf - rhs) <= tol &&
            l.diagnostics === 0 &&
            l.maxImbalance <= tol;
          if (!isoOk) {
            b4Failures.push(
              `${w}:iso(in=${fmtNum(inf)}[m=${fmtNum(inflowMana)},h=${fmtNum(inflowHeat)}],held=${fmtNum(l.held)},can=${fmtNum(l.cancelled)},diff=${(inf - rhs).toExponential(1)})`,
            );
          }
        } finally {
          sIso.dispose();
        }

        // 2. Cancel-then-recast zero resurrection: cast 100 heat -> step 1 -> cancelAll -> cast 100 heat -> step 1
        let recCan = -1;
        let recHeld = -1;
        const sCan = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          sCan.cast(gHeatHold, 100);
          sCan.step(DT);
          sCan.cancelAll();
          sCan.cast(gHeatHold, 100);
          sCan.step(DT);
          const l = sCan.getLedger();
          const inf = sumRecord(l.inflow);
          const absTot = sumRecord(l.absorbed);
          const unhTot = sumRecord(l.unhandled);
          const rhs = absTot + unhTot + l.held + l.cancelled;
          const tol = CONSERVATION_REL_TOL * Math.max(1, inf);
          recCan = l.cancelled;
          recHeld = l.held;
          const canOk =
            sCan.activeRunCount() === 1 &&
            isExactCancelRecast(l.inflow, l.cancelled, l.held, l.absorbed, l.unhandled, tol) &&
            Math.abs((l.cancelledByMeasure.heat ?? 0) - 100) <= tol &&
            Math.abs(sumRecord(l.cancelledByMeasure) - l.cancelled) <= tol &&
            Math.abs(inf - rhs) <= tol &&
            l.diagnostics === 0 &&
            l.maxImbalance <= tol;
          if (!canOk) {
            b4Failures.push(
              `${w}:cancelRecast(in=${JSON.stringify(l.inflow)},can=${fmtNum(l.cancelled)},cbm=${JSON.stringify(l.cancelledByMeasure)},held=${fmtNum(l.held)},abs=${fmtNum(absTot)},unh=${fmtNum(unhTot)},diff=${(inf - rhs).toExponential(1)})`,
            );
          }
        } finally {
          sCan.dispose();
        }

        // 3. Single-execution multi-entry (direct: mana IN->emit + heat IN->delay(2s))
        const sMultiDir = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          sMultiDir.cast(gMultiDirect, 200);
          sMultiDir.step(DT);
          const l1 = sMultiDir.getLedger();
          const tol1 = CONSERVATION_REL_TOL * Math.max(1, sumRecord(l1.inflow));
          const step1Ok =
            typeof l1.held === "number" &&
            typeof l1.cancelled === "number" &&
            sMultiDir.activeRunCount() === 1 &&
            Math.abs(sumRecord(l1.inflow) - 200) <= tol1 &&
            Math.abs((l1.inflow.mana ?? 0) - 100) <= tol1 &&
            Math.abs((l1.inflow.heat ?? 0) - 100) <= tol1 &&
            Math.abs((l1.absorbed.mana ?? 0) + (l1.unhandled.mana ?? 0) - 100) <= tol1 &&
            Math.abs(l1.held - 100) <= tol1 &&
            l1.cancelled <= tol1 &&
            sumRecord(l1.cancelledByMeasure) === 0 &&
            l1.diagnostics === 0 &&
            l1.maxImbalance <= tol1;

          sMultiDir.cancelAll();
          const l2 = sMultiDir.getLedger();
          const tol2 = CONSERVATION_REL_TOL * Math.max(1, sumRecord(l2.inflow));
          const cancelOk =
            sMultiDir.activeRunCount() === 0 &&
            l2.held <= tol2 &&
            Math.abs(l2.cancelled - 100) <= tol2 &&
            Math.abs((l2.cancelledByMeasure.heat ?? 0) - 100) <= tol2 &&
            (l2.cancelledByMeasure.mana ?? 0) === 0 &&
            Math.abs(sumRecord(l2.cancelledByMeasure) - l2.cancelled) <= tol2 &&
            Math.abs(
              sumRecord(l2.inflow) -
                (sumRecord(l2.absorbed) + sumRecord(l2.unhandled) + l2.held + l2.cancelled),
            ) <= tol2 &&
            l2.diagnostics === 0;
          if (!step1Ok || !cancelOk) {
            b4Failures.push(
              `${w}:multiDirect(step1=${step1Ok}[held=${fmtNum(l1.held)}],cancel=${cancelOk}[can=${fmtNum(l2.cancelled)},cbm=${JSON.stringify(l2.cancelledByMeasure)}])`,
            );
          }
        } finally {
          sMultiDir.dispose();
        }

        // 4. Single-execution multi-entry (converting: mana 100->frost emit + mana waste + heat 100->delay(2s))
        const sMultiConv = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          sMultiConv.cast(gMultiConvert, 200);
          sMultiConv.step(DT);
          const l1 = sMultiConv.getLedger();
          const tol1 = CONSERVATION_REL_TOL * Math.max(1, sumRecord(l1.inflow));
          const step1Ok =
            typeof l1.held === "number" &&
            typeof l1.cancelled === "number" &&
            sMultiConv.activeRunCount() === 1 &&
            Math.abs(sumRecord(l1.inflow) - 200) <= tol1 &&
            Math.abs((l1.inflow.mana ?? 0) - 100) <= tol1 &&
            Math.abs((l1.inflow.heat ?? 0) - 100) <= tol1 &&
            Math.abs(
              (l1.absorbed.frost ?? 0) + (l1.unhandled.frost ?? 0) + (l1.unhandled.mana ?? 0) - 100,
            ) <= tol1 &&
            Math.abs(l1.held - 100) <= tol1 &&
            l1.cancelled <= tol1 &&
            sumRecord(l1.cancelledByMeasure) === 0 &&
            l1.diagnostics === 0 &&
            l1.maxImbalance <= tol1;

          sMultiConv.cancelAll();
          const l2 = sMultiConv.getLedger();
          const tol2 = CONSERVATION_REL_TOL * Math.max(1, sumRecord(l2.inflow));
          const cancelOk =
            sMultiConv.activeRunCount() === 0 &&
            l2.held <= tol2 &&
            Math.abs(l2.cancelled - 100) <= tol2 &&
            Math.abs((l2.cancelledByMeasure.heat ?? 0) - 100) <= tol2 &&
            (l2.cancelledByMeasure.mana ?? 0) === 0 &&
            (l2.cancelledByMeasure.frost ?? 0) === 0 &&
            Math.abs(sumRecord(l2.cancelledByMeasure) - l2.cancelled) <= tol2 &&
            Math.abs(
              sumRecord(l2.inflow) -
                (sumRecord(l2.absorbed) + sumRecord(l2.unhandled) + l2.held + l2.cancelled),
            ) <= tol2 &&
            l2.diagnostics === 0;
          if (!step1Ok || !cancelOk) {
            b4Failures.push(
              `${w}:multiConvert(step1=${step1Ok}[held=${fmtNum(l1.held)}],cancel=${cancelOk}[can=${fmtNum(l2.cancelled)},cbm=${JSON.stringify(l2.cancelledByMeasure)}])`,
            );
          }
        } finally {
          sMultiConv.dispose();
        }

        // 5. MAJOR-F01 overlapping-measure single-execution (delay hold & Core-LIF hold):
        //    mana IN 100 -> heat emit (87.5 heat + 12.5 mana waste) + heat IN 100 -> held
        for (const [ovName, ovGraph] of [
          ["overlapDelay", gOverlapDelay],
          ["overlapLif", gOverlapLif],
        ] as const) {
          const sOv = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
          try {
            sOv.cast(ovGraph, 200);
            sOv.step(DT);
            const l1 = sOv.getLedger();
            const inf1 = sumRecord(l1.inflow);
            const tol1 = CONSERVATION_REL_TOL * Math.max(1, inf1);
            const heatSettled = (l1.absorbed.heat ?? 0) + (l1.unhandled.heat ?? 0);
            const manaWaste = l1.unhandled.mana ?? 0;
            const step1Ok =
              typeof l1.held === "number" &&
              typeof l1.cancelled === "number" &&
              sOv.activeRunCount() === 1 &&
              Math.abs(inf1 - 200) <= tol1 &&
              Math.abs((l1.inflow.mana ?? 0) - 100) <= tol1 &&
              Math.abs((l1.inflow.heat ?? 0) - 100) <= tol1 &&
              Math.abs(heatSettled - 87.5) <= tol1 &&
              Math.abs(manaWaste - 12.5) <= tol1 &&
              Math.abs(l1.held - 100) <= tol1 &&
              l1.cancelled <= tol1 &&
              sumRecord(l1.cancelledByMeasure) === 0 &&
              Math.abs(inf1 - (sumRecord(l1.absorbed) + sumRecord(l1.unhandled) + l1.held + l1.cancelled)) <=
                tol1 &&
              l1.diagnostics === 0 &&
              l1.maxImbalance <= tol1;

            sOv.cancelAll();
            const l2 = sOv.getLedger();
            const inf2 = sumRecord(l2.inflow);
            const tol2 = CONSERVATION_REL_TOL * Math.max(1, inf2);
            const cancelOk =
              sOv.activeRunCount() === 0 &&
              l2.held <= tol2 &&
              Math.abs(l2.cancelled - 100) <= tol2 &&
              Math.abs((l2.cancelledByMeasure.heat ?? 0) - 100) <= tol2 &&
              (l2.cancelledByMeasure.mana ?? 0) <= tol2 &&
              (l2.cancelledByMeasure.mana ?? 0) === 0 &&
              Math.abs(sumRecord(l2.cancelledByMeasure) - l2.cancelled) <= tol2 &&
              Math.abs(inf2 - (sumRecord(l2.absorbed) + sumRecord(l2.unhandled) + l2.held + l2.cancelled)) <=
                tol2 &&
              l2.diagnostics === 0 &&
              l2.maxImbalance <= tol2;

            if (!step1Ok || !cancelOk) {
              b4Failures.push(
                `${w}:${ovName}(step1=${step1Ok}[heat=${fmtNum(heatSettled)},wMana=${fmtNum(manaWaste)},held=${fmtNum(l1.held)}],cancel=${cancelOk}[held=${fmtNum(l2.held)},can=${fmtNum(l2.cancelled)},cbm=${JSON.stringify(l2.cancelledByMeasure)}])`,
              );
            }
          } finally {
            sOv.dispose();
          }
        }

        // 6. Counterexample 1: 2**54 prior cast -> 200-unit overlapping-measure cast (delay & Core-LIF)
        for (const [ce1Name, ce1Graph] of [
          ["ce1_2e54_delay", gOverlapDelay],
          ["ce1_2e54_lif", gOverlapLif],
        ] as const) {
          const sCe1 = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
          try {
            sCe1.cast(gManaInstant, 2 ** 54);
            for (let i = 0; i < 6; i++) {
              sCe1.step(DT);
              if (sCe1.activeRunCount() === 0) break;
            }
            const l0 = sCe1.getLedger();
            const priorOk =
              sCe1.activeRunCount() === 0 &&
              l0.maxImbalance === 0 &&
              l0.held === 0 &&
              l0.cancelled === 0 &&
              sumRecord(l0.cancelledByMeasure) === 0 &&
              l0.diagnostics === 0;

            sCe1.cast(ce1Graph, 200);
            sCe1.step(DT);
            const l1 = sCe1.getLedger();
            const activeOk =
              sCe1.activeRunCount() === 1 &&
              Math.abs(l1.held - 100) <= 1e-9 &&
              l1.cancelled === 0 &&
              sumRecord(l1.cancelledByMeasure) === 0 &&
              l1.maxImbalance === 0 &&
              l1.diagnostics === 0;

            sCe1.cancelAll();
            const l2 = sCe1.getLedger();
            const cancelOk =
              sCe1.activeRunCount() === 0 &&
              l2.held === 0 &&
              Math.abs(l2.cancelled - 100) <= 1e-9 &&
              Math.abs((l2.cancelledByMeasure.heat ?? 0) - 100) <= 1e-9 &&
              (l2.cancelledByMeasure.mana ?? 0) === 0 &&
              Math.abs(sumRecord(l2.cancelledByMeasure) - l2.cancelled) <= 1e-9 &&
              l2.maxImbalance === 0 &&
              l2.diagnostics === 0;

            if (!priorOk || !activeOk || !cancelOk) {
              b4Failures.push(
                `${w}:${ce1Name}(prior=${priorOk}[imb0=${l0.maxImbalance}],active=${activeOk}[held1=${l1.held},can1=${l1.cancelled},imb1=${l1.maxImbalance}],cancel=${cancelOk}[held2=${l2.held},can2=${l2.cancelled},cbm2=${JSON.stringify(l2.cancelledByMeasure)},imb2=${l2.maxImbalance}])`,
              );
            }
          } finally {
            sCe1.dispose();
          }
        }

        // 7. Counterexample 2: 4096-unit cast with 2**-47 delayed branch = 2**-35 legitimate held balance
        {
          // 7a. Cancel path
          const sTinyCan = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
          try {
            sTinyCan.cast(gTinyBranch, 4096);
            sTinyCan.step(DT);
            const l1 = sTinyCan.getLedger();
            const heldOk =
              sTinyCan.activeRunCount() === 1 &&
              l1.held > 2e-11 &&
              Math.abs(l1.held - expectedTinyHeld) <= 1e-12 &&
              l1.cancelled === 0 &&
              sumRecord(l1.cancelledByMeasure) === 0 &&
              l1.maxImbalance <= 1e-12 &&
              l1.diagnostics === 0;

            sTinyCan.cancelAll();
            const l2 = sTinyCan.getLedger();
            const canOk =
              sTinyCan.activeRunCount() === 0 &&
              l2.held === 0 &&
              l2.cancelled > 2e-11 &&
              Math.abs(l2.cancelled - expectedTinyHeld) <= 1e-12 &&
              Math.abs((l2.cancelledByMeasure.heat ?? 0) - expectedTinyHeld) <= 1e-12 &&
              Math.abs(sumRecord(l2.cancelledByMeasure) - l2.cancelled) <= 1e-12 &&
              l2.maxImbalance <= 1e-12 &&
              l2.diagnostics === 0;

            if (!heldOk || !canOk) {
              b4Failures.push(
                `${w}:ce2_tinyCancel(heldOk=${heldOk}[held=${l1.held},can=${l1.cancelled},imb=${l1.maxImbalance}],canOk=${canOk}[held=${l2.held},can=${l2.cancelled},cbm=${JSON.stringify(l2.cancelledByMeasure)},imb=${l2.maxImbalance}])`,
              );
            }
          } finally {
            sTinyCan.dispose();
          }

          // 7b. Natural completion path (70 ticks): verify delayed 2**-35 flux genuinely expires & settles
          const sTinyNat = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
          try {
            const compSum = (
              c: { sum: number; comp: number },
            ): [number, number] => [c.sum, c.comp];
            const compSettledDeficit = (): number => {
              const ct = sTinyNat.session.getCompTotals();
              const [inS, inC] = compSum(ct.inflow);
              const [abS, abC] = compSum(ct.absorbed);
              const [unS, unC] = compSum(ct.unhandled);
              return (inS - abS - unS) + (inC - abC - unC);
            };

            sTinyNat.cast(gTinyBranch, 4096);
            let heldBeforeExpiry = 0;
            let deficitBeforeExpiry = 0;
            let delayClosedTick = -1;
            let delayedEmitClosedTick = -1;
            for (let i = 0; i < 70; i++) {
              if (i === 58) {
                heldBeforeExpiry = sTinyNat.getLedger().held;
                deficitBeforeExpiry = compSettledDeficit();
              }
              sTinyNat.step(DT);
              for (const pl of sTinyNat.getPulses()) {
                if (pl.kind === "close" && pl.concept === "delay") delayClosedTick = i;
                if (i > 10 && pl.kind === "close" && pl.concept === "emit") {
                  delayedEmitClosedTick = i;
                }
              }
            }
            const lNat = sTinyNat.getLedger();
            const deficitAfterExpiry = compSettledDeficit();
            const deliveredOnExpiry = deficitBeforeExpiry - deficitAfterExpiry;
            const natOk =
              sTinyNat.activeRunCount() === 0 &&
              lNat.held === 0 &&
              lNat.cancelled === 0 &&
              sumRecord(lNat.cancelledByMeasure) === 0 &&
              lNat.maxImbalance <= 1e-12 &&
              lNat.diagnostics === 0 &&
              Math.abs(heldBeforeExpiry - expectedTinyHeld) <= 1e-12 &&
              delayClosedTick >= 55 &&
              delayedEmitClosedTick === delayClosedTick &&
              Math.abs(deficitAfterExpiry) <= 1e-12 &&
              Math.abs(deliveredOnExpiry - expectedTinyHeld) <= 1e-12;

            if (!natOk) {
              b4Failures.push(
                `${w}:ce2_tinyNatural(active=${sTinyNat.activeRunCount()},held=${lNat.held},can=${lNat.cancelled},imb=${lNat.maxImbalance},heldPre=${heldBeforeExpiry},dTick=${delayClosedTick},eTick=${delayedEmitClosedTick},deliv=${deliveredOnExpiry},defAfter=${deficitAfterExpiry})`,
              );
            }
          } finally {
            sTinyNat.dispose();
          }
        }

        // 8. MAJOR-02 ordinary 7-heat split 0.4 + 0.6 cancel exactness (Tier-3 binary64 C11 ABI contract)
        {
          const sSeven = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
          try {
            sSeven.cast(gSevenSplit, 7);
            sSeven.step(DT);
            sSeven.cancelAll();
            const l = sSeven.getLedger();
            const cbmHeat = l.cancelledByMeasure.heat ?? 0;
            const sevenOk =
              sSeven.activeRunCount() === 0 &&
              l.cancelled === cbmHeat &&
              l.cancelled === 6.999999999999999 &&
              l.cancelled <= 7 &&
              7 - l.cancelled <= 2e-15 &&
              l.held === 0 &&
              l.maxImbalance === 0 &&
              l.diagnostics === 0;
            if (!sevenOk) {
              b4Failures.push(
                `${w}:m02_sevenSplit(active=${sSeven.activeRunCount()},can=${l.cancelled},cbmHeat=${cbmHeat},held=${l.held},imb=${l.maxImbalance})`,
              );
            }
          } finally {
            sSeven.dispose();
          }
        }

        // 9. MINOR-02 combined: 2**54 prior cast -> 4096 split (1 - 2**-47) immediate + 2**-47 delayed in ONE scene
        {
          const sComb = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
          try {
            sComb.cast(gManaInstant, 2 ** 54);
            for (let i = 0; i < 6; i++) {
              sComb.step(DT);
              if (sComb.activeRunCount() === 0) break;
            }
            const l0 = sComb.getLedger();
            const priorOk =
              sComb.activeRunCount() === 0 &&
              l0.maxImbalance === 0 &&
              l0.held === 0 &&
              l0.cancelled === 0 &&
              sumRecord(l0.cancelledByMeasure) === 0 &&
              l0.diagnostics === 0;

            sComb.cast(gTinyBranch, 4096);
            sComb.step(DT);
            const l1 = sComb.getLedger();
            const activeOk =
              sComb.activeRunCount() === 1 &&
              Math.abs(l1.held - expectedTinyHeld) <= 1e-12 &&
              l1.cancelled === 0 &&
              sumRecord(l1.cancelledByMeasure) === 0 &&
              l1.maxImbalance === 0 &&
              l1.diagnostics === 0;

            sComb.cancelAll();
            const l2 = sComb.getLedger();
            const cancelOk =
              sComb.activeRunCount() === 0 &&
              l2.held === 0 &&
              Math.abs(l2.cancelled - expectedTinyHeld) <= 1e-20 &&
              Math.abs((l2.cancelledByMeasure.heat ?? 0) - expectedTinyHeld) <= 1e-20 &&
              l2.maxImbalance === 0 &&
              l2.diagnostics === 0;

            if (!priorOk || !activeOk || !cancelOk) {
              b4Failures.push(
                `${w}:minor02_combined(prior=${priorOk}[imb0=${l0.maxImbalance}],active=${activeOk}[held1=${l1.held},imb1=${l1.maxImbalance}],cancel=${cancelOk}[held2=${l2.held},can2=${l2.cancelled},cbmHeat2=${l2.cancelledByMeasure.heat},imb2=${l2.maxImbalance}])`,
              );
            }
          } finally {
            sComb.dispose();
          }
        }

        b4Parts.push(
          `${w}(iso:${fmtNum(isoHeld)},recast:${fmtNum(recCan)}/${fmtNum(recHeld)},multi+overlap+2e54+2e-35+7split+comb+cbm=exact)`,
        );
      }

      record(
        "B",
        "B4:per-measure-isolation-and-cancel-recast-conservation",
        b4Failures.length === 0,
        b4Failures.length === 0
          ? `4/4 worlds exact scalar held/cancelled + Core cancelledByMeasure (iso + cancel-recast + multi-entry + overlapping delay & Core-LIF + 2**54 + 2**-35 + 7-split + combined 2**54->2**-35): ${b4Parts.join(", ")}`
          : `failed: ${b4Failures.join("; ")}`,
      );
    }

    if (tierBHeldBugs.length > 0) {
      noteFinding(
        "B",
        "BUG",
        "worlds/scenes.ts:buildSceneLedger + worlds/{social,occult}/adapter.ts:getLedger",
        `${tierBHeldBugs.length} active runs violate |inflow - (absorbed + unhandled + held + cancelled)| <= 1e-6*inflow.`,
      );
    }
    if (unexpectedZeroAbs.length > 0) {
      noteFinding(
        "B",
        "BUG",
        `Tier B unexpected zero-absorption presets (${unexpectedZeroAbs.length})`,
        unexpectedZeroAbs.map((x) => `${x.preset.id}[${x.liveness}]`).join(", "),
      );
    }
    if (!zeroAbsGateIndependentOk) {
      noteFinding(
        "B",
        "BUG",
        "Tier B zero-absorption fail-closed gate independence",
        "Finished zero-absorption detection failed independence self-check against causalMetricMaxDelta / extendedDeltas mutation.",
      );
    }

    const tBMs = Math.round(performance.now() - tB0);
    for (const c of checks.filter((x) => x.tier === "B")) {
      console.log(`  [${c.passed ? "PASS" : "FAIL"}] ${c.id}: ${c.detail}`);
    }
    console.log(
      `  Liveness breakdown (${ALL_PRESETS.length} presets in designated primary worlds; ${tierBTotalRuns} live runs): ` +
        `metricDelta=${livenessBuckets["metric-delta"].length}, ` +
        `extendedOnly=${livenessBuckets["extended-only"].length}, ` +
        `armedHold=${livenessBuckets["armed-hold"].length}, ` +
        `absorbedNoDelta=${livenessBuckets["absorbed-no-delta"].length}, ` +
        `allowlistedZeroAbs=${allowlistedZeroAbs.length}, ` +
        `unexpectedZeroAbs=${unexpectedZeroAbs.length}`,
    );
    console.log(`  Tier B elapsed: ${tBMs} ms`);

    /* --------------------------------------------------------------------- */
    /* TIER C — All 8 Real Worlds Matrix Audit                               */
    /* --------------------------------------------------------------------- */
    const tC0 = performance.now();
    console.log("\n[TIER C] All 8 Real Worlds Matrix Audit (Gallery 38 + Composed 25 + Wands 28 + God-Wands 16)");

    const tierCPresets: PresetEntry[] = [
      ...GALLERY_PRESETS,
      ...COMPOSED_PRESETS,
      ...WAND_PRESETS,
      ...GOD_WAND_PRESETS,
    ];
    const tierCSpatial = tierCPresets.filter((p) => p.domain === "spatial");
    const tierCSocial = tierCPresets.filter((p) => p.domain === "social");
    const tierCOccult = tierCPresets.filter((p) => p.domain === "occult");
    const tierCCross = tierCPresets.filter((p) => p.domain === "cross");

    const worldMatrixPlan: Record<WorldName, PresetEntry[]> = {
      rpg: [...tierCSpatial, ...tierCCross],
      rigid2d: [...tierCSpatial],
      sand: [...tierCSpatial],
      kinematic3d: [...tierCSpatial],
      rapier3d: [...tierCSpatial],
      voxel3d: [...tierCSpatial],
      social: [...tierCSocial, ...tierCCross],
      occult: [...tierCOccult, ...tierCCross],
    };

    interface WorldMatrixStats {
      world: WorldName;
      runs: number;
      exceptions: number;
      diagnostics: number;
      lyapunovFails: number;
      unexplainedConserv: number;
      heldBugs: number;
      causalDeltas: number;
      armedHolds: number;
      deadZeroAbs: string[];
      maxImbalance: number;
      ms: number;
    }

    const matrixStats: WorldMatrixStats[] = [];
    const tierCHeldBugs: HeldBugRecord[] = [];

    for (const worldName of WORLD_NAMES) {
      const tw0 = performance.now();
      const list = worldMatrixPlan[worldName];
      const st: WorldMatrixStats = {
        world: worldName,
        runs: 0,
        exceptions: 0,
        diagnostics: 0,
        lyapunovFails: 0,
        unexplainedConserv: 0,
        heldBugs: 0,
        causalDeltas: 0,
        armedHolds: 0,
        deadZeroAbs: [],
        maxImbalance: 0,
        ms: 0,
      };

      for (const preset of list) {
        st.runs++;
        const doc = compiledPresetDocs.get(preset.id)!;
        const graph = compiledPresetGraphs.get(preset.id)!;
        try {
          const run = executePresetInWorld({
            preset,
            doc,
            graph,
            worldName,
            ctx,
            lex: bundle,
            sharedAdapters,
            baselines,
            streamTicks: preset.id === "v1-flamethrower-continuous" ? 30 : undefined,
          });
          if (run.maxImbalance > st.maxImbalance) st.maxImbalance = run.maxImbalance;
          if (run.diagnostics > 0) st.diagnostics++;
          const prevHeldCount = tierCHeldBugs.length;
          const cRes = verifyLedgerConservation(run, tierCHeldBugs);
          if (tierCHeldBugs.length > prevHeldCount) st.heldBugs++;
          if (!cRes.lyapunovOk) st.lyapunovFails++;
          if (cRes.unexplainedError) st.unexplainedConserv++;

          if (run.causalMetricMaxDelta > 1e-6) {
            st.causalDeltas++;
          } else if (run.activeRuns > 0) {
            st.armedHolds++;
          } else if (run.absorbed <= 1e-9) {
            st.deadZeroAbs.push(preset.id);
          }
        } catch (err) {
          st.exceptions++;
          noteFinding("C", "BUG", `${preset.id}@${worldName}`, `exception: ${String(err)}`);
        }
      }

      st.ms = Math.round(performance.now() - tw0);
      matrixStats.push(st);

      const worldOk =
        st.exceptions === 0 &&
        st.diagnostics === 0 &&
        st.lyapunovFails === 0 &&
        st.unexplainedConserv === 0 &&
        st.heldBugs === 0 &&
        st.causalDeltas > 0;

      record(
        "C",
        `C:${worldName}`,
        worldOk,
        `runs=${st.runs}, exc=${st.exceptions}, diag=${st.diagnostics}, lyapFail=${st.lyapunovFails}, unexpl=${st.unexplainedConserv}, heldBugs=${st.heldBugs}, causalDeltas=${st.causalDeltas}/${st.runs}, armed=${st.armedHolds}, deadZeroAbs=${st.deadZeroAbs.length}, maxImb=${st.maxImbalance.toExponential(1)}, ${st.ms}ms`,
      );
    }

    const tCMs = Math.round(performance.now() - tC0);
    for (const c of checks.filter((x) => x.tier === "C")) {
      console.log(`  [${c.passed ? "PASS" : "FAIL"}] ${c.id}: ${c.detail}`);
    }
    console.log(`  Tier C elapsed: ${tCMs} ms (${matrixStats.reduce((a, b) => a + b.runs, 0)} runs)`);

    /* --------------------------------------------------------------------- */
    /* TIER D — Behavioral Contrast & Semantic Invariants                    */
    /* --------------------------------------------------------------------- */
    const tD0 = performance.now();
    console.log("\n[TIER D] Behavioral Contrast & Semantic Invariants");

    // ---- D1: v1-fireball-pulse vs v1-flamethrower-continuous ----
    {
      const fbPreset = PRESET_BY_ID.get("v1-fireball-pulse")!;
      const ftPreset = PRESET_BY_ID.get("v1-flamethrower-continuous")!;
      const fbDoc = compiledPresetDocs.get(fbPreset.id)!;
      const ftDoc = compiledPresetDocs.get(ftPreset.id)!;
      const fbGraph = compiledPresetGraphs.get(fbPreset.id)!;
      const ftGraph = compiledPresetGraphs.get(ftPreset.id)!;

      // Structural LIF check (recursive across direct nodes and nested subgraphs)
      const fbHasLif = hasLifNode(fbDoc);
      const ftHasLif = hasLifNode(ftDoc);

      // Direct ogmr.dll outChannelOpen FlowKind probe
      const probeFlowKinds = (graph: Graph): FlowKindValue[] => {
        const seen: FlowKindValue[] = [];
        const projConceptId = bundle.conceptIds.projectile;
        using ab = new AdapterBuilder<{ supplied: boolean }>(ctx);
        ab.setInChannelOpen((_w, info, openCtx) => {
          openCtx.setOutLocus(info.inLocus);
        });
        ab.setInChannelStep((w, info, inCtx) => {
          if (!w.supplied && info.dTau > 0 && info.budget > 0) {
            inCtx.supply(Math.min(100, info.budget));
            w.supplied = true;
          } else if (w.supplied) {
            inCtx.close();
          }
        });
        ab.setInChannelClose(() => {});
        ab.setOutChannelOpen((_w, info, openCtx) => {
          if (info.conceptId === projConceptId) {
            seen.push(info.flowKind);
            if (info.flowKind === FlowKind.PULSE) openCtx.setBandwidth(10);
          }
          openCtx.setOutLocus(info.inLocus);
        });
        ab.setOutChannelStream((_w, info, outCtx) => {
          if (outCtx) {
            outCtx.consume(info.budget);
            outCtx.close();
          }
        });
        ab.setOutChannelPulse((_w, info, outCtx) => {
          if (outCtx) outCtx.consume(info.budget);
        });
        ab.setOutChannelClose(() => {});
        ab.setMergeLoci((_w, entries, sink) => {
          if (entries.length === 0) return false;
          sink.write(entries[0]!.locus);
          return true;
        });
        ab.setDiagnostic(() => {});
        using adp = ab.build();
        const state = { supplied: false };
        using ex = new Execution(graph, adp, {
          initialLocus: encodeLocus({
            kind: "spatial",
            pos: [0, 0, 0],
            forward: [1, 0, 0],
            normal: [0, 0, 1],
          }),
          stepMode: StepMode.FIXED,
        });
        for (let i = 0; i < 6 && ex.getState() === ExecutionState.ACTIVE; i++) {
          ex.step(DT, state);
        }
        return seen;
      };

      const fbFlows = probeFlowKinds(fbGraph);
      const ftFlows = probeFlowKinds(ftGraph);

      const fbRun = executePresetInWorld({
        preset: fbPreset,
        doc: fbDoc,
        graph: fbGraph,
        worldName: "rpg",
        ctx,
        lex: bundle,
        sharedAdapters,
        baselines,
      });
      const ftRun = executePresetInWorld({
        preset: ftPreset,
        doc: ftDoc,
        graph: ftGraph,
        worldName: "rpg",
        ctx,
        lex: bundle,
        sharedAdapters,
        baselines,
        streamTicks: 30,
      });

      const fbBurn = fbRun.causalMetricDeltas.totalBurn ?? 0;
      const ftBurn = ftRun.causalMetricDeltas.totalBurn ?? 0;
      const fbHp = fbRun.causalMetricDeltas.goblinHp ?? 0;
      const ftHp = ftRun.causalMetricDeltas.goblinHp ?? 0;
      const tol = 1e-4;

      const ok =
        fbHasLif &&
        !ftHasLif &&
        fbFlows.includes(FlowKind.PULSE) &&
        !fbFlows.includes(FlowKind.CONTINUOUS) &&
        ftFlows.includes(FlowKind.CONTINUOUS) &&
        !ftFlows.includes(FlowKind.PULSE) &&
        fbBurn > 1 &&
        ftBurn > 1 &&
        fbHp < -1 &&
        ftHp < -1 &&
        fbRun.diagnostics === 0 &&
        ftRun.diagnostics === 0 &&
        Math.abs(fbRun.scalarDiff) <= tol &&
        Math.abs(ftRun.scalarDiff) <= tol &&
        fbRun.maxImbalance <= tol &&
        ftRun.maxImbalance <= tol;

      record(
        "D",
        "D1:fireball-pulse-vs-flamethrower-continuous",
        ok,
        `fireball(flow=[${fbFlows.join(",")}], LIF=${fbHasLif}, hp=${fmtNum(fbHp)}, burn=+${fmtNum(fbBurn)}, diff=${fbRun.scalarDiff.toExponential(1)}) vs flamethrower(flow=[${ftFlows.join(",")}], LIF=${ftHasLif}, hp=${fmtNum(ftHp)}, burn=+${fmtNum(ftBurn)}, diff=${ftRun.scalarDiff.toExponential(1)})`,
      );
    }

    // ---- D2: Plain Fireball 0% MatchSpill across ALL 6 spatial worlds ----
    {
      const plainDoc = makeBoltGraph({
        id: "audit:plain-kinetic-fireball",
        entryMeasure: "kinetic",
        carrierMeasure: "kinetic",
        effects: [eff("kinetic", 1)],
        burstRadius: 2.0,
      });
      using plainGraph = compileGraphDoc(bundle.lexicon, plainDoc);
      const dummyPreset: PresetEntry = {
        id: "audit:plain-kinetic-fireball",
        kind: "fixture",
        title: "plain-kinetic-fireball",
        what: "same-measure kinetic bolt with 0% MatchSpill",
        domain: "spatial",
        group: "fixture",
        graph: () => plainDoc,
      };

      const failures: string[] = [];
      const details: string[] = [];
      for (const w of SPATIAL_WORLDS) {
        const run = executePresetInWorld({
          preset: dummyPreset,
          doc: plainDoc,
          graph: plainGraph,
          worldName: w,
          ctx,
          lex: bundle,
          sharedAdapters,
          baselines,
        });
        const tol = 1e-6 * Math.max(1, run.inflow);
        const wOk =
          run.diagnostics === 0 &&
          run.activeRuns === 0 &&
          run.unhandled <= 1e-9 &&
          Math.abs(run.absorbed - run.inflow) <= tol &&
          run.causalMetricMaxDelta > 1e-6;
        details.push(
          `${w}(abs=${fmtNum(run.absorbed)}/${fmtNum(run.inflow)},unh=${run.unhandled.toExponential(1)},d=${fmtNum(run.causalMetricMaxDelta)})`,
        );
        if (!wOk) failures.push(w);
      }

      record(
        "D",
        "D2:plain-fireball-zero-match-spill-6-worlds",
        failures.length === 0,
        failures.length === 0
          ? `6/6 worlds 0% MatchSpill: ${details.join(", ")}`
          : `failed in [${failures.join(", ")}]: ${details.join(", ")}`,
      );
    }

    // ---- D3: contact(IMPACT) vs contact(EXPIRE) vs contact(PIERCE) vs contact(BOUNCE) ----
    {
      const runContactProbe = (
        presetId: string,
        worldName: WorldName,
        aim: string,
        setup?: (scene: Scene) => void,
      ) => {
        const graph = compiledPresetGraphs.get(presetId)!;
        const scene = createScene(worldName, ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          setup?.(scene);
          const before = scene.metrics();
          scene.cast(graph, 100, { preset: aim });
          const labels = new Set<string>();
          let ticks = 0;
          for (let i = 0; i < MAX_TICKS; i++) {
            scene.step(DT);
            ticks = i + 1;
            for (const r of scene.getRipples()) {
              if (r.label) labels.add(`${r.kind}:${r.label}`);
            }
            if (ticks >= MIN_TICKS && scene.activeRunCount() === 0) break;
          }
          const after = scene.metrics();
          const ledger = scene.getLedger();
          const spawns = scene.getEvents().filter((e) => e.type === "spawn").length;
          return {
            labels,
            spawns,
            diagnostics: ledger.diagnostics,
            maxImbalance: ledger.maxImbalance,
            rawDelta: diffMetrics(after, before),
            world: scene.world,
          };
        } finally {
          scene.dispose();
        }
      };

      // IMPACT vs non-IMPACT in both kinematic3d AND rpg
      const trigAhead = runContactProbe("wand:trigger", "kinematic3d", "ahead");
      const trigOpen = runContactProbe("wand:trigger", "kinematic3d", "open");
      const trigRpgAhead = runContactProbe("wand:trigger", "rpg", "ahead");
      const trigRpgOpen = runContactProbe("wand:trigger", "rpg", "open");

      // EXPIRE vs non-EXPIRE in both kinematic3d AND rpg
      const expAhead = runContactProbe("wand:expiry", "kinematic3d", "ahead");
      const expOpen = runContactProbe("wand:expiry", "kinematic3d", "open");
      const expRpgAhead = runContactProbe("wand:expiry", "rpg", "ahead");
      const expRpgOpen = runContactProbe("wand:expiry", "rpg", "open");

      // PIERCE multi-target in rpg (line up 3 goblins along y=6)
      const pierceScene = createScene("rpg", ctx, bundle, { ...sharedAdapters, seed: 1 });
      let pierceDamagedCount = 0;
      let pierceHasLabel = false;
      let pierceDiag = 0;
      try {
        pierceScene.act("spawn-goblin", { x: 6, y: 6 });
        pierceScene.act("spawn-goblin", { x: 8, y: 6 });
        const rpgW = pierceScene.world as RpgWorld;
        const hpBefore = new Map(
          rpgW.entities.filter((e) => e.team === 2).map((e) => [e.id, e.hp]),
        );
        pierceScene.cast(compiledPresetGraphs.get("wand:pierce")!, 100, { preset: "ahead" });
        for (let i = 0; i < MAX_TICKS; i++) {
          pierceScene.step(DT);
          if (pierceScene.getRipples().some((r) => r.label === "pierce")) pierceHasLabel = true;
          if (i >= 2 && pierceScene.activeRunCount() === 0) break;
        }
        pierceDamagedCount = rpgW.entities.filter(
          (e) => e.team === 2 && e.hp < (hpBefore.get(e.id) ?? e.hp),
        ).length;
        pierceDiag = pierceScene.getLedger().diagnostics;
      } finally {
        pierceScene.dispose();
      }

      // BOUNCE per-bounce trigger in rigid2d with floor aim
      const bounceRun = runContactProbe("wand:bounce", "rigid2d", "floor");
      const bouncyRun = runContactProbe("wand:bouncy", "rigid2d", "floor");

      // NEGATIVE collision-kind discrimination tests:
      // - PIERCE must emit 0 `match:pierce` on open miss (rpg/open) and surface-only hit (rigid2d/floor)
      const pierceRpgOpen = runContactProbe("wand:pierce", "rpg", "open");
      const pierceRigidFloor = runContactProbe("wand:pierce", "rigid2d", "floor");
      // - BOUNCE must emit 0 `match:bounce` on body-only hits (rpg/ahead, kinematic3d/ahead, rapier3d/ahead)
      const bounceRpgAhead = runContactProbe("wand:bounce", "rpg", "ahead");
      const bounceKinAhead = runContactProbe("wand:bounce", "kinematic3d", "ahead");
      const bounceRapierAhead = runContactProbe("wand:bounce", "rapier3d", "ahead");

      const impactOk =
        trigAhead.labels.has("match:impact") &&
        trigAhead.spawns >= 2 &&
        !trigOpen.labels.has("match:impact") &&
        trigOpen.spawns === 1 &&
        trigRpgAhead.labels.has("match:impact") &&
        trigRpgAhead.spawns >= 2 &&
        !trigRpgOpen.labels.has("match:impact") &&
        trigRpgOpen.spawns === 1;
      const expireOk =
        expOpen.labels.has("fire:expire") &&
        !expAhead.labels.has("fire:expire") &&
        expRpgOpen.labels.has("fire:expire") &&
        !expRpgAhead.labels.has("fire:expire");
      const pierceOk = pierceHasLabel && pierceDamagedCount >= 3 && pierceDiag === 0;
      const bounceOk =
        bounceRun.labels.has("match:bounce") &&
        bouncyRun.labels.has("match:bounce") &&
        bounceRun.diagnostics === 0 &&
        bouncyRun.diagnostics === 0;
      const negativeDiscriminationOk =
        !pierceRpgOpen.labels.has("match:pierce") &&
        pierceRpgOpen.diagnostics === 0 &&
        !pierceRigidFloor.labels.has("match:pierce") &&
        pierceRigidFloor.diagnostics === 0 &&
        !bounceRpgAhead.labels.has("match:bounce") &&
        bounceRpgAhead.diagnostics === 0 &&
        !bounceKinAhead.labels.has("match:bounce") &&
        bounceKinAhead.diagnostics === 0 &&
        !bounceRapierAhead.labels.has("match:bounce") &&
        bounceRapierAhead.diagnostics === 0;

      record(
        "D",
        "D3:contact-impact-expire-pierce-bounce",
        impactOk && expireOk && pierceOk && bounceOk && negativeDiscriminationOk,
        `IMPACT(kin3d ahead=${trigAhead.labels.has("match:impact")}/open=${trigOpen.labels.has("match:impact")}, rpg ahead=${trigRpgAhead.labels.has("match:impact")}/open=${trigRpgOpen.labels.has("match:impact")}), EXPIRE(kin3d open=${expOpen.labels.has("fire:expire")}/ahead=${expAhead.labels.has("fire:expire")}, rpg open=${expRpgOpen.labels.has("fire:expire")}/ahead=${expRpgAhead.labels.has("fire:expire")}), PIERCE(pos=${pierceDamagedCount} hits, neg: rpg/open=${pierceRpgOpen.labels.has("match:pierce")}, rigid2d/floor=${pierceRigidFloor.labels.has("match:pierce")}), BOUNCE(pos: floor=${bounceRun.labels.has("match:bounce")}/${bouncyRun.labels.has("match:bounce")}, neg: rpg/kin/rapier ahead=${bounceRpgAhead.labels.has("match:bounce")}/${bounceKinAhead.labels.has("match:bounce")}/${bounceRapierAhead.labels.has("match:bounce")})`,
      );
    }

    // ---- D4: Wet-crit contrast (wand:crit-on-wet & v1-frostfire-wet-sensor) ----
    {
      const runWetContrast = (
        presetId: string,
        opts: { puddle?: boolean; preSteps?: number; stage?: boolean },
      ) => {
        const graph = compiledPresetGraphs.get(presetId)!;
        const scene = createScene("rpg", ctx, bundle, {
          ...sharedAdapters,
          stage: Boolean(opts.stage),
          seed: 1,
        });
        try {
          if (opts.puddle) scene.act("add-puddle");
          for (let i = 0; i < (opts.preSteps ?? 0); i++) scene.step(DT);
          const before = scene.metrics();
          scene.cast(graph, 100);
          for (let i = 0; i < MAX_TICKS; i++) {
            scene.step(DT);
            if (i >= 2 && scene.activeRunCount() === 0) break;
          }
          const after = scene.metrics();
          const ledger = scene.getLedger();
          const sensorMatched = scene
            .getEvents()
            .some((e) => e.type === "sensor" && e.detail.includes("wet"));
          return {
            hpDelta: (after.goblinHp ?? 0) - (before.goblinHp ?? 0),
            elecAbs: ledger.absorbed.electricity ?? 0,
            heatAbs: ledger.absorbed.heat ?? 0,
            frostAbs: ledger.absorbed.frost ?? 0,
            sensorMatched,
            diagnostics: ledger.diagnostics,
          };
        } finally {
          scene.dispose();
        }
      };

      // Compare dry vs add-puddle (after 60 ticks so advancing goblins step into the puddle at x=7)
      const wandDry = runWetContrast("wand:crit-on-wet", { puddle: false, preSteps: 60 });
      const wandPuddle = runWetContrast("wand:crit-on-wet", { puddle: true, preSteps: 60 });
      const wandPuddleImmediate = runWetContrast("wand:crit-on-wet", { puddle: true, preSteps: 0 });

      // Compare v1-frostfire-wet-sensor dry (stage=false) vs wet ally in range (stage=true)
      const ffDry = runWetContrast("v1-frostfire-wet-sensor", { stage: false });
      const ffWet = runWetContrast("v1-frostfire-wet-sensor", { stage: true });

      const wandContrastOk =
        !wandDry.sensorMatched &&
        wandPuddle.sensorMatched &&
        wandDry.hpDelta < -1 &&
        wandPuddle.elecAbs > 10 &&
        wandDry.elecAbs === 0 &&
        wandPuddle.hpDelta < wandDry.hpDelta - 20 &&
        wandDry.diagnostics === 0 &&
        wandPuddle.diagnostics === 0;

      const ffContrastOk =
        !ffDry.sensorMatched &&
        ffWet.sensorMatched &&
        ffDry.elecAbs === 0 &&
        ffWet.elecAbs > 10 &&
        ffDry.heatAbs > ffWet.heatAbs + 10 &&
        ffDry.diagnostics === 0 &&
        ffWet.diagnostics === 0;

      if (!wandPuddleImmediate.sensorMatched) {
        noteFinding(
          "D",
          "NOTE",
          "wand:crit-on-wet + add-puddle timing",
          `Immediate cast after add-puddle (preSteps=0) hits the goblin at x=10 before it steps onto the puddle at x=7; after 2s advance (preSteps=60), contrast is clear: dry REST fallback hpDelta=${fmtNum(wandDry.hpDelta)} (elec=0) vs wet-crit hpDelta=${fmtNum(wandPuddle.hpDelta)} (elec=${fmtNum(wandPuddle.elecAbs)}).`,
        );
      }

      record(
        "D",
        "D4:wet-crit-dry-vs-puddle-contrast",
        wandContrastOk && ffContrastOk,
        `wand:crit-on-wet(dry: hp=${fmtNum(wandDry.hpDelta)}, elec=${fmtNum(wandDry.elecAbs)} | add-puddle@2s: hp=${fmtNum(wandPuddle.hpDelta)}, elec=${fmtNum(wandPuddle.elecAbs)}, matched=${wandPuddle.sensorMatched}); v1-frostfire(dry: elec=${fmtNum(ffDry.elecAbs)}, heat=${fmtNum(ffDry.heatAbs)} | wet-stage: elec=${fmtNum(ffWet.elecAbs)}, heat=${fmtNum(ffWet.heatAbs)}, matched=${ffWet.sensorMatched})`,
      );
    }

    // ---- D5: Reversible shield natural drain/shatter vs cancelAll() ----
    {
      const shieldIds = ["v1-reversible-arcane-shield", "composed:shatter-recoil-aegis"] as const;
      const parts: string[] = [];
      let allShieldOk = true;

      for (const sid of shieldIds) {
        const graph = compiledPresetGraphs.get(sid)!;

        // 1. Natural run until shatter / depletion (up to 300 ticks = 10s)
        let natActive = -1;
        let natDiag = 0;
        let natImb = 0;
        let natRecoilKin = 0;
        let natRevokedByWorld = false;
        let natZeroCancel = false;
        const sNat = createScene("rpg", ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          sNat.cast(graph, 100);
          for (let i = 0; i < 300; i++) {
            sNat.step(DT);
            if (i >= 2 && sNat.activeRunCount() === 0) break;
          }
          natActive = sNat.activeRunCount();
          const l = sNat.getLedger();
          natDiag = l.diagnostics;
          natImb = l.maxImbalance;
          natRecoilKin = l.absorbed.kinetic ?? 0;
          natRevokedByWorld = sNat.getEvents().some((e) => e.detail.includes("reason=1"));
          natZeroCancel = l.cancelled === 0 && sumRecord(l.cancelledByMeasure) === 0;
        } finally {
          sNat.dispose();
        }

        // 2. Early cancelAll() after 0.5s (15 ticks) — clean zero-recoil teardown!
        let canActiveBefore = 0;
        let canModsBefore = 0;
        let canActiveAfter = -1;
        let canModsAfter = -1;
        let canDiag = 0;
        let canImb = 0;
        let canRecoilKin = 0;
        let canCancelledSum = 0;
        let canCancelledShield = 0;
        let canRevokedCancelled = false;
        let canExactConserv = false;
        const sCan = createScene("rpg", ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          sCan.cast(graph, 100);
          for (let i = 0; i < 15; i++) sCan.step(DT);
          canActiveBefore = sCan.activeRunCount();
          canModsBefore = sCan.getView().modifiers.length;
          sCan.cancelAll();
          canActiveAfter = sCan.activeRunCount();
          canModsAfter = sCan.getView().modifiers.length;
          const l = sCan.getLedger();
          canDiag = l.diagnostics;
          canImb = l.maxImbalance;
          canRecoilKin = l.absorbed.kinetic ?? 0;
          canCancelledSum = l.cancelled;
          canCancelledShield = l.cancelledByMeasure.shield ?? 0;
          canRevokedCancelled = sCan.getEvents().some((e) => e.detail.includes("reason=2"));
          const inf = sumRecord(l.inflow);
          const tol = CONSERVATION_REL_TOL * Math.max(1, inf);
          const rhs =
            sumRecord(l.absorbed) +
            sumRecord(l.unhandled) +
            l.held +
            canCancelledSum;
          canExactConserv =
            typeof l.held === "number" &&
            typeof l.cancelled === "number" &&
            Math.abs(inf - rhs) <= tol &&
            canCancelledSum > 50 &&
            canCancelledShield > 50 &&
            (l.cancelledByMeasure.kinetic ?? 0) === 0 &&
            Math.abs(sumRecord(l.cancelledByMeasure) - canCancelledSum) <= tol &&
            l.held <= 1e-9;
        } finally {
          sCan.dispose();
        }

        const ok =
          natActive === 0 &&
          natDiag === 0 &&
          natImb <= 1e-4 &&
          natRecoilKin > 1 &&
          natRevokedByWorld &&
          natZeroCancel &&
          canActiveBefore === 1 &&
          canModsBefore === 1 &&
          canActiveAfter === 0 &&
          canModsAfter === 0 &&
          canDiag === 0 &&
          canImb <= 1e-4 &&
          canRecoilKin === 0 &&
          canRevokedCancelled &&
          canExactConserv;

        if (!ok) allShieldOk = false;
        parts.push(
          `${sid}(nat: recoilKin=${fmtNum(natRecoilKin)}, reason1=${natRevokedByWorld} | cancel: mods ${canModsBefore}->${canModsAfter}, active ${canActiveBefore}->${canActiveAfter}, recoilKin=${fmtNum(canRecoilKin)}, cancelled=${fmtNum(canCancelledSum)}, cbm.shield=${fmtNum(canCancelledShield)}, reason2=${canRevokedCancelled})`,
        );
      }

      record("D", "D5:reversible-shield-natural-vs-cancelAll", allShieldOk, parts.join("; "));
    }

    // ---- D6: All 12 brand-new v1.0 Composed combos (explicit branch probes for ALL 12/12) ----
    {
      const comboIssues: string[] = [];
      const comboBehavioralDefects: string[] = [];
      let comboPass = 0;

      interface DetailedComboRun {
        ticks: number;
        active: number;
        inflow: number;
        absorbed: Record<string, number>;
        unhandled: Record<string, number>;
        held: number;
        cancelled: number;
        diagnostics: number;
        maxImbalance: number;
        scalarDiff: number;
        streamByConcept: Record<string, number>;
        pulseByMeasure: Record<string, number>;
        events: Array<{ type: string; detail: string }>;
        hpDelta: number;
        allyDelta: number;
        rippleCount: number;
      }

      const runComboProbe = (
        graph: Graph,
        opts: { world?: WorldName; stage?: boolean; budget?: number; maxTicks?: number } = {},
      ): DetailedComboRun => {
        const w = opts.world ?? "rpg";
        const maxTicks = opts.maxTicks ?? MAX_TICKS;
        const s = createScene(w, ctx, bundle, {
          ...sharedAdapters,
          stage: opts.stage ?? true,
          seed: 1,
        });
        try {
          const before = s.metrics();
          s.cast(graph, opts.budget ?? 100);
          const streamByConcept: Record<string, number> = {};
          const pulseByMeasure: Record<string, number> = {};
          let ticks = 0;
          for (let i = 0; i < maxTicks; i++) {
            s.step(DT);
            ticks = i + 1;
            for (const pl of s.getPulses()) {
              if (pl.kind === "stream" && pl.concept) {
                streamByConcept[pl.concept] = (streamByConcept[pl.concept] ?? 0) + 1;
              }
              if (pl.kind === "pulse" && pl.concept) {
                pulseByMeasure[pl.measure] = (pulseByMeasure[pl.measure] ?? 0) + 1;
              }
            }
            if (ticks >= MIN_TICKS && s.activeRunCount() === 0) break;
          }
          const after = s.metrics();
          const l = s.getLedger();
          const inf = sumRecord(l.inflow);
          const rhs =
            sumRecord(l.absorbed) +
            sumRecord(l.unhandled) +
            l.held +
            l.cancelled;
          return {
            ticks,
            active: s.activeRunCount(),
            inflow: inf,
            absorbed: l.absorbed,
            unhandled: l.unhandled,
            held: l.held,
            cancelled: l.cancelled,
            diagnostics: l.diagnostics,
            maxImbalance: l.maxImbalance,
            scalarDiff: inf - rhs,
            streamByConcept,
            pulseByMeasure,
            events: s.getEvents().map((e) => ({ type: e.type, detail: e.detail })),
            hpDelta: (after.goblinHp ?? 0) - (before.goblinHp ?? 0),
            allyDelta: (after.allyHp ?? 0) - (before.allyHp ?? 0),
            rippleCount: s.getRipples().length,
          };
        } finally {
          s.dispose();
        }
      };

      const assertBranch = (cid: string, ok: boolean, detail: string): void => {
        if (!ok) {
          comboBehavioralDefects.push(`${cid}: ${detail}`);
          noteFinding("D", "BUG", cid, detail);
        }
      };

      for (const cid of V1_NEW_COMPOSED_IDS) {
        const preset = PRESET_BY_ID.get(cid);
        if (!preset) {
          comboIssues.push(`${cid}: missing from PRESET_BY_ID`);
          continue;
        }
        const graph = compiledPresetGraphs.get(cid)!;
        const maxTicks = cid === "composed:orbiting-frost-battery" ? 180 : MAX_TICKS;
        const r = runComboProbe(graph, { world: "rpg", stage: true, budget: 100, maxTicks });

        const tol = CONSERVATION_REL_TOL * Math.max(1, r.inflow);
        const coreOk =
          r.diagnostics === 0 &&
          r.inflow > 0 &&
          r.maxImbalance <= tol &&
          Math.abs(r.scalarDiff) <= tol;

        if (!coreOk) {
          comboIssues.push(
            `${cid}(diag=${r.diagnostics}, imb=${r.maxImbalance}, diff=${r.scalarDiff.toExponential(1)})`,
          );
        } else {
          comboPass++;
        }

        const abs = (m: string): number => r.absorbed[m] ?? 0;
        const str = (c: string): number => r.streamByConcept[c] ?? 0;
        const pls = (m: string): number => r.pulseByMeasure[m] ?? 0;
        const countEvents = (type: string, substr: string): number =>
          r.events.filter((e) => e.type === type && e.detail.includes(substr)).length;

        switch (cid) {
          case "composed:finite-pipe-capacitor":
            assertBranch(
              cid,
              str("emit") >= 40 && abs("heat") > 10 && abs("radiance") > 5 && r.hpDelta < -10,
              `expected B=25 metered steady beam (emitStreams>=40, heat>10, radiance>5, hpD<-10), got emitStreams=${str("emit")}, heat=${fmtNum(abs("heat"))}, rad=${fmtNum(abs("radiance"))}, hpD=${fmtNum(r.hpDelta)}`,
            );
            break;

          case "composed:dual-mode-fire-lance": {
            const jetOpened = countEvents("open", "jet(heat)") >= 1;
            const pulseSpawned = countEvents("spawn", "projectile(heat)") >= 1;
            const restBlast = pls("kinetic") >= 1 && pls("heat") >= 1 && abs("kinetic") > 5;
            assertBranch(
              cid,
              jetOpened && pulseSpawned && restBlast && r.hpDelta < -5,
              `expected BOTH continuous jet AND LIF(45) PULSE projectile + REST blast at budget=100, got jet=${jetOpened}, pulse=${pulseSpawned}, restBlast=${restBlast}, kin=${fmtNum(abs("kinetic"))}, hpD=${fmtNum(r.hpDelta)}`,
            );
            break;
          }

          case "composed:beam-splitter-prism":
            assertBranch(
              cid,
              abs("heat") > 10 &&
                abs("frost") > 10 &&
                abs("electricity") > 10 &&
                abs("radiance") > 10 &&
                str("emit") >= 40 &&
                r.hpDelta < -15,
              `expected all 4 spectral APSP beams >10 each, got heat=${fmtNum(abs("heat"))}, frost=${fmtNum(abs("frost"))}, elec=${fmtNum(abs("electricity"))}, rad=${fmtNum(abs("radiance"))}, hpD=${fmtNum(r.hpDelta)}`,
            );
            break;

          case "composed:contractive-echo-resonator": {
            const elecSpawns = countEvents("spawn", "projectile(electricity)");
            const radSpawns = countEvents("spawn", "projectile(radiance)");
            assertBranch(
              cid,
              elecSpawns >= 5 &&
                radSpawns >= 5 &&
                pls("electricity") >= 5 &&
                pls("radiance") >= 5 &&
                r.active === 0,
              `expected alternating cyclic REST echoes (>=5 each, clean termination), got elecSpawns=${elecSpawns}, radSpawns=${radSpawns}, plsElec=${pls("electricity")}, plsRad=${pls("radiance")}, active=${r.active}`,
            );
            break;
          }

          case "composed:sealed-minefield-network": {
            const lobs = countEvents("spawn", "projectile(kinetic)");
            const armed = countEvents("sensor", "armed gate(proximity)");
            assertBranch(
              cid,
              lobs >= 3 && armed >= 3 && pls("kinetic") >= 3 && pls("cohesion") >= 3 && r.hpDelta < -5,
              `expected 3 lobs + 3 sealed proximity mines + cascading blasts, got lobs=${lobs}, armed=${armed}, plsKin=${pls("kinetic")}, plsCoh=${pls("cohesion")}, hpD=${fmtNum(r.hpDelta)}`,
            );
            break;
          }

          case "composed:shatter-recoil-aegis": {
            const opened = countEvents("modulate", "open shield") >= 1;
            const shattered = countEvents("modulate", "shattered") >= 1;
            const revoked = countEvents("modulate", "reason=1") >= 1;
            assertBranch(
              cid,
              opened &&
                shattered &&
                revoked &&
                abs("healing") > 0 &&
                r.allyDelta > 0 &&
                pls("kinetic") >= 1 &&
                pls("cohesion") >= 1,
              `expected shield open + FLOW healing + shatter recoil + reason=1 revoke, got open=${opened}, shat=${shattered}, rev=${revoked}, heal=${fmtNum(abs("healing"))}, allyD=${fmtNum(r.allyDelta)}, plsKin=${pls("kinetic")}, plsCoh=${pls("cohesion")}`,
            );
            break;
          }

          case "composed:wet-crit-lightning-storm": {
            const douseLob = countEvents("spawn", "projectile(liquid)") >= 1;
            const delayFired = countEvents("delay", "fired") >= 1;
            const wetMatched = countEvents("sensor", "sensor(wet) matched") >= 1;
            const forkedBolts = countEvents("spawn", "projectile(electricity)");
            assertBranch(
              cid,
              douseLob &&
                delayFired &&
                wetMatched &&
                forkedBolts >= 2 &&
                abs("liquid") > 10 &&
                abs("electricity") > 5 &&
                r.hpDelta < -0.5,
              `expected water lob -> delay -> sensor(wet) -> >=2 electricity bolts + damage, got lob=${douseLob}, delay=${delayFired}, wet=${wetMatched}, bolts=${forkedBolts}, elec=${fmtNum(abs("electricity"))}, hpD=${fmtNum(r.hpDelta)}`,
            );
            break;
          }

          case "composed:orbiting-frost-battery":
            assertBranch(
              cid,
              str("periodic") >= 1 &&
                abs("frost") > 0 &&
                pls("heat") >= 1 &&
                pls("kinetic") >= 1 &&
                abs("kinetic") > 5 &&
                r.hpDelta < -5 &&
                r.active === 0,
              `expected FLOW orbiting frost satellite + B=20 LIF(50) thermal nova finisher, got periodicStr=${str("periodic")}, frost=${fmtNum(abs("frost"))}, plsHeat=${pls("heat")}, plsKin=${pls("kinetic")}, kin=${fmtNum(abs("kinetic"))}, hpD=${fmtNum(r.hpDelta)}, active=${r.active}`,
            );
            break;

          case "composed:leaky-lif-metronome": {
            const rMulti = runComboProbe(graph, { world: "rpg", stage: true, budget: 250, maxTicks: 180 });
            const multiPulses = rMulti.pulseByMeasure.kinetic ?? 0;
            assertBranch(
              cid,
              pls("kinetic") >= 1 &&
                pls("radiance") >= 1 &&
                abs("kinetic") > 10 &&
                abs("radiance") > 5 &&
                r.hpDelta < -5 &&
                multiPulses >= 2 &&
                rMulti.diagnostics === 0,
              `expected LINE kinetic+radiance pulse at budget=100 and >=2 rhythmic pulses at budget=250, got plsKin=${pls("kinetic")}, plsRad=${pls("radiance")}, kin=${fmtNum(abs("kinetic"))}, hpD=${fmtNum(r.hpDelta)}, multiPulses@250=${multiPulses}`,
            );
            break;
          }

          case "composed:three-world-alchemical-chain": {
            const doc = compiledPresetDocs.get(cid)!;
            const socRun = executePresetInWorld({
              preset,
              doc,
              graph,
              worldName: "social",
              ctx,
              lex: bundle,
              sharedAdapters,
              baselines,
            });
            const occRun = executePresetInWorld({
              preset,
              doc,
              graph,
              worldName: "occult",
              ctx,
              lex: bundle,
              sharedAdapters,
              baselines,
            });
            assertBranch(
              cid,
              abs("heat") > 5 &&
                abs("radiance") > 1 &&
                abs("omen") > 0.5 &&
                abs("fear") > 1 &&
                r.hpDelta < -5 &&
                socRun.causalMetricMaxDelta > 1e-6 &&
                socRun.diagnostics === 0 &&
                occRun.causalMetricMaxDelta > 1e-6 &&
                occRun.diagnostics === 0,
              `expected 3-domain APSP delivery (rpg heat/rad/omen/fear + social & occult causal deltas), got rpg(heat=${fmtNum(abs("heat"))},omen=${fmtNum(abs("omen"))},fear=${fmtNum(abs("fear"))},hpD=${fmtNum(r.hpDelta)}), socialD=${fmtNum(socRun.causalMetricMaxDelta)}, occultD=${fmtNum(occRun.causalMetricMaxDelta)}`,
            );
            break;
          }

          case "composed:coincidence-dual-ritual": {
            const heatWing = countEvents("spawn", "projectile(heat)") >= 1;
            const frostWing = countEvents("spawn", "projectile(frost)") >= 1;
            assertBranch(
              cid,
              heatWing &&
                frostWing &&
                pls("kinetic") >= 1 &&
                pls("radiance") >= 1 &&
                pls("cohesion") >= 1 &&
                abs("kinetic") > 10 &&
                r.hpDelta < -10,
              `expected dual heat+frost homing wings -> LIF(50) mergeLoci surge, got heatWing=${heatWing}, frostWing=${frostWing}, plsKin=${pls("kinetic")}, plsRad=${pls("radiance")}, plsCoh=${pls("cohesion")}, kin=${fmtNum(abs("kinetic"))}, hpD=${fmtNum(r.hpDelta)}`,
            );
            break;
          }

          case "composed:vortex-implosion-cascade": {
            const lobSpawn = countEvents("spawn", "projectile(mana)") >= 1;
            const gravOpen = countEvents("modulate", "open gravity") >= 1;
            const delayArmed = countEvents("delay", "armed") >= 1;
            const delayFired = countEvents("delay", "fired") >= 1;
            assertBranch(
              cid,
              lobSpawn &&
                gravOpen &&
                delayArmed &&
                delayFired &&
                pls("kinetic") >= 1 &&
                pls("heat") >= 1 &&
                abs("kinetic") > 15 &&
                abs("heat") > 10 &&
                r.hpDelta < -5,
              `expected lob + gravity modulate + delay(0.6) -> radial kinetic+heat implosion, got lob=${lobSpawn}, grav=${gravOpen}, dArm=${delayArmed}, dFire=${delayFired}, kin=${fmtNum(abs("kinetic"))}, heat=${fmtNum(abs("heat"))}, hpD=${fmtNum(r.hpDelta)}`,
            );
            break;
          }
        }
      }

      record(
        "D",
        "D6:all-12-new-v1-composed-combos-core-execution",
        comboIssues.length === 0 && comboPass === 12,
        `${comboPass}/12 executed cleanly with 0 diagnostics and exact scalar conservation` +
          (comboIssues.length > 0 ? ` [issues: ${comboIssues.join("; ")}]` : ""),
      );

      record(
        "D",
        "D6:all-12-new-v1-composed-combos-full-branch-activation",
        comboBehavioralDefects.length === 0,
        comboBehavioralDefects.length === 0
          ? "12/12 passed dedicated multi-branch/concept/measure activation probes at default budget=100"
          : `${comboBehavioralDefects.length} behavioral branch defect(s): ${comboBehavioralDefects.join(" | ")}`,
      );
    }

    // ---- D7: 0D Purity (social & occult) ----
    {
      const zeroDPresets = GALLERY_PRESETS.filter(
        (p) => p.domain === "social" || p.domain === "occult",
      );
      const reactiveWardId = "social-panic-crackdown";
      const directZeroDPresets = zeroDPresets.filter((p) => p.id !== reactiveWardId);
      let posViolations = 0;
      let diagErrors = 0;
      const zeroDirectCausalIds: string[] = [];
      const deltaSummaries: string[] = [];

      let calmWardActiveRuns = 0;
      let calmWardActiveGates = 0;
      let calmWardMaxDelta = 0;
      let scandalWardMaxDelta = 0;
      let scandalWardDeltas: Record<string, number> = {};

      const checkZeroDPosPurity = (scene: Scene): void => {
        const view = scene.getView();
        const items = [
          ...view.carriers,
          ...view.emitters,
          ...view.modifiers,
          ...view.gates,
          ...(view.joins ?? []),
        ];
        for (const item of items) {
          if (item.pos !== undefined) posViolations++;
        }
        for (const r of scene.getRipples()) {
          if (r.pos !== undefined) posViolations++;
        }
        for (const ev of scene.getEvents()) {
          if ("pos" in ev && (ev as { pos?: unknown }).pos !== undefined) posViolations++;
        }
      };

      for (const preset of zeroDPresets) {
        const worldName: WorldName = preset.domain === "social" ? "social" : "occult";
        const graph = compiledPresetGraphs.get(preset.id)!;
        const scene = createScene(worldName, ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          scene.cast(graph, preset.budget ?? 100, { preset: preset.preset });
          let ticks = 0;
          for (let i = 0; i < MAX_TICKS; i++) {
            scene.step(DT);
            ticks = i + 1;
            checkZeroDPosPurity(scene);
            if (ticks >= MIN_TICKS && scene.activeRunCount() === 0) break;
          }
          const ledger = scene.getLedger();
          if (ledger.diagnostics > 0) diagErrors++;
          const baseSnap = baselines.get(worldName, ticks, false, 1);
          const causal = diffMetrics(scene.metrics(), baseSnap.metrics);
          if (preset.id === reactiveWardId) {
            calmWardActiveRuns = scene.activeRunCount();
            calmWardActiveGates = scene.getView().gates.length;
            calmWardMaxDelta = causal.maxAbs;
          } else if (causal.maxAbs <= 1e-6) {
            zeroDirectCausalIds.push(preset.id);
          } else {
            deltaSummaries.push(`${preset.id}(maxD=${fmtNum(causal.maxAbs)})`);
          }
        } finally {
          scene.dispose();
        }
      }

      // 0D cancel-residual purity check across BOTH social and occult worlds:
      // confirm cancel-residual events fire during 0D cancellation and carry ZERO spatial pos.
      const cancel0DTargets: ReadonlyArray<{
        readonly world: "social" | "occult";
        readonly presetId: string;
        readonly locusPreset: string;
      }> = [
        { world: "social", presetId: "social-panic-crackdown", locusPreset: "captain" },
        { world: "occult", presetId: "occult-covenant-ward", locusPreset: "altar" },
        { world: "occult", presetId: "occult-bloodline-hex", locusPreset: "chalice" },
      ];
      let cancel0DPassed = 0;
      let totalCancelResidualEvents = 0;
      const cancel0DFailures: string[] = [];
      for (const t of cancel0DTargets) {
        const graph = compiledPresetGraphs.get(t.presetId)!;
        const sCan0D = createScene(t.world, ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          sCan0D.cast(graph, 100, { preset: t.locusPreset });
          sCan0D.step(DT);
          const activePre = sCan0D.activeRunCount();
          sCan0D.cancelAll();
          checkZeroDPosPurity(sCan0D);
          const cancelEvents = sCan0D
            .getEvents()
            .filter((ev) => ev.type === "cancel-residual");
          totalCancelResidualEvents += cancelEvents.length;
          let eventPosLeaks = 0;
          for (const ev of cancelEvents) {
            if ("pos" in ev && (ev as { pos?: unknown }).pos !== undefined) {
              eventPosLeaks++;
              posViolations++;
            }
          }
          const l = sCan0D.getLedger();
          const inf = sumRecord(l.inflow);
          const tol = CONSERVATION_REL_TOL * Math.max(1, inf);
          if (l.diagnostics > 0) diagErrors++;
          const ok =
            activePre > 0 &&
            sCan0D.activeRunCount() === 0 &&
            cancelEvents.length > 0 &&
            eventPosLeaks === 0 &&
            l.cancelled > 0 &&
            Math.abs(sumRecord(l.cancelledByMeasure) - l.cancelled) <= tol &&
            l.diagnostics === 0;
          if (ok) {
            cancel0DPassed++;
          } else {
            cancel0DFailures.push(
              `${t.world}/${t.presetId}(pre=${activePre},events=${cancelEvents.length},posLeaks=${eventPosLeaks},can=${fmtNum(l.cancelled)},cbm=${JSON.stringify(l.cancelledByMeasure)})`,
            );
          }
        } finally {
          sCan0D.dispose();
        }
      }

      // Reactive 2-hop ward contrast: social-panic-crackdown in calm city vs spark-scandal
      {
        const crackGraph = compiledPresetGraphs.get(reactiveWardId)!;
        const sScandal = createScene("social", ctx, bundle, { ...sharedAdapters, seed: 1 });
        const sScandalBase = createScene("social", ctx, bundle, { ...sharedAdapters, seed: 1 });
        try {
          sScandal.act("spark-scandal");
          sScandalBase.act("spark-scandal");
          sScandal.cast(crackGraph, 100, { preset: "captain" });
          for (let i = 0; i < MAX_TICKS; i++) {
            sScandal.step(DT);
            sScandalBase.step(DT);
            checkZeroDPosPurity(sScandal);
            if (i >= 2 && sScandal.activeRunCount() === 0) break;
          }
          if (sScandal.getLedger().diagnostics > 0) diagErrors++;
          const scDiff = diffMetrics(sScandal.metrics(), sScandalBase.metrics());
          scandalWardMaxDelta = scDiff.maxAbs;
          scandalWardDeltas = scDiff.deltas;
          if (scDiff.maxAbs <= 1e-6) {
            noteFinding(
              "D",
              "BUG",
              "social-panic-crackdown (worlds/social/adapter.ts:scopeForModulate)",
              "Preset description claims 2-hop rumor detection (sensorRadius=2.0 at captain), yet even after spark-scandal (tavern rumor=39 at 2 hops from captain) the reactive ward did not trigger.",
            );
          }
        } finally {
          sScandal.dispose();
          sScandalBase.dispose();
        }
      }

      const wardContrastOk =
        calmWardActiveRuns > 0 &&
        calmWardActiveGates > 0 &&
        calmWardMaxDelta <= 1e-6 &&
        scandalWardMaxDelta > 1e-6;

      record(
        "D",
        "D7:0d-purity-zero-spatial-coords",
        posViolations === 0 &&
          diagErrors === 0 &&
          zeroDPresets.length === 11 &&
          cancel0DPassed === cancel0DTargets.length &&
          totalCancelResidualEvents >= cancel0DTargets.length,
        `11/11 0D gallery presets (6 social + 5 occult) + spark-scandal contrast + 0D cancel-residual(${cancel0DPassed}/${cancel0DTargets.length}, events=${totalCancelResidualEvents}): posViolations=${posViolations}, diagnostics=${diagErrors}` +
          (cancel0DFailures.length > 0 ? ` [cancelFailures: ${cancel0DFailures.join("; ")}]` : ""),
      );

      record(
        "D",
        "D7:0d-measurable-causal-metric-deltas",
        directZeroDPresets.length === 10 && zeroDirectCausalIds.length === 0 && wardContrastOk,
        `direct 0D: ${directZeroDPresets.length - zeroDirectCausalIds.length}/${directZeroDPresets.length} causal deltas (${deltaSummaries.length} active)` +
          `; reactive ward social-panic-crackdown: calm(active=${calmWardActiveRuns}, gates=${calmWardActiveGates}, maxD=${fmtNum(calmWardMaxDelta)}) vs spark-scandal(maxD=${fmtNum(scandalWardMaxDelta)}, deltas=${JSON.stringify(scandalWardDeltas)})` +
          (zeroDirectCausalIds.length > 0 ? ` [missing: ${zeroDirectCausalIds.join(", ")}]` : ""),
      );
    }

    // ---- D8: Studio, Trace & Exception-Safe Teardown Invariants ----
    {
      const trigDoc = compiledPresetDocs.get("wand:trigger")!;

      // 1. recordTrace rejects dt = 0, -1, NaN with RangeError
      const badDts = [0, -1, Number.NaN] as const;
      const dtFailures: string[] = [];
      for (const badDt of badDts) {
        let caughtRange = false;
        try {
          recordTrace(ctx, bundle, "rpg", trigDoc, { dt: badDt });
        } catch (err) {
          caughtRange = err instanceof RangeError;
        }
        if (!caughtRange) dtFailures.push(`dt=${String(badDt)}`);
      }

      // 2. inspectGraphForWorld marks `contact` as supported: true, status: 'native' across rpg, rapier3d, social, occult
      const inspectWorlds: readonly WorldName[] = ["rpg", "rapier3d", "social", "occult"];
      const inspectFailures: string[] = [];
      for (const w of inspectWorlds) {
        const res = inspectGraphForWorld(bundle, w, trigDoc);
        const contacts = Object.values(res.worldSupport).filter((v) => v.concept === "contact");
        const ok =
          res.valid &&
          contacts.length > 0 &&
          contacts.every((c) => c.supported === true && c.status === "native");
        if (!ok) {
          inspectFailures.push(
            `${w}(valid=${res.valid},contacts=${JSON.stringify(contacts.map((c) => ({ s: c.supported, st: c.status })))})`,
          );
        }
      }

      // 3. rapier3d dispose() with throwing inChannelClose rethrows AND still disposes Rapier world cleanly
      const holdDoc = directGraph(
        [
          makeEntryNode("heat", { name: "in" }),
          makeConceptNode("d", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
        ],
        [{ from: "in", to: "d", weight: 1 }],
        { id: "audit_d8_hold" },
      );
      using holdGraph = compileGraphDoc(bundle.lexicon, holdDoc);
      using ab = new AdapterBuilder<Scene["session"]>(ctx);
      ab.setInChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
      ab.setInChannelStep(() => {
        // Keep IN channel open so cancel() during dispose() triggers inChannelClose.
      });
      ab.setInChannelClose(() => {
        throw new Error("audit-d8-inChannelClose-boom");
      });
      ab.setOutChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
      ab.setOutChannelPulse(() => {});
      ab.setOutChannelStream(() => {});
      ab.setOutChannelClose(() => {});
      ab.setMergeLoci((_w, entries, sink) => {
        if (entries.length === 0) return false;
        sink.write(entries[0]!.locus);
        return true;
      });
      ab.setDiagnostic(() => {});
      using throwingAdapter = ab.build();

      const rapScene = createScene("rapier3d", ctx, bundle, {
        spatialAdapter: throwingAdapter as unknown as NonNullable<SceneOptions["spatialAdapter"]>,
        seed: 1,
      });
      const rapWorld = rapScene.world as RapierWorld;
      const bodiesBefore = rapWorld.bodies.length;
      rapScene.cast(holdGraph, 100);
      rapScene.step(DT);
      let threwExpected = false;
      try {
        rapScene.dispose();
      } catch (err) {
        threwExpected =
          err instanceof Error && err.message === "audit-d8-inChannelClose-boom";
      }
      const activeAfterDispose = rapScene.activeRunCount();
      const bodiesAfterDispose = rapWorld.bodies.length;
      const projAfterDispose = rapWorld.projectiles.size;
      const teardownOk =
        bodiesBefore > 0 &&
        threwExpected &&
        activeAfterDispose === 0 &&
        bodiesAfterDispose === 0 &&
        projAfterDispose === 0;

      // 4. MAJOR-R02: SessionManager reset & switch-world on rapier3d with first-call-throwing inChannelClose
      const transitionFailures: string[] = [];
      for (const action of ["reset", "switch-world"] as const) {
        let closeCalls = 0;
        using abTrans = new AdapterBuilder<Scene["session"]>(ctx);
        abTrans.setInChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
        abTrans.setInChannelStep(() => {});
        abTrans.setInChannelClose(() => {
          closeCalls++;
          if (closeCalls === 1) throw new Error(`audit-r02-${action}-boom`);
        });
        abTrans.setOutChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
        abTrans.setOutChannelPulse(() => {});
        abTrans.setOutChannelStream(() => {});
        abTrans.setOutChannelClose(() => {});
        abTrans.setMergeLoci((_w, entries, sink) => {
          if (entries.length === 0) return false;
          sink.write(entries[0]!.locus);
          return true;
        });
        abTrans.setDiagnostic(() => {});
        using transAdapter = abTrans.build();

        const mgr = new SessionManager(ctx, bundle, {
          spatialAdapter: transAdapter as unknown as NonNullable<SceneOptions["spatialAdapter"]>,
        });
        try {
          const live = mgr.create("rapier3d");
          const oldScene = live.scene;
          const c1 = live.cast(holdDoc, { budget: 100 });
          live.control({ action: "step" });

          let rethrewOriginal = false;
          try {
            live.control(
              action === "reset"
                ? { action: "reset" }
                : { action: "switch-world", world: "rpg" },
            );
          } catch (err) {
            rethrewOriginal =
              err instanceof Error && err.message === `audit-r02-${action}-boom`;
          }

          let oldCastThrew = false;
          if (oldScene !== null) {
            try {
              oldScene.cast(holdGraph, 100);
            } catch {
              oldCastThrew = true;
            }
          }

          const replacementScene = live.scene;
          const c2 = live.cast(holdDoc, { budget: 100 });
          const removed = mgr.remove(live.id);
          const ok =
            oldScene !== null &&
            replacementScene !== null &&
            c1.ok &&
            rethrewOriginal &&
            oldCastThrew &&
            replacementScene !== oldScene &&
            c2.ok &&
            removed &&
            replacementScene.activeRunCount() === 0 &&
            mgr.size === 0;
          if (!ok) {
            transitionFailures.push(
              `${action}(c1=${c1.ok},rethrow=${rethrewOriginal},oldThrew=${oldCastThrew},replaced=${replacementScene !== null && replacementScene !== oldScene},c2=${c2.ok},rem=${removed},repActive=${replacementScene ? replacementScene.activeRunCount() : -1})`,
            );
          }
        } finally {
          mgr.disposeAll();
        }
      }

      // 4b. MAJOR-F02: Reentrant transition regressions on rapier3d inside inChannelClose
      const reentrantFailures: string[] = [];
      // Case A: Nested `reset` inside `inChannelClose`
      {
        let liveRef: ReturnType<SessionManager["create"]> | null = null;
        let nestedCaughtMsg = "";
        let closeCount = 0;
        using abNested = new AdapterBuilder<Scene["session"]>(ctx);
        abNested.setInChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
        abNested.setInChannelStep(() => {});
        abNested.setInChannelClose(() => {
          closeCount++;
          if (closeCount === 1 && liveRef !== null) {
            try {
              liveRef.control({ action: "reset" });
            } catch (err) {
              nestedCaughtMsg = err instanceof Error ? err.message : String(err);
            }
          }
        });
        abNested.setOutChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
        abNested.setOutChannelPulse(() => {});
        abNested.setOutChannelStream(() => {});
        abNested.setOutChannelClose(() => {});
        abNested.setMergeLoci((_w, entries, sink) => {
          if (entries.length === 0) return false;
          sink.write(entries[0]!.locus);
          return true;
        });
        abNested.setDiagnostic(() => {});
        using nestedAdapter = abNested.build();

        const mgr = new SessionManager(ctx, bundle, {
          spatialAdapter: nestedAdapter as unknown as NonNullable<SceneOptions["spatialAdapter"]>,
        });
        try {
          const live = mgr.create("rapier3d");
          liveRef = live;
          const oldScene = live.scene;
          const oldRapier = oldScene ? (oldScene.world as RapierWorld) : null;
          const c1 = live.cast(holdDoc, { budget: 100 });
          live.control({ action: "step" });

          const ctrlRes = live.control({ action: "reset" });
          const repScene = live.scene;
          const repRapier = repScene ? (repScene.world as RapierWorld) : null;
          const repBodiesBeforeRemove = repRapier ? repRapier.bodies.length : 0;
          const c2 = live.cast(holdDoc, { budget: 100 });
          const removed = mgr.remove(live.id);
          mgr.disposeAll();

          const ok =
            c1.ok &&
            ctrlRes.ok &&
            nestedCaughtMsg.includes("Reentrant session transition is not allowed") &&
            oldScene !== null &&
            repScene !== null &&
            repScene !== oldScene &&
            repBodiesBeforeRemove > 0 &&
            c2.ok &&
            removed &&
            mgr.size === 0 &&
            repScene.activeRunCount() === 0 &&
            (oldRapier?.bodies.length ?? -1) === 0 &&
            (repRapier?.bodies.length ?? -1) === 0;
          if (!ok) {
            reentrantFailures.push(
              `nestedReset(msg=${JSON.stringify(nestedCaughtMsg)},replaced=${repScene !== null && repScene !== oldScene},c2=${c2.ok},mgrSize=${mgr.size},oldBodies=${oldRapier?.bodies.length ?? -1},repBodies=${repRapier?.bodies.length ?? -1})`,
            );
          }
        } finally {
          mgr.disposeAll();
        }
      }

      // Case B: `mgr.remove(id)` inside `inChannelClose` during outer `reset`
      {
        let mgrRef: SessionManager | null = null;
        let liveId = "";
        let closeCount = 0;
        using abRemove = new AdapterBuilder<Scene["session"]>(ctx);
        abRemove.setInChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
        abRemove.setInChannelStep(() => {});
        abRemove.setInChannelClose(() => {
          closeCount++;
          if (closeCount === 1 && mgrRef !== null && liveId) {
            mgrRef.remove(liveId);
          }
        });
        abRemove.setOutChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
        abRemove.setOutChannelPulse(() => {});
        abRemove.setOutChannelStream(() => {});
        abRemove.setOutChannelClose(() => {});
        abRemove.setMergeLoci((_w, entries, sink) => {
          if (entries.length === 0) return false;
          sink.write(entries[0]!.locus);
          return true;
        });
        abRemove.setDiagnostic(() => {});
        using removeAdapter = abRemove.build();

        const mgr = new SessionManager(ctx, bundle, {
          spatialAdapter: removeAdapter as unknown as NonNullable<SceneOptions["spatialAdapter"]>,
        });
        mgrRef = mgr;
        try {
          const live = mgr.create("rapier3d");
          liveId = live.id;
          const oldScene = live.scene;
          const oldRapier = oldScene ? (oldScene.world as RapierWorld) : null;
          const c1 = live.cast(holdDoc, { budget: 100 });
          live.control({ action: "step" });

          live.control({ action: "reset" });
          const ok =
            c1.ok &&
            live.isDisposed === true &&
            live.scene === null &&
            mgr.size === 0 &&
            (oldRapier?.bodies.length ?? -1) === 0;
          if (!ok) {
            reentrantFailures.push(
              `removeDuringReset(isDisposed=${live.isDisposed},sceneNull=${live.scene === null},mgrSize=${mgr.size},oldBodies=${oldRapier?.bodies.length ?? -1})`,
            );
          }
        } finally {
          mgr.disposeAll();
        }
      }

      // 5. MINOR-R04: `throw undefined` in teardown callback is rethrown (not swallowed) on scene.dispose() & SessionManager.remove()
      let undefSceneOk = false;
      let undefMgrOk = false;
      {
        using abUndef = new AdapterBuilder<Scene["session"]>(ctx);
        abUndef.setInChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
        abUndef.setInChannelStep(() => {});
        abUndef.setInChannelClose(() => {
          throw undefined;
        });
        abUndef.setOutChannelOpen((_w, info, openCtx) => openCtx.setOutLocus(info.inLocus));
        abUndef.setOutChannelPulse(() => {});
        abUndef.setOutChannelStream(() => {});
        abUndef.setOutChannelClose(() => {});
        abUndef.setMergeLoci((_w, entries, sink) => {
          if (entries.length === 0) return false;
          sink.write(entries[0]!.locus);
          return true;
        });
        abUndef.setDiagnostic(() => {});
        using undefAdapter = abUndef.build();

        const scUndef = createScene("rapier3d", ctx, bundle, {
          spatialAdapter: undefAdapter as unknown as NonNullable<SceneOptions["spatialAdapter"]>,
          seed: 1,
        });
        scUndef.cast(holdGraph, 100);
        scUndef.step(DT);
        let caughtSc = false;
        let valSc: unknown = "sentinel";
        try {
          scUndef.dispose();
        } catch (err) {
          caughtSc = true;
          valSc = err;
        }
        undefSceneOk = caughtSc && valSc === undefined && scUndef.activeRunCount() === 0;

        const mgrUndef = new SessionManager(ctx, bundle, {
          spatialAdapter: undefAdapter as unknown as NonNullable<SceneOptions["spatialAdapter"]>,
        });
        try {
          const live = mgrUndef.create("rapier3d");
          live.cast(holdDoc, { budget: 100 });
          live.control({ action: "step" });
          let caughtMgr = false;
          let valMgr: unknown = "sentinel";
          try {
            mgrUndef.remove(live.id);
          } catch (err) {
            caughtMgr = true;
            valMgr = err;
          }
          undefMgrOk = caughtMgr && valMgr === undefined && mgrUndef.size === 0;
        } finally {
          mgrUndef.disposeAll();
        }
      }

      // 6. MINOR-R05: recordTrace(..., { budget: 100, settle: 0 }) on an instantaneous 100-mana cast
      const instantManaDoc = directGraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode("e", "mana", "emit", emitParams({ radius: 3.0 })),
        ],
        [{ from: "in", to: "e", weight: 1 }],
        { id: "audit_d8_instant_mana" },
      );
      const settleZeroTrace = recordTrace(ctx, bundle, "rpg", instantManaDoc, {
        budget: 100,
        settle: 0,
        spatialAdapter,
      });
      const settleZeroOk =
        Math.abs(settleZeroTrace.result.inflow - 100) <= CONSERVATION_REL_TOL * 100 &&
        settleZeroTrace.result.done === true &&
        settleZeroTrace.result.cancelled === false &&
        settleZeroTrace.result.t > 0 &&
        settleZeroTrace.result.diagnostics === 0 &&
        settleZeroTrace.result.imbalance <= CONSERVATION_REL_TOL * 100;

      // 7. MINOR-R02: 5 failed cross-context casts on rpg & social leak 0 activeRuns / pendingInflow / runConfigs / runLedgers
      const crossCtxFailures: string[] = [];
      {
        using otherCtx = new Context({ maxActivationsPerStep: 4096, quantumEpsilon: 1e-10 });
        const otherBundle = buildSandboxLexicon(otherCtx);
        try {
          using foreignGraph = compileGraphDoc(otherBundle.lexicon, instantManaDoc);
          for (const w of ["rpg", "social"] as const) {
            const sc = createScene(w, ctx, bundle, { ...sharedAdapters, seed: 1 });
            try {
              let throwsCount = 0;
              for (let i = 0; i < 5; i++) {
                try {
                  sc.cast(foreignGraph, 100);
                } catch {
                  throwsCount++;
                }
              }
              const leakedPending =
                w === "rpg"
                  ? (sc.session as SpatialWorldSession).pendingInflow.size +
                    (sc.session as SpatialWorldSession).runInitialBudgets.size +
                    (sc.session as SpatialWorldSession).runCastDurations.size
                  : (sc.session as SocialSession).runConfigs.size +
                    (sc.session as SocialSession).runLedgers.size;
              if (throwsCount !== 5 || sc.activeRunCount() !== 0 || leakedPending !== 0) {
                crossCtxFailures.push(
                  `${w}(throws=${throwsCount},active=${sc.activeRunCount()},leaked=${leakedPending})`,
                );
              }
            } finally {
              sc.dispose();
            }
          }
        } finally {
          otherBundle.lexicon.release();
        }
      }

      // 8. MAJOR-01 & MAJOR-02 Regressions across rpg, rapier3d, social, occult
      // Note: Core drains active OUT channels in reverse order (d2 first, then d1),
      // so d2=0.75 (75 heat) fires cancelResidual first and d1=0.25 (25 heat) second.
      const twoDelayDoc = directGraph(
        [
          makeEntryNode("heat", { name: "in" }),
          makeConceptNode("d1", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
          makeConceptNode("d2", "heat", "delay", delayParams({ duration: 2.0, radius: 1.0 })),
        ],
        [
          { from: "in", to: "d1", weight: 0.25 },
          { from: "in", to: "d2", weight: 0.75 },
        ],
        { id: "audit_d8_two_delay_75_25" },
      );
      using twoDelayGraph = compileGraphDoc(bundle.lexicon, twoDelayDoc);

      const adapterOptFor = (
        w: WorldName,
        ad: Adapter<Scene["session"]>,
      ): Pick<SceneOptions, "spatialAdapter" | "socialAdapter" | "occultAdapter"> =>
        w === "social"
          ? { socialAdapter: ad as unknown as NonNullable<SceneOptions["socialAdapter"]> }
          : w === "occult"
            ? { occultAdapter: ad as unknown as NonNullable<SceneOptions["occultAdapter"]> }
            : { spatialAdapter: ad as unknown as NonNullable<SceneOptions["spatialAdapter"]> };

      const buildSealedTwoDelayAdapter = (hooks: {
        onFirstOutStream?: () => void;
        onFirstOutClose?: () => void;
        onAfterFirstResidual?: () => void;
        onResidual?: (amount: number) => void;
      }): Adapter<Scene["session"]> => {
        const supplied = new Set<string>();
        let streamCalls = 0;
        let outCloseCalls = 0;
        let residualCalls = 0;
        using abCustom = new AdapterBuilder<Scene["session"]>(ctx);
        abCustom.setInChannelOpen((_s, info, openCtx) => {
          openCtx.setOutLocus(info.inLocus);
        });
        abCustom.setInChannelStep((session, info, inCtx) => {
          if (info.dTau <= 0) return;
          const runId = Number(info.sourceTag);
          const key = `${runId}:${String(info.channelId)}`;
          if (supplied.has(key)) {
            inCtx.close();
            return;
          }
          supplied.add(key);
          let budget = 0;
          if ("pendingInflow" in session) {
            budget = (session as SpatialWorldSession).pendingInflow.get(runId) ?? 0;
            (session as SpatialWorldSession).pendingInflow.delete(runId);
          } else {
            const cfg = session.runConfigs.get(info.sourceTag);
            budget = cfg?.totalBudget ?? 0;
          }
          const measureName = bundle.measureNames.get(info.measureId) ?? "heat";
          if (budget > 0) {
            inCtx.supply(budget);
            session.recordInflow(measureName, budget, runId);
          }
          inCtx.close();
        });
        abCustom.setInChannelClose(() => {});
        abCustom.setOutChannelOpen((_s, info, openCtx) => {
          openCtx.setBandwidth(0);
          openCtx.setOutLocus(info.inLocus);
        });
        abCustom.setOutChannelPulse(() => {});
        abCustom.setOutChannelStream(() => {
          streamCalls++;
          if (streamCalls === 1 && hooks.onFirstOutStream) {
            hooks.onFirstOutStream();
          }
        });
        abCustom.setOutChannelClose(() => {
          outCloseCalls++;
          if (outCloseCalls === 1 && hooks.onFirstOutClose) {
            hooks.onFirstOutClose();
          }
        });
        abCustom.setMergeLoci((_s, entries, sink) => {
          if (entries.length === 0) return false;
          sink.write(entries[0]!.locus);
          return true;
        });
        abCustom.setDiagnostic(() => {});
        abCustom.setCancelResidual((session, info) => {
          const runId = Number(info.sourceTag);
          const measureName = bundle.measureNames.get(info.measureId) ?? "heat";
          session.recordCancelResidual(measureName, info.amount, runId);
          residualCalls++;
          hooks.onResidual?.(info.amount);
          if (residualCalls === 1 && hooks.onAfterFirstResidual) {
            hooks.onAfterFirstResidual();
          }
        });
        return abCustom.build();
      };

      const d8FourWorlds: readonly WorldName[] = ["rpg", "rapier3d", "social", "occult"];

      // 8a. MAJOR-01: Reentrant scene.cancelAll() inside outChannelStream (caught & uncaught)
      const major01Failures: string[] = [];
      for (const w of d8FourWorlds) {
        // Variant A: Caught REENTRANT_CALL
        {
          let sceneRef: Scene | null = null;
          let caughtReent: unknown = null;
          using adCaught = buildSealedTwoDelayAdapter({
            onFirstOutStream: () => {
              if (!sceneRef) return;
              try {
                sceneRef.cancelAll();
              } catch (err) {
                caughtReent = err;
              }
            },
          });
          const sc = createScene(w, ctx, bundle, { ...adapterOptFor(w, adCaught), seed: 1 });
          sceneRef = sc;
          try {
            const { execution } = sc.cast(twoDelayGraph, 100);
            sc.step(DT);
            const l1 = sc.getLedger();
            const midOk =
              caughtReent instanceof OgmrError &&
              caughtReent.status === Status.REENTRANT_CALL &&
              execution.getState() === ExecutionState.ACTIVE &&
              sc.activeRunCount() === 1 &&
              l1.held === 100 &&
              l1.cancelled === 0 &&
              sumRecord(l1.cancelledByMeasure) === 0 &&
              l1.maxImbalance === 0 &&
              l1.diagnostics === 0;

            sc.cancelAll();
            const l2 = sc.getLedger();
            const postOk =
              execution.getState() === ExecutionState.CANCELLED &&
              sc.activeRunCount() === 0 &&
              l2.held === 0 &&
              l2.cancelled === 100 &&
              (l2.cancelledByMeasure.heat ?? 0) === 100 &&
              l2.maxImbalance === 0 &&
              l2.diagnostics === 0;
            if (!midOk || !postOk) {
              major01Failures.push(
                `${w}:caught(mid=${midOk}[st=${execution.getState()},act=${sc.activeRunCount()},held=${l1.held},can=${l1.cancelled},imb=${l1.maxImbalance}],post=${postOk}[act=${sc.activeRunCount()},held=${l2.held},can=${l2.cancelled},cbm=${JSON.stringify(l2.cancelledByMeasure)},imb=${l2.maxImbalance}])`,
              );
            }
          } finally {
            sc.dispose();
          }
        }

        // Variant B: Uncaught REENTRANT_CALL
        {
          let sceneRef: Scene | null = null;
          using adUncaught = buildSealedTwoDelayAdapter({
            onFirstOutStream: () => {
              sceneRef?.cancelAll();
            },
          });
          const sc = createScene(w, ctx, bundle, { ...adapterOptFor(w, adUncaught), seed: 1 });
          sceneRef = sc;
          try {
            const { execution } = sc.cast(twoDelayGraph, 100);
            let propagatedErr: unknown = null;
            try {
              sc.step(DT);
            } catch (err) {
              propagatedErr = err;
            }
            const l1 = sc.getLedger();
            const midOk =
              propagatedErr instanceof OgmrError &&
              propagatedErr.status === Status.REENTRANT_CALL &&
              execution.getState() === ExecutionState.ACTIVE &&
              sc.activeRunCount() === 1 &&
              l1.held === 100 &&
              l1.cancelled === 0 &&
              l1.maxImbalance === 0;

            sc.cancelAll();
            const l2 = sc.getLedger();
            const postOk =
              execution.getState() === ExecutionState.CANCELLED &&
              sc.activeRunCount() === 0 &&
              l2.held === 0 &&
              l2.cancelled === 100 &&
              (l2.cancelledByMeasure.heat ?? 0) === 100 &&
              l2.maxImbalance === 0 &&
              l2.diagnostics === 0;
            if (!midOk || !postOk) {
              major01Failures.push(
                `${w}:uncaught(mid=${midOk}[err=${propagatedErr instanceof OgmrError ? propagatedErr.status : String(propagatedErr)},act=${sc.activeRunCount()},held=${l1.held}],post=${postOk}[act=${sc.activeRunCount()},held=${l2.held},can=${l2.cancelled},cbm=${JSON.stringify(l2.cancelledByMeasure)},imb=${l2.maxImbalance}])`,
              );
            }
          } finally {
            sc.dispose();
          }
        }
      }

      // 8b. MAJOR-02: Partial cancelResidual throw (after first 75 of 75+25) with Error AND undefined
      //     verified on scene.getLedger(), LiveSession.buildFrame(), AND recordTrace() across 4 worlds
      const major02Failures: string[] = [];
      for (const w of d8FourWorlds) {
        for (const throwKind of ["error", "undefined"] as const) {
          const makeThrowHook = () => (): void => {
            if (throwKind === "error") throw new Error(`audit-m02-${w}-boom`);
            throw undefined;
          };
          const matchesExpectedThrow = (caught: boolean, val: unknown): boolean =>
            caught &&
            (throwKind === "error"
              ? val instanceof Error && val.message === `audit-m02-${w}-boom`
              : val === undefined);

          // Direct createScene
          {
            using adScene = buildSealedTwoDelayAdapter({
              onAfterFirstResidual: makeThrowHook(),
            });
            const sc = createScene(w, ctx, bundle, { ...adapterOptFor(w, adScene), seed: 1 });
            try {
              sc.cast(twoDelayGraph, 100);
              sc.step(DT);
              let caught = false;
              let thrown: unknown = "sentinel";
              try {
                sc.cancelAll();
              } catch (err) {
                caught = true;
                thrown = err;
              }
              const l = sc.getLedger();
              const ok =
                matchesExpectedThrow(caught, thrown) &&
                sc.activeRunCount() === 0 &&
                l.cancelled === 100 &&
                (l.cancelledByMeasure.heat ?? 0) === 75 &&
                l.held === 0 &&
                l.maxImbalance === 0 &&
                l.diagnostics === 0;
              if (!ok) {
                major02Failures.push(
                  `${w}:${throwKind}:scene(throwOk=${matchesExpectedThrow(caught, thrown)},act=${sc.activeRunCount()},can=${l.cancelled},cbm=${JSON.stringify(l.cancelledByMeasure)},held=${l.held},imb=${l.maxImbalance})`,
                );
              }
            } finally {
              sc.dispose();
            }
          }

          // LiveSession.buildFrame()
          {
            using adSess = buildSealedTwoDelayAdapter({
              onAfterFirstResidual: makeThrowHook(),
            });
            const mgr = new SessionManager(ctx, bundle, adapterOptFor(w, adSess));
            try {
              const live = mgr.create(w);
              const c1 = live.cast(twoDelayDoc, { budget: 100 });
              live.control({ action: "step" });
              let caught = false;
              let thrown: unknown = "sentinel";
              try {
                live.control({ action: "cancel-all" });
              } catch (err) {
                caught = true;
                thrown = err;
              }
              const frame = live.buildFrame();
              const ok =
                c1.ok &&
                matchesExpectedThrow(caught, thrown) &&
                frame.ledger.cancelled === 100 &&
                (frame.ledger.cancelledByMeasure.heat ?? 0) === 75 &&
                frame.ledger.held === 0 &&
                frame.stats.cancelled === 100 &&
                (frame.stats.cancelledByMeasure.heat ?? 0) === 75 &&
                frame.stats.held === 0 &&
                frame.stats.maxImbalance === 0 &&
                (frame.stats.dissipated.conversion ?? 0) === 0;
              if (!ok) {
                major02Failures.push(
                  `${w}:${throwKind}:session(throwOk=${matchesExpectedThrow(caught, thrown)},can=${frame.ledger.cancelled},cbm=${JSON.stringify(frame.ledger.cancelledByMeasure)},held=${frame.ledger.held},conv=${frame.stats.dissipated.conversion},imb=${frame.stats.maxImbalance})`,
                );
              }
            } finally {
              mgr.disposeAll();
            }
          }

          // recordTrace()
          {
            using adTrace = buildSealedTwoDelayAdapter({
              onAfterFirstResidual: makeThrowHook(),
            });
            const tr = recordTrace(ctx, bundle, w, twoDelayDoc, {
              budget: 100,
              dt: DT,
              maxSeconds: DT * 2,
              settle: 0,
              seed: 1,
              ...adapterOptFor(w, adTrace),
            });
            const expectedErrStr =
              throwKind === "error" ? `audit-m02-${w}-boom` : "undefined";
            const ok =
              tr.cancelled === 100 &&
              (tr.cancelledByMeasure.heat ?? 0) === 75 &&
              tr.held === 0 &&
              (tr.dissipated.conversion ?? 0) === 0 &&
              tr.maxImbalance === 0 &&
              tr.result.cancelled === true &&
              tr.result.cancelledFlux === 100 &&
              tr.result.held === 0 &&
              tr.result.adapterErrors === 1 &&
              tr.result.error === expectedErrStr;
            if (!ok) {
              major02Failures.push(
                `${w}:${throwKind}:trace(can=${tr.cancelled},cbm=${JSON.stringify(tr.cancelledByMeasure)},held=${tr.held},conv=${tr.dissipated.conversion},imb=${tr.maxImbalance},err=${JSON.stringify(tr.result.error)},adErr=${tr.result.adapterErrors})`,
              );
            }
          }
        }
      }

      // 8c. MAJOR-05: Mid-cancel observation & nested cancelAll() guard (`cancellingRuns`) across 4 worlds
      const major05Failures: string[] = [];
      for (const w of d8FourWorlds) {
        // Repro A: Mid-cancel getLedger(), activeRunCount(), AND nested cancelAll() during 1st outChannelClose
        {
          let sceneRef: Scene | null = null;
          let midActive = -1;
          let midHeld = -1;
          let midCan = -1;
          let midImb = -1;
          let nestedCancelThrew = false;
          let residualCount = 0;
          using adM05A = buildSealedTwoDelayAdapter({
            onFirstOutClose: () => {
              if (!sceneRef) return;
              const midL = sceneRef.getLedger();
              midHeld = midL.held;
              midCan = midL.cancelled;
              midImb = midL.maxImbalance;
              midActive = sceneRef.activeRunCount();
              try {
                sceneRef.cancelAll();
              } catch {
                nestedCancelThrew = true;
              }
            },
            onResidual: () => {
              residualCount++;
            },
          });
          const sc = createScene(w, ctx, bundle, { ...adapterOptFor(w, adM05A), seed: 1 });
          sceneRef = sc;
          try {
            sc.cast(twoDelayGraph, 100);
            sc.step(DT);
            sc.cancelAll();
            const l = sc.getLedger();
            const ok =
              !nestedCancelThrew &&
              midActive === 1 &&
              midHeld === 100 &&
              midCan === 0 &&
              midImb === 0 &&
              residualCount === 2 &&
              sc.activeRunCount() === 0 &&
              l.held === 0 &&
              l.cancelled === 100 &&
              (l.cancelledByMeasure.heat ?? 0) === 100 &&
              l.maxImbalance === 0 &&
              l.diagnostics === 0;
            if (!ok) {
              major05Failures.push(
                `${w}:reproA(nestedThrew=${nestedCancelThrew},midAct=${midActive},midHeld=${midHeld},midCan=${midCan},midImb=${midImb},resCnt=${residualCount},act=${sc.activeRunCount()},held=${l.held},can=${l.cancelled},cbm=${JSON.stringify(l.cancelledByMeasure)},imb=${l.maxImbalance})`,
              );
            }
          } finally {
            sc.dispose();
          }
        }

        // Repro B: Mid-cancel getLedger() + LiveSession.buildFrame() inside 1st cancelResidual before Error / undefined throw
        for (const throwKind of ["error", "undefined"] as const) {
          let liveRef: ReturnType<SessionManager["create"]> | null = null;
          let midObsOk = false;
          let midHeld = -1;
          let midCan = -1;
          let midFrameCan = -1;
          let midFrameHeld = -1;
          using adM05B = buildSealedTwoDelayAdapter({
            onAfterFirstResidual: () => {
              if (!liveRef || !liveRef.scene) return;
              const midL = liveRef.scene.getLedger();
              const midF = liveRef.buildFrame();
              midHeld = midL.held;
              midCan = midL.cancelled;
              midFrameCan = midF.ledger.cancelled;
              midFrameHeld = midF.ledger.held;
              midObsOk =
                liveRef.scene.activeRunCount() === 1 &&
                midL.held === 25 &&
                midL.cancelled === 75 &&
                (midL.cancelledByMeasure.heat ?? 0) === 75 &&
                midL.maxImbalance === 0 &&
                midF.ledger.held === 25 &&
                midF.ledger.cancelled === 75 &&
                (midF.ledger.cancelledByMeasure.heat ?? 0) === 75 &&
                (midF.stats.dissipated.conversion ?? 0) === 0;
              if (throwKind === "error") throw new Error(`audit-m05-${w}-boom`);
              throw undefined;
            },
          });
          const mgr = new SessionManager(ctx, bundle, adapterOptFor(w, adM05B));
          try {
            const live = mgr.create(w);
            liveRef = live;
            const c1 = live.cast(twoDelayDoc, { budget: 100 });
            live.control({ action: "step" });
            let caught = false;
            let thrown: unknown = "sentinel";
            try {
              live.control({ action: "cancel-all" });
            } catch (err) {
              caught = true;
              thrown = err;
            }
            const throwOk =
              caught &&
              (throwKind === "error"
                ? thrown instanceof Error && thrown.message === `audit-m05-${w}-boom`
                : thrown === undefined);
            const sc = live.scene!;
            const l = sc.getLedger();
            const frame = live.buildFrame();
            const ok =
              c1.ok &&
              midObsOk &&
              throwOk &&
              sc.activeRunCount() === 0 &&
              l.held === 0 &&
              l.cancelled === 100 &&
              (l.cancelledByMeasure.heat ?? 0) === 75 &&
              l.maxImbalance === 0 &&
              l.diagnostics === 0 &&
              frame.ledger.held === 0 &&
              frame.ledger.cancelled === 100 &&
              (frame.ledger.cancelledByMeasure.heat ?? 0) === 75 &&
              frame.stats.held === 0 &&
              frame.stats.cancelled === 100 &&
              (frame.stats.cancelledByMeasure.heat ?? 0) === 75 &&
              frame.stats.maxImbalance === 0 &&
              (frame.stats.dissipated.conversion ?? 0) === 0;
            if (!ok) {
              major05Failures.push(
                `${w}:reproB:${throwKind}(midObs=${midObsOk}[midH=${midHeld},midC=${midCan},fH=${midFrameHeld},fC=${midFrameCan}],throwOk=${throwOk},act=${sc.activeRunCount()},held=${l.held},can=${l.cancelled},cbm=${JSON.stringify(l.cancelledByMeasure)},imb=${l.maxImbalance},conv=${frame.stats.dissipated.conversion})`,
              );
            }
          } finally {
            mgr.disposeAll();
          }
        }
      }

      const d8Ok =
        dtFailures.length === 0 &&
        inspectFailures.length === 0 &&
        teardownOk &&
        transitionFailures.length === 0 &&
        reentrantFailures.length === 0 &&
        undefSceneOk &&
        undefMgrOk &&
        settleZeroOk &&
        crossCtxFailures.length === 0 &&
        major01Failures.length === 0 &&
        major02Failures.length === 0 &&
        major05Failures.length === 0;

      record(
        "D",
        "D8:studio-trace-and-exception-safe-teardown",
        d8Ok,
        `recordTrace invalid dt=${badDts.length - dtFailures.length}/${badDts.length}, settle=0(in=${fmtNum(settleZeroTrace.result.inflow)},done=${settleZeroTrace.result.done},can=${settleZeroTrace.result.cancelled},t=${fmtNum(settleZeroTrace.result.t, 3)}), inspect contact native=${inspectWorlds.length - inspectFailures.length}/${inspectWorlds.length}, rapier3d throwing dispose(rethrow=${threwExpected},bodies ${bodiesBefore}->${bodiesAfterDispose}), session reset/switch-world=${2 - transitionFailures.length}/2, reentrant nestedReset+remove=${2 - reentrantFailures.length}/2, throw-undefined(scene=${undefSceneOk},mgr=${undefMgrOk}), cross-ctx 5x fail leak-free=${2 - crossCtxFailures.length}/2, major01 reentrantCancel=${8 - major01Failures.length}/8, major02 partialCancel=${24 - major02Failures.length}/24, major05 midCancelGuard=${12 - major05Failures.length}/12` +
          (dtFailures.length > 0 ? ` [dtFail: ${dtFailures.join(",")}]` : "") +
          (inspectFailures.length > 0 ? ` [inspectFail: ${inspectFailures.join(",")}]` : "") +
          (transitionFailures.length > 0 ? ` [transFail: ${transitionFailures.join(",")}]` : "") +
          (reentrantFailures.length > 0 ? ` [reentrantFail: ${reentrantFailures.join(",")}]` : "") +
          (crossCtxFailures.length > 0 ? ` [crossCtxFail: ${crossCtxFailures.join(",")}]` : "") +
          (major01Failures.length > 0 ? ` [major01Fail: ${major01Failures.join("; ")}]` : "") +
          (major02Failures.length > 0 ? ` [major02Fail: ${major02Failures.join("; ")}]` : "") +
          (major05Failures.length > 0 ? ` [major05Fail: ${major05Failures.join("; ")}]` : ""),
      );
    }

    const tDMs = Math.round(performance.now() - tD0);
    for (const c of checks.filter((x) => x.tier === "D")) {
      console.log(`  [${c.passed ? "PASS" : "FAIL"}] ${c.id}: ${c.detail}`);
    }
    console.log(`  Tier D elapsed: ${tDMs} ms`);

    /* --------------------------------------------------------------------- */
    /* FAIL-CLOSED BUG GATE                                                  */
    /* --------------------------------------------------------------------- */
    const bugFindings = findings.filter((f) => f.severity === "BUG");
    record(
      "D",
      "GATE:zero-bug-findings",
      bugFindings.length === 0,
      bugFindings.length === 0
        ? "0 BUG findings registered across Tiers A-D"
        : `${bugFindings.length} BUG finding(s) registered: ${bugFindings.map((f) => f.subject).join("; ")}`,
    );
    const gateCheck = checks[checks.length - 1]!;
    console.log(`  [${gateCheck.passed ? "PASS" : "FAIL"}] ${gateCheck.id}: ${gateCheck.detail}`);

    /* --------------------------------------------------------------------- */
    /* COMPLETE HONEST DIAGNOSTIC SUMMARY & ENUMERATIONS                     */
    /* --------------------------------------------------------------------- */
    const totalMs = Math.round(performance.now() - tStart);
    console.log("\n================================================================================");
    console.log("DIAGNOSTIC DETAILS & ENUMERATIONS");
    console.log("================================================================================");

    // 1. Expected allowlisted & unexpected zero-absorbed finished presets in Tier B
    console.log(
      `\n[1] Zero-Absorbed Finished Presets in Tier B (allowlisted=${allowlistedZeroAbs.length}/${Object.keys(EXPECTED_ZERO_ABSORPTION_PRESETS).length}, unexpected=${unexpectedZeroAbs.length}):`,
    );
    if (allowlistedZeroAbs.length === 0) {
      console.log("  Allowlisted: (none)");
    } else {
      for (const item of allowlistedZeroAbs) {
        const r = item.runs[0]!;
        const rationale = EXPECTED_ZERO_ABSORPTION_PRESETS[item.preset.id] ?? item.reason;
        console.log(
          `  - [ALLOWLISTED] ${item.preset.id} [${item.preset.group}@${r.world}] ` +
            `in=${fmtNum(r.inflow)} abs=${fmtNum(r.absorbed)} unh=${fmtNum(r.unhandled)} held=${fmtNum(r.held)} | ${rationale}`,
        );
      }
    }
    if (unexpectedZeroAbs.length > 0) {
      for (const item of unexpectedZeroAbs) {
        const r = item.runs[0]!;
        console.log(
          `  - [UNEXPECTED BUG] ${item.preset.id} [${item.preset.group}@${r.world}] ` +
            `in=${fmtNum(r.inflow)} abs=${fmtNum(r.absorbed)} unh=${fmtNum(r.unhandled)} held=${fmtNum(r.held)} | ${item.reason}`,
        );
      }
    }

    // 2. Absorbed-only / zero-metric-delta finished presets in Tier B
    console.log(
      `\n[2] Finished Presets with Absorbed > 0 but Zero World Metric Delta in Tier B (${livenessBuckets["absorbed-no-delta"].length}):`,
    );
    if (livenessBuckets["absorbed-no-delta"].length === 0) {
      console.log("  (none)");
    } else {
      for (const item of livenessBuckets["absorbed-no-delta"]) {
        const r = item.runs[0]!;
        console.log(
          `  - ${item.preset.id} [${item.preset.group}@${r.world}] ` +
            `in=${fmtNum(r.inflow)} abs=${fmtNum(r.absorbed)} unh=${fmtNum(r.unhandled)} held=${fmtNum(r.held)} | ${item.reason}`,
        );
      }
    }

    // 3. Extended-only presets (mutated world state outside scene.metrics())
    console.log(
      `\n[3] Extended-State-Only Presets (e.g. waterTiles / teleport / activeModifiers outside scene.metrics()) (${livenessBuckets["extended-only"].length}):`,
    );
    for (const item of livenessBuckets["extended-only"]) {
      const r = item.runs[0]!;
      console.log(
        `  - ${item.preset.id} [${item.preset.group}@${r.world}] ` +
          `active=${r.activeRuns} in=${fmtNum(r.inflow)} abs=${fmtNum(r.absorbed)} unh=${fmtNum(r.unhandled)} held=${fmtNum(r.held)} | ${item.reason}`,
      );
    }

    // 4. Armed / sealed hold presets still active at 4.5s with 0 delta
    console.log(
      `\n[4] Armed / Sealed Holds Still Active at 4.5s with Zero Delta (${livenessBuckets["armed-hold"].length}):`,
    );
    for (const item of livenessBuckets["armed-hold"]) {
      const r = item.runs[0]!;
      console.log(
        `  - ${item.preset.id} [${item.preset.group}@${r.world}] ` +
          `active=${r.activeRuns} in=${fmtNum(r.inflow)} abs=${fmtNum(r.absorbed)} unh=${fmtNum(r.unhandled)} held=${fmtNum(r.held)} | ${item.reason}`,
      );
    }

    // 5. Scene held-ledger accounting discrepancies in Tier B
    console.log(
      `\n[5] Active-Run Scene Ledger 'held' Accounting Discrepancies in Tier B (${tierBHeldBugs.length}):`,
    );
    if (tierBHeldBugs.length === 0) {
      console.log("  (none)");
    } else {
      for (const hb of tierBHeldBugs) {
        console.log(
          `  - ${hb.presetId}@${hb.world}: in=${fmtNum(hb.inflow)} abs=${fmtNum(hb.absorbed)} unh=${fmtNum(hb.unhandled)} held=${fmtNum(hb.held)} diff=${fmtNum(hb.diff)} (${hb.reason})`,
        );
      }
    }

    // 6. Consolidated Findings & Actionable Bug Report
    console.log(`\n[6] Consolidated Findings (${findings.length}):`);
    for (const f of findings) {
      console.log(`  [${f.severity}][Tier ${f.tier}] ${f.subject}: ${f.detail}`);
    }

    // Final Tier Pass/Fail & Transparent Coverage Summary Table
    const tierCTotalRuns = matrixStats.reduce((a, b) => a + b.runs, 0);
    const tierDCheckCount = checks.filter((c) => c.tier === "D").length;
    console.log("\n================================================================================");
    console.log("FINAL 4-TIER AUDIT SUMMARY");
    console.log("================================================================================");
    console.log("  Coverage:");
    console.log(`    - Tier A: ${ALL_PRESETS.length} presets + ${wandDecks.length} wand decks (schema, compile, orthogonality, lossless round-trip)`);
    console.log(`    - Tier B: ${ALL_PRESETS.length} presets in designated primary worlds [${tierBTotalRuns} live runs] (${unexpectedZeroAbs.length} unexpected zero-absorption, ${allowlistedZeroAbs.length}/${Object.keys(EXPECTED_ZERO_ABSORPTION_PRESETS).length} allowlisted standoff/defensive/utility)`);
    console.log(`    - Tier C: ${tierCPresets.length} curated cross-world presets domain-filtered across all ${WORLD_NAMES.length} worlds [${tierCTotalRuns} live runs]`);
    console.log(`    - Tier D: ${tierDCheckCount} contrast/invariant checks (including fail-closed BUG gate)`);
    for (const tier of ["A", "B", "C", "D"] as const) {
      const tc = checks.filter((c) => c.tier === tier);
      const passed = tc.filter((c) => c.passed).length;
      const failed = tc.length - passed;
      console.log(`  Tier ${tier}: ${passed}/${tc.length} passed, ${failed} failed`);
    }
    const totalPassed = checks.filter((c) => c.passed).length;
    const totalFailed = checks.length - totalPassed;
    console.log(
      `  TOTAL : ${totalPassed}/${checks.length} checks passed, ${totalFailed} failed | elapsed: ${totalMs} ms`,
    );
    console.log("================================================================================");

    if (totalFailed > 0 || bugFindings.length > 0) {
      process.exitCode = 1;
    }
  } finally {
    for (const g of compiledPresetGraphs.values()) g.release();
    bundle.lexicon.release();
  }
}

main();
