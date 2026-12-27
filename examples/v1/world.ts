/**
 * Deterministic 2D simulation world and stateless OGMR v1.0.0 World-Adapter.
 *
 * Demonstrates:
 * - Split 9-callback stateless `Adapter<SimWorld>` (`inChannelOpen`, `inChannelStep`,
 *   `inChannelClose`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`,
 *   `outChannelClose`, `mergeLoci`, `diagnostic`) and all 4 scoped callback contexts
 *   (`ChannelOpenContext`, `InChannelContext`, `OutChannelContext`, `LocusSink`)
 * - Same-concept `FlowKind.PULSE` vs `FlowKind.CONTINUOUS` duality on `projectile`:
 *   - Fireball (`IN -> LIF -> projectile`): `outChannelOpen` observes `FlowKind.PULSE`,
 *     sets finite flight bandwidth (`B_eff = upkeepRate`), flies with `outLocus`
 *     tracking in `outChannelStream`, and unseals on impact/close into `outChannelPulse`
 *   - Flamethrower (`IN -> projectile`): `outChannelOpen` observes `FlowKind.CONTINUOUS`,
 *     keeps `B_eff = +Infinity`, and streams continuous flame-jet damage in `outChannelStream`
 * - Locus fiber separation (`x_in` upstream provenance vs persistent world-owned `x_out`)
 * - Bandwidth-sliced control volumes: finite upkeep (`shield`), sealed holds (`B_eff = 0`
 *   `mine`), piercing `REST` self-loop relay, and zero-recoil `cancel(world)` rollback
 */
import assert from "node:assert/strict";

import {
  Adapter,
  AdapterBuilder,
  CloseReason,
  CONCEPT_ID_NONE,
  Context,
  decodeJsonLocus,
  encodeJsonLocus,
  Execution,
  ExecutionState,
  FlowKind,
  type ChannelId,
  type DiagnosticInfo,
  type LocusMergeEntry,
  type MeasureId,
  type OutChannelContext,
} from "../../bindings/node/src/index.ts";
import {
  EMIT_PARAM,
  MINE_PARAM,
  ORBIT_PARAM,
  PROJECTILE_PARAM,
  SHIELD_PARAM,
  type ShowcaseLexiconIds,
  type ShowcaseMeasures,
} from "./lexicon.ts";

/* ========================================================================= */
/* 1. Polymorphic Locus Union                                                */
/* ========================================================================= */

export interface PointLocus {
  readonly kind: "point";
  readonly x: number;
  readonly y: number;
  readonly dirX?: number;
  readonly dirY?: number;
  readonly label?: string;
}

export interface EntityRefLocus {
  readonly kind: "entity";
  readonly entityId: number;
  readonly x: number;
  readonly y: number;
  readonly dirX: number;
  readonly dirY: number;
}

export interface OrbitFrameLocus {
  readonly kind: "orbit";
  readonly hostEntityId: number | null;
  readonly angle: number;
  readonly radius: number;
  readonly x: number;
  readonly y: number;
}

export interface TargetHitLocus {
  readonly kind: "hit";
  readonly targetId: string;
  readonly x: number;
  readonly y: number;
  readonly sourceEntityId?: number;
  readonly wet?: boolean;
}

export interface MergedLocus {
  readonly kind: "merged";
  readonly x: number;
  readonly y: number;
  readonly sources: readonly string[];
}

export type SimLocus =
  | PointLocus
  | EntityRefLocus
  | OrbitFrameLocus
  | TargetHitLocus
  | MergedLocus;

function locusPosition(loc: SimLocus | undefined): { x: number; y: number } {
  if (!loc) return { x: 0, y: 0 };
  return { x: loc.x, y: loc.y };
}

function locusSourceLabels(loc: SimLocus | undefined): readonly string[] {
  if (!loc) return [];
  switch (loc.kind) {
    case "point":
      return loc.label ? [loc.label] : [];
    case "entity":
      return [`entity#${loc.entityId}`];
    case "orbit":
      return loc.hostEntityId !== null ? [`orbit#${loc.hostEntityId}`] : ["orbit"];
    case "hit":
      return [loc.targetId];
    case "merged":
      return loc.sources;
  }
}

/* ========================================================================= */
/* 2. Simulation World Entities & Accounting                                 */
/* ========================================================================= */

export interface SimTarget {
  readonly id: string;
  x: number;
  y: number;
  vx: number;
  vy: number;
  readonly radius: number;
  hp: number;
  readonly maxHp: number;
  wet: boolean;
  readonly ally: boolean;
  damageTaken: number;
  damageByMeasure: Map<string, number>;
  healingReceived: number;
}

export interface ProjectileEntity {
  readonly id: number;
  readonly kind: "projectile";
  channelId: ChannelId;
  readonly measureId: MeasureId;
  x: number;
  y: number;
  dirX: number;
  dirY: number;
  readonly speed: number;
  readonly upkeepRate: number;
  readonly maxRange: number;
  pierceLeft: number;
  traveled: number;
  alive: boolean;
  pierceRelay: boolean;
  readonly hitTargets: Set<string>;
}

export interface FlameJetChannel {
  readonly channelId: ChannelId;
  readonly measureId: MeasureId;
  readonly x: number;
  readonly y: number;
  readonly dirX: number;
  readonly dirY: number;
  readonly maxRange: number;
}

export interface OrbitEntity {
  readonly id: number;
  readonly kind: "orbit";
  readonly channelId: ChannelId;
  readonly measureId: MeasureId;
  readonly hostEntityId: number | null;
  angle: number;
  readonly radius: number;
  readonly angularSpeed: number;
  readonly duration: number;
  elapsed: number;
  x: number;
  y: number;
  alive: boolean;
}

export interface MineEntity {
  readonly id: number;
  readonly kind: "mine";
  readonly channelId: ChannelId;
  readonly measureId: MeasureId;
  readonly x: number;
  readonly y: number;
  readonly triggerRadius: number;
  alive: boolean;
}

export type SimEntity = ProjectileEntity | OrbitEntity | MineEntity;

export interface SupplyRule {
  readonly measureId?: MeasureId;
  readonly entryIndex?: number;
  readonly label?: string;
  readonly bandwidth?: number;
  readonly origin?: {
    readonly x: number;
    readonly y: number;
    readonly dirX?: number;
    readonly dirY?: number;
  };
  /** Supply per positive-dt tick (index 0 = first step). When exhausted, IN closes. */
  readonly pulses: readonly number[];
  /** Close IN on the same tick after supplying the final pulse (default true). */
  readonly closeAfterLast?: boolean;
}

export interface InChannelBinding {
  readonly rule: SupplyRule;
  pulseCursor: number;
}

export interface SimWorldOptions {
  readonly name: string;
  readonly supplyRules: readonly SupplyRule[];
  readonly targets?: readonly Omit<SimTarget, "damageTaken" | "damageByMeasure" | "healingReceived">[];
  readonly wallX?: number | null;
  readonly zigzagAngleRad?: number;
  readonly fanSpreadRad?: number;
}

export class SimWorld {
  readonly name: string;
  readonly supplyRules: readonly SupplyRule[];
  readonly targets: SimTarget[];
  wallX: number | null;
  readonly zigzagAngleRad: number;
  readonly fanSpreadRad: number;

  tick = 0;
  time = 0;
  shatterShield = false;
  shieldActive = false;
  shieldOpens = 0;
  shieldUpkeepPaid = 0;
  readonly shieldCloseReasons: CloseReason[] = [];

  nextEntityId = 1;
  readonly entities = new Map<number, SimEntity>();
  readonly channelToEntity = new Map<ChannelId, number>();
  readonly flameJets = new Map<ChannelId, FlameJetChannel>();
  readonly inBindings = new Map<ChannelId, InChannelBinding>();
  openedInCount = 0;
  readonly siblingSpawnCounts = new Map<string, number>();

  readonly inflow = new Map<string, number>();
  readonly absorbed = new Map<string, number>();
  readonly unhandled = new Map<string, number>();
  readonly damageByMeasure = new Map<string, number>();
  readonly projectileFlowKinds: FlowKind[] = [];
  healed = 0;
  orbitTicks = 0;
  entitiesSpawned = 0;
  flameJetsOpened = 0;
  flameJetTicks = 0;
  flameJetDamage = 0;
  pulseSteps = 0;
  streamSteps = 0;
  hits = 0;
  emitCount = 0;
  minesArmed = 0;
  minesTriggered = 0;
  wetSensorHits = 0;
  wetSensorDry = 0;
  mergeLociCalls = 0;
  lastMergedSources: readonly string[] = [];
  fiberIsolationVerified = false;
  orbitHostMatched = false;
  outNoneSawNullCtx = false;
  readonly diagnostics: DiagnosticInfo[] = [];
  readonly events: string[] = [];

  constructor(opts: SimWorldOptions) {
    this.name = opts.name;
    this.supplyRules = opts.supplyRules;
    this.targets = (opts.targets ?? []).map((t) => ({
      ...t,
      damageTaken: 0,
      damageByMeasure: new Map<string, number>(),
      healingReceived: 0,
    }));
    this.wallX = opts.wallX ?? null;
    this.zigzagAngleRad = opts.zigzagAngleRad ?? 0;
    this.fanSpreadRad = opts.fanSpreadRad ?? 0;
  }

  advanceTargets(dt: number): void {
    for (const target of this.targets) {
      if (target.hp > 0) {
        target.x += target.vx * dt;
        target.y += target.vy * dt;
      }
    }
  }

  recordInflow(measureName: string, amount: number): void {
    if (amount <= 0) return;
    this.inflow.set(measureName, (this.inflow.get(measureName) ?? 0) + amount);
  }

  recordAbsorbed(measureName: string, amount: number): void {
    if (amount <= 0) return;
    this.absorbed.set(measureName, (this.absorbed.get(measureName) ?? 0) + amount);
  }

  recordUnhandled(measureName: string, amount: number): void {
    if (amount <= 0) return;
    this.unhandled.set(measureName, (this.unhandled.get(measureName) ?? 0) + amount);
  }

  recordDamage(measureName: string, amount: number): void {
    if (amount <= 0) return;
    this.damageByMeasure.set(
      measureName,
      (this.damageByMeasure.get(measureName) ?? 0) + amount,
    );
  }

  getInflow(measureName: string): number {
    return this.inflow.get(measureName) ?? 0;
  }

  getAbsorbed(measureName: string): number {
    return this.absorbed.get(measureName) ?? 0;
  }

  getUnhandled(measureName: string): number {
    return this.unhandled.get(measureName) ?? 0;
  }

  getDamage(measureName: string): number {
    return this.damageByMeasure.get(measureName) ?? 0;
  }

  totalInflow(): number {
    let sum = 0;
    for (const v of this.inflow.values()) sum += v;
    return sum;
  }

  totalAbsorbed(): number {
    let sum = 0;
    for (const v of this.absorbed.values()) sum += v;
    return sum;
  }

  totalUnhandled(): number {
    let sum = 0;
    for (const v of this.unhandled.values()) sum += v;
    return sum;
  }

  totalDamage(): number {
    let sum = 0;
    for (const v of this.damageByMeasure.values()) sum += v;
    return sum;
  }

  findTarget(id: string): SimTarget | undefined {
    return this.targets.find((t) => t.id === id);
  }
}

/* ========================================================================= */
/* 3. Geometry & Concept Action Helpers                                      */
/* ========================================================================= */

function normalizeDir(dx: number, dy: number): { dirX: number; dirY: number } {
  const len = Math.hypot(dx, dy);
  if (len <= 1e-12) return { dirX: 1, dirY: 0 };
  return { dirX: dx / len, dirY: dy / len };
}

function rotateDir(
  dx: number,
  dy: number,
  angleRad: number,
): { dirX: number; dirY: number } {
  const c = Math.cos(angleRad);
  const s = Math.sin(angleRad);
  return normalizeDir(dx * c - dy * s, dx * s + dy * c);
}

function entityToLocus(ent: ProjectileEntity): EntityRefLocus {
  return {
    kind: "entity",
    entityId: ent.id,
    x: ent.x,
    y: ent.y,
    dirX: ent.dirX,
    dirY: ent.dirY,
  };
}

function orbitToLocus(orb: OrbitEntity): OrbitFrameLocus {
  return {
    kind: "orbit",
    hostEntityId: orb.hostEntityId,
    angle: orb.angle,
    radius: orb.radius,
    x: orb.x,
    y: orb.y,
  };
}

/**
 * Earliest intersection parameter t in [0, 1] of a segment (x0,y0)->(x1,y1)
 * with a disk centered at (cx,cy) of radius r.
 */
function segmentDiskHitT(
  x0: number,
  y0: number,
  x1: number,
  y1: number,
  cx: number,
  cy: number,
  r: number,
): number | null {
  const vx = x1 - x0;
  const vy = y1 - y0;
  const fx = x0 - cx;
  const fy = y0 - cy;
  const a = vx * vx + vy * vy;
  if (a <= 1e-12) {
    return fx * fx + fy * fy <= r * r ? 0 : null;
  }
  const b = 2 * (fx * vx + fy * vy);
  const c = fx * fx + fy * fy - r * r;
  if (c <= 0) return 0;
  const disc = b * b - 4 * a * c;
  if (disc < 0) return null;
  const t = (-b - Math.sqrt(disc)) / (2 * a);
  if (t >= 0 && t <= 1) return t;
  return null;
}

function pickSupplyRule(
  world: SimWorld,
  measureId: MeasureId,
  entryIndex: number,
): SupplyRule {
  for (const r of world.supplyRules) {
    if (r.entryIndex !== undefined && r.entryIndex === entryIndex) return r;
  }
  for (const r of world.supplyRules) {
    if (r.measureId !== undefined && r.measureId === measureId) return r;
  }
  return world.supplyRules[entryIndex] ?? world.supplyRules[0] ?? { pulses: [100], closeAfterLast: true };
}

function openParam(
  params: readonly number[],
  index: number,
  fallback: number,
): number {
  return params[index] ?? fallback;
}

function handleEmit(
  world: SimWorld,
  measureId: MeasureId,
  measureName: string,
  params: readonly number[],
  budget: number,
  inLocusBytes: Uint8Array,
  ctx: OutChannelContext,
  measures: ShowcaseMeasures,
): void {
  if (budget <= 0) return;
  ctx.consume(budget);
  world.recordAbsorbed(measureName, budget);
  world.emitCount++;

  const loc = decodeJsonLocus<SimLocus>(inLocusBytes);
  const pos = locusPosition(loc);
  const radius = openParam(params, EMIT_PARAM.radius, 2.0);

  if (loc?.kind === "merged") {
    world.lastMergedSources = loc.sources;
  }

  if (measureId === measures.mana) {
    world.healed += budget;
    const allies = world.targets.filter(
      (t) => t.ally && Math.hypot(t.x - pos.x, t.y - pos.y) <= radius + t.radius,
    );
    if (allies.length > 0) {
      const share = budget / allies.length;
      for (const ally of allies) {
        ally.hp = Math.min(ally.maxHp, ally.hp + share);
        ally.healingReceived += share;
      }
    }
  } else {
    world.recordDamage(measureName, budget);
    if (loc?.kind === "hit") {
      const target = world.findTarget(loc.targetId);
      if (target && !target.ally) {
        target.hp = Math.max(0, target.hp - budget);
        target.damageTaken += budget;
        target.damageByMeasure.set(
          measureName,
          (target.damageByMeasure.get(measureName) ?? 0) + budget,
        );
      }
    } else {
      const enemies = world.targets.filter(
        (t) => !t.ally && t.hp > 0 && Math.hypot(t.x - pos.x, t.y - pos.y) <= radius + t.radius,
      );
      if (enemies.length > 0) {
        const share = budget / enemies.length;
        for (const enemy of enemies) {
          enemy.hp = Math.max(0, enemy.hp - share);
          enemy.damageTaken += share;
          enemy.damageByMeasure.set(
            measureName,
            (enemy.damageByMeasure.get(measureName) ?? 0) + share,
          );
        }
      }
    }
  }
}

function handleWetSensor(
  world: SimWorld,
  budget: number,
  inLocusBytes: Uint8Array,
  ctx: OutChannelContext,
): void {
  if (budget <= 0) return;
  const loc = decodeJsonLocus<SimLocus>(inLocusBytes);
  let probed: SimTarget | undefined;
  if (loc?.kind === "hit") {
    probed = world.findTarget(loc.targetId);
  } else {
    const pos = locusPosition(loc);
    let bestDist = Infinity;
    for (const t of world.targets) {
      if (t.ally) continue;
      const d = Math.hypot(t.x - pos.x, t.y - pos.y);
      if (d < bestDist) {
        bestDist = d;
        probed = t;
      }
    }
  }

  // Pass-through sensor: consume 0 and route 70% to MATCH when target is wet
  ctx.consume(0);
  if (probed && probed.wet) {
    world.wetSensorHits++;
    const hitLoc: TargetHitLocus = {
      kind: "hit",
      targetId: probed.id,
      x: probed.x,
      y: probed.y,
      wet: true,
    };
    ctx.addMatch(encodeJsonLocus(hitLoc), 0.7);
  } else {
    world.wetSensorDry++;
  }
}

/* ========================================================================= */
/* 4. Stateless Immutable 9-Callback Adapter<SimWorld>                       */
/* ========================================================================= */

/**
 * Builds ONE stateless immutable `Adapter<SimWorld>` reused across all examples.
 * Zero mutable state is captured inside the adapter; every callback operates
 * strictly on the per-step `world` parameter.
 */
export function createWorldAdapter(
  ctx: Context,
  lexIds: ShowcaseLexiconIds,
): Adapter<SimWorld> {
  const { measures, concepts, measureNames } = lexIds;
  const mName = (id: MeasureId): string => measureNames.get(id) ?? `m#${id}`;

  using ab = new AdapterBuilder<SimWorld>(ctx);

  // ---- 1. inChannelOpen (optional) ----
  ab.setInChannelOpen((world, info, channelOpenCtx) => {
    const entryIdx = world.openedInCount++;
    const rule = pickSupplyRule(world, info.measureId, entryIdx);
    world.inBindings.set(info.channelId, { rule, pulseCursor: 0 });
    if (rule.bandwidth !== undefined) {
      channelOpenCtx.setBandwidth(rule.bandwidth);
    }
    const origin = rule.origin;
    const inLoc = decodeJsonLocus<SimLocus>(info.inLocus);
    const basePos = origin ?? locusPosition(inLoc);
    const point: PointLocus = {
      kind: "point",
      x: basePos.x,
      y: basePos.y,
      dirX: origin?.dirX ?? (inLoc?.kind === "point" ? inLoc.dirX : 1),
      dirY: origin?.dirY ?? (inLoc?.kind === "point" ? inLoc.dirY : 0),
      label: rule.label ?? mName(info.measureId),
    };
    channelOpenCtx.setOutLocus(encodeJsonLocus(point));
  });

  // ---- 2. inChannelStep (required) ----
  ab.setInChannelStep((world, info, inChannelCtx) => {
    const measureName = mName(info.measureId);
    const binding = world.inBindings.get(info.channelId);
    if (!binding) {
      inChannelCtx.close();
      return;
    }
    if (info.dTau <= 0) {
      return;
    }
    const { rule } = binding;
    const closeAfterLast = rule.closeAfterLast ?? true;
    if (binding.pulseCursor < rule.pulses.length) {
      const amt = rule.pulses[binding.pulseCursor]!;
      binding.pulseCursor++;
      if (amt > 0) {
        inChannelCtx.supply(amt);
        world.recordInflow(measureName, amt);
      }
      if (closeAfterLast && binding.pulseCursor >= rule.pulses.length) {
        inChannelCtx.close();
      }
    } else {
      inChannelCtx.close();
    }
  });

  // ---- 3. inChannelClose (optional) ----
  ab.setInChannelClose((world, info) => {
    world.inBindings.delete(info.channelId);
  });

  // ---- 4. outChannelOpen (required; never called for OUT(NONE)) ----
  ab.setOutChannelOpen((world, info, channelOpenCtx) => {
    assert.notEqual(info.conceptId, CONCEPT_ID_NONE, "outChannelOpen must never be called for OUT(NONE)");
    const inLoc = decodeJsonLocus<SimLocus>(info.inLocus);

    if (info.conceptId === concepts.projectile) {
      world.projectileFlowKinds.push(info.flowKind);

      // Same-concept duality:
      //   FlowKind.CONTINUOUS -> Flamethrower (keep B_eff = +Infinity, stream continuous flame jet!)
      //   FlowKind.PULSE      -> Fireball / Ballistic Carrier (set finite B_eff = upkeepRate!)
      if (info.flowKind === FlowKind.CONTINUOUS) {
        const pos = locusPosition(inLoc);
        let dirX = 1;
        let dirY = 0;
        if (inLoc?.kind === "point" && inLoc.dirX !== undefined) {
          ({ dirX, dirY } = normalizeDir(inLoc.dirX, inLoc.dirY ?? 0));
        } else if (inLoc?.kind === "entity") {
          ({ dirX, dirY } = normalizeDir(inLoc.dirX, inLoc.dirY));
        }
        const maxRange = openParam(info.params, PROJECTILE_PARAM.maxRange, 30);
        const jet: FlameJetChannel = {
          channelId: info.channelId,
          measureId: info.measureId,
          x: pos.x,
          y: pos.y,
          dirX,
          dirY,
          maxRange,
        };
        world.flameJets.set(info.channelId, jet);
        world.flameJetsOpened++;
        // Keep B_eff = +Infinity (default) and isolate nozzle outLocus from inLocus
        const nozzleLoc: PointLocus = {
          kind: "point",
          x: pos.x,
          y: pos.y,
          dirX,
          dirY,
          label: "flame-jet-nozzle",
        };
        channelOpenCtx.setOutLocus(encodeJsonLocus(nozzleLoc));
        world.events.push(
          `open continuous flame-jet (${mName(jet.measureId)}) range=${jet.maxRange}`,
        );
        return;
      }

      // FlowKind.PULSE: check if continuing an existing piercing projectile via REST self-loop
      if (inLoc?.kind === "entity") {
        const prev = world.entities.get(inLoc.entityId);
        if (prev?.kind === "projectile" && prev.pierceRelay) {
          prev.pierceRelay = false;
          prev.alive = true;
          prev.channelId = info.channelId;
          world.channelToEntity.set(info.channelId, prev.id);
          channelOpenCtx.setBandwidth(prev.upkeepRate);
          channelOpenCtx.setOutLocus(encodeJsonLocus(entityToLocus(prev)));
          return;
        }
      }

      const pos = locusPosition(inLoc);
      let dirX = 1;
      let dirY = 0;
      const initialHitTargets = new Set<string>();
      if (inLoc?.kind === "point" && inLoc.dirX !== undefined) {
        ({ dirX, dirY } = normalizeDir(inLoc.dirX, inLoc.dirY ?? 0));
      } else if (inLoc?.kind === "entity") {
        ({ dirX, dirY } = normalizeDir(inLoc.dirX, inLoc.dirY));
        if (world.zigzagAngleRad !== 0) {
          const sign = inLoc.entityId % 2 === 1 ? 1 : -1;
          ({ dirX, dirY } = rotateDir(dirX, dirY, sign * world.zigzagAngleRad));
        } else if (world.fanSpreadRad !== 0) {
          const key = `${inLoc.entityId}`;
          const siblingIdx = world.siblingSpawnCounts.get(key) ?? 0;
          world.siblingSpawnCounts.set(key, siblingIdx + 1);
          const step = Math.ceil(siblingIdx / 2);
          const sign = siblingIdx % 2 === 1 ? 1 : -1;
          const offset = siblingIdx === 0 ? 0 : sign * step * world.fanSpreadRad;
          ({ dirX, dirY } = rotateDir(dirX, dirY, offset));
        }
      } else if (inLoc?.kind === "hit") {
        // Trigger-spawned payloads launch past the triggering body without immediate self-block at t=0
        initialHitTargets.add(inLoc.targetId);
        const key = `hit:${inLoc.targetId}:${inLoc.sourceEntityId ?? 0}`;
        const siblingIdx = world.siblingSpawnCounts.get(key) ?? 0;
        world.siblingSpawnCounts.set(key, siblingIdx + 1);
        const spread = world.fanSpreadRad !== 0 ? world.fanSpreadRad : 0.35;
        const step = Math.ceil(siblingIdx / 2);
        const sign = siblingIdx % 2 === 1 ? 1 : -1;
        const offset = siblingIdx === 0 ? 0 : sign * step * spread;
        ({ dirX, dirY } = rotateDir(1, 0, offset));
      }

      const upkeepRate = openParam(info.params, PROJECTILE_PARAM.upkeepRate, 10);
      const ent: ProjectileEntity = {
        id: world.nextEntityId++,
        kind: "projectile",
        channelId: info.channelId,
        measureId: info.measureId,
        x: pos.x,
        y: pos.y,
        dirX,
        dirY,
        speed: openParam(info.params, PROJECTILE_PARAM.speed, 10),
        upkeepRate,
        maxRange: openParam(info.params, PROJECTILE_PARAM.maxRange, 30),
        pierceLeft: Math.round(openParam(info.params, PROJECTILE_PARAM.pierceCount, 0)),
        traveled: 0,
        alive: true,
        pierceRelay: false,
        hitTargets: initialHitTargets,
      };
      world.entities.set(ent.id, ent);
      world.channelToEntity.set(info.channelId, ent.id);
      world.entitiesSpawned++;
      // Finite flight bandwidth B_eff = upkeepRate routes flight ticks through outChannelStream!
      channelOpenCtx.setBandwidth(upkeepRate);
      channelOpenCtx.setOutLocus(encodeJsonLocus(entityToLocus(ent)));
      world.events.push(
        `spawn projectile#${ent.id} (${mName(ent.measureId)}, B_eff=${upkeepRate}) at (${ent.x.toFixed(1)},${ent.y.toFixed(1)})`,
      );
      return;
    }

    if (info.conceptId === concepts.orbit) {
      const hostEntityId = inLoc?.kind === "entity" ? inLoc.entityId : null;
      const host = hostEntityId !== null ? world.entities.get(hostEntityId) : undefined;
      const center = host ? { x: host.x, y: host.y } : locusPosition(inLoc);
      const radius = openParam(info.params, ORBIT_PARAM.radius, 2);
      const angularSpeed = openParam(info.params, ORBIT_PARAM.angularSpeed, 4);
      const duration = openParam(info.params, ORBIT_PARAM.duration, 5);

      const orb: OrbitEntity = {
        id: world.nextEntityId++,
        kind: "orbit",
        channelId: info.channelId,
        measureId: info.measureId,
        hostEntityId,
        angle: 0,
        radius,
        angularSpeed,
        duration,
        elapsed: 0,
        x: center.x + radius,
        y: center.y,
        alive: true,
      };
      world.entities.set(orb.id, orb);
      world.channelToEntity.set(info.channelId, orb.id);
      world.entitiesSpawned++;
      channelOpenCtx.setOutLocus(encodeJsonLocus(orbitToLocus(orb)));
      world.events.push(
        `spawn orbit#${orb.id} (${mName(orb.measureId)}) around host=${hostEntityId ?? "point"}`,
      );
      return;
    }

    if (info.conceptId === concepts.shield) {
      const upkeepRate = openParam(info.params, SHIELD_PARAM.upkeepRate, 10);
      channelOpenCtx.setBandwidth(upkeepRate);
      world.shieldActive = true;
      world.shieldOpens++;
      world.events.push(`shield opened (B_eff=${upkeepRate})`);
      return;
    }

    if (info.conceptId === concepts.mine) {
      const pos = locusPosition(inLoc);
      const triggerRadius = openParam(info.params, MINE_PARAM.triggerRadius, 3);
      const mine: MineEntity = {
        id: world.nextEntityId++,
        kind: "mine",
        channelId: info.channelId,
        measureId: info.measureId,
        x: pos.x,
        y: pos.y,
        triggerRadius,
        alive: true,
      };
      world.entities.set(mine.id, mine);
      world.channelToEntity.set(info.channelId, mine.id);
      world.entitiesSpawned++;
      world.minesArmed++;
      // Explicit B_eff = 0 holds the armed mine's charge 100% sealed until proximity trigger!
      channelOpenCtx.setBandwidth(0);
      const mineLoc: EntityRefLocus = {
        kind: "entity",
        entityId: mine.id,
        x: mine.x,
        y: mine.y,
        dirX: 1,
        dirY: 0,
      };
      channelOpenCtx.setOutLocus(encodeJsonLocus(mineLoc));
      world.events.push(`arm mine#${mine.id} at (${mine.x.toFixed(1)},${mine.y.toFixed(1)})`);
    }
  });

  // ---- 5. outChannelPulse (required: instantaneous PULSE with B_eff=+Inf & discrete OUT(NONE)) ----
  ab.setOutChannelPulse((world, info, outChannelCtx) => {
    const measureName = mName(info.measureId);
    if (info.conceptId === CONCEPT_ID_NONE) {
      assert.equal(outChannelCtx, null, "discrete OUT(NONE) must pass null OutChannelContext");
      world.outNoneSawNullCtx = true;
      world.recordUnhandled(measureName, info.budget);
      return;
    }

    assert.notEqual(outChannelCtx, null);
    world.pulseSteps++;

    if (info.conceptId === concepts.emit) {
      handleEmit(world, info.measureId, measureName, info.params, info.budget, info.inLocus, outChannelCtx!, measures);
      return;
    }

    if (info.conceptId === concepts.wetSensor) {
      handleWetSensor(world, info.budget, info.inLocus, outChannelCtx!);
      return;
    }

    outChannelCtx!.consume(info.budget);
    world.recordAbsorbed(measureName, info.budget);
  });

  // ---- 6. outChannelStream (required: CONTINUOUS, PULSE with finite B_eff, & continuous OUT(NONE)) ----
  ab.setOutChannelStream((world, info, outChannelCtx) => {
    const measureName = mName(info.measureId);
    if (info.conceptId === CONCEPT_ID_NONE) {
      assert.equal(outChannelCtx, null, "continuous OUT(NONE) must pass null OutChannelContext");
      world.outNoneSawNullCtx = true;
      world.recordUnhandled(measureName, info.budget);
      return;
    }

    assert.notEqual(outChannelCtx, null);
    world.streamSteps++;

    // ---- OUT(projectile): Continuous Flame Jet vs Ballistic Carrier ----
    if (info.conceptId === concepts.projectile) {
      const jet = world.flameJets.get(info.channelId);
      if (jet !== undefined) {
        if (info.budget <= 0) return;

        // Verify x_in _|_ x_out isolation on continuous flame-jet channel
        const inLoc = decodeJsonLocus<SimLocus>(info.inLocus);
        const outLoc = decodeJsonLocus<SimLocus>(info.outLocus);
        if (inLoc?.kind === "point" && outLoc?.kind === "point" && outLoc.label !== inLoc.label) {
          world.fiberIsolationVerified = true;
        }

        const reach =
          world.wallX !== null && jet.dirX > 0 && world.wallX >= jet.x
            ? Math.min(jet.maxRange, (world.wallX - jet.x) / jet.dirX)
            : jet.maxRange;
        const endX = jet.x + jet.dirX * reach;
        const endY = jet.y + jet.dirY * reach;

        outChannelCtx!.setOutLocus(
          encodeJsonLocus({
            kind: "point",
            x: endX,
            y: endY,
            dirX: jet.dirX,
            dirY: jet.dirY,
            label: "flame-jet-tip",
          } satisfies PointLocus),
        );

        outChannelCtx!.consume(info.budget);
        world.recordAbsorbed(measureName, info.budget);
        world.recordDamage(measureName, info.budget);
        world.flameJetTicks++;
        world.flameJetDamage += info.budget;

        const sweptEnemies = world.targets.filter(
          (t) =>
            !t.ally &&
            t.hp > 0 &&
            segmentDiskHitT(jet.x, jet.y, endX, endY, t.x, t.y, t.radius + 1.0) !== null,
        );
        if (sweptEnemies.length > 0) {
          const share = info.budget / sweptEnemies.length;
          for (const enemy of sweptEnemies) {
            enemy.hp = Math.max(0, enemy.hp - share);
            enemy.damageTaken += share;
            enemy.damageByMeasure.set(
              measureName,
              (enemy.damageByMeasure.get(measureName) ?? 0) + share,
            );
          }
        }
        return;
      }

      const entId = world.channelToEntity.get(info.channelId);
      const ent = entId !== undefined ? world.entities.get(entId) : undefined;
      if (ent?.kind !== "projectile") {
        outChannelCtx!.consume(info.budget);
        world.recordAbsorbed(measureName, info.budget);
        return;
      }

      // Newly opened relay/pierce child stepped at exitRemDt == 0 waits for the next tick
      if (info.dTau <= 0) {
        return;
      }

      const inLoc = decodeJsonLocus<SimLocus>(info.inLocus);
      const outLoc = decodeJsonLocus<SimLocus>(info.outLocus);
      if (
        inLoc !== undefined &&
        outLoc?.kind === "entity" &&
        outLoc.entityId === ent.id &&
        inLoc.kind !== "entity"
      ) {
        world.fiberIsolationVerified = true;
      }

      const dist = ent.speed * info.dTau;
      const nx = ent.x + ent.dirX * dist;
      const ny = ent.y + ent.dirY * dist;

      // Check earliest target hit
      let bestHitTarget: SimTarget | null = null;
      let bestHitT = Infinity;
      for (const target of world.targets) {
        if (target.ally || target.hp <= 0 || ent.hitTargets.has(target.id)) continue;
        const t = segmentDiskHitT(ent.x, ent.y, nx, ny, target.x, target.y, target.radius);
        if (t !== null && t < bestHitT) {
          bestHitT = t;
          bestHitTarget = target;
        }
      }

      // Check wall hit
      let wallT = Infinity;
      if (world.wallX !== null && ent.dirX > 0 && ent.x <= world.wallX && nx >= world.wallX) {
        wallT = dist > 1e-12 ? (world.wallX - ent.x) / (nx - ent.x) : 0;
      }

      // Check max range
      let rangeT = Infinity;
      if (ent.traveled + dist >= ent.maxRange - 1e-12) {
        rangeT = dist > 1e-12 ? Math.max(0, Math.min(1, (ent.maxRange - ent.traveled) / dist)) : 0;
      }

      const endT = Math.min(wallT, rangeT);

      if (bestHitTarget !== null && bestHitT <= endT) {
        ent.x += ent.dirX * dist * bestHitT;
        ent.y += ent.dirY * dist * bestHitT;
        ent.traveled += dist * bestHitT;
        ent.hitTargets.add(bestHitTarget.id);
        world.hits++;

        outChannelCtx!.setOutLocus(encodeJsonLocus(entityToLocus(ent)));

        const consumed = Math.min(info.budget, Math.max(0, info.budget * bestHitT));
        outChannelCtx!.consume(consumed);
        world.recordAbsorbed(measureName, consumed);

        const hitLocus: TargetHitLocus = {
          kind: "hit",
          targetId: bestHitTarget.id,
          x: bestHitTarget.x,
          y: bestHitTarget.y,
          sourceEntityId: ent.id,
          wet: bestHitTarget.wet,
        };

        if (ent.pierceLeft > 1) {
          ent.pierceLeft -= 1;
          ent.pierceRelay = true;
          outChannelCtx!.addMatch(encodeJsonLocus(hitLocus), 0.35);
          outChannelCtx!.close();
          world.events.push(`projectile#${ent.id} pierced ${bestHitTarget.id} (left=${ent.pierceLeft})`);
        } else {
          ent.pierceLeft = 0;
          ent.pierceRelay = false;
          outChannelCtx!.addMatch(encodeJsonLocus(hitLocus), 1.0);
          outChannelCtx!.close();
          world.events.push(`projectile#${ent.id} impacted ${bestHitTarget.id}`);
        }
        return;
      }

      if (endT <= 1) {
        ent.x += ent.dirX * dist * endT;
        ent.y += ent.dirY * dist * endT;
        ent.traveled += dist * endT;
        outChannelCtx!.setOutLocus(encodeJsonLocus(entityToLocus(ent)));

        const consumed = Math.min(info.budget, Math.max(0, info.budget * endT));
        outChannelCtx!.consume(consumed);
        world.recordAbsorbed(measureName, consumed);
        outChannelCtx!.close();
        world.events.push(
          `projectile#${ent.id} ended (${wallT <= rangeT ? "wall" : "maxRange"}) at (${ent.x.toFixed(1)},${ent.y.toFixed(1)})`,
        );
        return;
      }

      // Open flight: consume full bandwidth-sliced flight upkeep, keeping remainder sealed in Core
      ent.x = nx;
      ent.y = ny;
      ent.traveled += dist;
      outChannelCtx!.setOutLocus(encodeJsonLocus(entityToLocus(ent)));
      outChannelCtx!.consume(info.budget);
      world.recordAbsorbed(measureName, info.budget);
      return;
    }

    // ---- OUT(orbit) ----
    if (info.conceptId === concepts.orbit) {
      const entId = world.channelToEntity.get(info.channelId);
      const orb = entId !== undefined ? world.entities.get(entId) : undefined;
      if (orb?.kind !== "orbit") {
        outChannelCtx!.consume(info.budget);
        world.recordAbsorbed(measureName, info.budget);
        return;
      }

      const inLoc = decodeJsonLocus<SimLocus>(info.inLocus);
      const outLoc = decodeJsonLocus<SimLocus>(info.outLocus);
      if (inLoc?.kind === "entity" && outLoc?.kind === "orbit") {
        if (inLoc.entityId === orb.hostEntityId) {
          world.orbitHostMatched = true;
          world.fiberIsolationVerified = true;
        }
      }

      const host = orb.hostEntityId !== null ? world.entities.get(orb.hostEntityId) : undefined;
      const center = host ? { x: host.x, y: host.y } : locusPosition(inLoc);

      if (info.dTau > 0) {
        orb.angle += orb.angularSpeed * info.dTau;
        orb.elapsed += info.dTau;
        orb.x = center.x + orb.radius * Math.cos(orb.angle);
        orb.y = center.y + orb.radius * Math.sin(orb.angle);
        world.orbitTicks++;
        outChannelCtx!.setOutLocus(encodeJsonLocus(orbitToLocus(orb)));
      }

      if (info.budget > 0) {
        outChannelCtx!.consume(info.budget);
        world.recordAbsorbed(measureName, info.budget);

        const hitEnemies = world.targets.filter(
          (t) => !t.ally && t.hp > 0 && Math.hypot(t.x - orb.x, t.y - orb.y) <= orb.radius + t.radius,
        );
        if (hitEnemies.length > 0 && info.measureId !== measures.mana) {
          const share = info.budget / hitEnemies.length;
          for (const enemy of hitEnemies) {
            enemy.hp = Math.max(0, enemy.hp - share);
            enemy.damageTaken += share;
            enemy.damageByMeasure.set(
              measureName,
              (enemy.damageByMeasure.get(measureName) ?? 0) + share,
            );
          }
          world.recordDamage(measureName, info.budget);
        }
      }

      if ((host !== undefined && !host.alive) || orb.elapsed >= orb.duration) {
        outChannelCtx!.close();
      }
      return;
    }

    // ---- OUT(emit) (continuous stream) ----
    if (info.conceptId === concepts.emit) {
      handleEmit(world, info.measureId, measureName, info.params, info.budget, info.inLocus, outChannelCtx!, measures);
      return;
    }

    // ---- OUT(wet_sensor) (continuous stream) ----
    if (info.conceptId === concepts.wetSensor) {
      handleWetSensor(world, info.budget, info.inLocus, outChannelCtx!);
      return;
    }

    // ---- OUT(shield) ----
    if (info.conceptId === concepts.shield) {
      if (world.shatterShield) {
        // Zero-consumption close unseals 100% of remaining buffer into REST recoil as PULSE
        outChannelCtx!.consume(0);
        outChannelCtx!.close();
        world.events.push("shield shattered (unsealing remainder)");
        return;
      }
      if (info.budget > 0) {
        outChannelCtx!.consume(info.budget);
        world.recordAbsorbed(measureName, info.budget);
        world.shieldUpkeepPaid += info.budget;
      }
      return;
    }

    // ---- OUT(mine) (B_eff == 0 sealed hold) ----
    if (info.conceptId === concepts.mine) {
      const entId = world.channelToEntity.get(info.channelId);
      const mine = entId !== undefined ? world.entities.get(entId) : undefined;
      if (mine?.kind !== "mine") {
        outChannelCtx!.close();
        return;
      }

      const triggeredBy = world.targets.find(
        (t) =>
          !t.ally &&
          t.hp > 0 &&
          Math.hypot(t.x - mine.x, t.y - mine.y) <= mine.triggerRadius + t.radius,
      );
      if (triggeredBy) {
        world.minesTriggered++;
        outChannelCtx!.close();
        world.events.push(`mine#${mine.id} triggered by ${triggeredBy.id}`);
      }
    }
  });

  // ---- 7. outChannelClose (required; paired 1:1 with outChannelOpen; never called for OUT(NONE)) ----
  ab.setOutChannelClose((world, info) => {
    assert.notEqual(info.conceptId, CONCEPT_ID_NONE, "outChannelClose must never be called for OUT(NONE)");
    if (world.flameJets.has(info.channelId)) {
      world.flameJets.delete(info.channelId);
      return;
    }
    if (info.conceptId === concepts.shield) {
      world.shieldActive = false;
      world.shieldCloseReasons.push(info.reason);
      world.events.push(`shield closed (reason=${info.reason})`);
      return;
    }
    const entId = world.channelToEntity.get(info.channelId);
    if (entId !== undefined) {
      const ent = world.entities.get(entId);
      if (ent) {
        if (ent.kind === "projectile" && ent.pierceRelay && info.reason === CloseReason.BY_WORLD) {
          // Keep alive until pierce continuation rebinds on the same tick
        } else {
          ent.alive = false;
        }
      }
      world.channelToEntity.delete(info.channelId);
    }
  });

  // ---- 8. mergeLoci (optional) ----
  ab.setMergeLoci((world, entries: readonly LocusMergeEntry[], sink) => {
    world.mergeLociCalls++;
    let wSum = 0;
    let xSum = 0;
    let ySum = 0;
    const labels = new Set<string>();
    for (const entry of entries) {
      const w = entry.weight;
      if (w <= 0) continue;
      const loc = decodeJsonLocus<SimLocus>(entry.locus);
      const pos = locusPosition(loc);
      wSum += w;
      xSum += w * pos.x;
      ySum += w * pos.y;
      for (const lbl of locusSourceLabels(loc)) {
        labels.add(lbl);
      }
    }
    const merged: MergedLocus = {
      kind: "merged",
      x: wSum > 0 ? xSum / wSum : 0,
      y: wSum > 0 ? ySum / wSum : 0,
      sources: [...labels].sort(),
    };
    sink.write(encodeJsonLocus(merged));
    return true;
  });

  // ---- 9. diagnostic (optional) ----
  ab.setDiagnostic((world, diag) => {
    world.diagnostics.push(diag);
  });

  return ab.build();
}

/**
 * Steps an Execution to completion (or up to `maxSteps`) while advancing moving
 * targets cleanly each tick.
 */
export function runToCompletion(
  exec: Execution<SimWorld>,
  world: SimWorld,
  dt: number,
  maxSteps = 120,
  beforeTick?: (tick: number, world: SimWorld) => void,
): number {
  let steps = 0;
  while (exec.getState() === ExecutionState.ACTIVE && steps < maxSteps) {
    beforeTick?.(steps, world);
    world.advanceTargets(dt);
    exec.step(dt, world);
    world.tick++;
    world.time += dt;
    steps++;
  }
  return steps;
}
