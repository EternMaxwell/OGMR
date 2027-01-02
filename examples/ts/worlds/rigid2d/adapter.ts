/**
 * OGMR v1.0.0 Spatial World Driver for the 2D Side-View Multi-Material Rigid-Body World (`worlds/rigid2d/adapter.ts`).
 *
 * Bridges all `SpatialWorldDriver` operations onto `RigidWorld` with:
 * - Honest absorption accounting across all 20 spatial/alchemy measures (zero fake absorption).
 * - Exact shape awareness (`point`, `polygon`, `cone`, `wall`, `ring`) via `kits/physical-shapes.ts`.
 * - Multi-material body spawning/transmutation, thermodynamics, electrical conduction, physical
 *   barriers with broken-channel reporting, calibrated persistent fields, and spring tethers.
 */
import { locusEffectiveRadius, type SpatialLocusData } from '../../kits/locus.ts';
import { pointInSpatialLocus, samplePointsInSpatialLocus } from '../../kits/physical-shapes.ts';
import { distribute, makeSpatialFrame } from '../../kits/spatial.ts';
import { clamp } from '../../kits/util.ts';
import { addScaled, dist, norm, scale, type Vec3 } from '../../kits/vec.ts';
import { ALCHEMY_CONCEPTS, ALCHEMY_MEASURES } from '../../presets/lexicon.ts';
import type {
  SpatialEntitySnapshot,
  SpatialFieldKind,
  SpatialRaycastResult,
  SpatialWorldDriver,
} from '../spatial-adapter.ts';
import {
  AMBIENT_TEMP,
  MATERIAL_SPECS,
  type RigidBody,
  type RigidMaterial,
  type RigidWorld,
} from './world.ts';

const RIGID_NATIVE_MEASURES: ReadonlySet<string> = new Set<string>(ALCHEMY_MEASURES);
const RIGID_NATIVE_CONCEPTS: ReadonlySet<string> = new Set<string>(ALCHEMY_CONCEPTS);

const UP: Vec3 = [0, 1, 0];
const DEFAULT_NORMAL: Vec3 = [0, 0, 1];

const SPAWNABLE_MEASURES = new Set<string>([
  'wood',
  'stone',
  'metal',
  'ice',
  'oil',
  'gunpowder',
  'slime',
]);

interface TetherMeta {
  fromBodyId?: number;
  toBodyId?: number;
  fromPos: Vec3;
  toPos: Vec3;
  maxLength: number;
}

function isCircularLocus(locus: SpatialLocusData): boolean {
  const s = locus.shape;
  if (!s || s.kind === 'point') return true;
  if (s.kind === 'polygon') {
    const sides = Math.floor(s.sides);
    return sides < 3 || sides >= 16;
  }
  return false;
}

function calibrateFieldStrength(kind: SpatialFieldKind, value: number, g: number): number {
  const v = Number.isFinite(value) ? value : 1;
  switch (kind) {
    case 'attract':
      return clamp(v / 14, 0.05, 25);
    case 'repel':
      return clamp(v / 16, 0.05, 25);
    case 'vortex':
      return clamp(v / 15, 0.05, 25);
    case 'levitate':
      return clamp(v / g, 0.05, 12);
    case 'accelerate':
      return clamp(v - 1, 0.1, 8);
    case 'damp':
      return clamp(-Math.log(clamp(v, 0.05, 0.98)) / 5.5, 0.08, 6);
    case 'weaken':
      return clamp((v - 1) / 0.6, 0.1, 8);
    case 'anchor':
      return clamp(v / 20, 0.5, 4);
    case 'cloak':
      return clamp(1.2 - clamp(v, 0.05, 1), 0.5, 1.5);
  }
}

export function createRigidDriver(world: RigidWorld): SpatialWorldDriver {
  const fieldKinds = new Map<number, SpatialFieldKind>();
  const tetherMeta = new Map<number, TetherMeta>();

  const posOf = (b: RigidBody): Vec3 => [b.x, b.y, 0];

  const toSnapshot = (b: RigidBody): SpatialEntitySnapshot => ({
    id: String(b.id),
    pos: posOf(b),
    vel: [b.vx, b.vy, 0],
    radius: b.r,
    hp: b.integrity,
    maxHp: b.maxIntegrity,
    team: 'neutral',
    cloaked: b.cloaked >= 0.5,
    anchored: b.fixed || b.anchored >= 0.5,
  });

  const parseBodyId = (id: string | undefined): number | undefined => {
    if (id === undefined) return undefined;
    const n = Number(id);
    return Number.isInteger(n) && n > 0 ? n : undefined;
  };

  const liveBodyById = (id: string | undefined): RigidBody | undefined => {
    const n = parseBodyId(id);
    if (n === undefined) return undefined;
    const b = world.getBody(n);
    return b && b.alive ? b : undefined;
  };

  const normalizeSideViewLocus = (locus: SpatialLocusData, liftGroundCenter = false): SpatialLocusData => {
    const isGroundProj =
      Math.abs(locus.normal[1]) > 0.7 || locus.tag === 'ground' || locus.tag === 'surface';
    const fwdX = locus.forward[0];
    const fwdY = locus.forward[1];
    const fwdLen = Math.hypot(fwdX, fwdY);
    const flatFwd: Vec3 = fwdLen > 1e-6 ? [fwdX / fwdLen, fwdY / fwdLen, 0] : [1, 0, 0];

    if (locus.shape?.kind === 'wall') {
      const width = Math.max(0.25, locus.shape.width);
      if (isGroundProj) {
        const yBase = clamp(locus.pos[1], 0, Math.max(0, world.height - 0.25));
        const yTop = Math.min(world.height, yBase + width);
        const effW = Math.max(0.25, yTop - yBase);
        const dirSign = flatFwd[0] >= 0 ? 1 : -1;
        return {
          ...locus,
          pos: [clamp(locus.pos[0], 0.05, world.width - 0.05), yBase + effW * 0.5, 0],
          forward: [dirSign, 0, 0],
          normal: [0, 0, 1],
          shape: { kind: 'wall', width: effW, thickness: locus.shape.thickness },
        };
      }
      const { side } = makeSpatialFrame(flatFwd, DEFAULT_NORMAL, 2);
      const hw = width * 0.5;
      const p1 = addScaled([locus.pos[0], locus.pos[1], 0], side, -hw);
      const p2 = addScaled([locus.pos[0], locus.pos[1], 0], side, hw);
      const minY = Math.min(p1[1], p2[1]);
      const liftY = minY < 0 ? -minY : 0;
      return {
        ...locus,
        pos: [locus.pos[0], clamp(locus.pos[1] + liftY, 0, world.height), 0],
        forward: flatFwd,
        normal: [0, 0, 1],
        shape: { ...locus.shape },
      };
    }

    let py = locus.pos[1];
    if (liftGroundCenter && isGroundProj && py < 0.25) {
      const r = locusEffectiveRadius(locus, 1.0);
      py = clamp(Math.max(py, r), 0, world.height * 0.85);
    }
    if (Math.abs(locus.normal[2]) < 0.5 || py !== locus.pos[1]) {
      return {
        ...locus,
        pos: [locus.pos[0], py, 0],
        forward: flatFwd,
        normal: [0, 0, 1],
        ...(locus.shape ? { shape: { ...locus.shape } } : {}),
      };
    }
    return locus;
  };

  const bodiesInLocus = (locus: SpatialLocusData): Array<{ b: RigidBody; w: number }> => {
    const isPoint = !locus.shape || locus.shape.kind === 'point';
    if (isPoint && locus.entityId !== undefined) {
      const exact = liveBodyById(locus.entityId);
      if (exact && Math.hypot(exact.x - locus.pos[0], exact.y - locus.pos[1]) <= Math.max(1.5, exact.r + 0.8)) {
        return [{ b: exact, w: 1 }];
      }
    }
    const out: Array<{ b: RigidBody; w: number }> = [];
    for (const b of world.live()) {
      const pad = isPoint ? Math.max(0.95, b.r + 0.5) : b.r;
      const c = pointInSpatialLocus(posOf(b), locus, 2, pad);
      if (c.inside) {
        out.push({ b, w: Math.max(c.falloff, 0.1) });
      }
    }
    return out;
  };

  const getEntities = (): SpatialEntitySnapshot[] => world.live().map(toSnapshot);

  const getEntity = (id: string): SpatialEntitySnapshot | null => {
    const b = liveBodyById(id);
    return b ? toSnapshot(b) : null;
  };

  const getCasterEntity = (): SpatialEntitySnapshot | null => null;

  const getBounds = (): { min: Vec3; max: Vec3 } => ({
    min: [0, 0, 0],
    max: [world.width, world.height, 0],
  });

  const raycast = (
    origin: Vec3,
    dir: Vec3,
    maxRange: number,
    ignoreEntityId?: string,
  ): SpatialRaycastResult => {
    const d2 = norm([dir[0], dir[1], 0], [1, 0, 0]);
    const range = Math.max(0, maxRange);
    if (!(range > 0)) {
      return { hit: false, pos: [origin[0], origin[1], 0], normal: scale(d2, -1), dist: 0 };
    }
    const hit = world.raycast(origin[0], origin[1], d2[0], d2[1], range, parseBodyId(ignoreEntityId));
    if (!hit) {
      return {
        hit: false,
        pos: [origin[0] + d2[0] * range, origin[1] + d2[1] * range, 0],
        normal: scale(d2, -1),
        dist: range,
      };
    }
    let surfaceTag: string | undefined;
    if (hit.kind === 'boundary') surfaceTag = hit.y <= 1e-4 ? 'ground' : 'boundary';
    else if (hit.kind === 'barrier') surfaceTag = 'barrier';
    else if (hit.bodyId !== undefined) surfaceTag = world.getBody(hit.bodyId)?.mat;
    return {
      hit: true,
      pos: [hit.x, hit.y, 0],
      normal: norm([hit.nx, hit.ny, 0], scale(d2, -1)),
      dist: hit.dist,
      ...(hit.bodyId !== undefined ? { entityId: String(hit.bodyId) } : {}),
      ...(surfaceTag !== undefined ? { surfaceTag } : {}),
    };
  };

  const projectToSurface = (pos: Vec3, maxDrop: number): { pos: Vec3; normal: Vec3; tag?: string } => {
    const drop = Math.max(0, maxDrop);
    const x = clamp(pos[0], 0.05, world.width - 0.05);
    const y = clamp(pos[1], 0, world.height);
    const hit = world.raycast(x, y, 0, -1, drop);
    if (hit) {
      const tag =
        hit.kind === 'boundary'
          ? 'ground'
          : hit.kind === 'barrier'
            ? 'barrier'
            : world.getBody(hit.bodyId ?? -1)?.mat ?? 'body';
      return {
        pos: [hit.x, hit.y, 0],
        normal: norm([hit.nx, hit.ny, 0], [0, 1, 0]),
        tag,
      };
    }
    const ny = Math.max(0, y - drop);
    return { pos: [x, ny, 0], normal: [0, 1, 0], tag: ny <= 1e-4 ? 'ground' : 'air' };
  };

  const querySubstance = (
    locus: SpatialLocusData,
    measure: string,
  ): { concentration: number; hitPos: Vec3; entityId?: string } => {
    if (isCircularLocus(locus)) {
      const r = Math.max(0.5, locusEffectiveRadius(locus, 1.2));
      const concentration = world.querySubstance(locus.pos[0], locus.pos[1], r, measure);
      const first = bodiesInLocus(locus)[0]?.b;
      return {
        concentration,
        hitPos: first ? posOf(first) : [locus.pos[0], locus.pos[1], 0],
        ...(first ? { entityId: String(first.id) } : {}),
      };
    }

    let concentration = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    let hitEntityId: string | undefined;
    for (const { b } of bodiesInLocus(locus)) {
      let val = 0;
      switch (measure) {
        case 'stone':
        case 'wood':
        case 'metal':
        case 'ice':
          val = b.mat === measure ? b.m : 0;
          break;
        case 'oil':
          val = b.oiled + (b.mat === 'oil_barrel' ? 80 : 0);
          break;
        case 'gunpowder':
          val = b.mat === 'powder_keg' ? 100 : 0;
          break;
        case 'slime':
          val = b.mat === 'slime_cube' ? b.m : 0;
          break;
        case 'water':
          val = b.wet;
          break;
        case 'blood':
          val = b.blood;
          break;
        case 'poison':
          val = b.poison;
          break;
        case 'acid':
          val = b.acidCoat;
          break;
        case 'heat':
        case 'lava':
          val = Math.max(0, b.temp - AMBIENT_TEMP) + b.burning;
          break;
        case 'frost':
          val = Math.max(0, AMBIENT_TEMP - b.temp) + b.frost;
          break;
        case 'electric':
          val = b.charge + (b.mat === 'metal' ? 15 : 0);
          break;
        case 'kinetic':
          val = 0.5 * b.m * (b.vx * b.vx + b.vy * b.vy);
          break;
        case 'cohesion':
          val = b.maxIntegrity - b.integrity;
          break;
        case 'damage':
          val = b.integrity;
          break;
        case 'mana':
          val = b.barrierHp;
          break;
        default:
          break;
      }
      if (val > 0) {
        concentration += val;
        if (hitEntityId === undefined) {
          hitEntityId = String(b.id);
          hitPos = posOf(b);
        }
      }
    }
    return {
      concentration,
      hitPos,
      ...(hitEntityId !== undefined ? { entityId: hitEntityId } : {}),
    };
  };

  const applyManifest: SpatialWorldDriver['applyManifest'] = (
    locus,
    measure,
    amount,
    _isStream,
    _dt,
  ) => {
    if (!(amount > 0) || !Number.isFinite(amount) || !RIGID_NATIVE_MEASURES.has(measure)) {
      return { absorbed: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    const dirX = locus.forward[0];
    const dirY = locus.forward[1];

    if (isCircularLocus(locus)) {
      const isPoint = !locus.shape || locus.shape.kind === 'point';
      let cx = locus.pos[0];
      let cy = locus.pos[1];
      const r = isPoint ? 0.9 : Math.max(0.4, locusEffectiveRadius(locus, 1.3));
      if (isPoint && locus.entityId !== undefined && !SPAWNABLE_MEASURES.has(measure)) {
        const exact = liveBodyById(locus.entityId);
        if (exact && Math.hypot(exact.x - cx, exact.y - cy) <= 1.6) {
          cx = exact.x;
          cy = exact.y;
        }
      }
      const res = world.applyMeasure(cx, cy, r, measure, amount, { dirX, dirY });
      const firstId = res.hitBodies[0];
      const hitB = firstId !== undefined ? world.getBody(firstId) : undefined;
      return {
        absorbed: clamp(res.absorbed, 0, amount),
        hitPos: hitB ? posOf(hitB) : [cx, cy, 0],
        ...(firstId !== undefined ? { hitEntityId: String(firstId) } : {}),
        reactions: res.reactions,
      };
    }

    // Non-disk shape (`polygon` N-gon, `cone`, `wall`, `ring`): strictly inside-shape targets.
    const effLocus = normalizeSideViewLocus(locus, false);
    const matched = bodiesInLocus(effLocus);
    let absorbed = 0;
    let reactions = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [effLocus.pos[0], effLocus.pos[1], 0];

    if (matched.length > 0) {
      const budget = SPAWNABLE_MEASURES.has(measure) ? amount * 0.5 : amount;
      const shares = distribute(budget, matched.map((t) => t.w));
      matched.forEach(({ b }, idx) => {
        const s = shares[idx]!;
        if (!(s > 0) || !b.alive) return;
        const r = world.applyMeasure(b.x, b.y, Math.max(0.25, b.r * 0.5), measure, s, { dirX, dirY });
        absorbed += r.absorbed;
        reactions += r.reactions;
        if (r.absorbed > 0 && hitEntityId === undefined) {
          hitEntityId = String(b.id);
          hitPos = posOf(b);
        }
      });
    }

    // Offensive non-disk shapes also damage overlapping barriers inside the shape.
    let rem = Math.max(0, amount - absorbed);
    if (
      rem > 1e-4 &&
      (measure === 'damage' ||
        measure === 'heat' ||
        measure === 'frost' ||
        measure === 'electric' ||
        measure === 'kinetic' ||
        measure === 'acid' ||
        measure === 'lava')
    ) {
      for (const bar of [...world.barriers.values()]) {
        if (rem <= 1e-4) break;
        const bx = bar.x2 !== undefined ? 0.5 * (bar.x + bar.x2) : bar.x;
        const by = bar.y2 !== undefined ? 0.5 * (bar.y + bar.y2) : bar.y;
        if (pointInSpatialLocus([bx, by, 0], effLocus, 2, bar.radius + 0.25).inside) {
          const res = world.damageBarrier(bar.id, rem);
          if (res.absorbed > 0) {
            absorbed += res.absorbed;
            rem -= res.absorbed;
            if (hitEntityId === undefined) hitPos = [bx, by, 0];
          }
        }
      }
    }

    // For spawnable solid/barrel/keg measures, spawn bodies at sampled points strictly inside shape.
    if (SPAWNABLE_MEASURES.has(measure) && rem >= 14) {
      const pts = samplePointsInSpatialLocus(effLocus, 0.85, 2, 8);
      for (const pt of pts) {
        if (rem < 14) break;
        const share = Math.min(rem, 32);
        const r = world.applyMeasure(pt[0], pt[1], 0.35, measure, share, { dirX, dirY });
        if (r.absorbed > 0) {
          absorbed += r.absorbed;
          rem -= r.absorbed;
          reactions += r.reactions;
          if (hitEntityId === undefined && r.hitBodies[0] !== undefined) {
            hitEntityId = String(r.hitBodies[0]);
            hitPos = [pt[0], pt[1], 0];
          }
        }
      }
    }

    return {
      absorbed: clamp(absorbed, 0, amount),
      hitPos,
      ...(hitEntityId !== undefined ? { hitEntityId } : {}),
      reactions,
    };
  };

  const applyTransmute: SpatialWorldDriver['applyTransmute'] = (locus, targetMeasure, amount) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, converted: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    if (isCircularLocus(locus)) {
      const r = Math.max(0.6, locusEffectiveRadius(locus, 1.6));
      const res = world.transmuteBody(locus.pos[0], locus.pos[1], r, targetMeasure, amount);
      return { absorbed: clamp(res.absorbed, 0, amount), converted: res.converted, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    let rem = amount;
    let absorbed = 0;
    let converted = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    for (const { b } of bodiesInLocus(locus)) {
      if (rem < 10) break;
      const res = world.transmuteBody(b.x, b.y, b.r + 0.05, targetMeasure, rem);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        converted += res.converted;
        hitPos = posOf(b);
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), converted, hitPos };
  };

  const applyExcavate: SpatialWorldDriver['applyExcavate'] = (locus, _measure, amount, hardness) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, carved: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const worldHardnessScale = clamp(1.5 / Math.max(0.1, hardness), 0.25, 4.0);
    if (isCircularLocus(locus)) {
      const r = Math.max(0.6, locusEffectiveRadius(locus, 1.6));
      const res = world.excavate(locus.pos[0], locus.pos[1], r, amount, worldHardnessScale);
      return {
        absorbed: clamp(res.absorbed, 0, amount),
        carved: res.shattered,
        hitPos: res.hitPos ? [res.hitPos[0], res.hitPos[1], 0] : [locus.pos[0], locus.pos[1], 0],
      };
    }

    let rem = amount;
    let absorbed = 0;
    let carved = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    for (const { b } of bodiesInLocus(locus)) {
      if (rem <= 1e-6) break;
      const res = world.excavate(b.x, b.y, b.r + 0.05, rem, worldHardnessScale);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        carved += res.shattered;
        if (res.hitPos) hitPos = [res.hitPos[0], res.hitPos[1], 0];
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), carved, hitPos };
  };

  const applyDispel: SpatialWorldDriver['applyDispel'] = (locus, _measure, amount, strength) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, dispelled: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const boost = clamp(strength / 10, 0.25, 3.0);
    const r = Math.max(0.8, locusEffectiveRadius(locus, 2.0));
    if (isCircularLocus(locus)) {
      const res = world.dispel(locus.pos[0], locus.pos[1], r, amount * boost);
      return {
        absorbed: clamp(res.absorbed / boost, 0, amount),
        dispelled: res.dispelled,
        hitPos: [locus.pos[0], locus.pos[1], 0],
      };
    }

    let rem = amount * boost;
    let rawAbsorbed = 0;
    let dispelled = 0;
    for (const pt of samplePointsInSpatialLocus(locus, 1.0, 2, 48)) {
      if (rem <= 1e-6) break;
      const res = world.dispel(pt[0], pt[1], 0.85, rem);
      rawAbsorbed += res.absorbed;
      rem -= res.absorbed;
      dispelled += res.dispelled;
    }
    return {
      absorbed: clamp(rawAbsorbed / boost, 0, amount),
      dispelled,
      hitPos: [locus.pos[0], locus.pos[1], 0],
    };
  };

  const applyImbue: SpatialWorldDriver['applyImbue'] = (locus, reagent, amount, duration) => {
    if (!(amount > 0) || !(duration > 0) || !RIGID_NATIVE_MEASURES.has(reagent)) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const inside = bodiesInLocus(locus);
    if (inside.length === 0) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const share = amount / inside.length;
    let absorbed = 0;
    let count = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    for (const { b } of inside) {
      const res = world.imbue(b.x, b.y, b.r + 0.05, reagent, duration, share);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        count += res.count;
        if (hitEntityId === undefined) {
          hitEntityId = String(b.id);
          hitPos = posOf(b);
        }
      }
    }
    return {
      absorbed: clamp(absorbed, 0, amount),
      count,
      hitPos,
      ...(hitEntityId !== undefined ? { hitEntityId } : {}),
    };
  };

  const applyCatalyze: SpatialWorldDriver['applyCatalyze'] = (locus, _measure, amount, boost) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, reactions: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    if (isCircularLocus(locus)) {
      const r = Math.max(0.8, locusEffectiveRadius(locus, 2.2));
      const res = world.catalyze(locus.pos[0], locus.pos[1], r, boost, amount);
      return { absorbed: clamp(res.absorbed, 0, amount), reactions: res.reactions, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    let rem = amount;
    let absorbed = 0;
    let reactions = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    for (const { b } of bodiesInLocus(locus)) {
      if (rem <= 0.5 || !b.alive) break;
      const res = world.catalyze(b.x, b.y, b.r + 0.1, boost, rem);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        reactions += res.reactions;
        hitPos = posOf(b);
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), reactions, hitPos };
  };

  const applyDistill: SpatialWorldDriver['applyDistill'] = (locus, measure, amount, purity) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, refined: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const pScale = clamp(purity, 0.25, 5.0);
    let rem = amount;
    let absorbed = 0;
    let refined = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];

    for (const { b } of bodiesInLocus(locus)) {
      if (rem <= 0.5) break;
      if (measure === 'water') {
        if (b.wet > 1 && b.wet < 99.5) {
          const gain = Math.min(100 - b.wet, rem * pScale);
          b.wet += gain;
          const spent = Math.min(rem, gain / pScale);
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = posOf(b);
        }
      } else if (measure === 'blood') {
        if (b.blood > 1 && b.blood < 99.5) {
          const gain = Math.min(100 - b.blood, rem * pScale);
          b.blood += gain;
          const spent = Math.min(rem, gain / pScale);
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = posOf(b);
        }
      } else if (measure === 'poison') {
        if (b.poison > 1 && b.poison < 99.5) {
          const gain = Math.min(100 - b.poison, rem * pScale);
          b.poison += gain;
          const spent = Math.min(rem, gain / pScale);
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = posOf(b);
        }
      } else if (measure === 'oil') {
        if ((b.oiled > 1 || b.mat === 'oil_barrel') && b.oiled < 99.5) {
          const gain = Math.min(100 - b.oiled, rem * pScale);
          b.oiled += gain;
          const spent = Math.min(rem, gain / pScale);
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = posOf(b);
        }
      } else if (measure === 'acid') {
        if (b.acidCoat > 1 && b.acidCoat < 99.5) {
          const gain = Math.min(100 - b.acidCoat, rem * pScale);
          b.acidCoat += gain;
          const spent = Math.min(rem, gain / pScale);
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = posOf(b);
        }
      } else if (measure === 'slime' && b.mat === 'slime_cube') {
        const room = Math.max(0, 0.96 - b.restitution);
        if (room > 0.01) {
          const gain = Math.min(room, rem * 0.01 * pScale);
          b.restitution += gain;
          const spent = Math.min(rem, gain / (0.01 * pScale));
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = posOf(b);
        }
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), refined, hitPos };
  };

  const applyAlloy: SpatialWorldDriver['applyAlloy'] = (locus, measure, amount, temper) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, hardened: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const mult = clamp(1 + temper * 0.25, 1.1, 2.5);
    let rem = amount;
    let absorbed = 0;
    let hardened = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];

    for (const { b } of bodiesInLocus(locus)) {
      if (rem < 6) break;
      if (b.mat === 'powder_keg' || b.mat === 'oil_barrel' || b.mat === 'slime_cube') continue;
      if (b.mat === 'stone' && (measure === 'metal' || measure === 'lava')) {
        const res = world.transmuteBody(b.x, b.y, b.r + 0.05, 'metal', rem);
        if (res.absorbed > 0) {
          rem -= res.absorbed;
          absorbed += res.absorbed;
          hardened += res.converted;
          hitPos = posOf(b);
          continue;
        }
      }
      const spec = MATERIAL_SPECS[b.mat as RigidMaterial];
      const capInt = Math.max(10, b.m * spec.integrityPerKg * mult);
      const room = Math.max(0, capInt - b.integrity);
      if (room > 2) {
        const addInt = Math.min(room, rem * 12);
        b.maxIntegrity = Math.max(b.maxIntegrity, capInt);
        b.integrity += addInt;
        const spent = Math.min(rem, addInt / 12);
        rem -= spent;
        absorbed += spent;
        hardened++;
        hitPos = posOf(b);
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), hardened, hitPos };
  };

  const applyTeleport: SpatialWorldDriver['applyTeleport'] = (
    entityId,
    origin,
    targetPos,
    maxRange,
    amount,
  ) => {
    if (!(amount > 0) || !(maxRange > 0)) {
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], 0] };
    }
    const subject =
      (entityId !== undefined ? liveBodyById(entityId) : undefined) ??
      world
        .live()
        .filter((b) => !b.fixed && Math.hypot(b.x - origin[0], b.y - origin[1]) <= 2.5 + b.r)
        .sort((a, b) => Math.hypot(a.x - origin[0], a.y - origin[1]) - Math.hypot(b.x - origin[0], b.y - origin[1]))[0];

    if (!subject || !subject.alive) {
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], 0] };
    }
    const curPos = posOf(subject);
    const d = Math.hypot(targetPos[0] - curPos[0], targetPos[1] - curPos[1]);
    if (d > maxRange + 1e-6 || d < 1e-4) {
      return { absorbed: 0, moved: false, newPos: curPos };
    }
    const res = world.teleportBody(subject.id, targetPos[0], targetPos[1]);
    if (!res.moved) {
      return { absorbed: 0, moved: false, newPos: [res.pos[0], res.pos[1], 0] };
    }
    return {
      absorbed: Math.min(amount, Math.max(1, res.dist * 2.5)),
      moved: true,
      newPos: [res.pos[0], res.pos[1], 0],
    };
  };

  const applySwap: SpatialWorldDriver['applySwap'] = (
    sourceEntityId,
    targetEntityId,
    maxRange,
    amount,
  ) => {
    if (!(amount > 0) || !(maxRange > 0)) {
      return { absorbed: 0, swapped: false, posA: [0, 0, 0], posB: [0, 0, 0] };
    }
    const liveMovable = world.live().filter((b) => !b.fixed);
    let a = sourceEntityId !== undefined ? liveBodyById(sourceEntityId) : undefined;
    let b = targetEntityId !== undefined ? liveBodyById(targetEntityId) : undefined;
    if (a && a.fixed) a = undefined;
    if (b && b.fixed) b = undefined;
    if (!a && b) {
      a =
        liveMovable
          .filter((x) => x.id !== b!.id && x.anchored < 0.5 && Math.hypot(x.x - b!.x, x.y - b!.y) <= maxRange)
          .sort((x, y) => Math.hypot(x.x - b!.x, x.y - b!.y) - Math.hypot(y.x - b!.x, y.y - b!.y))[0] ??
        liveMovable.find((x) => x.id !== b!.id);
    } else if (!a) {
      a = liveMovable.find((x) => x.anchored < 0.5) ?? liveMovable[0];
    }
    if (!a || !a.alive || a.fixed) {
      return { absorbed: 0, swapped: false, posA: a ? posOf(a) : [0, 0, 0], posB: [0, 0, 0] };
    }
    if (!b) {
      b = liveMovable
        .filter((x) => x.id !== a!.id && x.anchored < 0.5 && Math.hypot(x.x - a!.x, x.y - a!.y) <= maxRange)
        .sort((x, y) => Math.hypot(x.x - a!.x, x.y - a!.y) - Math.hypot(y.x - a!.x, y.y - a!.y))[0];
    }

    if (!b || !b.alive || b.fixed || a.id === b.id) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: b ? posOf(b) : posOf(a) };
    }
    const d = Math.hypot(b.x - a.x, b.y - a.y);
    if (d > maxRange + 1e-6) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: posOf(b) };
    }
    const res = world.swapBodies(a.id, b.id);
    if (!res.swapped) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: posOf(b) };
    }
    return {
      absorbed: Math.min(amount, Math.max(2, res.dist * 3.0)),
      swapped: true,
      posA: posOf(a),
      posB: posOf(b),
    };
  };

  const applyLaunch: SpatialWorldDriver['applyLaunch'] = (locus, _measure, amount, impulseScale) => {
    if (!(amount > 0) || !(impulseScale > 0)) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const targets = bodiesInLocus(locus).filter(({ b }) => !b.fixed && b.anchored < 0.95);
    if (targets.length === 0) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const dir = norm([locus.forward[0], locus.forward[1], 0], [1, 0, 0]);
    const shares = distribute(amount, targets.map((t) => t.w));
    let absorbed = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];

    targets.forEach(({ b }, idx) => {
      const s = shares[idx]!;
      const j = Math.sqrt(2 * s * impulseScale * 6 * Math.max(0.5, b.m));
      if (world.applyImpulse(b.id, dir[0] * j, dir[1] * j)) {
        absorbed += s * (1 - b.anchored * 0.5);
        if (hitEntityId === undefined) {
          hitEntityId = String(b.id);
          hitPos = posOf(b);
        }
      }
    });

    return {
      absorbed: clamp(absorbed, 0, amount),
      launched: absorbed > 0,
      hitPos,
      ...(hitEntityId !== undefined ? { hitEntityId } : {}),
    };
  };

  const setBarrier: SpatialWorldDriver['setBarrier'] = (channelId, locus, measure, strength) => {
    const hp = Math.max(1, strength);
    const effLocus = normalizeSideViewLocus(locus, true);
    if (effLocus.shape?.kind === 'wall') {
      const { side } = makeSpatialFrame(effLocus.forward, DEFAULT_NORMAL, 2);
      const hw = Math.max(0.25, effLocus.shape.width * 0.5);
      const p1 = addScaled(effLocus.pos, side, -hw);
      const p2 = addScaled(effLocus.pos, side, hw);
      const minY = Math.min(p1[1], p2[1]);
      const liftY = minY < 0 ? -minY : 0;
      const y1 = p1[1] + liftY;
      const y2 = p2[1] + liftY;
      const liftedLocus: SpatialLocusData = {
        ...effLocus,
        pos: [0.5 * (p1[0] + p2[0]), 0.5 * (y1 + y2), 0],
      };
      world.setBarrier(channelId, {
        channelId,
        x: p1[0],
        y: y1,
        x2: p2[0],
        y2,
        radius: Math.max(0.25, effLocus.shape.thickness * 0.5),
        hp,
        maxHp: hp,
        element: measure,
        locus: liftedLocus,
      });
      return;
    }

    const owner = liveBodyById(effLocus.entityId);
    const r = Math.max(0.45, locusEffectiveRadius(effLocus, 1.35));
    const bx = owner ? owner.x : effLocus.pos[0];
    const by = owner ? owner.y : effLocus.pos[1];
    const finalLocus: SpatialLocusData = {
      ...effLocus,
      pos: [bx, by, 0],
    };
    world.setBarrier(channelId, {
      channelId,
      x: bx,
      y: by,
      radius: r,
      hp,
      maxHp: hp,
      element: measure,
      ...(owner ? { entityId: owner.id } : {}),
      locus: finalLocus,
    });
  };

  const updateBarrier: SpatialWorldDriver['updateBarrier'] = (channelId, locus, strength) => {
    const bar = world.barriers.get(channelId);
    if (!bar) return; // Never resurrect a shattered barrier.
    const effLocus = normalizeSideViewLocus(locus, true);
    if (effLocus.shape?.kind === 'wall') {
      const { side } = makeSpatialFrame(effLocus.forward, DEFAULT_NORMAL, 2);
      const hw = Math.max(0.25, effLocus.shape.width * 0.5);
      const p1 = addScaled(effLocus.pos, side, -hw);
      const p2 = addScaled(effLocus.pos, side, hw);
      const minY = Math.min(p1[1], p2[1]);
      const liftY = minY < 0 ? -minY : 0;
      bar.x = p1[0];
      bar.y = p1[1] + liftY;
      bar.x2 = p2[0];
      bar.y2 = p2[1] + liftY;
      bar.radius = Math.max(0.25, effLocus.shape.thickness * 0.5);
      bar.locus = {
        ...effLocus,
        pos: [0.5 * (bar.x + bar.x2), 0.5 * (bar.y + bar.y2), 0],
      };
    } else if (bar.entityId === undefined) {
      bar.x = effLocus.pos[0];
      bar.y = effLocus.pos[1];
      bar.radius = Math.max(0.45, locusEffectiveRadius(effLocus, bar.radius));
      bar.locus = {
        ...effLocus,
        pos: [bar.x, bar.y, 0],
      };
    } else {
      bar.locus = {
        ...effLocus,
        pos: [bar.x, bar.y, 0],
      };
    }
    if (strength > bar.maxHp) bar.maxHp = strength;
    bar.hp = Math.min(bar.hp, bar.maxHp);
  };

  const removeBarrier = (channelId: number): void => {
    world.removeBarrier(channelId);
  };

  const drainBrokenBarriers = (): number[] => world.drainBrokenBarriers();

  const setField: SpatialWorldDriver['setField'] = (channelId, kind, locus, _measure, value) => {
    fieldKinds.set(channelId, kind);
    const effLocus = normalizeSideViewLocus(locus, true);
    const innerRadius = effLocus.shape?.kind === 'ring' ? Math.max(0, effLocus.shape.innerRadius) : 0;
    world.setField(channelId, {
      kind,
      x: effLocus.pos[0],
      y: effLocus.pos[1],
      radius: Math.max(0.5, locusEffectiveRadius(effLocus, 2.2)),
      ...(innerRadius > 0 ? { innerRadius } : {}),
      strength: calibrateFieldStrength(kind, value, world.g),
      dirX: effLocus.forward[0],
      dirY: effLocus.forward[1],
      locus: effLocus,
    });
  };

  const updateField: SpatialWorldDriver['updateField'] = (channelId, locus, value) => {
    const kind = fieldKinds.get(channelId);
    const existing = world.fields.get(channelId);
    if (!kind || !existing) return;
    const effLocus = normalizeSideViewLocus(locus, true);
    existing.x = effLocus.pos[0];
    existing.y = effLocus.pos[1];
    existing.radius = Math.max(0.5, locusEffectiveRadius(effLocus, existing.radius));
    existing.innerRadius = effLocus.shape?.kind === 'ring' ? Math.max(0, effLocus.shape.innerRadius) : 0;
    existing.strength = calibrateFieldStrength(kind, value, world.g);
    existing.dirX = effLocus.forward[0];
    existing.dirY = effLocus.forward[1];
    existing.locus = effLocus;
  };

  const removeField = (channelId: number): void => {
    fieldKinds.delete(channelId);
    world.removeField(channelId);
  };

  const setTether: SpatialWorldDriver['setTether'] = (
    channelId,
    fromPos,
    toPos,
    fromEntityId,
    toEntityId,
    _measure,
    stiffness,
    maxLength,
  ) => {
    // Support fixed-point `fromPos -> toEnt` tethers cleanly (e.g. caster anchor -> hooked body)
    // without mistakenly snapping `fromPos` onto an unrelated crate when `toEntityId` is explicit.
    const a =
      liveBodyById(fromEntityId) ??
      (fromEntityId === undefined && toEntityId === undefined
        ? world
            .live()
            .filter((b) => Math.hypot(b.x - fromPos[0], b.y - fromPos[1]) <= 0.9 + b.r)
            .sort((x, y) => Math.hypot(x.x - fromPos[0], x.y - fromPos[1]) - Math.hypot(y.x - fromPos[0], y.y - fromPos[1]))[0]
        : undefined);
    const b =
      liveBodyById(toEntityId) ??
      world
        .live()
        .filter((x) => x.id !== a?.id && Math.hypot(x.x - toPos[0], x.y - toPos[1]) <= 1.2 + x.r)
        .sort((x, y) => Math.hypot(x.x - toPos[0], x.y - toPos[1]) - Math.hypot(y.x - toPos[0], y.y - toPos[1]))[0];

    const ax = a ? a.x : fromPos[0];
    const ay = a ? a.y : fromPos[1];
    const bx = b ? b.x : toPos[0];
    const by = b ? b.y : toPos[1];
    const span = Math.hypot(bx - ax, by - ay);
    const restLen = clamp(Math.min(span * 0.35, 1.8), 0.2, Math.max(0.5, maxLength));

    world.setTether(channelId, {
      ...(a ? { aBodyId: a.id } : {}),
      ax,
      ay,
      ...(b ? { bBodyId: b.id } : {}),
      bx,
      by,
      restLength: restLen,
      stiffness: Math.max(1.0, stiffness * 14),
      damping: Math.sqrt(Math.max(1, stiffness)) * 6,
    });

    tetherMeta.set(channelId, {
      ...(a ? { fromBodyId: a.id } : {}),
      ...(b ? { toBodyId: b.id } : {}),
      fromPos: [ax, ay, 0],
      toPos: [bx, by, 0],
      maxLength: Math.max(0.5, maxLength),
    });
  };

  const removeTether = (channelId: number): void => {
    tetherMeta.delete(channelId);
    world.removeTether(channelId);
  };

  const isTetherSnapped = (channelId: number): boolean => {
    const meta = tetherMeta.get(channelId);
    if (!meta || !world.tethers.has(channelId)) return true;
    const ba = meta.fromBodyId !== undefined ? world.getBody(meta.fromBodyId) : undefined;
    const bb = meta.toBodyId !== undefined ? world.getBody(meta.toBodyId) : undefined;
    if (meta.fromBodyId !== undefined && (!ba || !ba.alive)) return true;
    if (meta.toBodyId !== undefined && (!bb || !bb.alive)) return true;
    const pa: Vec3 = ba ? posOf(ba) : meta.fromPos;
    const pb: Vec3 = bb ? posOf(bb) : meta.toPos;
    if (dist(pa, pb) > meta.maxLength * 1.5) {
      removeTether(channelId);
      return true;
    }
    return false;
  };

  return {
    name: 'rigid2d',
    dims: 2,
    gravity: [0, -world.g, 0],
    up: UP,
    defaultNormal: DEFAULT_NORMAL,
    nativeMeasures: RIGID_NATIVE_MEASURES,
    nativeConcepts: RIGID_NATIVE_CONCEPTS,
    step: (dt) => world.step(dt),
    getEntities,
    getEntity,
    getCasterEntity,
    getBounds,
    raycast,
    projectToSurface,
    querySubstance,
    applyManifest,
    applyTransmute,
    applyExcavate,
    applyDispel,
    applyImbue,
    applyCatalyze,
    applyDistill,
    applyAlloy,
    applyTeleport,
    applySwap,
    applyLaunch,
    setBarrier,
    updateBarrier,
    removeBarrier,
    drainBrokenBarriers,
    setField,
    updateField,
    removeField,
    setTether,
    removeTether,
    isTetherSnapped,
  };
}
