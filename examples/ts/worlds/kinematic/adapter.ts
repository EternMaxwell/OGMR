/**
 * OGMR v1.0.0 Spatial World Driver for the 3D Kinematic Point-Mass World (`worlds/kinematic/adapter.ts`).
 *
 * Bridges all `SpatialWorldDriver` operations onto `KinematicWorld` (Z-up) with:
 * - Strictly honest absorption accounting (material-terrain measures `wood`, `poison`, `blood`
 *   are honestly NOT absorbed; zero fake kinetic pushes for thermal/acid/oil/water).
 * - Full 3D shape awareness (`point`, `polygon`, `cone`, `wall`, `ring`) via `kits/physical-shapes.ts`.
 * - Calibrated 3D force/status fields, intercepting barriers with broken-channel reporting,
 *   3D damped Hooke spring tethers, thermodynamics, and alchemical distillation/alloying.
 */
import { locusEffectiveRadius, type SpatialLocusData } from '../../kits/locus.ts';
import { pointInSpatialLocus } from '../../kits/physical-shapes.ts';
import { distribute } from '../../kits/spatial.ts';
import { clamp } from '../../kits/util.ts';
import { addScaled, dist, dot, len, norm, scale, type Vec3 } from '../../kits/vec.ts';
import { ALCHEMY_CONCEPTS } from '../../presets/lexicon.ts';
import type {
  SpatialEntitySnapshot,
  SpatialFieldKind,
  SpatialRaycastResult,
  SpatialWorldDriver,
} from '../spatial-adapter.ts';
import type { KinMaterial, KinPoint, KinematicWorld } from './world.ts';

const KINEMATIC_NATIVE_MEASURES: ReadonlySet<string> = new Set<string>([
  'mana',
  'kinetic',
  'damage',
  'cohesion',
  'heat',
  'frost',
  'electric',
  'radiance',
  'stone',
  'water',
  'ice',
  'metal',
  'oil',
  'lava',
  'acid',
  'gunpowder',
  'slime',
]);

const KINEMATIC_NATIVE_CONCEPTS: ReadonlySet<string> = new Set<string>(ALCHEMY_CONCEPTS);

const UP: Vec3 = [0, 0, 1];
const DEFAULT_NORMAL: Vec3 = [0, 0, 1];
const SPAWN_MEASURES = new Set<string>(['stone', 'metal', 'ice', 'gunpowder']);

const MAT_BASE_HP: Record<KinMaterial, number> = {
  stone: 160,
  metal: 220,
  ice: 85,
  wood: 110,
  explosive: 70,
};

interface TetherMeta {
  aId: number;
  bId?: number;
  anchor?: Vec3;
  maxLength: number;
}

function toWorldMeasure(measure: string): string {
  return measure === 'electric' ? 'electricity' : measure;
}

function toTransmuteMaterial(
  measure: string,
): KinMaterial | 'acid' | 'oil' | 'water' | 'lava' | 'poison' | 'blood' | 'slime' | null {
  switch (measure) {
    case 'stone':
      return 'stone';
    case 'metal':
      return 'metal';
    case 'ice':
      return 'ice';
    case 'wood':
      return 'wood';
    case 'gunpowder':
      return 'explosive';
    case 'acid':
      return 'acid';
    case 'oil':
      return 'oil';
    case 'water':
      return 'water';
    case 'lava':
      return 'lava';
    case 'poison':
      return 'poison';
    case 'blood':
      return 'blood';
    case 'slime':
      return 'slime';
    default:
      return null;
  }
}

function calibrateFieldStrength(kind: SpatialFieldKind, value: number, g: number): number {
  const v = Number.isFinite(value) ? value : 1;
  switch (kind) {
    case 'attract':
    case 'repel':
      return clamp(v / 14, 0.05, 25);
    case 'vortex':
      return clamp(v / 12, 0.05, 25);
    case 'levitate':
      return clamp(v / g, 0.05, 12);
    case 'accelerate':
      return clamp(v - 1, 0.1, 8);
    case 'damp':
      return clamp(-Math.log(clamp(v, 0.05, 0.98)) / 2.5, 0.08, 6);
    case 'weaken':
      return clamp((v - 1) * 2, 0.1, 8);
    case 'anchor':
      return clamp(v / 20, 0.5, 4);
    case 'cloak':
      return clamp(1 - clamp(v, 0.05, 1), 0.1, 1);
  }
}

export function createKinematicDriver(world: KinematicWorld): SpatialWorldDriver {
  const fieldKinds = new Map<number, SpatialFieldKind>();
  const tetherMeta = new Map<number, TetherMeta>();

  const posOf = (p: KinPoint): Vec3 => [p.pos[0], p.pos[1], p.pos[2]];

  const toSnapshot = (p: KinPoint): SpatialEntitySnapshot => ({
    id: String(p.id),
    pos: posOf(p),
    vel: [p.vel[0], p.vel[1], p.vel[2]],
    radius: p.r,
    hp: p.hp,
    maxHp: p.maxHp,
    team: 'neutral',
    cloaked: p.cloaked,
    anchored: p.anchored,
  });

  const parseId = (id: string | undefined): number | undefined => {
    if (id === undefined) return undefined;
    const n = Number(id);
    return Number.isInteger(n) && n > 0 ? n : undefined;
  };

  const livePointById = (id: string | undefined): KinPoint | undefined => {
    const n = parseId(id);
    return n !== undefined ? world.pointById(n) : undefined;
  };

  const pointsInLocus = (locus: SpatialLocusData): Array<{ p: KinPoint; w: number }> => {
    const isPoint = !locus.shape || locus.shape.kind === 'point';
    if (isPoint && locus.entityId !== undefined) {
      const exact = livePointById(locus.entityId);
      if (exact && dist(exact.pos, locus.pos) <= Math.max(1.8, exact.r + 1.0)) {
        return [{ p: exact, w: 1 }];
      }
    }
    const out: Array<{ p: KinPoint; w: number }> = [];
    for (const p of world.alive()) {
      const pad = isPoint ? Math.max(1.0, p.r + 0.6) : p.r;
      const c = pointInSpatialLocus(p.pos, locus, 3, pad);
      if (c.inside) {
        out.push({ p, w: Math.max(c.falloff, 0.1) });
      }
    }
    return out;
  };

  const liftGroundProjectedLocus = (
    locus: SpatialLocusData,
    fallbackRadius: number,
  ): { locus: SpatialLocusData; center: Vec3; radius: number } => {
    const r = Math.max(0.5, locusEffectiveRadius(locus, fallbackRadius));
    const shape = locus.shape;
    let verticalHalf = r;
    if (shape?.kind === 'wall') {
      verticalHalf = Math.max(0.5, shape.width * 0.5);
    } else if (shape?.kind === 'polygon') {
      const sides = Math.floor(shape.sides);
      verticalHalf = sides >= 3 && sides < 16 ? Math.max(0.5, shape.radius * 0.5) : Math.max(0.5, shape.radius);
    } else if (shape?.kind === 'cone') {
      verticalHalf = 0.5;
    }

    const pos: [number, number, number] = [locus.pos[0], locus.pos[1], locus.pos[2]];
    if (pos[2] <= 0.1 && locus.tag !== 'caster') {
      pos[2] = Math.max(pos[2], verticalHalf);
    }
    const lifted: SpatialLocusData =
      pos[2] !== locus.pos[2] ? { ...locus, pos } : locus;
    return { locus: lifted, center: pos, radius: r };
  };

  const getEntities = (): SpatialEntitySnapshot[] => world.alive().map(toSnapshot);

  const getEntity = (id: string): SpatialEntitySnapshot | null => {
    const p = livePointById(id);
    return p ? toSnapshot(p) : null;
  };

  const getCasterEntity = (): SpatialEntitySnapshot | null => null;

  const getBounds = (): { min: Vec3; max: Vec3 } => ({
    min: [-30, -30, 0],
    max: [30, 30, 30],
  });

  const raycast = (
    origin: Vec3,
    dir: Vec3,
    maxRange: number,
    ignoreEntityId?: string,
  ): SpatialRaycastResult => {
    const d3 = norm(dir, [1, 0, 0]);
    const range = Math.max(0, maxRange);
    if (!(range > 0)) {
      return { hit: false, pos: [origin[0], origin[1], origin[2]], normal: scale(d3, -1), dist: 0 };
    }
    const ignoreNum = parseId(ignoreEntityId);
    const hit = world.raycast(origin, d3, range, ignoreNum !== undefined ? { ignoreIds: [ignoreNum] } : undefined);
    if (!hit) {
      return {
        hit: false,
        pos: addScaled(origin, d3, range),
        normal: scale(d3, -1),
        dist: range,
      };
    }
    const surfaceTag =
      hit.kind === 'ground'
        ? 'ground'
        : hit.kind === 'barrier'
          ? 'barrier'
          : hit.id !== undefined
            ? world.pointById(hit.id)?.mat
            : undefined;
    return {
      hit: true,
      pos: [hit.point[0], hit.point[1], hit.point[2]],
      normal: norm(hit.normal, scale(d3, -1)),
      dist: hit.t,
      ...(hit.kind === 'point' && hit.id !== undefined ? { entityId: String(hit.id) } : {}),
      ...(surfaceTag !== undefined ? { surfaceTag } : {}),
    };
  };

  const projectToSurface = (pos: Vec3, maxDrop: number): { pos: Vec3; normal: Vec3; tag?: string } => {
    const drop = Math.max(0, maxDrop);
    const hit = world.raycast(pos, [0, 0, -1], drop);
    if (hit) {
      const tag =
        hit.kind === 'ground'
          ? 'ground'
          : hit.kind === 'barrier'
            ? 'barrier'
            : world.pointById(hit.id ?? -1)?.mat ?? 'point';
      return { pos: [hit.point[0], hit.point[1], hit.point[2]], normal: norm(hit.normal, UP), tag };
    }
    const nz = Math.max(0, pos[2] - drop);
    return { pos: [pos[0], pos[1], nz], normal: UP, tag: nz <= 1e-4 ? 'ground' : 'air' };
  };

  const querySubstance = (
    locus: SpatialLocusData,
    measure: string,
  ): { concentration: number; hitPos: Vec3; entityId?: string } => {
    const wm = toWorldMeasure(measure);
    let concentration = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];
    let hitEntityId: string | undefined;

    for (const { p } of pointsInLocus(locus)) {
      if (p.cloaked) continue;
      let val = 0;
      switch (wm) {
        case 'stone':
        case 'metal':
        case 'ice':
        case 'wood':
          val = p.mat === wm ? p.mass : 0;
          break;
        case 'gunpowder':
          val = p.mat === 'explosive' ? p.mass : 0;
          break;
        case 'heat':
        case 'lava':
          val = Math.max(0, p.temp - 20) + p.burning;
          break;
        case 'frost':
          val = p.frost + Math.max(0, -p.temp);
          break;
        case 'water':
          val = p.wet;
          break;
        case 'oil':
          val = p.oiled;
          break;
        case 'electricity':
          val = p.charge;
          break;
        case 'acid':
          val = p.acidCoat;
          break;
        case 'poison':
          val = p.poison;
          break;
        case 'blood':
          val = p.blood;
          break;
        case 'kinetic':
          val = 0.5 * p.mass * (p.vel[0] ** 2 + p.vel[1] ** 2 + p.vel[2] ** 2);
          break;
        case 'cohesion':
          val = Math.max(0, p.maxHp - p.hp);
          break;
        case 'damage':
          val = p.hp;
          break;
        case 'mana':
          val = p.barrierHp;
          break;
        default:
          val = p.imbued === wm ? p.imbuePower : 0;
          break;
      }
      if (val > 0) {
        concentration += val;
        if (hitEntityId === undefined) {
          hitEntityId = String(p.id);
          hitPos = posOf(p);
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
    if (!(amount > 0) || !Number.isFinite(amount) || !KINEMATIC_NATIVE_MEASURES.has(measure)) {
      return { absorbed: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }

    const r = Math.max(0.5, locusEffectiveRadius(locus, 1.2));

    // Honest mana handling: recharge active damaged barriers first, then mild arcane damage on points.
    if (measure === 'mana') {
      let absorbed = 0;
      let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];
      let hitEntityId: string | undefined;

      for (const bar of world.barriers.values()) {
        if (absorbed >= amount) break;
        if (!bar.alive || bar.hp >= bar.maxHp) continue;
        if (pointInSpatialLocus(bar.center, locus, 3, bar.radius).inside) {
          const addHp = Math.min(bar.maxHp - bar.hp, amount - absorbed);
          bar.hp += addHp;
          absorbed += addHp;
          hitPos = [bar.center[0], bar.center[1], bar.center[2]];
        }
      }

      const rem = Math.max(0, amount - absorbed);
      if (rem > 0) {
        const res = world.applyMeasure('damage', rem * 0.4, locus.pos, r, { locus });
        if (res.absorbed > 0) {
          absorbed += Math.min(rem, res.absorbed / 0.4);
          if (res.hits[0]) {
            hitEntityId = String(res.hits[0].id);
            hitPos = posOf(res.hits[0]);
          }
        }
      }

      return {
        absorbed: clamp(absorbed, 0, amount),
        hitPos,
        ...(hitEntityId !== undefined ? { hitEntityId } : {}),
        reactions: 0,
      };
    }

    // Honest slime handling: viscous kinetic damping on moving points (zero absorption if stationary).
    if (measure === 'slime') {
      const targets = pointsInLocus(locus).filter(({ p }) => !p.anchored && len(p.vel) > 0.05);
      if (targets.length === 0) {
        return { absorbed: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]], reactions: 0 };
      }
      const shares = distribute(amount, targets.map((t) => t.w));
      let absorbed = 0;
      let hitEntityId: string | undefined;
      let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

      targets.forEach(({ p }, idx) => {
        const s = shares[idx]!;
        const v0Sq = p.vel[0] ** 2 + p.vel[1] ** 2 + p.vel[2] ** 2;
        const ke0 = 0.5 * p.mass * v0Sq;
        const maxDrainJ = s * 32;
        const ke1 = Math.max(0, ke0 - maxDrainJ);
        const factor = ke0 > 1e-9 ? Math.sqrt(ke1 / ke0) : 0;
        p.vel[0] *= factor;
        p.vel[1] *= factor;
        p.vel[2] *= factor;
        const used = Math.min(s, (ke0 - ke1) / 32);
        if (used > 0) {
          absorbed += used;
          if (hitEntityId === undefined) {
            hitEntityId = String(p.id);
            hitPos = posOf(p);
          }
        }
      });

      return {
        absorbed: clamp(absorbed, 0, amount),
        hitPos,
        ...(hitEntityId !== undefined ? { hitEntityId } : {}),
        reactions: 0,
      };
    }

    const isPoint = !locus.shape || locus.shape.kind === 'point';
    const targetId =
      isPoint && !SPAWN_MEASURES.has(measure) ? parseId(locus.entityId) : undefined;
    const worldMeasure = toWorldMeasure(measure);
    const res = world.applyMeasure(worldMeasure, amount, locus.pos, r, {
      locus,
      dir: locus.forward,
      ...(targetId !== undefined ? { targetId } : {}),
    });
    const first = res.hits[0];
    return {
      absorbed: clamp(res.absorbed, 0, amount),
      hitPos: first ? posOf(first) : [locus.pos[0], locus.pos[1], locus.pos[2]],
      ...(first ? { hitEntityId: String(first.id) } : {}),
      reactions: res.reactions.length,
    };
  };

  const applyTransmute: SpatialWorldDriver['applyTransmute'] = (locus, targetMeasure, amount) => {
    const mat = toTransmuteMaterial(targetMeasure);
    if (!mat || !(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, converted: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const candidates = pointsInLocus(locus).filter(({ p }) => {
      switch (mat) {
        case 'oil':
          return p.oiled < 95;
        case 'acid':
          return p.acidCoat < 95;
        case 'water':
          return p.wet < 95 || p.burning > 2;
        case 'lava':
          return p.burning < 95 || p.temp < 1180;
        case 'poison':
          return p.poison < 95;
        case 'blood':
          return p.blood < 95;
        case 'slime':
          return p.imbued !== 'slime' || p.imbuePower < 95;
        default:
          return p.mat !== mat;
      }
    });
    if (candidates.length === 0) {
      return { absorbed: 0, converted: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    let rem = amount;
    let absorbed = 0;
    let converted = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { p } of candidates) {
      if (rem < 10) break;
      const res = world.transmute(p.pos, p.r + 0.05, mat, rem);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        converted += res.hits.length;
        hitPos = posOf(p);
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), converted, hitPos };
  };

  const applyExcavate: SpatialWorldDriver['applyExcavate'] = (locus, _measure, amount, hardness) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, carved: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const effFactor = clamp(hardness / 2, 0.25, 3.0);
    const r = Math.max(0.6, locusEffectiveRadius(locus, 1.4));
    const res = world.applyMeasure('damage', amount * effFactor, locus.pos, r, { locus });
    return {
      absorbed: clamp(res.absorbed / effFactor, 0, amount),
      carved: res.destroyedIds.length,
      hitPos: res.hits[0] ? posOf(res.hits[0]) : [locus.pos[0], locus.pos[1], locus.pos[2]],
    };
  };

  const applyDispel: SpatialWorldDriver['applyDispel'] = (locus, _measure, amount, strength) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, dispelled: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const boost = clamp(strength / 10, 0.25, 3.0);
    let rem = amount * boost;
    let rawAbsorbed = 0;
    let dispelled = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const [id, f] of [...world.fields.entries()]) {
      if (rem <= 1e-6) break;
      if (f.locus?.tag === 'caster') continue;
      if (locus.sourceId !== undefined && f.locus?.sourceId === locus.sourceId) continue;
      if (pointInSpatialLocus(f.center, locus, 3, f.radius).inside) {
        const cost = Math.max(12, Math.abs(f.strength) * 18);
        if (rem >= cost * 0.5) {
          world.removeField(id);
          fieldKinds.delete(id);
          const spent = Math.min(rem, cost);
          rem -= spent;
          rawAbsorbed += spent;
          dispelled++;
          hitPos = [f.center[0], f.center[1], f.center[2]];
        }
      }
    }
    for (const [id, b] of [...world.barriers.entries()]) {
      if (rem <= 1e-6) break;
      if (!b.alive || b.hp <= 0) continue;
      if (b.locus?.tag === 'caster') continue;
      if (locus.sourceId !== undefined && b.locus?.sourceId === locus.sourceId) continue;
      if (b.ownerId !== undefined && locus.sourceId !== undefined && String(b.ownerId) === locus.sourceId) {
        continue;
      }
      if (pointInSpatialLocus(b.center, locus, 3, b.radius).inside) {
        const res = world.damageBarrier(id, rem);
        if (res.absorbed > 0) {
          rem -= res.absorbed;
          rawAbsorbed += res.absorbed;
          if (res.broken) dispelled++;
          hitPos = [b.center[0], b.center[1], b.center[2]];
        }
      }
    }
    for (const [id, t] of [...world.tethers.entries()]) {
      if (rem < 5) break;
      const a = world.pointById(t.aId);
      const hitA = a !== undefined && pointInSpatialLocus(a.pos, locus, 3, a.r).inside;
      const hitAnchor = t.anchor !== undefined && pointInSpatialLocus(t.anchor, locus, 3, 0.5).inside;
      if (hitA || hitAnchor) {
        world.removeTether(id);
        tetherMeta.delete(id);
        const spent = Math.min(rem, 12);
        rem -= spent;
        rawAbsorbed += spent;
        dispelled++;
        hitPos = hitA && a ? posOf(a) : t.anchor ? [t.anchor[0], t.anchor[1], t.anchor[2]] : hitPos;
      }
    }
    for (const { p } of pointsInLocus(locus)) {
      if (rem <= 0) break;
      const dirt = p.burning + p.frost + p.oiled + p.charge + p.acidCoat + p.poison + p.blood + p.imbuePower;
      if (dirt <= 0) continue;
      const ratio = clamp((rem * 3) / dirt, 0, 1);
      p.burning *= 1 - ratio;
      p.frost *= 1 - ratio;
      p.oiled *= 1 - ratio;
      p.charge *= 1 - ratio;
      p.acidCoat *= 1 - ratio;
      p.poison *= 1 - ratio;
      p.blood *= 1 - ratio;
      p.imbuePower *= 1 - ratio;
      if (p.imbuePower < 1) p.imbued = null;
      const spent = Math.min(rem, (dirt * ratio) / 3);
      rem -= spent;
      rawAbsorbed += spent;
      dispelled++;
      hitPos = posOf(p);
    }

    return { absorbed: clamp(rawAbsorbed / boost, 0, amount), dispelled, hitPos };
  };

  const applyImbue: SpatialWorldDriver['applyImbue'] = (locus, reagent, amount, _duration) => {
    const allowed = KINEMATIC_NATIVE_MEASURES.has(reagent) || reagent === 'poison' || reagent === 'blood';
    if (!(amount > 0) || !allowed) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const targets = pointsInLocus(locus);
    if (targets.length === 0) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const wm = toWorldMeasure(reagent);
    const share = amount / targets.length;
    let absorbed = 0;
    let count = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { p } of targets) {
      const used = world.imbuePoint(p, wm, share);
      if (used > 0) {
        absorbed += used;
        count++;
        if (hitEntityId === undefined) {
          hitEntityId = String(p.id);
          hitPos = posOf(p);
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

  const applyCatalyze: SpatialWorldDriver['applyCatalyze'] = (locus, measure, amount, boost) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, reactions: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const bScale = clamp(boost / 2, 0.5, 2.5);
    let rem = amount * bScale;
    let rawAbsorbed = 0;
    let reactions = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { p } of pointsInLocus(locus)) {
      if (rem <= 0.5 || !p.alive) break;
      const res = world.catalyze(p.pos, p.r + 0.1, rem, measure);
      if (res.absorbed > 0) {
        rawAbsorbed += res.absorbed;
        rem -= res.absorbed;
        reactions += res.reactions.length;
        hitPos = posOf(p);
      }
    }
    return { absorbed: clamp(rawAbsorbed / bScale, 0, amount), reactions, hitPos };
  };

  const applyDistill: SpatialWorldDriver['applyDistill'] = (locus, measure, amount, purity) => {
    const allowed = KINEMATIC_NATIVE_MEASURES.has(measure) || measure === 'poison' || measure === 'blood';
    if (!(amount > 0) || !allowed) {
      return { absorbed: 0, refined: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const pScale = clamp(purity, 0.25, 5.0);
    const wm = toWorldMeasure(measure);
    let rem = amount;
    let absorbed = 0;
    let refined = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { p } of pointsInLocus(locus)) {
      if (rem <= 0.5) break;
      const field =
        measure === 'water'
          ? 'wet'
          : measure === 'oil'
            ? 'oiled'
            : measure === 'acid'
              ? 'acidCoat'
              : measure === 'poison'
                ? 'poison'
                : measure === 'blood'
                  ? 'blood'
                  : measure === 'heat' || measure === 'lava'
                    ? 'burning'
                    : measure === 'frost' || measure === 'ice'
                      ? 'frost'
                      : measure === 'electric'
                        ? 'charge'
                        : null;
      if (field) {
        const cur = p[field];
        if (cur > 1 && cur < 99.5) {
          const gain = Math.min(100 - cur, rem * pScale);
          if (gain > 0.1) {
            p[field] = cur + gain;
            const spent = Math.min(rem, gain / pScale);
            rem -= spent;
            absorbed += spent;
            refined++;
            hitPos = posOf(p);
            continue;
          }
        }
      }
      if (p.imbued === wm && p.imbuePower > 1 && p.imbuePower < 99.5) {
        const gain = Math.min(100 - p.imbuePower, rem * pScale);
        if (gain > 0.1) {
          p.imbuePower += gain;
          const spent = Math.min(rem, gain / pScale);
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = posOf(p);
        }
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), refined, hitPos };
  };

  const applyAlloy: SpatialWorldDriver['applyAlloy'] = (locus, measure, amount, temper) => {
    if (!(amount > 0) || !KINEMATIC_NATIVE_MEASURES.has(measure)) {
      return { absorbed: 0, hardened: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const mult = clamp(1 + temper * 0.25, 1.1, 2.5);
    let rem = amount;
    let absorbed = 0;
    let hardened = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { p } of pointsInLocus(locus)) {
      if (rem < 6 || p.mat === 'explosive') continue;
      if (p.mat === 'stone' && (measure === 'metal' || measure === 'lava')) {
        const res = world.transmute(p.pos, p.r + 0.05, 'metal', rem);
        if (res.absorbed > 0) {
          rem -= res.absorbed;
          absorbed += res.absorbed;
          hardened += res.hits.length;
          hitPos = posOf(p);
          continue;
        }
      }
      const capHp = MAT_BASE_HP[p.mat] * mult;
      const room = Math.max(0, capHp - p.hp);
      if (room > 1) {
        const addHp = Math.min(room, rem * 3);
        p.maxHp = Math.max(p.maxHp, capHp);
        p.hp += addHp;
        const spent = Math.min(rem, addHp / 3);
        rem -= spent;
        absorbed += spent;
        hardened++;
        hitPos = posOf(p);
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
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], origin[2]] };
    }
    const subject =
      (entityId !== undefined ? livePointById(entityId) : undefined) ??
      world
        .alive()
        .filter((p) => !p.cloaked && dist(p.pos, origin) <= 2.5 + p.r)
        .sort((a, b) => dist(a.pos, origin) - dist(b.pos, origin))[0];

    if (!subject) {
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], origin[2]] };
    }
    const curPos = posOf(subject);
    const d = dist(curPos, targetPos);
    if (d > maxRange + 1e-6 || d < 1e-4) {
      return { absorbed: 0, moved: false, newPos: curPos };
    }
    const res = world.teleportPoint(subject.id, targetPos);
    if (!res.moved || !res.to) {
      return { absorbed: 0, moved: false, newPos: curPos };
    }
    return {
      absorbed: Math.min(amount, Math.max(1, d * 2.5)),
      moved: true,
      newPos: [res.to[0], res.to[1], res.to[2]],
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
    const alive = world.alive();
    let a = sourceEntityId !== undefined ? livePointById(sourceEntityId) : undefined;
    let b = targetEntityId !== undefined ? livePointById(targetEntityId) : undefined;
    if (!a && b) {
      a =
        alive
          .filter((x) => x.id !== b!.id && !x.anchored && dist(x.pos, b!.pos) <= maxRange)
          .sort((x, y) => dist(x.pos, b!.pos) - dist(y.pos, b!.pos))[0] ??
        alive.find((x) => x.id !== b!.id);
    } else if (!a) {
      a = alive.find((x) => !x.anchored) ?? alive[0];
    }
    if (!a) {
      return { absorbed: 0, swapped: false, posA: [0, 0, 0], posB: [0, 0, 0] };
    }
    if (!b) {
      b = alive
        .filter((x) => x.id !== a!.id && !x.anchored && dist(x.pos, a!.pos) <= maxRange)
        .sort((x, y) => dist(x.pos, a!.pos) - dist(y.pos, a!.pos))[0];
    }

    if (!b || a.id === b.id) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: b ? posOf(b) : posOf(a) };
    }
    const d = dist(a.pos, b.pos);
    if (d > maxRange + 1e-6) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: posOf(b) };
    }
    const res = world.swapPoints(a.id, b.id);
    if (!res.swapped) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: posOf(b) };
    }
    return {
      absorbed: Math.min(amount, Math.max(2, d * 3.0)),
      swapped: true,
      posA: posOf(a),
      posB: posOf(b),
    };
  };

  const applyLaunch: SpatialWorldDriver['applyLaunch'] = (locus, _measure, amount, impulseScale) => {
    if (!(amount > 0) || !(impulseScale > 0)) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const targets = pointsInLocus(locus).filter(({ p }) => !p.anchored);
    if (targets.length === 0) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const dir = norm(locus.forward, [1, 0, 0]);
    const shares = distribute(amount, targets.map((t) => t.w));
    let absorbed = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    targets.forEach(({ p }, idx) => {
      const s = shares[idx]!;
      const along = dot(p.vel, dir);
      const energy = s * impulseScale * 8;
      const q = along * Math.abs(along) + (2 * energy) / Math.max(1, p.mass);
      const targetAlong = clamp(Math.sign(q) * Math.sqrt(Math.abs(q)), -45, 45);
      const dv = targetAlong - along;
      if (Math.abs(dv) > 1e-6) {
        p.vel[0] += dir[0] * dv;
        p.vel[1] += dir[1] * dv;
        p.vel[2] += dir[2] * dv;
        const dE = Math.abs(0.5 * p.mass * (targetAlong * targetAlong - along * along));
        absorbed += Math.min(s, dE / Math.max(1, impulseScale * 8));
        if (hitEntityId === undefined) {
          hitEntityId = String(p.id);
          hitPos = posOf(p);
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
    const owner = livePointById(locus.entityId);
    if (owner) {
      const center = posOf(owner);
      const r = Math.max(0.5, locusEffectiveRadius(locus, 1.4));
      world.setBarrier(channelId, {
        center,
        radius: r,
        hp: Math.max(1, strength),
        measure: toWorldMeasure(measure),
        ownerId: owner.id,
        locus: { ...locus, pos: center },
      });
      return;
    }
    const { locus: adjLocus, center, radius } = liftGroundProjectedLocus(locus, 1.4);
    world.setBarrier(channelId, {
      center,
      radius,
      hp: Math.max(1, strength),
      measure: toWorldMeasure(measure),
      locus: adjLocus,
    });
  };

  const updateBarrier: SpatialWorldDriver['updateBarrier'] = (channelId, locus, strength) => {
    const bar = world.barriers.get(channelId);
    if (!bar || !bar.alive) return; // Never resurrect a shattered barrier.
    if (bar.ownerId === undefined) {
      const { locus: adjLocus, center, radius } = liftGroundProjectedLocus(locus, bar.radius);
      bar.center = [center[0], center[1], center[2]];
      bar.radius = radius;
      bar.locus = adjLocus;
    } else {
      const owner = world.pointById(bar.ownerId);
      const center = owner ? posOf(owner) : bar.center;
      bar.center = [center[0], center[1], center[2]];
      bar.locus = { ...locus, pos: [center[0], center[1], center[2]] };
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
    const { locus: adjLocus, center, radius } = liftGroundProjectedLocus(locus, 2.4);
    world.setField(channelId, {
      kind,
      center,
      radius,
      strength: calibrateFieldStrength(kind, value, world.g),
      forward: adjLocus.forward,
      axis: adjLocus.normal,
      locus: adjLocus,
    });
  };

  const updateField: SpatialWorldDriver['updateField'] = (channelId, locus, value) => {
    const kind = fieldKinds.get(channelId);
    const existing = world.fields.get(channelId);
    if (!kind || !existing) return;
    const { locus: adjLocus, center, radius } = liftGroundProjectedLocus(locus, existing.radius);
    existing.center = [center[0], center[1], center[2]];
    existing.radius = radius;
    existing.strength = calibrateFieldStrength(kind, value, world.g);
    existing.forward = [adjLocus.forward[0], adjLocus.forward[1], adjLocus.forward[2]];
    existing.axis = [adjLocus.normal[0], adjLocus.normal[1], adjLocus.normal[2]];
    existing.locus = adjLocus;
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
    let b = livePointById(toEntityId);
    let a = livePointById(fromEntityId);
    if (!a) {
      a = world
        .alive()
        .filter((p) => p.id !== b?.id && dist(p.pos, fromPos) <= 2.0 + p.r)
        .sort((x, y) => dist(x.pos, fromPos) - dist(y.pos, fromPos))[0];
    }
    if (!b) {
      b = world
        .alive()
        .filter((p) => p.id !== a?.id && dist(p.pos, toPos) <= 2.0 + p.r)
        .sort((x, y) => dist(x.pos, toPos) - dist(y.pos, toPos))[0];
    }

    if (a) {
      const posB: Vec3 = b ? posOf(b) : toPos;
      const span = dist(a.pos, posB);
      const restLen = clamp(Math.min(span * 0.35, 1.8), 0.25, Math.max(0.5, maxLength));
      world.setTether(channelId, {
        aId: a.id,
        ...(b ? { bId: b.id } : { anchor: toPos }),
        restLength: restLen,
        stiffness: Math.max(0.5, stiffness * 6),
        damping: Math.sqrt(Math.max(1, stiffness)) * 4,
      });
      tetherMeta.set(channelId, {
        aId: a.id,
        ...(b ? { bId: b.id } : { anchor: [toPos[0], toPos[1], toPos[2]] }),
        maxLength: Math.max(0.5, maxLength),
      });
    } else if (b) {
      // Fixed-point fromPos -> toEnt tether (e.g. caster grapple / hookbolt in non-RPG 3D world).
      const span = dist(b.pos, fromPos);
      const restLen = clamp(Math.min(span * 0.35, 1.8), 0.25, Math.max(0.5, maxLength));
      world.setTether(channelId, {
        aId: b.id,
        anchor: fromPos,
        restLength: restLen,
        stiffness: Math.max(0.5, stiffness * 6),
        damping: Math.sqrt(Math.max(1, stiffness)) * 4,
      });
      tetherMeta.set(channelId, {
        aId: b.id,
        anchor: [fromPos[0], fromPos[1], fromPos[2]],
        maxLength: Math.max(0.5, maxLength),
      });
    }
  };

  const removeTether = (channelId: number): void => {
    tetherMeta.delete(channelId);
    world.removeTether(channelId);
  };

  const isTetherSnapped = (channelId: number): boolean => {
    const meta = tetherMeta.get(channelId);
    if (!meta || !world.tethers.has(channelId)) return true;
    const a = world.pointById(meta.aId);
    if (!a) return true;
    const b = meta.bId !== undefined ? world.pointById(meta.bId) : undefined;
    if (meta.bId !== undefined && !b) return true;
    const posB: Vec3 | undefined = b ? b.pos : meta.anchor;
    if (!posB) return true;
    if (dist(a.pos, posB) > meta.maxLength * 1.5) {
      removeTether(channelId);
      return true;
    }
    return false;
  };

  return {
    name: 'kinematic3d',
    dims: 3,
    gravity: [0, 0, -world.g],
    up: UP,
    defaultNormal: DEFAULT_NORMAL,
    nativeMeasures: KINEMATIC_NATIVE_MEASURES,
    nativeConcepts: KINEMATIC_NATIVE_CONCEPTS,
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
