/**
 * OGMR v1.0.0 Spatial World Driver for the 3D Rapier WASM Rigid-Body World (`worlds/rapier/adapter.ts`).
 *
 * Bridges all `SpatialWorldDriver` operations onto `RapierWorld` (Z-up) with:
 * - Strictly honest absorption accounting (material-terrain measures `wood`, `poison`, `blood`
 *   are honestly NOT absorbed; zero fake kinetic pushes for thermal/acid/oil/water).
 * - Full 3D shape awareness (`point`, `polygon`, `cone`, `wall`, `ring`) via `kits/physical-shapes.ts`.
 * - Genuine Rapier rigid-body impulses, fracture/shattering, calibrated 3D fields, intercepting
 *   barriers with broken-channel reporting, and 3D damped Hooke spring tethers.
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
import {
  INTEGRITY_PER_M3,
  type Body,
  type RapierMaterial,
  type RapierWorld,
} from './world.ts';

const RAPIER_NATIVE_MEASURES: ReadonlySet<string> = new Set<string>([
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

const RAPIER_NATIVE_CONCEPTS: ReadonlySet<string> = new Set<string>(ALCHEMY_CONCEPTS);

const UP: Vec3 = [0, 0, 1];
const DEFAULT_NORMAL: Vec3 = [0, 0, 1];
const SPAWN_MEASURES = new Set<string>(['stone', 'metal', 'ice', 'gunpowder']);

const MAT_INTEGRITY_MULT: Record<RapierMaterial, number> = {
  wood: 1.0,
  stone: 2.0,
  metal: 2.6,
  ice: 0.7,
  explosive: 0.55,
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
): RapierMaterial | 'acid' | 'oil' | 'water' | 'lava' | 'poison' | 'blood' | 'slime' | null {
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

export function createRapierDriver(world: RapierWorld): SpatialWorldDriver {
  const fieldKinds = new Map<number, SpatialFieldKind>();
  const tetherMeta = new Map<number, TetherMeta>();

  const toSnapshot = (b: Body): SpatialEntitySnapshot => ({
    id: String(b.id),
    pos: world.pos(b),
    vel: world.vel(b),
    radius: b.size,
    hp: b.integrity,
    maxHp: b.maxIntegrity,
    team: 'neutral',
    cloaked: b.cloaked,
    anchored: b.anchored,
  });

  const parseId = (id: string | undefined): number | undefined => {
    if (id === undefined) return undefined;
    const n = Number(id);
    return Number.isInteger(n) && n > 0 ? n : undefined;
  };

  const liveBodyById = (id: string | undefined): Body | undefined => {
    const n = parseId(id);
    return n !== undefined ? world.bodyById(n) : undefined;
  };

  const bodiesInLocus = (locus: SpatialLocusData): Array<{ b: Body; p: Vec3; w: number }> => {
    const isPoint = !locus.shape || locus.shape.kind === 'point';
    if (isPoint && locus.entityId !== undefined) {
      const exact = liveBodyById(locus.entityId);
      if (exact) {
        const ep = world.pos(exact);
        if (dist(ep, locus.pos) <= Math.max(1.8, exact.size + 1.0)) {
          return [{ b: exact, p: ep, w: 1 }];
        }
      }
    }
    const out: Array<{ b: Body; p: Vec3; w: number }> = [];
    for (const b of world.live()) {
      const p = world.pos(b);
      const pad = isPoint ? Math.max(1.0, b.size + 0.6) : b.size;
      const c = pointInSpatialLocus(p, locus, 3, pad);
      if (c.inside) {
        out.push({ b, p, w: Math.max(c.falloff, 0.1) });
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

  const getEntities = (): SpatialEntitySnapshot[] => world.live().map(toSnapshot);

  const getEntity = (id: string): SpatialEntitySnapshot | null => {
    const b = liveBodyById(id);
    return b ? toSnapshot(b) : null;
  };

  const getCasterEntity = (): SpatialEntitySnapshot | null => null;

  const getBounds = (): { min: Vec3; max: Vec3 } => ({
    min: [-60, -60, 0],
    max: [60, 60, 40],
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
            ? world.bodyById(hit.id)?.mat
            : undefined;
    return {
      hit: true,
      pos: [hit.point[0], hit.point[1], hit.point[2]],
      normal: norm(hit.normal, scale(d3, -1)),
      dist: hit.t,
      ...(hit.kind === 'body' && hit.id !== undefined ? { entityId: String(hit.id) } : {}),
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
            : world.bodyById(hit.id ?? -1)?.mat ?? 'body';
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

    for (const { b, p } of bodiesInLocus(locus)) {
      if (b.cloaked) continue;
      let val = 0;
      switch (wm) {
        case 'wood':
        case 'stone':
        case 'metal':
        case 'ice':
          val = b.mat === wm ? b.rb.mass() : 0;
          break;
        case 'gunpowder':
          val = b.mat === 'explosive' ? b.rb.mass() : 0;
          break;
        case 'heat':
        case 'lava':
          val = Math.max(0, b.temp - 20) + b.burning;
          break;
        case 'frost':
          val = b.frost + Math.max(0, -b.temp);
          break;
        case 'water':
          val = b.wet;
          break;
        case 'oil':
          val = b.oiled;
          break;
        case 'electricity':
          val = b.charge;
          break;
        case 'acid':
          val = b.acidCoat;
          break;
        case 'poison':
          val = b.poison;
          break;
        case 'blood':
          val = b.blood;
          break;
        case 'kinetic': {
          const v = world.vel(b);
          val = 0.5 * b.rb.mass() * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2);
          break;
        }
        case 'cohesion':
          val = Math.max(0, b.maxIntegrity - b.integrity);
          break;
        case 'damage':
          val = b.integrity;
          break;
        case 'mana':
          val = b.barrierHp;
          break;
        default:
          val = b.imbued === wm ? b.imbuePower : 0;
          break;
      }
      if (val > 0) {
        concentration += val;
        if (hitEntityId === undefined) {
          hitEntityId = String(b.id);
          hitPos = p;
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
    if (!(amount > 0) || !Number.isFinite(amount) || !RAPIER_NATIVE_MEASURES.has(measure)) {
      return { absorbed: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }

    const r = Math.max(0.5, locusEffectiveRadius(locus, 1.3));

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
            hitPos = world.pos(res.hits[0]);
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

    if (measure === 'slime') {
      const targets = bodiesInLocus(locus).filter(({ b }) => !b.anchored && len(world.vel(b)) > 0.05);
      if (targets.length === 0) {
        return { absorbed: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]], reactions: 0 };
      }
      const shares = distribute(amount, targets.map((t) => t.w));
      let absorbed = 0;
      let hitEntityId: string | undefined;
      let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

      targets.forEach(({ b, p }, idx) => {
        if (!b.alive) return;
        const s = shares[idx]!;
        const v = world.vel(b);
        const m = Math.max(0.1, b.rb.mass());
        const ke0 = 0.5 * m * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2);
        const maxDrainJ = s * 48;
        const ke1 = Math.max(0, ke0 - maxDrainJ);
        const factor = ke0 > 1e-9 ? Math.sqrt(ke1 / ke0) : 0;
        b.rb.setLinvel({ x: v[0] * factor, y: v[1] * factor, z: v[2] * factor }, true);
        const used = Math.min(s, (ke0 - ke1) / 48);
        if (used > 0) {
          absorbed += used;
          if (hitEntityId === undefined) {
            hitEntityId = String(b.id);
            hitPos = p;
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
      hitPos: first ? world.pos(first) : [locus.pos[0], locus.pos[1], locus.pos[2]],
      ...(first ? { hitEntityId: String(first.id) } : {}),
      reactions: res.reactions.length,
    };
  };

  const applyTransmute: SpatialWorldDriver['applyTransmute'] = (locus, targetMeasure, amount) => {
    const mat = toTransmuteMaterial(targetMeasure);
    if (!mat || !(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, converted: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const candidates = bodiesInLocus(locus).filter(({ b }) => {
      switch (mat) {
        case 'oil':
          return b.oiled < 95;
        case 'acid':
          return b.acidCoat < 95;
        case 'water':
          return b.wet < 95 || b.burning > 2;
        case 'lava':
          return b.burning < 95 || b.temp < 1180;
        case 'poison':
          return b.poison < 95;
        case 'blood':
          return b.blood < 95;
        case 'slime':
          return b.imbued !== 'slime' || b.imbuePower < 95;
        default:
          return b.mat !== mat;
      }
    });
    if (candidates.length === 0) {
      return { absorbed: 0, converted: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    let rem = amount;
    let absorbed = 0;
    let converted = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { b, p } of candidates) {
      if (rem < 10 || !b.alive) break;
      const res = world.transmute(p, b.size + 0.05, mat, rem);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        converted += res.hits.length;
        hitPos = p;
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), converted, hitPos };
  };

  const applyExcavate: SpatialWorldDriver['applyExcavate'] = (locus, _measure, amount, hardness) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, carved: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const effFactor = clamp(hardness / 2, 0.25, 3.0);
    const r = Math.max(0.6, locusEffectiveRadius(locus, 1.5));
    const res = world.applyMeasure('damage', amount * effFactor, locus.pos, r, { locus });
    return {
      absorbed: clamp(res.absorbed / effFactor, 0, amount),
      carved: res.destroyedIds.length,
      hitPos: res.hits[0] ? world.pos(res.hits[0]) : [locus.pos[0], locus.pos[1], locus.pos[2]],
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
    for (const [id, bar] of [...world.barriers.entries()]) {
      if (rem <= 1e-6) break;
      if (!bar.alive || bar.hp <= 0) continue;
      if (bar.locus?.tag === 'caster') continue;
      if (locus.sourceId !== undefined && bar.locus?.sourceId === locus.sourceId) continue;
      if (bar.ownerId !== undefined && locus.sourceId !== undefined && String(bar.ownerId) === locus.sourceId) {
        continue;
      }
      if (pointInSpatialLocus(bar.center, locus, 3, bar.radius).inside) {
        const res = world.damageBarrier(id, rem);
        if (res.absorbed > 0) {
          rem -= res.absorbed;
          rawAbsorbed += res.absorbed;
          if (res.broken) dispelled++;
          hitPos = [bar.center[0], bar.center[1], bar.center[2]];
        }
      }
    }
    for (const [id, t] of [...world.tethers.entries()]) {
      if (rem < 5) break;
      const a = world.bodyById(t.aId);
      const hitA = a !== undefined && pointInSpatialLocus(world.pos(a), locus, 3, a.size).inside;
      const hitAnchor = t.anchor !== undefined && pointInSpatialLocus(t.anchor, locus, 3, 0.5).inside;
      if (hitA || hitAnchor) {
        world.removeTether(id);
        tetherMeta.delete(id);
        const spent = Math.min(rem, 12);
        rem -= spent;
        rawAbsorbed += spent;
        dispelled++;
        hitPos = hitA && a ? world.pos(a) : t.anchor ? [t.anchor[0], t.anchor[1], t.anchor[2]] : hitPos;
      }
    }
    for (const { b, p } of bodiesInLocus(locus)) {
      if (rem <= 0) break;
      const dirt = b.burning + b.frost + b.oiled + b.charge + b.acidCoat + b.poison + b.blood + b.imbuePower;
      if (dirt <= 0) continue;
      const ratio = clamp((rem * 3) / dirt, 0, 1);
      b.burning *= 1 - ratio;
      b.frost *= 1 - ratio;
      b.oiled *= 1 - ratio;
      b.charge *= 1 - ratio;
      b.acidCoat *= 1 - ratio;
      b.poison *= 1 - ratio;
      b.blood *= 1 - ratio;
      b.imbuePower *= 1 - ratio;
      if (b.imbuePower < 1) b.imbued = null;
      const spent = Math.min(rem, (dirt * ratio) / 3);
      rem -= spent;
      rawAbsorbed += spent;
      dispelled++;
      hitPos = p;
    }

    return { absorbed: clamp(rawAbsorbed / boost, 0, amount), dispelled, hitPos };
  };

  const applyImbue: SpatialWorldDriver['applyImbue'] = (locus, reagent, amount, _duration) => {
    const allowed = RAPIER_NATIVE_MEASURES.has(reagent) || reagent === 'poison' || reagent === 'blood';
    if (!(amount > 0) || !allowed) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const targets = bodiesInLocus(locus);
    if (targets.length === 0) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const wm = toWorldMeasure(reagent);
    const share = amount / targets.length;
    let absorbed = 0;
    let count = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { b, p } of targets) {
      const used = world.imbueBody(b, wm, share);
      if (used > 0) {
        absorbed += used;
        count++;
        if (hitEntityId === undefined) {
          hitEntityId = String(b.id);
          hitPos = p;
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

    for (const { b, p } of bodiesInLocus(locus)) {
      if (rem <= 0.5 || !b.alive) break;
      const res = world.catalyze(p, b.size + 0.1, rem, measure);
      if (res.absorbed > 0) {
        rawAbsorbed += res.absorbed;
        rem -= res.absorbed;
        reactions += res.reactions.length;
        hitPos = p;
      }
    }
    return { absorbed: clamp(rawAbsorbed / bScale, 0, amount), reactions, hitPos };
  };

  const applyDistill: SpatialWorldDriver['applyDistill'] = (locus, measure, amount, purity) => {
    const allowed = RAPIER_NATIVE_MEASURES.has(measure) || measure === 'poison' || measure === 'blood';
    if (!(amount > 0) || !allowed) {
      return { absorbed: 0, refined: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const pScale = clamp(purity, 0.25, 5.0);
    const wm = toWorldMeasure(measure);
    let rem = amount;
    let absorbed = 0;
    let refined = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { b, p } of bodiesInLocus(locus)) {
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
        const cur = b[field];
        if (cur > 1 && cur < 99.5) {
          const gain = Math.min(100 - cur, rem * pScale);
          if (gain > 0.1) {
            b[field] = cur + gain;
            const spent = Math.min(rem, gain / pScale);
            rem -= spent;
            absorbed += spent;
            refined++;
            hitPos = p;
            continue;
          }
        }
      }
      if (b.imbued === wm && b.imbuePower > 1 && b.imbuePower < 99.5) {
        const gain = Math.min(100 - b.imbuePower, rem * pScale);
        if (gain > 0.1) {
          b.imbuePower += gain;
          const spent = Math.min(rem, gain / pScale);
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = p;
        }
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), refined, hitPos };
  };

  const applyAlloy: SpatialWorldDriver['applyAlloy'] = (locus, measure, amount, temper) => {
    if (!(amount > 0) || !RAPIER_NATIVE_MEASURES.has(measure)) {
      return { absorbed: 0, hardened: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const mult = clamp(1 + temper * 0.25, 1.1, 2.5);
    let rem = amount;
    let absorbed = 0;
    let hardened = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { b, p } of bodiesInLocus(locus)) {
      if (rem < 6 || !b.alive || b.mat === 'explosive') continue;
      if (b.mat === 'stone' && (measure === 'metal' || measure === 'lava')) {
        const res = world.transmute(p, b.size + 0.05, 'metal', rem);
        if (res.absorbed > 0) {
          rem -= res.absorbed;
          absorbed += res.absorbed;
          hardened += res.hits.length;
          hitPos = p;
          continue;
        }
      }
      const vol = b.shape === 'box' ? (2 * b.size) ** 3 : (4 / 3) * Math.PI * b.size ** 3 * 2;
      const capInt = INTEGRITY_PER_M3 * vol * MAT_INTEGRITY_MULT[b.mat] * mult;
      const room = Math.max(0, capInt - b.integrity);
      if (room > 10) {
        const addInt = Math.min(room, rem * 40);
        b.maxIntegrity = Math.max(b.maxIntegrity, capInt);
        b.integrity += addInt;
        const spent = Math.min(rem, addInt / 40);
        rem -= spent;
        absorbed += spent;
        hardened++;
        hitPos = p;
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
      (entityId !== undefined ? liveBodyById(entityId) : undefined) ??
      world
        .live()
        .filter((b) => !b.cloaked && dist(world.pos(b), origin) <= 2.5 + b.size)
        .sort((a, b) => dist(world.pos(a), origin) - dist(world.pos(b), origin))[0];

    if (!subject) {
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], origin[2]] };
    }
    const curPos = world.pos(subject);
    const d = dist(curPos, targetPos);
    if (d > maxRange + 1e-6 || d < 1e-4) {
      return { absorbed: 0, moved: false, newPos: curPos };
    }
    const res = world.teleportBody(subject.id, targetPos);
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
    const live = world.live();
    let a = sourceEntityId !== undefined ? liveBodyById(sourceEntityId) : undefined;
    let b = targetEntityId !== undefined ? liveBodyById(targetEntityId) : undefined;
    if (!a && b) {
      const pb = world.pos(b);
      a =
        live
          .filter((x) => x.id !== b!.id && !x.anchored && dist(world.pos(x), pb) <= maxRange)
          .sort((x, y) => dist(world.pos(x), pb) - dist(world.pos(y), pb))[0] ??
        live.find((x) => x.id !== b!.id);
    } else if (!a) {
      a = live.find((x) => !x.anchored) ?? live[0];
    }
    if (!a) {
      return { absorbed: 0, swapped: false, posA: [0, 0, 0], posB: [0, 0, 0] };
    }
    const pa = world.pos(a);
    if (!b) {
      b = live
        .filter((x) => x.id !== a!.id && !x.anchored && dist(world.pos(x), pa) <= maxRange)
        .sort((x, y) => dist(world.pos(x), pa) - dist(world.pos(y), pa))[0];
    }

    if (!b || a.id === b.id) {
      return { absorbed: 0, swapped: false, posA: pa, posB: b ? world.pos(b) : pa };
    }
    const pb = world.pos(b);
    const d = dist(pa, pb);
    if (d > maxRange + 1e-6) {
      return { absorbed: 0, swapped: false, posA: pa, posB: pb };
    }
    const res = world.swapBodies(a.id, b.id);
    if (!res.swapped) {
      return { absorbed: 0, swapped: false, posA: pa, posB: pb };
    }
    return {
      absorbed: Math.min(amount, Math.max(2, d * 3.0)),
      swapped: true,
      posA: world.pos(a),
      posB: world.pos(b),
    };
  };

  const applyLaunch: SpatialWorldDriver['applyLaunch'] = (locus, _measure, amount, impulseScale) => {
    if (!(amount > 0) || !(impulseScale > 0)) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const targets = bodiesInLocus(locus).filter(({ b }) => !b.anchored);
    if (targets.length === 0) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const dir = norm(locus.forward, [1, 0, 0]);
    const shares = distribute(amount, targets.map((t) => t.w));
    let absorbed = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    targets.forEach(({ b, p }, idx) => {
      if (!b.alive) return;
      const s = shares[idx]!;
      const m = Math.max(0.1, b.rb.mass());
      const v = world.vel(b);
      const along = dot(v, dir);
      const energy = s * impulseScale * 10;
      const q = along * Math.abs(along) + (2 * energy) / m;
      const targetAlong = clamp(Math.sign(q) * Math.sqrt(Math.abs(q)), -45, 45);
      const dv = targetAlong - along;
      if (Math.abs(dv) > 1e-6) {
        const j = m * dv;
        b.rb.applyImpulse({ x: dir[0] * j, y: dir[1] * j, z: dir[2] * j }, true);
        const dE = Math.abs(0.5 * m * (targetAlong * targetAlong - along * along));
        absorbed += Math.min(s, dE / Math.max(1, impulseScale * 10));
        if (hitEntityId === undefined) {
          hitEntityId = String(b.id);
          hitPos = p;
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
    const owner = liveBodyById(locus.entityId);
    if (owner) {
      const center = world.pos(owner);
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
      const owner = world.bodyById(bar.ownerId);
      const center = owner ? world.pos(owner) : bar.center;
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
    let b = liveBodyById(toEntityId);
    let a = liveBodyById(fromEntityId);
    if (!a) {
      a = world
        .live()
        .filter((x) => x.id !== b?.id && dist(world.pos(x), fromPos) <= 2.0 + x.size)
        .sort((x, y) => dist(world.pos(x), fromPos) - dist(world.pos(y), fromPos))[0];
    }
    if (!b) {
      b = world
        .live()
        .filter((x) => x.id !== a?.id && dist(world.pos(x), toPos) <= 2.0 + x.size)
        .sort((x, y) => dist(world.pos(x), toPos) - dist(world.pos(y), toPos))[0];
    }

    if (a) {
      const posA = world.pos(a);
      const posB: Vec3 = b ? world.pos(b) : toPos;
      const span = dist(posA, posB);
      const restLen = clamp(Math.min(span * 0.35, 1.8), 0.25, Math.max(0.5, maxLength));
      world.setTether(channelId, {
        aId: a.id,
        ...(b ? { bId: b.id } : { anchor: toPos }),
        restLength: restLen,
        stiffness: Math.max(10, stiffness * 14),
        damping: Math.sqrt(Math.max(1, stiffness)) * 8,
        maxForce: 8000,
      });
      tetherMeta.set(channelId, {
        aId: a.id,
        ...(b ? { bId: b.id } : { anchor: [toPos[0], toPos[1], toPos[2]] }),
        maxLength: Math.max(0.5, maxLength),
      });
    } else if (b) {
      // Fixed-point fromPos -> toEnt tether (e.g. caster grapple / hookbolt in non-RPG 3D world).
      const posB = world.pos(b);
      const span = dist(posB, fromPos);
      const restLen = clamp(Math.min(span * 0.35, 1.8), 0.25, Math.max(0.5, maxLength));
      world.setTether(channelId, {
        aId: b.id,
        anchor: fromPos,
        restLength: restLen,
        stiffness: Math.max(10, stiffness * 14),
        damping: Math.sqrt(Math.max(1, stiffness)) * 8,
        maxForce: 8000,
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
    const a = world.bodyById(meta.aId);
    if (!a) return true;
    const b = meta.bId !== undefined ? world.bodyById(meta.bId) : undefined;
    if (meta.bId !== undefined && !b) return true;
    const posB: Vec3 | undefined = b ? world.pos(b) : meta.anchor;
    if (!posB) return true;
    if (dist(world.pos(a), posB) > meta.maxLength * 1.5) {
      removeTether(channelId);
      return true;
    }
    return false;
  };

  return {
    name: 'rapier3d',
    dims: 3,
    gravity: [0, 0, -world.g],
    up: UP,
    defaultNormal: DEFAULT_NORMAL,
    nativeMeasures: RAPIER_NATIVE_MEASURES,
    nativeConcepts: RAPIER_NATIVE_CONCEPTS,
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
