/**
 * OGMR v1.0.0 Spatial World Driver for the 3D Destructible Voxel Alchemy World (`worlds/voxel/adapter.ts`).
 *
 * Bridges all `SpatialWorldDriver` operations onto `VoxelWorld` (Z-up) with:
 * - Honest absorption accounting across all 20 spatial/alchemy measures (zero fake absorption).
 * - Full 3D shape awareness (`point`, `polygon`, `cone`, `wall`, `ring`) over both voxels and mobs.
 * - Voxel placement, transmutation, excavation, alloying, distillation, fluid reactions,
 *   calibrated 3D fields, intercepting barriers with broken-channel reporting, and spring tethers.
 */
import { locusEffectiveRadius, type SpatialLocusData } from '../../kits/locus.ts';
import { pointInSpatialLocus, spatialLocusBounds } from '../../kits/physical-shapes.ts';
import { distribute } from '../../kits/spatial.ts';
import { clamp } from '../../kits/util.ts';
import { addScaled, dist, dot, norm, scale, type Vec3 } from '../../kits/vec.ts';
import { ALCHEMY_CONCEPTS, ALCHEMY_MEASURES } from '../../presets/lexicon.ts';
import type {
  SpatialEntitySnapshot,
  SpatialFieldKind,
  SpatialRaycastResult,
  SpatialWorldDriver,
} from '../spatial-adapter.ts';
import {
  ACID,
  AIR,
  BLOCK_NAMES,
  blockCodeFromName,
  DIRT,
  GUNPOWDER,
  HARDNESS,
  ICE,
  LAVA,
  METAL,
  OIL,
  SLIME,
  STONE,
  WATER,
  WOOD,
  type Mob,
  type VoxelWorld,
} from './world.ts';

const VOXEL_NATIVE_MEASURES: ReadonlySet<string> = new Set<string>(ALCHEMY_MEASURES);
const VOXEL_NATIVE_CONCEPTS: ReadonlySet<string> = new Set<string>(ALCHEMY_CONCEPTS);

const UP: Vec3 = [0, 0, 1];
const DEFAULT_NORMAL: Vec3 = [0, 0, 1];
const PLACE_BLOCK_COST = 14;
const BREAK_J_PER_UNIT = 50;

const BLOCK_PLACING_MEASURES = new Set<string>([
  'stone',
  'wood',
  'water',
  'ice',
  'metal',
  'oil',
  'gunpowder',
  'slime',
]);

const NEIGHBORS_6: readonly (readonly [number, number, number])[] = [
  [1, 0, 0],
  [-1, 0, 0],
  [0, 1, 0],
  [0, -1, 0],
  [0, 0, 1],
  [0, 0, -1],
];

interface TetherMeta {
  aId: number;
  bId?: number;
  anchor?: Vec3;
  maxLength: number;
}

function toWorldMeasure(measure: string): string {
  return measure === 'electric' ? 'electricity' : measure;
}

function mobTeamOf(m: Mob): SpatialEntitySnapshot['team'] {
  if (m.name === 'caster' || m.name === 'player') return 'player';
  if (m.name === 'ally') return 'ally';
  return 'enemy';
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

export function createVoxelDriver(world: VoxelWorld): SpatialWorldDriver {
  const fieldKinds = new Map<number, SpatialFieldKind>();
  const tetherMeta = new Map<number, TetherMeta>();

  const posOf = (m: Mob): Vec3 => [m.pos[0], m.pos[1], m.pos[2]];

  const toSnapshot = (m: Mob): SpatialEntitySnapshot => ({
    id: String(m.id),
    pos: posOf(m),
    vel: [m.vel[0], m.vel[1], m.vel[2]],
    radius: 0.45,
    hp: m.hp,
    maxHp: m.maxHp,
    team: mobTeamOf(m),
    cloaked: m.cloaked,
    anchored: m.anchored,
  });

  const parseId = (id: string | undefined): number | undefined => {
    if (id === undefined) return undefined;
    const n = Number(id);
    return Number.isInteger(n) && n > 0 ? n : undefined;
  };

  const liveMobById = (id: string | undefined): Mob | undefined => {
    const n = parseId(id);
    return n !== undefined ? world.mobById(n) : undefined;
  };

  const mobsInLocus = (locus: SpatialLocusData): Array<{ m: Mob; w: number }> => {
    const isPoint = !locus.shape || locus.shape.kind === 'point';
    if (isPoint && locus.entityId !== undefined) {
      const exact = liveMobById(locus.entityId);
      if (exact && dist(exact.pos, locus.pos) <= 1.8) {
        return [{ m: exact, w: 1 }];
      }
    }
    const out: Array<{ m: Mob; w: number }> = [];
    for (const m of world.alive()) {
      const pad = isPoint ? 1.0 : 0.45;
      const c = pointInSpatialLocus(m.pos, locus, 3, pad);
      if (c.inside) {
        out.push({ m, w: Math.max(c.falloff, 0.1) });
      }
    }
    return out;
  };

  const blocksInLocus = (
    locus: SpatialLocusData,
    accept: (code: number, idx: number) => boolean,
  ): Array<{ i: number; x: number; y: number; z: number; d: number; w: number }> => {
    const b = spatialLocusBounds(locus, 3);
    const x0 = Math.max(0, Math.floor(b.min[0]) - 1);
    const x1 = Math.min(world.nx - 1, Math.ceil(b.max[0]) + 1);
    const y0 = Math.max(0, Math.floor(b.min[1]) - 1);
    const y1 = Math.min(world.ny - 1, Math.ceil(b.max[1]) + 1);
    const z0 = Math.max(0, Math.floor(b.min[2]) - 1);
    const z1 = Math.min(world.nz - 1, Math.ceil(b.max[2]) + 1);
    const isPoint = !locus.shape || locus.shape.kind === 'point';
    const pad = isPoint ? 1.0 : 0.5;
    const out: Array<{ i: number; x: number; y: number; z: number; d: number; w: number }> = [];

    for (let z = z0; z <= z1; z++) {
      for (let y = y0; y <= y1; y++) {
        for (let x = x0; x <= x1; x++) {
          const i = world.idx(x, y, z);
          if (!accept(world.cells[i]!, i)) continue;
          const pt: Vec3 = [x + 0.5, y + 0.5, z + 0.5];
          const c = pointInSpatialLocus(pt, locus, 3, pad);
          if (c.inside) {
            out.push({ i, x, y, z, d: c.dist, w: Math.max(c.falloff, 0.1) });
          }
        }
      }
    }
    out.sort((a, b2) => a.d - b2.d);
    return out;
  };

  const getEntities = (): SpatialEntitySnapshot[] => world.alive().map(toSnapshot);

  const getEntity = (id: string): SpatialEntitySnapshot | null => {
    const m = liveMobById(id);
    return m ? toSnapshot(m) : null;
  };

  const getCasterEntity = (): SpatialEntitySnapshot | null => {
    const caster = world.alive().find((m) => m.name === 'caster' || m.name === 'player');
    return caster ? toSnapshot(caster) : null;
  };

  const getBounds = (): { min: Vec3; max: Vec3 } => ({
    min: [0, 0, 0],
    max: [world.nx, world.ny, world.nz],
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
    const hit = world.raycast(origin, d3, range, ignoreNum !== undefined ? { ignoreMobIds: [ignoreNum] } : undefined);
    if (!hit) {
      return {
        hit: false,
        pos: addScaled(origin, d3, range),
        normal: scale(d3, -1),
        dist: range,
      };
    }
    const surfaceTag =
      hit.kind === 'voxel' && hit.block !== undefined
        ? BLOCK_NAMES[hit.block]
        : hit.kind === 'barrier'
          ? 'barrier'
          : undefined;
    return {
      hit: true,
      pos: [hit.point[0], hit.point[1], hit.point[2]],
      normal: norm(hit.normal, scale(d3, -1)),
      dist: hit.t,
      ...(hit.kind === 'mob' && hit.id !== undefined ? { entityId: String(hit.id) } : {}),
      ...(surfaceTag !== undefined ? { surfaceTag } : {}),
    };
  };

  const projectToSurface = (pos: Vec3, maxDrop: number): { pos: Vec3; normal: Vec3; tag?: string } => {
    const drop = Math.max(0, maxDrop);
    const hit = world.raycast(pos, [0, 0, -1], drop);
    if (hit) {
      const tag =
        hit.kind === 'voxel' && hit.block !== undefined
          ? BLOCK_NAMES[hit.block]
          : hit.kind;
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

    const code = blockCodeFromName(wm);
    if (code !== null && code !== AIR) {
      const bs = blocksInLocus(locus, (c) => c === code);
      concentration += bs.length * 10;
      if (bs[0]) hitPos = [bs[0].x + 0.5, bs[0].y + 0.5, bs[0].z + 0.5];
    } else if (wm === 'heat') {
      const bs = blocksInLocus(locus, (c, i) => c !== AIR && world.heat[i]! > 50);
      for (const b of bs) concentration += world.heat[b.i]! * 0.05;
      if (bs[0]) hitPos = [bs[0].x + 0.5, bs[0].y + 0.5, bs[0].z + 0.5];
    } else if (wm === 'frost') {
      const bs = blocksInLocus(locus, (c, i) => c === ICE || (c !== AIR && world.heat[i]! < -50));
      for (const b of bs) concentration += Math.max(10, -world.heat[b.i]! * 0.05);
      if (bs[0]) hitPos = [bs[0].x + 0.5, bs[0].y + 0.5, bs[0].z + 0.5];
    } else if (wm === 'cohesion') {
      const bs = blocksInLocus(locus, (c, i) => HARDNESS[c] !== undefined && world.damage[i]! > 0);
      for (const b of bs) concentration += world.damage[b.i]! / BREAK_J_PER_UNIT;
    } else if (wm === 'damage') {
      const bs = blocksInLocus(locus, (c) => HARDNESS[c] !== undefined);
      for (const b of bs) concentration += Math.max(0, (HARDNESS[world.cells[b.i]!] ?? 0) - world.damage[b.i]!) / BREAK_J_PER_UNIT;
    }

    for (const { m } of mobsInLocus(locus)) {
      if (m.cloaked) continue;
      let val = 0;
      switch (wm) {
        case 'heat':
        case 'lava':
          val = m.burn;
          break;
        case 'frost':
          val = m.frost;
          break;
        case 'water':
        case 'blood':
          val = m.wet;
          break;
        case 'oil':
          val = m.oiled;
          break;
        case 'electricity':
          val = m.charge;
          break;
        case 'acid':
        case 'poison':
          val = m.poison;
          break;
        case 'kinetic':
          val = 0.5 * m.mass * (m.vel[0] ** 2 + m.vel[1] ** 2 + m.vel[2] ** 2);
          break;
        case 'cohesion':
          val = Math.max(0, m.maxHp - m.hp);
          break;
        case 'damage':
          val = m.hp;
          break;
        case 'mana':
          val = m.barrierHp;
          break;
        default:
          val = m.imbued === wm ? m.imbuePower : 0;
          break;
      }
      if (val > 0) {
        concentration += val;
        if (hitEntityId === undefined) {
          hitEntityId = String(m.id);
          hitPos = posOf(m);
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
    if (!(amount > 0) || !Number.isFinite(amount) || !VOXEL_NATIVE_MEASURES.has(measure)) {
      return { absorbed: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }

    const r = Math.max(0.6, locusEffectiveRadius(locus, 1.4));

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
          if (res.mobHits[0]) {
            hitEntityId = String(res.mobHits[0].id);
            hitPos = posOf(res.mobHits[0]);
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

    if (measure === 'blood') {
      // Coat mobs inside locus (wetting & quenching fire); honestly absorb 0 if no mobs or saturated.
      const mobs = mobsInLocus(locus);
      if (mobs.length === 0) {
        return { absorbed: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]], reactions: 0 };
      }
      const shares = distribute(amount, mobs.map((t) => t.w));
      let absorbed = 0;
      let hitEntityId: string | undefined;
      let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];
      mobs.forEach(({ m }, idx) => {
        const s = shares[idx]!;
        let used = 0;
        if (m.burn > 0) {
          const q = Math.min(m.burn, s * 2);
          m.burn -= q;
          used += q / 2;
        }
        const rem = Math.max(0, s - used);
        if (rem > 0) {
          const addW = Math.min(Math.max(0, 100 - m.wet), rem * 1.4);
          m.wet += addW;
          used += addW / 1.4;
        }
        if (used > 0) {
          absorbed += Math.min(s, used);
          if (hitEntityId === undefined) {
            hitEntityId = String(m.id);
            hitPos = posOf(m);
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
    const targetMobId =
      isPoint && !BLOCK_PLACING_MEASURES.has(measure) ? parseId(locus.entityId) : undefined;
    const worldMeasure = toWorldMeasure(measure);
    const res = world.applyMeasure(worldMeasure, amount, locus.pos, r, {
      locus,
      dir: locus.forward,
      ...(targetMobId !== undefined ? { targetMobId } : {}),
    });
    const firstMob = res.mobHits[0];
    return {
      absorbed: clamp(res.absorbed, 0, amount),
      hitPos: firstMob ? posOf(firstMob) : [locus.pos[0], locus.pos[1], locus.pos[2]],
      ...(firstMob ? { hitEntityId: String(firstMob.id) } : {}),
      reactions: res.reactions.length,
    };
  };

  const applyTransmute: SpatialWorldDriver['applyTransmute'] = (locus, targetMeasure, amount) => {
    const code = blockCodeFromName(targetMeasure);
    if (code === null || code === AIR || !(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, converted: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const targets = blocksInLocus(locus, (c) => c !== AIR && c !== code);
    if (targets.length === 0) {
      return { absorbed: 0, converted: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const n = Math.min(targets.length, Math.floor(amount / PLACE_BLOCK_COST));
    for (let k = 0; k < n; k++) {
      const b = targets[k]!;
      world.setCell(b.x, b.y, b.z, code);
    }
    return {
      absorbed: clamp(n * PLACE_BLOCK_COST, 0, amount),
      converted: n,
      hitPos: n > 0 && targets[0] ? [targets[0].x + 0.5, targets[0].y + 0.5, targets[0].z + 0.5] : [locus.pos[0], locus.pos[1], locus.pos[2]],
    };
  };

  const applyExcavate: SpatialWorldDriver['applyExcavate'] = (locus, _measure, amount, hardness) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, carved: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const effFactor = clamp(hardness / 2, 0.25, 3.0);
    const inter = world.interceptBarriers(locus.pos, amount * effFactor, 'damage');
    let rawAbsorbed = inter.intercepted;
    const rem = inter.remaining;
    let carved = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    if (rem > 0) {
      const blocks = blocksInLocus(locus, (c) => HARDNESS[c] !== undefined);
      let budgetRem = rem;
      for (const b of blocks) {
        if (budgetRem <= 1e-6) break;
        const prev = world.cells[b.i]!;
        const usedJ = world.breakBlock(b.i, budgetRem * BREAK_J_PER_UNIT);
        if (usedJ > 0) {
          const spent = usedJ / BREAK_J_PER_UNIT;
          budgetRem -= spent;
          rawAbsorbed += spent;
          if (carved === 0) hitPos = [b.x + 0.5, b.y + 0.5, b.z + 0.5];
        }
        if (prev !== AIR && world.cells[b.i] === AIR) carved++;
      }
    }

    return { absorbed: clamp(rawAbsorbed / effFactor, 0, amount), carved, hitPos };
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
      if (rem < 5) break;
      if (pointInSpatialLocus(f.center, locus, 3, f.radius).inside) {
        world.removeField(id);
        fieldKinds.delete(id);
        const spent = Math.min(rem, 15);
        rem -= spent;
        rawAbsorbed += spent;
        dispelled++;
        hitPos = [f.center[0], f.center[1], f.center[2]];
      }
    }
    for (const [id, bar] of [...world.barriers.entries()]) {
      if (rem < 5) break;
      if (pointInSpatialLocus(bar.center, locus, 3, bar.radius).inside) {
        world.removeBarrier(id);
        const spent = Math.min(rem, 15);
        rem -= spent;
        rawAbsorbed += spent;
        dispelled++;
        hitPos = [bar.center[0], bar.center[1], bar.center[2]];
      }
    }
    for (const [id, t] of [...world.tethers.entries()]) {
      if (rem < 5) break;
      const a = world.mobById(t.aId);
      if (a && pointInSpatialLocus(a.pos, locus, 3, 0.5).inside) {
        world.removeTether(id);
        tetherMeta.delete(id);
        const spent = Math.min(rem, 12);
        rem -= spent;
        rawAbsorbed += spent;
        dispelled++;
        hitPos = posOf(a);
      }
    }
    for (const { m } of mobsInLocus(locus)) {
      if (rem <= 0) break;
      const dirt = m.burn + m.frost + m.oiled + m.charge + m.poison + m.imbuePower;
      if (dirt <= 0) continue;
      const ratio = clamp((rem * 3) / dirt, 0, 1);
      m.burn *= 1 - ratio;
      m.frost *= 1 - ratio;
      m.oiled *= 1 - ratio;
      m.charge *= 1 - ratio;
      m.poison *= 1 - ratio;
      m.imbuePower *= 1 - ratio;
      if (m.imbuePower < 1) m.imbued = null;
      const spent = Math.min(rem, (dirt * ratio) / 3);
      rem -= spent;
      rawAbsorbed += spent;
      dispelled++;
      hitPos = posOf(m);
    }

    return { absorbed: clamp(rawAbsorbed / boost, 0, amount), dispelled, hitPos };
  };

  const applyImbue: SpatialWorldDriver['applyImbue'] = (locus, reagent, amount, _duration) => {
    if (!(amount > 0) || !VOXEL_NATIVE_MEASURES.has(reagent)) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const mobs = mobsInLocus(locus);
    if (mobs.length === 0) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const wm = toWorldMeasure(reagent);
    const share = amount / mobs.length;
    let absorbed = 0;
    let count = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    for (const { m } of mobs) {
      const base = m.imbued === wm ? m.imbuePower : 0;
      const room = Math.max(0, 100 - base);
      const gain = Math.min(room, share * 2);
      if (gain > 0) {
        m.imbued = wm;
        m.imbuePower = clamp(base + gain, 0, 100);
        absorbed += gain / 2;
        count++;
        if (hitEntityId === undefined) {
          hitEntityId = String(m.id);
          hitPos = posOf(m);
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
      return { absorbed: 0, reactions: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const bScale = clamp(boost / 2, 0.5, 2.5);
    let rem = amount * bScale;
    let rawAbsorbed = 0;
    let reactions = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    const reactiveBlocks = blocksInLocus(
      locus,
      (c) => c === GUNPOWDER || c === OIL || c === ICE || c === LAVA || c === ACID,
    );
    for (const b of reactiveBlocks) {
      if (rem < 5) break;
      const res = world.catalyze([b.x + 0.5, b.y + 0.5, b.z + 0.5], 0.6, rem);
      if (res.absorbed > 0) {
        rawAbsorbed += res.absorbed;
        rem -= res.absorbed;
        reactions += res.reactions.length;
        hitPos = [b.x + 0.5, b.y + 0.5, b.z + 0.5];
      }
    }

    return { absorbed: clamp(rawAbsorbed / bScale, 0, amount), reactions, hitPos };
  };

  const applyDistill: SpatialWorldDriver['applyDistill'] = (locus, measure, amount, purity) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, refined: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const pScale = clamp(purity, 0.25, 5.0);
    let rem = amount;
    let absorbed = 0;
    let refined = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    const code = blockCodeFromName(measure);
    if (code === WATER || code === OIL || code === ACID || code === SLIME) {
      const matching = blocksInLocus(locus, (c) => c === code);
      for (const b of matching) {
        if (rem < 4) break;
        if (code === ACID && world.damage[b.i]! > 0) {
          const restore = Math.min(world.damage[b.i]!, rem * 80 * pScale);
          world.damage[b.i] = world.damage[b.i]! - restore;
          const spent = Math.min(rem, restore / (80 * pScale));
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = [b.x + 0.5, b.y + 0.5, b.z + 0.5];
        }
        for (const [dx, dy, dz] of NEIGHBORS_6) {
          if (rem < PLACE_BLOCK_COST) break;
          const nx = b.x + dx;
          const ny = b.y + dy;
          const nz = b.z + dz;
          if (!world.inside(nx, ny, nz)) continue;
          const nc = world.cells[world.idx(nx, ny, nz)]!;
          if ((nc === WATER || nc === DIRT) && nc !== code) {
            world.setCell(nx, ny, nz, code);
            rem -= PLACE_BLOCK_COST;
            absorbed += PLACE_BLOCK_COST;
            refined++;
            hitPos = [nx + 0.5, ny + 0.5, nz + 0.5];
          }
        }
      }
    }

    // Also concentrate matching coatings on mobs inside locus.
    if (rem > 0.5) {
      for (const { m } of mobsInLocus(locus)) {
        if (rem <= 0.5) break;
        const field =
          measure === 'water' || measure === 'blood'
            ? 'wet'
            : measure === 'oil'
              ? 'oiled'
              : measure === 'acid' || measure === 'poison'
                ? 'poison'
                : null;
        if (!field) continue;
        const cur = m[field];
        if (cur <= 1 || cur >= 99.5) continue;
        const gain = Math.min(100 - cur, rem * pScale);
        if (gain > 0.1) {
          m[field] = cur + gain;
          const spent = Math.min(rem, gain / pScale);
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = posOf(m);
        }
      }
    }

    return { absorbed: clamp(absorbed, 0, amount), refined, hitPos };
  };

  const applyAlloy: SpatialWorldDriver['applyAlloy'] = (locus, measure, amount, temper) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, hardened: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const costPerAlloy = 16;
    const candidates = blocksInLocus(
      locus,
      (c) => c === STONE || c === DIRT || c === WOOD || c === OIL || c === ICE || c === METAL,
    );
    if (candidates.length === 0) {
      return { absorbed: 0, hardened: 0, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }

    let rem = amount;
    let absorbed = 0;
    let hardened = 0;
    let hitPos: Vec3 = [candidates[0]!.x + 0.5, candidates[0]!.y + 0.5, candidates[0]!.z + 0.5];

    for (const b of candidates) {
      if (rem < 4) break;
      const c = world.cells[b.i]!;
      // First repair any existing structural damage on solid blocks.
      if (world.damage[b.i]! > 0 && HARDNESS[c] !== undefined) {
        const mendJ = Math.min(world.damage[b.i]!, rem * BREAK_J_PER_UNIT * clamp(temper, 0.5, 4));
        world.damage[b.i] = world.damage[b.i]! - mendJ;
        const spent = Math.min(rem, mendJ / (BREAK_J_PER_UNIT * clamp(temper, 0.5, 4)));
        rem -= spent;
        absorbed += spent;
        hardened++;
        hitPos = [b.x + 0.5, b.y + 0.5, b.z + 0.5];
        continue;
      }
      if (rem < costPerAlloy) continue;
      if (c === STONE && (measure === 'metal' || measure === 'lava')) {
        world.setCell(b.x, b.y, b.z, METAL);
        rem -= costPerAlloy;
        absorbed += costPerAlloy;
        hardened++;
        hitPos = [b.x + 0.5, b.y + 0.5, b.z + 0.5];
      } else if (c === DIRT || c === WOOD || c === OIL) {
        const res = world.alloyVoxels([b.x + 0.5, b.y + 0.5, b.z + 0.5], 0.6, rem);
        if (res.absorbed > 0) {
          rem -= res.absorbed;
          absorbed += res.absorbed;
          hardened += res.alloyedCount;
          hitPos = [b.x + 0.5, b.y + 0.5, b.z + 0.5];
        }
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
      (entityId !== undefined ? liveMobById(entityId) : undefined) ??
      world
        .alive()
        .filter((m) => !m.cloaked && dist(m.pos, origin) <= 2.5)
        .sort((a, b) => dist(a.pos, origin) - dist(b.pos, origin))[0];

    if (!subject) {
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], origin[2]] };
    }
    const curPos = posOf(subject);
    const d = dist(curPos, targetPos);
    if (d > maxRange + 1e-6 || d < 1e-4) {
      return { absorbed: 0, moved: false, newPos: curPos };
    }
    const res = world.teleportMob(subject.id, targetPos);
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
    const a = (sourceEntityId !== undefined ? liveMobById(sourceEntityId) : undefined) ?? alive[0];
    if (!a) {
      return { absorbed: 0, swapped: false, posA: [0, 0, 0], posB: [0, 0, 0] };
    }
    const b =
      (targetEntityId !== undefined ? liveMobById(targetEntityId) : undefined) ??
      alive
        .filter((x) => x.id !== a.id && dist(x.pos, a.pos) <= maxRange)
        .sort((x, y) => dist(x.pos, a.pos) - dist(y.pos, a.pos))[0];

    if (!b || a.id === b.id) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: b ? posOf(b) : posOf(a) };
    }
    const d = dist(a.pos, b.pos);
    if (d > maxRange + 1e-6) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: posOf(b) };
    }
    const res = world.swapMobs(a.id, b.id);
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
    const targets = mobsInLocus(locus).filter(({ m }) => !m.anchored);
    if (targets.length === 0) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], locus.pos[2]] };
    }
    const dir = norm(locus.forward, [1, 0, 0]);
    const shares = distribute(amount, targets.map((t) => t.w));
    let absorbed = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], locus.pos[2]];

    targets.forEach(({ m }, idx) => {
      const s = shares[idx]!;
      const along = dot(m.vel, dir);
      const energy = s * impulseScale * 8;
      const q = along * Math.abs(along) + (2 * energy) / Math.max(1, m.mass);
      const targetAlong = clamp(Math.sign(q) * Math.sqrt(Math.abs(q)), -35, 35);
      const dv = targetAlong - along;
      if (Math.abs(dv) > 1e-6) {
        m.vel[0] += dir[0] * dv;
        m.vel[1] += dir[1] * dv;
        m.vel[2] += dir[2] * dv;
        const dE = Math.abs(0.5 * m.mass * (targetAlong * targetAlong - along * along));
        absorbed += Math.min(s, dE / Math.max(1, impulseScale * 8));
        if (hitEntityId === undefined) {
          hitEntityId = String(m.id);
          hitPos = posOf(m);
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
    const owner = liveMobById(locus.entityId);
    world.setBarrier(channelId, {
      center: owner ? posOf(owner) : locus.pos,
      radius: Math.max(0.5, locusEffectiveRadius(locus, 1.4)),
      hp: Math.max(1, strength),
      measure: toWorldMeasure(measure),
      ...(owner ? { ownerId: owner.id } : {}),
    });
  };

  const updateBarrier: SpatialWorldDriver['updateBarrier'] = (channelId, locus, strength) => {
    const bar = world.barriers.get(channelId);
    if (!bar || !bar.alive) return; // Never resurrect a shattered barrier.
    if (bar.ownerId === undefined) {
      bar.center = [locus.pos[0], locus.pos[1], locus.pos[2]];
      bar.radius = Math.max(0.5, locusEffectiveRadius(locus, bar.radius));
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
    world.setField(channelId, {
      kind,
      center: locus.pos,
      radius: Math.max(0.5, locusEffectiveRadius(locus, 2.5)),
      strength: calibrateFieldStrength(kind, value, world.g),
      forward: locus.forward,
      axis: locus.normal,
      locus,
    });
  };

  const updateField: SpatialWorldDriver['updateField'] = (channelId, locus, value) => {
    const kind = fieldKinds.get(channelId);
    const existing = world.fields.get(channelId);
    if (!kind || !existing) return;
    existing.center = [locus.pos[0], locus.pos[1], locus.pos[2]];
    existing.radius = Math.max(0.5, locusEffectiveRadius(locus, existing.radius));
    existing.strength = calibrateFieldStrength(kind, value, world.g);
    existing.forward = [locus.forward[0], locus.forward[1], locus.forward[2]];
    existing.axis = [locus.normal[0], locus.normal[1], locus.normal[2]];
    existing.locus = locus;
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
    const a =
      liveMobById(fromEntityId) ??
      world
        .alive()
        .filter((m) => dist(m.pos, fromPos) <= 2.2)
        .sort((x, y) => dist(x.pos, fromPos) - dist(y.pos, fromPos))[0];
    if (!a) return;
    const b =
      liveMobById(toEntityId) ??
      world
        .alive()
        .filter((m) => m.id !== a.id && dist(m.pos, toPos) <= 2.2)
        .sort((x, y) => dist(x.pos, toPos) - dist(y.pos, toPos))[0];

    const posB: Vec3 = b ? posOf(b) : toPos;
    const restLen = clamp(dist(a.pos, posB) * 0.85, 0.25, Math.max(0.5, maxLength));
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
  };

  const removeTether = (channelId: number): void => {
    tetherMeta.delete(channelId);
    world.removeTether(channelId);
  };

  const isTetherSnapped = (channelId: number): boolean => {
    const meta = tetherMeta.get(channelId);
    if (!meta || !world.tethers.has(channelId)) return true;
    const a = world.mobById(meta.aId);
    if (!a) return true;
    const b = meta.bId !== undefined ? world.mobById(meta.bId) : undefined;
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
    name: 'voxel3d',
    dims: 3,
    gravity: [0, 0, -world.g],
    up: UP,
    defaultNormal: DEFAULT_NORMAL,
    nativeMeasures: VOXEL_NATIVE_MEASURES,
    nativeConcepts: VOXEL_NATIVE_CONCEPTS,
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
