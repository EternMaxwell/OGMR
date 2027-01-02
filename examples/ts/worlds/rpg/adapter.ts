/**
 * OGMR v1.0.0 Spatial World Driver for the Top-Down 2D Tactical Alchemy Arena (`worlds/rpg/adapter.ts`).
 *
 * Bridges all `SpatialWorldDriver` operations onto `RpgWorld` with:
 * - Honest absorption accounting (`0 <= absorbed <= amount`, zero fake absorption).
 * - Full shape awareness (`point`, `polygon`, `cone`, `wall`, `ring`) via `kits/physical-shapes.ts`.
 * - Authentic ground surfaces, multi-material walls, entity barriers, persistent force/status
 *   fields, Hooke's-law tethers, elemental reactions, and alchemical distillation/alloying.
 */
import { locusEffectiveRadius, type SpatialLocusData } from '../../kits/locus.ts';
import {
  pointInSpatialLocus,
  samplePointsInSpatialLocus,
  spatialLocusBounds,
} from '../../kits/physical-shapes.ts';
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
  TILE,
  type RpgEntity,
  type RpgWorld,
  type SurfaceKind,
  type WallMaterial,
} from './world.ts';

const RPG_NATIVE_MEASURES: ReadonlySet<string> = new Set<string>(ALCHEMY_MEASURES);
const RPG_NATIVE_CONCEPTS: ReadonlySet<string> = new Set<string>(ALCHEMY_CONCEPTS);

const UP: Vec3 = [0, 1, 0];
const DEFAULT_NORMAL: Vec3 = [0, 0, 1];
const GRAVITY: Vec3 = [0, 0, 0];

const SURFACE_MEASURES = new Set<string>([
  'water',
  'oil',
  'acid',
  'poison',
  'lava',
  'slime',
  'gunpowder',
  'blood',
]);

const WALL_MEASURES = new Set<string>(['stone', 'wood', 'metal', 'ice']);

const WALL_BASE_HP: Record<WallMaterial, number> = {
  stone: 220,
  wood: 110,
  metal: 320,
  ice: 90,
};

interface TetherMeta {
  fromEntityId?: number;
  toEntityId?: number;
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

function calibrateFieldStrength(kind: SpatialFieldKind, value: number): number {
  const v = Number.isFinite(value) ? value : 1;
  switch (kind) {
    case 'attract':
    case 'repel':
    case 'vortex':
      return clamp(v / 10, 0.05, 25);
    case 'levitate':
      return clamp(v / 9.81, 0.05, 12);
    case 'accelerate':
      return clamp((v - 1) / 0.55, 0.1, 8);
    case 'damp': {
      const f = clamp(v, 0.05, 0.98);
      return clamp((1 / f - 1) / 0.85, 0.1, 20);
    }
    case 'weaken':
      return clamp((v - 1) / 0.55, 0.1, 8);
    case 'anchor':
      return clamp(v / 20, 0.5, 4);
    case 'cloak':
      return clamp(1.2 - clamp(v, 0.05, 1), 0.5, 1.5);
  }
}

export function createRpgDriver(world: RpgWorld): SpatialWorldDriver {
  const fieldKinds = new Map<number, SpatialFieldKind>();
  const barrierBaseMaxHp = new Map<number, number>();
  const tetherMeta = new Map<number, TetherMeta>();

  const posOf = (e: RpgEntity): Vec3 => [e.x * TILE, e.y * TILE, 0];

  const toSnapshot = (e: RpgEntity): SpatialEntitySnapshot => ({
    id: String(e.id),
    pos: posOf(e),
    vel: [(e.vx + e.walkX) * TILE, (e.vy + e.walkY) * TILE, 0],
    radius: e.radius * TILE,
    hp: e.hp,
    maxHp: e.maxHp,
    team: e.team,
    cloaked: e.cloaked >= 0.5,
    anchored: e.anchored >= 0.5,
  });

  const parseEntityId = (id: string | undefined): number | undefined => {
    if (id === undefined) return undefined;
    const n = Number(id);
    return Number.isInteger(n) && n > 0 ? n : undefined;
  };

  const liveEntityById = (id: string | undefined): RpgEntity | undefined => {
    const n = parseEntityId(id);
    if (n === undefined) return undefined;
    const e = world.getEntity(n);
    return e && e.hp > 0 ? e : undefined;
  };

  const entitiesInLocus = (locus: SpatialLocusData, excludeConeSource = false): Array<{ e: RpgEntity; w: number }> => {
    const isPoint = !locus.shape || locus.shape.kind === 'point';
    const isCone = locus.shape?.kind === 'cone';
    const srcNum = parseEntityId(locus.sourceId);
    const coneExclId =
      excludeConeSource && isCone
        ? srcNum ??
          (world.caster &&
          Math.hypot(world.caster.x * TILE - locus.pos[0], world.caster.y * TILE - locus.pos[1]) <= 1.25
            ? world.caster.id
            : undefined)
        : undefined;
    const out: Array<{ e: RpgEntity; w: number }> = [];

    if (isPoint && locus.entityId !== undefined) {
      const exact = liveEntityById(locus.entityId);
      if (exact) {
        const d = Math.hypot(exact.x * TILE - locus.pos[0], exact.y * TILE - locus.pos[1]);
        if (d <= Math.max(1.5, exact.radius * TILE + 0.8)) {
          return [{ e: exact, w: 1 }];
        }
      }
    }

    for (const e of world.alive()) {
      if (coneExclId !== undefined && e.id === coneExclId) {
        continue;
      }
      const p = posOf(e);
      if (excludeConeSource && locus.shape?.kind === 'ring') {
        const ringSrcId = srcNum ?? world.caster?.id;
        if (
          ringSrcId !== undefined &&
          e.id === ringSrcId &&
          Math.hypot(p[0] - locus.pos[0], p[1] - locus.pos[1]) < locus.shape.innerRadius
        ) {
          continue;
        }
      }
      const pad = isPoint ? Math.max(0.95, e.radius * TILE + 0.55) : e.radius * TILE;
      const c = pointInSpatialLocus(p, locus, 2, pad);
      if (c.inside) {
        out.push({ e, w: Math.max(c.falloff, 0.1) });
      }
    }
    return out;
  };

  const tilesInLocus = (locus: SpatialLocusData): Array<{ tx: number; ty: number; d: number }> => {
    const seen = new Set<string>();
    const out: Array<{ tx: number; ty: number; d: number }> = [];
    const bounds = spatialLocusBounds(locus, 2);
    const x0 = Math.max(0, Math.floor(bounds.min[0] / TILE));
    const x1 = Math.min(world.w - 1, Math.floor(bounds.max[0] / TILE));
    const y0 = Math.max(0, Math.floor(bounds.min[1] / TILE));
    const y1 = Math.min(world.h - 1, Math.floor(bounds.max[1] / TILE));

    for (let ty = y0; ty <= y1; ty++) {
      for (let tx = x0; tx <= x1; tx++) {
        const pt: Vec3 = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
        const c = pointInSpatialLocus(pt, locus, 2, TILE * 0.45);
        if (c.inside) {
          const k = `${tx},${ty}`;
          if (!seen.has(k)) {
            seen.add(k);
            out.push({ tx, ty, d: c.dist });
          }
        }
      }
    }

    if (out.length === 0) {
      for (const sp of samplePointsInSpatialLocus(locus, TILE * 0.5, 2, 128)) {
        const tx = Math.floor(sp[0] / TILE);
        const ty = Math.floor(sp[1] / TILE);
        if (!world.insideTile(tx, ty)) continue;
        const k = `${tx},${ty}`;
        if (!seen.has(k)) {
          seen.add(k);
          out.push({ tx, ty, d: Math.hypot((tx + 0.5) * TILE - locus.pos[0], (ty + 0.5) * TILE - locus.pos[1]) });
        }
      }
    }

    out.sort((a, b) => a.d - b.d);
    return out;
  };

  const getEntities = (): SpatialEntitySnapshot[] => world.alive().map(toSnapshot);

  const getEntity = (id: string): SpatialEntitySnapshot | null => {
    const e = liveEntityById(id);
    return e ? toSnapshot(e) : null;
  };

  const getCasterEntity = (): SpatialEntitySnapshot | null => {
    const c = world.caster;
    return c && c.hp > 0 ? toSnapshot(c) : null;
  };

  const getBounds = (): { min: Vec3; max: Vec3 } => ({
    min: [0, 0, 0],
    max: [world.w * TILE, world.h * TILE, 0],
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
    const ignoreNum = parseEntityId(ignoreEntityId);
    const hit = world.raycast(origin[0] / TILE, origin[1] / TILE, d2[0], d2[1], range / TILE, ignoreNum);
    if (!hit) {
      return {
        hit: false,
        pos: [origin[0] + d2[0] * range, origin[1] + d2[1] * range, 0],
        normal: scale(d2, -1),
        dist: range,
      };
    }
    let surfaceTag: string | undefined;
    if (hit.kind === 'wall' && hit.tile) {
      const w = world.walls.get(`${hit.tile[0]},${hit.tile[1]}`);
      surfaceTag = w ? w.mat : 'wall';
    } else if (hit.kind === 'barrier') {
      surfaceTag = 'barrier';
    }
    return {
      hit: true,
      pos: [hit.x * TILE, hit.y * TILE, 0],
      normal: norm([hit.nx, hit.ny, 0], scale(d2, -1)),
      dist: hit.dist * TILE,
      ...(hit.entityId !== undefined ? { entityId: String(hit.entityId) } : {}),
      ...(surfaceTag !== undefined ? { surfaceTag } : {}),
    };
  };

  const projectToSurface = (pos: Vec3, _maxDrop: number): { pos: Vec3; normal: Vec3; tag?: string } => {
    const cx = clamp(pos[0] / TILE, 0.5, world.w - 0.5);
    const cy = clamp(pos[1] / TILE, 0.5, world.h - 0.5);
    const tx = Math.floor(cx);
    const ty = Math.floor(cy);
    const wall = world.walls.get(`${tx},${ty}`);
    const surf = world.getSurface(cx, cy);
    const tag = wall && wall.hp > 0 ? wall.mat : surf ? surf.kind : 'floor';
    return { pos: [cx * TILE, cy * TILE, 0], normal: DEFAULT_NORMAL, tag };
  };

  const querySubstance = (
    locus: SpatialLocusData,
    measure: string,
  ): { concentration: number; hitPos: Vec3; entityId?: string } => {
    const srcNum = parseEntityId(locus.sourceId);
    const r = Math.max(0.5, locusEffectiveRadius(locus, 1.2) / TILE);
    if (isCircularLocus(locus)) {
      const detail = world.querySubstanceDetail(
        locus.pos[0] / TILE,
        locus.pos[1] / TILE,
        r,
        measure,
        srcNum,
      );
      return {
        concentration: detail.concentration,
        hitPos: detail.hitPos
          ? [detail.hitPos[0] * TILE, detail.hitPos[1] * TILE, 0]
          : [locus.pos[0], locus.pos[1], 0],
        ...(detail.entityId !== undefined ? { entityId: String(detail.entityId) } : {}),
      };
    }

    const m = measure === 'electricity' ? 'electric' : measure;
    let concentration = 0;
    let bestTilePos: Vec3 | undefined;
    let bestTileVal = 0;
    let bestTileDist = Infinity;

    for (const { tx, ty, d } of tilesInLocus(locus)) {
      const k = `${tx},${ty}`;
      let tileVal = 0;
      const surf = world.surfaces.get(k);
      if (surf) {
        if (surf.kind === m) tileVal += surf.amount;
        else if (m === 'heat' && (surf.kind === 'fire' || surf.kind === 'lava')) tileVal += surf.amount;
        else if (m === 'frost' && surf.kind === 'ice') tileVal += surf.amount;
      }
      const wall = world.walls.get(k);
      if (wall && wall.hp > 0) {
        if (wall.mat === m) tileVal += wall.hp;
        else if (m === 'frost' && wall.mat === 'ice') tileVal += wall.hp;
        else if (m === 'electric' && wall.mat === 'metal') tileVal += wall.hp * 0.25;
      }
      if (tileVal > 0) {
        concentration += tileVal;
        if (tileVal > bestTileVal || (Math.abs(tileVal - bestTileVal) <= 1e-6 && d < bestTileDist)) {
          bestTileVal = tileVal;
          bestTileDist = d;
          bestTilePos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
        }
      }
    }

    let bestEntity: RpgEntity | undefined;
    let bestEntityVal = 0;
    let fallbackSource: RpgEntity | undefined;
    let fallbackSourceVal = 0;

    for (const { e } of entitiesInLocus(locus)) {
      let val = 0;
      switch (m) {
        case 'water': val = e.wet; break;
        case 'oil': val = e.oiled; break;
        case 'heat': val = e.burning; break;
        case 'frost':
        case 'ice': val = e.frozen; break;
        case 'electric': val = e.charged; break;
        case 'poison': val = e.poisoned; break;
        case 'acid': val = e.corroded; break;
        case 'slime': val = e.slimed; break;
        case 'blood': val = e.bleeding; break;
        case 'gunpowder': val = e.gunpowdered; break;
        case 'kinetic': val = Math.hypot(e.vx + e.walkX, e.vy + e.walkY) * 10; break;
        case 'cohesion': val = e.maxHp - e.hp; break;
        case 'damage': val = e.hp; break;
        case 'mana':
          for (const b of e.barriers.values()) val += b.hp;
          break;
        default: break;
      }
      if (e.imbued && e.imbued.remaining > 0 && e.imbued.reagent === m) {
        val = Math.max(val, e.imbued.strength * 0.5);
      }
      if (val > 0) {
        concentration += val;
        if (srcNum !== undefined && e.id === srcNum) {
          if (val > fallbackSourceVal) {
            fallbackSourceVal = val;
            fallbackSource = e;
          }
        } else if (val > bestEntityVal) {
          bestEntityVal = val;
          bestEntity = e;
        }
      }
    }

    const picked = bestEntity ?? (bestTilePos === undefined ? fallbackSource : undefined);
    if (picked) {
      return {
        concentration,
        hitPos: posOf(picked),
        entityId: String(picked.id),
      };
    }
    if (bestTilePos) {
      return {
        concentration,
        hitPos: bestTilePos,
      };
    }
    return {
      concentration,
      hitPos: [locus.pos[0], locus.pos[1], 0],
    };
  };

  const applyManifest: SpatialWorldDriver['applyManifest'] = (
    locus,
    measure,
    amount,
    _isStream,
    _dt,
  ) => {
    if (!(amount > 0) || !Number.isFinite(amount) || !RPG_NATIVE_MEASURES.has(measure)) {
      return { absorbed: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    const dirX = locus.forward[0];
    const dirY = locus.forward[1];
    const srcNum = parseEntityId(locus.sourceId);
    const srcEnt = srcNum !== undefined ? world.getEntity(srcNum) : world.caster;
    const sourceTeam = srcEnt?.team;

    if (isCircularLocus(locus)) {
      const isPoint = !locus.shape || locus.shape.kind === 'point';
      let cx = locus.pos[0] / TILE;
      let cy = locus.pos[1] / TILE;
      const r = isPoint
        ? WALL_MEASURES.has(measure)
          ? 1.15
          : 0.9
        : Math.max(0.4, locusEffectiveRadius(locus, 1.2) / TILE);
      if (isPoint && locus.entityId !== undefined) {
        const exact = liveEntityById(locus.entityId);
        if (exact && Math.hypot(exact.x - cx, exact.y - cy) <= 1.5) {
          cx = exact.x;
          cy = exact.y;
        }
      }
      const res = world.applyMeasureAt(cx, cy, measure, amount, {
        radius: r,
        dirX,
        dirY,
        ...(srcNum !== undefined ? { sourceEntityId: srcNum } : {}),
        ...(sourceTeam !== undefined ? { sourceTeam } : {}),
      });
      const firstId = res.hitEntities[0];
      const hitE = firstId !== undefined ? world.getEntity(firstId) : undefined;
      return {
        absorbed: clamp(res.absorbed, 0, amount),
        hitPos: hitE ? posOf(hitE) : [cx * TILE, cy * TILE, 0],
        ...(firstId !== undefined ? { hitEntityId: String(firstId) } : {}),
        reactions: res.reactions,
      };
    }

    // Non-disk geometric shape (`polygon` N-gon, `cone`, `wall`, `ring`): strictly shape-accurate.
    const friendly = measure === 'cohesion' || measure === 'radiance' || measure === 'mana';
    const isHostileCone = locus.shape?.kind === 'cone' && !friendly;
    const coneExclId = isHostileCone
      ? srcNum ??
        (world.caster &&
        Math.hypot(world.caster.x * TILE - locus.pos[0], world.caster.y * TILE - locus.pos[1]) <= 1.25
          ? world.caster.id
          : undefined)
      : undefined;
    const coneExclEnt = coneExclId !== undefined ? world.getEntity(coneExclId) : undefined;
    const casterTileX = coneExclEnt ? Math.floor(coneExclEnt.x) : -1;
    const casterTileY = coneExclEnt ? Math.floor(coneExclEnt.y) : -1;

    const rawInsideEntities = entitiesInLocus(locus, !friendly);
    const insideEntities =
      measure === 'cohesion' && sourceTeam !== undefined
        ? rawInsideEntities.filter(({ e }) =>
            sourceTeam === 'enemy' ? e.team === 'enemy' : e.team === 'player' || e.team === 'ally',
          )
        : rawInsideEntities;
    const rawInsideTiles = tilesInLocus(locus);
    const insideTiles =
      isHostileCone && coneExclEnt
        ? rawInsideTiles.filter(({ tx, ty }) => {
            if (tx === casterTileX && ty === casterTileY) return false;
            return Math.hypot(tx + 0.5 - coneExclEnt.x, ty + 0.5 - coneExclEnt.y) > coneExclEnt.radius + 0.4;
          })
        : rawInsideTiles;
    let absorbed = 0;
    let reactions = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    const commonMeasureOpts = {
      dirX,
      dirY,
      ...(srcNum !== undefined ? { sourceEntityId: srcNum } : {}),
      ...(sourceTeam !== undefined ? { sourceTeam } : {}),
      ...(coneExclId !== undefined ? { ignoreEntityId: coneExclId } : {}),
      ...(isHostileCone ? { locus } : {}),
    };

    // Wall construction shapes build walls tile-by-tile strictly inside the shape first.
    if (WALL_MEASURES.has(measure)) {
      const mat = measure as WallMaterial;
      const costPerWall = WALL_BASE_HP[mat] * 0.22;
      const occupied = new Set(world.alive().map((e) => `${Math.floor(e.x)},${Math.floor(e.y)}`));
      const minWallCost = 4;
      let rem = amount;
      for (const { tx, ty } of insideTiles) {
        if (rem < minWallCost) break;
        const k = `${tx},${ty}`;
        if (occupied.has(k) || world.isWall(tx + 0.5, ty + 0.5)) continue;
        const spent = Math.min(rem, costPerWall);
        const frac = clamp(spent / costPerWall, 0.12, 1);
        world.buildWall(tx, ty, mat, WALL_BASE_HP[mat] * frac);
        absorbed += spent;
        rem -= spent;
        hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
      }
      if (rem > 0 && insideEntities.length > 0) {
        const shares = distribute(rem, insideEntities.map((t) => t.w));
        insideEntities.forEach(({ e }, idx) => {
          const r = world.applyMeasureAt(e.x, e.y, measure, shares[idx]!, {
            radius: 0.35,
            ...commonMeasureOpts,
          });
          absorbed += r.absorbed;
          reactions += r.reactions;
          if (r.absorbed > 0 && hitEntityId === undefined) {
            hitEntityId = String(e.id);
            hitPos = posOf(e);
          }
        });
      }
      return {
        absorbed: clamp(absorbed, 0, amount),
        hitPos,
        ...(hitEntityId !== undefined ? { hitEntityId } : {}),
        reactions,
      };
    }

    // Entities inside the shape receive weighted shares first.
    if (insideEntities.length > 0) {
      const entityBudget = SURFACE_MEASURES.has(measure) ? amount * 0.55 : amount;
      const shares = distribute(entityBudget, insideEntities.map((t) => t.w));
      insideEntities.forEach(({ e }, idx) => {
        const share = shares[idx]!;
        if (!(share > 0)) return;
        const r = world.applyMeasureAt(e.x, e.y, measure, share, {
          radius: Math.max(0.35, e.radius + 0.05),
          ...commonMeasureOpts,
        });
        absorbed += r.absorbed;
        reactions += r.reactions;
        if (r.absorbed > 0 && hitEntityId === undefined) {
          hitEntityId = String(e.id);
          hitPos = posOf(e);
        }
      });
    }

    // Remaining budget acts on inside tiles (surfaces, walls, barriers).
    let rem = Math.max(0, amount - absorbed);
    if (rem > 1e-4 && insideTiles.length > 0) {
      if (SURFACE_MEASURES.has(measure)) {
        const sk = measure as SurfaceKind;
        if (sk === 'acid' || sk === 'lava') {
          for (const bar of [...world.barriers.values()]) {
            if (rem <= 1e-4) break;
            if (bar.entityId !== undefined && (bar.entityId === srcNum || bar.entityId === coneExclId)) continue;
            const bx = (bar.x2 !== undefined ? 0.5 * (bar.x + bar.x2) : bar.x) * TILE;
            const by = (bar.y2 !== undefined ? 0.5 * (bar.y + bar.y2) : bar.y) * TILE;
            if (pointInSpatialLocus([bx, by, 0], locus, 2, bar.radius * TILE).inside) {
              const res = world.damageBarrier(bar.id, rem);
              if (res.absorbed > 0) {
                absorbed += res.absorbed;
                rem -= res.absorbed;
                if (hitEntityId === undefined) hitPos = [bx, by, 0];
              }
            }
          }
        }
        const perTile = Math.max(15, (rem / insideTiles.length) * 1.4);
        for (const { tx, ty } of insideTiles) {
          if (rem <= 1e-4 || (absorbed > 0 && rem <= 0.25)) break;
          if (world.isWall(tx + 0.5, ty + 0.5)) continue;
          const added = world.setSurface(tx, ty, sk, Math.min(rem, perTile));
          if (added > 0) {
            absorbed += added;
            rem -= added;
            if (hitEntityId === undefined) hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
          }
        }
      } else {
        const perTile = Math.max(12, rem / Math.max(1, insideTiles.length));
        for (const { tx, ty } of insideTiles) {
          if (rem <= 1e-4 || (absorbed > 0 && rem <= 0.25)) break;
          const r = world.applyMeasureAt(tx + 0.5, ty + 0.5, measure, Math.min(rem, perTile), {
            radius: 0.45,
            ...commonMeasureOpts,
          });
          if (r.absorbed > 0) {
            absorbed += r.absorbed;
            rem -= r.absorbed;
            reactions += r.reactions;
            if (hitEntityId === undefined) hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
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
      const r = Math.max(0.5, locusEffectiveRadius(locus, 1.5) / TILE);
      const res = world.transmuteAt(locus.pos[0] / TILE, locus.pos[1] / TILE, r, targetMeasure, amount);
      return { absorbed: clamp(res.absorbed, 0, amount), converted: res.converted, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    let rem = amount;
    let absorbed = 0;
    let converted = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    for (const { tx, ty } of tilesInLocus(locus)) {
      if (rem <= 1) break;
      const res = world.transmuteAt(tx + 0.5, ty + 0.5, 0.45, targetMeasure, rem);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        converted += res.converted;
        hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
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
      const r = Math.max(0.6, locusEffectiveRadius(locus, 1.5) / TILE);
      const res = world.excavateAt(locus.pos[0] / TILE, locus.pos[1] / TILE, r, amount, worldHardnessScale);
      return {
        absorbed: clamp(res.absorbed, 0, amount),
        carved: res.carved,
        hitPos: res.hitPos ? [res.hitPos[0] * TILE, res.hitPos[1] * TILE, 0] : [locus.pos[0], locus.pos[1], 0],
      };
    }

    let rem = amount;
    let absorbed = 0;
    let carved = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    for (const { tx, ty } of tilesInLocus(locus)) {
      if (rem <= 1e-6) break;
      const res = world.excavateAt(tx + 0.5, ty + 0.5, 0.45, rem, worldHardnessScale);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        carved += res.carved;
        if (res.hitPos) hitPos = [res.hitPos[0] * TILE, res.hitPos[1] * TILE, 0];
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), carved, hitPos };
  };

  const applyDispel: SpatialWorldDriver['applyDispel'] = (locus, _measure, amount, strength) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, dispelled: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const boost = clamp(strength / 10, 0.25, 3.0);
    const r = Math.max(0.75, locusEffectiveRadius(locus, 2.0) / TILE);
    const srcNum = parseEntityId(locus.sourceId);
    const srcEnt = srcNum !== undefined ? world.getEntity(srcNum) : world.caster;
    const dispelOpts = {
      ...(srcNum !== undefined ? { sourceId: srcNum } : {}),
      ...(srcEnt ? { sourceTeam: srcEnt.team } : {}),
    };
    if (isCircularLocus(locus)) {
      const res = world.dispelAt(locus.pos[0] / TILE, locus.pos[1] / TILE, r, amount * boost, dispelOpts);
      return {
        absorbed: clamp(res.absorbed / boost, 0, amount),
        dispelled: res.dispelled,
        hitPos: [locus.pos[0], locus.pos[1], 0],
      };
    }

    let rem = amount * boost;
    let rawAbsorbed = 0;
    let dispelled = 0;
    for (const pt of samplePointsInSpatialLocus(locus, TILE, 2, 64)) {
      if (rem <= 1e-6) break;
      const res = world.dispelAt(pt[0] / TILE, pt[1] / TILE, 0.75, rem, dispelOpts);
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
    if (!(amount > 0) || !(duration > 0) || !RPG_NATIVE_MEASURES.has(reagent)) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const friendlyReagent = reagent === 'cohesion' || reagent === 'radiance' || reagent === 'mana';
    const inside = entitiesInLocus(locus, !friendlyReagent);
    if (inside.length === 0) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const share = amount / inside.length;
    let absorbed = 0;
    let count = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    for (const { e } of inside) {
      const res = world.imbueAt(e.x, e.y, 0.35, reagent, duration, share);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        count += res.count;
        if (hitEntityId === undefined) {
          hitEntityId = String(e.id);
          hitPos = posOf(e);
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
      return { absorbed: 0, reactions: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    if (isCircularLocus(locus)) {
      const r = Math.max(0.8, locusEffectiveRadius(locus, 2.2) / TILE);
      const res = world.catalyzeAt(locus.pos[0] / TILE, locus.pos[1] / TILE, r, boost, amount, measure);
      return {
        absorbed: clamp(res.absorbed, 0, amount),
        reactions: res.reactions,
        hitPos: res.hitPos
          ? [res.hitPos[0] * TILE, res.hitPos[1] * TILE, 0]
          : [locus.pos[0], locus.pos[1], 0],
      };
    }

    const isCone = locus.shape?.kind === 'cone';
    const srcNum = parseEntityId(locus.sourceId);
    const coneExclId = isCone
      ? srcNum ??
        (world.caster &&
        Math.hypot(world.caster.x * TILE - locus.pos[0], world.caster.y * TILE - locus.pos[1]) <= 1.25
          ? world.caster.id
          : undefined)
      : undefined;
    const catOpts = isCone
      ? { ...(coneExclId !== undefined ? { ignoreEntityId: coneExclId } : {}), locus }
      : undefined;

    let rem = amount;
    let absorbed = 0;
    let reactions = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    let recordedHit = false;
    for (const pt of samplePointsInSpatialLocus(locus, TILE * 1.5, 2, 48)) {
      if (rem <= 0.5) break;
      if (isCone && Math.hypot(pt[0] - locus.pos[0], pt[1] - locus.pos[1]) < 1.4) {
        continue;
      }
      const res = world.catalyzeAt(pt[0] / TILE, pt[1] / TILE, 1.15, boost, rem, measure, catOpts);
      if (res.absorbed > 0 || res.reactions > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        reactions += res.reactions;
        if (!recordedHit) {
          hitPos = res.hitPos ? [res.hitPos[0] * TILE, res.hitPos[1] * TILE, 0] : [pt[0], pt[1], 0];
          recordedHit = true;
        }
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), reactions, hitPos };
  };

  const applyDistill: SpatialWorldDriver['applyDistill'] = (locus, measure, amount, purity) => {
    if (!(amount > 0) || !Number.isFinite(amount) || !SURFACE_MEASURES.has(measure)) {
      return { absorbed: 0, refined: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const pScale = clamp(purity, 0.25, 5.0);
    let rem = amount;
    let absorbed = 0;
    let refined = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];

    // Concentrate matching ground surfaces strictly inside the locus.
    for (const { tx, ty } of tilesInLocus(locus)) {
      if (rem <= 0.5) break;
      const surf = world.surfaces.get(`${tx},${ty}`);
      if (!surf || surf.kind !== measure) continue;
      const room = Math.max(0, 100 - surf.amount);
      const gain = Math.min(room, rem * pScale);
      if (gain > 0.1) {
        surf.amount += gain;
        surf.ttl = Math.max(surf.ttl, 20 * Math.min(2, pScale));
        const spent = Math.min(rem, gain / pScale);
        rem -= spent;
        absorbed += spent;
        refined++;
        hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
      }
    }

    // Concentrate matching coatings on entities strictly inside the locus.
    if (rem > 0.5) {
      for (const { e } of entitiesInLocus(locus)) {
        if (rem <= 0.5) break;
        const field =
          measure === 'water'
            ? 'wet'
            : measure === 'oil'
              ? 'oiled'
              : measure === 'acid'
                ? 'corroded'
                : measure === 'poison'
                  ? 'poisoned'
                  : measure === 'slime'
                    ? 'slimed'
                    : measure === 'blood'
                      ? 'bleeding'
                      : null;
        if (!field) continue;
        const cur = e[field];
        if (cur <= 1 || cur >= 99.5) continue;
        const gain = Math.min(100 - cur, rem * pScale);
        if (gain > 0.1) {
          e[field] = cur + gain;
          const spent = Math.min(rem, gain / pScale);
          rem -= spent;
          absorbed += spent;
          refined++;
          hitPos = posOf(e);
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

    const isPoint = !locus.shape || locus.shape.kind === 'point';
    let candidateTiles = tilesInLocus(locus);
    if (isPoint) {
      const seen = new Set(candidateTiles.map((t) => `${t.tx},${t.ty}`));
      const cx = locus.pos[0] / TILE;
      const cy = locus.pos[1] / TILE;
      const r = 1.25;
      const x0 = Math.max(0, Math.floor(cx - r));
      const x1 = Math.min(world.w - 1, Math.floor(cx + r));
      const y0 = Math.max(0, Math.floor(cy - r));
      const y1 = Math.min(world.h - 1, Math.floor(cy + r));
      const extra: Array<{ tx: number; ty: number; d: number }> = [...candidateTiles];
      for (let ty = y0; ty <= y1; ty++) {
        for (let tx = x0; tx <= x1; tx++) {
          const d = Math.hypot((tx + 0.5) - cx, (ty + 0.5) - cy);
          if (d > r) continue;
          const k = `${tx},${ty}`;
          if (!seen.has(k)) {
            seen.add(k);
            extra.push({ tx, ty, d: d * TILE });
          }
        }
      }
      extra.sort((a, b) => a.d - b.d);
      candidateTiles = extra;
    }

    // 1. Temper & upgrade walls inside locus
    for (const { tx, ty } of candidateTiles) {
      if (rem < 2) break;
      const k = `${tx},${ty}`;
      const wall = world.walls.get(k);
      if (!wall || wall.hp <= 0) continue;

      if (wall.mat === 'wood' && (measure === 'stone' || measure === 'metal') && rem >= 8) {
        const spent = Math.min(rem, 26);
        world.buildWall(tx, ty, 'stone', WALL_BASE_HP.stone * Math.min(1.5, mult));
        rem -= spent;
        absorbed += spent;
        hardened++;
        hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
        continue;
      }
      if (wall.mat === 'stone' && (measure === 'metal' || measure === 'lava') && rem >= 8) {
        const spent = Math.min(rem, 32);
        world.buildWall(tx, ty, 'metal', WALL_BASE_HP.metal * Math.min(1.5, mult));
        rem -= spent;
        absorbed += spent;
        hardened++;
        hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
        continue;
      }
      const capHp = WALL_BASE_HP[wall.mat] * mult;
      const room = Math.max(0, capHp - wall.hp);
      if (room > 1) {
        const addHp = Math.min(room, rem * 4);
        wall.maxHp = Math.max(wall.maxHp, capHp);
        wall.hp += addHp;
        const spent = Math.min(rem, addHp / 4);
        rem -= spent;
        absorbed += spent;
        hardened++;
        hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
      }
    }

    // 2. Temper & reinforce active barriers overlapping locus (bounded by baseMaxHp * mult)
    if (rem >= 2) {
      for (const bar of world.barriers.values()) {
        if (rem < 2) break;
        const bx = (bar.x2 !== undefined ? 0.5 * (bar.x + bar.x2) : bar.x) * TILE;
        const by = (bar.y2 !== undefined ? 0.5 * (bar.y + bar.y2) : bar.y) * TILE;
        const pad = Math.max(0.5, bar.radius * TILE + (isPoint ? 1.25 : 0.5));
        const overlaps =
          pointInSpatialLocus([bx, by, 0], locus, 2, pad).inside ||
          (bar.x2 !== undefined &&
            bar.y2 !== undefined &&
            (pointInSpatialLocus([bar.x * TILE, bar.y * TILE, 0], locus, 2, pad).inside ||
              pointInSpatialLocus([bar.x2 * TILE, bar.y2 * TILE, 0], locus, 2, pad).inside));
        if (!overlaps) continue;
        if (!barrierBaseMaxHp.has(bar.id)) {
          barrierBaseMaxHp.set(bar.id, bar.maxHp);
        }
        const capHp = (barrierBaseMaxHp.get(bar.id) ?? bar.maxHp) * mult;
        const room = Math.max(0, capHp - bar.hp);
        if (room > 1) {
          const addHp = Math.min(room, rem * 4);
          bar.maxHp = Math.max(bar.maxHp, capHp);
          bar.hp += addHp;
          if (bar.entityId !== undefined) {
            const eb = world.getEntity(bar.entityId)?.barriers.get(bar.id);
            if (eb) {
              eb.maxHp = bar.maxHp;
              eb.hp = bar.hp;
            }
          }
          const spent = Math.min(rem, addHp / 4);
          rem -= spent;
          absorbed += spent;
          hardened++;
          hitPos = [bx, by, 0];
        }
      }
    }

    // 3. Temper & crystallize `ice` ground surfaces (or freeze water surfaces under `alloy:ice`)
    if (rem >= 6) {
      const occupied = new Set(world.alive().map((e) => `${Math.floor(e.x)},${Math.floor(e.y)}`));
      for (const { tx, ty } of candidateTiles) {
        if (rem < 6) break;
        const k = `${tx},${ty}`;
        if (world.walls.has(k)) continue;
        const surf = world.surfaces.get(k);
        if (!surf) continue;
        const isIceSurface = surf.kind === 'ice';
        const isFreezable = measure === 'ice' && (surf.kind === 'water' || surf.kind === 'slime');
        if (!isIceSurface && !isFreezable) continue;

        if (!occupied.has(k)) {
          const spent = Math.min(rem, 24);
          const frac = clamp(spent / 24, 0.35, 1);
          world.surfaces.delete(k);
          world.buildWall(tx, ty, 'ice', WALL_BASE_HP.ice * Math.min(1.5, mult) * frac);
          rem -= spent;
          absorbed += spent;
          hardened++;
          hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
        } else if (isIceSurface && surf.amount < 99.5) {
          const room = 100 - surf.amount;
          const gain = Math.min(room, rem * 3);
          if (gain > 0.5) {
            surf.amount += gain;
            surf.ttl = Math.max(surf.ttl, 20 * Math.min(2, mult));
            const spent = Math.min(rem, gain / 3);
            rem -= spent;
            absorbed += spent;
            hardened++;
            hitPos = [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0];
          }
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
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], 0] };
    }
    const subject =
      (entityId !== undefined ? liveEntityById(entityId) : undefined) ??
      world.caster ??
      world
        .alive()
        .filter((e) => Math.hypot(e.x * TILE - origin[0], e.y * TILE - origin[1]) <= 2.5)
        .sort(
          (a, b) =>
            Math.hypot(a.x * TILE - origin[0], a.y * TILE - origin[1]) -
            Math.hypot(b.x * TILE - origin[0], b.y * TILE - origin[1]),
        )[0];

    if (!subject || subject.hp <= 0) {
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], 0] };
    }
    const curPos = posOf(subject);
    const d = Math.hypot(targetPos[0] - curPos[0], targetPos[1] - curPos[1]);
    if (d > maxRange + 1e-6 || d < 1e-4) {
      return { absorbed: 0, moved: false, newPos: curPos };
    }
    const res = world.teleportEntity(subject.id, targetPos[0] / TILE, targetPos[1] / TILE);
    if (!res.moved) {
      return { absorbed: 0, moved: false, newPos: [res.pos[0] * TILE, res.pos[1] * TILE, 0] };
    }
    const absorbed = Math.min(amount, Math.max(1, res.dist * TILE * 2.5));
    return { absorbed, moved: true, newPos: [res.pos[0] * TILE, res.pos[1] * TILE, 0] };
  };

  const applySwap: SpatialWorldDriver['applySwap'] = (
    sourceEntityId,
    targetEntityId,
    maxRange,
    amount,
  ) => {
    const a = (sourceEntityId !== undefined ? liveEntityById(sourceEntityId) : undefined) ?? world.caster;
    if (!a || a.hp <= 0 || !(amount > 0) || !(maxRange > 0)) {
      return { absorbed: 0, swapped: false, posA: a ? posOf(a) : [0, 0, 0], posB: [0, 0, 0] };
    }
    const b =
      (targetEntityId !== undefined ? liveEntityById(targetEntityId) : undefined) ??
      world
        .alive()
        .filter((e) => e.id !== a.id && Math.hypot(e.x - a.x, e.y - a.y) * TILE <= maxRange)
        .sort((x, y) => Math.hypot(x.x - a.x, x.y - a.y) - Math.hypot(y.x - a.x, y.y - a.y))[0];

    if (!b || b.hp <= 0 || a.id === b.id) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: b ? posOf(b) : posOf(a) };
    }
    const d = Math.hypot(b.x - a.x, b.y - a.y) * TILE;
    if (d > maxRange + 1e-6) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: posOf(b) };
    }
    const res = world.swapEntities(a.id, b.id);
    if (!res.swapped) {
      return { absorbed: 0, swapped: false, posA: posOf(a), posB: posOf(b) };
    }
    return {
      absorbed: Math.min(amount, Math.max(2, res.dist * TILE * 3.0)),
      swapped: true,
      posA: posOf(a),
      posB: posOf(b),
    };
  };

  const applyLaunch: SpatialWorldDriver['applyLaunch'] = (locus, _measure, amount, impulseScale) => {
    if (!(amount > 0) || !(impulseScale > 0)) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const targets = entitiesInLocus(locus, true).filter(({ e }) => e.anchored < 0.95);
    if (targets.length === 0) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const dir = norm([locus.forward[0], locus.forward[1], 0], [1, 0, 0]);
    const shares = distribute(amount, targets.map((t) => t.w));
    let absorbed = 0;
    let hitEntityId: string | undefined;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];

    targets.forEach(({ e }, idx) => {
      const s = shares[idx]!;
      const scaleFactor = 1 - e.anchored * 0.85;
      const dv = (Math.sqrt((2 * s * impulseScale * 4) / Math.max(10, e.mass)) * scaleFactor) / TILE;
      if (dv > 1e-5) {
        e.vx += dir[0] * dv;
        e.vy += dir[1] * dv;
        absorbed += s * scaleFactor;
        if (hitEntityId === undefined) {
          hitEntityId = String(e.id);
          hitPos = posOf(e);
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
    barrierBaseMaxHp.set(channelId, hp);
    const srcNum = parseEntityId(locus.sourceId);
    const srcEnt = srcNum !== undefined ? world.getEntity(srcNum) : world.caster;
    const owner = liveEntityById(locus.entityId);
    const barrierTeam = owner?.team ?? srcEnt?.team;
    const barrierSourceId = owner?.id ?? srcNum;
    if (locus.shape?.kind === 'wall') {
      const { side } = makeSpatialFrame(locus.forward, locus.normal, 2);
      const hw = Math.max(0.25, locus.shape.width * 0.5);
      const p1 = addScaled(locus.pos, side, -hw);
      const p2 = addScaled(locus.pos, side, hw);
      const x1 = p1[0] / TILE;
      const y1 = p1[1] / TILE;
      const x2 = p2[0] / TILE;
      const y2 = p2[1] / TILE;
      world.setBarrier(channelId, {
        channelId,
        x: x1,
        y: y1,
        x2,
        y2,
        radius: Math.max(0.3, (locus.shape.thickness * 0.5) / TILE),
        hp,
        maxHp: hp,
        element: measure,
        ...(owner
          ? {
              entityId: owner.id,
              offsetX: x1 - owner.x,
              offsetY: y1 - owner.y,
              offsetX2: x2 - owner.x,
              offsetY2: y2 - owner.y,
            }
          : {}),
        ...(barrierSourceId !== undefined ? { sourceId: barrierSourceId } : {}),
        ...(locus.tag !== undefined ? { sourceTag: locus.tag } : {}),
        ...(barrierTeam !== undefined ? { team: barrierTeam } : {}),
        locus,
      });
      return;
    }

    const r = Math.max(0.5, locusEffectiveRadius(locus, 1.35) / TILE);
    world.setBarrier(channelId, {
      channelId,
      x: (owner ? owner.x * TILE : locus.pos[0]) / TILE,
      y: (owner ? owner.y * TILE : locus.pos[1]) / TILE,
      radius: r,
      hp,
      maxHp: hp,
      element: measure,
      ...(owner ? { entityId: owner.id } : {}),
      ...(barrierSourceId !== undefined ? { sourceId: barrierSourceId } : {}),
      ...(locus.tag !== undefined ? { sourceTag: locus.tag } : {}),
      ...(barrierTeam !== undefined ? { team: barrierTeam } : {}),
      locus,
    });
  };

  const updateBarrier: SpatialWorldDriver['updateBarrier'] = (channelId, locus, strength) => {
    const bar = world.barriers.get(channelId);
    if (!bar) return; // Never resurrect a shattered barrier.
    const owner = bar.entityId !== undefined ? world.getEntity(bar.entityId) : undefined;
    if (locus.shape?.kind === 'wall') {
      const { side } = makeSpatialFrame(locus.forward, locus.normal, 2);
      const hw = Math.max(0.25, locus.shape.width * 0.5);
      const center: Vec3 =
        owner && owner.hp > 0 && bar.offsetX !== undefined && bar.offsetX2 !== undefined && bar.offsetY !== undefined && bar.offsetY2 !== undefined
          ? [(owner.x + 0.5 * (bar.offsetX + bar.offsetX2)) * TILE, (owner.y + 0.5 * (bar.offsetY + bar.offsetY2)) * TILE, 0]
          : locus.pos;
      const p1 = addScaled(center, side, -hw);
      const p2 = addScaled(center, side, hw);
      bar.x = p1[0] / TILE;
      bar.y = p1[1] / TILE;
      bar.x2 = p2[0] / TILE;
      bar.y2 = p2[1] / TILE;
      bar.radius = Math.max(0.3, (locus.shape.thickness * 0.5) / TILE);
      if (owner && owner.hp > 0) {
        bar.offsetX = bar.x - owner.x;
        bar.offsetY = bar.y - owner.y;
        bar.offsetX2 = bar.x2 - owner.x;
        bar.offsetY2 = bar.y2 - owner.y;
      }
      bar.locus = {
        ...locus,
        pos: [0.5 * (bar.x + bar.x2) * TILE, 0.5 * (bar.y + bar.y2) * TILE, locus.pos[2]],
        forward: [locus.forward[0], locus.forward[1], locus.forward[2]],
        normal: [locus.normal[0], locus.normal[1], locus.normal[2]],
        shape: { ...locus.shape },
      };
    } else if (bar.entityId === undefined) {
      bar.x = locus.pos[0] / TILE;
      bar.y = locus.pos[1] / TILE;
      bar.radius = Math.max(0.5, locusEffectiveRadius(locus, bar.radius * TILE) / TILE);
      bar.locus = {
        ...locus,
        pos: [bar.x * TILE, bar.y * TILE, locus.pos[2]],
        forward: [locus.forward[0], locus.forward[1], locus.forward[2]],
        normal: [locus.normal[0], locus.normal[1], locus.normal[2]],
        ...(locus.shape ? { shape: { ...locus.shape } } : {}),
      };
    } else {
      if (owner && owner.hp > 0) {
        bar.x = owner.x;
        bar.y = owner.y;
      }
      bar.locus = {
        ...locus,
        pos: [bar.x * TILE, bar.y * TILE, locus.pos[2]],
        forward: [locus.forward[0], locus.forward[1], locus.forward[2]],
        normal: [locus.normal[0], locus.normal[1], locus.normal[2]],
        ...(locus.shape ? { shape: { ...locus.shape } } : {}),
      };
    }
    if (strength > bar.maxHp) {
      bar.maxHp = strength;
    }
    bar.hp = Math.min(bar.hp, bar.maxHp);
  };

  const removeBarrier = (channelId: number): void => {
    barrierBaseMaxHp.delete(channelId);
    world.removeBarrier(channelId);
  };

  const drainBrokenBarriers = (): number[] => {
    const broken = world.drainBrokenBarriers();
    for (const id of broken) barrierBaseMaxHp.delete(id);
    return broken;
  };

  const setField: SpatialWorldDriver['setField'] = (channelId, kind, locus, _measure, value) => {
    fieldKinds.set(channelId, kind);
    const srcNum = parseEntityId(locus.sourceId);
    const srcEnt = srcNum !== undefined ? world.getEntity(srcNum) : world.caster;
    const rawOwner = liveEntityById(locus.entityId);
    const shouldTrackOwner =
      rawOwner !== undefined &&
      (kind === 'cloak' ||
        locus.tag === 'caster' ||
        (locus.sourceId !== undefined && locus.entityId === locus.sourceId));
    const owner = shouldTrackOwner ? rawOwner : undefined;
    const innerRadius =
      locus.shape?.kind === 'ring' ? Math.max(0, locus.shape.innerRadius / TILE) : 0;
    world.setField(channelId, {
      kind,
      x: owner ? owner.x : locus.pos[0] / TILE,
      y: owner ? owner.y : locus.pos[1] / TILE,
      radius: Math.max(0.5, locusEffectiveRadius(locus, 2.2) / TILE),
      ...(innerRadius > 0 ? { innerRadius } : {}),
      strength: calibrateFieldStrength(kind, value),
      ...(owner ? { entityId: owner.id } : {}),
      ...(srcNum !== undefined ? { sourceId: srcNum } : {}),
      ...(srcEnt ? { team: srcEnt.team } : {}),
      locus,
    });
  };

  const updateField: SpatialWorldDriver['updateField'] = (channelId, locus, value) => {
    const kind = fieldKinds.get(channelId);
    const existing = world.fields.get(channelId);
    if (!kind || !existing) return;
    if (existing.entityId === undefined) {
      existing.x = locus.pos[0] / TILE;
      existing.y = locus.pos[1] / TILE;
    } else {
      const owner = world.getEntity(existing.entityId);
      if (owner && owner.hp > 0) {
        existing.x = owner.x;
        existing.y = owner.y;
      }
    }
    existing.radius = Math.max(0.5, locusEffectiveRadius(locus, existing.radius * TILE) / TILE);
    existing.innerRadius =
      locus.shape?.kind === 'ring' ? Math.max(0, locus.shape.innerRadius / TILE) : 0;
    existing.strength = calibrateFieldStrength(kind, value);
    existing.locus = {
      ...locus,
      pos: [existing.x * TILE, existing.y * TILE, locus.pos[2]],
      forward: [locus.forward[0], locus.forward[1], locus.forward[2]],
      normal: [locus.normal[0], locus.normal[1], locus.normal[2]],
      ...(locus.shape ? { shape: { ...locus.shape } } : {}),
    };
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
      liveEntityById(fromEntityId) ??
      world
        .alive()
        .filter((e) => Math.hypot(e.x * TILE - fromPos[0], e.y * TILE - fromPos[1]) <= 1.6)
        .sort(
          (x, y) =>
            Math.hypot(x.x * TILE - fromPos[0], x.y * TILE - fromPos[1]) -
            Math.hypot(y.x * TILE - fromPos[0], y.y * TILE - fromPos[1]),
        )[0];
    const b =
      liveEntityById(toEntityId) ??
      world
        .alive()
        .filter((e) => e.id !== a?.id && Math.hypot(e.x * TILE - toPos[0], e.y * TILE - toPos[1]) <= 1.6)
        .sort(
          (x, y) =>
            Math.hypot(x.x * TILE - toPos[0], x.y * TILE - toPos[1]) -
            Math.hypot(y.x * TILE - toPos[0], y.y * TILE - toPos[1]),
        )[0];

    const ax = a ? a.x : fromPos[0] / TILE;
    const ay = a ? a.y : fromPos[1] / TILE;
    const bx = b ? b.x : toPos[0] / TILE;
    const by = b ? b.y : toPos[1] / TILE;
    const span = Math.hypot(bx - ax, by - ay);
    const restLen = clamp(Math.min(span * 0.35, 1.8 / TILE), 0.25, Math.max(0.5, maxLength / TILE));

    world.setTether(channelId, {
      ...(a ? { aEntityId: a.id } : {}),
      ax,
      ay,
      ...(b ? { bEntityId: b.id } : {}),
      bx,
      by,
      restLength: restLen,
      stiffness: Math.max(1.0, stiffness * 18),
      damping: Math.sqrt(Math.max(1, stiffness)) * 3.5,
    });

    tetherMeta.set(channelId, {
      ...(a ? { fromEntityId: a.id } : {}),
      ...(b ? { toEntityId: b.id } : {}),
      fromPos: [ax * TILE, ay * TILE, 0],
      toPos: [bx * TILE, by * TILE, 0],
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
    const ea = meta.fromEntityId !== undefined ? world.getEntity(meta.fromEntityId) : undefined;
    const eb = meta.toEntityId !== undefined ? world.getEntity(meta.toEntityId) : undefined;
    if (meta.fromEntityId !== undefined && (!ea || ea.hp <= 0)) return true;
    if (meta.toEntityId !== undefined && (!eb || eb.hp <= 0)) return true;
    const pa: Vec3 = ea ? posOf(ea) : meta.fromPos;
    const pb: Vec3 = eb ? posOf(eb) : meta.toPos;
    if (dist(pa, pb) > meta.maxLength * 1.5) {
      removeTether(channelId);
      return true;
    }
    return false;
  };

  return {
    name: 'rpg',
    dims: 2,
    gravity: GRAVITY,
    up: UP,
    defaultNormal: DEFAULT_NORMAL,
    nativeMeasures: RPG_NATIVE_MEASURES,
    nativeConcepts: RPG_NATIVE_CONCEPTS,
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
