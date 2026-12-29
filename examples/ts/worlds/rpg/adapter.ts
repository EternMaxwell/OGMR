/**
 * OGMR v1.0.0 Spatial World Driver for the Top-Down 2D RPG Grid (`worlds/rpg/adapter.ts`).
 *
 * Grounds elemental statuses (`heat`/`lava` -> burn, `frost` -> frost, `fear`/`curse`/`corruption`
 * -> fear/hex), physical combat (`kinetic` knockback, `cohesion` HP/wall damage & repair,
 * `electricity` with 2x wet-target conductivity, `acid`/`poison`), materials (`liquid`/`oil`/
 * `blood`/`alcohol`/`slime` -> puddles & wet status, `solid`/`granular` -> walls), summoning
 * (`creature` -> ally), healing (`healing`/`vitality`), teleportation, and reversible haste/slow/
 * shield modulation fields on `RpgWorld`.
 */
import { MOD_KIND, SENSOR_KIND } from '../../presets/lexicon.ts';
import type { SpatialLocusData } from '../../kits/locus.ts';
import { shapeDistance } from '../../kits/physical-shapes.ts';
import {
  distribute,
  falloffWeight,
  SPATIAL_SCOPES,
  type Hit,
  type SpatialRegion,
} from '../../kits/spatial.ts';
import { clamp } from '../../kits/util.ts';
import { norm, sub, type Vec3 } from '../../kits/vec.ts';
import {
  ALL_SPATIAL_CONCEPTS,
  resolveImpulseDir,
  type SpatialWorldDriver,
} from '../spatial-adapter.ts';
import { TILE, type Entity, type RpgWorld } from './world.ts';

const RPG_NATIVE_MEASURES: ReadonlySet<string> = new Set([
  'mana',
  'heat',
  'frost',
  'kinetic',
  'cohesion',
  'electricity',
  'radiance',
  'healing',
  'liquid',
  'solid',
  'creature',
  'fear',
  'acid',
  'poison',
  'lava',
  'oil',
  'blood',
  'alcohol',
  'slime',
  'curse',
  'teleport',
  'shield',
  'transmute',
]);

const UP: Vec3 = [0, 1, 0];
const MAX_ENTITIES = 48;

interface ActiveMod {
  entities: Entity[];
}

export function createRpgDriver(world: RpgWorld): SpatialWorldDriver {
  const mods = new Map<number, ActiveMod>();
  let nextHandle = 1;

  const posOf = (e: Entity): Vec3 => [e.x * TILE, e.y * TILE, 0];

  const locusOf = (e: Entity, forward: Vec3): SpatialLocusData => ({
    kind: 'spatial',
    pos: posOf(e),
    forward,
    normal: [0, 0, 1],
    entityId: String(e.id),
  });

  const targetsIn = (
    r: SpatialRegion,
    falloff: number,
  ): Array<{ e: Entity; w: number }> =>
    world.alive().flatMap((e) => {
      const d = shapeDistance(r, posOf(e), e.radius * TILE);
      return d < 0
        ? []
        : [{ e, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) }];
    });

  const wallNormal = (p: Vec3, back: Vec3): Vec3 => {
    const fx = p[0] / TILE - Math.floor(p[0] / TILE);
    const fy = p[1] / TILE - Math.floor(p[1] / TILE);
    const dx = Math.min(fx, 1 - fx);
    const dy = Math.min(fy, 1 - fy);
    return dx < dy ? [fx < 0.5 ? -1 : 1, 0, 0] : dy < dx ? [0, fy < 0.5 ? -1 : 1, 0] : back;
  };

  const damageWalls = (r: SpatialRegion, dmgBudget: number, scale: number): number => {
    if (!(dmgBudget > 0)) return 0;
    const hitKeys: string[] = [];
    for (const [k, hp] of world.walls) {
      if (hp <= 0) continue;
      const parts = k.split(',');
      const tx = Number(parts[0]);
      const ty = Number(parts[1]);
      if (shapeDistance(r, [(tx + 0.5) * TILE, (ty + 0.5) * TILE, 0], TILE * 0.5) >= 0) {
        hitKeys.push(k);
      }
    }
    if (hitKeys.length === 0) return 0;
    const share = dmgBudget / hitKeys.length;
    let used = 0;
    for (const k of hitKeys) {
      const hp = world.walls.get(k)!;
      const dmg = Math.min(hp, share * scale);
      world.walls.set(k, hp - dmg);
      used += dmg / scale;
    }
    return Math.min(used, dmgBudget);
  };

  const placeTiles = (
    r: SpatialRegion,
    amount: number,
    costPerTile: number,
    kind: 'water' | 'wall',
  ): number => {
    const x0 = Math.max(0, Math.floor((r.center[0] - r.radius) / TILE));
    const x1 = Math.min(world.w - 1, Math.floor((r.center[0] + r.radius) / TILE));
    const y0 = Math.max(0, Math.floor((r.center[1] - r.radius) / TILE));
    const y1 = Math.min(world.h - 1, Math.floor((r.center[1] + r.radius) / TILE));
    const occupied = new Set(
      world.alive().map((e) => `${Math.floor(e.x)},${Math.floor(e.y)}`),
    );
    const candidates: Array<{ x: number; y: number; d: number }> = [];
    for (let y = y0; y <= y1; y++) {
      for (let x = x0; x <= x1; x++) {
        const d = shapeDistance(r, [(x + 0.5) * TILE, (y + 0.5) * TILE, 0], TILE * 0.45);
        if (d < 0) continue;
        const k = `${x},${y}`;
        if (kind === 'wall') {
          if (occupied.has(k) || (world.walls.get(k) ?? 0) >= 160) continue;
        } else {
          if (world.isWall(x + 0.5, y + 0.5) || world.water.has(k)) continue;
        }
        candidates.push({ x, y, d });
      }
    }
    candidates.sort((a, b) => a.d - b.d);
    const maxCount = Math.min(candidates.length, Math.max(1, Math.floor(amount / costPerTile)));
    if (candidates.length === 0 || amount < costPerTile * 0.25) return 0;
    let placed = 0;
    for (let i = 0; i < maxCount; i++) {
      const c = candidates[i]!;
      if (kind === 'wall') world.addWall(c.x, c.y, 160);
      else world.addWater(c.x, c.y);
      placed++;
    }
    return Math.min(amount, placed * costPerTile);
  };

  const probe = (
    from: Vec3,
    to: Vec3,
    radius: number,
    sourceId?: string,
    ignore: readonly string[] = [],
  ): Hit | null => {
    const srcNum = sourceId !== undefined ? Number(sourceId) : NaN;
    const team = Number.isFinite(srcNum)
      ? world.alive().find((e) => e.id === srcNum)?.team
      : undefined;
    const L = Math.hypot(to[0] - from[0], to[1] - from[1]);
    const steps = Math.max(1, Math.ceil(L / 0.12));
    const back = norm(sub(from, to));
    for (let i = 1; i <= steps; i++) {
      const t = i / steps;
      const p: Vec3 = [from[0] + (to[0] - from[0]) * t, from[1] + (to[1] - from[1]) * t, 0];
      if (world.isWall(p[0] / TILE, p[1] / TILE)) {
        return { point: p, normal: wallNormal(p, back), t, kind: 'surface' };
      }
      for (const e of world.alive()) {
        const eid = String(e.id);
        if (
          eid !== sourceId &&
          (team === undefined || e.team !== team) &&
          !ignore.includes(eid) &&
          Math.hypot(p[0] - e.x * TILE, p[1] - e.y * TILE) <= radius + e.radius * TILE
        ) {
          return { point: p, normal: back, t, kind: 'body', id: eid };
        }
      }
    }
    return null;
  };

  const locate = (
    center: Vec3,
    radius: number,
    ignore: readonly string[] = [],
  ): Vec3 | null => {
    let best: { d: number; p: Vec3 } | null = null;
    for (const e of world.alive()) {
      const eid = String(e.id);
      if (e.team === 1 || ignore.includes(eid)) continue;
      const p = posOf(e);
      const d = Math.hypot(p[0] - center[0], p[1] - center[1]);
      if (d <= radius + e.radius * TILE && (!best || d < best.d)) {
        best = { d, p };
      }
    }
    return best?.p ?? null;
  };

  const deliverMeasure: SpatialWorldDriver['deliverMeasure'] = (
    measure,
    amount,
    sign,
    region,
    locus,
    dirMode,
  ) => {
    if (!(amount > 0)) return { absorbed: 0 };
    const signed = sign < 0 ? -1 : 1;

    // 1. Summoning (`creature`)
    if (measure === 'creature') {
      if (signed < 0 || world.entities.length >= MAX_ENTITIES) return { absorbed: 0 };
      const unitCost = 35;
      const n = Math.min(
        4,
        MAX_ENTITIES - world.entities.length,
        Math.max(amount >= 12 ? 1 : 0, Math.floor(amount / unitCost)),
      );
      if (n <= 0) return { absorbed: 0 };
      const hits: SpatialLocusData[] = [];
      for (let k = 0; k < n; k++) {
        const tx = clamp(region.center[0] / TILE + 0.35 * (k - (n - 1) * 0.5), 1, world.w - 2);
        const ty = clamp(region.center[1] / TILE + (k % 2 === 0 ? 0.25 : -0.25), 1, world.h - 2);
        const ally = world.addEntity('ally', tx, ty, 90);
        hits.push(locusOf(ally, locus.forward));
      }
      return { absorbed: Math.min(amount, n * unitCost), hits };
    }

    // 2. Teleportation (`teleport`)
    if (measure === 'teleport') {
      const caster =
        locus.sourceId !== undefined
          ? world.alive().find((e) => String(e.id) === locus.sourceId)
          : world.alive().find((e) => e.name === 'caster');
      const subject = caster ?? targetsIn(region, 0)[0]?.e;
      if (!subject) return { absorbed: 0 };
      const jump = clamp(amount * 0.08, 1.5, 8.0);
      const fwd = norm(locus.forward, [1, 0, 0]);
      const nx = clamp(subject.x + (fwd[0] * jump) / TILE, 1, world.w - 2);
      const ny = clamp(subject.y + (fwd[1] * jump) / TILE, 1, world.h - 2);
      if (!world.isWall(nx, ny)) {
        subject.x = nx;
        subject.y = ny;
        return { absorbed: amount, hits: [locusOf(subject, fwd)] };
      }
      return { absorbed: amount * 0.25, hits: [locusOf(subject, fwd)] };
    }

    // 3. Transmutation (`transmute`: turns walls into puddles & chips walls)
    if (measure === 'transmute') {
      let used = 0;
      for (const [k, hp] of [...world.walls.entries()]) {
        if (hp <= 0 || used >= amount) continue;
        const [wx, wy] = k.split(',').map(Number) as [number, number];
        if (shapeDistance(region, [(wx + 0.5) * TILE, (wy + 0.5) * TILE, 0], TILE * 0.5) >= 0) {
          world.walls.set(k, 0);
          world.addWater(wx, wy);
          used += 35;
        }
      }
      if (used === 0) {
        used = placeTiles(region, amount, 25, 'water');
      }
      return { absorbed: Math.min(amount, used) };
    }

    // 4. Liquids (`liquid`, `oil`, `blood`, `alcohol`, `slime`) -> wet entities + water puddles
    if (
      measure === 'liquid' ||
      measure === 'oil' ||
      measure === 'blood' ||
      measure === 'alcohol' ||
      measure === 'slime'
    ) {
      const ts = targetsIn(region, region.falloff);
      const shares = distribute(amount * 0.6, ts.map((t) => t.w));
      let absorbed = 0;
      const hits: SpatialLocusData[] = [];
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        const before = e.wet;
        e.wet = clamp(e.wet + s * 0.18, 0, 10);
        if (measure === 'slime') {
          e.frost = clamp(e.frost + s * 0.2, 0, 100);
        } else if (measure === 'alcohol' || measure === 'oil') {
          e.burn = clamp(e.burn + (e.burn > 0 ? s * 0.25 : 0), 0, 100);
        }
        absorbed += Math.max(Math.abs(e.wet - before) * 4, s * 0.5);
        hits.push(locusOf(e, locus.forward));
      });
      const rem = Math.max(0, amount - absorbed);
      absorbed += placeTiles(region, rem > 0 ? rem : amount * 0.4, 22, 'water');
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    // 5. Solids (`solid`, `granular`) -> place walls in empty tiles + blunt impact on enemies
    if (measure === 'solid' || measure === 'granular') {
      let absorbed = placeTiles(region, amount * 0.75, 30, 'wall');
      const enemies = targetsIn(region, region.falloff).filter((t) => t.e.team !== 1);
      const rem = Math.max(0, amount - absorbed);
      if (enemies.length > 0 && rem > 0) {
        const shares = distribute(rem, enemies.map((t) => t.w));
        enemies.forEach(({ e }, i) => {
          const s = shares[i]!;
          const before = e.hp;
          e.hp = clamp(e.hp - s * 0.35, 0, e.maxHp);
          absorbed += Math.max((before - e.hp) / 0.35, s * 0.4);
        });
      }
      return { absorbed: Math.min(amount, absorbed) };
    }

    // 6. Healing & shield fortification (`healing`, `vitality`, `shield`, positive `cohesion`)
    if (
      measure === 'healing' ||
      measure === 'vitality' ||
      measure === 'shield' ||
      (measure === 'cohesion' && signed > 0)
    ) {
      const allTargets = targetsIn(region, region.falloff);
      const allies = allTargets.filter((t) => t.e.team === 1);
      const ts = allies.length > 0 ? allies : allTargets;
      if (ts.length === 0) return { absorbed: 0 };
      const shares = distribute(amount, ts.map((t) => t.w));
      let absorbed = 0;
      const hits: SpatialLocusData[] = [];
      const rate = measure === 'shield' ? 0.4 : 0.8;
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        if (signed < 0 && measure === 'vitality') {
          const before = e.hp;
          e.hp = clamp(e.hp - s * 0.6, 0, e.maxHp);
          absorbed += Math.abs(before - e.hp) / 0.6;
        } else {
          const before = e.hp;
          e.hp = clamp(e.hp + s * rate, 0, e.maxHp);
          e.fear = Math.max(0, e.fear - s * 0.01);
          absorbed += Math.max((e.hp - before) / rate, s * 0.25);
        }
        hits.push(locusOf(e, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    // 7. Combat, elemental & status measures
    const directional =
      region.coneCos > -0.99 || region.shape?.concept === SPATIAL_SCOPES.line;
    const rawTargets = targetsIn(region, region.falloff);
    const ts = rawTargets.filter(
      (t) => !(directional && locus.sourceId !== undefined && String(t.e.id) === locus.sourceId),
    );
    const hits: SpatialLocusData[] = [];
    let absorbed = 0;

    if (measure === 'heat' || measure === 'lava') {
      const shares = distribute(amount, ts.map((t) => t.w));
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        if (signed < 0) {
          const b0 = e.burn;
          e.burn = clamp(e.burn - s * 0.5, 0, 100);
          e.frost = clamp(e.frost + s * 0.35, 0, 100);
          absorbed += Math.max(Math.abs(b0 - e.burn), s * 0.65);
        } else {
          const b0 = e.burn;
          e.burn = clamp(e.burn + s * (measure === 'lava' ? 0.55 : 0.45), 0, 100);
          e.frost = Math.max(0, e.frost - s * 0.3);
          const hpDmg = s * (measure === 'lava' ? 0.35 : 0.15);
          e.hp = clamp(e.hp - hpDmg, 0, e.maxHp);
          absorbed += Math.max(Math.abs(e.burn - b0) * 1.5, s * 0.85);
        }
        hits.push(locusOf(e, locus.forward));
      });
      if (measure === 'lava' && amount - absorbed > 0) {
        absorbed += damageWalls(region, amount - absorbed, 0.5);
      }
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'frost') {
      const shares = distribute(amount, ts.map((t) => t.w));
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        const f0 = e.frost;
        e.frost = clamp(e.frost + signed * s * 0.6, 0, 100);
        if (signed > 0) {
          e.burn = Math.max(0, e.burn - s * 0.4);
          e.hp = clamp(e.hp - s * 0.12, 0, e.maxHp);
        }
        absorbed += Math.max(Math.abs(e.frost - f0) * 1.3, s * 0.8);
        hits.push(locusOf(e, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'kinetic') {
      const shares = distribute(amount, ts.map((t) => t.w));
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        const dv = Math.sqrt((2 * s * 10) / e.mass) / TILE;
        const dir = resolveImpulseDir(region, posOf(e), dirMode, UP);
        e.vx += dir[0] * dv * signed;
        e.vy += dir[1] * dv * signed;
        e.hp = clamp(e.hp - s * 0.2, 0, e.maxHp);
        absorbed += s;
        hits.push(locusOf(e, locus.forward));
      });
      if (amount - absorbed > 0) {
        absorbed += damageWalls(region, amount - absorbed, 0.45);
      }
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'cohesion' && signed < 0) {
      const shares = distribute(amount, ts.map((t) => t.w));
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        const before = e.hp;
        e.hp = clamp(e.hp - s * 0.65, 0, e.maxHp);
        absorbed += Math.min(s, Math.max((before - e.hp) / 0.65, s * 0.85));
        hits.push(locusOf(e, locus.forward));
      });
      if (amount - absorbed > 0) {
        absorbed += damageWalls(region, amount - absorbed, 0.7);
      }
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'electricity') {
      const shares = distribute(amount, ts.map((t) => t.w));
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        const wetMult = e.wet > 0.5 || world.isWater(e.x, e.y) ? 2.0 : 1.0;
        const dmg = s * 0.65 * wetMult;
        e.hp = clamp(e.hp - dmg, 0, e.maxHp);
        const dv = Math.sqrt((2 * s * 4) / e.mass) / TILE;
        const dir = resolveImpulseDir(region, posOf(e), dirMode, UP);
        e.vx += dir[0] * dv;
        e.vy += dir[1] * dv;
        absorbed += s;
        hits.push(locusOf(e, locus.forward));
      });
      if (amount - absorbed > 0) {
        absorbed += damageWalls(region, amount - absorbed, 0.4);
      }
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'acid' || measure === 'poison') {
      const shares = distribute(amount, ts.map((t) => t.w));
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        e.hp = clamp(e.hp - s * 0.6, 0, e.maxHp);
        if (measure === 'poison') e.burn = clamp(e.burn + s * 0.18, 0, 100);
        absorbed += s;
        hits.push(locusOf(e, locus.forward));
      });
      if (measure === 'acid' && amount - absorbed > 0) {
        absorbed += damageWalls(region, amount - absorbed, 0.9);
      }
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'fear' || measure === 'curse' || measure === 'corruption') {
      const shares = distribute(amount, ts.map((t) => t.w));
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        const f0 = e.fear;
        e.fear = clamp(e.fear + signed * s * 0.025, 0, 1);
        if ((measure === 'curse' || measure === 'corruption') && signed > 0) {
          e.hp = clamp(e.hp - s * 0.35, 0, e.maxHp);
        }
        absorbed += Math.max(Math.abs(e.fear - f0) * 40, s * 0.75);
        hits.push(locusOf(e, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'radiance' || measure === 'mana' || measure === 'spirit') {
      const shares = distribute(amount, ts.map((t) => t.w));
      ts.forEach(({ e }, i) => {
        const s = shares[i]!;
        if (e.team === 1) {
          e.fear = Math.max(0, e.fear - s * 0.02);
          e.hp = clamp(e.hp + s * 0.25, 0, e.maxHp);
        } else {
          e.hp = clamp(e.hp - s * 0.35, 0, e.maxHp);
          if (measure === 'radiance') e.burn = clamp(e.burn + s * 0.2, 0, 100);
        }
        absorbed += s * 0.85;
        hits.push(locusOf(e, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    // Pure social/occult measures not native to RPG dissipate honestly as unhandled.
    return { absorbed: 0 };
  };

  const applyModulate: SpatialWorldDriver['applyModulate'] = (
    kind,
    _measure,
    strength,
    region,
  ) => {
    const k = Math.round(kind);
    const affected = targetsIn(region, 0).map((t) => t.e);
    const handle = nextHandle++;

    let factor = 1;
    if (k === MOD_KIND.HASTE) {
      factor = strength >= 0 ? 1 + strength : Math.max(0.2, 1 + strength * 0.65);
    } else if (k === MOD_KIND.FRICTION) {
      factor = clamp(1 - Math.abs(strength) * 0.45, 0.15, 1);
    } else if (k === MOD_KIND.GRAVITY) {
      factor = clamp(1 - strength * 0.3, 0.25, 2.5);
    } else if (k === MOD_KIND.SHIELD || k === MOD_KIND.WARD_SEAL) {
      factor = 1.05;
    } else {
      return null;
    }

    for (const e of affected) {
      e.haste.set(handle, factor);
    }
    mods.set(handle, { entities: affected });
    return { handle, costScale: Math.max(1, affected.length) };
  };

  const revokeModulate: SpatialWorldDriver['revokeModulate'] = (handle) => {
    const mod = mods.get(handle);
    if (!mod) return;
    for (const e of mod.entities) {
      e.haste.delete(handle);
    }
    mods.delete(handle);
  };

  const senseCondition: SpatialWorldDriver['senseCondition'] = (
    kind,
    radius,
    threshold,
    locus,
  ) => {
    const k = Math.round(kind);
    const alive = world.alive();

    // If locus specifies an exact struck entity (from carrier contact), inspect it first.
    const candidates: Entity[] = [];
    if (locus.entityId !== undefined) {
      const exact = alive.find((e) => String(e.id) === locus.entityId);
      if (exact) candidates.push(exact);
    }
    if (candidates.length === 0) {
      for (const e of alive) {
        if (locus.sourceId !== undefined && String(e.id) === locus.sourceId) continue;
        const p = posOf(e);
        if (Math.hypot(p[0] - locus.pos[0], p[1] - locus.pos[1]) <= radius + e.radius * TILE) {
          candidates.push(e);
        }
      }
    }

    const hits: SpatialLocusData[] = [];
    let intensity = 0;

    for (const e of candidates) {
      let score = 0;
      switch (k) {
        case SENSOR_KIND.PROXIMITY:
          if (e.team === 2 || (locus.sourceId !== undefined && String(e.id) !== locus.sourceId)) {
            score = 1;
          }
          break;
        case SENSOR_KIND.WET:
        case SENSOR_KIND.BLOODY:
        case SENSOR_KIND.OILED:
        case SENSOR_KIND.SLIMED:
          score = e.wet + (world.isWater(e.x, e.y) ? 2 : 0);
          break;
        case SENSOR_KIND.BURNING:
          score = e.burn;
          break;
        case SENSOR_KIND.FROZEN:
          score = e.frost;
          break;
        case SENSOR_KIND.POISONED:
          score = e.burn + (e.hp < e.maxHp ? 2 : 0);
          break;
        case SENSOR_KIND.LOW_HP:
          score = e.hp < e.maxHp * 0.5 ? (e.maxHp - e.hp) / Math.max(1, e.maxHp) * 100 : 0;
          break;
        default:
          score = e.team === 2 ? 1 : 0;
          break;
      }
      if (score > 0) {
        intensity += score;
        hits.push(locusOf(e, locus.forward));
      }
    }

    const effThreshold =
      k === SENSOR_KIND.PROXIMITY
        ? Math.min(threshold, 1)
        : k === SENSOR_KIND.WET
          ? Math.min(threshold, 0.5)
          : Math.max(0.5, threshold);
    return { triggered: intensity >= effThreshold, intensity, hits };
  };

  return {
    name: 'rpg',
    dims: 2,
    gravity: [0, 0, 0],
    up: UP,
    nativeMeasures: RPG_NATIVE_MEASURES,
    nativeConcepts: ALL_SPATIAL_CONCEPTS,
    step: (dt) => world.step(dt),
    probe,
    locate,
    deliverMeasure,
    applyModulate,
    revokeModulate,
    senseCondition,
  };
}
