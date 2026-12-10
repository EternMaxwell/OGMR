/**
 * Comprehensive multi-layer regression & stress-test suite locking down every defect uncovered
 * by the full-corpus semantic audit, 4-way parallel browser audit, and compound stress suite:
 *
 * 1. Core Performer & Format (moving-carrier port tracking, moving `modulate` auras + `host-ended`,
 *    instant `duration = 0` gates & `contact < end` causal ordering, `entry + join:'all'` sync,
 *    multi-wave `join:'all'`, exponential cascade safety limits + mid-flight `cancel()`, and
 *    maximal 1+4 Route 2 Spell tensor/token codec round-trips).
 * 2. Concept & Scope Resolution (sign-matched grounded descendants, algebraic opposing-sign netting,
 *    4-hop family-guarded scope bridging, and 4-family diamond execution across all 8 worlds).
 * 3. Wand Compiler (0-mana root cards never prune to empty; zero 50% `sink` waste).
 * 4. World Adapters & Fixed Presets (Sand `totalHeat`, RPG non-self-hit directional cones/lines,
 *    Rapier `ping-pong` & `spiral` real trajectories, Voxel `-breakage` wall building & `Nuke`
 *    cratering, and semantic behaviour of `Deadly Heal`, `Circle of Stillness`, `Lightning Bolt`,
 *    `Black Hole with Death Trigger`, `Requirement - Projectile Spells`, `Giant Magic Missile`).
 * 5. Full 491-Preset Studio Catalogue Semantic Health Gate (strict validity, canonical Blueprint /
 *    Events index identity, zero wasted sink flux, zero unexpected dead presets).
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { call, ch, edge, emit, gate, inst, leafSpell, link, magic, modulate, port, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic, canonicalizeSpell } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { crossover, slerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec } from '../src/format/codec/tokens.ts';
import { pin } from '../src/format/compose.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import { resolveDelivery, resolveScope } from '../src/format/resolve.ts';
import type { Lexicon, Spell } from '../src/format/types.ts';
import { checkAdapter } from '../src/performer/conformance.ts';
import { Performer } from '../src/performer/performer.ts';
import { canonicalJson } from '../src/util/hash.ts';
import { nnlsRidge } from '../src/util/nnls.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { frostNova } from '../fixtures/spells.ts';
import { motion } from '../kits/physical-carriers.ts';
import { shapeDistance } from '../kits/physical-shapes.ts';
import { falloffWeight, resolveSpatialRegion, spatial, type SpatialLocus } from '../kits/spatial.ts';
import { composedMagic } from '../examples/composed.ts';
import { compileWand } from '../examples/wand/compiler.ts';
import { wandLexicon } from '../examples/wand/lexicon.ts';
import { WANDS } from '../examples/wand/wands.ts';
import { ENTRIES } from '../viz/catalogue.ts';
import { LiveSession } from '../viz/session.ts';
import {
  kinematicScene, rapierScene, rigidScene, rpgScene, runMagic, sandScene, SCENARIO_FACTORIES, socialScene, voxelScene,
  type Scene,
} from '../worlds/scenes.ts';
import { STONE as VOXEL_STONE } from '../worlds/voxel/world.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const W = (n: string) => `demo.wand:${n}`;
const F = (n: string) => `demo.frostfire:${n}`;
const V = (n: string) => `demo.voxel:${n}`;
const byId = (id: string) => {
  const e = ENTRIES.find((x) => x.id === id);
  assert.ok(e, `missing Studio preset '${id}'`);
  return e.magic();
};

// ============================================================================================
// 1. Core Performer & Format Regressions
// ============================================================================================
describe('regression 1 — core Performer & format invariants', () => {
  it('preserves live carrier attachment across Magic ports (`start -> port -> gate`) and stops on `host-ended`', () => {
    for (const id of [
      'composed:orbiting-turret-carrier',
      'noita:fireball-thrower',
      'noita:orbit-larpa',
      'noita-wand:homing-mist-fireball-thrower',
    ]) {
      const m = byId(id);
      const s = kinematicScene({ stage: true });
      const res = runMagic(s, reg, m, { budget: 300, seconds: 6, preset: 'open' });
      const fires = res.events.filter((e) => e.type === 'fire');
      const hostEnd = res.events.find((e) => e.type === 'carrier-end' && e.instance === 0);
      const xs = fires.map((f) => (f.locus as SpatialLocus).pos[0]!);
      assert.ok(fires.length >= 3, `${id}: expected >= 3 periodic gate fires, got ${fires.length}`);
      assert.ok(Math.max(...xs) - Math.min(...xs) > 3.0, `${id}: gate must follow moving carrier, xs=${xs.map((x) => x.toFixed(1))}`);
      assert.ok(hostEnd && fires.every((f) => f.t <= hostEnd.t + 0.05), `${id}: gate must stop when host carrier dies (hostEnd=${hostEnd?.t.toFixed(2)}s)`);
      assert.ok(res.run.maxImbalance < 1e-9, `${id}: flux conserved`);
      s.dispose?.();
    }
  });

  it('tracks live carrier locus on `start -> modulate` via `moveModifier` and revokes on `host-ended` across all spatial worlds', () => {
    const m = composedMagic('living-black-hole-cascade', reg);
    const checks: Array<{ name: string; create: () => Scene<SpatialLocus, any, unknown>; zoneX: (w: any) => number | null; zoneCount: (w: any) => number }> = [
      { name: 'sand', create: () => sandScene({ stage: true }), zoneX: (w) => (w.zones[0] ? w.zones[0].x * 0.25 : null), zoneCount: (w) => w.zones.length },
      { name: 'rigid2d', create: () => rigidScene({ stage: true }), zoneX: (w) => w.zones[0]?.x ?? null, zoneCount: (w) => w.zones.length },
      { name: 'rapier3d', create: () => rapierScene({ stage: true }), zoneX: (w) => w.zones[0]?.region.center[0] ?? null, zoneCount: (w) => w.zones.length },
    ];
    for (const c of checks) {
      const s = c.create();
      const p = new Performer({ registry: reg, adapter: s.adapter });
      const startX = (s.cast(300, 'open').locus as SpatialLocus).pos[0]!;
      const run = p.perform(m, s.cast(300, 'open'));
      let maxZoneX = startX;
      for (let k = 0; k < 180 && !run.done; k++) {
        p.tick(1 / 30);
        s.step(1 / 30);
        const zx = c.zoneX(s.world);
        if (zx !== null && zx > maxZoneX) maxZoneX = zx;
      }
      assert.ok(maxZoneX - startX > 2.0, `${c.name}: world zone must move with carrier (startX=${startX}, maxZoneX=${maxZoneX.toFixed(2)})`);
      assert.equal(c.zoneCount(s.world), 0, `${c.name}: zone revoked cleanly after carrier end`);
      assert.equal(run.stats.modifiersApplied, run.stats.modifiersRevoked, `${c.name}: zero leaked modifiers`);
      assert.ok(run.maxImbalance < 1e-9, `${c.name}: flux conserved`);
      s.dispose?.();
    }
  });

  it('evaluates instant `duration = 0` contact sense gates BEFORE sibling lethal `end` bursts (`contact < end`)', () => {
    // Even if the bolt's `end` burst carries enough cohesion damage (weight 0.7 @ budget 500)
    // to one-shot kill the wet goblin, the cross-port `contact` instant sense gate (weight 0.3)
    // MUST evaluate against the live wet goblin first and fire!
    const m = compileWand(['crit-on-wet', 'bolt']).magic;
    const s = rpgScene({ stage: true });
    const res = runMagic(s, reg, m, { budget: 500, seconds: 5 });
    const fires = res.events.filter((e) => e.type === 'fire');
    assert.equal(fires.length, 1, 'cross-port instant contact sense gate must fire before lethal end burst');
    assert.ok(res.run.maxImbalance < 1e-9);
    s.dispose?.();
  });

  it('synchronizes direct `magic.entry[j] > 0` inside `join: all` and supports multi-wave `join: all` re-triggering', () => {
    const mEntry = pin(
      projectMagic(
        magic(
          'ogmr.physical',
          [
            spell([propagate({ duration: 0.4, scope: spatial.ballistic({ speed: 10 }), modifiers: [motion.gravity(0)] }), port(0)], [edge(0, 'end', 1, 1)]),
            leafSpell(emit({ scope: spatial.sphere(2, 1), channels: [ch(P('heat'), 1)] })),
          ],
          { instances: [inst(0), inst(1, 'all', 1.0)], entry: [0.5, 0.5], links: [link(0, 0, 1)] },
        ),
        reg,
      ),
      reg,
    );
    const s1 = kinematicScene({ stage: true });
    const r1 = runMagic(s1, reg, mEntry, { budget: 200, seconds: 3, preset: 'open' });
    assert.equal(r1.events.filter((e) => e.type === 'activate' && e.instance === 1).length, 1, 'entry + link join:all fires exactly once');
    assert.ok(r1.run.maxImbalance < 1e-9);
    s1.dispose?.();

    const s2 = kinematicScene({ stage: true });
    const r2 = runMagic(s2, reg, composedMagic('multi-wave-resonance', reg), { budget: 300, seconds: 4, preset: 'open' });
    assert.ok(r2.events.filter((e) => e.type === 'join').length >= 3, 'multi-wave join:all re-triggers repeatedly');
    assert.equal(r2.events.filter((e) => e.type === 'join-timeout').length, 0);
    assert.ok(r2.run.maxImbalance < 1e-9);
    s2.dispose?.();
  });

  it('bounds exponential 8-stage cascades safely and revokes 100% of modifiers on mid-flight `cancel()` across all 8 worlds', () => {
    const s = rpgScene({ stage: true });
    const r = runMagic(s, reg, composedMagic('abyssal-8-stage-cascade', reg), { budget: 1000, seconds: 6 });
    assert.ok(r.run.done && r.run.stats.limitHits > 0 && r.run.stats.adapterErrors === 0 && r.run.maxImbalance < 1e-9);
    s.dispose?.();

    const mMod = pin(
      projectMagic(
        magic('ogmr.physical', [
          spell(
            [
              propagate({ duration: 4, count: 3, scope: spatial.ballistic({ speed: 8, spread: 0.4 }), modifiers: [motion.gravity(0)] }),
              modulate({ duration: 5, scope: spatial.sphere(4, 1), channels: [ch(P('gravity'), 1, -0.8)] }),
              emit({ duration: 4, scope: spatial.sphere(3, 1), channels: [ch(P('heat'), 0.5), ch(P('kinetic'), 0.5)] }),
            ],
            [edge(0, 'start', 1, 0.5), edge(0, 'start', 2, 0.5)],
          ),
        ]),
        reg,
      ),
      reg,
    );
    for (const fac of SCENARIO_FACTORIES) {
      const sc = fac.create({ stage: true });
      const p = new Performer({ registry: reg, adapter: sc.adapter });
      const run = p.perform(mMod, sc.cast(300));
      for (let k = 0; k < 15; k++) {
        p.tick(1 / 30);
        sc.step(1 / 30);
      }
      p.cancel(run);
      assert.equal(run.stats.modifiersApplied, run.stats.modifiersRevoked, `${fac.id}: cancel leaks no modifiers`);
      assert.ok(run.done && run.maxImbalance < 1e-9, `${fac.id}: cancel conserves flux`);
      sc.dispose?.();
    }
  });

  it('round-trips a maximal Route 2 atomic Spell (1 driver + 6 mods + 4 leaves + multi-event fan-in + onset) through Tensor & Token codecs', () => {
    const maxSpell: Spell = spell(
      [
        propagate({
          duration: 2.5, count: 3, perContact: 0.5,
          scope: spatial.ballistic({ speed: 22, spread: 0.25, fan: 0.5, bodyRadius: 0.15 }),
          modifiers: [motion.gravity(0.2), motion.bounce(3), motion.restitution(0.85), motion.pierce(2), motion.homing(1.5), motion.jitter(0.3)],
        }),
        emit({ duration: 2.5, scope: spatial.sphere(0.8, 1), channels: [ch(P('heat'), 1)] }),
        emit({ onset: 0.15, scope: spatial.sphere(2.2, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [ch(P('cohesion'), 0.6, -1), ch(P('kinetic'), 0.4)] }),
        emit({ onset: 0.4, scope: spatial.sphere(3.5, 0.8), channels: [ch(P('radiance'), 0.5), ch(P('heat'), 0.5)] }),
        port(0, 0.2),
      ],
      [
        edge(0, 'start', 1, 0.15),
        edge(0, 'contact', 2, 0.25),
        edge(0, 'end', 2, 0.25),
        edge(0, 'end', 3, 0.2),
        edge(0, 'expire', 4, 0.15),
      ],
    );
    const space = new ConceptSpace(reg, 'ogmr.physical');
    const decT = new TensorCodec(space).decode(new TensorCodec(space).encode(maxSpell, 'ogmr.physical'), 'ogmr.physical');
    const decK = new TokenCodec(space).decode(new TokenCodec(space).encode(maxSpell, 'ogmr.physical'), 'ogmr.physical');
    assert.equal(decT.nodes.length, 5);
    assert.equal(decT.edges.length, 5);
    assert.equal(decK.nodes.length, 5);
    assert.equal(decK.edges.length, 5);
  });
});

// ============================================================================================
// 2. Concept & Scope Resolution Regressions
// ============================================================================================
describe('regression 2 — concept & scope resolution invariants', () => {
  it('prefers sign-matched grounded descendants (`demo.wand:freeze` -> `+demo.frostfire:frost`, never `-burn`)', () => {
    const rpgCaps = rpgScene().adapter.capabilities();
    const rFreeze = resolveDelivery(reg, W('freeze'), rpgCaps.groundings.map((g) => g.concept));
    assert.equal(rFreeze.routes.length, 1);
    assert.equal(rFreeze.routes[0]!.target, F('frost'));
    assert.equal(rFreeze.routes[0]!.sign, 1);

    // Live check: Circle of Stillness freezes goblins in RPG 2D (`totalFrost > 0`).
    const rpg = rpgScene({ stage: true });
    runMagic(rpg, reg, byId('noita:circle-of-stillness'), { budget: 300, seconds: 5 });
    assert.ok((rpg.metrics().totalFrost as number) > 50, `Circle of Stillness must apply frost in RPG, got ${rpg.metrics().totalFrost}`);
  });

  it('nets opposing-sign routes algebraically (never emits +X and -X simultaneously or inflates efficiency)', () => {
    // Adversarial concept degrading into +heat(0.6) and liquid(0.4) where liquid degrades to -heat(0.3).
    const testLex: Lexicon = {
      format: 'ogmr-lexicon/0.7',
      id: 'test.conflict',
      version: '0.1.0',
      extends: ['ogmr.physical'],
      concepts: [{ kind: 'signal', name: 'steam-clash', cost: 0.01, degrade: [{ to: 'ogmr.physical:heat', weight: 0.6 }, { to: 'ogmr.physical:liquid', weight: 0.4 }] }],
    };
    const r2 = makeRegistry().add(testLex);
    const res = resolveDelivery(r2, 'test.conflict:steam-clash', [P('heat')]);
    assert.equal(res.routes.length, 1, 'opposing +heat and -heat must merge into one net route');
    assert.equal(res.routes[0]!.sign, 1);
    assert.ok(Math.abs(res.routes[0]!.weight - 0.48) < 1e-9, `expected net 0.6 - 0.12 = 0.48, got ${res.routes[0]!.weight}`);
    assert.ok(Math.abs(res.efficiency - 0.48) < 1e-9);

    // Every concept in demo.wand across ALL 8 worlds has unique targets (zero opposing-sign splits).
    for (const fac of SCENARIO_FACTORIES) {
      const sc = fac.create({ stage: false });
      const grounded = sc.adapter.capabilities().groundings.map((g) => g.concept);
      for (const c of wandLexicon.concepts) {
        if (c.kind === 'scope') continue;
        const rr = resolveDelivery(reg, W(c.name), grounded);
        const unique = new Set(rr.routes.map((x) => x.target));
        assert.equal(unique.size, rr.routes.length, `${fac.id} / ${c.name}: duplicate opposing-sign targets`);
      }
      sc.dispose?.();
    }
  });

  it('bridges scopes across up to 4 families (`demo.voxel` -> `ogmr.social`) without falling back to `default`', () => {
    const socScopes = socialScene().adapter.capabilities().scopes ?? [];
    const vol = resolveScope(reg, V('volume'), socScopes);
    const thr = resolveScope(reg, V('throw'), socScopes);
    assert.equal(vol.mode, 'bridge');
    assert.equal(vol.target, 'ogmr.social:hops');
    assert.equal(thr.mode, 'bridge');
    assert.equal(thr.target, 'ogmr.social:rumor-spread');
  });

  it('executes 4-family diamond `quad-family-convergence` cleanly across all 8 worlds', () => {
    const m = composedMagic('quad-family-convergence', reg);
    for (const fac of SCENARIO_FACTORIES) {
      const sc = fac.create({ stage: true });
      const res = runMagic(sc, reg, m, { budget: 400, seconds: 10 });
      assert.ok(res.run.done && res.run.maxImbalance < 1e-9 && res.run.stats.adapterErrors === 0, fac.id);
      assert.equal(res.events.filter((e) => e.type === 'join' && e.instance === 3).length, 1, `${fac.id}: join:all fires`);
      sc.dispose?.();
    }
  });
});

// ============================================================================================
// 3. Wand Compiler Regressions
// ============================================================================================
describe('regression 3 — wand compiler invariants', () => {
  it('preserves 0-mana root cards (`long-distance-luminous-drill`) with full entry flux and non-zero delivery', () => {
    const ld = compileWand(['long-distance', 'luminous-drill']).magic;
    const canon = canonicalizeMagic(ld, reg);
    assert.equal(canon.instances.length, 2, 'must not prune 0-mana root card to empty');
    assert.ok(canon.entry[0]! > 0.99);

    const sand = sandScene({ stage: true });
    const r = runMagic(sand, reg, canon, { budget: 300, seconds: 4 });
    assert.ok(r.run.ledger.totalDelivered > 20, `Long-Distance Luminous Drill must deliver flux, got ${r.run.ledger.totalDelivered}`);
    sand.dispose?.();
  });

  it('eliminates 50% `sink` waste across all 28 example wands and compiled God-Wands', () => {
    const rpg = rpgScene({ stage: true });
    for (const w of WANDS) {
      const m = compileWand(w.cards, w.spellsPerCast).magic;
      const r = runMagic(rpg, reg, m, { budget: 300, seconds: 5, preset: w.aim });
      const sink = (r.run.ledger.dissipated.get('sink') ?? 0) + (r.run.ledger.dissipated.get('entry-sink') ?? 0);
      assert.ok(sink < 1e-6, `wand:${w.id} wasted sink=${sink.toFixed(2)}/300`);
    }
    for (const id of ['noita-wand:double-trigger-freeze-chainsaw', 'noita-wand:divide4-explosive-bounce']) {
      const r = runMagic(rpg, reg, byId(id), { budget: 300, seconds: 5 });
      const sink = r.run.ledger.dissipated.get('sink') ?? 0;
      assert.ok(sink < 1e-6, `${id} wasted sink=${sink.toFixed(2)}/300`);
    }
  });
});

// ============================================================================================
// 4. World Adapter & Fixed Preset Regressions
// ============================================================================================
describe('regression 4 — world adapter & semantic preset invariants', () => {
  it('Sand 2D `totalHeat` tracks Celsius above ambient 0 (never Kelvin -293)', () => {
    for (const id of ['noita:circle-of-fire', 'noita:nuke']) {
      const sand = sandScene({ stage: true });
      runMagic(sand, reg, byId(id), { budget: 300, seconds: 4 });
      assert.ok((sand.metrics().totalHeat as number) > 100, `${id}: expected totalHeat > 100, got ${sand.metrics().totalHeat}`);
      sand.dispose?.();
    }
  });

  it('RPG 2D directional hostile cones/lines hit goblins without self-harming the caster', () => {
    const rpg1 = rpgScene({ stage: true });
    runMagic(rpg1, reg, byId('fear-shout'), { budget: 300, seconds: 2 });
    assert.ok((rpg1.metrics().totalFear as number) > 0, 'fear-shout must frighten goblins');
    const caster1 = (rpg1.world as { entities: Array<{ name: string; fear: number }> }).entities.find((e) => e.name === 'caster')!;
    assert.equal(caster1.fear, 0, 'directional hostile cone must not frighten caster');

    const rpg2 = rpgScene({ stage: true });
    const hpBefore = rpg2.metrics().goblinHp as number;
    const allyBefore = rpg2.metrics().allyHp as number;
    runMagic(rpg2, reg, byId('noita:lightning-bolt'), { budget: 300, seconds: 3 });
    assert.ok((rpg2.metrics().goblinHp as number) < hpBefore - 50, 'Lightning Bolt must damage goblins on contact');
    assert.equal(rpg2.metrics().allyHp, allyBefore, 'Lightning Bolt must not hit caster ally');
    const caster2 = (rpg2.world as { entities: Array<{ name: string; burn: number }> }).entities.find((e) => e.name === 'caster')!;
    assert.equal(caster2.burn, 0, 'Lightning Bolt start line must not burn caster');
  });

  it('Rapier 3D natively realises `demo.wand:ping-pong` oscillation and `demo.wand:spiral` helical trajectories', () => {
    const rap1 = rapierScene({ stage: true });
    const xs: number[] = [];
    const r1 = runMagic(rap1, reg, byId('noita:ping-pong-path'), {
      budget: 300, seconds: 3, preset: 'open',
      onTick: (_t, r) => {
        const c = r.view().carriers[0];
        if (c) xs.push((c.locus as SpatialLocus).pos[0]!);
      },
    });
    assert.ok(rap1.adapter.capabilities().aspects?.includes(W('ping-pong')));
    assert.ok(xs.some((x, i) => i > 2 && x < xs[i - 1]! - 0.05), 'ping-pong must reverse X travel direction');
    assert.ok(r1.run.maxImbalance < 1e-9);
    rap1.dispose?.();

    const rap2 = rapierScene({ stage: true });
    const ys: number[] = [];
    const r2 = runMagic(rap2, reg, byId('noita:spiral-arc'), {
      budget: 300, seconds: 3, preset: 'open',
      onTick: (_t, r) => {
        const c = r.view().carriers[0];
        if (c) ys.push((c.locus as SpatialLocus).pos[1]!);
      },
    });
    assert.ok(rap2.adapter.capabilities().aspects?.includes(W('spiral')));
    assert.ok(Math.max(...ys) - Math.min(...ys) > 0.5, 'spiral must sweep laterally');
    assert.ok(r2.run.maxImbalance < 1e-9);
    rap2.dispose?.();
  });

  it('Voxel 3D builds stone blocks on `Summon Wall` (`-breakage`) and breaks craters on `Nuke`', () => {
    const vox1 = voxelScene({ stage: true });
    const countStone = (w: { cells: Uint8Array }) => {
      let n = 0;
      for (let i = 0; i < w.cells.length; i++) if (w.cells[i] === VOXEL_STONE) n++;
      return n;
    };
    const before = countStone(vox1.world);
    const rWall = runMagic(vox1, reg, byId('noita:summon-wall'), { budget: 300, seconds: 2 });
    const after = countStone(vox1.world);
    assert.ok(after > before + 20 && rWall.run.ledger.totalDelivered > 5, `Summon Wall stone ${before} -> ${after}`);
    vox1.dispose?.();

    const vox2 = voxelScene({ stage: true });
    runMagic(vox2, reg, byId('noita:nuke'), { budget: 300, seconds: 5 });
    assert.ok((vox2.metrics().blocksBroken as number) >= 4, `Nuke must break voxels, got ${vox2.metrics().blocksBroken}`);
    vox2.dispose?.();
  });

  it('repaired Noita presets deliver intended semantics (`Deadly Heal`, `Black Hole w/ Death Trigger`, `Requirement - Projectile`, `Giant Magic Missile`)', () => {
    // Deadly Heal: stings AND then heals (+cohesion > 0)
    const rpg1 = rpgScene({ stage: true });
    const rdh = runMagic(rpg1, reg, byId('noita:deadly-heal'), { budget: 300, seconds: 5 });
    const posCoh = rdh.run.ledger.records.filter((r) => r.concept === P('cohesion') && r.sign > 0).reduce((s, r) => s + r.flux, 0);
    const negCoh = rdh.run.ledger.records.filter((r) => r.concept === P('cohesion') && r.sign < 0).reduce((s, r) => s + r.flux, 0);
    assert.ok(negCoh > 5 && posCoh > 5, `Deadly Heal must both sting (${negCoh.toFixed(1)}) and heal (${posCoh.toFixed(1)})`);

    // Black Hole with Death Trigger: erodes & damages goblins
    const rpg2 = rpgScene({ stage: true });
    const rbh = runMagic(rpg2, reg, byId('noita:black-hole-with-death-trigger'), { budget: 300, seconds: 6 });
    assert.ok((rpg2.metrics().goblinHp as number) < 1050 && rbh.run.ledger.totalDelivered > 100);

    // Requirement - Projectile Spells: senses kinetic motion and fires
    const rpg3 = rpgScene({ stage: true });
    const rrq = runMagic(rpg3, reg, byId('noita:requirement-projectile-spells'), { budget: 300, seconds: 6 });
    assert.ok(rrq.run.stats.fires >= 1 && rrq.run.ledger.totalDelivered > 5);

    // Giant Magic Missile: 3 channels, zero channel-sink
    const rpg4 = rpgScene({ stage: true });
    const rgm = runMagic(rpg4, reg, byId('noita:giant-magic-missile'), { budget: 300, seconds: 5 });
    assert.ok((rgm.run.ledger.dissipated.get('channel-sink') ?? 0) < 1e-6);
  });
});

// ============================================================================================
// 5. Full 491-Preset Studio Catalogue Semantic Health Gate
// ============================================================================================
describe(`regression 5 — full Studio catalogue (${ENTRIES.length} presets) semantic health gate`, () => {
  it('every Studio preset is strictly valid, pinned, canonical (zero Blueprint/Events index drift), and non-empty', () => {
    assert.ok(ENTRIES.length >= 491, `expected >= 491 presets, got ${ENTRIES.length}`);
    for (const e of ENTRIES) {
      const m = e.magic();
      assert.deepEqual(validateMagic(m, reg), [], `${e.id}: must pass strict validateMagic`);
      assert.ok(m.instances.length > 0, `${e.id}: must not prune to empty magic`);
      assert.equal(canonicalJson(m), canonicalJson(canonicalizeMagic(m, reg)), `${e.id}: must already be canonical so Blueprint node # matches Events`);
    }
  });

  it('zero unexpected sink waste or dead (0-delivery) presets across the entire 491-preset catalogue on home worlds', () => {
    // Only presets whose mechanics intentionally require melee positioning or external trigger state:
    const ALLOW_ZERO_AT_SPAWN = new Set<string>([
      'noita:chainsaw',           // 1.8m melee cone — requires stepping next to target/stone
      'social-panic-crackdown',   // reactive Watch gate at @watch — waits for incoming rumour
    ]);
    // Presets with intentionally unwired leaf ports or synthetic tensor interpolation sinks:
    const ALLOW_SINK = new Set<string>([
      'composed:fractal-reuse',   // intentionally shares 1 interior SpellDef across leaf instances
    ]);

    const dead: string[] = [];
    const sinky: string[] = [];
    for (const e of ENTRIES) {
      const m = e.magic();
      const lex = e.lexicon ?? 'ogmr.physical';
      const worldIds =
        lex === 'ogmr.social' ? ['social']
        : lex === 'ogmr.occult' ? ['occult']
        : lex === 'demo.voxel' ? ['voxel3d']
        : e.kind === 'noita:material' || /acid|water|oil|lava|blood|slime|cement|soil|sand|gold|sea of|touch of|black hole|drill|dig|chainsaw|nuke|earth/i.test(e.title)
          ? ['sand', 'rpg']
        : /buoyancy|gravity|stillness|field|bounce|orbit|wave|spiral|boomerang/i.test(e.title)
          ? ['rigid2d', 'rpg']
          : ['rpg', 'sand'];

      let bestDelivered = 0;
      let firstSink = 0;
      worldIds.forEach((wid, idx) => {
        const sc = SCENARIO_FACTORIES.find((f) => f.id === wid)!.create({ stage: true });
        const r = runMagic(sc, reg, m, { budget: 300, seconds: 25, preset: e.preset });
        assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, `${e.id}@${wid}`);
        if (r.run.ledger.totalDelivered > bestDelivered) bestDelivered = r.run.ledger.totalDelivered;
        if (idx === 0) {
          firstSink =
            (r.run.ledger.dissipated.get('sink') ?? 0) +
            (r.run.ledger.dissipated.get('relay-sink') ?? 0) +
            (r.run.ledger.dissipated.get('channel-sink') ?? 0) +
            (r.run.ledger.dissipated.get('entry-sink') ?? 0) +
            (r.run.ledger.dissipated.get('spell-entry-sink') ?? 0);
        }
        sc.dispose?.();
      });

      if (bestDelivered < 1e-6 && !ALLOW_ZERO_AT_SPAWN.has(e.id)) {
        dead.push(`${e.id} (${e.title})`);
      }
      if (firstSink > 15 && !e.id.startsWith('blend:') && !ALLOW_SINK.has(e.id)) {
        sinky.push(`${e.id} (sink=${firstSink.toFixed(1)})`);
      }
    }
    assert.deepEqual(dead, [], `unexpected 0-delivery presets: ${dead.join(', ')}`);
    assert.deepEqual(sinky, [], `unexpected high-sink presets: ${sinky.join(', ')}`);
  });
});

// ============================================================================================
// 6. Code Review & Clean-Room Hardening Regressions
// ============================================================================================
describe('regression 6 — code review & clean-room hardening invariants', () => {
  it('validateMagic still catches unprojected sibling fields and out-of-range call.onset alongside macro calls', () => {
    const F = (n: string) => `demo.frostfire:${n}`;
    const badSibling = pin({
      format: 'ogmr/0.8' as const,
      lexicon: 'demo.frostfire',
      defs: [{
        nodes: [
          call(F('burst')),
          { role: 'emit', onset: 999, duration: 0, channels: [{ concept: P('heat'), weight: 1, value: 1 }], aspects: [] },
        ],
        entry: [0.5, 0.5],
        edges: [],
      }],
      instances: [inst(0)],
      entry: [1],
      links: [],
    }, reg);
    assert.ok(validateMagic(badSibling, reg).some((e) => e.includes('not in projected form')), 'sibling onset=999 must not be masked by macro expansion');

    const badOnset = pin({
      format: 'ogmr/0.8' as const,
      lexicon: 'demo.frostfire',
      defs: [{ nodes: [call(F('burst'), {}, 999)], entry: [1], edges: [] }],
      instances: [inst(0)],
      entry: [1],
      links: [],
    }, reg);
    assert.ok(validateMagic(badOnset, reg).some((e) => e.includes('not in projected form')), 'out-of-range call.onset must be rejected');
  });

  it('canonicalizeSpell zeroes ghost entry weights < PRUNE_EPS and TensorCodec crossover/slerp edge cases are exact', () => {
    const space = new ConceptSpace(reg, 'ogmr.physical');
    const tc = new TensorCodec(space);
    const bolt = spell(
      [
        propagate({ duration: 1, scope: spatial.ballistic({ speed: 12 }) }),
        emit({ scope: spatial.sphere(2, 1), channels: [ch(P('heat'), 1)] }),
      ],
      [edge(0, 'end', 1, 1)],
    );
    const decoded = tc.decode(tc.encode(bolt, 'ogmr.physical'), 'ogmr.physical');
    assert.equal(decoded.entry[1], 0, 'fed leaf must have exact 0 entry (no 3e-7 ghost flux)');

    // crossover at slot=0 must copy entrySinkOff so crossing empty + full reproduces tc.decode(full) (not halved!)
    const empty = tc.encode({ nodes: [], entry: [], edges: [] }, 'ogmr.physical');
    const full = tc.encode(bolt, 'ogmr.physical');
    const crossed = crossover(tc, empty, full, 0);
    const decCross = tc.decode(crossed, 'ogmr.physical');
    assert.equal(canonicalJson(decCross), canonicalJson(tc.decode(full, 'ogmr.physical')));
    assert.ok((decCross.entry[0] ?? 0) > 0.999, `expected entry[0] ~ 1, got ${decCross.entry[0]}`);

    // slerp on antipodal vectors must stay finite (no NaN from 0/sin(pi))
    const negFull = Float64Array.from(full, (v) => -v);
    const mid = slerp(full, negFull, 0.5);
    assert.ok(Array.from(mid).every(Number.isFinite), 'antipodal slerp must return finite floats');
  });

  it('nnlsRidge converges cleanly on nearly-collinear columns and thresholdRange inherits refines senseRange', () => {
    const a = nnlsRidge([[1, 0], [1 + 1e-13, 1e-13], [0, 1]], [1, 0.5], 1e-6);
    assert.ok(a.every((x) => Number.isFinite(x) && x >= 0));
    assert.ok(Math.abs(a[0]! + a[1]! - 1) < 1e-3 && Math.abs(a[2]! - 0.5) < 1e-3);

    // A child signal refining a parent with explicit `senseRange` must inherit that `senseRange`!
    const tmp = makeRegistry().add({
      format: 'ogmr-lexicon/0.7',
      id: 'test.sense-inherit',
      version: '1',
      extends: ['ogmr.physical'],
      concepts: [{ kind: 'signal', name: 'dew', cost: 1, refines: { parent: 'ogmr.physical:liquid' } }],
    });
    const dewRange = tmp.thresholdRange('test.sense-inherit', 'test.sense-inherit:dew');
    const liqRange = tmp.thresholdRange('ogmr.physical', 'ogmr.physical:liquid');
    assert.deepEqual(dewRange, liqRange, 'child signal without own senseRange must inherit parent senseRange via refines');
  });

  it('homing locates targets in rigid2d, kinematic3d, and rapier3d', () => {
    for (const [name, sc] of [['rigid2d', rigidScene()], ['kinematic3d', kinematicScene()], ['rapier3d', rapierScene()]] as const) {
      try {
        const cast = sc.cast(100);
        const locus = cast.locus as SpatialLocus;
        const reg2 = resolveSpatialRegion(locus, spatial.sphere(20, 0), [], 0, 0, name === 'rigid2d' ? 2 : 3);
        const hit = (sc.adapter as unknown as { locate: (q: { concept: string; region: typeof reg2 }) => unknown }).locate({ concept: P('creature'), region: reg2 });
        assert.ok(hit !== null, `${name}: locate(ogmr.physical:creature) must find a target for homing`);
      } finally {
        sc.dispose?.();
      }
    }
  });

  it('VoxelAdapter cools blocks on negative thermal (frostNova) without heating, igniting, or harming mobs', () => {
    const sc = voxelScene();
    const hpBefore = sc.world.mobs.reduce((s, m) => s + m.hp, 0);
    const r = runMagic(sc, reg, frostNova, { budget: 300, seconds: 2 });
    assert.ok(r.run.done && r.run.maxImbalance < 1e-9);
    const totalHeat = sc.world.heat.reduce((s, h) => s + h, 0);
    const hpAfter = sc.world.mobs.reduce((s, m) => s + m.hp, 0);
    assert.ok(totalHeat < 0, `expected negative thermal cooling (< 0), got totalHeat=${totalHeat}`);
    assert.equal(sc.world.burned, 0, 'frost must never ignite wood blocks');
    assert.equal(hpAfter, hpBefore, 'frost cooling must not burn mobs');
  });

  it('compileWand preserves trigger payloads across formation cloning (bifurcated + spark-trigger + bomb)', () => {
    const res = compileWand(['bifurcated', 'spark-trigger', 'bomb']);
    assert.deepEqual(validateMagic(res.magic, reg), []);
    const c = canonicalizeMagic(res.magic, reg);
    assert.ok(c.links.length >= 2, `expected >= 2 trigger links for bifurcated spark-trigger+bomb, got ${c.links.length}`);
    assert.ok(c.instances.length >= 4, `expected >= 4 instances (2 spark-triggers + 2 bombs), got ${c.instances.length}`);
    assert.ok(c.links.every((l) => l.weight > 0.5), 'every trigger port link must carry payload weight');
  });

  it('shapeDistance accepts outer half of shell scope with positive falloff, and LiveSession records t=0 ripples', () => {
    const locus: SpatialLocus = { pos: [0, 0, 0], vel: [0, 0, 0], forward: [1, 0, 0], normal: [0, 0, 1] };
    const r = resolveSpatialRegion(locus, spatial.shell(4, 1, 1), [], 0, 0, 3);
    const dOuter = shapeDistance(r, [4.35, 0, 0]);
    assert.ok(dOuter >= 0, `outer half point (4.35) must be inside shell(radius=4, width=1), got ${dOuter}`);
    assert.ok(falloffWeight(dOuter, r.radius, r.falloff) > 0.5, 'outer half of shell must receive positive falloff weight');

    const sess = new LiveSession('test-t0', reg, 'rpg');
    try {
      const burst = magic('ogmr.physical', [leafSpell(emit({ scope: spatial.sphere(2, 1), channels: [ch(P('heat'), 1)] }))]);
      const out = sess.cast(burst, { budget: 100 });
      assert.equal(out.ok, true);
      const frame = sess.buildFrame();
      assert.ok(frame.ripples.length >= 1, 't=0 instant emit must emit a visible ripple');
    } finally {
      sess.dispose();
    }
  });

  it('expanded checkAdapter conformance (incl. moveModifier, evolveLocus, mergeLoci) passes on all 8 worlds', () => {
    for (const sf of SCENARIO_FACTORIES) {
      const sc = sf.create({ stage: true, seed: 1 });
      try {
        assert.deepEqual(checkAdapter(sc.adapter, reg, sc.probe), [], `${sf.id} failed checkAdapter`);
      } finally {
        sc.dispose?.();
      }
    }
  });
});
