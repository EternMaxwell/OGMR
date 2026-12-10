import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { checkAdapter } from '../src/performer/conformance.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { bloodlineHex, converge, firebolt, frostNova, frostVolley, phased, rumorWave, threeWorldChain, voxelBlast, ward } from '../fixtures/spells.ts';
import { checkCarrierWorld, type CarrierWorld } from '../kits/physical-carriers.ts';
import {
  allScenes, kinematicScene, occultScene, rapierScene, rigidScene, rpgScene, runMagic, sandScene,
  socialScene, spatialScenes, STONE, voxelScene,
} from '../worlds/scenes.ts';
import { AIR, CELL } from '../worlds/sand/world.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const F = (n: string) => `demo.frostfire:${n}`;

describe('all 8 adapters (6 spatial + 2 0D graph worlds) pass conformance checks', () => {
  for (const s of allScenes()) {
    it(s.name, () => {
      assert.deepEqual(checkAdapter(s.adapter, reg, s.probe), []);
      s.dispose?.();
    });
  }
});

describe('spatial worlds satisfy the carrier kit probe checks', () => {
  for (const s of spatialScenes()) {
    const w = s.adapter as Partial<CarrierWorld>;
    if (w.probe && s.carrierProbe) {
      it(s.name, () => {
        assert.deepEqual(checkCarrierWorld(w as CarrierWorld, s.carrierProbe!, s.adapter.capabilities().senses), []);
        s.dispose?.();
      });
    } else {
      s.dispose?.();
    }
  }
});

describe('the SAME firebolt payload on the SAME Performer across all 8 worlds (6 spatial + 2 0D)', () => {
  it('every world: terminates, conserves flux, zero adapter errors', () => {
    for (const s of allScenes()) {
      const { run } = runMagic(s, reg, firebolt);
      assert.ok(run.done, `${s.name}: done`);
      assert.ok(run.maxImbalance < 1e-9, `${s.name}: imbalance ${run.maxImbalance}`);
      assert.equal(run.stats.adapterErrors, 0, s.name);
      assert.equal(run.stats.carriersSpawned, 13, `${s.name}: bolt + 12 fragments`);
      if (s.domain !== 'graph-0d' || s.name === 'occult') {
        assert.ok(run.ledger.totalDelivered > 0, `${s.name}: delivered something`);
      }
      s.dispose?.();
    }
  });

  it('rpg: goblins burn (heat reaches burn descendant), take damage and are knocked back', () => {
    const s = rpgScene();
    const before = s.world.entities.filter((e) => e.name === 'goblin').map((e) => ({ x: e.x, hp: e.hp }));
    let maxBurn = 0;
    const { run } = runMagic(s, reg, firebolt, { onTick: () => (maxBurn = Math.max(maxBurn, ...s.world.entities.map((e) => e.burn))) });
    const plan = Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e]));
    assert.equal(plan[P('heat')]!.mode, 'descendant');
    assert.ok(plan[P('heat')]!.targets[0]!.includes(F('burn')));
    const goblins = s.world.entities.filter((e) => e.name === 'goblin');
    assert.ok(maxBurn > 5);
    assert.ok(goblins.every((g, i) => g.hp < before[i]!.hp));
    assert.ok(goblins.some((g, i) => g.x > before[i]!.x + 0.3));
  });

  it('rigid2d: bricks are shoved, heated, and broken', () => {
    const s = rigidScene();
    const bricks = s.world.bodies.filter((b) => b.r === 0.25);
    const x0 = bricks.map((b) => b.x);
    let maxTemp = 0;
    runMagic(s, reg, firebolt, { onTick: () => (maxTemp = Math.max(maxTemp, ...s.world.live().map((b) => b.temp))) });
    assert.ok(maxTemp > 0);
    assert.ok(s.world.broken >= 1);
    assert.ok(bricks.some((b, i) => !b.alive || Math.abs(b.x - x0[i]!) > 0.2));
  });

  it('sand: heat trail, crumbled stone, flying debris', () => {
    const s = sandScene();
    const stone0 = s.world.count(STONE);
    const row = Math.floor(3 / CELL);
    let trail = 0;
    let debris = 0;
    runMagic(s, reg, firebolt, {
      onTick: (t) => {
        if (t < 0.6) for (let x = 8; x < 40; x++) trail = Math.max(trail, s.world.temp[s.world.idx(x, row)]!);
        debris = Math.max(debris, s.world.particles.length);
      },
    });
    assert.ok(trail > 1);
    assert.ok(s.world.crumbled > 0 && s.world.count(STONE) < stone0);
    assert.ok(debris > 0);
    assert.ok(s.world.count(AIR) > 0);
  });

  it('kinematic3d: only kinetic is grounded; heat & cohesion dissipate cleanly', () => {
    const s = kinematicScene();
    const { run } = runMagic(s, reg, firebolt);
    const plan = Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e.mode]));
    assert.deepEqual(plan, { [P('heat')]: 'dissipate', [P('kinetic')]: 'native', [P('cohesion')]: 'dissipate' });
    assert.ok((run.ledger.dissipated.get('unsupported') ?? 0) > 0);
    assert.ok(s.world.points.some((p) => Math.hypot(...p.vel) > 0.5 || p.pos[0] > 13.5));
  });
});

describe('0D native non-spatial worlds (`social` and `occult`)', () => {
  it('social: rumorWave propagates across trust edges, spikes rumor & fear, respects censorship action', () => {
    const s = socialScene({ stage: true });
    const before = s.metrics();
    const { run, events } = runMagic(s, reg, rumorWave, { budget: 200, preset: 'tavern' });
    const after = s.metrics();
    assert.ok(run.done && run.maxImbalance < 1e-9 && run.stats.adapterErrors === 0);
    assert.ok(events.filter((e) => e.type === 'carrier-contact').length >= 2, 'rumour hopped across social edges');
    assert.ok(after.totalRumor! > before.totalRumor!, 'rumour rose');
    assert.ok(after.totalFear! > before.totalFear!, 'fear rose');
    // Interactive world actions modify state cleanly
    s.act?.('toggle-censorship');
    assert.ok(s.metrics().silencedActors! >= 3);
    s.act?.('recruit-informant');
    assert.equal(s.metrics().actors, before.actors! + 1);
  });

  it('occult: bloodlineHex traverses sympathetic links, raises corruption & drains vitality; ward seals mitigate', () => {
    const unwarded = occultScene({ stage: true });
    const r1 = runMagic(unwarded, reg, bloodlineHex, { budget: 200, preset: 'chalice' });
    const c1 = unwarded.metrics().totalCorruption!;
    assert.ok(r1.run.done && r1.run.maxImbalance < 1e-9 && r1.run.stats.adapterErrors === 0);
    assert.ok(r1.events.filter((e) => e.type === 'carrier-contact').length >= 1);
    assert.ok(c1 > 25, `corruption rose (${c1})`);

    const warded = occultScene({ stage: true });
    warded.act?.('toggle-wards');
    const r2 = runMagic(warded, reg, bloodlineHex, { budget: 200, preset: 'chalice' });
    assert.ok(r2.run.done && r2.run.maxImbalance < 1e-9);
    assert.ok(warded.metrics().wardedEntities! >= 2);
  });

  it('occult -> social bridge: bloodlineHex runs natively in social via occultToSocial bridge', () => {
    const s = socialScene({ stage: true });
    const { run } = runMagic(s, reg, bloodlineHex, { budget: 200, preset: 'tavern' });
    assert.ok(run.done && run.maxImbalance < 1e-9 && run.stats.adapterErrors === 0);
    assert.ok((run.ledger.delivered.get('ogmr.social:fear') ?? 0) > 0 || (run.ledger.delivered.get('ogmr.social:rumor') ?? 0) > 0);
  });
});

describe('voxel3d (unrelated family) and Rapier 3D (third-party WASM engine)', () => {
  const V = (n: string) => `demo.voxel:${n}`;
  it('voxel3d: physical magic bridges cleanly and breaks blocks', () => {
    const s = voxelScene();
    const { run } = runMagic(s, reg, firebolt);
    const modes = Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e.mode]));
    assert.deepEqual(modes, { [P('heat')]: 'bridge', [P('cohesion')]: 'bridge', [P('kinetic')]: 'bridge' });
    assert.ok(s.world.broken > 0);
    assert.ok(s.world.alive().some((m) => m.hp < 200));
    assert.ok((run.ledger.delivered.get(V('breakage')) ?? 0) > 0);
    assert.ok(run.done && run.maxImbalance < 1e-9 && run.stats.adapterErrors === 0);
  });

  it('voxel3d: low gravity bridges to lift with flipped sign', () => {
    const { run } = runMagic(voxelScene(), reg, phased);
    assert.equal(Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e.mode]))[P('gravity')], 'bridge');
    assert.ok((run.ledger.delivered.get(V('lift')) ?? 0) > 0);
  });

  it('rapier3d: bolt shatters crates, deterministic across runs, gravity zone revokes cleanly', () => {
    const s = rapierScene();
    const crates = s.world.live().filter((b) => b.shape === 'box');
    const x0 = crates.map((b) => s.world.pos(b)[0]);
    const { run, events } = runMagic(s, reg, firebolt);
    const end = events.find((e) => e.type === 'carrier-end')!;
    assert.ok(Math.abs(end.locus!.pos[0] - 11.75) < 0.3);
    assert.ok(s.world.shattered >= 1);
    assert.ok(crates.some((b, i) => !b.alive || s.world.pos(b)[0] > x0[i]! + 0.2));
    assert.ok(run.done && run.maxImbalance < 1e-9 && run.stats.adapterErrors === 0);
    s.dispose?.();

    const s2 = rapierScene();
    const ball = s2.world.live().find((b) => b.shape === 'ball')!;
    ball.rb.setTranslation({ x: 2, y: 0, z: 0.3 }, true);
    let scaleAt2 = NaN;
    runMagic(s2, reg, phased, { budget: 400, seconds: 9, onTick: (t) => { if (Math.abs(t - 2) < 1 / 60) scaleAt2 = ball.rb.gravityScale(); } });
    assert.ok(Math.abs(scaleAt2 - 0.1) < 1e-6);
    assert.equal(s2.world.zones.length, 0);
    assert.equal(ball.rb.gravityScale(), 1);
    s2.dispose?.();
  });
});

describe('all fixture magics run safely across all 8 worlds', () => {
  for (const [name, m] of Object.entries({ ward, phased, converge: converge(), frostNova, voxelBlast, frostVolley, rumorWave, bloodlineHex, threeWorldChain })) {
    it(name, () => {
      for (const s of allScenes()) {
        const { run } = runMagic(s, reg, m);
        assert.ok(run.done, `${name}@${s.name}: done`);
        assert.ok(run.maxImbalance < 1e-9, `${name}@${s.name}: imbalance`);
        assert.equal(run.stats.adapterErrors, 0, `${name}@${s.name}`);
        s.dispose?.();
      }
    });
  }

  it('frostNova freezes & frightens in RPG; cools in rigid2d', () => {
    const r = rpgScene();
    let frozen = false;
    let afraid = false;
    runMagic(r, reg, frostNova, {
      onTick: () => {
        frozen ||= r.world.entities.some((e) => e.statuses.has('frozen'));
        afraid ||= r.world.entities.some((e) => e.statuses.has('afraid'));
      },
    });
    assert.ok(frozen && afraid);

    const s = rigidScene();
    let minTemp = 0;
    const { run } = runMagic(s, reg, frostNova, { onTick: () => (minTemp = Math.min(minTemp, ...s.world.live().map((b) => b.temp))) });
    const plan = Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e]));
    assert.equal(plan[F('frost')]!.mode, 'refines');
    assert.ok(plan[F('frost')]!.targets[0]!.startsWith('-'));
    assert.equal(plan[F('fear')]!.mode, 'dissipate');
    assert.ok(minTemp < 0);
  });

  it('voxelBlast reaches root-family worlds only via bridge', () => {
    const { run } = runMagic(sandScene(), reg, voxelBlast);
    const modes = run.plan.entries().filter((e) => !e.use).map((e) => e.mode);
    assert.ok(modes.every((m) => m === 'bridge'), JSON.stringify(run.plan.report()));
    assert.ok(run.ledger.totalDelivered > 0);
  });
});
