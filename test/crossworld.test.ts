import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { checkAdapter } from '../src/performer/conformance.ts';
import { checkCarrierWorld, type CarrierWorld } from '../lexicons/physical-carriers.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { converge, firebolt, frostNova, frostVolley, phased, voxelBlast, ward } from '../fixtures/spells.ts';
import { allScenes, kinematicScene, rapierScene, rigidScene, rpgScene, runMagic, sandScene, STONE, voxelScene } from '../worlds/scenes.ts';
import { AIR, CELL } from '../worlds/sand/world.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const F = (n: string) => `demo.frostfire:${n}`;

describe('adapters pass the conformance checks', () => {
  for (const s of allScenes()) it(s.name, () => assert.deepEqual(checkAdapter(s.adapter, reg, s.probe), []));
});

describe('worlds give the carrier kit what it needs (its own checks, outside the port)', () => {
  for (const s of allScenes()) {
    const w = s.adapter as Partial<CarrierWorld>;
    if (w.probe) it(s.name, () => assert.deepEqual(checkCarrierWorld(w as CarrierWorld, s.probe, s.adapter.capabilities().senses), []));
  }
});

describe('the SAME firebolt payload on the SAME Performer across six worlds', () => {
  it('every world: terminates, conserves energy, no adapter errors', () => {
    for (const s of allScenes()) {
      const { run } = runMagic(s, reg, firebolt);
      assert.ok(run.done, `${s.name}: done`);
      assert.ok(run.maxImbalance < 1e-9, `${s.name}: imbalance ${run.maxImbalance}`);
      assert.equal(run.stats.adapterErrors, 0, s.name);
      assert.equal(run.stats.carriersSpawned, 13, `${s.name}: bolt + 12 fragments`);
      assert.ok(run.ledger.totalDelivered > 0, `${s.name}: delivered something`);
      s.dispose?.();
    }
  });

  it('rpg: goblins burn (heat reaches the burn descendant), take damage and are knocked back', () => {
    const s = rpgScene();
    const before = s.world.entities.filter((e) => e.name === 'goblin').map((e) => ({ x: e.x, hp: e.hp }));
    let maxBurn = 0;
    const { run } = runMagic(s, reg, firebolt, { onTick: () => (maxBurn = Math.max(maxBurn, ...s.world.entities.map((e) => e.burn))) });
    const plan = Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e]));
    assert.equal(plan[P('heat')]!.mode, 'descendant');
    assert.ok(plan[P('heat')]!.targets[0]!.includes(F('burn')));
    const goblins = s.world.entities.filter((e) => e.name === 'goblin');
    assert.ok(maxBurn > 5, `burning status reached (max burn ${maxBurn.toFixed(1)})`);
    assert.ok(goblins.every((g, i) => g.hp < before[i]!.hp), 'all goblins damaged');
    assert.ok(goblins.some((g, i) => g.x > before[i]!.x + 0.3), 'knocked back away from the caster side');
  });

  it('rigid2d: bricks are shoved, heated and broken', () => {
    const s = rigidScene();
    const bricks = s.world.bodies.filter((b) => b.r === 0.25);
    const x0 = bricks.map((b) => b.x);
    let maxTemp = 0;
    runMagic(s, reg, firebolt, { onTick: () => (maxTemp = Math.max(maxTemp, ...s.world.live().map((b) => b.temp))) });
    assert.ok(maxTemp > 0, 'heat absorbed by bodies');
    assert.ok(s.world.broken >= 1, `structures broke (${s.world.broken})`);
    assert.ok(bricks.some((b, i) => !b.alive || Math.abs(b.x - x0[i]!) > 0.2), 'tower disturbed');
  });

  it('sand: heat trail along the path, crumbled stone, flying debris', () => {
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
    assert.ok(trail > 1, `air along the trajectory heated (max dT ${trail.toFixed(1)})`);
    assert.ok(s.world.crumbled > 0 && s.world.count(STONE) < stone0, `stone crumbled (${s.world.crumbled})`);
    assert.ok(debris > 0, 'loose matter thrown as particles');
    assert.ok(s.world.count(AIR) > 0);
  });

  it('kinematic3d: only kinetic is grounded; heat and cohesion degrade to a reported dissipation', () => {
    const s = kinematicScene();
    const { run } = runMagic(s, reg, firebolt);
    const plan = Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e.mode]));
    assert.deepEqual(plan, { [P('heat')]: 'dissipate', [P('kinetic')]: 'native', [P('cohesion')]: 'dissipate' });
    assert.ok((run.ledger.dissipated.get('unsupported') ?? 0) > 0);
    assert.ok(s.world.points.some((p) => Math.hypot(...p.vel) > 0.5 || p.pos[0] > 13.5), 'points shoved');
  });
});

describe('a world grounded in another lexicon family (voxel), reached through a bridge', () => {
  const V = (n: string) => `demo.voxel:${n}`;
  it('voxel3d: physical magic arrives only through the physical -> voxel bridge and breaks blocks', () => {
    const s = voxelScene();
    const { run } = runMagic(s, reg, firebolt);
    const modes = Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e.mode]));
    assert.deepEqual(modes, { [P('heat')]: 'bridge', [P('cohesion')]: 'bridge', [P('kinetic')]: 'bridge' });
    assert.ok(s.world.broken > 0, `blocks broken (${s.world.broken})`);
    assert.ok(s.world.alive().some((m) => m.hp < 200), 'mobs hurt');
    assert.ok((run.ledger.delivered.get(V('breakage')) ?? 0) > 0);
    assert.ok(run.done && run.maxImbalance < 1e-9 && run.stats.adapterErrors === 0);
  });

  it('voxel3d: low gravity becomes the native lift modifier through the bridge (sign flipped)', () => {
    const { run } = runMagic(voxelScene(), reg, phased);
    assert.equal(Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e.mode]))[P('gravity')], 'bridge');
    assert.ok((run.ledger.delivered.get(V('lift')) ?? 0) > 0);
  });
});

describe('a real third-party engine (Rapier 3D) behind the same thin port', () => {
  it('rapier3d: the bolt hits the crate wall; crates shatter in the engine and are thrown; heat has nowhere to go', () => {
    const s = rapierScene();
    const crates = s.world.live().filter((b) => b.shape === 'box');
    const x0 = crates.map((b) => s.world.pos(b)[0]);
    const { run, events } = runMagic(s, reg, firebolt);
    const plan = Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e.mode]));
    assert.deepEqual(plan, { [P('heat')]: 'dissipate', [P('kinetic')]: 'native', [P('cohesion')]: 'native' });
    const end = events.find((e) => e.type === 'carrier-end')!;
    assert.ok(Math.abs(end.pos![0] - 11.75) < 0.3, `contact at the wall face (x=${end.pos![0].toFixed(2)})`);
    assert.ok(s.world.shattered >= 1, `crates shattered (${s.world.shattered})`);
    assert.ok(crates.some((b, i) => !b.alive || s.world.pos(b)[0] > x0[i]! + 0.2), 'wall knocked back');
    assert.ok(run.done && run.maxImbalance < 1e-9 && run.stats.adapterErrors === 0);
    s.dispose?.();
  });

  it('rapier3d: deterministic for the same inputs (32-bit engine, same platform)', () => {
    const go = () => {
      const s = rapierScene();
      const { run } = runMagic(s, reg, firebolt, { seconds: 4 });
      const state = JSON.stringify({ d: [...run.ledger.delivered], bodies: s.world.live().map((b) => [...s.world.pos(b), ...s.world.vel(b)]) });
      s.dispose?.();
      return state;
    };
    assert.equal(go(), go());
  });

  it('rapier3d: low gravity is a native engine zone, restored exactly when the phase ends', () => {
    const s = rapierScene();
    const ball = s.world.live().find((b) => b.shape === 'ball')!;
    // phased is cast at the scene origin; move the ball into its 5 m zone first.
    ball.rb.setTranslation({ x: 2, y: 0, z: 0.3 }, true);
    let scaleAt2 = NaN;
    runMagic(s, reg, phased, { budget: 400, seconds: 9, onTick: (t) => { if (Math.abs(t - 2) < 1 / 60) scaleAt2 = ball.rb.gravityScale(); } });
    assert.ok(Math.abs(scaleAt2 - 0.1) < 1e-6, `gravity scale during the phase: ${scaleAt2}`);
    assert.equal(s.world.zones.length, 0, 'zone revoked');
    assert.equal(ball.rb.gravityScale(), 1);
    s.dispose?.();
  });
});

describe('other stress magics run everywhere with graceful degradation', () => {
  for (const [name, m] of Object.entries({ ward, phased, converge: converge(), frostNova, voxelBlast, frostVolley })) {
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

  it('frostNova in the RPG freezes and frightens; in rigid2d frost becomes cooling and fear dissipates', () => {
    const r = rpgScene();
    let frozen = false;
    let afraid = false;
    runMagic(r, reg, frostNova, {
      onTick: () => {
        frozen ||= r.world.entities.some((e) => e.statuses.has('frozen'));
        afraid ||= r.world.entities.some((e) => e.statuses.has('afraid'));
      },
    });
    // The caster stands at the centre; goblins are 12 m away, so this nova reaches the caster only.
    assert.ok(frozen && afraid, 'statuses realised from lexicon predicates');

    const s = rigidScene();
    let minTemp = 0;
    const { run } = runMagic(s, reg, frostNova, { onTick: () => (minTemp = Math.min(minTemp, ...s.world.live().map((b) => b.temp))) });
    const plan = Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e]));
    assert.equal(plan[F('frost')]!.mode, 'refines');
    assert.ok(plan[F('frost')]!.targets[0]!.startsWith('-'), 'negative heat');
    assert.equal(plan[F('fear')]!.mode, 'dissipate');
    assert.ok(minTemp < 0, 'bodies cooled');
  });

  it('voxelBlast reaches root-family worlds only through the explicit bridge', () => {
    const { run } = runMagic(sandScene(), reg, voxelBlast);
    const modes = run.plan.entries().filter((e) => !e.use).map((e) => e.mode);
    assert.ok(modes.every((m) => m === 'bridge'), JSON.stringify(run.plan.report()));
    assert.ok(run.ledger.totalDelivered > 0);
  });
});
