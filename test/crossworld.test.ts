import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { checkAdapter } from '../src/performer/conformance.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { converge, firebolt, frostNova, phased, voxelBlast, ward } from '../fixtures/spells.ts';
import { allScenes, kinematicScene, rigidScene, rpgScene, runMagic, sandScene, STONE } from '../worlds/scenes.ts';
import { AIR, CELL } from '../worlds/sand/world.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const F = (n: string) => `demo.frostfire:${n}`;

describe('adapters pass the conformance checks', () => {
  for (const s of allScenes()) it(s.name, () => assert.deepEqual(checkAdapter(s.adapter, reg, s.probe), []));
});

describe('the SAME firebolt payload on the SAME Performer across four worlds', () => {
  it('every world: terminates, conserves energy, no adapter errors', () => {
    for (const s of allScenes()) {
      const { run } = runMagic(s, reg, firebolt);
      assert.ok(run.done, `${s.name}: done`);
      assert.ok(run.maxImbalance < 1e-9, `${s.name}: imbalance ${run.maxImbalance}`);
      assert.equal(run.stats.adapterErrors, 0, s.name);
      assert.equal(run.stats.carriersSpawned, 13, `${s.name}: bolt + 12 fragments`);
      assert.ok(run.ledger.totalDelivered > 0, `${s.name}: delivered something`);
    }
  });

  it('rpg: goblins burn (heat reaches the burn descendant), take damage and are knocked back', () => {
    const s = rpgScene();
    const before = s.world.entities.filter((e) => e.name === 'goblin').map((e) => ({ x: e.x, hp: e.hp }));
    let maxBurn = 0;
    const { run } = runMagic(s, reg, firebolt, { onTick: () => (maxBurn = Math.max(maxBurn, ...s.world.entities.map((e) => e.burn))) });
    const plan = Object.fromEntries(run.plan.entries().map((e) => [e.concept, e]));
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
    const plan = Object.fromEntries(run.plan.entries().map((e) => [e.concept, e.mode]));
    assert.deepEqual(plan, { [P('heat')]: 'dissipate', [P('kinetic')]: 'native', [P('cohesion')]: 'dissipate' });
    assert.ok((run.ledger.dissipated.get('unsupported') ?? 0) > 0);
    assert.ok(s.world.points.some((p) => Math.hypot(...p.vel) > 0.5 || p.pos[0] > 13.5), 'points shoved');
  });
});

describe('other stress magics run everywhere with graceful degradation', () => {
  for (const [name, m] of Object.entries({ ward, phased, converge: converge(), frostNova, voxelBlast })) {
    it(name, () => {
      for (const s of allScenes()) {
        const { run } = runMagic(s, reg, m);
        assert.ok(run.done, `${name}@${s.name}: done`);
        assert.ok(run.maxImbalance < 1e-9, `${name}@${s.name}: imbalance`);
        assert.equal(run.stats.adapterErrors, 0, `${name}@${s.name}`);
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
    const plan = Object.fromEntries(run.plan.entries().map((e) => [e.concept, e]));
    assert.equal(plan[F('frost')]!.mode, 'refines');
    assert.ok(plan[F('frost')]!.targets[0]!.startsWith('-'), 'negative heat');
    assert.equal(plan[F('fear')]!.mode, 'dissipate');
    assert.ok(minTemp < 0, 'bodies cooled');
  });

  it('voxelBlast reaches root-family worlds only through the explicit bridge', () => {
    const { run } = runMagic(sandScene(), reg, voxelBlast);
    const modes = run.plan.entries().map((e) => e.mode);
    assert.ok(modes.every((m) => m === 'bridge'), JSON.stringify(run.plan.report()));
    assert.ok(run.ledger.totalDelivered > 0);
  });
});
