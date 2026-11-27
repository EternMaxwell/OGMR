import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { carrier, ch, emit, magic, spell } from '../src/format/build.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import type { Adapter, Delivery } from '../src/performer/port.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { converge, firebolt, phased, ward } from '../fixtures/spells.ts';
import { rigidScene, runMagic, sandScene } from '../worlds/scenes.ts';
import { contentHash } from '../src/util/hash.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;

/** A recording adapter: a wall at x = 10, absorbs half of all heat, everything of kinetic. */
function mockAdapter(): Adapter & { log: Delivery[]; sensed: number } {
  const a: Adapter & { log: Delivery[]; sensed: number } = {
    log: [],
    sensed: 0,
    capabilities: () => ({
      name: 'mock', dims: 3, metersPerUnit: 1, gravity: [0, 0, 0],
      groundings: [{ concept: P('heat'), fidelity: 'native' }, { concept: P('kinetic'), fidelity: 'native' }], senses: [P('kinetic')],
    }),
    deliver(d) {
      a.log.push(d);
      return { absorbed: d.concept === P('heat') ? Math.abs(d.amount) / 2 : Math.abs(d.amount) };
    },
    sense: () => a.sensed,
    probe(from, to) {
      if (from[0] < 10 && to[0] >= 10) {
        const t = (10 - from[0]) / (to[0] - from[0]);
        return { point: [10, from[1] + (to[1] - from[1]) * t, from[2] + (to[2] - from[2]) * t], normal: [-1, 0, 0], t };
      }
      return null;
    },
  };
  return a;
}

const cast = { origin: [0, 0, 0] as const, forward: [1, 0, 0] as const, normal: [0, 0, 1] as const, budget: 1000 };

function drive(p: Performer, seconds: number, dt = 1 / 30, step?: (dt: number) => void): void {
  for (let t = 0; t < seconds; t += dt) {
    p.tick(dt);
    step?.(dt);
  }
}

describe('Performer: energy ledger and lifecycle', () => {
  it('conserves energy exactly: budget = delivered + dissipated (+ held while running)', () => {
    const ad = mockAdapter();
    const p = new Performer({ registry: reg, adapter: ad });
    const run = p.perform(firebolt, cast);
    drive(p, 5);
    assert.ok(run.done, 'magic terminates');
    assert.ok(run.maxImbalance < 1e-9, `imbalance ${run.maxImbalance}`);
    const total = run.ledger.totalDelivered + run.ledger.totalDissipated;
    assert.ok(Math.abs(total - 1000) < 1e-6, `${total}`);
    // Cohesion is not grounded by the mock: it is dissipated and reported as such.
    assert.ok((run.ledger.dissipated.get('unsupported') ?? 0) > 0);
    assert.ok((run.ledger.dissipated.get('unabsorbed') ?? 0) > 0, 'half the heat was not absorbed');
    // The explosion happens at the wall (x ~ 10).
    const burst = ad.log.find((d) => d.region.radius === 3)!;
    assert.ok(Math.abs(burst.region.center[0] - 10) < 0.3, `burst at ${burst.region.center[0]}`);
    // 1 bolt + 12 fragments.
    assert.equal(run.stats.carriersSpawned, 13);
  });

  it('is deterministic: identical inputs give identical ledgers and world states', () => {
    const go = () => {
      const s = sandScene();
      const { run } = runMagic(s, reg, firebolt, { seconds: 4 });
      return contentHash({ d: [...run.ledger.delivered], x: [...run.ledger.dissipated], mat: [...s.world.mat], temp: [...s.world.temp] });
    };
    assert.equal(go(), go());
  });

  it('refuses a magic whose lexicon pin does not match', () => {
    const p = new Performer({ registry: reg, adapter: mockAdapter() });
    assert.throws(() => p.perform({ ...firebolt, pins: { 'ogmr.physical': 'deadbeef' } }, cast), /pin mismatch/);
    const ok = p.perform({ ...firebolt, pins: { 'ogmr.physical': reg.hash('ogmr.physical')! } }, cast);
    assert.ok(ok);
  });

  it('enforces safety limits without throwing (carrier explosion is capped and reported)', () => {
    const bomb = magic('ogmr.physical', [
      spell(carrier({ count: 64, spread: Math.PI, speed: 5, duration: 0.2, gravityScale: 0, children: [
        carrier({ when: 'end', count: 64, spread: Math.PI, speed: 5, duration: 0.2, gravityScale: 0, children: [emit({ when: 'end', channels: [ch(P('kinetic'), 1)] })] }),
      ] })),
    ]);
    const p = new Performer({ registry: reg, adapter: mockAdapter() });
    const run = p.perform(bomb, cast);
    drive(p, 3);
    assert.ok(run.done);
    assert.ok(run.stats.limitHits > 0);
    assert.ok(run.stats.maxCarriersAlive <= 256);
    assert.ok((run.ledger.dissipated.get('limit:carriers') ?? 0) > 0);
    assert.ok(run.maxImbalance < 1e-9);
  });
});

describe('Performer: timed phases, reversible modifiers, cancellation', () => {
  it('applies low gravity for 4 s, then restores it exactly', () => {
    const s = rigidScene();
    const ball = s.world.bodies.find((b) => b.r === 0.3)!;
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const run = p.perform(phased, { origin: [ball.x, 1, 0], forward: [1, 0, 0], normal: [0, 0, 1], budget: 400 });
    let factorAt2 = 0;
    let factorAt6 = 0;
    for (let t = 0; t < 9; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
      if (Math.abs(run.t - 2) < 1 / 60) factorAt2 = s.world.gravityFactorAt(ball.x, ball.y);
      if (Math.abs(run.t - 6) < 1 / 60) factorAt6 = s.world.gravityFactorAt(ball.x, ball.y);
    }
    assert.ok(Math.abs(factorAt2 - 0.1) < 1e-9, `gravity factor during the phase: ${factorAt2}`);
    assert.equal(factorAt6, 1);
    const apply = events.find((e) => e.type === 'modifier-apply')!;
    const revoke = events.find((e) => e.type === 'modifier-revoke')!;
    assert.ok(apply.t < 0.05 && Math.abs(revoke.t - 4) < 0.05, `apply ${apply.t} revoke ${revoke.t}`);
    const heatStarts = events.filter((e) => e.type === 'activate' && e.role === 'emit').map((e) => +e.t.toFixed(2));
    assert.deepEqual(heatStarts.map(Math.round), [1, 5]);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it('cancel revokes active field modifications immediately', () => {
    const s = rigidScene();
    const p = new Performer({ registry: reg, adapter: s.adapter });
    const run = p.perform(phased, { origin: [6, 1, 0], forward: [1, 0, 0], normal: [0, 0, 1], budget: 400 });
    drive(p, 2, 1 / 30, (dt) => s.step(dt));
    assert.equal(s.world.zones.length, 1);
    p.cancel(run);
    assert.equal(s.world.zones.length, 0);
    assert.ok(run.done && run.cancelled);
    assert.ok((run.ledger.dissipated.get('cancelled') ?? 0) > 0);
    assert.ok(run.ledger.imbalance(run.held()) < 1e-9);
  });
});

describe('Performer: DAG joins', () => {
  const runConverge = (m: unknown) => {
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: mockAdapter(), onEvent: (e) => events.push(e) });
    const run = p.perform(m, cast);
    drive(p, 4);
    const burst = canonicalizeMagic(m, reg).spells.findIndex((s) => s.root?.role === 'emit');
    return { run, events, bursts: events.filter((e) => e.type === 'activate' && e.spell === burst) };
  };

  it("'all' fires once with pooled energy at the energy-weighted mean frame", () => {
    const { run, events, bursts } = runConverge(converge('all'));
    assert.equal(bursts.length, 1);
    assert.equal(events.filter((e) => e.type === 'join').length, 1);
    assert.ok(Math.abs(bursts[0]!.pos![1]) < 1e-9, 'symmetric bolts meet on the axis');
    assert.ok(Math.abs(bursts[0]!.energy! - 0.98 * 1000) < 1e-6, `pooled ${bursts[0]!.energy}`);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it("'each' fires once per arrival", () => {
    const { bursts } = runConverge(converge('each'));
    assert.equal(bursts.length, 2);
  });

  it("'all' times out and dissipates when an input arrives outside the window", () => {
    const { run, events, bursts } = runConverge(converge('all', 0.2, 1));
    assert.equal(bursts.length, 0);
    // Each lonely arrival opens a window that then expires.
    assert.equal(events.filter((e) => e.type === 'join-timeout').length, 2);
    assert.ok((run.ledger.dissipated.get('join-timeout') ?? 0) > 0);
  });
});

describe('Performer: reactive ward', () => {
  const wardRun = (ballSpeed: number) => {
    const s = rigidScene();
    const ball = s.world.bodies.find((b) => b.r === 0.3)!;
    ball.x = 9;
    ball.vx = ballSpeed;
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    // 2 essence: each fire spends 20 % = 0.4 essence = 400 J of push.
    const run = p.perform(ward, { origin: [15, 0.5, 0], forward: [1, 0, 0], normal: [0, 0, 1], budget: 2 });
    let minX = Infinity;
    drive(p, 25, 1 / 30, (dt) => {
      s.step(dt);
      minX = Math.min(minX, Math.abs(ball.x - 15));
    });
    return { run, fires: events.filter((e) => e.type === 'fire'), minX, ball };
  };

  it('senses an approaching body, repels it, respects cooldown and its budget', () => {
    const { run, fires, minX } = wardRun(6);
    assert.ok(fires.length >= 1 && fires.length <= 5, `fires ${fires.length}`);
    for (let i = 1; i < fires.length; i++) assert.ok(fires[i]!.t - fires[i - 1]!.t >= 1 - 1e-6, 'cooldown');
    assert.ok(minX > 0.6, `ball was kept away from the ward centre (closest ${minX.toFixed(2)} m)`);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it('stays dormant when nothing moves', () => {
    const { fires } = wardRun(0);
    assert.equal(fires.length, 0);
  });
});
