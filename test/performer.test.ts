import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { carrier, ch, emit, magic, react, spell } from '../src/format/build.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import type { Adapter, Delivery } from '../src/performer/port.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { converge, firebolt, phased, ward } from '../fixtures/spells.ts';
import { kinematicScene, rigidScene, rpgScene, runMagic, sandScene } from '../worlds/scenes.ts';
import { contentHash } from '../src/util/hash.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;

/** A recording adapter: a wall at x = `wall` (default 10), absorbs half of all heat, everything of kinetic. */
function mockAdapter(wall = 10): Adapter & { log: Delivery[]; sensed: number } {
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
      if (from[0] < wall && to[0] >= wall) {
        const t = (wall - from[0]) / (to[0] - from[0]);
        return { point: [wall, from[1] + (to[1] - from[1]) * t, from[2] + (to[2] - from[2]) * t], normal: [-1, 0, 0], t };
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
      spell(carrier({ count: 64, spread: Math.PI, speed: 5, duration: 0.2, children: [
        carrier({ when: 'end', count: 64, spread: Math.PI, speed: 5, duration: 0.2, children: [emit({ when: 'end', channels: [ch(P('kinetic'), 1)] })], modifiers: [motion.gravity(0)] }),
      ],
      modifiers: [motion.gravity(0)],
    })),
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

describe('Performer: modifier emulation (R10) where a world cannot apply a modifier', () => {
  it('plans gravity as native, emulated or dissipated depending on the world', () => {
    const mode = (s: { adapter: Adapter }) => {
      const p = new Performer({ registry: reg, adapter: s.adapter });
      return Object.fromEntries(p.perform(phased, { ...cast, budget: 1 }).plan.entries().filter((e) => !e.use).map((e) => [e.concept, e]))[P('gravity')]!;
    };
    assert.equal(mode(rigidScene()).mode, 'native');
    const k = mode(kinematicScene());
    assert.equal(k.mode, 'emulate');
    assert.deepEqual(k.targets, [`${P('kinetic')}×0.1`]);
    // A top-down RPG has no gravity, so a push "along gravity" has no direction: dissipated, and reported.
    assert.equal(mode(rpgScene()).mode, 'dissipate');
  });

  it('kinematic3d: low gravity is approximated by an upward push that ends with the phase', () => {
    const s = kinematicScene();
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const run = p.perform(phased, { origin: [12.6, 0, 0.6], forward: [1, 0, 0], normal: [0, 0, 1], budget: 400 });
    let lifted = 0;
    let heightAt7 = Infinity;
    for (let t = 0; t < 9; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
      const top = Math.max(...s.world.points.map((q) => q.pos[2]));
      if (run.t < 4) lifted = Math.max(lifted, top);
      if (Math.abs(run.t - 7) < 1 / 60) heightAt7 = top;
    }
    assert.equal(run.stats.modifiersEmulated, 1);
    assert.ok(lifted > 1, `points float up during the phase (max height ${lifted.toFixed(2)} m)`);
    assert.ok(heightAt7 < 0.35, `and are back on the ground after it (${heightAt7.toFixed(2)} m)`);
    assert.ok((run.ledger.delivered.get(P('kinetic')) ?? 0) > 0);
    const apply = events.find((e) => e.type === 'modifier-apply')!;
    assert.match(apply.detail!, /emulated ogmr\.physical:gravity via ogmr\.physical:kinetic/);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it('an emulated modifier lasts as long as the native one would, and cancel stops it', () => {
    const s = kinematicScene();
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const run = p.perform(phased, { origin: [12.6, 0, 0.6], forward: [1, 0, 0], normal: [0, 0, 1], budget: 400 });
    const kinetic = () => run.ledger.delivered.get(P('kinetic')) ?? 0;
    drive(p, 3.9, 1 / 30, (dt) => s.step(dt));
    const at39 = kinetic();
    drive(p, 0.2, 1 / 30, (dt) => s.step(dt));
    assert.ok(kinetic() > at39, 'still pushing just before 4 s');
    const at41 = kinetic();
    drive(p, 0.5, 1 / 30, (dt) => s.step(dt));
    assert.equal(kinetic(), at41, 'stopped at 4 s (the phase emits nothing else before 5 s)');
    const again = p.perform(phased, { origin: [12.6, 0, 0.6], forward: [1, 0, 0], normal: [0, 0, 1], budget: 400 });
    drive(p, 1, 1 / 30, (dt) => s.step(dt));
    p.cancel(again);
    const before = again.ledger.totalDelivered;
    drive(p, 1, 1 / 30, (dt) => s.step(dt));
    assert.equal(again.ledger.totalDelivered, before);
    assert.ok(again.cancelled && again.ledger.imbalance(again.held()) < 1e-9);
  });
});

describe('Performer: DAG joins', () => {
  const runConverge = (m: unknown) => {
    const events: PerformerEvent[] = [];
    // No wall: arrival times are set by the carriers' lifetimes alone.
    const p = new Performer({ registry: reg, adapter: mockAdapter(Infinity), onEvent: (e) => events.push(e) });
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

  it("'all' fades out and closes when an input arrives after the join's lifetime", () => {
    // window 0.2 s -> the pool fades to zero by 0.2 + 2 x 0.25 = 0.7 s; the partner is 1 s late.
    const { run, events, bursts } = runConverge(converge('all', 0.2, 1));
    assert.equal(bursts.length, 0);
    // Each lonely arrival opens a join that then fades out.
    assert.equal(events.filter((e) => e.type === 'join-timeout').length, 2);
    assert.ok((run.ledger.dissipated.get('join-late') ?? 0) > 0);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it("'all' keeps full energy inside the window and loses it continuously after it", () => {
    const pooled = (delay: number): number => {
      const { bursts } = runConverge(converge('all', 0.5, delay));
      return bursts.reduce((s, b) => s + b.energy!, 0);
    };
    const full = 0.98 * 1000;
    assert.ok(Math.abs(pooled(0.3) - full) < 1e-6, 'a partner inside the window costs nothing');
    // Fade runs from 0.5 s to 0.5 + 2 x 0.5 = 1.5 s after the first arrival.
    const curve = [0.5, 0.6, 0.8, 1, 1.2, 1.4, 1.6].map(pooled);
    for (let i = 1; i < curve.length; i++) assert.ok(curve[i]! <= curve[i - 1]! + 1e-9, `monotone: ${curve.map((x) => x.toFixed(1))}`);
    assert.ok(curve[3]! > 0.3 * full && curve[3]! < 0.7 * full, `half-way through the fade: ${curve[3]}`);
    assert.equal(curve[6], 0);
    // No cliff: a 1/30 s change in lateness moves the pooled energy by a small amount.
    for (const d of [0.9, 1.0, 1.1]) assert.ok(Math.abs(pooled(d) - pooled(d + 1 / 30)) < 0.1 * full, `step at ${d}`);
  });
});

describe('Performer: soft react edges', () => {
  const fired = (node: Parameters<typeof react>[0], sensed = 0, dt = 1 / 30) => {
    const events: PerformerEvent[] = [];
    const ad = mockAdapter();
    ad.sensed = sensed;
    const p = new Performer({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
    const run = p.perform(magic('ogmr.physical', [spell(react(node))]), cast);
    drive(p, (node.duration ?? 1) + 3, dt);
    return { run, total: events.filter((e) => e.type === 'fire').reduce((s, e) => s + e.energy!, 0) };
  };
  const pulse = [emit({ channels: [ch(P('kinetic'), 1)] })];

  it('periodic fire energy grows continuously with duration / cooldown (no whole extra fire)', () => {
    // perFire 0.1 of 1000 essence = 100 per full fire; one full fire at the start, then one per
    // second, then a final partial fire worth the readiness built up since the last one.
    for (const duration of [2, 2.25, 2.5, 2.75, 3]) {
      const { run, total } = fired({ trigger: 'periodic', duration, cooldown: 1, perFire: 0.1, children: pulse });
      assert.ok(Math.abs(total - 100 * (duration + 1)) <= 100 * (2 / 30) + 1e-6, `duration ${duration}: fired ${total}`);
      assert.ok(run.done && run.maxImbalance < 1e-9);
    }
  });

  it('sense fires ramp smoothly from the threshold to threshold x 1.25', () => {
    const at = (v: number) => fired({ trigger: 'sense', sensor: P('kinetic'), threshold: 20, duration: 0, perFire: 0.1, children: pulse }, v).total;
    const curve = [10, 20, 21, 22.5, 24, 25, 40].map(at);
    assert.equal(curve[0], 0);
    assert.equal(curve[1], 0);
    for (let i = 1; i < curve.length; i++) assert.ok(curve[i]! >= curve[i - 1]!, `monotone: ${curve}`);
    // Strength 0.5 spends half the readiness and delivers 0.5 x 0.5 of a full fire.
    assert.ok(Math.abs(curve[3]! - 25) < 1e-6, `mid-band fires a quarter: ${curve[3]}`);
    assert.ok(Math.abs(curve[5]! - 100) < 1e-6 && Math.abs(curve[6]! - 100) < 1e-6);
    const below = fired({ trigger: 'sense', sensor: P('kinetic'), threshold: 20, polarity: -1, duration: 0, perFire: 0.1, children: pulse }, 18).total;
    assert.ok(below > 0 && below < 100, `polarity -1 ramps below the threshold too: ${below}`);
  });

  it('a weak trigger fires at a rate proportional to its strength, whatever the tick rate', () => {
    // Constant strength s over 4 s with a 1 s cooldown: s x s at once, then s x 1 per second.
    for (const [v, s] of [[21.25, 0.15625], [22.5, 0.5], [30, 1]] as const) {
      const expect = 100 * s * (s + 4);
      for (const dt of [1 / 30, 1 / 120]) {
        const { total } = fired({ trigger: 'sense', sensor: P('kinetic'), threshold: 20, duration: 4, cooldown: 1, perFire: 0.1, children: pulse }, v, dt);
        assert.ok(Math.abs(total - expect) <= 100 * s * 2 * dt + 1e-6, `s=${s} dt=1/${Math.round(1 / dt)}: fired ${total.toFixed(2)}, expected ${expect.toFixed(2)}`);
      }
    }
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
    assert.ok(fires.length >= 1 && fires.length <= 16, `fires ${fires.length}`);
    // Cooldown is a readiness budget: after a full-strength fire (0.4 essence) the ward waits a whole
    // cooldown (less the part of a tick it had already recharged), and no 1 s span spends more than
    // two full fires plus one tick of recharge.
    for (let i = 1; i < fires.length; i++) if (fires[i - 1]!.energy! > 0.4 - 1e-9) assert.ok(fires[i]!.t - fires[i - 1]!.t >= 1 - 1 / 30 - 1e-6, 'cooldown');
    for (const f of fires) {
      const spent = fires.filter((g) => g.t > f.t - 1 + 1e-9 && g.t <= f.t).reduce((s, g) => s + g.energy!, 0);
      assert.ok(spent <= 0.4 * (2 + 1 / 30) + 1e-9, `spent ${spent} in one cooldown`);
    }
    assert.ok(minX > 0.6, `ball was kept away from the ward centre (closest ${minX.toFixed(2)} m)`);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it('stays dormant when nothing moves', () => {
    const { fires } = wardRun(0);
    assert.equal(fires.length, 0);
  });
});
