import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ch, edge, emit, gate, inst, leafSpell, link, magic, modulate, port, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import type { Adapter, Delivery } from '../src/performer/port.ts';
import { contentHash } from '../src/util/hash.ts';
import type { Vec3 } from '../src/util/vec.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { converge, firebolt, phased, ward } from '../fixtures/spells.ts';
import { motion } from '../kits/physical-carriers.ts';
import { ReferenceAdapter, ReferenceCarriers } from '../kits/reference.ts';
import {
  ALL_PHYSICAL_SCOPES, ALL_SPATIAL_ASPECTS, evolveSpatialLocus, makeSpatialLocus, mergeSpatialLoci,
  resolveSpatialRegion, spatial, type Hit, type SpatialLocus,
} from '../kits/spatial.ts';
import { kinematicScene, rigidScene, rpgScene, runMagic, sandScene, socialScene } from '../worlds/scenes.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;

function mockAdapter(wall = 10): Adapter<SpatialLocus> & { log: Delivery<SpatialLocus>[]; sensed: number; step: (dt: number) => void } {
  const probe = (from: Vec3, to: Vec3): Hit | null => {
    if (from[0] < wall && to[0] >= wall) {
      const t = (wall - from[0]) / (to[0] - from[0]);
      return { point: [wall, from[1] + (to[1] - from[1]) * t, from[2] + (to[2] - from[2]) * t], normal: [-1, 0, 0], t };
    }
    return null;
  };
  const carriers = new ReferenceCarriers([0, 0, 0], probe, 3);
  const a: Adapter<SpatialLocus> & { log: Delivery<SpatialLocus>[]; sensed: number; step: (dt: number) => void } = {
    log: [],
    sensed: 0,
    capabilities: () => ({
      name: 'mock',
      groundings: [{ concept: P('heat'), fidelity: 'native' }, { concept: P('kinetic'), fidelity: 'native' }],
      senses: [P('kinetic')],
      scopes: ALL_PHYSICAL_SCOPES,
      aspects: ALL_SPATIAL_ASPECTS,
    }),
    deliver(d) {
      a.log.push(d);
      return { absorbed: d.concept === P('heat') ? Math.abs(d.amount) / 2 : Math.abs(d.amount) };
    },
    sense: () => a.sensed,
    launchCarrier: (l) => carriers.launch(l),
    trackCarrier: (h) => carriers.track(h),
    releaseCarrier: (h) => carriers.release(h),
    mergeLoci: (entries) => mergeSpatialLoci(entries),
    evolveLocus: (l, asp, dt) => evolveSpatialLocus(l, asp, dt, 3),
    step: (dt) => carriers.step(dt),
  };
  return a;
}

const cast = { locus: makeSpatialLocus([0, 0, 0], [1, 0, 0], [0, 0, 1], 3), budget: 1000 };

function drive<L>(p: Performer<L>, seconds: number, dt = 1 / 30, step?: (dt: number) => void): void {
  for (let t = 0; t < seconds; t += dt) {
    p.tick(dt);
    step?.(dt);
  }
}

describe('Performer: flux ledger, lifecycle, and M2+P3 billing', () => {
  it('conserves flux exactly: budget = delivered + dissipated (+ held while running)', () => {
    const ad = mockAdapter();
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad });
    const run = p.perform(firebolt, cast);
    drive(p, 5, 1 / 30, ad.step);
    assert.ok(run.done);
    assert.ok(run.maxImbalance < 1e-9, `imbalance ${run.maxImbalance}`);
    const total = run.ledger.totalDelivered + run.ledger.totalDissipated;
    assert.ok(Math.abs(total - 1000) < 1e-6, `${total}`);
    assert.ok((run.ledger.dissipated.get('unsupported') ?? 0) > 0);
    assert.ok((run.ledger.dissipated.get('unabsorbed') ?? 0) > 0);
    const burst = ad.log.find((d) => resolveSpatialRegion(d.locus, d.scope, d.aspects, d.progress, d.elapsed, 3).radius === 3)!;
    assert.ok(Math.abs(burst.locus.pos[0] - 10) < 0.3, `burst at ${burst.locus.pos[0]}`);
    assert.equal(run.stats.carriersSpawned, 13);
  });

  it('M2 billing: adapter costScale scales modulate upkeep by domain extent (2D area vs 3D volume vs 0D actors)', () => {
    // Same gravity modulation at r=1 vs r=3 in rigid2d (2D area scales 9x -> drains 9x faster or terminates early on low budget)
    const runDur = (r: number, budget: number) => {
      const s = rigidScene();
      const events: PerformerEvent<SpatialLocus>[] = [];
      const p = new Performer<SpatialLocus>({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
      const m = magic('ogmr.physical', [leafSpell(modulate({ duration: 10, scope: spatial.sphere(r, 1), channels: [ch(P('gravity'), 1, -0.5)] }))]);
      p.perform(m, s.cast(budget));
      drive(p, 11, 1 / 30, (dt) => s.step(dt));
      const rev = events.find((e) => e.type === 'modifier-revoke')!;
      return rev.t;
    };
    const small = runDur(1, 2); // area ~ pi, rate ~ 0.025 * pi ~ 0.0785 -> lasts full 10s
    const large = runDur(4, 2); // area ~ 16*pi, rate ~ 1.257 -> exhausts budget around 1.6s!
    assert.ok(small > 9.5 && large < 2.5, `M2 2D area scaling: small=${small.toFixed(2)}s vs large=${large.toFixed(2)}s`);

    // 0D social world: M2 bills per affected actor (direct = 1 actor vs broadcast = 12 actors!)
    const socialDur = (sc: { concept: string; args: Record<string, number> }, budget: number) => {
      const s = socialScene();
      const events: PerformerEvent<unknown>[] = [];
      const p = new Performer({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
      const m = magic('ogmr.social', [leafSpell(modulate({ duration: 10, scope: sc, channels: [ch('ogmr.social:silence', 1, 1)] }))]);
      p.perform(m, s.cast(budget, 'tavern'));
      drive(p, 11, 1 / 30, (dt) => s.step(dt));
      return events.find((e) => e.type === 'modifier-revoke')!.t;
    };
    const oneActor = socialDur({ concept: 'ogmr.social:direct', args: {} }, 2);
    const allActors = socialDur({ concept: 'ogmr.social:broadcast', args: {} }, 2);
    assert.ok(oneActor > 9.5 && allActors < 1.2, `M2 0D actor count scaling: direct=${oneActor.toFixed(2)}s vs broadcast=${allActors.toFixed(2)}s`);
  });

  it('P3 billing: smooth budget-scaled modifier strength closes tiny-weight exploit monotonically', () => {
    const effVal = (weight: number, budget: number) => {
      let seen = 0;
      const ad = new ReferenceAdapter();
      const origLaunch = ad.launchCarrier!.bind(ad);
      const caps = ad.capabilities();
      ad.capabilities = () => ({ ...caps, aspects: [...(caps.aspects ?? []), P('homing')] });
      ad.launchCarrier = (l) => {
        seen = l.modifiers.find((m) => m.concept === P('homing'))?.value ?? 0;
        return origLaunch(l);
      };
      const m = magic('ogmr.physical', [
        spell([
          propagate({ duration: 3, scope: spatial.ballistic({ speed: 10 }), modifiers: [{ concept: P('homing'), weight, value: 1 }] }),
          emit({ scope: spatial.sphere(1, 1), channels: [ch(P('kinetic'), 1)] }),
        ], [edge(0, 'end', 1, 1)]),
      ]);
      const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad });
      const run = p.perform(m, { ...cast, budget });
      drive(p, 4, 1 / 30, (dt) => ad.step(dt));
      assert.ok(run.done && run.maxImbalance < 1e-9);
      return seen;
    };
    // homing cost=0.05, strength=1, life=3 -> needed = 0.15 flux.
    // At budget=10, w=0.001 gives alloc ~0.01 -> scale ~0.066 (smooth attenuation, NOT full 6 rad/s!).
    const tiny = effVal(0.001, 10);
    const half = effVal(0.008, 10);
    const full = effVal(0.05, 10);
    assert.ok(tiny > 0 && tiny < half && half < full && Math.abs(full - 6) < 1e-6, `P3 curve: ${tiny.toFixed(3)} < ${half.toFixed(3)} < ${full.toFixed(3)}`);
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
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: mockAdapter() });
    assert.throws(() => p.perform({ ...firebolt, pins: { 'ogmr.physical': 'deadbeef' } }, cast), /pin mismatch/);
    const ok = p.perform({ ...firebolt, pins: { 'ogmr.physical': reg.hash('ogmr.physical')! } }, cast);
    assert.ok(ok);
  });

  it('enforces safety limits without throwing (carrier explosion is capped and reported)', () => {
    const bomb = magic(
      'ogmr.physical',
      [
        spell(
          [
            propagate({ count: 64, duration: 0.2, scope: spatial.ballistic({ speed: 5, spread: Math.PI }), modifiers: [motion.gravity(0)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 1)],
        ),
        spell(
          [
            propagate({ count: 64, duration: 0.2, scope: spatial.ballistic({ speed: 5, spread: Math.PI }), modifiers: [motion.gravity(0)] }),
            emit({ scope: spatial.sphere(1, 1), channels: [ch(P('kinetic'), 1)] }),
          ],
          [edge(0, 'end', 1, 1)],
        ),
      ],
      { instances: [inst(0), inst(1)], entry: [1, 0], links: [link(0, 0, 1)] },
    );
    const ad = mockAdapter();
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad });
    const run = p.perform(bomb, cast);
    drive(p, 3, 1 / 30, ad.step);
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
    const events: PerformerEvent<SpatialLocus>[] = [];
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const run = p.perform(phased, { locus: makeSpatialLocus([ball.x, 1, 0], [1, 0, 0], [0, 0, 1], 2), budget: 400 });
    let factorAt2 = 0;
    let factorAt6 = 0;
    for (let t = 0; t < 9; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
      if (Math.abs(run.t - 2) < 1 / 60) factorAt2 = s.world.gravityFactorAt(ball.x, ball.y);
      if (Math.abs(run.t - 6) < 1 / 60) factorAt6 = s.world.gravityFactorAt(ball.x, ball.y);
    }
    assert.ok(Math.abs(factorAt2 - 0.1) < 1e-9, `gravity factor during phase: ${factorAt2}`);
    assert.equal(factorAt6, 1);
    const apply = events.find((e) => e.type === 'modifier-apply')!;
    const revoke = events.find((e) => e.type === 'modifier-revoke')!;
    assert.ok(apply.t < 0.05 && Math.abs(revoke.t - 4) < 0.05, `apply ${apply.t} revoke ${revoke.t}`);
    const heatStarts = events.filter((e) => e.type === 'activate' && e.role === 'emit').map((e) => Math.round(e.t));
    assert.deepEqual(heatStarts, [1, 5]);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it('cancel revokes active field modifications immediately', () => {
    const s = rigidScene();
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: s.adapter });
    const run = p.perform(phased, { locus: makeSpatialLocus([6, 1, 0], [1, 0, 0], [0, 0, 1], 2), budget: 400 });
    drive(p, 2, 1 / 30, (dt) => s.step(dt));
    assert.equal(s.world.zones.length, 1);
    p.cancel(run);
    assert.equal(s.world.zones.length, 0);
    assert.ok(run.done && run.cancelled);
    assert.ok((run.ledger.dissipated.get('cancelled') ?? 0) > 0);
    assert.ok(run.ledger.imbalance(run.held()) < 1e-9);
  });
});

describe("Performer: how closely a world realises a concept is the adapter's choice", () => {
  const plan = (s: { adapter: Adapter<SpatialLocus> }) => {
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: s.adapter });
    const run = p.perform(phased, { ...cast, budget: 1 });
    return { entries: Object.fromEntries(run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e])), report: run.plan.report() };
  };

  it('a world realises gravity, or it does not; the Performer never imitates it', () => {
    assert.equal(plan(rigidScene()).entries[P('gravity')]!.mode, 'native');
    assert.equal(plan(kinematicScene()).entries[P('gravity')]!.mode, 'native');
    const rpg = plan(rpgScene());
    assert.equal(rpg.entries[P('gravity')]!.mode, 'dissipate');
    assert.deepEqual(rpg.entries[P('kinetic')]!.approx, [P('kinetic')]);
    assert.ok(rpg.report.some((l) => l.startsWith(`${P('kinetic')} -> native`) && l.endsWith(`approximated by the world: ${P('kinetic')}`)));
    assert.equal(plan(rigidScene()).entries[P('kinetic')]?.approx, undefined);
  });

  it('kinematic3d: low gravity is applied and revoked cleanly (M2 3D volume billing)', () => {
    const s = kinematicScene();
    const inside = s.world.add([12.6, 0, 5]);
    const outside = s.world.add([30, 0, 5]);
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: s.adapter });
    // 3D sphere r=5 has volume ~523 m^3 -> rate ~11.8/s -> 4s needs ~48 flux; budget 400 gives 200 flux -> lasts full 4s!
    const run = p.perform(phased, { locus: makeSpatialLocus([12.6, 0, 0.6], [1, 0, 0], [0, 0, 1], 3), budget: 400 });
    let at = { inside: 0, outside: 0, g2: 0, g6: 0 };
    for (let t = 0; t < 9; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
      if (Math.abs(run.t - 0.8) < 1 / 60) at = { ...at, inside: inside.pos[2], outside: outside.pos[2] };
      if (Math.abs(run.t - 2) < 1 / 60) at.g2 = s.world.gravityAt(s.world.points[0]!);
      if (Math.abs(run.t - 6) < 1 / 60) at.g6 = s.world.gravityAt(s.world.points[0]!);
    }
    assert.ok(at.inside > 4.5 && at.outside < 2.5);
    assert.ok(Math.abs(at.g2 - 0.1) < 1e-9 && at.g6 === 1);
    assert.equal(run.stats.modifiersApplied, 1);
    assert.equal(run.stats.modifiersRevoked, 1);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });
});

describe('Performer: Magic-layer joins (join: all / each)', () => {
  const runConverge = (m: unknown) => {
    const events: PerformerEvent<SpatialLocus>[] = [];
    const ad = mockAdapter(Infinity);
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
    const run = p.perform(m, cast);
    drive(p, 4, 1 / 30, ad.step);
    const c = canonicalizeMagic(m, reg);
    const burstInst = c.instances.findIndex((ins) => c.defs[ins.spell]!.nodes[0]?.role === 'emit');
    return { run, events, bursts: events.filter((e) => e.type === 'activate' && e.instance === burstInst) };
  };

  it("'all' fires once with pooled flux at the flux-weighted mean locus", () => {
    const { run, events, bursts } = runConverge(converge('all'));
    assert.equal(bursts.length, 1);
    assert.equal(events.filter((e) => e.type === 'join').length, 1);
    assert.ok(Math.abs(bursts[0]!.locus!.pos[1]) < 1e-9, 'symmetric bolts meet on the axis');
    assert.ok(Math.abs(bursts[0]!.flux! - 0.98 * 1000) < 1e-6, `pooled ${bursts[0]!.flux}`);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it("'each' fires once per arrival", () => {
    assert.equal(runConverge(converge('each')).bursts.length, 2);
  });

  it("'all' fades out and closes when an input arrives after the join window", () => {
    const { run, events, bursts } = runConverge(converge('all', 0.2, 1));
    assert.equal(bursts.length, 0);
    assert.equal(events.filter((e) => e.type === 'join-timeout').length, 2);
    assert.ok((run.ledger.dissipated.get('join-late') ?? 0) > 0);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it("'all' keeps full flux inside window and fades smoothly after it", () => {
    const pooled = (delay: number): number => runConverge(converge('all', 0.5, delay)).bursts.reduce((s, b) => s + (b.flux ?? 0), 0);
    const full = 0.98 * 1000;
    assert.ok(Math.abs(pooled(0.3) - full) < 1e-6);
    const curve = [0.5, 0.6, 0.8, 1, 1.2, 1.4, 1.6].map(pooled);
    for (let i = 1; i < curve.length; i++) assert.ok(curve[i]! <= curve[i - 1]! + 1e-9);
    assert.ok(curve[3]! > 0.3 * full && curve[3]! < 0.7 * full);
    assert.equal(curve[6], 0);
    for (const d of [0.9, 1.0, 1.1]) assert.ok(Math.abs(pooled(d) - pooled(d + 1 / 30)) < 0.1 * full);
  });
});

describe('Performer: soft gate edges', () => {
  const fired = (nodeOpts: Parameters<typeof gate>[0], sensed = 0, dt = 1 / 30) => {
    const events: PerformerEvent<SpatialLocus>[] = [];
    const ad = mockAdapter();
    ad.sensed = sensed;
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
    const m = magic('ogmr.physical', [spell([gate(nodeOpts), emit({ scope: spatial.sphere(1, 1), channels: [ch(P('kinetic'), 1)] })], [edge(0, 'start', 1, 1)])]);
    const run = p.perform(m, cast);
    drive(p, (nodeOpts?.duration ?? 1) + 3, dt, ad.step);
    return { run, total: events.filter((e) => e.type === 'fire').reduce((s, e) => s + (e.flux ?? 0), 0) };
  };

  it('periodic fire flux grows continuously with duration / cooldown', () => {
    for (const duration of [2, 2.25, 2.5, 2.75, 3]) {
      const { run, total } = fired({ trigger: 'periodic', duration, cooldown: 1, perFire: 0.1 });
      assert.ok(Math.abs(total - 100 * (duration + 1)) <= 100 * (2 / 30) + 1e-6);
      assert.ok(run.done && run.maxImbalance < 1e-9);
    }
  });

  it('sense fires ramp smoothly from threshold to threshold x 1.25', () => {
    const at = (v: number) => fired({ trigger: 'sense', sensor: P('kinetic'), threshold: 20, duration: 0, perFire: 0.1, scope: spatial.sphere(2, 1) }, v).total;
    const curve = [10, 20, 21, 22.5, 24, 25, 40].map(at);
    assert.equal(curve[0], 0);
    assert.equal(curve[1], 0);
    for (let i = 1; i < curve.length; i++) assert.ok(curve[i]! >= curve[i - 1]!);
    assert.ok(Math.abs(curve[3]! - 25) < 1e-6);
    assert.ok(Math.abs(curve[5]! - 100) < 1e-6 && Math.abs(curve[6]! - 100) < 1e-6);
    const below = fired({ trigger: 'sense', sensor: P('kinetic'), threshold: 20, polarity: -1, duration: 0, perFire: 0.1, scope: spatial.sphere(2, 1) }, 18).total;
    assert.ok(below > 0 && below < 100);
  });

  it('a weak trigger fires at a rate proportional to its strength regardless of tick rate', () => {
    for (const [v, s] of [[21.25, 0.15625], [22.5, 0.5], [30, 1]] as const) {
      const expect = 100 * s * (s + 4);
      for (const dt of [1 / 30, 1 / 120]) {
        const { total } = fired({ trigger: 'sense', sensor: P('kinetic'), threshold: 20, duration: 4, cooldown: 1, perFire: 0.1, scope: spatial.sphere(2, 1) }, v, dt);
        assert.ok(Math.abs(total - expect) <= 100 * s * 2 * dt + 1e-6);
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
    const events: PerformerEvent<SpatialLocus>[] = [];
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const run = p.perform(ward, { locus: makeSpatialLocus([15, 0.5, 0], [1, 0, 0], [0, 0, 1], 2), budget: 2 });
    let minX = Infinity;
    drive(p, 25, 1 / 30, (dt) => {
      s.step(dt);
      minX = Math.min(minX, Math.abs(ball.x - 15));
    });
    return { run, fires: events.filter((e) => e.type === 'fire'), minX, ball };
  };

  it('senses an approaching body, repels it, respects cooldown and budget', () => {
    const { run, fires, minX } = wardRun(6);
    assert.ok(fires.length >= 1 && fires.length <= 16);
    for (let i = 1; i < fires.length; i++) if (fires[i - 1]!.flux! > 0.4 - 1e-9) assert.ok(fires[i]!.t - fires[i - 1]!.t >= 1 - 1 / 30 - 1e-6);
    for (const f of fires) {
      const spent = fires.filter((g) => g.t > f.t - 1 + 1e-9 && g.t <= f.t).reduce((s, g) => s + (g.flux ?? 0), 0);
      assert.ok(spent <= 0.4 * (2 + 1 / 30) + 1e-9);
    }
    assert.ok(minX > 0.6);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it('stays dormant when nothing moves', () => {
    assert.equal(wardRun(0).fires.length, 0);
  });
});
