import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { carrier, ch, emit, magic, react, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import type { CarrierNode, SpellNode } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { ReferenceAdapter, type ReferenceOptions } from '../src/performer/reference.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { rapierScene } from '../worlds/scenes.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const cast = { origin: [0, 0, 1] as [number, number, number], forward: [1, 0, 0] as [number, number, number], normal: [0, 0, 1] as [number, number, number], budget: 1000 };
const burst = (when: SpellNode['when'], share = 0.5) => emit({ when, share, radius: 1, channels: [ch(P('kinetic'), 1)] });

/** Run one carrier against the reference world; returns the run, events and adapter log. */
function fly(node: Partial<CarrierNode> & Pick<CarrierNode, 'children'>, opts: ReferenceOptions = {}, seconds = 6) {
  const ad = new ReferenceAdapter(opts);
  const events: PerformerEvent[] = [];
  const p = new Performer({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
  const run = p.perform(magic('ogmr.physical', [spell(carrier({ speed: 20, duration: 2, gravityScale: 0, ...node }))]), cast);
  for (let t = 0; t < seconds && !run.done; t += 1 / 30) p.tick(1 / 30);
  const delivered = (radius: number) => ad.log.filter((c) => c.call === 'deliver' && c.radius === radius).length;
  return { run, events, ad, delivered, contacts: events.filter((e) => e.type === 'carrier-contact').map((e) => e.detail), end: events.find((e) => e.type === 'carrier-end')?.detail };
}

describe('contact and expiry timing', () => {
  it('a contact child fires only on contact; an expire child only on expiry; end on either', () => {
    const hits = fly({ children: [burst('contact', 0.3), burst('expire', 0.3), burst('end', 0.3)] });
    assert.equal(hits.end, 'contact');
    assert.ok((hits.run.ledger.dissipated.get('expire-missed') ?? 0) > 0, 'expire payload discarded on contact');
    const misses = fly({ yaw: Math.PI, children: [burst('contact', 0.3), burst('expire', 0.3), burst('end', 0.3)] });
    assert.equal(misses.end, 'expire');
    assert.ok((misses.run.ledger.dissipated.get('contact-unused') ?? 0) > 0, 'trigger payload never fires without a contact');
    for (const r of [hits, misses]) assert.ok(r.run.done && r.run.maxImbalance < 1e-9);
  });
});

describe('bounce and pierce', () => {
  it('bounces off the ground, then ends on the wall; contact children fire at each contact', () => {
    // Aimed down at 30 degrees from z = 1: it meets the ground first, bounces up, then meets the wall at x = 10.
    const r = fly({ pitch: -Math.PI / 6, bounces: 1, restitution: 1, children: [burst('contact', 1)] });
    assert.deepEqual(r.contacts, ['bounce']);
    assert.equal(r.end, 'contact');
    // Two contacts, each worth half of the contact payload (1 + bounces = 2): nothing is left unused.
    assert.equal(r.events.filter((e) => e.type === 'activate' && e.role === 'emit').length, 2);
    assert.equal(r.run.ledger.dissipated.get('contact-unused') ?? 0, 0);
    assert.ok(r.run.maxImbalance < 1e-9);
  });

  it('a reflection keeps restitution x speed and leaves the surface', () => {
    const r = fly({ pitch: -Math.PI / 6, bounces: 3, restitution: 0.5, duration: 0.6, children: [burst('end', 1)] });
    assert.deepEqual(r.contacts, ['bounce']);
    const after = r.events.find((e) => e.type === 'carrier-contact')!;
    assert.ok(after.pos![2] > 0, 'placed above the ground');
    assert.equal(r.end, 'expire');
  });

  it('pierces bodies while pierces remain, never strikes the same body twice, and the next body ends it', () => {
    const bodies = [{ id: 1, center: [4, 0, 1] as [number, number, number], radius: 0.5 }, { id: 2, center: [7, 0, 1] as [number, number, number], radius: 0.5 }];
    const r = fly({ pierce: 1, children: [burst('contact', 1)] }, { bodies });
    assert.deepEqual(r.contacts, ['pierce']);
    assert.equal(r.end, 'contact');
    const struck = r.ad.log.filter((c) => c.call === 'probe' && c.kind === 'body').map((c) => (c as { id?: unknown }).id);
    assert.deepEqual(struck, [1, 2]);
    assert.ok(r.run.maxImbalance < 1e-9);
  });

  it('contact energy is split over 1 + bounces + pierce possible contacts, continuously in those values', () => {
    const per = (bounces: number) => {
      const r = fly({ bounces, children: [burst('contact', 1)] });
      return r.events.find((e) => e.type === 'activate' && e.role === 'emit')!.energy!;
    };
    const a = per(1);
    const b = per(1.5);
    const c = per(2);
    assert.ok(a > b && b > c, `${a} > ${b} > ${c}`);
    assert.ok(Math.abs(a / b - 2.5 / 2) < 1e-9 && Math.abs(b / c - 3 / 2.5) < 1e-9);
  });
});

describe('steering via world lookup', () => {
  const creature = [{ id: 9, center: [8, 4, 1] as [number, number, number], radius: 0.6 }];

  it('homes on a located creature off its line of flight', () => {
    const straight = fly({ children: [burst('contact', 1)] }, { bodies: creature });
    assert.equal(straight.ad.log.filter((c) => c.call === 'probe' && c.kind === 'body').length, 0, 'flying straight, it misses');
    const homing = fly({ steer: 3, seek: P('creature'), range: 20, children: [burst('contact', 1)] }, { bodies: creature });
    assert.deepEqual(homing.ad.log.filter((c) => c.call === 'probe' && c.kind === 'body').map((c) => (c as { id?: unknown }).id), [9]);
    assert.ok(homing.run.done && homing.run.maxImbalance < 1e-9);
  });

  it('seek null returns toward the caster (boomerang); negative steer turns away', () => {
    const boomerang = fly({ steer: 4, seek: null, range: 100, duration: 3, children: [burst('end', 1)] }, { sourcePos: [0, 0, 1] });
    const end = boomerang.events.find((e) => e.type === 'carrier-end')!;
    assert.ok(Math.hypot(end.pos![0], end.pos![1]) < 4, `came back near the caster (${end.pos!.map((x) => x.toFixed(1))})`);
    const away = fly({ steer: -3, seek: P('creature'), range: 20, children: [burst('contact', 1)] }, { bodies: [{ id: 9, center: [8, 0.5, 1], radius: 0.6 }] });
    assert.equal(away.ad.log.filter((c) => c.call === 'probe' && c.kind === 'body').length, 0, 'it shies away from the creature');
  });
});

describe('speed change and growth', () => {
  it('accelerating and negative-gravity carriers', () => {
    // 0.3 s of flight at 20 m/s stays clear of the wall at x = 10.
    const at = (node: Partial<CarrierNode>) => fly({ duration: 0.3, ...node, children: [burst('expire', 1)] }).events.find((e) => e.type === 'carrier-end')!.pos!;
    assert.ok(at({ accel: 2 })[0] > at({})[0] + 1, 'accelerating carrier flies farther');
    assert.ok(at({ accel: -2 })[0] < at({})[0] - 1, 'decelerating carrier falls short');
    assert.ok(at({ gravityScale: -1 })[2] > 1.3, 'negative gravity lifts it');
  });

  it('a growing emission widens its region over its duration', () => {
    const ad = new ReferenceAdapter();
    const p = new Performer({ registry: reg, adapter: ad });
    p.perform(magic('ogmr.physical', [spell(emit({ duration: 1, radius: 2, growth: 4, channels: [ch(P('kinetic'), 1)] }))]), cast);
    for (let t = 0; t < 1.2; t += 1 / 30) p.tick(1 / 30);
    const radii = ad.log.filter((c) => c.call === 'deliver').map((c) => (c as { radius: number }).radius);
    for (let i = 1; i < radii.length; i++) assert.ok(radii[i]! >= radii[i - 1]!);
    assert.ok(radii[0]! < 2.2 && Math.abs(radii.at(-1)! - 8) < 0.01, `${radii[0]} -> ${radii.at(-1)}`);
  });
});

describe('the struck body as a subject', () => {
  it('a contact child senses the struck target itself ("crit on wet")', () => {
    // Body 1 is wet (sensed 100), body 2 is dry (sensed 0); the crit payload fires only on body 1.
    const crit = react({ when: 'contact', share: 0.5, trigger: 'sense', sensor: P('kinetic'), threshold: 20, duration: 0, children: [emit({ radius: 1.5, channels: [ch(P('cohesion'), 1, -1)] })] });
    const on = (id: number) =>
      fly({ children: [crit] }, { bodies: [{ id, center: [5, 0, 1], radius: 0.5 }], subjectSensed: { 1: 100, 2: 0 } }).ad.log.filter((c) => c.call === 'deliver' && c.concept === P('cohesion')).length;
    assert.equal(on(1), 1);
    assert.equal(on(2), 0);
  });
});

describe('carrier modifiers and native carriers', () => {
  const mods = [ch(P('drag'), 0.2, 0.5)];

  it('on simulated carriers, carrier modifiers have no realisation and are reported as unsupported', () => {
    const r = fly({ modifiers: mods, children: [burst('contact', 1)] });
    const e = r.events.find((x) => x.type === 'carrier-spawn')!.energy!;
    assert.ok(Math.abs((r.run.ledger.dissipated.get('unsupported') ?? 0) - 0.2 * e) < 1e-9);
    assert.ok(canonicalizeMagic(magic('ogmr.physical', [spell(carrier({ modifiers: mods, children: [] }))]), reg).spells.length === 1, 'a carrier with only modifiers is kept');
  });

  it('rapier3d moves carriers natively: real bounces off the ground, realised drag, the Performer keeps the energy', () => {
    const s = rapierScene();
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const plan = p.perform(magic('ogmr.physical', [spell(carrier({ speed: 6, pitch: -0.6, duration: 3, bounces: 2, restitution: 0.8, bodyRadius: 0.1, modifiers: mods, children: [burst('contact', 0.6)] }))]), { ...cast, origin: [0, 3, 1] });
    for (let t = 0; t < 4 && !plan.done; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
    }
    assert.equal(events.find((e) => e.type === 'carrier-spawn')!.detail, 'native');
    assert.ok(events.filter((e) => e.type === 'carrier-contact' && e.detail === 'bounce').length >= 1, 'bounced physically off the ground');
    assert.ok((plan.ledger.delivered.get(P('drag')) ?? 0) > 0, 'drag realised on the projectile');
    assert.equal(s.world.projectiles.size, 0, 'released when it ended');
    assert.ok(plan.done && plan.maxImbalance < 1e-9 && plan.stats.adapterErrors === 0);
    const modes = Object.fromEntries(plan.plan.entries().filter((e) => e.use === 'carrier').map((e) => [e.concept, e.mode]));
    assert.deepEqual(modes, { [P('drag')]: 'native' });
    s.dispose?.();
  });

  it('rapier3d native carriers pierce crates and hit the next one', () => {
    const s = rapierScene();
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const run = p.perform(magic('ogmr.physical', [spell(carrier({ speed: 30, duration: 2, gravityScale: 0, pierce: 1, bodyRadius: 0.1, children: [burst('contact', 1)] }))]), { ...cast, origin: [0, 0, 0.75] });
    for (let t = 0; t < 3 && !run.done; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
    }
    assert.deepEqual(events.filter((e) => e.type === 'carrier-contact').map((e) => e.detail), ['pierce']);
    assert.equal(events.find((e) => e.type === 'carrier-end')!.detail, 'contact');
    assert.ok(run.done && run.maxImbalance < 1e-9);
    s.dispose?.();
  });
});

describe('path carrier modifiers realised by a native-carrier world', () => {
  const W = (n: string) => `demo.wand:${n}`;
  const flight = (mods: ReturnType<typeof ch>[]) => {
    const s = rapierScene();
    const ys: number[] = [];
    const xs: number[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter });
    const run = p.perform(magic('demo.wand', [spell(carrier({ speed: 4, duration: 3, gravityScale: 0, bodyRadius: 0.1, modifiers: mods, children: [burst('end', 0.5)] }))]), { ...cast, origin: [0, 6, 2] });
    for (let t = 0; t < 3.5 && !run.done; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
      for (const pr of s.world.projectiles.values()) {
        const tr = pr.rb.translation();
        xs.push(tr.x);
        ys.push(tr.y);
      }
    }
    s.dispose?.();
    return { run, xs, ys };
  };

  it('wave: the projectile weaves sideways across its line of flight', () => {
    const straight = flight([]);
    const waved = flight([ch(W('wave'), 0.1, 0.5)]);
    const spread = (ys: number[]) => Math.max(...ys) - Math.min(...ys);
    assert.ok(spread(straight.ys) < 0.05 && spread(waved.ys) > 0.3, `sideways spread ${spread(straight.ys).toFixed(2)} vs ${spread(waved.ys).toFixed(2)} m`);
    assert.ok(waved.run.done && waved.run.maxImbalance < 1e-9);
  });

  it('orbit: the projectile circles its launch point instead of flying away', () => {
    const o = flight([ch(W('orbit'), 0.1, 0.5)]);
    const far = Math.max(...o.xs.map((x, i) => Math.hypot(x, o.ys[i]! - 6)));
    assert.ok(far < 3, `stays within ${far.toFixed(2)} m of the launch point (orbit radius 2 m)`);
    assert.ok(o.run.done && o.run.maxImbalance < 1e-9);
  });
});
