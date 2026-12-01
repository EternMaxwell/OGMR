/**
 * Carriers. The Performer owns a carrier's energy and timing: its instances, its children, and what
 * each contact fires. How it moves and what a contact does to it is physics, so it is the world's:
 * carrier modifiers, concepts a lexicon declares, ask for it. The Performer never moves a carrier:
 * the reference world's own carriers fall under its gravity and end at their first contact, and a
 * world that moves none lets carriers dissipate. The root lexicon's motion (gravity,
 * thrust, bounce, restitution, pierce, homing, recall, jitter) is realised here by the root's carrier
 * kit on the reference world, and by the Rapier world with its own physics.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { carrier, ch, emit, magic, react, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import type { CarrierNode, SpellNode } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import type { Adapter } from '../src/performer/port.ts';
import { ReferenceAdapter, type ReferenceOptions } from '../src/performer/reference.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { motion, PhysicalCarriers, readMotion, type CarrierKitOptions } from '../lexicons/physical-carriers.ts';
import { rapierScene } from '../worlds/scenes.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const cast = { origin: [0, 0, 1] as [number, number, number], forward: [1, 0, 0] as [number, number, number], normal: [0, 0, 1] as [number, number, number], budget: 1000 };
const burst = (when: SpellNode['when'], share = 0.5) => emit({ when, share, radius: 1, channels: [ch(P('kinetic'), 1)] });

/** The reference world, with its own carriers or moving them with the root lexicon's kit. */
function world(opts: ReferenceOptions, kit?: CarrierKitOptions): { ad: ReferenceAdapter; adapter: Adapter; step: (dt: number) => void } {
  const ad = new ReferenceAdapter(opts);
  if (!kit) return { ad, adapter: ad, step: (dt) => ad.step(dt) };
  const carriers = new PhysicalCarriers({ dims: 3, gravity: ad.gravity, probe: (a, b, r, s, i) => ad.probe(a, b, r, s, i), locate: (q) => ad.locate(q) }, kit);
  const adapter: Adapter = {
    capabilities: () => ({ ...ad.capabilities(), carrierModifiers: carriers.concepts }),
    deliver: (d) => ad.deliver(d),
    sense: (q) => ad.sense(q),
    applyModifier: (m) => ad.applyModifier(m),
    revokeModifier: (h) => ad.revokeModifier(h),
    launchCarrier: (l) => carriers.launch(l),
    trackCarrier: (h) => carriers.track(h),
    releaseCarrier: (h) => carriers.release(h),
  };
  return { ad, adapter, step: (dt) => carriers.step(dt) };
}

/** Run one carrier; returns the run, its events and the reference adapter's log. */
function fly(node: Partial<CarrierNode> & Pick<CarrierNode, 'children'>, opts: ReferenceOptions = {}, kit?: CarrierKitOptions, seconds = 6) {
  const w = world(opts, kit);
  const events: PerformerEvent[] = [];
  const p = new Performer({ registry: reg, adapter: w.adapter, onEvent: (e) => events.push(e) });
  const run = p.perform(magic('ogmr.physical', [spell(carrier({ speed: 20, duration: 2, ...node }))]), cast);
  for (let t = 0; t < seconds && !run.done; t += 1 / 30) {
    p.tick(1 / 30);
    w.step(1 / 30);
  }
  const probed = (kind: string) => w.ad.log.filter((c) => c.call === 'probe' && c.kind === kind).map((c) => (c as { id?: unknown }).id);
  return { run, events, ad: w.ad, probed, contacts: events.filter((e) => e.type === 'carrier-contact').map((e) => e.detail), end: events.find((e) => e.type === 'carrier-end') };
}
const KIT: CarrierKitOptions = {};
const level = motion.gravity(0);

describe('the Performer never moves a carrier; the reference world moves its own', () => {
  it('a world that moves no carriers: the carrier and all it carries dissipate, and the plan says so', () => {
    const r = fly({ modifiers: [level], children: [burst('contact', 0.5), burst('end', 0.5)] }, { carriers: false });
    assert.equal(r.run.stats.carriersSpawned, 0);
    assert.equal(r.run.ledger.totalDelivered, 0);
    assert.ok(Math.abs((r.run.ledger.dissipated.get('unsupported') ?? 0) - 1000) < 1e-9, 'everything the carrier held dissipates as unsupported');
    assert.ok(r.run.plan.report().includes('carriers -> dissipate (the world moves none)'), r.run.plan.report().join('\n'));
    assert.ok(!r.ad.log.some((c) => c.call === 'probe' || c.call === 'launch'), "nothing moves or probes on the carrier's behalf");
    assert.ok(r.run.done && r.run.maxImbalance < 1e-9);
  });

  it('a world may refuse a carrier: its energy is unabsorbed', () => {
    const ad = new ReferenceAdapter();
    ad.launchCarrier = () => null;
    const p = new Performer({ registry: reg, adapter: ad });
    const run = p.perform(magic('ogmr.physical', [spell(carrier({ speed: 20, duration: 2, children: [burst('end', 1)] }))]), cast);
    p.tick(1 / 30);
    assert.ok(Math.abs((run.ledger.dissipated.get('unabsorbed') ?? 0) - 0.98 * 1000) < 1e-9 && run.done);
  });

  it('a contact child fires only on contact; an expire child only on expiry; end on either', () => {
    const hits = fly({ children: [burst('contact', 0.3), burst('expire', 0.3), burst('end', 0.3)] });
    assert.equal(hits.end?.detail, 'contact');
    assert.ok((hits.run.ledger.dissipated.get('expire-missed') ?? 0) > 0, 'expire payload discarded on contact');
    // Backwards for 0.3 s: it falls 0.44 m, so it expires in the air.
    const misses = fly({ yaw: Math.PI, duration: 0.3, children: [burst('contact', 0.3), burst('expire', 0.3), burst('end', 0.3)] });
    assert.equal(misses.end?.detail, 'expire');
    assert.ok((misses.run.ledger.dissipated.get('contact-unused') ?? 0) > 0, 'trigger payload never fires without a contact');
    for (const r of [hits, misses]) assert.ok(r.run.done && r.run.maxImbalance < 1e-9);
  });

  it('falls under the world gravity and ends at its first contact; motion it asks for is unsupported', () => {
    const r = fly({ modifiers: [level, motion.bounce(3)], children: [burst('contact', 1)] });
    assert.deepEqual(r.contacts, ['surface'], 'one contact: the ground, short of the wall');
    assert.ok(r.end!.pos![0] < 10 && r.end!.pos![2] < 0.2, `on the ground before the wall (${r.end!.pos!.map((x) => x.toFixed(2))})`);
    const e = r.events.find((x) => x.type === 'carrier-spawn')!.energy!;
    assert.ok(Math.abs((r.run.ledger.dissipated.get('unsupported') ?? 0) - 0.02 * e) < 1e-9, 'both modifiers dissipate as unsupported');
    assert.equal(canonicalizeMagic(magic('ogmr.physical', [spell(carrier({ modifiers: [level], children: [] }))]), reg).spells.length, 0, 'a carrier with nothing to carry is pruned, whatever motion it asks for');
  });

  it('each contact fires perContact of the contact children, continuously; the rest is unused at the end', () => {
    const first = (perContact: number) => {
      const r = fly({ perContact, children: [burst('contact', 1)] });
      return { e: r.events.find((x) => x.type === 'activate' && x.role === 'emit')!.energy!, unused: r.run.ledger.dissipated.get('contact-unused') ?? 0 };
    };
    const a = first(1);
    const b = first(0.5);
    const c = first(0.25);
    assert.ok(Math.abs(a.e / b.e - 2) < 1e-9 && Math.abs(b.e / c.e - 2) < 1e-9, `${a.e} : ${b.e} : ${c.e}`);
    assert.ok(a.unused < 1e-9 && Math.abs(b.unused - b.e) < 1e-9, 'one contact: what it did not fire is unused');
  });

  it('a contact child senses the struck target itself ("crit on wet")', () => {
    // Body 1 is wet (sensed 100), body 2 is dry (sensed 0); the crit payload fires only on body 1.
    const crit = react({ when: 'contact', share: 0.5, trigger: 'sense', sensor: P('kinetic'), threshold: 20, duration: 0, children: [emit({ radius: 1.5, channels: [ch(P('cohesion'), 1, -1)] })] });
    const on = (id: number) =>
      fly({ children: [crit] }, { bodies: [{ id, center: [5, 0, 1], radius: 0.5 }], subjectSensed: { 1: 100, 2: 0 } }).ad.log.filter((c) => c.call === 'deliver' && c.concept === P('cohesion')).length;
    assert.equal(on(1), 1);
    assert.equal(on(2), 0);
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

describe('the root lexicon\'s motion, realised by its carrier kit', () => {
  it('reads values in each modifier\'s algebra: gravity scale, counts, restitution, turn rates', () => {
    const app = (c: { concept: string; value: number }) => {
      const d = reg.energetic(c.concept)!;
      if (d.kind !== 'modifier') throw new Error(c.concept);
      const s = c.value;
      const v = d.neutral + (s >= 0 ? s * (d.bounds[1] - d.neutral) : -s * (d.bounds[0] - d.neutral));
      return { concept: c.concept, value: v, strength: s, region: { center: [0, 0, 0] as [number, number, number], radius: 1, coneCos: -1, forward: [1, 0, 0] as [number, number, number] } };
    };
    const m = readMotion([motion.gravity(0.2), motion.bounce(6), motion.restitution(0.85), motion.pierce(3), motion.homing(3), motion.thrust(1.5)].map(app));
    const near = (a: number, b: number) => Math.abs(a - b) < 1e-9;
    assert.ok(near(m.gravityScale, 0.2) && m.bounces === 6 && near(m.restitution, 0.85) && m.pierces === 3 && near(m.homing, 3) && near(m.thrust, 1.5), JSON.stringify(m));
  });

  it('bounces off the ground, then stops at the wall; contact children fire at each contact', () => {
    // Aimed down at 30 degrees from z = 1: it meets the ground first, bounces up, then meets the wall at x = 10.
    const r = fly({ pitch: -Math.PI / 6, perContact: 0.5, modifiers: [level, motion.bounce(1)], children: [burst('contact', 1)] }, {}, KIT);
    assert.deepEqual(r.contacts, ['surface', 'surface']);
    assert.equal(r.end?.detail, 'contact');
    assert.ok(r.end!.pos![0] > 9, 'ended at the wall');
    assert.equal(r.events.filter((e) => e.type === 'activate' && e.role === 'emit').length, 2);
    assert.ok((r.run.ledger.dissipated.get('contact-unused') ?? 0) < 1e-9, 'two contacts at half each: nothing unused');
    assert.ok(r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0);
  });

  it('a reflection keeps restitution x speed and leaves the surface', () => {
    const r = fly({ pitch: -Math.PI / 6, duration: 0.6, modifiers: [level, motion.bounce(3), motion.restitution(0.5)], children: [burst('end', 1)] }, {}, KIT);
    assert.deepEqual(r.contacts, ['surface']);
    assert.ok(r.events.find((e) => e.type === 'carrier-contact')!.pos![2] > 0, 'reported just above the ground');
    assert.equal(r.end?.detail, 'expire');
  });

  it('pierces bodies while pierces remain, never strikes the same body twice, and the next body stops it', () => {
    const bodies = [{ id: 1, center: [4, 0, 1] as [number, number, number], radius: 0.5 }, { id: 2, center: [7, 0, 1] as [number, number, number], radius: 0.5 }];
    const r = fly({ modifiers: [level, motion.pierce(1)], children: [burst('contact', 1)] }, { bodies }, KIT);
    assert.deepEqual(r.contacts, ['body', 'body']);
    assert.equal(r.end?.detail, 'contact');
    assert.deepEqual(r.probed('body'), [1, 2]);
    assert.ok(r.run.maxImbalance < 1e-9);
  });

  it('homes on a located creature off its line of flight; negative homing turns away', () => {
    const creature = [{ id: 9, center: [8, 4, 1] as [number, number, number], radius: 0.6 }];
    assert.deepEqual(fly({ modifiers: [level], children: [burst('contact', 1)] }, { bodies: creature }, KIT).probed('body'), [], 'flying straight, it misses');
    const homing = fly({ modifiers: [level, motion.homing(3)], children: [burst('contact', 1)] }, { bodies: creature }, KIT);
    assert.deepEqual(homing.probed('body'), [9]);
    assert.ok(homing.run.done && homing.run.maxImbalance < 1e-9);
    const away = fly({ modifiers: [level, motion.homing(-3)], children: [burst('contact', 1)] }, { bodies: [{ id: 9, center: [8, 0.5, 1], radius: 0.6 }] }, KIT);
    assert.deepEqual(away.probed('body'), [], 'it shies away from the creature');
  });

  it('recall turns back toward the caster (a boomerang)', () => {
    const r = fly({ duration: 3, modifiers: [level, motion.recall(4)], children: [burst('end', 1)] }, { sourcePos: [0, 0, 1] }, KIT);
    assert.ok(Math.hypot(r.end!.pos![0], r.end!.pos![1]) < 4, `came back near the caster (${r.end!.pos!.map((x) => x.toFixed(1))})`);
  });

  it('thrust speeds a carrier up or slows it; gravity scales the fall', () => {
    // 0.3 s of flight at 20 m/s stays clear of the wall at x = 10.
    const at = (mods: CarrierNode['modifiers']) => fly({ duration: 0.3, modifiers: mods, children: [burst('expire', 1)] }, {}, KIT).end!.pos!;
    assert.ok(at([level, motion.thrust(2)])[0] > at([level])[0] + 1, 'accelerating carrier flies farther');
    assert.ok(at([level, motion.thrust(-2)])[0] < at([level])[0] - 1, 'decelerating carrier falls short');
    assert.ok(at([motion.gravity(-1)])[2] > 1.3, 'negative gravity lifts it');
    assert.ok(at([])[2] < at([level])[2] - 0.3, 'without a gravity modifier it falls');
  });

  it('jitter is randomness as a concept: the world draws it, and a world seed repeats it', () => {
    const end = (seed: number, rate: number) => fly({ duration: 0.4, modifiers: [level, motion.jitter(rate)], children: [burst('expire', 1)] }, {}, { seed }).end!.pos!;
    assert.deepEqual(end(7, 6), end(7, 6), 'same seed, same path');
    assert.notDeepEqual(end(7, 6), end(8, 6), 'another seed, another path');
    assert.ok(Math.abs(end(7, 0)[1]) < 1e-9, 'no jitter: straight');
    assert.ok(Math.abs(end(7, 6)[1]) > 1e-3, 'jitter wanders off the line');
  });
});

describe('the root lexicon\'s motion, realised by a world with its own physics (rapier3d)', () => {
  const drag = ch(P('drag'), 0.2, 0.5);

  it('real bounces off the ground, realised drag; the Performer keeps the energy', () => {
    const s = rapierScene();
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const run = p.perform(magic('ogmr.physical', [spell(carrier({ speed: 6, pitch: -0.6, duration: 3, bodyRadius: 0.1, perContact: 1 / 3, modifiers: [motion.bounce(2), motion.restitution(0.8), drag], children: [burst('contact', 0.6)] }))]), { ...cast, origin: [0, 3, 1] });
    for (let t = 0; t < 4 && !run.done; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
    }
    assert.ok(events.filter((e) => e.type === 'carrier-contact' && e.detail === 'surface').length >= 2, 'bounced physically off the ground');
    assert.ok((run.ledger.delivered.get(P('drag')) ?? 0) > 0, 'drag realised on the projectile');
    assert.equal(s.world.projectiles.size, 0, 'released when it ended');
    assert.ok(run.done && run.maxImbalance < 1e-9 && run.stats.adapterErrors === 0);
    const modes = Object.fromEntries(run.plan.entries().filter((e) => e.use === 'carrier').map((e) => [e.concept, e.mode]));
    assert.deepEqual(modes, { [P('bounce')]: 'native', [P('restitution')]: 'native', [P('drag')]: 'native' });
    s.dispose?.();
  });

  it('Rapier carriers pierce crates and stop at the next one', () => {
    const s = rapierScene();
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const run = p.perform(magic('ogmr.physical', [spell(carrier({ speed: 30, duration: 2, bodyRadius: 0.1, modifiers: [level, motion.pierce(1)], children: [burst('contact', 1)] }))]), { ...cast, origin: [0, 0, 0.75] });
    for (let t = 0; t < 3 && !run.done; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
    }
    assert.deepEqual(events.filter((e) => e.type === 'carrier-contact').map((e) => e.detail), ['body', 'body']);
    assert.equal(events.find((e) => e.type === 'carrier-end')!.detail, 'contact');
    assert.ok(run.done && run.maxImbalance < 1e-9);
    s.dispose?.();
  });
});

describe('path carrier modifiers declared by a game lexicon (demo.wand), realised by rapier3d', () => {
  const W = (n: string) => `demo.wand:${n}`;
  const flight = (mods: ReturnType<typeof ch>[]) => {
    const s = rapierScene();
    const ys: number[] = [];
    const xs: number[] = [];
    const p = new Performer({ registry: reg, adapter: s.adapter });
    const run = p.perform(magic('demo.wand', [spell(carrier({ speed: 4, duration: 3, bodyRadius: 0.1, modifiers: [level, ...mods], children: [burst('end', 0.5)] }))]), { ...cast, origin: [0, 6, 2] });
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
