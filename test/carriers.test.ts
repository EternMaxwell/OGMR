import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ch, edge, emit, gate, inst, leafSpell, link, magic, port, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import type { FlowEvent } from '../src/format/spec.ts';
import type { Channel, FlowEdge, FlowNode } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import type { Adapter } from '../src/performer/port.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { motion, PhysicalCarriers, readMotion, type CarrierKitOptions } from '../kits/physical-carriers.ts';
import { ReferenceAdapter, type ReferenceOptions } from '../kits/reference.ts';
import { makeSpatialLocus, mergeSpatialLoci, spatial, type SpatialLocus } from '../kits/spatial.ts';
import { rapierScene } from '../worlds/scenes.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const cast = { locus: makeSpatialLocus([0, 0, 1], [1, 0, 0], [0, 0, 1], 3), budget: 1000 };
const burstNode = () => emit({ scope: spatial.sphere(1, 1), channels: [ch(P('kinetic'), 1)] });

function world(opts: ReferenceOptions, kit?: CarrierKitOptions): { ad: ReferenceAdapter; adapter: Adapter<SpatialLocus>; step: (dt: number) => void } {
  const ad = new ReferenceAdapter(opts);
  if (!kit) return { ad, adapter: ad, step: (dt) => ad.step(dt) };
  const carriers = new PhysicalCarriers({ dims: 3, gravity: ad.gravity, probe: (a, b, r, s, i) => ad.probe(a, b, r, s, i), locate: (q) => ad.locate(q) }, kit);
  const adapter: Adapter<SpatialLocus> = {
    capabilities: () => ({ ...ad.capabilities(), aspects: [...new Set([...(ad.capabilities().aspects ?? []), ...carriers.concepts])] }),
    deliver: (d) => ad.deliver(d),
    sense: (q) => ad.sense(q),
    applyModifier: (m) => ad.applyModifier(m),
    revokeModifier: (h) => ad.revokeModifier(h),
    launchCarrier: (l) => carriers.launch(l),
    trackCarrier: (h) => carriers.track(h),
    releaseCarrier: (h) => carriers.release(h),
    mergeLoci: (entries) => mergeSpatialLoci(entries),
  };
  return { ad, adapter, step: (dt) => carriers.step(dt) };
}

interface FlySpec {
  speed?: number;
  yaw?: number;
  pitch?: number;
  duration?: number;
  perContact?: number;
  modifiers?: Channel[];
  links: Array<{ event: FlowEvent; weight: number; nodes: FlowNode[]; edges?: FlowEdge[] }>;
}

function fly(spec: FlySpec, opts: ReferenceOptions = {}, kit?: CarrierKitOptions, seconds = 6) {
  const w = world(opts, kit);
  const events: PerformerEvent<SpatialLocus>[] = [];
  const p = new Performer<SpatialLocus>({ registry: reg, adapter: w.adapter, onEvent: (e) => events.push(e) });
  const root = propagate({
    duration: spec.duration ?? 2,
    perContact: spec.perContact ?? 1,
    scope: spatial.ballistic({ speed: spec.speed ?? 20, yaw: spec.yaw ?? 0, pitch: spec.pitch ?? 0 }),
    modifiers: spec.modifiers ?? [],
  });
  const nodes: FlowNode[] = [root];
  const edges: FlowEdge[] = [];
  for (const l of spec.links) {
    const base = nodes.length;
    nodes.push(...l.nodes);
    edges.push(edge(0, l.event, base, l.weight));
    for (const ie of l.edges ?? []) edges.push(edge(base + ie.from, ie.event, base + ie.to, ie.weight));
  }
  const run = p.perform(magic('ogmr.physical', [spell(nodes, edges)]), cast);
  for (let t = 0; t < seconds && !run.done; t += 1 / 30) {
    p.tick(1 / 30);
    w.step(1 / 30);
  }
  const probed = (kind: string) => w.ad.log.filter((c) => c.call === 'probe' && c.kind === kind).map((c) => (c as { id?: unknown }).id);
  return {
    run,
    events,
    ad: w.ad,
    probed,
    contacts: events.filter((e) => e.type === 'carrier-contact').map((e) => e.detail),
    end: events.find((e) => e.type === 'carrier-end'),
  };
}

const KIT: CarrierKitOptions = {};
const level = motion.gravity(0);

describe('the Performer never moves a carrier; the reference world moves its own', () => {
  it('a world moving no carriers dissipates propagate and reports it in the plan', () => {
    const r = fly({ modifiers: [level], links: [{ event: 'contact', weight: 0.5, nodes: [burstNode()] }, { event: 'end', weight: 0.5, nodes: [burstNode()] }] }, { carriers: false });
    assert.equal(r.run.stats.carriersSpawned, 0);
    assert.equal(r.run.ledger.totalDelivered, 0);
    assert.ok(Math.abs((r.run.ledger.dissipated.get('unsupported') ?? 0) - 1000) < 1e-9);
    assert.ok(r.run.plan.report().includes('propagate -> dissipate (the world moves none)'));
    assert.ok(!r.ad.log.some((c) => c.call === 'probe' || c.call === 'launch'));
    assert.ok(r.run.done && r.run.maxImbalance < 1e-9);
  });

  it('a world may refuse a carrier: its flux dissipates as unabsorbed', () => {
    const ad = new ReferenceAdapter();
    ad.launchCarrier = () => null;
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad });
    const run = p.perform(magic('ogmr.physical', [spell([propagate({ duration: 2, scope: spatial.ballistic({ speed: 20 }) }), burstNode()], [edge(0, 'end', 1, 1)])]), cast);
    p.tick(1 / 30);
    assert.ok(Math.abs((run.ledger.dissipated.get('unabsorbed') ?? 0) - 0.98 * 1000) < 1e-9 && run.done);
  });

  it('contact fires only on contact; expire only on expiry; end on either', () => {
    const links = [
      { event: 'contact' as const, weight: 0.3, nodes: [burstNode()] },
      { event: 'expire' as const, weight: 0.3, nodes: [burstNode()] },
      { event: 'end' as const, weight: 0.3, nodes: [burstNode()] },
    ];
    const hits = fly({ links });
    assert.equal(hits.end?.detail, 'contact');
    assert.ok((hits.run.ledger.dissipated.get('expire-missed') ?? 0) > 0);
    const misses = fly({ yaw: Math.PI, duration: 0.3, links });
    assert.equal(misses.end?.detail, 'expire');
    assert.ok((misses.run.ledger.dissipated.get('contact-unused') ?? 0) > 0);
    for (const r of [hits, misses]) assert.ok(r.run.done && r.run.maxImbalance < 1e-9);
  });

  it('falls under world gravity and stops at first contact; unsupported modifiers dissipate', () => {
    const r = fly({ modifiers: [level, motion.bounce(3)], links: [{ event: 'contact', weight: 1, nodes: [burstNode()] }] });
    assert.deepEqual(r.contacts, ['surface']);
    assert.ok(r.end!.locus!.pos[0] < 10 && r.end!.locus!.pos[2] < 0.2);
    const e = r.events.find((x) => x.type === 'carrier-spawn')!.flux!;
    assert.ok(Math.abs((r.run.ledger.dissipated.get('unsupported') ?? 0) - 0.02 * e) < 1e-9);
    assert.equal(canonicalizeMagic(magic('ogmr.physical', [leafSpell(propagate({ modifiers: [level] }))]), reg).instances.length, 0);
  });

  it('each contact fires perContact of contact edges; unused remainder dissipates at end', () => {
    const first = (perContact: number) => {
      const r = fly({ perContact, links: [{ event: 'contact', weight: 1, nodes: [burstNode()] }] });
      return { e: r.events.find((x) => x.type === 'activate' && x.role === 'emit')!.flux!, unused: r.run.ledger.dissipated.get('contact-unused') ?? 0 };
    };
    const [a, b, c] = [first(1), first(0.5), first(0.25)];
    assert.ok(Math.abs(a.e / b.e - 2) < 1e-9 && Math.abs(b.e / c.e - 2) < 1e-9);
    assert.ok(a.unused < 1e-9 && Math.abs(b.unused - b.e) < 1e-9);
  });

  it('contact gate senses struck target itself ("crit on wet")', () => {
    const on = (id: number) => {
      const w = world({ bodies: [{ id, center: [5, 0, 1], radius: 0.5 }], subjectSensed: { 1: 100, 2: 0 } });
      const p = new Performer<SpatialLocus>({ registry: reg, adapter: w.adapter });
      const m = magic(
        'ogmr.physical',
        [
          spell([propagate({ duration: 2, scope: spatial.ballistic({ speed: 20 }), modifiers: [level] }), port(0)], [edge(0, 'contact', 1, 0.5)]),
          spell(
            [
              gate({ trigger: 'sense', sensor: P('kinetic'), threshold: 20, duration: 0, scope: spatial.sphere(1, 1) }),
              emit({ scope: spatial.sphere(1.5, 1), channels: [ch(P('cohesion'), 1, -1)] }),
            ],
            [edge(0, 'start', 1, 1)],
          ),
        ],
        { instances: [inst(0), inst(1)], entry: [1, 0], links: [link(0, 0, 1)] },
      );
      const run = p.perform(m, cast);
      for (let t = 0; t < 4 && !run.done; t += 1 / 30) {
        p.tick(1 / 30);
        w.step(1 / 30);
      }
      return w.ad.log.filter((c) => c.call === 'deliver' && c.concept === P('cohesion')).length;
    };
    assert.equal(on(1), 1);
    assert.equal(on(2), 0);
  });

  it('a growing emission widens its region over its duration via P3 growth aspect', () => {
    const ad = new ReferenceAdapter();
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad });
    p.perform(magic('ogmr.physical', [leafSpell(emit({ duration: 1, scope: spatial.sphere(2, 1), aspects: [spatial.growth(4)], channels: [ch(P('kinetic'), 1)] }))]), cast);
    for (let t = 0; t < 1.2; t += 1 / 30) p.tick(1 / 30);
    const radii = ad.log.filter((c) => c.call === 'deliver').map((c) => (c as { radius: number }).radius);
    for (let i = 1; i < radii.length; i++) assert.ok(radii[i]! >= radii[i - 1]!);
    assert.ok(radii[0]! < 2.2 && Math.abs(radii.at(-1)! - 8) < 0.01);
  });
});

describe("the root lexicon's motion realised by PhysicalCarriers kit", () => {
  it('reads values in each modulation algebra', () => {
    const app = (c: { concept: string; value: number }) => {
      const d = reg.flux(c.concept)!;
      if (d.kind !== 'modulation') throw new Error(c.concept);
      const s = c.value;
      const v = d.neutral + (s >= 0 ? s * (d.bounds[1] - d.neutral) : -s * (d.bounds[0] - d.neutral));
      return { concept: c.concept, value: v, strength: s };
    };
    const m = readMotion([motion.gravity(0.2), motion.bounce(6), motion.restitution(0.85), motion.pierce(3), motion.homing(3), motion.thrust(1.5)].map(app));
    const near = (a: number, b: number) => Math.abs(a - b) < 1e-9;
    assert.ok(near(m.gravityScale, 0.2) && m.bounces === 6 && near(m.restitution, 0.85) && m.pierces === 3 && near(m.homing, 3) && near(m.thrust, 1.5));
  });

  it('bounces off ground, stops at wall; contact nodes fire at each contact', () => {
    const r = fly({ pitch: -Math.PI / 6, perContact: 0.5, modifiers: [level, motion.bounce(1)], links: [{ event: 'contact', weight: 1, nodes: [burstNode()] }] }, {}, KIT);
    assert.deepEqual(r.contacts, ['surface', 'surface']);
    assert.equal(r.end?.detail, 'contact');
    assert.ok(r.end!.locus!.pos[0] > 9);
    assert.equal(r.events.filter((e) => e.type === 'activate' && e.role === 'emit').length, 2);
    assert.ok((r.run.ledger.dissipated.get('contact-unused') ?? 0) < 1e-9);
    assert.ok(r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0);
  });

  it('reflection keeps restitution x speed and leaves surface', () => {
    const r = fly({ pitch: -Math.PI / 6, duration: 0.6, modifiers: [level, motion.bounce(3), motion.restitution(0.5)], links: [{ event: 'end', weight: 1, nodes: [burstNode()] }] }, {}, KIT);
    assert.deepEqual(r.contacts, ['surface']);
    assert.ok(r.events.find((e) => e.type === 'carrier-contact')!.locus!.pos[2] > 0);
    assert.equal(r.end?.detail, 'expire');
  });

  it('pierces bodies while pierces remain and stops at the next body', () => {
    const bodies = [{ id: 1, center: [4, 0, 1] as [number, number, number], radius: 0.5 }, { id: 2, center: [7, 0, 1] as [number, number, number], radius: 0.5 }];
    const r = fly({ modifiers: [level, motion.pierce(1)], links: [{ event: 'contact', weight: 1, nodes: [burstNode()] }] }, { bodies }, KIT);
    assert.deepEqual(r.contacts, ['body', 'body']);
    assert.equal(r.end?.detail, 'contact');
    assert.deepEqual(r.probed('body'), [1, 2]);
    assert.ok(r.run.maxImbalance < 1e-9);
  });

  it('homes on a located creature; negative homing turns away', () => {
    const creature = [{ id: 9, center: [8, 4, 1] as [number, number, number], radius: 0.6 }];
    assert.deepEqual(fly({ modifiers: [level], links: [{ event: 'contact', weight: 1, nodes: [burstNode()] }] }, { bodies: creature }, KIT).probed('body'), []);
    const homing = fly({ modifiers: [level, motion.homing(3)], links: [{ event: 'contact', weight: 1, nodes: [burstNode()] }] }, { bodies: creature }, KIT);
    assert.deepEqual(homing.probed('body'), [9]);
    assert.ok(homing.run.done && homing.run.maxImbalance < 1e-9);
    const away = fly({ modifiers: [level, motion.homing(-3)], links: [{ event: 'contact', weight: 1, nodes: [burstNode()] }] }, { bodies: [{ id: 9, center: [8, 0.5, 1], radius: 0.6 }] }, KIT);
    assert.deepEqual(away.probed('body'), []);
  });

  it('recall turns back toward the caster (boomerang)', () => {
    const r = fly({ duration: 3, modifiers: [level, motion.recall(4)], links: [{ event: 'end', weight: 1, nodes: [burstNode()] }] }, { sourcePos: [0, 0, 1] }, KIT);
    assert.ok(Math.hypot(r.end!.locus!.pos[0], r.end!.locus!.pos[1]) < 4);
  });

  it('thrust speeds/slows carrier; gravity scales fall', () => {
    const at = (mods: Channel[]) => fly({ duration: 0.3, modifiers: mods, links: [{ event: 'expire', weight: 1, nodes: [burstNode()] }] }, {}, KIT).end!.locus!.pos;
    assert.ok(at([level, motion.thrust(2)])[0] > at([level])[0] + 1);
    assert.ok(at([level, motion.thrust(-2)])[0] < at([level])[0] - 1);
    assert.ok(at([motion.gravity(-1)])[2] > 1.3);
    assert.ok(at([])[2] < at([level])[2] - 0.3);
  });

  it('jitter is deterministic per world seed', () => {
    const end = (seed: number, rate: number) => fly({ duration: 0.4, modifiers: [level, motion.jitter(rate)], links: [{ event: 'expire', weight: 1, nodes: [burstNode()] }] }, {}, { seed }).end!.locus!.pos;
    assert.deepEqual(end(7, 6), end(7, 6));
    assert.notDeepEqual(end(7, 6), end(8, 6));
    assert.ok(Math.abs(end(7, 0)[1]) < 1e-9);
    assert.ok(Math.abs(end(7, 6)[1]) > 1e-3);
  });
});

describe("the root lexicon's motion realised by Rapier 3D", () => {
  const drag = ch(P('drag'), 0.2, 0.5);

  it('real ground bounces and realised drag; Performer conserves flux', () => {
    const s = rapierScene();
    const events: PerformerEvent<SpatialLocus>[] = [];
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const m = magic('ogmr.physical', [
      spell([
        propagate({ duration: 3, perContact: 1 / 3, scope: spatial.ballistic({ speed: 6, pitch: -0.6, bodyRadius: 0.1 }), modifiers: [motion.bounce(2), motion.restitution(0.8), drag] }),
        burstNode(),
      ], [edge(0, 'contact', 1, 0.6)]),
    ]);
    const run = p.perform(m, { locus: makeSpatialLocus([0, 3, 1], [1, 0, 0], [0, 0, 1], 3), budget: 1000 });
    for (let t = 0; t < 4 && !run.done; t += 1 / 30) {
      p.tick(1 / 30);
      s.step(1 / 30);
    }
    assert.ok(events.filter((e) => e.type === 'carrier-contact' && e.detail === 'surface').length >= 2);
    assert.ok((run.ledger.delivered.get(P('drag')) ?? 0) > 0);
    assert.equal(s.world.projectiles.size, 0);
    assert.ok(run.done && run.maxImbalance < 1e-9 && run.stats.adapterErrors === 0);
    const modes = Object.fromEntries(run.plan.entries().filter((e) => e.use === 'aspect').map((e) => [e.concept, e.mode]));
    assert.deepEqual(modes, { [P('bounce')]: 'native', [P('restitution')]: 'native', [P('drag')]: 'native' });
    s.dispose?.();
  });

  it('Rapier carriers pierce crates and stop at the next one', () => {
    const s = rapierScene();
    const events: PerformerEvent<SpatialLocus>[] = [];
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: s.adapter, onEvent: (e) => events.push(e) });
    const m = magic('ogmr.physical', [
      spell([
        propagate({ duration: 2, scope: spatial.ballistic({ speed: 30, bodyRadius: 0.1 }), modifiers: [level, motion.pierce(1)] }),
        burstNode(),
      ], [edge(0, 'contact', 1, 1)]),
    ]);
    const run = p.perform(m, { locus: makeSpatialLocus([0, 0, 0.75], [1, 0, 0], [0, 0, 1], 3), budget: 1000 });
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

describe('path modifiers declared by demo.wand realised by rapier3d', () => {
  const W = (n: string) => `demo.wand:${n}`;
  const flight = (mods: Channel[]) => {
    const s = rapierScene();
    const ys: number[] = [];
    const xs: number[] = [];
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: s.adapter });
    const m = magic('demo.wand', [
      spell([
        propagate({ duration: 3, scope: spatial.ballistic({ speed: 4, bodyRadius: 0.1 }), modifiers: [level, ...mods] }),
        burstNode(),
      ], [edge(0, 'end', 1, 0.5)]),
    ]);
    const run = p.perform(m, { locus: makeSpatialLocus([0, 6, 2], [1, 0, 0], [0, 0, 1], 3), budget: 1000 });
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

  it('wave weaves sideways across its flight line', () => {
    const straight = flight([]);
    const waved = flight([ch(W('wave'), 0.1, 0.5)]);
    const spread = (ys: number[]) => Math.max(...ys) - Math.min(...ys);
    assert.ok(spread(straight.ys) < 0.05 && spread(waved.ys) > 0.3);
    assert.ok(waved.run.done && waved.run.maxImbalance < 1e-9);
  });

  it('orbit circles its launch point', () => {
    const o = flight([ch(W('orbit'), 0.1, 0.5)]);
    const far = Math.max(...o.xs.map((x, i) => Math.hypot(x, o.ys[i]! - 6)));
    assert.ok(far < 3);
    assert.ok(o.run.done && o.run.maxImbalance < 1e-9);
  });
});
