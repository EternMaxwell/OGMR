/**
 * Visual-validation regression tests (`staged.test.ts`), migrated to `ogmr/0.8`.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ch, edge, emit, gate, inst, link, magic, port, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { TokenCodec } from '../src/format/codec/tokens.ts';
import type { Magic, PropagateNode } from '../src/format/types.ts';
import { Performer, type MagicRun, type PerformerEvent } from '../src/performer/performer.ts';
import type { Vec3 } from '../src/util/vec.ts';
import { GALLERY } from '../examples/gallery.ts';
import { compileWand } from '../examples/wand/compiler.ts';
import { WANDS } from '../examples/wand/wands.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { ward } from '../fixtures/spells.ts';
import { motion } from '../kits/physical-carriers.ts';
import { spatial, type SpatialLocus } from '../kits/spatial.ts';
import type { RapierWorld } from '../worlds/rapier/world.ts';
import type { RpgWorld } from '../worlds/rpg/world.ts';
import { kinematicScene, rapierScene, rigidScene, rpgScene, voxelScene, type Aim, type Scene } from '../worlds/scenes.ts';
import type { VoxelWorld } from '../worlds/voxel/world.ts';
import { carriedOn } from './helpers.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const use = (id: string): Magic => GALLERY.find((g) => g.id === id)!.magic;
const wand = (id: string): Magic => compileWand(WANDS.find((w) => w.id === id)!.cards).magic;
const staged = { stage: true };

interface Played {
  run: MagicRun<SpatialLocus>;
  events: PerformerEvent<SpatialLocus>[];
  paths: Map<number, Vec3[]>;
}

function play(scene: Scene<SpatialLocus, any>, m: unknown, aim: Aim = 'ahead', seconds = 8, dt = 1 / 30): Played {
  const events: PerformerEvent<SpatialLocus>[] = [];
  const p = new Performer<SpatialLocus>({ registry: reg, adapter: scene.adapter, onEvent: (e) => events.push(e) });
  const run = p.perform(m, scene.cast(300, aim));
  const paths = new Map<number, Vec3[]>();
  for (let t = 0; t < seconds; t += dt) {
    p.tick(dt);
    scene.step(dt);
    for (const c of run.view().carriers) {
      const path = paths.get(c.id) ?? [];
      path.push(c.locus.pos);
      paths.set(c.id, path);
    }
    if (run.done && t > 2) break;
  }
  scene.dispose?.();
  return { run, events, paths };
}

describe('the run view: what a host draws', () => {
  it('carriers in flight have stable ids, and events name instance & node', () => {
    const r = play(kinematicScene(staged), wand('divide'), 'open', 1.5);
    const spawns = r.events.filter((e) => e.type === 'carrier-spawn');
    assert.ok(spawns.length >= 4);
    for (const s of spawns) {
      assert.equal(typeof s.node, 'number');
      assert.ok(r.paths.has(s.id!));
    }
    for (const path of r.paths.values()) assert.ok(path.length > 3);
  });

  it('deliveries keep their sign: frost arrives as negative heat (cooling)', () => {
    const r = play(rigidScene(staged), use('freeze'));
    assert.ok((r.run.ledger.net.get(P('heat')) ?? 0) < 0);
    assert.ok((r.run.ledger.delivered.get(P('heat')) ?? 0) > 0);
  });
});

describe('staged scenes: examples act on real targets', () => {
  it('heal-over-time mends wounded ally, cracked crate, and wounded mob', () => {
    const rpg = rpgScene(staged);
    const ally = (rpg.world as RpgWorld).entities.find((e) => e.name === 'ally')!;
    play(rpg, use('heal-over-time'));
    assert.ok(ally.hp > 55);

    const rap = rapierScene(staged);
    const crate = (rap.world as RapierWorld).bodies.at(-1)!;
    const before = crate.integrity;
    play(rap, use('heal-over-time'));
    assert.ok(crate.integrity > before);

    const vox = voxelScene(staged);
    const mob = (vox.world as VoxelWorld).mobs.at(-1)!;
    play(vox, use('heal-over-time'));
    assert.ok(mob.hp > 80);
  });

  it('repair mends only what is missing', () => {
    const r = play(rigidScene(), use('heal-over-time'));
    assert.equal(r.run.ledger.totalDelivered, 0);
  });

  it('walking creatures carry kinetic energy: ward and proximity-mine fire on approaching goblins', () => {
    assert.ok(play(rpgScene(staged), ward, 'ahead', 10).events.some((e) => e.type === 'fire'));
    assert.ok(play(rpgScene(staged), use('proximity-mine'), 'ahead', 10).events.some((e) => e.type === 'fire'));
  });

  it('crit-on-wet strikes only the goblin in the puddle', () => {
    assert.equal(play(rpgScene(staged), wand('crit-on-wet')).events.filter((e) => e.type === 'fire').length, 1);
    assert.equal(play(rigidScene(staged), wand('crit-on-wet')).events.filter((e) => e.type === 'fire').length, 0);
  });

  it("homing seeks enemies, never the caster's wounded ally", () => {
    const s = rpgScene(staged);
    const ally = (s.world as RpgWorld).entities.find((e) => e.name === 'ally')!;
    const r = play(s, use('missile-swarm'), 'off-target');
    const struck = r.events.filter((e) => e.type === 'carrier-end' && e.detail === 'contact').length;
    assert.ok(struck >= 3);
    for (const e of r.events.filter((x) => x.type === 'carrier-end' && x.locus)) {
      assert.ok(Math.hypot(e.locus!.pos[0] - ally.x * 1.5, e.locus!.pos[1] - ally.y * 1.5) > 1.2);
    }
  });

  it('bounce wand aimed at floor bounces', () => {
    for (const s of [rpgScene(staged), rigidScene(staged), voxelScene(staged)]) {
      const r = play(s, wand('bounce'), 'floor');
      assert.ok(carriedOn(r.events), `${s.name}: bounced`);
    }
  });

  it('expiry wand aimed into open space expires and fires payload', () => {
    for (const s of [rpgScene(staged), rigidScene(staged), kinematicScene(staged), voxelScene(staged)]) {
      const r = play(s, wand('expiry'), 'open');
      assert.ok(r.events.some((e) => e.type === 'carrier-end' && e.detail === 'expire'), s.name);
      assert.ok(!r.run.ledger.dissipated.has('expire-missed'), s.name);
    }
  });
});

describe('fixes found by watching', () => {
  it('carrier at rest waits for its lifetime: delayed-blast explodes in Rapier', () => {
    const r = play(rapierScene(staged), use('delayed-blast'));
    assert.ok(r.events.some((e) => e.type === 'carrier-end' && e.detail === 'expire'));
    assert.ok(!r.run.ledger.dissipated.has('expire-missed'));
    assert.ok(r.run.ledger.totalDelivered > 0);
  });

  it('wave path oscillates about its aim without drifting', () => {
    const wave = magic('demo.wand', [
      spell([
        propagate({ duration: 1.5, scope: spatial.ballistic({ speed: 10 }), modifiers: [motion.gravity(0), ch('demo.wand:wave', 0.1, 0.8)] }),
        emit({ scope: spatial.sphere(0.5, 1), channels: [ch(P('kinetic'), 1)] }),
      ], [edge(0, 'end', 1, 1)]),
    ]);
    const r = play(rapierScene(), wave, 'open', 2);
    const path = [...r.paths.values()][0]!;
    const ys = path.map((p) => p[1]);
    assert.ok(Math.max(...ys) > 0.1 && Math.min(...ys) < -0.1);
    assert.ok(Math.abs(ys.reduce((a, b) => a + b, 0) / ys.length) < 0.3);
  });

  it('pitch aims up in 2D side view; unchanged on top-down map', () => {
    const lob = magic('ogmr.physical', [
      spell([
        propagate({ duration: 1, scope: spatial.ballistic({ speed: 10, pitch: 0.8 }), modifiers: [motion.gravity(0)] }),
        emit({ scope: spatial.sphere(0.5, 1), channels: [ch(P('kinetic'), 1)] }),
      ], [edge(0, 'end', 1, 1)]),
    ]);
    const side = [...play(rigidScene(), lob, 'ahead', 1.2).paths.values()][0]!;
    assert.ok(Math.max(...side.map((p) => p[1])) > 6);
    const top = [...play(rpgScene(), lob, 'ahead', 1.2).paths.values()][0]!;
    assert.ok(Math.max(...top.map((p) => Math.abs(p[1] - 9))) < 1e-6);
  });

  it('boomerang comes back in a world without caster entity (steers to home)', () => {
    const r = play(kinematicScene(staged), wand('boomerang'), 'ahead', 3);
    const path = [...r.paths.values()][0]!;
    const far = Math.max(...path.map((p) => Math.hypot(p[0], p[1])));
    const back = Math.min(...path.slice(Math.floor(path.length / 2)).map((p) => Math.hypot(p[0], p[1])));
    assert.ok(far > 4 && back < far / 2);
  });

  it('token quantisation preserves every scope default exactly (zero yaw/pitch/spread/fan stay zero)', () => {
    const toks = new TokenCodec(new ConceptSpace(reg, 'ogmr.physical'));
    const m = canonicalizeMagic(
      magic('ogmr.physical', [spell([propagate({ scope: spatial.ballistic({ speed: 10 }) }), emit({ scope: spatial.sphere(1, 1), channels: [ch(P('kinetic'), 1)] })], [edge(0, 'end', 1, 1)])]),
      reg,
    );
    const back = toks.decode(toks.encode(m.defs[0]!, 'ogmr.physical'), 'ogmr.physical');
    const c = (back.nodes[0] as PropagateNode).scope!.args;
    const orig = (m.defs[0]!.nodes[0] as PropagateNode).scope!.args;
    for (const k of ['yaw', 'pitch', 'spread', 'fan']) assert.equal(c[k], orig[k], k);
  });
});

describe('spatial fan and gate sweep aspect via evolveLocus', () => {
  it('fan turns a 3D cone into a level fan', () => {
    const wall = (fan: number) =>
      magic('ogmr.physical', [
        spell([
          propagate({ duration: 0.5, count: 5, scope: spatial.ballistic({ speed: 6, spread: 0.5, fan }), modifiers: [motion.gravity(0)] }),
          emit({ scope: spatial.sphere(0.6, 1), channels: [ch(P('kinetic'), 1)] }),
        ], [edge(0, 'end', 1, 1)]),
      ]);
    const ends = (fan: number) => play(kinematicScene(), wall(fan), 'ahead', 1).events.filter((e) => e.type === 'carrier-end').map((e) => e.locus!.pos);
    const level = ends(1);
    assert.equal(level.length, 5);
    assert.ok(Math.max(...level.map((p) => Math.abs(p[2] - 0.6))) < 1e-6);
    assert.ok(Math.max(...level.map((p) => p[1])) - Math.min(...level.map((p) => p[1])) > 2);
    assert.ok(Math.max(...ends(0).map((p) => Math.abs(p[2] - 0.6))) > 0.3);
  });

  it('fan is continuous', () => {
    const wall = (fan: number) =>
      magic('ogmr.physical', [
        spell([
          propagate({ duration: 0.5, count: 3, scope: spatial.ballistic({ speed: 6, spread: 0.5, fan }), modifiers: [motion.gravity(0)] }),
          emit({ scope: spatial.sphere(0.6, 1), channels: [ch(P('kinetic'), 1)] }),
        ], [edge(0, 'end', 1, 1)]),
      ]);
    const ends = (fan: number) => play(kinematicScene(), wall(fan), 'ahead', 1).events.filter((e) => e.type === 'carrier-end').map((e) => e.locus!.pos);
    const a = ends(0.3);
    const b = ends(0.31);
    const jump = Math.max(...a.map((p, i) => Math.hypot(p[0] - b[i]![0], p[1] - b[i]![1], p[2] - b[i]![2])));
    assert.ok(jump < 0.05);
  });

  it('sweep aspect turns each fire of a gate via adapter.evolveLocus', () => {
    const storm = (sweep: number) =>
      magic(
        'ogmr.physical',
        [
          spell([gate({ duration: 3, cooldown: 0.5, perFire: 0.15, aspects: sweep ? [spatial.sweep(sweep)] : [] }), port(0)], [edge(0, 'start', 1, 1)]),
          spell(
            [
              propagate({ duration: 1, scope: spatial.ballistic({ speed: 10, yaw: sweep ? -0.6 : 0 }), modifiers: [motion.gravity(0)] }),
              emit({ scope: spatial.sphere(1, 1), channels: [ch(P('kinetic'), 1)] }),
            ],
            [edge(0, 'end', 1, 1)],
          ),
        ],
        { instances: [inst(0), inst(1)], entry: [1, 0], links: [link(0, 0, 1)] },
      );
    const ys = (sweep: number) => play(kinematicScene(), storm(sweep), 'ahead', 5).events.filter((e) => e.type === 'carrier-end').map((e) => e.locus!.pos[1]);
    const still = ys(0);
    const swept = ys(0.4);
    assert.ok(Math.max(...still) - Math.min(...still) < 1e-6);
    assert.ok(Math.max(...swept) - Math.min(...swept) > 5);
  });
});
