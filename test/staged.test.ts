/**
 * What the visual validation found, pinned as behaviour. Each case was first seen (or seen to be
 * missing) in the viewer (`npm run viz`); these tests keep it true. They run on the staged scenes:
 * casts leave the caster's hand, and there is a wounded ally, cracked crates and a goblin in a puddle.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { carrier, ch, emit, magic, react, spell } from '../src/format/build.ts';
import { TokenCodec } from '../src/format/codec/tokens.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import type { Magic } from '../src/format/types.ts';
import { Performer, type MagicRun, type PerformerEvent } from '../src/performer/performer.ts';
import type { Vec3 } from '../src/util/vec.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { ward } from '../fixtures/spells.ts';
import { GALLERY } from '../examples/gallery.ts';
import { compileWand } from '../examples/wand/compiler.ts';
import { WANDS } from '../examples/wand/wands.ts';
import { kinematicScene, rapierScene, rigidScene, rpgScene, voxelScene, type Aim, type Scene } from '../worlds/scenes.ts';
import type { RpgWorld } from '../worlds/rpg/world.ts';
import type { RapierWorld } from '../worlds/rapier/world.ts';
import type { VoxelWorld } from '../worlds/voxel/world.ts';
import { carriedOn } from './helpers.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const use = (id: string): Magic => GALLERY.find((g) => g.id === id)!.magic;
const wand = (id: string): Magic => compileWand(WANDS.find((w) => w.id === id)!.cards).magic;
const staged = { stage: true };

interface Played {
  run: MagicRun;
  events: PerformerEvent[];
  /** Positions of every carrier, by instance id, as the run's view reported them each tick. */
  paths: Map<number, Vec3[]>;
}

/** Cast in a scene and play it out, recording carrier paths from `run.view()` (what a host would draw). */
function play(scene: Scene, m: unknown, aim: Aim = 'ahead', seconds = 8, dt = 1 / 30): Played {
  const events: PerformerEvent[] = [];
  const p = new Performer({ registry: reg, adapter: scene.adapter, onEvent: (e) => events.push(e) });
  const run = p.perform(m, scene.cast(300, aim));
  const paths = new Map<number, Vec3[]>();
  for (let t = 0; t < seconds; t += dt) {
    p.tick(dt);
    scene.step(dt);
    for (const c of run.view().carriers) {
      const path = paths.get(c.id) ?? [];
      path.push(c.pos);
      paths.set(c.id, path);
    }
    if (run.done && t > 2) break;
  }
  scene.dispose?.();
  return { run, events, paths };
}

describe('the run view: what a host draws', () => {
  it('carriers in flight have stable ids, and events name the node and the instance', () => {
    const r = play(kinematicScene(staged), wand('divide'), 'open', 1.5);
    const spawns = r.events.filter((e) => e.type === 'carrier-spawn');
    assert.ok(spawns.length >= 4);
    for (const s of spawns) {
      assert.equal(typeof s.slot, 'number');
      assert.ok(r.paths.has(s.id!), 'every spawned carrier appears in the view under its id');
    }
    for (const path of r.paths.values()) assert.ok(path.length > 3, 'a carrier keeps its id while it flies');
  });

  it('deliveries keep their sign: frost and water arrive as negative heat (cooling), not heat', () => {
    const r = play(rigidScene(staged), use('freeze'));
    assert.ok((r.run.ledger.net.get(P('heat')) ?? 0) < 0, 'net heat is negative');
    assert.ok((r.run.ledger.delivered.get(P('heat')) ?? 0) > 0, 'its magnitude is still tallied');
  });
});

describe('staged scenes: the examples act on something', () => {
  it('heal over time mends the wounded ally, the cracked crate and the wounded mob', () => {
    const rpg = rpgScene(staged);
    const ally = (rpg.world as RpgWorld).entities.find((e) => e.name === 'ally')!;
    play(rpg, use('heal-over-time'));
    assert.ok(ally.hp > 45 + 10, `ally healed (hp ${ally.hp.toFixed(1)})`);

    const rap = rapierScene(staged);
    const crate = (rap.world as RapierWorld).bodies.at(-1)!;
    const before = crate.integrity;
    play(rap, use('heal-over-time'));
    assert.ok(crate.integrity > before, 'cracked crate repaired');

    const vox = voxelScene(staged);
    const mob = (vox.world as VoxelWorld).mobs.at(-1)!;
    play(vox, use('heal-over-time'));
    assert.ok(mob.hp > 80, `wounded mob healed (hp ${mob.hp.toFixed(1)})`);
  });

  it('repair mends only what is missing (rigid2d no longer claims repair of whole bodies)', () => {
    const r = play(rigidScene(), use('heal-over-time'));
    assert.equal(r.run.ledger.totalDelivered, 0, 'nothing in reach was damaged');
  });

  it('walking creatures carry kinetic energy: the ward and the proximity mine fire on approaching goblins', () => {
    assert.ok(play(rpgScene(staged), ward, 'ahead', 10).events.some((e) => e.type === 'fire'), 'ward fired');
    assert.ok(play(rpgScene(staged), use('proximity-mine'), 'ahead', 10).events.some((e) => e.type === 'fire'), 'mine fired');
  });

  it('crit on wet strikes the goblin standing in the puddle, and only a wet target', () => {
    assert.equal(play(rpgScene(staged), wand('crit-on-wet')).events.filter((e) => e.type === 'fire').length, 1);
    assert.equal(play(rigidScene(staged), wand('crit-on-wet')).events.filter((e) => e.type === 'fire').length, 0);
  });

  it("homing seeks enemies, never the caster's own wounded ally", () => {
    const s = rpgScene(staged);
    const ally = (s.world as RpgWorld).entities.find((e) => e.name === 'ally')!;
    const r = play(s, use('missile-swarm'), 'off-target');
    const struck = r.events.filter((e) => e.type === 'carrier-end' && e.detail === 'contact').length;
    assert.ok(struck >= 3, 'missiles reach goblins');
    for (const e of r.events.filter((x) => x.type === 'carrier-end' && x.pos))
      assert.ok(Math.hypot(e.pos![0] - ally.x * 1.5, e.pos![1] - ally.y * 1.5) > 1.2, 'no missile ends on the ally');
  });

  it('the bounce wand aimed at the floor bounces, with a burst at every contact', () => {
    for (const s of [rpgScene(staged), rigidScene(staged), voxelScene(staged)]) {
      const r = play(s, wand('bounce'), 'floor');
      assert.ok(carriedOn(r.events), `${s.name}: bounced`);
    }
  });

  it('the expiry wand aimed into open space expires and casts its payload', () => {
    for (const s of [rpgScene(staged), rigidScene(staged), kinematicScene(staged), voxelScene(staged)]) {
      const r = play(s, wand('expiry'), 'open');
      assert.ok(r.events.some((e) => e.type === 'carrier-end' && e.detail === 'expire'), `${s.name}: expired`);
      assert.ok(!r.run.ledger.dissipated.has('expire-missed'), `${s.name}: payload cast`);
    }
  });
});

describe('fixes found by watching', () => {
  it('a native carrier at rest waits for its lifetime: the delayed blast explodes in Rapier', () => {
    const r = play(rapierScene(staged), use('delayed-blast'));
    assert.ok(r.events.some((e) => e.type === 'carrier-end' && e.detail === 'expire'));
    assert.ok(!r.run.ledger.dissipated.has('expire-missed'));
    assert.ok(r.run.ledger.totalDelivered > 0);
  });

  it('the wave path oscillates about its aim instead of drifting sideways', () => {
    const wave = magic('demo.wand', [spell(carrier({ speed: 10, duration: 1.5, modifiers: [motion.gravity(0), ch('demo.wand:wave', 1, 0.8)], children: [emit({ when: 'end', radius: 0.5, channels: [ch(P('kinetic'), 1)] })] }))]);
    const s = rapierScene();
    const r = play(s, wave, 'open', 2);
    const path = [...r.paths.values()][0]!;
    const ys = path.map((p) => p[1]);
    assert.ok(Math.max(...ys) > 0.1 && Math.min(...ys) < -0.1, 'it swings to both sides');
    assert.ok(Math.abs(ys.reduce((a, b) => a + b, 0) / ys.length) < 0.3, `mean offset ${(ys.reduce((a, b) => a + b, 0) / ys.length).toFixed(2)} m: no drift`);
  });

  it('pitch aims up in a 2D side view (against its gravity); a top-down map has no up', () => {
    const lob = magic('ogmr.physical', [spell(carrier({ speed: 10, pitch: 0.8, duration: 1, children: [emit({ when: 'end', radius: 0.5, channels: [ch(P('kinetic'), 1)] })], modifiers: [motion.gravity(0)] }))]);
    const side = [...play(rigidScene(), lob, 'ahead', 1.2).paths.values()][0]!;
    assert.ok(Math.max(...side.map((p) => p[1])) > 1 + 5, 'rises in the side view');
    const top = [...play(rpgScene(), lob, 'ahead', 1.2).paths.values()][0]!;
    assert.ok(Math.max(...top.map((p) => Math.abs(p[1] - 9))) < 1e-6, 'unchanged on a top-down map');
  });

  it('a boomerang comes back in a world that cannot locate the caster (it steers to where the cast began)', () => {
    const r = play(kinematicScene(staged), wand('boomerang'), 'ahead', 3);
    const path = [...r.paths.values()][0]!;
    const far = Math.max(...path.map((p) => Math.hypot(p[0], p[1])));
    const back = Math.min(...path.slice(path.length / 2).map((p) => Math.hypot(p[0], p[1])));
    assert.ok(far > 4 && back < far / 2, `went ${far.toFixed(1)} m out, came back to ${back.toFixed(1)} m`);
  });

  it('token quantisation keeps every default exactly (a zero yaw stays zero)', () => {
    const toks = new TokenCodec(new ConceptSpace(reg, 'ogmr.physical'));
    const m = canonicalizeMagic(magic('ogmr.physical', [spell(carrier({ speed: 10, children: [emit({ when: 'end', channels: [ch(P('kinetic'), 1)] })] }))]), reg);
    const back = toks.decode(toks.encode(m.spells[0]!, 'ogmr.physical'), 'ogmr.physical');
    const c = back.root as unknown as Record<string, number>;
    for (const k of ['yaw', 'pitch', 'spread', 'fan', 'gravityScale', 'accel', 'steer', 'bounces', 'pierce', 'restitution']) assert.equal(c[k], (m.spells[0]!.root as unknown as Record<string, number>)[k], k);
  });
});

describe('format 0.4: fan and sweep', () => {
  it('fan turns a 3D cone into a level fan (a wall of rock across the path)', () => {
    const wall = (fan: number) => magic('ogmr.physical', [spell(carrier({ speed: 6, count: 5, spread: 0.5, fan, duration: 0.5, children: [emit({ when: 'end', radius: 0.6, channels: [ch(P('kinetic'), 1)] })], modifiers: [motion.gravity(0)] }))]);
    const ends = (fan: number) => play(kinematicScene(), wall(fan), 'ahead', 1).events.filter((e) => e.type === 'carrier-end').map((e) => e.pos!);
    const level = ends(1);
    assert.equal(level.length, 5);
    assert.ok(Math.max(...level.map((p) => Math.abs(p[2] - 0.6))) < 1e-6, 'all at the cast height');
    assert.ok(Math.max(...level.map((p) => p[1])) - Math.min(...level.map((p) => p[1])) > 2, 'spread across the path');
    assert.ok(Math.max(...ends(0).map((p) => Math.abs(p[2] - 0.6))) > 0.3, 'the cone (fan 0) leaves the plane');
  });

  it('fan is continuous: a small fan moves the directions a little', () => {
    const wall = (fan: number) => magic('ogmr.physical', [spell(carrier({ speed: 6, count: 3, spread: 0.5, fan, duration: 0.5, children: [emit({ when: 'end', radius: 0.6, channels: [ch(P('kinetic'), 1)] })], modifiers: [motion.gravity(0)] }))]);
    const ends = (fan: number) => play(kinematicScene(), wall(fan), 'ahead', 1).events.filter((e) => e.type === 'carrier-end').map((e) => e.pos!);
    const a = ends(0.3);
    const b = ends(0.31);
    const jump = Math.max(...a.map((p, i) => Math.hypot(p[0] - b[i]![0], p[1] - b[i]![1], p[2] - b[i]![2])));
    assert.ok(jump < 0.05, `jump ${jump.toFixed(3)} m`);
  });

  it('sweep turns each fire of a react, so repeated fires spread instead of stacking', () => {
    const storm = (sweep: number) => magic('ogmr.physical', [spell(react({ duration: 3, cooldown: 0.5, perFire: 0.15, sweep, children: [carrier({ speed: 10, yaw: -0.6 * Math.sign(sweep || 1) * (sweep ? 1 : 0), duration: 1, children: [emit({ when: 'end', radius: 1, channels: [ch(P('kinetic'), 1)] })], modifiers: [motion.gravity(0)] })] }))]);
    const ys = (sweep: number) => play(kinematicScene(), storm(sweep), 'ahead', 5).events.filter((e) => e.type === 'carrier-end').map((e) => e.pos![1]);
    const still = ys(0);
    const swept = ys(0.4);
    assert.ok(Math.max(...still) - Math.min(...still) < 1e-6, 'without sweep every fire lands in the same place');
    assert.ok(Math.max(...swept) - Math.min(...swept) > 5, 'with sweep the fires land across the field');
  });
});
