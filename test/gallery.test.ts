import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { validateMagic } from '../src/format/magic.ts';
import { GALLERY } from '../examples/gallery.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { allScenes, rpgScene, runMagic, voxelScene } from '../worlds/scenes.ts';
import { runSafely } from './helpers.ts';

const reg = makeRegistry();
const use = (id: string) => GALLERY.find((g) => g.id === id)!.magic;

describe('use-case gallery: every use case is plain OGMR data that runs on every world', () => {
  it(`${GALLERY.length} use cases are strictly valid`, () => {
    for (const g of GALLERY) assert.deepEqual(validateMagic(g.magic, reg), [], g.id);
  });

  it('each runs on all six worlds: terminates, conserves energy, no adapter errors', () => {
    for (const g of GALLERY)
      for (const s of allScenes()) {
        const r = runSafely(s, reg, g.magic, 16);
        assert.equal(r.error, null, `${g.id}@${s.name}`);
        assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, `${g.id}@${s.name}`);
        s.dispose?.();
      }
  });

  it('summoning: the RPG world realises the root concept creature as a new ally', () => {
    const s = rpgScene();
    const before = s.world.alive().length;
    runMagic(s, reg, use('summon-ally'));
    // 400 essence at 50 essence per creature buys exactly 8 creatures.
    assert.equal(s.world.alive().length, before + 8);
    assert.equal(s.world.alive().at(-1)!.name, 'ally');
  });

  it('repair never turns into damage across a sign-flipping bridge (healing in the voxel world)', () => {
    const s = voxelScene();
    const hurt = s.world.mobs[0]!;
    hurt.hp = 50;
    hurt.pos = [1.5, 6, 2.5];
    const { run } = runMagic(s, reg, use('heal-over-time'));
    assert.equal(s.world.broken, 0, 'no blocks broken by healing');
    assert.ok(hurt.hp > 50, `the hurt mob healed (${hurt.hp.toFixed(1)} hp)`);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });
});
