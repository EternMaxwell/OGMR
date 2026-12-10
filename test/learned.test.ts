import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { validateMagic } from '../src/format/magic.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { encode, fit } from '../examples/learned/model.ts';
import { randomSpells, tensor, toMagic, trainAndMeasure } from '../examples/learned/train.ts';
import { allScenes } from '../worlds/scenes.ts';
import { runSafely } from './helpers.ts';

const reg = makeRegistry();

describe('a trained codec (PCA + autoencoder) on top of the 0013 Flow-DAG tensor codec', () => {
  const { model, report } = trainAndMeasure({ train: 300, heldOut: 60, fit: { components: 24, epochs: 60 }, blendPairs: 0, steps: 0, randomRuns: 0 });

  it('learns: the reconstruction loss falls and held-out structure mostly survives an 8-d latent', () => {
    assert.ok(report.lossLast < 0.5 * report.lossFirst, `loss ${report.lossFirst} -> ${report.lossLast}`);
    assert.ok(report.structurePreserved > 0.3, `structure preserved ${report.structurePreserved}`);
  });

  it('every latent decodes to a valid spell, inside the training box and far outside it', () => {
    const rng = new Rng(21);
    for (const r of [1, 5, 1e6]) {
      for (let k = 0; k < 100; k++) {
        const z = Array.from({ length: 8 }, () => rng.range(-r, r));
        assert.deepEqual(validateMagic(toMagic(model, z), reg), [], `radius ${r}`);
      }
    }
    assert.deepEqual(validateMagic(toMagic(model, [NaN, Infinity, -Infinity, 0, 0, 0, 0, 0]), reg), []);
  });

  it('decoded latents and latent blends run safely on all 8 worlds (6 spatial + 2 0D)', () => {
    const held = randomSpells(6, 31);
    const [za, zb] = [held[0]!, held[1]!].map((s) => Array.from(encode(model, tensor.encode(s, 'demo.wand'))));
    for (const t of [0, 0.25, 0.5, 0.75, 1]) {
      const m = toMagic(model, za!.map((v, i) => v + (zb![i]! - v) * t));
      for (const s of allScenes()) {
        const r = runSafely(s, reg, m);
        assert.ok(r.error === null && r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, `t=${t}@${s.name}`);
        s.dispose?.();
      }
    }
  });

  it('training is deterministic for a seed', () => {
    const xs = randomSpells(80, 41).map((s) => tensor.encode(s, 'demo.wand'));
    const a = fit(xs, { components: 8, epochs: 5, seed: 3 }).loss;
    const b = fit(xs, { components: 8, epochs: 5, seed: 3 }).loss;
    assert.deepEqual(a, b);
  });
});
