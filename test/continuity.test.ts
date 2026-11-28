import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { firebolt, phased, ward } from '../fixtures/spells.ts';
import { idealScene } from '../worlds/scenes.ts';
import { behaviour, l2, runSafely } from './helpers.ts';
import type { Magic } from '../src/format/types.ts';
import { single } from '../src/format/compose.ts';

const reg = makeRegistry();
const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));

/** Largest behavioural jump along lerp(encode(a), encode(b)) sampled at `steps` intervals, in the contact-free world. */
function maxJump(a: Magic, b: Magic, steps: number, gates: boolean): number {
  const xa = codec.encode(a.spells[0]!, a.lexicon);
  const xb = codec.encode(b.spells[0]!, b.lexicon);
  let prev: number[] | null = null;
  let max = 0;
  for (let k = 0; k <= steps; k++) {
    const scene = idealScene(reg);
    const d = behaviour(runSafely(scene, reg, single('ogmr.physical', codec.decode(lerp(xa, xb, k / steps), 'ogmr.physical', { gates }))).run, scene, 100);
    if (prev) max = Math.max(max, l2(d, prev));
    prev = d;
  }
  return max;
}

describe('continuity principle (confidence gates on energy)', () => {
  for (const [name, a, b] of [['firebolt -> phased', firebolt, phased], ['firebolt -> ward', firebolt, ward]] as const) {
    it(`${name}: gated behaviour is continuous (jumps shrink with the step); hard argmax is not`, () => {
      // 160 vs 640 steps: blends now stay alive until a discrete choice is in doubt, so the change
      // happens over a shorter stretch and needs a fine step to resolve (a jump never shrinks).
      const gatedRatio = maxJump(a, b, 160, true) / maxJump(a, b, 640, true);
      const hardRatio = maxJump(a, b, 160, false) / maxJump(a, b, 640, false);
      assert.ok(gatedRatio > 3, `gated refine ratio ${gatedRatio.toFixed(2)} (continuous ~4)`);
      assert.ok(hardRatio < 1.5, `hard-argmax refine ratio ${hardRatio.toFixed(2)} (discontinuous ~1)`);
    });
  }
});
