import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { single } from '../src/format/compose.ts';
import type { Magic } from '../src/format/types.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { firebolt, phased, ward } from '../fixtures/spells.ts';
import { idealScene } from '../worlds/scenes.ts';
import { behaviour, l2, runSafely } from './helpers.ts';

const reg = makeRegistry();
const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));

function runAt(xa: Float64Array, xb: Float64Array, t: number, gates: boolean): number[] {
  const scene = idealScene(reg);
  return behaviour(
    runSafely(scene, reg, single('ogmr.physical', codec.decode(lerp(xa, xb, t), 'ogmr.physical', { gates })), 10, 1 / 120).run,
    scene,
    100,
  );
}

function maxJump(a: Magic, b: Magic, steps: number, gates: boolean): number {
  const xa = codec.encode(a.defs[0]!, a.lexicon);
  const xb = codec.encode(b.defs[0]!, b.lexicon);
  let prev: number[] | null = null;
  let max = 0;
  for (let k = 0; k <= steps; k++) {
    const d = runAt(xa, xb, k / steps, gates);
    if (prev) max = Math.max(max, l2(d, prev));
    prev = d;
  }
  return max;
}

describe('continuity principle (unified per-node incoming confidence gates)', () => {
  for (const [name, a, b] of [['firebolt -> ward', firebolt, ward], ['phased -> ward', phased, ward]] as const) {
    it(`${name}: gated behaviour is continuous (jumps shrink ~4x); hard argmax jumps`, () => {
      const gatedRatio = maxJump(a, b, 60, true) / maxJump(a, b, 240, true);
      const hardRatio = maxJump(a, b, 60, false) / maxJump(a, b, 240, false);
      assert.ok(gatedRatio > 3, `gated refine ratio ${gatedRatio.toFixed(2)} (continuous ~4)`);
      assert.ok(hardRatio < 1.5, `hard-argmax refine ratio ${hardRatio.toFixed(2)} (discontinuous ~1)`);
    });
  }

  it('firebolt -> phased: Flow-DAG blend is smooth (ratio ~4) and gates suppress midpoint role-switch jump', () => {
    const gatedRatio = maxJump(firebolt, phased, 80, true) / maxJump(firebolt, phased, 320, true);
    assert.ok(gatedRatio > 3, `gated refine ratio ${gatedRatio.toFixed(2)} (continuous ~4)`);
    const xa = codec.encode(firebolt.defs[0]!, firebolt.lexicon);
    const xb = codec.encode(phased.defs[0]!, phased.lexicon);
    const midGated = l2(runAt(xa, xb, 0.499, true), runAt(xa, xb, 0.501, true));
    const midHard = l2(runAt(xa, xb, 0.499, false), runAt(xa, xb, 0.501, false));
    assert.ok(midGated < midHard * 0.25, `gated midpoint jump ${midGated.toFixed(5)} << hard ${midHard.toFixed(5)}`);
  });
});
