/**
 * Blend benchmark: does behaviour change continuously along latent interpolation paths?
 *
 * Method (step refinement): run the decoded magic at N and 4N points along lerp(encode(A), encode(B), α)
 * and compare the largest behavioural jump. Continuous behaviour => jump shrinks ~4x (ratio ~4).
 * A discontinuity => the jump does not shrink (ratio ~1). We compare the OGMR confidence gates with a
 * hard-argmax decoder, in a contact-free reference world (intrinsic behaviour) and in rigid2d (where
 * hit/miss physics adds its own discontinuities). Also reports adapter sizes and decode throughput.
 *
 *   node bench/blend.ts
 */
import { readFileSync } from 'node:fs';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp, sample } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import type { Magic } from '../src/format/types.ts';
import { canonicalJson } from '../src/util/hash.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { converge, firebolt, phased, ward } from '../fixtures/spells.ts';
import { idealScene, kinematicScene, rigidScene, rpgScene, sandScene, type Scene } from '../worlds/scenes.ts';
import { behaviour, l2, runSafely } from '../test/helpers.ts';

const reg = makeRegistry();
const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));
const N = Number(process.env.OGMR_BENCH_STEPS ?? 40);

const pairs: Array<[string, Magic, string, Magic]> = [
  ['firebolt', firebolt, 'phased', phased],
  ['firebolt', firebolt, 'ward', ward],
  ['phased', phased, 'converge', converge('all')],
];
const worlds: Array<[string, () => Scene, number]> = [
  ['ideal', () => idealScene(reg), 100],
  ['rigid2d', rigidScene, 10],
];

function path(xa: Float64Array, xb: Float64Array, steps: number, mk: () => Scene, metres: number, gates: boolean) {
  const desc: number[][] = [];
  const sigs: string[] = [];
  for (let k = 0; k <= steps; k++) {
    const m = codec.decode(lerp(xa, xb, k / steps), 'ogmr.physical', { gates });
    const scene = mk();
    const r = runSafely(scene, reg, m);
    if (r.error) throw r.error;
    desc.push(behaviour(r.run, scene, metres));
    sigs.push(canonicalJson(m.spells.map((s) => s.root?.role ?? null)));
  }
  const jumps = desc.slice(1).map((d, i) => l2(d, desc[i]!));
  return { max: Math.max(...jumps), tv: jumps.reduce((s, x) => s + x, 0), changes: sigs.slice(1).filter((s, i) => s !== sigs[i]).length };
}

const rows: Array<Record<string, string | number>> = [];
for (const [an, a, bn, b] of pairs) {
  const xa = codec.encode(a);
  const xb = codec.encode(b);
  for (const [wn, mk, metres] of worlds) {
    for (const gates of [true, false]) {
      const coarse = path(xa, xb, N, mk, metres, gates);
      const fine = path(xa, xb, 4 * N, mk, metres, gates);
      rows.push({
        path: `${an} → ${bn}`, world: wn, decoder: gates ? 'gated' : 'hard argmax',
        [`maxJump@${N}`]: +coarse.max.toFixed(4), [`maxJump@${4 * N}`]: +fine.max.toFixed(4),
        refineRatio: +(coarse.max / Math.max(fine.max, 1e-12)).toFixed(2), totalVariation: +fine.tv.toFixed(3), roleChanges: fine.changes,
      });
    }
  }
}
console.log(`\nBehavioural continuity along lerp(encode(A), encode(B), α) — step refinement ${N} -> ${4 * N}`);
console.log('ratio ~4 = continuous (jump shrinks with the step); ratio ~1 = a discontinuity survives refinement\n');
console.table(rows);

const lines = (p: string): number =>
  readFileSync(new URL(p, import.meta.url), 'utf8').split('\n').filter((l) => {
    const t = l.trim();
    return t && !t.startsWith('//') && !t.startsWith('*') && !t.startsWith('/**');
  }).length;
console.log('\nAdapter size (code lines) vs the shared Performer:', {
  rpg: lines('../worlds/rpg/adapter.ts'), rigid2d: lines('../worlds/rigid2d/adapter.ts'), sand: lines('../worlds/sand/adapter.ts'),
  kinematic3d: lines('../worlds/kinematic/adapter.ts'), performer: lines('../src/performer/performer.ts'),
});

const rng = new Rng(9);
const t0 = performance.now();
let valid = 0;
const R = 2000;
for (let k = 0; k < R; k++) if (codec.decode(sample(codec.size, 1, rng), 'ogmr.physical').format) valid++;
const ms = performance.now() - t0;
console.log(`\nDecoded ${R} random latents (tensor size ${codec.size}) in ${ms.toFixed(0)} ms: ${valid}/${R} valid, ${((R / ms) * 1000).toFixed(0)} decodes/s`);
for (const mk of [rpgScene, rigidScene, sandScene, kinematicScene]) {
  const s = mk();
  const t = performance.now();
  const r = runSafely(s, reg, firebolt);
  console.log(`firebolt @ ${s.name}: ${(performance.now() - t).toFixed(1)} ms wall, ${r.run.stats.activations} activations, ${r.run.stats.deliveries} deliveries`);
}
