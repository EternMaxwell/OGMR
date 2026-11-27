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
import { ch, emit, magic, react, spell } from '../src/format/build.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { converge, firebolt, phased, ward } from '../fixtures/spells.ts';
import { single } from '../src/format/compose.ts';
import { IdealAdapter } from '../worlds/ideal/adapter.ts';
import { idealScene, kinematicScene, rapierScene, rigidScene, rpgScene, sandScene, voxelScene, type Scene } from '../worlds/scenes.ts';
import { behaviour, l2, runSafely } from '../test/helpers.ts';

const reg = makeRegistry();
const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));
const N = Number(process.env.OGMR_BENCH_STEPS ?? 40);

// The codec's unit is a spell: blend the spells, and perform each decoded spell as a one-spell magic.
const pairs: Array<[string, Magic, string, Magic]> = [
  ['firebolt', firebolt, 'phased', phased],
  ['firebolt', firebolt, 'ward', ward],
  ['phased', phased, 'ward', ward],
];
const enc = (m: Magic): Float64Array => codec.encode(m.spells[0]!, m.lexicon);
const worlds: Array<[string, () => Scene, number]> = [
  ['ideal', () => idealScene(reg), 100],
  ['rigid2d', rigidScene, 10],
];

function path(xa: Float64Array, xb: Float64Array, steps: number, mk: () => Scene, metres: number, gates: boolean) {
  const desc: number[][] = [];
  const sigs: string[] = [];
  for (let k = 0; k <= steps; k++) {
    const m = single('ogmr.physical', codec.decode(lerp(xa, xb, k / steps), 'ogmr.physical', { gates }));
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
  const xa = enc(a);
  const xb = enc(b);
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

// ---- event edges (Phase 2): sweep the parameter that used to cause a cliff ---------------------
const P = (n: string): string => `ogmr.physical:${n}`;
function firedEnergy(m: unknown, seconds: number, dt: number, type: PerformerEvent['type'] | 'delivered', sensed = 0): number {
  const events: PerformerEvent[] = [];
  const ad = new IdealAdapter(reg, 'ogmr.physical');
  ad.sense = () => sensed;
  const caps = ad.capabilities();
  ad.capabilities = () => ({ ...caps, senses: [P('kinetic')] });
  const p = new Performer({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
  const run = p.perform(m, { origin: [0, 0, 0], forward: [1, 0, 0], normal: [0, 0, 1], budget: 1000 });
  for (let t = 0; t < seconds; t += dt) p.tick(dt);
  return type === 'delivered' ? run.ledger.totalDelivered : events.filter((e) => e.type === type).reduce((s, e) => s + (e.energy ?? 0), 0);
}
function sweep(f: (x: number) => number, lo: number, hi: number, steps: number): { max: number; range: number } {
  const ys = Array.from({ length: steps + 1 }, (_, k) => f(lo + ((hi - lo) * k) / steps));
  return { max: Math.max(...ys.slice(1).map((y, i) => Math.abs(y - ys[i]!))), range: Math.max(...ys) - Math.min(...ys) };
}
const edges: Array<[string, string, (x: number) => number, number, number, string]> = [
  ["'all' join: partner lateness (window 0.5 s)", '0.3–1.8 s', (d) => firedEnergy(converge('all', 0.5, d), 4, 1 / 240, 'join'), 0.3, 1.8, 'jump of 100 % (all 980 essence) at the window edge, ratio 1'],
  ['periodic react: duration (cooldown 1 s)', '2–4 s', (d) => firedEnergy(magic('ogmr.physical', [spell(react({ trigger: 'periodic', duration: d, cooldown: 1, perFire: 0.1, children: [emit({ channels: [ch(P('kinetic'), 1)] })] }))]), 7, 1 / 240, 'fire'), 2, 4, 'jump of 50 % (a whole fire) at each integer, ratio 1'],
  ['sense react: sensed value (threshold 20, watch 0.5 s)', '15–30', (v) => firedEnergy(magic('ogmr.physical', [spell(react({ trigger: 'sense', sensor: P('kinetic'), threshold: 20, duration: 0.5, perFire: 0.1, children: [emit({ channels: [ch(P('kinetic'), 1)] })] }))]), 1, 1 / 30, 'fire', v), 15, 30, 'jump of 100 % (a whole fire) at the threshold, ratio 1'],
];
const edgeRows = edges.map(([name, span, f, lo, hi, before]) => {
  const c = sweep(f, lo, hi, N);
  const fine = sweep(f, lo, hi, 4 * N);
  return {
    edge: name, sweep: span, [`maxJump@${N} (% of range)`]: +((100 * c.max) / c.range).toFixed(2), [`maxJump@${4 * N} (% of range)`]: +((100 * fine.max) / fine.range).toFixed(2),
    refineRatio: +(c.max / Math.max(fine.max, 1e-12)).toFixed(2), 'Phase 1 (fe13a23), same sweep': before,
  };
});
console.log(`\nEvent edges — the parameter that used to cause a cliff, swept at ${N} and ${4 * N} points (ideal world)`);
console.table(edgeRows);

const lines = (p: string): number =>
  readFileSync(new URL(p, import.meta.url), 'utf8').split('\n').filter((l) => {
    const t = l.trim();
    return t && !t.startsWith('//') && !t.startsWith('*') && !t.startsWith('/**');
  }).length;
console.log('\nAdapter size (code lines) vs the shared Performer:', {
  rpg: lines('../worlds/rpg/adapter.ts'), rigid2d: lines('../worlds/rigid2d/adapter.ts'), sand: lines('../worlds/sand/adapter.ts'),
  kinematic3d: lines('../worlds/kinematic/adapter.ts'), rapier3d: lines('../worlds/rapier/adapter.ts'), voxel3d: lines('../worlds/voxel/adapter.ts'), performer: lines('../src/performer/performer.ts'),
});

const rng = new Rng(9);
const t0 = performance.now();
let valid = 0;
const R = 2000;
for (let k = 0; k < R; k++) if (codec.decode(sample(codec.size, 1, rng), 'ogmr.physical').join) valid++;
const ms = performance.now() - t0;
console.log(`\nDecoded ${R} random spell latents (tensor size ${codec.size}) in ${ms.toFixed(0)} ms: ${valid}/${R} valid, ${((R / ms) * 1000).toFixed(0)} decodes/s`);
for (const mk of [rpgScene, rigidScene, sandScene, kinematicScene, rapierScene, voxelScene]) {
  const s = mk();
  const t = performance.now();
  const r = runSafely(s, reg, firebolt);
  console.log(`firebolt @ ${s.name}: ${(performance.now() - t).toFixed(1)} ms wall, ${r.run.stats.activations} activations, ${r.run.stats.deliveries} deliveries`);
  s.dispose?.();
}
