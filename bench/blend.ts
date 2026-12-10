/**
 * Blend benchmark (`ogmr/0.8`): does behaviour change continuously along latent interpolation paths?
 *
 *   node bench/blend.ts
 */
import { readFileSync } from 'node:fs';
import { ch, edge, emit, gate, magic, spell } from '../src/format/build.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp, sample } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { single } from '../src/format/compose.ts';
import type { Magic } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { canonicalJson } from '../src/util/hash.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { converge, firebolt, phased, ward } from '../fixtures/spells.ts';
import { makeSpatialLocus, spatial, type SpatialLocus } from '../kits/spatial.ts';
import { IdealAdapter } from '../worlds/ideal/adapter.ts';
import { idealScene, kinematicScene, occultScene, rapierScene, rigidScene, rpgScene, sandScene, socialScene, voxelScene, type Scene } from '../worlds/scenes.ts';
import { behaviour, l2, runSafely } from '../test/helpers.ts';

const reg = makeRegistry();
const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));
const N = Number(process.env.OGMR_BENCH_STEPS ?? 40);

const pairs: Array<[string, Magic, string, Magic]> = [
  ['firebolt', firebolt, 'phased', phased],
  ['firebolt', firebolt, 'ward', ward],
  ['phased', phased, 'ward', ward],
];
const enc = (m: Magic): Float64Array => codec.encode(m.defs[0]!, m.lexicon);
const worlds: Array<[string, () => Scene<SpatialLocus, any>, number]> = [
  ['ideal', () => idealScene(reg), 100],
  ['rigid2d', rigidScene, 10],
];

function path(xa: Float64Array, xb: Float64Array, steps: number, mk: () => Scene<SpatialLocus, any>, metres: number, gates: boolean) {
  const desc: number[][] = [];
  const sigs: string[] = [];
  for (let k = 0; k <= steps; k++) {
    const m = single('ogmr.physical', codec.decode(lerp(xa, xb, k / steps), 'ogmr.physical', { gates }));
    const scene = mk();
    const r = runSafely(scene, reg, m);
    if (r.error) throw r.error;
    desc.push(behaviour(r.run, scene, metres));
    sigs.push(canonicalJson(m.defs.map((d) => d.nodes.map((n) => n.role))));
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

// ---- event edges: sweep the parameters that used to cause a cliff ----
const P = (n: string): string => `ogmr.physical:${n}`;
function firedFlux(m: unknown, seconds: number, dt: number, type: PerformerEvent['type'] | 'delivered', sensed = 0): number {
  const events: PerformerEvent<SpatialLocus>[] = [];
  const ad = new IdealAdapter(reg, 'ogmr.physical');
  ad.sense = () => sensed;
  const caps = ad.capabilities();
  ad.capabilities = () => ({ ...caps, senses: [P('kinetic')] });
  const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
  const run = p.perform(m, { locus: makeSpatialLocus([0, 0, 0], [1, 0, 0], [0, 0, 1], 3), budget: 1000 });
  for (let t = 0; t < seconds; t += dt) p.tick(dt);
  return type === 'delivered' ? run.ledger.totalDelivered : events.filter((e) => e.type === type).reduce((s, e) => s + (e.flux ?? 0), 0);
}
function sweep(f: (x: number) => number, lo: number, hi: number, steps: number): { max: number; range: number } {
  const ys = Array.from({ length: steps + 1 }, (_, k) => f(lo + ((hi - lo) * k) / steps));
  return { max: Math.max(...ys.slice(1).map((y, i) => Math.abs(y - ys[i]!))), range: Math.max(...ys) - Math.min(...ys) };
}
const edges: Array<[string, string, (x: number) => number, number, number]> = [
  ["'all' join: partner lateness (window 0.5 s)", '0.3–1.8 s', (d) => firedFlux(converge('all', 0.5, d), 4, 1 / 240, 'join'), 0.3, 1.8],
  [
    'periodic gate: duration (cooldown 1 s)', '2–4 s',
    (d) => firedFlux(magic('ogmr.physical', [spell([gate({ trigger: 'periodic', duration: d, cooldown: 1, perFire: 0.1 }), emit({ scope: spatial.sphere(1, 1), channels: [ch(P('kinetic'), 1)] })], [edge(0, 'start', 1, 1)])]), 7, 1 / 240, 'fire'),
    2, 4,
  ],
  [
    'sense gate: sensed value (threshold 20, watch 0.5 s)', '15–30',
    (v) => firedFlux(magic('ogmr.physical', [spell([gate({ trigger: 'sense', sensor: P('kinetic'), threshold: 20, duration: 0.5, perFire: 0.1, scope: spatial.sphere(2, 1) }), emit({ scope: spatial.sphere(1, 1), channels: [ch(P('kinetic'), 1)] })], [edge(0, 'start', 1, 1)])]), 1, 1 / 30, 'fire', v),
    15, 30,
  ],
];
const edgeRows = edges.map(([name, span, f, lo, hi]) => {
  const c = sweep(f, lo, hi, N);
  const fine = sweep(f, lo, hi, 4 * N);
  return {
    edge: name, sweep: span,
    [`maxJump@${N} (% of range)`]: +((100 * c.max) / Math.max(c.range, 1e-12)).toFixed(2),
    [`maxJump@${4 * N} (% of range)`]: +((100 * fine.max) / Math.max(fine.range, 1e-12)).toFixed(2),
    refineRatio: +(c.max / Math.max(fine.max, 1e-12)).toFixed(2),
  };
});
console.log(`\nEvent edges — swept at ${N} and ${4 * N} points (ideal world)`);
console.table(edgeRows);

const lines = (p: string): number =>
  readFileSync(new URL(p, import.meta.url), 'utf8').split('\n').filter((l) => {
    const t = l.trim();
    return t && !t.startsWith('//') && !t.startsWith('*') && !t.startsWith('/**');
  }).length;
console.log('\nAdapter size (code lines) vs the shared Performer:', {
  rpg: lines('../worlds/rpg/adapter.ts'), rigid2d: lines('../worlds/rigid2d/adapter.ts'), sand: lines('../worlds/sand/adapter.ts'),
  kinematic3d: lines('../worlds/kinematic/adapter.ts'), rapier3d: lines('../worlds/rapier/adapter.ts'), voxel3d: lines('../worlds/voxel/adapter.ts'),
  social0d: lines('../worlds/social/adapter.ts'), occult0d: lines('../worlds/occult/adapter.ts'),
  performer: lines('../src/performer/performer.ts'),
});

const rng = new Rng(9);
const t0 = performance.now();
let valid = 0;
const R = 2000;
for (let k = 0; k < R; k++) if (Array.isArray(codec.decode(sample(codec.size, 1, rng), 'ogmr.physical').nodes)) valid++;
const ms = performance.now() - t0;
console.log(`\nDecoded ${R} random Flow-DAG spell latents (tensor size ${codec.size}) in ${ms.toFixed(0)} ms: ${valid}/${R} valid, ${((R / ms) * 1000).toFixed(0)} decodes/s`);
const allSceneFactories: Array<() => Scene<any, any>> = [rpgScene, rigidScene, sandScene, kinematicScene, rapierScene, voxelScene, socialScene, occultScene];
for (const mk of allSceneFactories) {
  const s = mk();
  const t = performance.now();
  const r = runSafely(s, reg, firebolt);
  console.log(`firebolt @ ${s.name}: ${(performance.now() - t).toFixed(1)} ms wall, ${r.run.stats.activations} activations, ${r.run.stats.deliveries} deliveries`);
  s.dispose?.();
}
