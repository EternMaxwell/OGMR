/**
 * Train the learned codec on the spells of random deck wands, and measure it. The codec's unit is
 * the spell: a decoded spell is performed as a magic of one spell (its relay ports left open).
 *
 *   node examples/learned/train.ts            (full run: about a minute)
 *   OGMR_QUICK=1 node examples/learned/train.ts
 */
import { canonicalizeMagic } from '../../src/format/canonical.ts';
import { ConceptSpace } from '../../src/format/codec/descriptor.ts';
import { TensorCodec } from '../../src/format/codec/tensor.ts';
import { validateMagic } from '../../src/format/magic.ts';
import type { Magic, Spell, SpellNode } from '../../src/format/types.ts';
import { single } from '../../src/format/compose.ts';
import { canonicalJson } from '../../src/util/hash.ts';
import { Rng } from '../../src/util/prng.ts';
import { makeRegistry } from '../../fixtures/lexicons.ts';
import { allScenes, idealScene } from '../../worlds/scenes.ts';
import { behaviour, l2, runSafely } from '../../test/helpers.ts';
import { CARDS, compileWand } from '../wand/compiler.ts';
import { decode, encode, fit, type FitOptions, type LearnedCodec } from './model.ts';

const reg = makeRegistry();
export const tensor = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));
const LEX = 'demo.wand';
const PLAYABLE = Object.keys(CARDS).filter((c) => CARDS[c]!.kind !== 'copy');

/** The spells of random deck wands (1-5 cards from the card table, cast with 1-2 draws), n of them. */
export function randomSpells(n: number, seed: number): Spell[] {
  const rng = new Rng(seed);
  const out: Spell[] = [];
  while (out.length < n) {
    const cards = Array.from({ length: 1 + rng.int(5) }, () => PLAYABLE[rng.int(PLAYABLE.length)]!);
    out.push(...canonicalizeMagic(compileWand(cards, 1 + rng.int(2)).magic, reg).spells);
  }
  return out.slice(0, n);
}

/** Roles and timing of every node: what "the same structure" means here. */
export function structure(s: Spell): string {
  const node = (n: SpellNode): unknown => [n.role, n.when, 'children' in n ? n.children.map(node) : []];
  return canonicalJson(s.root && node(s.root));
}

const enc = (s: Spell): Float64Array => tensor.encode(s, LEX);
export const toSpell = (model: LearnedCodec, z: ArrayLike<number>): Spell => tensor.decode(decode(model, z), LEX);
export const toMagic = (model: LearnedCodec, z: ArrayLike<number>): Magic => single(LEX, toSpell(model, z), reg);

/** Behaviour in the ideal world. Runs get 30 s: a shorter limit cuts long flights off, and that cut is
 * a jump of the run's time limit, not of the codec being measured. */
function behaviourOf(m: Magic): number[] {
  const s = idealScene(reg, LEX);
  return behaviour(runSafely(s, reg, m, 30).run, s, 100);
}

/** Largest behavioural jump along a lerp sampled at `steps` intervals. */
function maxJump(at: (t: number) => Magic, steps: number): number {
  let prev: number[] | null = null;
  let max = 0;
  for (let k = 0; k <= steps; k++) {
    const d = behaviourOf(at(k / steps));
    if (prev) max = Math.max(max, l2(d, prev));
    prev = d;
  }
  return max;
}

export interface Report {
  train: number;
  heldOut: number;
  tensorSize: number;
  varyingDims: number;
  components: number;
  latent: number;
  lossFirst: number;
  lossLast: number;
  seconds: number;
  structurePreserved: number;
  randomLatentsValid: string;
  randomLatentsRunSafely: string;
  blend: Array<{ pair: string; latentRatio: number; tensorRatio: number }>;
}

export function trainAndMeasure(opts: { train: number; heldOut: number; fit: FitOptions; blendPairs: number; steps: number; randomRuns: number }): { model: LearnedCodec; report: Report } {
  const t0 = performance.now();
  const train = randomSpells(opts.train, 11);
  const held = randomSpells(opts.heldOut, 12);
  const { model, loss } = fit(train.map(enc), opts.fit);
  const seconds = (performance.now() - t0) / 1000;
  const preserved = held.filter((s) => structure(toSpell(model, encode(model, enc(s)))) === structure(s)).length;
  const rng = new Rng(13);
  const latents = Array.from({ length: 1000 }, () => Array.from({ length: model.enc.at(-1)!.out }, () => rng.range(-1.5, 1.5)));
  const valid = latents.filter((z) => validateMagic(toMagic(model, z), reg).length === 0).length;
  let safe = 0;
  let runs = 0;
  for (const z of latents.slice(0, opts.randomRuns)) {
    const m = toMagic(model, z);
    for (const s of allScenes()) {
      const r = runSafely(s, reg, m);
      runs++;
      if (r.error === null && r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0) safe++;
      s.dispose?.();
    }
  }
  const blend: Report['blend'] = [];
  for (let p = 0; p < opts.blendPairs; p++) {
    const a = held[2 * p]!;
    const b = held[2 * p + 1]!;
    const xa = enc(a);
    const xb = enc(b);
    const za = encode(model, xa);
    const zb = encode(model, xb);
    const viaLatent = (t: number): Magic => toMagic(model, za.map((v, i) => v + (zb[i]! - v) * t));
    const viaTensor = (t: number): Magic => single(LEX, tensor.decode(xa.map((v, i) => v + (xb[i]! - v) * t), LEX));
    const ratio = (f: (t: number) => Magic): number => maxJump(f, opts.steps) / Math.max(maxJump(f, 4 * opts.steps), 1e-12);
    blend.push({ pair: `held-out ${2 * p} -> ${2 * p + 1}`, latentRatio: +ratio(viaLatent).toFixed(2), tensorRatio: +ratio(viaTensor).toFixed(2) });
  }
  return {
    model,
    report: {
      train: train.length, heldOut: held.length, tensorSize: tensor.size, varyingDims: model.dims.length, components: model.basis.length, latent: model.enc.at(-1)!.out,
      lossFirst: +loss[0]!.toFixed(4), lossLast: +loss.at(-1)!.toFixed(4), seconds: +seconds.toFixed(1),
      structurePreserved: +(preserved / held.length).toFixed(3),
      randomLatentsValid: `${valid}/${latents.length}`,
      randomLatentsRunSafely: `${safe}/${runs}`,
      blend,
    },
  };
}

if (import.meta.main) {
  const quick = process.env.OGMR_QUICK === '1';
  const { report } = trainAndMeasure(
    quick
      ? { train: 300, heldOut: 60, fit: { components: 24, epochs: 60 }, blendPairs: 2, steps: 20, randomRuns: 10 }
      : { train: 1200, heldOut: 200, fit: { components: 48, epochs: 150 }, blendPairs: 6, steps: 40, randomRuns: 50 },
  );
  const { blend, ...rest } = report;
  console.table(rest);
  console.table(blend);
}
