/**
 * Name-free concept descriptors for neural codecs.
 *   [ kind one-hot x2 | anchor vector over the root basis | 8-d identity embedding x0.25 ]
 * The anchor vector is the signed, budget-weighted resolution of a concept onto the root lexicon's
 * energetic concepts (through refines/degrade/bridges), so related concepts land near each other and
 * a tensor encoded under one lexicon decodes under any lexicon of the same root family.
 */
import { fnv1a } from '../../util/hash.ts';
import { softmax } from '../../util/math.ts';
import type { LexiconRegistry } from '../lexicon.ts';
import { resolveDelivery } from '../resolve.ts';
import { CONCEPT_TEMPERATURE, CONCEPT_THRESHOLD } from '../spec.ts';
import { KINDS, type ConceptRef, type Kind } from '../types.ts';

export const IDENTITY_DIMS = 8;
const IDENTITY_SCALE = 0.5;
const KIND_SCALE = 2;

export interface Pick {
  ref: ConceptRef;
  sign: 1 | -1;
  weight: number;
}

export class ConceptSpace {
  readonly reg: LexiconRegistry;
  readonly root: string;
  readonly basis: ConceptRef[];
  readonly dim: number;
  private readonly anchorStart = KINDS.length;
  private readonly identityStart: number;
  private readonly cache = new Map<ConceptRef, Float64Array>();

  constructor(reg: LexiconRegistry, rootLexicon: string) {
    this.reg = reg;
    this.root = rootLexicon;
    this.basis = reg.visible(rootLexicon).filter((r) => reg.energetic(r) !== undefined);
    this.identityStart = this.anchorStart + this.basis.length;
    this.dim = this.identityStart + IDENTITY_DIMS;
  }

  descriptor(ref: ConceptRef): Float64Array {
    const hit = this.cache.get(ref);
    if (hit) return hit;
    const d = new Float64Array(this.dim);
    const kind = this.reg.kindOf(ref);
    if (kind) d[KINDS.indexOf(kind)] = KIND_SCALE;
    if (this.reg.energetic(ref)) {
      for (const r of resolveDelivery(this.reg, ref, this.basis).routes) d[this.anchorStart + this.basis.indexOf(r.target)]! += r.weight * r.sign;
    }
    for (let k = 0; k < IDENTITY_DIMS; k++) d[this.identityStart + k] = ((fnv1a(ref, 0x9e3779b9 + k * 0x85ebca6b) / 0xffffffff) * 2 - 1) * IDENTITY_SCALE;
    this.cache.set(ref, d);
    return d;
  }

  /**
   * Decode a (possibly blended or random) descriptor into a mixture of visible concepts of the allowed
   * kinds. Soft by default (softmax over squared distance, then a continuous soft threshold); `hard`
   * returns only the nearest concept (used as the ungated baseline).
   */
  decode(v: ArrayLike<number>, lexicon: string, kinds: readonly Kind[], allowFlip: boolean, hard = false): Pick[] {
    const cands: Array<{ ref: ConceptRef; sign: 1 | -1; d2: number }> = [];
    for (const ref of this.reg.visible(lexicon)) {
      const kind = this.reg.kindOf(ref);
      if (!kind || !kinds.includes(kind)) continue;
      const desc = this.descriptor(ref);
      const decl = this.reg.energetic(ref);
      const signs: Array<1 | -1> = allowFlip && decl?.kind === 'quantity' && decl.signed ? [1, -1] : [1];
      for (const s of signs) {
        let d2 = 0;
        for (let i = 0; i < this.dim; i++) {
          const target = i >= this.anchorStart && i < this.identityStart ? desc[i]! * s : desc[i]!;
          const x = Number.isFinite(v[i]) ? v[i]! : 0;
          d2 += (x - target) ** 2;
        }
        cands.push({ ref, sign: s, d2 });
      }
    }
    if (!cands.length) return [];
    if (hard) {
      const best = cands.reduce((a, b) => (b.d2 < a.d2 ? b : a));
      return [{ ref: best.ref, sign: best.sign, weight: 1 }];
    }
    const p = softmax(cands.map((c) => -c.d2 / CONCEPT_TEMPERATURE));
    const out: Pick[] = [];
    cands.forEach((c, i) => {
      const w = Math.max(0, p[i]! - CONCEPT_THRESHOLD) / (1 - CONCEPT_THRESHOLD);
      if (w > 0) out.push({ ref: c.ref, sign: c.sign, weight: w });
    });
    return out.sort((a, b) => b.weight - a.weight);
  }
}
