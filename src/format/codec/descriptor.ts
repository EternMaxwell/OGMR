/**
 * Name-free concept descriptors for neural codecs.
 *   [ kind one-hot x2 | anchor vector over the root basis | 8-d identity embedding x0.5 ]
 * The anchor vector is the signed, budget-weighted resolution of a concept onto the root lexicon's
 * energetic concepts (through refines/degrade/bridges), so related concepts land near each other and
 * a tensor encoded under one lexicon decodes under any lexicon of the same root family.
 */
import { fnv1a } from '../../util/hash.ts';
import { smoothstep, softmax } from '../../util/math.ts';
import type { LexiconRegistry } from '../lexicon.ts';
import { resolveDelivery } from '../resolve.ts';
import { ACCEPT_D2, CONCEPT_KERNEL, CONCEPT_TEMPERATURE, CONCEPT_THRESHOLD } from '../spec.ts';
import { KINDS, type ConceptRef, type Kind } from '../types.ts';

export const IDENTITY_DIMS = 8;
const IDENTITY_SCALE = 0.5;
const KIND_SCALE = 2;

/** The field a concept is decoded into: an emit channel, a modify channel, or a react sensor. */
export type Field = 'emit' | 'modify' | 'sense' | 'seek';
/** Kinds each field accepts. */
export const FIELD_KINDS: Record<Field, readonly Kind[]> = { emit: ['quantity', 'substance'], modify: ['modifier'], sense: ['quantity', 'substance'], seek: ['quantity', 'substance'] };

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

  /** The anchor part of a concept's descriptor (signed resolution onto the root basis). */
  anchor(ref: ConceptRef): Float64Array {
    return this.descriptor(ref).subarray(this.anchorStart, this.identityStart);
  }

  /** 8-bit identity bucket: a tie-breaker between concepts of the same kind and anchor. */
  bucket(ref: ConceptRef): number {
    return fnv1a(ref, 0x2545f491) & 0xff;
  }

  /**
   * Signs a concept may take in a field. An emit channel's value may be -1 only for a signed quantity;
   * a modifier strength may always flip; a sensor never flips.
   */
  signs(ref: ConceptRef, field: Field): ReadonlyArray<1 | -1> {
    const d = this.reg.energetic(ref);
    if (field === 'modify' && d?.kind === 'modifier') return [1, -1];
    if (field === 'emit' && d?.kind === 'quantity' && d.signed) return [1, -1];
    return [1];
  }

  /**
   * Hard match for discrete codecs. `target` is the SIGNED meaning to reproduce (for an emit channel,
   * value x anchor). Returns the visible concept of `kind`, with the sign it must take in `field`,
   * whose signed anchor is nearest. Ties go to the matching identity bucket with the `prefer` sign,
   * then to visible order. Null when nothing lies within ACCEPT_D2: a concept with no
   * counterpart in the decoding lexicon is dropped, not guessed.
   */
  match(kind: Kind, target: ArrayLike<number>, bucket: number, lexicon: string, field: Field, prefer: 1 | -1 = 1): Pick | null {
    let best: { ref: ConceptRef; sign: 1 | -1; d2: number; hit: boolean } | null = null;
    for (const ref of this.reg.visible(lexicon)) {
      if (this.reg.kindOf(ref) !== kind) continue;
      const a = this.anchor(ref);
      for (const s of this.signs(ref, field)) {
        let d2 = 0;
        for (let i = 0; i < a.length; i++) d2 += ((Number.isFinite(target[i]) ? target[i]! : 0) - s * a[i]!) ** 2;
        const hit = this.bucket(ref) === bucket && s === prefer;
        if (!best || d2 < best.d2 - 1e-9 || (Math.abs(d2 - best.d2) <= 1e-9 && hit && !best.hit)) best = { ref, sign: s, d2, hit };
      }
    }
    return best && best.d2 <= ACCEPT_D2 ? { ref: best.ref, sign: best.sign, weight: 1 } : null;
  }

  /** A copy of a descriptor whose anchor part is multiplied by `sign` (the signed meaning of a channel). */
  signed(desc: ArrayLike<number>, sign: 1 | -1): Float64Array {
    const out = Float64Array.from(desc);
    if (sign < 0) for (let i = this.anchorStart; i < this.identityStart; i++) out[i] = -out[i]!;
    return out;
  }

  /**
   * Decode a (possibly blended or random) descriptor into a mixture of visible concepts of the allowed
   * kinds, continuously:
   * 1. Meaning decides where probability goes: a softmax over the kind + anchor distance only.
   * 2. Identity only redistributes it among candidates whose anchors (nearly) coincide: each
   *    candidate passes its mass to its anchor neighbours in proportion to how well their identity
   *    embeddings fit. Across lexicons the identity hash is noise, so it can never pull energy to a
   *    concept of a different meaning; within a lexicon it still separates, e.g., heat from burn.
   * 3. A request far from every candidate fades out (zero energy) instead of landing on the least
   *    bad concept: full weight up to ACCEPT_D2 / 2, none beyond 2 x ACCEPT_D2.
   * 4. A continuous soft threshold drops small mixture weights.
   * `hard` returns only the nearest concept by the full distance (the ungated baseline).
   */
  decode(v: ArrayLike<number>, lexicon: string, field: Field, hard = false): Pick[] {
    const kinds = FIELD_KINDS[field];
    const x = (i: number): number => (Number.isFinite(v[i]) ? v[i]! : 0);
    const cands: Array<{ ref: ConceptRef; sign: 1 | -1; da: number; di: number; meaning: Float64Array }> = [];
    for (const ref of this.reg.visible(lexicon)) {
      const kind = this.reg.kindOf(ref);
      if (!kind || !kinds.includes(kind)) continue;
      const desc = this.descriptor(ref);
      for (const s of this.signs(ref, field)) {
        const meaning = desc.slice(0, this.identityStart);
        for (let i = this.anchorStart; i < this.identityStart; i++) meaning[i] = meaning[i]! * s;
        let da = 0;
        for (let i = 0; i < this.identityStart; i++) da += (x(i) - meaning[i]!) ** 2;
        let di = 0;
        for (let i = this.identityStart; i < this.dim; i++) di += (x(i) - desc[i]!) ** 2;
        cands.push({ ref, sign: s, da, di, meaning });
      }
    }
    if (!cands.length) return [];
    if (hard) {
      const best = cands.reduce((a, b) => (b.da + b.di < a.da + a.di ? b : a));
      return [{ ref: best.ref, sign: best.sign, weight: 1 }];
    }
    const T = CONCEPT_TEMPERATURE;
    const pa = softmax(cands.map((c) => -c.da / T));
    const sep = (a: Float64Array, b: Float64Array): number => {
      let d = 0;
      for (let i = 0; i < a.length; i++) d += (a[i]! - b[i]!) ** 2;
      return d;
    };
    // Candidate j hands its mass to candidates c with log-weight -sep(j,c)/CONCEPT_KERNEL - di(c)/T.
    // The kernel is far sharper than any identity difference, so identity can only choose among
    // candidates of (nearly) the same meaning. The kernel does not depend on the input, so its
    // sharpness costs no continuity. Computed in log space: identity terms underflow otherwise.
    const p = new Array<number>(cands.length).fill(0);
    cands.forEach((a, j) => {
      const logs = cands.map((b) => -sep(a.meaning, b.meaning) / CONCEPT_KERNEL - b.di / T);
      const top = Math.max(...logs);
      const ws = logs.map((l) => Math.exp(l - top));
      const z = ws.reduce((s, w) => s + w, 0);
      ws.forEach((w, c) => (p[c]! += (pa[j]! * w) / z));
    });
    const accept = 1 - smoothstep(ACCEPT_D2 / 2, 2 * ACCEPT_D2, Math.min(...cands.map((c) => c.da)));
    const out: Pick[] = [];
    cands.forEach((c, i) => {
      const w = (Math.max(0, p[i]! - CONCEPT_THRESHOLD) / (1 - CONCEPT_THRESHOLD)) * accept;
      if (w > 0) out.push({ ref: c.ref, sign: c.sign, weight: w });
    });
    return out.sort((a, b) => b.weight - a.weight);
  }
}
