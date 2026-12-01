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
import { nnlsRidge } from '../../util/nnls.ts';
import { ACCEPT_D2, CONCEPT_KERNEL, CONCEPT_TEMPERATURE, MIX_FADE, MIX_RIDGE, MIX_THRESHOLD } from '../spec.ts';
import { KINDS, type ConceptRef, type Kind } from '../types.ts';

export const IDENTITY_DIMS = 8;
const IDENTITY_SCALE = 0.5;
const KIND_SCALE = 2;

/** The field a concept is decoded into: an emit channel, a modify channel, a react sensor, or a region shape. */
export type Field = 'emit' | 'modify' | 'sense' | 'shape';
/** Kinds each field accepts. */
export const FIELD_KINDS: Record<Field, readonly Kind[]> = { emit: ['quantity', 'substance'], modify: ['modifier'], sense: ['quantity', 'substance'], shape: ['shape'] };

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
   * Decode a (possibly blended, scaled or random) descriptor into a mixture of visible concepts of the
   * allowed kinds, continuously. A descriptor is read as an amount of concepts, not as one concept.
   * 0. The field reads only what it can hold: the kind and basis components of its accepted kinds.
   * 1. Meaning: the unique non-negative ridge least-squares fit of the descriptor's anchor by the
   *    candidates' signed anchors (each concept with each sign it may take; candidates of identical
   *    signed anchor taken together). A scaled concept reads as that concept at that presence, a blend
   *    of two as both. Using both signs of one concept never helps such a fit, so nothing cancels.
   * 2. Kind: each meaning's presence is split among its candidates by how much of their kind the
   *    descriptor holds, then by identity (heat from burn; across lexicons identity is noise and it
   *    never moves energy between meanings). Kind presence left over goes to concepts that have no
   *    anchor (no meaning on the root basis), split the same way.
   * 3. Fade what no mixture explains: the larger of the anchor's and the kind's relative residuals
   *    fades the result from MIX_FADE[0] to none at MIX_FADE[1]. A concept with no counterpart in the
   *    decoding lexicon is dropped this way, not guessed.
   * 4. Weights below MIX_THRESHOLD fade out smoothly.
   * Every step is continuous in the descriptor, so blends cross between concepts without a jump.
   * `hard` returns only the nearest concept by the full distance (the ungated baseline).
   */
  decode(v: ArrayLike<number>, lexicon: string, field: Field, hard = false): Pick[] {
    const kinds = FIELD_KINDS[field];
    const x = (i: number): number => (Number.isFinite(v[i]) ? v[i]! : 0);
    const A0 = this.anchorStart;
    const M = this.identityStart;
    // The field reads only the part of a descriptor it can hold: the kinds it accepts, and the basis
    // concepts of those kinds. (A blend of heat into a slowing field is, to an emit channel, less heat.)
    const held = (i: number): boolean => (i < A0 ? kinds.includes(KINDS[i]!) : kinds.includes(this.reg.kindOf(this.basis[i - A0]!)!));
    if (hard) {
      let best: { ref: ConceptRef; sign: 1 | -1; d: number } | null = null;
      for (const ref of this.reg.visible(lexicon)) {
        const kind = this.reg.kindOf(ref);
        if (!kind || !kinds.includes(kind)) continue;
        const desc = this.descriptor(ref);
        for (const sg of this.signs(ref, field)) {
          let d = 0;
          for (let i = 0; i < this.dim; i++) d += (x(i) - (i >= A0 && i < M ? sg * desc[i]! : desc[i]!)) ** 2;
          if (!best || d < best.d) best = { ref, sign: sg, d };
        }
      }
      return best ? [{ ref: best.ref, sign: best.sign, weight: 1 }] : [];
    }
    const kindT = KINDS.map((_, k) => (held(k) ? Math.max(0, x(k)) / KIND_SCALE : 0));
    const anchorT = Float64Array.from({ length: M - A0 }, (_, i) => (held(A0 + i) ? x(A0 + i) : 0));
    let k2 = 0;
    let a2 = 0;
    for (const k of kindT) k2 += k * k;
    for (const y of anchorT) a2 += y * y;
    if (k2 < 1e-12 && a2 < 1e-12) return [];

    const cands: Array<{ ref: ConceptRef; sign: 1 | -1; kind: number; anchor: Float64Array; di: number }> = [];
    for (const ref of this.reg.visible(lexicon)) {
      const kind = this.reg.kindOf(ref);
      if (!kind || !kinds.includes(kind)) continue;
      const desc = this.descriptor(ref);
      let di = 0;
      for (let i = M; i < this.dim; i++) di += (x(i) - desc[i]!) ** 2;
      for (const sg of this.signs(ref, field)) {
        const anchor = Float64Array.from({ length: M - A0 }, (_, i) => (held(A0 + i) ? sg * desc[A0 + i]! : 0));
        cands.push({ ref, sign: sg, kind: KINDS.indexOf(kind), anchor, di });
      }
    }
    if (!cands.length) return [];
    const norm2 = (u: Float64Array): number => u.reduce((s2, y) => s2 + y * y, 0);
    const anchored = cands.filter((c) => norm2(c.anchor) > 1e-12);
    const bare = cands.filter((c) => norm2(c.anchor) <= 1e-12);
    const p = new Map<(typeof cands)[number], number>();

    /** Split a presence among candidates: by how much of each one's kind the descriptor holds, then by identity. */
    const split = (mass: number, among: typeof cands): void => {
      if (!(mass > 0) || !among.length) return;
      const top = Math.min(...among.map((c) => c.di));
      const ws = among.map((c) => (kindT[c.kind]! + 1e-6) * Math.exp(-(c.di - top) / CONCEPT_TEMPERATURE));
      const z = ws.reduce((s2, w) => s2 + w, 0);
      among.forEach((c, i) => p.set(c, (p.get(c) ?? 0) + (mass * ws[i]!) / z));
    };

    // 1. Meaning: fit the anchor, over distinct signed anchors.
    const groups: Array<{ anchor: Float64Array; members: typeof cands }> = [];
    for (const c of anchored) {
      const g = groups.find((q) => q.anchor.every((y, i) => y === c.anchor[i]));
      if (g) g.members.push(c);
      else groups.push({ anchor: c.anchor, members: [c] });
    }
    const alpha = groups.length && a2 >= 1e-12 ? nnlsRidge(groups.map((g) => g.anchor), anchorT, MIX_RIDGE) : groups.map(() => 0);
    const rec = new Float64Array(M - A0);
    groups.forEach((g, k) => {
      for (let i = 0; i < rec.length; i++) rec[i] = rec[i]! + alpha[k]! * g.anchor[i]!;
    });
    // Near-identical meanings (closer than the meaning kernel) share their presence, so identity can
    // choose between them too; the kernel does not depend on the input.
    groups.forEach((g, k) => {
      if (!(alpha[k]! > 0)) return;
      const mass = alpha[k]! * (1 + MIX_RIDGE / Math.max(norm2(g.anchor), 1e-12));
      const near = anchored.filter((c) => c.anchor.reduce((s2, y, i) => s2 + (y - g.anchor[i]!) ** 2, 0) < CONCEPT_KERNEL);
      split(mass, near.length ? near : g.members);
    });

    // 2. Kind: what the anchored mixture leaves of each kind goes to the concepts with no anchor.
    const kindRec = KINDS.map(() => 0);
    for (const [c, w] of p) kindRec[c.kind]! += w;
    kindT.forEach((kt, k) => {
      const left = kt - kindRec[k]!;
      if (left > 0) {
        split(Math.min(1, left), bare.filter((c) => c.kind === k));
        for (const c of bare) if (c.kind === k) kindRec[k] = kindRec[k]! + (p.get(c) ?? 0);
      }
    });
    const finalKind = KINDS.map(() => 0);
    for (const [c, w] of p) finalKind[c.kind]! += w;

    // 3. Fade by what no mixture explains.
    const ratio = (t: ArrayLike<number>, r: ArrayLike<number>): number => {
      let e = 0;
      let n = 0;
      for (let i = 0; i < t.length; i++) {
        e += (t[i]! - r[i]!) ** 2;
        n += t[i]! ** 2 + r[i]! ** 2;
      }
      return n < 1e-12 ? 0 : e / n;
    };
    const accept = 1 - smoothstep(MIX_FADE[0], MIX_FADE[1], Math.max(ratio(anchorT, rec), ratio(kindT, finalKind)));
    if (accept <= 0) return [];

    // 4. Smoothly drop small weights.
    const out: Pick[] = [];
    for (const [c, w0] of p) {
      const w = Math.min(1, w0 * accept);
      const kept = w * smoothstep(MIX_THRESHOLD / 2, MIX_THRESHOLD, w);
      if (kept > 0) out.push({ ref: c.ref, sign: c.sign, weight: kept });
    }
    return out.sort((q, r) => r.weight - q.weight);
  }
}
