/**
 * Name-free concept descriptors for neural codecs (`0013` / 3 kinds: signal, modulation, scope).
 *   [ kind one-hot (3) x 2 | anchor vector over root basis (B) | 8-d identity embedding x 0.5 ]
 *
 * Unlike edition 10, `scope` concepts also participate in `basis` and resolve anchors along `refines`,
 * so scopes degrade and transfer across lexicons in the same root family just like signals and modulations.
 */
import { fnv1a } from '../../util/hash.ts';
import { smoothstep } from '../../util/math.ts';
import { nnlsRidge } from '../../util/nnls.ts';
import type { LexiconRegistry } from '../lexicon.ts';
import { resolveDelivery, resolveScope } from '../resolve.ts';
import { ACCEPT_D2, CONCEPT_KERNEL, CONCEPT_TEMPERATURE, MIX_FADE, MIX_RIDGE, MIX_THRESHOLD } from '../spec.ts';
import { KINDS, type ConceptRef, type Kind } from '../types.ts';

export const IDENTITY_DIMS = 8;
const IDENTITY_SCALE = 0.5;
const KIND_SCALE = 2;

export type Field = 'emit' | 'modulate' | 'sense' | 'scope';
export const FIELD_KINDS: Record<Field, readonly Kind[]> = {
  emit: ['signal'],
  modulate: ['modulation'],
  sense: ['signal'],
  scope: ['scope'],
};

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
    // All 3 operational kinds (signal, modulation, scope) visible from root form the basis.
    this.basis = reg.visible(rootLexicon);
    this.identityStart = this.anchorStart + this.basis.length;
    this.dim = this.identityStart + IDENTITY_DIMS;
  }

  descriptor(ref: ConceptRef): Float64Array {
    const hit = this.cache.get(ref);
    if (hit) return hit;
    const d = new Float64Array(this.dim);
    const kind = this.reg.kindOf(ref);
    if (kind) d[KINDS.indexOf(kind)] = KIND_SCALE;
    if (kind === 'scope') {
      const rootScopes = this.basis.filter((b) => this.reg.kindOf(b) === 'scope');
      const res = resolveScope(this.reg, ref, rootScopes);
      if (res.target) {
        const bi = this.basis.indexOf(res.target);
        if (bi >= 0) d[this.anchorStart + bi] = 1;
      }
    } else if (kind) {
      for (const r of resolveDelivery(this.reg, ref, this.basis).routes) {
        const bi = this.basis.indexOf(r.target);
        if (bi >= 0) d[this.anchorStart + bi]! += r.weight * r.sign;
      }
    }
    for (let k = 0; k < IDENTITY_DIMS; k++) {
      d[this.identityStart + k] = ((fnv1a(ref, 0x9e3779b9 + k * 0x85ebca6b) / 0xffffffff) * 2 - 1) * IDENTITY_SCALE;
    }
    this.cache.set(ref, d);
    return d;
  }

  anchor(ref: ConceptRef): Float64Array {
    return this.descriptor(ref).subarray(this.anchorStart, this.identityStart);
  }

  bucket(ref: ConceptRef): number {
    return fnv1a(ref, 0x2545f491) & 0xff;
  }

  signs(ref: ConceptRef, field: Field): ReadonlyArray<1 | -1> {
    const d = this.reg.flux(ref);
    if (field === 'modulate' && d?.kind === 'modulation') return [1, -1];
    if (field === 'emit' && d?.kind === 'signal' && d.signed === true) return [1, -1];
    return [1];
  }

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

  signed(desc: ArrayLike<number>, sign: 1 | -1): Float64Array {
    const out = Float64Array.from(desc);
    if (sign < 0) for (let i = this.anchorStart; i < this.identityStart; i++) out[i] = -out[i]!;
    return out;
  }

  /** Continuous non-negative ridge mixture decoding of a concept descriptor. */
  decode(v: ArrayLike<number>, lexicon: string, field: Field, hard = false): Pick[] {
    const kinds = FIELD_KINDS[field];
    const x = (i: number): number => (Number.isFinite(v[i]) ? v[i]! : 0);
    const A0 = this.anchorStart;
    const M = this.identityStart;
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

    const split = (mass: number, among: typeof cands): void => {
      if (!(mass > 0) || !among.length) return;
      const top = Math.min(...among.map((c) => c.di));
      const ws = among.map((c) => (kindT[c.kind]! + 1e-6) * Math.exp(-(c.di - top) / CONCEPT_TEMPERATURE));
      const z = ws.reduce((s2, w) => s2 + w, 0);
      among.forEach((c, i) => p.set(c, (p.get(c) ?? 0) + (mass * ws[i]!) / z));
    };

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
    groups.forEach((g, k) => {
      if (!(alpha[k]! > 0)) return;
      const mass = alpha[k]! * (1 + MIX_RIDGE / Math.max(norm2(g.anchor), 1e-12));
      const near = anchored.filter((c) => c.anchor.reduce((s2, y, i) => s2 + (y - g.anchor[i]!) ** 2, 0) < CONCEPT_KERNEL);
      split(mass, near.length ? near : g.members);
    });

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

    const out: Pick[] = [];
    for (const [c, w0] of p) {
      const w = Math.min(1, w0 * accept);
      const kept = w * smoothstep(MIX_THRESHOLD / 2, MIX_THRESHOLD, w);
      if (kept > 0) out.push({ ref: c.ref, sign: c.sign, weight: kept });
    }
    return out.sort((q, r) => r.weight - q.weight);
  }
}
