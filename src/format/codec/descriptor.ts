/**
 * Name-free concept descriptors for neural codecs (`0013` / 3 kinds: signal, modulation, scope).
 *   [ kind one-hot (3) x 2 | anchor vector over root basis (B) | 8-d identity embedding x 0.5 ]
 *
 * Unlike edition 10, `scope` concepts also participate in `basis` and resolve anchors along `refines`,
 * so scopes degrade and transfer across lexicons in the same root family just like signals and modulations.
 */
import { fnv1a } from '../../util/hash.ts';
import { smoothstep } from '../../util/math.ts';
import { buildRidgeGram, nnlsGram } from '../../util/nnls.ts';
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

interface CandEntry {
  ref: ConceptRef;
  sign: 1 | -1;
  kind: number;
  desc: Float64Array;
  anchor: Float64Array;
  norm2: number;
}

interface GroupEntry {
  anchor: Float64Array;
  scale: number;
  nearIdx: number[];
}

interface DecodeTable {
  heldMask: Uint8Array;
  cands: CandEntry[];
  bareByKind: number[][];
  groups: GroupEntry[];
  gram: number[][];
}

interface MatchEntry {
  ref: ConceptRef;
  sign: 1 | -1;
  anchor: Float64Array;
  bucket: number;
}

export class ConceptSpace {
  readonly reg: LexiconRegistry;
  readonly root: string;
  readonly basis: ConceptRef[];
  readonly dim: number;
  private readonly anchorStart = KINDS.length;
  private readonly identityStart: number;
  private readonly basisIndex: Map<ConceptRef, number>;
  private readonly rootScopes: ConceptRef[];
  private readonly cache = new Map<ConceptRef, Float64Array>();
  private readonly decodeCache = new Map<string, DecodeTable>();
  private readonly matchCache = new Map<string, MatchEntry[]>();
  private bridgeCount: number;

  constructor(reg: LexiconRegistry, rootLexicon: string) {
    this.reg = reg;
    this.root = rootLexicon;
    // All 3 operational kinds (signal, modulation, scope) visible from root form the basis.
    this.basis = reg.visible(rootLexicon);
    this.identityStart = this.anchorStart + this.basis.length;
    this.dim = this.identityStart + IDENTITY_DIMS;
    this.basisIndex = new Map(this.basis.map((ref, i) => [ref, i]));
    this.rootScopes = this.basis.filter((b) => this.reg.kindOf(b) === 'scope');
    this.bridgeCount = reg.bridges.length;
  }

  private checkEpoch(): void {
    const bc = this.reg.bridges.length;
    if (bc !== this.bridgeCount) {
      this.bridgeCount = bc;
      this.cache.clear();
      this.decodeCache.clear();
      this.matchCache.clear();
    }
  }

  private rawDescriptor(ref: ConceptRef): Float64Array {
    this.checkEpoch();
    const hit = this.cache.get(ref);
    if (hit) return hit;
    const d = new Float64Array(this.dim);
    const kind = this.reg.kindOf(ref);
    if (kind) d[KINDS.indexOf(kind)] = KIND_SCALE;
    if (kind === 'scope') {
      const res = resolveScope(this.reg, ref, this.rootScopes);
      if (res.target) {
        const bi = this.basisIndex.get(res.target);
        if (bi !== undefined) d[this.anchorStart + bi] = 1;
      }
    } else if (kind) {
      for (const r of resolveDelivery(this.reg, ref, this.basis).routes) {
        const bi = this.basisIndex.get(r.target);
        if (bi !== undefined) d[this.anchorStart + bi]! += r.weight * r.sign;
      }
    }
    for (let k = 0; k < IDENTITY_DIMS; k++) {
      d[this.identityStart + k] = ((fnv1a(ref, 0x9e3779b9 + k * 0x85ebca6b) / 0xffffffff) * 2 - 1) * IDENTITY_SCALE;
    }
    if (kind) this.cache.set(ref, d);
    return d;
  }

  descriptor(ref: ConceptRef): Float64Array {
    return Float64Array.from(this.rawDescriptor(ref));
  }

  anchor(ref: ConceptRef): Float64Array {
    return Float64Array.from(this.rawDescriptor(ref).subarray(this.anchorStart, this.identityStart));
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

  private matchEntries(kind: Kind, lexicon: string, field: Field): MatchEntry[] {
    this.checkEpoch();
    const key = `${kind}\0${lexicon}\0${field}`;
    const hit = this.matchCache.get(key);
    if (hit) return hit;
    const out: MatchEntry[] = [];
    for (const ref of this.reg.visible(lexicon)) {
      if (this.reg.kindOf(ref) !== kind) continue;
      const a = this.rawDescriptor(ref).subarray(this.anchorStart, this.identityStart);
      const bucket = this.bucket(ref);
      for (const s of this.signs(ref, field)) {
        out.push({ ref, sign: s, anchor: a, bucket });
      }
    }
    if (this.reg.has(lexicon)) this.matchCache.set(key, out);
    return out;
  }

  match(kind: Kind, target: ArrayLike<number>, bucket: number, lexicon: string, field: Field, prefer: 1 | -1 = 1): Pick | null {
    const entries = this.matchEntries(kind, lexicon, field);
    let best: { ref: ConceptRef; sign: 1 | -1; d2: number; hit: boolean } | null = null;
    for (let e = 0; e < entries.length; e++) {
      const m = entries[e]!;
      const a = m.anchor;
      const s = m.sign;
      let d2 = 0;
      for (let i = 0; i < a.length; i++) {
        const ti = target[i];
        const diff = (Number.isFinite(ti) ? ti! : 0) - s * a[i]!;
        d2 += diff * diff;
      }
      const hit = m.bucket === bucket && s === prefer;
      if (!best || d2 < best.d2 - 1e-9 || (Math.abs(d2 - best.d2) <= 1e-9 && hit && !best.hit)) {
        best = { ref: m.ref, sign: s, d2, hit };
      }
    }
    return best && best.d2 <= ACCEPT_D2 ? { ref: best.ref, sign: best.sign, weight: 1 } : null;
  }

  signed(desc: ArrayLike<number>, sign: 1 | -1): Float64Array {
    const out = Float64Array.from(desc);
    if (sign < 0) for (let i = this.anchorStart; i < this.identityStart; i++) out[i] = -out[i]!;
    return out;
  }

  private decodeTable(lexicon: string, field: Field): DecodeTable {
    this.checkEpoch();
    const key = `${lexicon}\0${field}`;
    const hit = this.decodeCache.get(key);
    if (hit) return hit;

    const kinds = FIELD_KINDS[field];
    const A0 = this.anchorStart;
    const M = this.identityStart;
    const B = M - A0;
    const heldMask = new Uint8Array(M);
    for (let k = 0; k < A0; k++) if (kinds.includes(KINDS[k]!)) heldMask[k] = 1;
    for (let i = 0; i < B; i++) if (kinds.includes(this.reg.kindOf(this.basis[i]!)!)) heldMask[A0 + i] = 1;

    const cands: CandEntry[] = [];
    const anchoredIdx: number[] = [];
    const bareByKind: number[][] = KINDS.map(() => []);
    for (const ref of this.reg.visible(lexicon)) {
      const kind = this.reg.kindOf(ref);
      if (!kind || !kinds.includes(kind)) continue;
      const desc = this.rawDescriptor(ref);
      const kindIdx = KINDS.indexOf(kind);
      for (const sg of this.signs(ref, field)) {
        const anchor = new Float64Array(B);
        let n2 = 0;
        for (let i = 0; i < B; i++) {
          if (heldMask[A0 + i]) {
            const val = sg * desc[A0 + i]!;
            anchor[i] = val;
            n2 += val * val;
          }
        }
        const ci = cands.length;
        cands.push({ ref, sign: sg, kind: kindIdx, desc, anchor, norm2: n2 });
        if (n2 > 1e-12) anchoredIdx.push(ci);
        else bareByKind[kindIdx]!.push(ci);
      }
    }

    const rawGroups: Array<{ anchor: Float64Array; norm2: number; members: number[] }> = [];
    for (const ci of anchoredIdx) {
      const c = cands[ci]!;
      let found: (typeof rawGroups)[number] | undefined;
      for (const g of rawGroups) {
        let same = true;
        for (let i = 0; i < B; i++) if (g.anchor[i] !== c.anchor[i]) { same = false; break; }
        if (same) { found = g; break; }
      }
      if (found) found.members.push(ci);
      else rawGroups.push({ anchor: c.anchor, norm2: c.norm2, members: [ci] });
    }

    const groups: GroupEntry[] = rawGroups.map((g) => {
      const nearIdx: number[] = [];
      for (const ci of anchoredIdx) {
        const ca = cands[ci]!.anchor;
        let d2 = 0;
        for (let i = 0; i < B; i++) {
          const diff = ca[i]! - g.anchor[i]!;
          d2 += diff * diff;
        }
        if (d2 < CONCEPT_KERNEL) nearIdx.push(ci);
      }
      return {
        anchor: g.anchor,
        scale: 1 + MIX_RIDGE / Math.max(g.norm2, 1e-12),
        nearIdx: nearIdx.length ? nearIdx : g.members,
      };
    });

    const gram = buildRidgeGram(groups.map((g) => g.anchor), MIX_RIDGE);
    const table: DecodeTable = { heldMask, cands, bareByKind, groups, gram };
    if (this.reg.has(lexicon)) this.decodeCache.set(key, table);
    return table;
  }

  /** Continuous non-negative ridge mixture decoding of a concept descriptor. */
  decode(v: ArrayLike<number>, lexicon: string, field: Field, hard = false): Pick[] {
    const table = this.decodeTable(lexicon, field);
    const { heldMask, cands, bareByKind, groups, gram } = table;
    if (!cands.length) return [];

    const A0 = this.anchorStart;
    const M = this.identityStart;
    const B = M - A0;
    const x = (i: number): number => {
      const vi = v[i];
      return Number.isFinite(vi) ? vi! : 0;
    };

    if (hard) {
      let best: { ref: ConceptRef; sign: 1 | -1; d: number } | null = null;
      for (let ci = 0; ci < cands.length; ci++) {
        const c = cands[ci]!;
        const desc = c.desc;
        const sg = c.sign;
        let d = 0;
        for (let i = 0; i < this.dim; i++) {
          const diff = x(i) - (i >= A0 && i < M ? sg * desc[i]! : desc[i]!);
          d += diff * diff;
        }
        if (!best || d < best.d) best = { ref: c.ref, sign: sg, d };
      }
      return best ? [{ ref: best.ref, sign: best.sign, weight: 1 }] : [];
    }

    const kindT = new Float64Array(A0);
    let k2 = 0;
    for (let k = 0; k < A0; k++) {
      const val = heldMask[k] ? Math.max(0, x(k)) / KIND_SCALE : 0;
      kindT[k] = val;
      k2 += val * val;
    }
    const anchorT = new Float64Array(B);
    let a2 = 0;
    for (let i = 0; i < B; i++) {
      if (heldMask[A0 + i]) {
        const val = x(A0 + i);
        anchorT[i] = val;
        a2 += val * val;
      }
    }
    if (k2 < 1e-12 && a2 < 1e-12) return [];

    const nCands = cands.length;
    const di = new Float64Array(nCands);
    for (let ci = 0; ci < nCands; ci++) {
      const desc = cands[ci]!.desc;
      let d = 0;
      for (let i = M; i < this.dim; i++) {
        const diff = x(i) - desc[i]!;
        d += diff * diff;
      }
      di[ci] = d;
    }

    const p = new Float64Array(nCands);
    const split = (mass: number, idxs: readonly number[]): void => {
      const m = idxs.length;
      if (!(mass > 0) || !m) return;
      let top = Infinity;
      for (let i = 0; i < m; i++) {
        const d = di[idxs[i]!]!;
        if (d < top) top = d;
      }
      let z = 0;
      const ws = new Float64Array(m);
      for (let i = 0; i < m; i++) {
        const ci = idxs[i]!;
        const w = (kindT[cands[ci]!.kind]! + 1e-6) * Math.exp(-(di[ci]! - top) / CONCEPT_TEMPERATURE);
        ws[i] = w;
        z += w;
      }
      const scale = mass / z;
      for (let i = 0; i < m; i++) {
        const ci = idxs[i]!;
        p[ci] = p[ci]! + ws[i]! * scale;
      }
    };

    const rec = new Float64Array(B);
    if (groups.length && a2 >= 1e-12) {
      const h = new Array<number>(groups.length);
      for (let g = 0; g < groups.length; g++) {
        const ga = groups[g]!.anchor;
        let s = 0;
        for (let i = 0; i < B; i++) s += ga[i]! * anchorT[i]!;
        h[g] = s;
      }
      const alpha = nnlsGram(gram, h);
      for (let g = 0; g < groups.length; g++) {
        const ag = alpha[g]!;
        if (!(ag > 0)) continue;
        const grp = groups[g]!;
        const ga = grp.anchor;
        for (let i = 0; i < B; i++) rec[i] = rec[i]! + ag * ga[i]!;
        split(ag * grp.scale, grp.nearIdx);
      }
    }

    const kindRec = new Float64Array(A0);
    for (let ci = 0; ci < nCands; ci++) {
      const w = p[ci]!;
      if (w > 0) kindRec[cands[ci]!.kind]! += w;
    }
    for (let k = 0; k < A0; k++) {
      const left = kindT[k]! - kindRec[k]!;
      if (left > 0) split(Math.min(1, left), bareByKind[k]!);
    }

    const finalKind = new Float64Array(A0);
    for (let ci = 0; ci < nCands; ci++) {
      const w = p[ci]!;
      if (w > 0) finalKind[cands[ci]!.kind]! += w;
    }

    const ratio = (t: ArrayLike<number>, r: ArrayLike<number>): number => {
      let e = 0;
      let n = 0;
      for (let i = 0; i < t.length; i++) {
        const diff = t[i]! - r[i]!;
        e += diff * diff;
        n += t[i]! * t[i]! + r[i]! * r[i]!;
      }
      return n < 1e-12 ? 0 : e / n;
    };
    const accept = 1 - smoothstep(MIX_FADE[0], MIX_FADE[1], Math.max(ratio(anchorT, rec), ratio(kindT, finalKind)));
    if (accept <= 0) return [];

    const out: Pick[] = [];
    for (let ci = 0; ci < nCands; ci++) {
      const w0 = p[ci]!;
      if (!(w0 > 0)) continue;
      const w = Math.min(1, w0 * accept);
      const kept = w * smoothstep(MIX_THRESHOLD / 2, MIX_THRESHOLD, w);
      if (kept > 0) {
        const c = cands[ci]!;
        out.push({ ref: c.ref, sign: c.sign, weight: kept });
      }
    }
    return out.sort((q, r) => r.weight - q.weight);
  }
}
