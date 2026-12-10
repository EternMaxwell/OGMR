import { createHash } from 'node:crypto';

/** Deterministic JSON: sorted object keys, numbers rounded to 12 significant digits, undefined dropped. */
export function canonicalJson(value: unknown): string {
  return JSON.stringify(sortValue(value));
}

function sortValue(v: unknown): unknown {
  if (typeof v === 'number') return Number.isFinite(v) ? (v === 0 ? 0 : Number(v.toPrecision(12))) : 0;
  if (Array.isArray(v)) return v.map(sortValue);
  if (v && typeof v === 'object') {
    const out: Record<string, unknown> = {};
    for (const k of Object.keys(v).sort()) {
      const x = (v as Record<string, unknown>)[k];
      if (x !== undefined) out[k] = sortValue(x);
    }
    return out;
  }
  return v;
}

export const sha256 = (s: string): string => createHash('sha256').update(s).digest('hex');

export const contentHash = (value: unknown): string => sha256(canonicalJson(value));

/** 32-bit FNV-1a, used for small deterministic identity embeddings. */
export function fnv1a(s: string, seed = 0x811c9dc5): number {
  let h = seed >>> 0;
  for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 0x01000193) >>> 0;
  }
  return h >>> 0;
}
