export const clamp = (x: number, lo: number, hi: number): number =>
  Number.isNaN(x) ? lo : x < lo ? lo : x > hi ? hi : x;

/** Replace NaN/±Infinity with a default. */
export const finiteOr = (x: unknown, d: number): number =>
  typeof x === 'number' && Number.isFinite(x) ? x : d;

export const sigmoid = (x: number): number => {
  if (x >= 0) return 1 / (1 + Math.exp(-x));
  const e = Math.exp(x);
  return e / (1 + e);
};

export const logit = (p: number): number => {
  const q = clamp(p, 1e-9, 1 - 1e-9);
  return Math.log(q / (1 - q));
};

export const smoothstep = (e0: number, e1: number, x: number): number => {
  if (e1 === e0) return x >= e1 ? 1 : 0;
  const t = clamp((x - e0) / (e1 - e0), 0, 1);
  return t * t * (3 - 2 * t);
};

/** Numerically stable softmax; non-finite logits are treated as -1e9. */
export function softmax(logits: ArrayLike<number>): number[] {
  const n = logits.length;
  const out = new Array<number>(n);
  let m = -Infinity;
  for (let i = 0; i < n; i++) {
    const v = logits[i]!;
    const x = Number.isFinite(v) ? v : -1e9;
    out[i] = x;
    if (x > m) m = x;
  }
  let s = 0;
  for (let i = 0; i < n; i++) {
    const e = Math.exp(out[i]! - m);
    out[i] = e;
    s += e;
  }
  for (let i = 0; i < n; i++) out[i]! /= s;
  return out;
}

/** Probability margin between the best and second-best entries. */
export function topMargin(p: ArrayLike<number>): { index: number; margin: number } {
  if (p.length === 0) return { index: 0, margin: 0 };
  let i1 = 0;
  for (let i = 1; i < p.length; i++) if (p[i]! > p[i1]!) i1 = i;
  let second = p.length > 1 ? -Infinity : 0;
  for (let i = 0; i < p.length; i++) if (i !== i1 && p[i]! > second) second = p[i]!;
  return { index: i1, margin: p[i1]! - second };
}

/** Round to 12 significant digits so canonical JSON is stable across float noise. */
export function r12(x: number): number {
  if (x === 0 || !Number.isFinite(x)) return 0;
  return Number(x.toPrecision(12));
}
