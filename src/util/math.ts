export const clamp = (x: number, lo: number, hi: number): number => (x < lo ? lo : x > hi ? hi : x);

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
  const t = clamp((x - e0) / (e1 - e0), 0, 1);
  return t * t * (3 - 2 * t);
};

/** Numerically stable softmax; non-finite logits are treated as -Infinity-ish (-1e9). */
export function softmax(logits: readonly number[]): number[] {
  const xs = logits.map((x) => (Number.isFinite(x) ? x : -1e9));
  const m = Math.max(...xs);
  const ex = xs.map((x) => Math.exp(x - m));
  const s = ex.reduce((a, b) => a + b, 0);
  return ex.map((e) => e / s);
}

/** Probability margin between the best and second-best entries. */
export function topMargin(p: readonly number[]): { index: number; margin: number } {
  let i1 = 0;
  for (let i = 1; i < p.length; i++) if (p[i]! > p[i1]!) i1 = i;
  let second = 0;
  for (let i = 0; i < p.length; i++) if (i !== i1 && p[i]! > second) second = p[i]!;
  return { index: i1, margin: p[i1]! - second };
}

/** Round to 12 significant digits so canonical JSON is stable across float noise. */
export function r12(x: number): number {
  if (x === 0 || !Number.isFinite(x)) return 0;
  return Number(x.toPrecision(12));
}

export const sum = (xs: readonly number[]): number => xs.reduce((a, b) => a + b, 0);
