/**
 * Non-negative ridge least squares: the unique minimiser of |v - U a|^2 + mu |a|^2 subject to a >= 0,
 * for columns U (each of length v.length) and mu > 0. The objective is strictly convex, so the
 * minimiser is unique and depends continuously on v; any exact solver gives the same answer. This one
 * is the Lawson-Hanson active-set method on the Gram form (finite, deterministic: ties go to the
 * lowest index).
 */
export function nnlsRidge(columns: readonly ArrayLike<number>[], v: ArrayLike<number>, mu: number): number[] {
  const n = columns.length;
  const d = v.length;
  const G: number[][] = columns.map((a, i) =>
    columns.map((b, j) => {
      let s = i === j ? mu : 0;
      for (let k = 0; k < d; k++) s += a[k]! * b[k]!;
      return s;
    }),
  );
  const h = columns.map((a) => {
    let s = 0;
    for (let k = 0; k < d; k++) s += a[k]! * v[k]!;
    return s;
  });
  const TOL = 1e-12;
  const x = new Array<number>(n).fill(0);
  const passive = new Array<boolean>(n).fill(false);

  /** Solve G_PP s_P = h_P (Cholesky; G_PP is positive definite since mu > 0). */
  const solveP = (): number[] => {
    const P = [...Array(n).keys()].filter((i) => passive[i]);
    const m = P.length;
    const L: number[][] = Array.from({ length: m }, () => new Array<number>(m).fill(0));
    for (let i = 0; i < m; i++)
      for (let j = 0; j <= i; j++) {
        let s = G[P[i]!]![P[j]!]!;
        for (let k = 0; k < j; k++) s -= L[i]![k]! * L[j]![k]!;
        L[i]![j] = i === j ? Math.sqrt(Math.max(s, 1e-300)) : s / L[j]![j]!;
      }
    const y = new Array<number>(m).fill(0);
    for (let i = 0; i < m; i++) {
      let s = h[P[i]!]!;
      for (let k = 0; k < i; k++) s -= L[i]![k]! * y[k]!;
      y[i] = s / L[i]![i]!;
    }
    const z = new Array<number>(m).fill(0);
    for (let i = m - 1; i >= 0; i--) {
      let s = y[i]!;
      for (let k = i + 1; k < m; k++) s -= L[k]![i]! * z[k]!;
      z[i] = s / L[i]![i]!;
    }
    const out = new Array<number>(n).fill(0);
    P.forEach((p, i) => (out[p] = z[i]!));
    return out;
  };

  const gradient = (): number[] => h.map((hi, i) => hi - G[i]!.reduce((s, g, j) => s + g * x[j]!, 0));
  for (let outer = 0; outer < 4 * n + 4; outer++) {
    const w = gradient();
    let j = -1;
    for (let i = 0; i < n; i++) if (!passive[i] && w[i]! > TOL && (j < 0 || w[i]! > w[j]!)) j = i;
    if (j < 0) break;
    passive[j] = true;
    for (let inner = 0; inner < 4 * n + 4; inner++) {
      const s = solveP();
      let ok = true;
      for (let i = 0; i < n; i++) if (passive[i] && s[i]! <= TOL) ok = false;
      if (ok) {
        for (let i = 0; i < n; i++) x[i] = s[i]!;
        break;
      }
      // Step towards s as far as feasibility allows, then drop the variables that reached zero.
      let step = 1;
      for (let i = 0; i < n; i++) if (passive[i] && s[i]! <= TOL && x[i]! - s[i]! > 0) step = Math.min(step, x[i]! / (x[i]! - s[i]!));
      for (let i = 0; i < n; i++) {
        x[i] = x[i]! + step * (s[i]! - x[i]!);
        if (passive[i] && x[i]! <= TOL) {
          passive[i] = false;
          x[i] = 0;
        }
      }
    }
  }
  return x.map((a) => Math.max(0, a));
}
