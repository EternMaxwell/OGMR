/**
 * Non-negative ridge least squares: the unique minimiser of |v - U a|^2 + mu |a|^2 subject to a >= 0,
 * for columns U (each of length v.length) and mu > 0. The objective is strictly convex, so the
 * minimiser is unique and depends continuously on v; any exact solver gives the same answer. This one
 * is the Lawson-Hanson active-set method on the Gram form (finite, deterministic: ties go to the
 * lowest index).
 */
export function buildRidgeGram(columns: readonly ArrayLike<number>[], mu: number): number[][] {
  const n = columns.length;
  const d = n > 0 ? columns[0]!.length : 0;
  const G: number[][] = Array.from({ length: n }, () => new Array<number>(n).fill(0));
  for (let i = 0; i < n; i++) {
    const a = columns[i]!;
    for (let j = 0; j <= i; j++) {
      const b = columns[j]!;
      let s = i === j ? mu : 0;
      for (let k = 0; k < d; k++) s += a[k]! * b[k]!;
      G[i]![j] = s;
      G[j]![i] = s;
    }
  }
  return G;
}

/** Solve min_{a >= 0} 1/2 a^T G a - h^T a for symmetric positive-definite Gram matrix `G`. */
export function nnlsGram(G: readonly (readonly number[])[], h: readonly number[]): number[] {
  const n = h.length;
  const TOL = 1e-12;
  const x = new Array<number>(n).fill(0);
  const passive = new Array<boolean>(n).fill(false);

  const P: number[] = [];
  const solveP = (): number[] => {
    P.length = 0;
    for (let i = 0; i < n; i++) if (passive[i]) P.push(i);
    const m = P.length;
    const L: number[][] = Array.from({ length: m }, () => new Array<number>(m).fill(0));
    for (let i = 0; i < m; i++) {
      const pi = P[i]!;
      const Li = L[i]!;
      for (let j = 0; j <= i; j++) {
        let s = G[pi]![P[j]!]!;
        const Lj = L[j]!;
        for (let k = 0; k < j; k++) s -= Li[k]! * Lj[k]!;
        Li[j] = i === j ? Math.sqrt(Math.max(s, 1e-300)) : s / Lj[j]!;
      }
    }
    const y = new Array<number>(m).fill(0);
    for (let i = 0; i < m; i++) {
      let s = h[P[i]!]!;
      const Li = L[i]!;
      for (let k = 0; k < i; k++) s -= Li[k]! * y[k]!;
      y[i] = s / Li[i]!;
    }
    const z = new Array<number>(m).fill(0);
    for (let i = m - 1; i >= 0; i--) {
      let s = y[i]!;
      for (let k = i + 1; k < m; k++) s -= L[k]![i]! * z[k]!;
      z[i] = s / L[i]![i]!;
    }
    const out = new Array<number>(n).fill(0);
    for (let i = 0; i < m; i++) out[P[i]!] = z[i]!;
    return out;
  };

  const w = new Array<number>(n).fill(0);
  for (let outer = 0; outer < 4 * n + 4; outer++) {
    let j = -1;
    for (let i = 0; i < n; i++) {
      let gx = 0;
      const Gi = G[i]!;
      for (let k = 0; k < n; k++) gx += Gi[k]! * x[k]!;
      const wi = h[i]! - gx;
      w[i] = wi;
      if (!passive[i] && wi > TOL && (j < 0 || wi > w[j]!)) j = i;
    }
    if (j < 0) break;
    passive[j] = true;
    for (let inner = 0; inner < 4 * n + 4; inner++) {
      const s = solveP();
      let ok = true;
      for (let i = 0; i < n; i++) if (passive[i] && s[i]! <= 0) { ok = false; break; }
      if (ok) {
        for (let i = 0; i < n; i++) x[i] = s[i]!;
        break;
      }
      // Step towards s as far as feasibility allows, then drop variables that hit zero.
      let step = 1;
      for (let i = 0; i < n; i++) if (passive[i] && s[i]! <= 0 && x[i]! - s[i]! > 0) step = Math.min(step, x[i]! / (x[i]! - s[i]!));
      for (let i = 0; i < n; i++) {
        x[i] = x[i]! + step * (s[i]! - x[i]!);
        if (passive[i] && x[i]! <= 1e-15) {
          passive[i] = false;
          x[i] = 0;
        }
      }
    }
  }
  for (let i = 0; i < n; i++) if (x[i]! < 0) x[i] = 0;
  return x;
}

export function nnlsRidge(columns: readonly ArrayLike<number>[], v: ArrayLike<number>, mu: number): number[] {
  const d = v.length;
  const h = columns.map((a) => {
    let s = 0;
    for (let k = 0; k < d; k++) s += a[k]! * v[k]!;
    return s;
  });
  return nnlsGram(buildRidgeGram(columns, mu), h);
}
