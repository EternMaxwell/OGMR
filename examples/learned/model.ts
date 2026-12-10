/**
 * A small trained codec on top of OGMR's tensor codec, in plain TypeScript:
 *
 *   magic --TensorCodec--> x (40k) --PCA--> c (k, whitened) --MLP encoder--> z (8, in [-1,1])
 *   z --MLP decoder--> c' --PCA^-1--> x' --TensorCodec.decode (total)--> valid magic
 *
 * Both stages are learned from data: PCA over the tensor dimensions that vary in the training set,
 * then an autoencoder (tanh MLPs, Adam, mean-squared error) from the whitened PCA coordinates to
 * an 8-dimensional latent. The last step is OGMR's own total decoder, so every point of the
 * latent space, including blends and extrapolations, decodes to valid, runnable magic by
 * construction. What training buys is that nearby latents mean similar magic.
 */
import { Rng } from '../../src/util/prng.ts';

export interface LearnedCodec {
  size: number;
  /** Tensor dimensions that vary in the training data (the rest are the training mean). */
  dims: number[];
  mean: number[];
  /** k principal directions over `dims`, and their standard deviations. */
  basis: number[][];
  sd: number[];
  enc: Mlp;
  dec: Mlp;
}

interface Layer {
  w: Float64Array;
  b: Float64Array;
  inp: number;
  out: number;
  tanh: boolean;
}
type Mlp = Layer[];

export interface FitOptions {
  components?: number;
  hidden?: number;
  latent?: number;
  epochs?: number;
  lr?: number;
  seed?: number;
}

// ---- PCA ------------------------------------------------------------------------------------

/** PCA by the Gram matrix (n x n) and orthogonal iteration: cheap when samples << dimensions. */
function pca(rows: Float64Array[], k: number, rng: Rng): { basis: number[][]; sd: number[] } {
  const n = rows.length;
  const d = rows[0]!.length;
  const G = new Float64Array(n * n);
  for (let i = 0; i < n; i++)
    for (let j = i; j < n; j++) {
      let s = 0;
      const a = rows[i]!;
      const b = rows[j]!;
      for (let t = 0; t < d; t++) s += a[t]! * b[t]!;
      G[i * n + j] = s;
      G[j * n + i] = s;
    }
  k = Math.min(k, n - 1);
  let Q: Float64Array[] = Array.from({ length: k }, () => Float64Array.from({ length: n }, () => rng.gaussian()));
  for (let it = 0; it < 60; it++) {
    const Z = Q.map((q) => {
      const z = new Float64Array(n);
      for (let i = 0; i < n; i++) {
        let s = 0;
        for (let j = 0; j < n; j++) s += G[i * n + j]! * q[j]!;
        z[i] = s;
      }
      return z;
    });
    Q = gramSchmidt(Z);
  }
  const basis: number[][] = [];
  const sd: number[] = [];
  for (const q of Q) {
    // Eigenvalue of G for q, and the principal direction Xc^T q / sqrt(lambda).
    let lambda = 0;
    for (let i = 0; i < n; i++) {
      let s = 0;
      for (let j = 0; j < n; j++) s += G[i * n + j]! * q[j]!;
      lambda += q[i]! * s;
    }
    if (!(lambda > 1e-12)) continue;
    const v = new Array<number>(d).fill(0);
    for (let i = 0; i < n; i++) for (let t = 0; t < d; t++) v[t]! += rows[i]![t]! * q[i]!;
    const norm = Math.sqrt(lambda);
    basis.push(v.map((x) => x / norm));
    sd.push(Math.sqrt(lambda / Math.max(1, n - 1)));
  }
  return { basis, sd };
}

function gramSchmidt(vs: Float64Array[]): Float64Array[] {
  const out: Float64Array[] = [];
  for (const v of vs) {
    const u = Float64Array.from(v);
    for (const o of out) {
      let dp = 0;
      for (let i = 0; i < u.length; i++) dp += u[i]! * o[i]!;
      for (let i = 0; i < u.length; i++) u[i]! -= dp * o[i]!;
    }
    let l = 0;
    for (let i = 0; i < u.length; i++) l += u[i]! * u[i]!;
    l = Math.sqrt(l) || 1;
    for (let i = 0; i < u.length; i++) u[i]! /= l;
    out.push(u);
  }
  return out;
}

// ---- MLP ------------------------------------------------------------------------------------

function layer(inp: number, out: number, tanh: boolean, rng: Rng): Layer {
  const s = Math.sqrt(1 / inp);
  return { w: Float64Array.from({ length: inp * out }, () => rng.gaussian() * s), b: new Float64Array(out), inp, out, tanh };
}

function forward(m: Mlp, x: ArrayLike<number>): Float64Array[] {
  const acts: Float64Array[] = [Float64Array.from(x)];
  for (const L of m) {
    const a = acts.at(-1)!;
    const y = new Float64Array(L.out);
    for (let o = 0; o < L.out; o++) {
      let s = L.b[o]!;
      for (let i = 0; i < L.inp; i++) s += L.w[o * L.inp + i]! * a[i]!;
      y[o] = L.tanh ? Math.tanh(s) : s;
    }
    acts.push(y);
  }
  return acts;
}

/** Backpropagate dLoss/dOutput through an MLP, accumulating gradients; returns dLoss/dInput. */
function backward(m: Mlp, acts: Float64Array[], gOut: Float64Array, grads: Array<{ w: Float64Array; b: Float64Array }>): Float64Array {
  let g = gOut;
  for (let l = m.length - 1; l >= 0; l--) {
    const L = m[l]!;
    const a = acts[l]!;
    const y = acts[l + 1]!;
    const gz = L.tanh ? g.map((v, o) => v * (1 - y[o]! * y[o]!)) : g;
    const gIn = new Float64Array(L.inp);
    for (let o = 0; o < L.out; o++) {
      grads[l]!.b[o]! += gz[o]!;
      for (let i = 0; i < L.inp; i++) {
        grads[l]!.w[o * L.inp + i]! += gz[o]! * a[i]!;
        gIn[i]! += gz[o]! * L.w[o * L.inp + i]!;
      }
    }
    g = gIn;
  }
  return g;
}

// ---- codec ----------------------------------------------------------------------------------

/** PCA coordinates (whitened) of a tensor. */
export function project(model: Pick<LearnedCodec, 'dims' | 'mean' | 'basis' | 'sd'>, x: ArrayLike<number>): Float64Array {
  return Float64Array.from(model.basis, (v, k) => {
    let s = 0;
    model.dims.forEach((d, t) => (s += (x[d]! - model.mean[d]!) * v[t]!));
    return s / (model.sd[k] || 1);
  });
}

export function encode(model: LearnedCodec, x: ArrayLike<number>): Float64Array {
  return forward(model.enc, project(model, x)).at(-1)!;
}

/** Any latent -> a full tensor (then OGMR's total tensor decoder makes it valid magic). */
export function decode(model: LearnedCodec, z: ArrayLike<number>): Float64Array {
  const c = forward(model.dec, Array.from(z, (v) => (Number.isFinite(v) ? v : 0))).at(-1)!;
  const x = Float64Array.from(model.mean);
  model.dims.forEach((d, t) => {
    let s = 0;
    for (let k = 0; k < model.basis.length; k++) s += c[k]! * model.sd[k]! * model.basis[k]![t]!;
    x[d]! += s;
  });
  return x;
}

/** Train PCA then the autoencoder. Returns the model and its training loss curve. */
export function fit(xs: Float64Array[], opts: FitOptions = {}): { model: LearnedCodec; loss: number[] } {
  const rng = new Rng(opts.seed ?? 1);
  const size = xs[0]!.length;
  const mean = new Array<number>(size).fill(0);
  for (const x of xs) for (let i = 0; i < size; i++) mean[i]! += x[i]! / xs.length;
  const dims: number[] = [];
  for (let i = 0; i < size; i++) if (xs.some((x) => Math.abs(x[i]! - mean[i]!) > 1e-9)) dims.push(i);
  const rows = xs.map((x) => Float64Array.from(dims, (d) => x[d]! - mean[d]!));
  const { basis, sd } = pca(rows, opts.components ?? 48, rng);
  const k = basis.length;
  const H = opts.hidden ?? 64;
  const Z = opts.latent ?? 8;
  const enc: Mlp = [layer(k, H, true, rng), layer(H, Z, true, rng)];
  const dec: Mlp = [layer(Z, H, true, rng), layer(H, k, false, rng)];
  const partial = { dims, mean, basis, sd };
  const data = xs.map((x) => project(partial, x));
  const all = [...enc, ...dec];
  const m1 = all.map((L) => ({ w: new Float64Array(L.w.length), b: new Float64Array(L.b.length) }));
  const m2 = all.map((L) => ({ w: new Float64Array(L.w.length), b: new Float64Array(L.b.length) }));
  const lr = opts.lr ?? 3e-3;
  const loss: number[] = [];
  const batch = 32;
  let step = 0;
  for (let epoch = 0; epoch < (opts.epochs ?? 200); epoch++) {
    const order = data.map((_, i) => i).sort(() => rng.next() - 0.5);
    let total = 0;
    for (let s = 0; s < order.length; s += batch) {
      const grads = all.map((L) => ({ w: new Float64Array(L.w.length), b: new Float64Array(L.b.length) }));
      const idx = order.slice(s, s + batch);
      for (const i of idx) {
        const c = data[i]!;
        const ea = forward(enc, c);
        const da = forward(dec, ea.at(-1)!);
        const out = da.at(-1)!;
        const g = out.map((v, j) => (2 * (v - c[j]!)) / (k * idx.length));
        total += out.reduce((a, v, j) => a + (v - c[j]!) ** 2, 0) / k;
        const gz = backward(dec, da, g, grads.slice(enc.length));
        backward(enc, ea, gz, grads.slice(0, enc.length));
      }
      // Adam.
      step++;
      all.forEach((L, l) => {
        for (const key of ['w', 'b'] as const) {
          const p = L[key];
          const gr = grads[l]![key];
          const a = m1[l]![key];
          const v = m2[l]![key];
          for (let j = 0; j < p.length; j++) {
            a[j] = 0.9 * a[j]! + 0.1 * gr[j]!;
            v[j] = 0.999 * v[j]! + 0.001 * gr[j]! * gr[j]!;
            p[j]! -= (lr * (a[j]! / (1 - 0.9 ** step))) / (Math.sqrt(v[j]! / (1 - 0.999 ** step)) + 1e-8);
          }
        }
      });
    }
    loss.push(total / data.length);
  }
  return { model: { size, dims, mean, basis, sd, enc, dec }, loss };
}
