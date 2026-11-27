/**
 * Latent operators over spell encodings. Every output is meant to be passed to TensorCodec.decode(),
 * which is total. (Composing spells into magic is not a latent operation: see ../compose.ts.)
 */
import { Rng } from '../../util/prng.ts';
import { subtreeSlots } from '../spec.ts';
import type { TensorCodec } from './tensor.ts';

export function lerp(a: ArrayLike<number>, b: ArrayLike<number>, t: number): Float64Array {
  return Float64Array.from({ length: a.length }, (_, i) => a[i]! + (b[i]! - a[i]!) * t);
}

/** Spherical interpolation of direction with linear interpolation of norm. */
export function slerp(a: ArrayLike<number>, b: ArrayLike<number>, t: number): Float64Array {
  let na = 0;
  let nb = 0;
  let d = 0;
  for (let i = 0; i < a.length; i++) {
    na += a[i]! ** 2;
    nb += b[i]! ** 2;
    d += a[i]! * b[i]!;
  }
  na = Math.sqrt(na);
  nb = Math.sqrt(nb);
  if (na < 1e-12 || nb < 1e-12) return lerp(a, b, t);
  const cos = Math.max(-1, Math.min(1, d / (na * nb)));
  const omega = Math.acos(cos);
  if (omega < 1e-6) return lerp(a, b, t);
  const s = Math.sin(omega);
  const wa = Math.sin((1 - t) * omega) / s / na;
  const wb = Math.sin(t * omega) / s / nb;
  const n = na + (nb - na) * t;
  return Float64Array.from({ length: a.length }, (_, i) => (a[i]! * wa + b[i]! * wb) * n);
}

/** Copy the subtree rooted at `slot` from spell b into a copy of spell a. Shape-preserving. */
export function crossover(codec: TensorCodec, a: ArrayLike<number>, b: ArrayLike<number>, slot: number): Float64Array {
  const out = Float64Array.from(a);
  for (const s of subtreeSlots(slot)) {
    const o = s * codec.slotSize;
    for (let k = 0; k < codec.slotSize; k++) out[o + k] = b[o + k]!;
  }
  return out;
}

export function mutate(a: ArrayLike<number>, sigma: number, rng: Rng): Float64Array {
  return Float64Array.from({ length: a.length }, (_, i) => a[i]! + sigma * rng.gaussian());
}

export function sample(size: number, sigma: number, rng: Rng): Float64Array {
  return Float64Array.from({ length: size }, () => sigma * rng.gaussian());
}
