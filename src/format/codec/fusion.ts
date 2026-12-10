/**
 * Latent operators over Spell encodings (`ogmr-tensor/0.8`). Every output is meant to be passed to
 * `TensorCodec.decode()`, which is total. (Composing Spells into Magics lives in `../compose.ts`.)
 */
import { finiteOr } from '../../util/math.ts';
import { Rng } from '../../util/prng.ts';
import { EVENTS, SPELL_LEAVES, SPELL_NODES } from '../spec.ts';
import type { TensorCodec } from './tensor.ts';

function checkLengths(op: string, a: ArrayLike<number>, b: ArrayLike<number>): void {
  if (a.length !== b.length) throw new RangeError(`${op}: length mismatch (${a.length} !== ${b.length})`);
}

export function lerp(a: ArrayLike<number>, b: ArrayLike<number>, t: number): Float64Array {
  checkLengths('lerp', a, b);
  return Float64Array.from({ length: a.length }, (_, i) => a[i]! + (b[i]! - a[i]!) * t);
}

/** Spherical interpolation of direction with linear interpolation of norm. */
export function slerp(a: ArrayLike<number>, b: ArrayLike<number>, t: number): Float64Array {
  checkLengths('slerp', a, b);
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
  if (omega < 1e-6 || Math.PI - omega < 1e-6) return lerp(a, b, t);
  const s = Math.sin(omega);
  const wa = Math.sin((1 - t) * omega) / s / na;
  const wb = Math.sin(t * omega) / s / nb;
  const n = na + (nb - na) * t;
  return Float64Array.from({ length: a.length }, (_, i) => (a[i]! * wa + b[i]! * wb) * n);
}

/**
 * Typed slot crossover at index `slot` (0 <= slot < SPELL_NODES):
 * - `slot === 0`: copies Driver + all Leaves + sinks from `b`.
 * - `slot === 1`: keeps `a`'s Driver and splices in `b`'s Leaves + their driver-event routing!
 * - `slot >= 2`: splices tail Leaf slots `[slot - 1 .. SPELL_LEAVES - 1]` + their routing from `b`.
 */
export function crossover(codec: TensorCodec, a: ArrayLike<number>, b: ArrayLike<number>, slot: number): Float64Array {
  checkLengths('crossover', a, b);
  const out = Float64Array.from(a);
  const cut = Math.max(0, Math.min(SPELL_NODES - 1, Math.floor(finiteOr(slot, 0))));
  if (cut === 0) {
    for (let k = 0; k < codec.driverSize; k++) out[k] = b[k]!;
    out[codec.entryOff] = b[codec.entryOff]!;
    out[codec.entrySinkOff] = b[codec.entrySinkOff]!;
    out[codec.edgeSinkOff] = b[codec.edgeSinkOff]!;
  }
  const firstLeaf = Math.max(0, cut - 1);
  for (let leaf = firstLeaf; leaf < SPELL_LEAVES; leaf++) {
    const o = codec.leafOffset(leaf);
    for (let k = 0; k < codec.leafSize; k++) out[o + k] = b[o + k]!;
    out[codec.entryOff + 1 + leaf] = b[codec.entryOff + 1 + leaf]!;
    const eo = codec.edgeOff + leaf * EVENTS.length;
    for (let ev = 0; ev < EVENTS.length; ev++) out[eo + ev] = b[eo + ev]!;
  }
  return out;
}

export function mutate(a: ArrayLike<number>, sigma: number, rng: Rng): Float64Array {
  return Float64Array.from({ length: a.length }, (_, i) => a[i]! + sigma * rng.gaussian());
}

export function sample(size: number, sigma: number, rng: Rng): Float64Array {
  return Float64Array.from({ length: size }, () => sigma * rng.gaussian());
}
