/**
 * Blends stay alive (ogmr-tensor/0.6). A descriptor is read as an amount of concepts, so a blend
 * between two spells crossfades instead of passing through an empty spell, and every discrete choice,
 * the root's included, passes through zero only where it is itself in doubt.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import type { SpellNode } from '../src/format/types.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { measure, PAIRS } from '../bench/fusion.ts';

const reg = makeRegistry();
const LEX = 'ogmr.physical';
const P = (n: string): string => `${LEX}:${n}`;
const space = new ConceptSpace(reg, LEX);
const codec = new TensorCodec(space);
const pair = (name: string) => PAIRS.find((p) => p.name === name)!;
const weights = (picks: Array<{ ref: string; sign: number; weight: number }>): Record<string, number> =>
  Object.fromEntries(picks.map((p) => [`${p.ref.split(':')[1]}${p.sign < 0 ? '-' : ''}`, +p.weight.toFixed(3)]));
const scaled = (ref: string, k: number): Float64Array => space.descriptor(ref).map((y) => y * k);
const mix = (a: string, b: string, t: number): Float64Array => lerp(space.descriptor(a), space.descriptor(b), t);

describe('concept descriptors are read as amounts of concepts', () => {
  it('a scaled descriptor is that concept at that presence (it used to fade out below 0.8)', () => {
    for (const k of [1, 0.7, 0.3]) assert.ok(Math.abs(weights(space.decode(scaled(P('heat'), k), LEX, 'emit')).heat! - k) < 0.01, `x${k}`);
  });

  it('a blend of two concepts is both, crossfading, even across kinds', () => {
    const w = weights(space.decode(mix(P('heat'), P('liquid'), 0.5), LEX, 'emit'));
    assert.ok(Math.abs(w.heat! - 0.5) < 0.01 && Math.abs(w.liquid! - 0.5) < 0.01, JSON.stringify(w));
  });

  it('a concept with no root meaning crossfades in its own lexicon and is dropped elsewhere', () => {
    const fear = 'demo.frostfire:fear';
    const w = weights(space.decode(mix(P('heat'), fear, 0.5), 'demo.frostfire', 'emit'));
    assert.ok(Math.abs(w.heat! - 0.5) < 0.02 && Math.abs(w.fear! - 0.5) < 0.02, JSON.stringify(w));
    assert.deepEqual(space.decode(space.descriptor(fear), LEX, 'emit'), [], 'no counterpart: dropped, not guessed');
  });

  it('nothing cancels: half heating and half cooling is no concept at all', () => {
    const heat = space.descriptor(P('heat'));
    const cooling = space.signed(heat, -1);
    assert.deepEqual(space.decode(lerp(heat, cooling, 0.5), LEX, 'emit'), []);
  });

  it('a field reads only what it can hold: heat blended with a slowing modifier is, to an emit channel, less heat', () => {
    const w = weights(space.decode(mix(P('heat'), P('gravity'), 0.3), LEX, 'emit'));
    assert.deepEqual(Object.keys(w), ['heat']);
    assert.ok(Math.abs(w.heat! - 0.7) < 0.01, JSON.stringify(w));
  });
});

describe('blends between spells stay alive and continuous', () => {
  it('heat burst -> liquid burst never drops below 90 % of the straight line between its ends', () => {
    const m = measure(pair('heat burst -> liquid burst').a, pair('heat burst -> liquid burst').b, 40);
    assert.equal(m.dead, 0);
    assert.ok(m.minLive > 0.9, `least alive ${m.minLive.toFixed(2)}`);
    assert.ok(m.ratio > 2.5, `refine ratio ${m.ratio.toFixed(2)}`);
  });

  it('the midpoint of a fire burst and a water burst decodes to an emit of both', () => {
    const p = pair('heat burst -> liquid burst');
    const s = codec.decode(lerp(codec.encode(p.a, LEX), codec.encode(p.b, LEX), 0.5), LEX);
    const root = s.root as Extract<SpellNode, { role: 'emit' }>;
    assert.deepEqual(root.channels.map((c) => c.concept).sort(), [P('heat'), P('liquid')]);
  });

  it('a change of root role is dead only where the role is in doubt (it was 42 % of the way)', () => {
    const m = measure(pair('heat burst -> heat bolt').a, pair('heat burst -> heat bolt').b, 20);
    assert.ok(m.dead <= 0.1, `dead ${(100 * m.dead).toFixed(0)} %`);
    assert.ok(m.ratio > 3, `refine ratio ${m.ratio.toFixed(2)}`);
  });

  it("the root's own gates take effect: a sense -> periodic react no longer jumps (refine ratio was 1.0)", () => {
    const m = measure(pair('ward -> pulse').a, pair('ward -> pulse').b, 40);
    assert.ok(m.ratio > 3, `refine ratio ${m.ratio.toFixed(2)}`);
  });
});
