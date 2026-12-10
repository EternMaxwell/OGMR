/**
 * Blends stay alive in Flow-DAG tensor space (`ogmr-tensor/0.8`).
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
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
  it('a scaled descriptor is that concept at that presence', () => {
    for (const k of [1, 0.7, 0.3]) assert.ok(Math.abs(weights(space.decode(scaled(P('heat'), k), LEX, 'emit')).heat! - k) < 0.01, `x${k}`);
  });

  it('a blend of two signals crossfades smoothly', () => {
    const w = weights(space.decode(mix(P('heat'), P('liquid'), 0.5), LEX, 'emit'));
    assert.ok(Math.abs(w.heat! - 0.5) < 0.01 && Math.abs(w.liquid! - 0.5) < 0.01, JSON.stringify(w));
  });

  it('a concept with no root meaning crossfades in its own lexicon and drops elsewhere', () => {
    const fear = 'demo.frostfire:fear';
    const w = weights(space.decode(mix(P('heat'), fear, 0.5), 'demo.frostfire', 'emit'));
    assert.ok(Math.abs(w.heat! - 0.5) < 0.02 && Math.abs(w.fear! - 0.5) < 0.02, JSON.stringify(w));
    assert.deepEqual(space.decode(space.descriptor(fear), LEX, 'emit'), []);
  });

  it('half heating and half cooling cancel cleanly to zero', () => {
    const heat = space.descriptor(P('heat'));
    const cooling = space.signed(heat, -1);
    assert.deepEqual(space.decode(lerp(heat, cooling, 0.5), LEX, 'emit'), []);
  });

  it('a field reads only its own kind: heat blended with gravity modulation is less heat in emit', () => {
    const w = weights(space.decode(mix(P('heat'), P('gravity'), 0.3), LEX, 'emit'));
    assert.deepEqual(Object.keys(w), ['heat']);
    assert.ok(Math.abs(w.heat! - 0.7) < 0.01, JSON.stringify(w));
  });
});

describe('blends between Flow-DAG spells stay alive and continuous', () => {
  it('heat burst -> liquid burst never drops below 90% of endpoint line', () => {
    const m = measure(pair('heat burst -> liquid burst').a, pair('heat burst -> liquid burst').b, 40);
    assert.equal(m.dead, 0);
    assert.ok(m.minLive > 0.9, `least alive ${m.minLive.toFixed(2)}`);
    assert.ok(m.ratio > 2.5, `refine ratio ${m.ratio.toFixed(2)}`);
  });

  it('firebolt -> phased stays >90% alive throughout (vs 20% under old fixed tree)', () => {
    const m = measure(pair('firebolt -> phased').a, pair('firebolt -> phased').b, 40);
    assert.equal(m.dead, 0);
    assert.ok(m.minLive > 0.9, `least alive ${m.minLive.toFixed(2)}`);
    assert.ok(m.ratio > 3, `refine ratio ${m.ratio.toFixed(2)}`);
  });

  it('midpoint of fire burst and water burst decodes to an emit of both', () => {
    const p = pair('heat burst -> liquid burst');
    const s = codec.decode(lerp(codec.encode(p.a, LEX), codec.encode(p.b, LEX), 0.5), LEX);
    const root = s.nodes[0]!;
    assert.ok(root.role === 'emit');
    assert.deepEqual(root.channels.map((c) => c.concept).sort(), [P('heat'), P('liquid')]);
  });

  it('role change heat burst -> heat bolt stays continuous and 0% dead (aligned Leaf 0!)', () => {
    const m = measure(pair('heat burst -> heat bolt').a, pair('heat burst -> heat bolt').b, 40);
    assert.equal(m.dead, 0, `dead ${(100 * m.dead).toFixed(0)} %`);
    assert.ok(m.minLive > 0.35, `least alive ${m.minLive.toFixed(2)}`);
    assert.ok(m.ratio > 3, `refine ratio ${m.ratio.toFixed(2)}`);
  });

  it('gate trigger sense -> periodic stays continuous', () => {
    const m = measure(pair('ward -> pulse').a, pair('ward -> pulse').b, 40);
    assert.ok(m.ratio > 3, `refine ratio ${m.ratio.toFixed(2)}`);
  });
});
