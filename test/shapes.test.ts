/**
 * Region shapes (ogmr/0.7): a shape is a concept a lexicon declares and a world lays out. The format
 * only lets a region name one; the Performer passes it to worlds that declare it and never interprets
 * it; anywhere else the region's sphere/cone stands in.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ch, emit, magic, spell } from '../src/format/build.ts';
import { pin } from '../src/format/compose.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import { LexiconRegistry } from '../src/format/lexicon.ts';
import type { EmitNode, Lexicon } from '../src/format/types.ts';
import { Performer } from '../src/performer/performer.ts';
import type { Delivery } from '../src/performer/port.ts';
import { ReferenceAdapter } from '../src/performer/reference.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { physical } from '../lexicons/physical.ts';
import { KinematicAdapter } from '../worlds/kinematic/adapter.ts';
import { KinematicWorld } from '../worlds/kinematic/world.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const cast = { origin: [0, 0, 0.3] as [number, number, number], forward: [1, 0, 0] as [number, number, number], normal: [0, 0, 1] as [number, number, number], budget: 1000 };

describe('shapes are concepts a lexicon declares', () => {
  it('a lexicon declares a shape with bounded parameters, and nothing more', () => {
    const lex = (shape: Record<string, unknown>): Lexicon => ({ format: 'ogmr-lexicon/0.6', id: 'demo.shapes', version: '1', extends: ['ogmr.physical'], concepts: [shape as never] });
    const fresh = () => new LexiconRegistry().add(physical);
    assert.doesNotThrow(() => fresh().add(lex({ kind: 'shape', name: 'spiral', params: { turns: { min: 0.5, max: 8, default: 2 } } })));
    assert.throws(() => fresh().add(lex({ kind: 'shape', name: 'spiral', cost: 1 })), /unknown field 'cost'/, 'a shape carries no energy');
    assert.throws(() => fresh().add(lex({ kind: 'shape', name: 'spiral', params: { a: { min: 1, max: 0, default: 0 } } })), /min < max/);
    const four = Object.fromEntries(['a', 'b', 'c', 'd'].map((k) => [k, { min: 0, max: 1, default: 0 }]));
    assert.throws(() => fresh().add(lex({ kind: 'shape', name: 'spiral', params: four })), /at most 3 parameters/);
    assert.equal(reg.energetic(P('wall')), undefined, 'not energetic');
  });

  it('projection keeps a visible shape with every parameter in range, and drops anything else', () => {
    const at = (shape: unknown) => (projectMagic(magic('ogmr.physical', [spell({ ...emit({ channels: [ch(P('heat'), 1)] }), shape } as EmitNode)]), reg).spells[0]!.root as EmitNode).shape;
    assert.deepEqual(at({ concept: P('wall'), args: { thickness: 99, colour: 3 } }), { concept: P('wall'), args: { thickness: 5 } });
    assert.deepEqual(at({ concept: P('line') }), { concept: P('line'), args: { width: 0.5 } });
    assert.equal(at({ concept: P('heat') }), undefined, 'not a shape');
    assert.equal(at({ concept: 'demo.voxel:wall' }), undefined, 'not visible');
    const bad = pin(magic('ogmr.physical', [spell(emit({ shape: { concept: 'demo.nowhere:ring', args: {} }, channels: [ch(P('heat'), 1)] }))]), reg);
    assert.ok(validateMagic(bad, reg).some((e) => e.includes("shape 'demo.nowhere:ring' is not visible")));
  });
});

describe('a world lays out the shapes it declares; elsewhere the sphere/cone stands in', () => {
  const line = (shaped: boolean) => magic('ogmr.physical', [spell(emit({ radius: 6, ...(shaped ? { shape: { concept: P('line'), args: { width: 0.4 } } } : {}), channels: [ch(P('kinetic'), 1)] }))]);

  it('the Performer passes a shape only to a world that declares it, and reports it in the plan', () => {
    const regions: Delivery['region'][] = [];
    const ad = new ReferenceAdapter();
    const deliver = ad.deliver.bind(ad);
    ad.deliver = (d) => (regions.push(d.region), deliver(d));
    const run = new Performer({ registry: reg, adapter: ad }).perform(line(true), cast);
    assert.ok(regions.length > 0 && regions.every((r) => r.shape === undefined), 'the reference world declares no shapes');
    assert.ok(run.plan.report().includes(`shape ${P('line')} -> sphere`));
    const w = new KinematicWorld();
    const k = new Performer({ registry: reg, adapter: new KinematicAdapter(w) }).perform(line(true), cast);
    assert.ok(k.plan.report().includes(`shape ${P('line')} -> native`));
  });

  it('a line pushes only what lies on it; the sphere pushes everything within its radius', () => {
    const pushed = (shaped: boolean): number[] => {
      const w = new KinematicWorld();
      const on = w.add([4, 0, 0.3]);
      const off = w.add([2, 3, 0.3]);
      const p = new Performer({ registry: reg, adapter: new KinematicAdapter(w) });
      p.perform(line(shaped), cast);
      p.tick(1 / 30);
      return [on, off].map((pt) => Math.hypot(...pt.vel));
    };
    const [onLine, offLine] = pushed(true);
    const [onSphere, offSphere] = pushed(false);
    assert.ok(onLine! > 0 && offLine === 0, `the line: on ${onLine}, off ${offLine}`);
    assert.ok(onSphere! > 0 && offSphere! > 0, 'the sphere reaches both');
  });
});
