/**
 * Scopes (`ogmr-lexicon/0.7` / 0013): unified domain addressing & propagation shapes with
 * `refines` parameter inheritance and graceful fallback to supported ancestors.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ch, emit, leafSpell, magic } from '../src/format/build.ts';
import { pin } from '../src/format/compose.ts';
import { LexiconRegistry } from '../src/format/lexicon.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import type { EmitNode, Lexicon } from '../src/format/types.ts';
import { Performer } from '../src/performer/performer.ts';
import type { Delivery } from '../src/performer/port.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { ReferenceAdapter } from '../kits/reference.ts';
import { makeSpatialLocus, spatial, type SpatialLocus } from '../kits/spatial.ts';
import { physical } from '../lexicons/physical.ts';
import { KinematicAdapter } from '../worlds/kinematic/adapter.ts';
import { KinematicWorld } from '../worlds/kinematic/world.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const cast = { locus: makeSpatialLocus([0, 0, 0.3], [1, 0, 0], [0, 0, 1], 3), budget: 1000 };

describe('scopes are first-class lexicon concepts with refines inheritance', () => {
  it('declares bounded parameters, forbids flux cost, and enforces SCOPE_PARAMS=6 cap', () => {
    const lex = (sc: Record<string, unknown>): Lexicon => ({
      format: 'ogmr-lexicon/0.7', id: 'demo.scopes', version: '1', extends: ['ogmr.physical'], concepts: [sc as never],
    });
    const fresh = () => new LexiconRegistry().add(physical);
    assert.doesNotThrow(() => fresh().add(lex({ kind: 'scope', name: 'spiral', refines: { parent: P('sphere') }, params: { turns: { min: 0.5, max: 8, default: 2 } } })));
    assert.throws(() => fresh().add(lex({ kind: 'scope', name: 'spiral', cost: 1 })), /unknown field 'cost'/);
    assert.throws(() => fresh().add(lex({ kind: 'scope', name: 'spiral', params: { a: { min: 1, max: 0, default: 0 } } })), /min < max/);
    const seven = Object.fromEntries(['a', 'b', 'c', 'd', 'e', 'f', 'g'].map((k) => [k, { min: 0, max: 1, default: 0 }]));
    assert.throws(() => fresh().add(lex({ kind: 'scope', name: 'spiral', params: seven })), /exceed limit 6/);
    assert.equal(reg.flux(P('wall')), undefined);
  });

  it('projection keeps visible scopes with inherited params clamped/defaulted, and drops invalid ones', () => {
    const at = (scope: unknown) =>
      (projectMagic(magic('ogmr.physical', [leafSpell({ ...emit({ channels: [ch(P('heat'), 1)] }), scope } as EmitNode)]), reg).defs[0]!.nodes[0] as EmitNode).scope;
    assert.deepEqual(at({ concept: P('wall'), args: { radius: 4, thickness: 99, colour: 3 } }), {
      concept: P('wall'), args: { radius: 4, falloff: 1, thickness: 5 },
    });
    assert.deepEqual(at({ concept: P('line') }), { concept: P('line'), args: { radius: 1, falloff: 1, width: 0.5 } });
    assert.equal(at({ concept: P('heat') }), undefined);
    assert.equal(at({ concept: 'demo.voxel:volume' }), undefined);
    const bad = pin(magic('ogmr.physical', [leafSpell(emit({ scope: { concept: 'demo.nowhere:ring', args: {} }, channels: [ch(P('heat'), 1)] }))]), reg);
    assert.ok(validateMagic(bad, reg).some((e) => e.includes("scope 'demo.nowhere:ring' is not visible")));
  });
});

describe('a world lays out the scopes it declares; elsewhere refines falls back to parent scope', () => {
  const beam = (shaped: boolean) =>
    magic('ogmr.physical', [leafSpell(emit({ scope: shaped ? spatial.line(6, 0.4, 1) : spatial.sphere(6, 1), channels: [ch(P('kinetic'), 1)] }))]);

  it('the Performer adapts unsupported line scope down to sphere via refines, and reports it in the plan', () => {
    const scopes: Array<Delivery<SpatialLocus>['scope']> = [];
    const ad = new ReferenceAdapter();
    const caps = ad.capabilities();
    ad.capabilities = () => ({ ...caps, scopes: [P('sphere'), P('cone'), P('ballistic')] });
    const deliver = ad.deliver.bind(ad);
    ad.deliver = (d) => (scopes.push(d.scope), deliver(d));
    const run = new Performer<SpatialLocus>({ registry: reg, adapter: ad }).perform(beam(true), cast);
    assert.ok(scopes.length > 0 && scopes.every((s) => s?.concept === P('sphere') && s.args.radius === 6));
    assert.ok(run.plan.report().includes(`scope ${P('line')} -> refines [${P('sphere')}]`), run.plan.report().join('\n'));
    const w = new KinematicWorld();
    const k = new Performer<SpatialLocus>({ registry: reg, adapter: new KinematicAdapter(w) }).perform(beam(true), cast);
    assert.ok(k.plan.report().includes(`scope ${P('line')} -> native`), k.plan.report().join('\n'));
  });

  it('a line pushes only what lies on it; a sphere pushes everything within radius', () => {
    const pushed = (shaped: boolean): number[] => {
      const w = new KinematicWorld();
      const on = w.add([4, 0, 0.3]);
      const off = w.add([2, 3, 0.3]);
      const p = new Performer<SpatialLocus>({ registry: reg, adapter: new KinematicAdapter(w) });
      p.perform(beam(shaped), cast);
      p.tick(1 / 30);
      return [on, off].map((pt) => Math.hypot(...pt.vel));
    };
    const [onLine, offLine] = pushed(true);
    const [onSphere, offSphere] = pushed(false);
    assert.ok(onLine! > 0 && offLine === 0, `line: on ${onLine}, off ${offLine}`);
    assert.ok(onSphere! > 0 && offSphere! > 0, 'sphere reaches both');
  });
});
