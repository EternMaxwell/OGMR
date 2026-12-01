import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { LexiconRegistry, validateLexicon } from '../src/format/lexicon.ts';
import { resolveDelivery, resolveSensing } from '../src/format/resolve.ts';
import type { Lexicon } from '../src/format/types.ts';
import { physical } from '../lexicons/physical.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';

const base = (concepts: unknown[], extra: Partial<Lexicon> = {}): Lexicon =>
  ({ format: 'ogmr-lexicon/0.5', id: 'test.x', version: '1', extends: ['ogmr.physical'], concepts, ...extra }) as Lexicon;
const q = (name: string, extra: Record<string, unknown> = {}) => ({
  kind: 'quantity', name, dim: { A: 1 }, algebra: 'additive', signed: false, vector: false, support: 'any', cost: 1, ...extra,
});

describe('lexicon declaration rules', () => {
  it('accepts the root and the fixture lexicons', () => {
    const reg = makeRegistry();
    assert.ok(reg.has('ogmr.physical') && reg.has('demo.frostfire') && reg.has('demo.voxel'));
    assert.equal(reg.bridges.length, 3, 'voxel -> physical, its reverse, and mixture -> physical');
  });

  it('rejects new kinds, bad algebras, missing costs and bounds (R1, R3, R5)', () => {
    const reg = new LexiconRegistry().add(physical);
    const errs = validateLexicon(base([{ ...q('a'), kind: 'spellword' }, q('b', { algebra: 'max' }), q('c', { cost: 0 }), q('d', { algebra: 'saturating' })]), reg);
    assert.ok(errs.some((e) => e.includes("concept 'a'") && e.includes('never kinds')));
    assert.ok(errs.some((e) => e.includes("concept 'b'") && e.includes('algebra')));
    assert.ok(errs.some((e) => e.includes("concept 'c'") && e.includes('cost')));
    assert.ok(errs.some((e) => e.includes("concept 'd'") && e.includes('bounds')));
  });

  it('rejects energy-creating relations, cross-kind refinement and cycles (R6)', () => {
    const reg = new LexiconRegistry().add(physical);
    const over = validateLexicon(base([q('a', { degrade: [{ to: 'ogmr.physical:heat', weight: 0.7 }, { to: 'ogmr.physical:kinetic', weight: 0.6 }] })]), reg);
    assert.ok(over.some((e) => e.includes('never create energy')));
    const cross = validateLexicon(base([q('a', { refines: { parent: 'ogmr.physical:gravity' } })]), reg);
    assert.ok(cross.some((e) => e.includes('within kind')));
    const cyc = validateLexicon(base([q('a', { refines: { parent: 'b' } }), q('b', { degrade: [{ to: 'a', weight: 1 }] })]), reg);
    assert.ok(cyc.some((e) => e.includes('cycle')));
  });

  it('modifier emulation targets vector or signed quantities, in budget terms (R10)', () => {
    const reg = new LexiconRegistry().add(physical);
    const mod = (emulate: unknown) => ({ kind: 'modifier', name: 'm', algebra: 'offset', neutral: 0, bounds: [-1, 1], support: 'any', cost: 1, emulate });
    assert.deepEqual(validateLexicon(base([mod([{ to: 'ogmr.physical:kinetic', weight: 0.5, dir: [1, 0, 0, 0] }])]), reg), []);
    const unsignedScalar = validateLexicon(base([mod([{ to: 'ogmr.physical:radiance', weight: 0.5, dir: [1, 0, 0, 0] }])]), reg);
    assert.ok(unsignedScalar.some((e) => e.includes('vector or signed quantity')), unsignedScalar.join('\n'));
    const over = validateLexicon(base([mod([{ to: 'ogmr.physical:kinetic', weight: 0.6, dir: [1, 0, 0, 0] }, { to: 'ogmr.physical:heat', weight: 0.6, dir: [0, 0, 0, 0] }])]), reg);
    assert.ok(over.some((e) => e.includes('never create energy')));
    const badDir = validateLexicon(base([mod([{ to: 'ogmr.physical:kinetic', weight: 0.5, dir: [1, 0, 0] }])]), reg);
    assert.ok(badDir.some((e) => e.includes('[radial, forward, vortex, down]')));
  });

  it('emulation is the last resort before dissipation, and never used for codec anchors', () => {
    const reg = makeRegistry();
    const g = 'ogmr.physical:gravity';
    assert.equal(resolveDelivery(reg, g, ['ogmr.physical:kinetic']).routes.length, 0, 'not without opting in');
    const em = resolveDelivery(reg, g, ['ogmr.physical:kinetic'], { emulate: { gravity: [0, 0, -9.81] } });
    assert.deepEqual(em.routes.map((r) => [r.target, r.weight, r.steps.join('>')]), [['ogmr.physical:kinetic', 0.1, 'emulate>native']]);
    // demo.voxel:lift bridges to gravity with sign -1, so it emulates through gravity's declaration.
    const lift = resolveDelivery(reg, 'demo.voxel:lift', ['ogmr.physical:kinetic'], { emulate: { gravity: [0, 0, -9.81] } });
    assert.deepEqual(lift.routes.map((r) => [r.target, r.weight, r.sign, r.steps.join('>')]), [['ogmr.physical:kinetic', 0.1, -1, 'emulate>bridge>native']]);
    // With no gravity, a push "along gravity" has no direction in the world: nothing to emulate with.
    assert.equal(resolveDelivery(reg, g, ['ogmr.physical:kinetic'], { emulate: { gravity: [0, 0, 0] } }).routes.length, 0);
    // Grounded natively, the modifier is used as is.
    assert.deepEqual(resolveDelivery(reg, g, [g, 'ogmr.physical:kinetic'], { emulate: { gravity: [0, 0, -9.81] } }).routes.map((r) => r.steps[0]), ['native']);
  });

  it('pins lexicons by content hash; the hash changes when declarations change', () => {
    const r1 = new LexiconRegistry().add(physical);
    const r2 = new LexiconRegistry().add({ ...physical, concepts: physical.concepts.map((c) => (c.name === 'heat' ? { ...c, cost: 2e-3 } : c)) });
    assert.match(r1.hash('ogmr.physical')!, /^[0-9a-f]{64}$/);
    assert.notEqual(r1.hash('ogmr.physical'), r2.hash('ogmr.physical'));
    assert.equal(new LexiconRegistry().add(physical).hash('ogmr.physical'), r1.hash('ogmr.physical'));
  });
});

describe('resolution routes (deterministic, budget-domain)', () => {
  const reg = makeRegistry();
  const P = (n: string) => `ogmr.physical:${n}`;
  const F = (n: string) => `demo.frostfire:${n}`;

  it('native, descendant, refines (with sign), degrade, bridge, dissipate', () => {
    assert.deepEqual(resolveDelivery(reg, P('heat'), [P('heat')]).routes.map((r) => r.steps[0]), ['native']);
    // A world that grounds only frostfire:burn receives root heat through the descendant.
    const desc = resolveDelivery(reg, P('heat'), [F('burn')]);
    assert.equal(desc.routes[0]!.target, F('burn'));
    assert.equal(desc.routes[0]!.steps[0], 'descendant');
    // frost refines heat with sign -1: a heat-only world receives it as cooling.
    const frost = resolveDelivery(reg, F('frost'), [P('heat')]);
    assert.deepEqual([frost.routes[0]!.target, frost.routes[0]!.sign, frost.routes[0]!.steps[0]], [P('heat'), -1, 'refines']);
    // vigor degrades into cohesion at 0.8 efficiency.
    const vigor = resolveDelivery(reg, F('vigor'), [P('cohesion')]);
    assert.equal(vigor.efficiency, 0.8);
    // voxel concepts reach the physical world only through the bridge, with the declared loss.
    const force = resolveDelivery(reg, 'demo.voxel:force', [P('kinetic')]);
    assert.deepEqual([force.routes[0]!.steps[0], force.efficiency], ['bridge', 0.95]);
    const breakage = resolveDelivery(reg, 'demo.voxel:breakage', [P('cohesion')]);
    assert.equal(breakage.routes[0]!.sign, -1);
    // fear has no relations: it dissipates in a physics world.
    assert.equal(resolveDelivery(reg, F('fear'), [P('heat'), P('kinetic')]).routes.length, 0);
  });

  it('degrades substances to quantities when matter cannot be created', () => {
    const r = resolveDelivery(reg, P('granular'), [P('cohesion')]);
    assert.ok(Math.abs(r.efficiency - 0.4) < 1e-12, `granular -> solid (0.8) -> cohesion (0.5): ${r.efficiency}`);
  });

  it('senses through refinement with cost conversion', () => {
    const s = resolveSensing(reg, F('frost'), [P('heat')]);
    assert.ok(s);
    assert.equal(s.terms.length, 1);
    assert.equal(s.terms[0]!.target, P('heat'));
    assert.ok(Math.abs(s.terms[0]!.factor - (-1 * 1e-3) / 0.1) < 1e-12);
    assert.equal(resolveSensing(reg, F('fear'), [P('heat')]), null);
  });
});
