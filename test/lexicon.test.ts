import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { LexiconRegistry, validateLexicon } from '../src/format/lexicon.ts';
import { adaptScope, resolveDelivery, resolveScope, resolveSensing } from '../src/format/resolve.ts';
import type { Lexicon } from '../src/format/types.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { occult } from '../lexicons/occult.ts';
import { physical } from '../lexicons/physical.ts';
import { social } from '../lexicons/social.ts';

const base = (concepts: unknown[], extra: Partial<Lexicon> = {}): Lexicon =>
  ({ format: 'ogmr-lexicon/0.7', id: 'test.x', version: '1', extends: ['ogmr.physical'], concepts, ...extra }) as Lexicon;
const sig = (name: string, extra: Record<string, unknown> = {}) => ({ kind: 'signal', name, cost: 1, ...extra });

describe('lexicon declaration rules (ogmr-lexicon/0.7 — 3 operational kinds)', () => {
  it('accepts physical, social, occult root lexicons, fixture lexicons, and all bridges', () => {
    const reg = makeRegistry();
    assert.ok(reg.has('ogmr.physical') && reg.has('demo.frostfire') && reg.has('demo.voxel'));
    assert.ok(reg.has('ogmr.social') && reg.has('ogmr.occult'));
    assert.equal(reg.bridges.length, 7, 'voxel<->physical, mixture->physical, occult<->social, occult<->physical');
  });

  it('rejects unknown/removed kinds, bad algebras, missing costs, and out-of-bounds neutrals (R1, R3, R5)', () => {
    const reg = new LexiconRegistry().add(physical);
    const errs = validateLexicon(
      base([
        { ...sig('a'), kind: 'spellword' },
        { kind: 'predicate', name: 'old', of: 'ogmr.physical:heat', threshold: 5, above: true },
        sig('c', { cost: 0 }),
        { kind: 'modulation', name: 'b', algebra: 'max', neutral: 0, bounds: [0, 1], cost: 1 },
        { kind: 'modulation', name: 'd', algebra: 'offset', neutral: 5, bounds: [0, 2], cost: 1 },
      ]),
      reg,
    );
    assert.ok(errs.some((e) => e.includes("unknown kind 'spellword'")));
    assert.ok(errs.some((e) => e.includes("unknown kind 'predicate'")));
    assert.ok(errs.some((e) => e.includes("test.x:c") && e.includes('cost')));
    assert.ok(errs.some((e) => e.includes("test.x:b") && e.includes('algebra')));
    assert.ok(errs.some((e) => e.includes("test.x:d") && e.includes('bounds')));
  });

  it('rejects flux-creating relations, cross-kind refinement, and cycles (R6)', () => {
    const reg = new LexiconRegistry().add(physical);
    const over = validateLexicon(base([sig('a', { degrade: [{ to: 'ogmr.physical:heat', weight: 0.7 }, { to: 'ogmr.physical:kinetic', weight: 0.6 }] })]), reg);
    assert.ok(over.some((e) => e.includes('weights sum to')));
    const cross = validateLexicon(base([sig('a', { refines: { parent: 'ogmr.physical:gravity' } })]), reg);
    assert.ok(cross.some((e) => e.includes('same kind')));
    const cyc = validateLexicon(base([sig('a', { refines: { parent: 'b' } }), sig('b', { degrade: [{ to: 'a', weight: 1 }] })]), reg);
    assert.ok(cyc.some((e) => e.includes('cycle')));
  });

  it('enforces scope refines inheritance, parameter collision, and SCOPE_PARAMS=6 cap (R7)', () => {
    const reg = new LexiconRegistry().add(physical);
    assert.deepEqual(reg.scopeParams('ogmr.physical:cone').map(([k]) => k), ['radius', 'falloff', 'coneCos']);
    assert.deepEqual(reg.scopeParams('ogmr.physical:line').map(([k]) => k), ['radius', 'falloff', 'width']);
    // Inheriting from ballistic (already 6 params) + adding 1 more exceeds SCOPE_PARAMS=6
    const tooMany = validateLexicon(
      base([{ kind: 'scope', name: 'big', refines: { parent: 'ogmr.physical:ballistic' }, params: { extra: { min: 0, max: 1, default: 0 } } }]),
      reg,
    );
    assert.ok(tooMany.some((e) => e.includes('exceed limit 6')));
    // Parameter collision with ancestor scope
    const collide = validateLexicon(
      base([{ kind: 'scope', name: 'dup', refines: { parent: 'ogmr.physical:sphere' }, params: { radius: { min: 1, max: 5, default: 2 } } }]),
      reg,
    );
    assert.ok(collide.some((e) => e.includes("parameter 'radius' already declared")));
  });

  it('inherits lexicon-level parameter ranges and per-signal senseRange', () => {
    const reg = makeRegistry();
    assert.equal(reg.rangesOf('ogmr.physical').duration.max, 60);
    assert.equal(reg.rangesOf('ogmr.social').duration.max, 120);
    assert.equal(reg.rangesOf('demo.frostfire').duration.max, 60, 'inherits from ogmr.physical');
    assert.equal(reg.thresholdRange('ogmr.physical', 'ogmr.physical:heat').default, 100);
    assert.equal(reg.thresholdRange('demo.frostfire', 'demo.frostfire:fear').max, 10);
    assert.equal(reg.thresholdRange('ogmr.social', 'ogmr.social:rumor').max, 100);
  });

  it('resolution reroutes flux only along declared relations, never into made-up behaviours', () => {
    const reg = makeRegistry();
    const g = 'ogmr.physical:gravity';
    assert.equal(resolveDelivery(reg, g, ['ogmr.physical:kinetic']).routes.length, 0);
    assert.equal(resolveDelivery(reg, 'demo.voxel:lift', ['ogmr.physical:kinetic']).routes.length, 0);
    assert.deepEqual(resolveDelivery(reg, g, [g, 'ogmr.physical:kinetic']).routes.map((r) => r.steps[0]), ['native']);
    assert.deepEqual(resolveDelivery(reg, 'demo.voxel:lift', [g]).routes.map((r) => [r.target, r.sign, r.steps.join('>')]), [[g, -1, 'bridge>native']]);
    const mod = { kind: 'modulation', name: 'm', algebra: 'offset', neutral: 0, bounds: [-1, 1], cost: 1, emulate: [] };
    assert.ok(validateLexicon(base([mod]), new LexiconRegistry().add(physical)).some((x) => x.includes("unknown field 'emulate'")));
  });

  it('pins lexicons by content hash; the hash changes when declarations or ranges change', () => {
    const r1 = new LexiconRegistry().add(physical);
    const r2 = new LexiconRegistry().add({ ...physical, concepts: physical.concepts.map((c) => (c.name === 'heat' ? { ...c, cost: 2e-3 } : c)) });
    const r3 = new LexiconRegistry().add({ ...social, ranges: { ...social.ranges, duration: { min: 0, max: 240, default: 0 } } });
    assert.match(r1.hash('ogmr.physical')!, /^[0-9a-f]{64}$/);
    assert.notEqual(r1.hash('ogmr.physical'), r2.hash('ogmr.physical'));
    assert.notEqual(new LexiconRegistry().add(social).hash('ogmr.social'), r3.hash('ogmr.social'));
    assert.equal(new LexiconRegistry().add(occult).hash('ogmr.occult'), new LexiconRegistry().add(occult).hash('ogmr.occult'));
  });
});

describe('resolution routes (delivery, sensing, and scopes)', () => {
  const reg = makeRegistry();
  const P = (n: string) => `ogmr.physical:${n}`;
  const F = (n: string) => `demo.frostfire:${n}`;

  it('native, descendant, refines (with sign), degrade, bridge, dissipate', () => {
    assert.deepEqual(resolveDelivery(reg, P('heat'), [P('heat')]).routes.map((r) => r.steps[0]), ['native']);
    const desc = resolveDelivery(reg, P('heat'), [F('burn')]);
    assert.equal(desc.routes[0]!.target, F('burn'));
    assert.equal(desc.routes[0]!.steps[0], 'descendant');
    const frost = resolveDelivery(reg, F('frost'), [P('heat')]);
    assert.deepEqual([frost.routes[0]!.target, frost.routes[0]!.sign, frost.routes[0]!.steps[0]], [P('heat'), -1, 'refines']);
    const vigor = resolveDelivery(reg, F('vigor'), [P('cohesion')]);
    assert.equal(vigor.efficiency, 0.8);
    const force = resolveDelivery(reg, 'demo.voxel:force', [P('kinetic')]);
    assert.deepEqual([force.routes[0]!.steps[0], force.efficiency], ['bridge', 0.95]);
    const breakage = resolveDelivery(reg, 'demo.voxel:breakage', [P('cohesion')]);
    assert.equal(breakage.routes[0]!.sign, -1);
    assert.equal(resolveDelivery(reg, F('fear'), [P('heat'), P('kinetic')]).routes.length, 0);
  });

  it('degrades matter signals (granular -> solid -> cohesion) when matter cannot be created', () => {
    const r = resolveDelivery(reg, P('granular'), [P('cohesion')]);
    assert.ok(Math.abs(r.efficiency - 0.4) < 1e-12);
  });

  it('prefers direct bridge over degrade-then-bridge, while keeping in-family degrade ahead of bridge', () => {
    // In social world: `ogmr.occult:corruption` has a direct bridge (`fear` 0.7 + `-trust` 0.2 = 0.9)
    // instead of degrading to `spirit` and bridging to `attention/influence` (0.36).
    const toSocial = resolveDelivery(reg, 'ogmr.occult:corruption', ['ogmr.social:fear', 'ogmr.social:trust', 'ogmr.social:attention', 'ogmr.social:influence']);
    assert.equal(toSocial.routes[0]!.steps[0], 'bridge');
    assert.ok(Math.abs(toSocial.efficiency - 0.9) < 1e-12, `eff ${toSocial.efficiency}`);
    assert.ok(toSocial.routes.some((r) => r.target === 'ogmr.social:fear' && Math.abs(r.weight - 0.7) < 1e-12));
    // In an occult world with only `spirit`: in-family degrade still wins over crossing a bridge.
    const inOccult = resolveDelivery(reg, 'ogmr.occult:corruption', ['ogmr.occult:spirit']);
    assert.deepEqual(inOccult.routes.map((r) => [r.target, r.steps.join('>')]), [['ogmr.occult:spirit', 'degrade>native']]);
  });

  it('forbids bridge-loop re-entry into an already-visited lexicon family (heat never loops to cohesion)', () => {
    // Even with physical<->occult<->social bridges registered, a physical world without `heat`
    // (like rapier3d or kinematic3d) must dissipate `heat`, never bounce through occult/social back to `cohesion`.
    const noHeat = resolveDelivery(reg, P('heat'), [P('kinetic'), P('cohesion'), P('gravity')]);
    assert.deepEqual(noHeat.routes, []);
    assert.equal(noHeat.efficiency, 0);
    // Multi-hop ACROSS distinct families (social -> occult -> physical -> voxel) still works!
    const threeHop = resolveDelivery(reg, 'ogmr.social:rumor', ['demo.voxel:thermal']);
    assert.ok(threeHop.routes.length > 0 && threeHop.routes[0]!.target === 'demo.voxel:thermal');
  });

  it('resolves scopes via refines fallback and cross-family bridges', () => {
    // World supports only `sphere`: `line` refines `sphere`, inheriting radius & falloff
    assert.equal(resolveScope(reg, P('line'), [P('sphere')])?.target, P('sphere'));
    const adapted = adaptScope(reg, { concept: P('line'), args: { radius: 8, falloff: 0.5, width: 1.2 } }, P('sphere'));
    assert.deepEqual(adapted, { concept: P('sphere'), args: { radius: 8, falloff: 0.5 } });
    // Cross-family scope bridging: `ogmr.occult:bloodline` -> `ogmr.social:hops`
    assert.equal(resolveScope(reg, 'ogmr.occult:bloodline', ['ogmr.social:hops', 'ogmr.social:direct'])?.target, 'ogmr.social:hops');
    // Multi-hop scope bridging: `ogmr.physical:sphere` -> `ogmr.occult:bloodline` -> `ogmr.social:hops`
    assert.equal(resolveScope(reg, P('sphere'), ['ogmr.social:hops', 'ogmr.social:direct'])?.target, 'ogmr.social:hops');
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
