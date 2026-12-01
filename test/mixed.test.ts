/**
 * Mixed-family magic (ogmr/0.6): each spell may name its own lexicon, so spells written against
 * unrelated lexicon families compose into one magic. Concepts are read per spell; probes (sense,
 * seek) cross bridges like deliveries do.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { carrier, ch, emit, react, relay, spell } from '../src/format/build.ts';
import { canonicalizeMagic, magicHash } from '../src/format/canonical.ts';
import { attach, pin, single, superpose, wire } from '../src/format/compose.ts';
import { projectMagic, spellLexicon, validateMagic } from '../src/format/magic.ts';
import { resolveSensing } from '../src/format/resolve.ts';
import { FORMAT } from '../src/format/spec.ts';
import type { Magic } from '../src/format/types.ts';
import { composedMagic } from '../examples/composed.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { allScenes, kinematicScene, rapierScene, rigidScene, rpgScene, sandScene, voxelScene, type Scene } from '../worlds/scenes.ts';
import { Performer } from '../src/performer/performer.ts';
import { runSafely } from './helpers.ts';

const reg = makeRegistry();
const P = (n: string): string => `ogmr.physical:${n}`;
const F = (n: string): string => `demo.frostfire:${n}`;
const V = (n: string): string => `demo.voxel:${n}`;

const heatBurst = spell(emit({ radius: 2, channels: [ch(P('heat'), 1)] }));
const breakBurst = spell(emit({ radius: 2, channels: [ch(V('breakage'), 1)] }));

describe('projection and validity read concepts per spell', () => {
  it("a spell sees its own lexicon's concepts, and only those", () => {
    const m = projectMagic({ format: FORMAT, lexicon: 'ogmr.physical', entry: [0.5, 0.5], links: [], spells: [heatBurst, { ...breakBurst, lexicon: 'demo.voxel' }] }, reg);
    assert.equal(m.spells[1]!.lexicon, 'demo.voxel');
    assert.deepEqual(m.spells[1]!.root?.role === 'emit' && m.spells[1]!.root.channels.map((c) => c.concept), [V('breakage')]);
    // Without the name, the voxel concept is not visible from the magic's lexicon and is dropped.
    const plain = projectMagic({ format: FORMAT, lexicon: 'ogmr.physical', entry: [1], links: [], spells: [breakBurst] }, reg);
    assert.deepEqual(plain.spells[0]!.root?.role === 'emit' && plain.spells[0]!.root.channels, []);
    // And a physical concept is not visible from a voxel spell.
    const wrong = projectMagic({ format: FORMAT, lexicon: 'ogmr.physical', entry: [1], links: [], spells: [{ ...heatBurst, lexicon: 'demo.voxel' }] }, reg);
    assert.deepEqual(wrong.spells[0]!.root?.role === 'emit' && wrong.spells[0]!.root.channels, []);
  });

  it("a spell names its lexicon only where it differs from the magic's; a non-string name is ignored", () => {
    const m = projectMagic({ format: FORMAT, lexicon: 'ogmr.physical', entry: [1, 0], links: [], spells: [{ ...heatBurst, lexicon: 'ogmr.physical' }, { ...heatBurst, lexicon: 7 }] }, reg);
    assert.ok(m.spells.every((s) => !('lexicon' in s)));
    assert.equal(spellLexicon(m, 0), 'ogmr.physical');
  });

  it('a descendant lexicon is a different lexicon too: a frostfire spell may call its macros inside a physical magic', () => {
    const bolt = { join: 'each', window: 1, lexicon: 'demo.frostfire', root: { role: 'macro', macro: F('bolt'), args: { element: F('frost') } } };
    const m = pin({ format: FORMAT, lexicon: 'ogmr.physical', entry: [0.5, 0.5], links: [], spells: [heatBurst, bolt] }, reg);
    const p = projectMagic(m, reg);
    assert.equal(p.spells[1]!.root?.role, 'carrier', 'the macro expanded from the spell\'s own lexicon');
    assert.deepEqual(validateMagic(m, reg), []);
    assert.equal(projectMagic({ ...m, spells: [heatBurst, { ...bolt, lexicon: undefined }] }, reg).spells[1]!.root, null, 'not callable from the magic\'s lexicon');
  });

  it('strict validity: an unregistered spell lexicon and a concept invisible from the spell are reported', () => {
    const ok = canonicalizeMagic(superpose(single('ogmr.physical', heatBurst), single('demo.voxel', breakBurst), 0.5, reg), reg);
    assert.deepEqual(validateMagic(ok, reg), []);
    const bad = { ...ok, spells: [{ ...ok.spells[0]!, lexicon: 'nope' }, ok.spells[1]!] };
    assert.ok(validateMagic(bad, reg).some((e) => e.includes("spells[0]: lexicon 'nope' is not registered")));
    const invisible = { format: FORMAT, lexicon: 'ogmr.physical', entry: [1], links: [], spells: [{ ...heatBurst, lexicon: 'demo.voxel' }] };
    assert.ok(validateMagic(invisible, reg).some((e) => e.includes(`concept '${P('heat')}' is not visible from 'demo.voxel'`)));
  });
});

describe('composition and the canonical form across families', () => {
  const a = single('ogmr.physical', heatBurst);
  const b = single('demo.voxel', breakBurst);

  it('superpose and attach keep each spell in its own lexicon', () => {
    const s = superpose(a, b, 0.4, reg);
    assert.deepEqual([spellLexicon(s, 0), spellLexicon(s, 1)], ['ogmr.physical', 'demo.voxel']);
    const hop = spell(carrier({ speed: 8, duration: 0.3, children: [relay([], { when: 'end', port: 0 })] }));
    const t = attach(single('demo.voxel', hop), { spell: 0, port: 0 }, a, reg);
    assert.deepEqual([spellLexicon(t, 0), spellLexicon(t, 1)], ['demo.voxel', 'ogmr.physical']);
  });

  it("superpose commutes across families: the canonical magic's lexicon is the least of its spells'", () => {
    const ab = canonicalizeMagic(superpose(a, b, 0.3, reg), reg);
    const ba = canonicalizeMagic(superpose(b, a, 0.7, reg), reg);
    assert.equal(magicHash(ab), magicHash(ba));
    assert.equal(ab.lexicon, 'demo.voxel', "'demo.voxel' < 'ogmr.physical'");
    assert.deepEqual(ab.spells.map((s) => s.lexicon).sort(), ['ogmr.physical', undefined], 'only the physical spell names its lexicon');
    assert.deepEqual(canonicalizeMagic(ab, reg), ab, 'idempotent');
  });

  it('the same content in two lexicons is two different spells', () => {
    // Identical trees, different lexicons: the canonical form must keep them apart, not merge or
    // confuse them, and the hash must change when a spell moves to another lexicon.
    const hop = spell(carrier({ speed: 8, duration: 0.3, children: [relay([], { when: 'end', port: 0 })] }));
    const two = superpose(single('ogmr.physical', hop), single('demo.voxel', hop), 0.5, reg);
    const one = superpose(single('ogmr.physical', hop), single('ogmr.physical', hop), 0.5, reg);
    const fed = (m: Magic): Magic => wire(wire(superpose(m, single('ogmr.physical', heatBurst), 1, reg), { spell: 0, port: 0 }, 2, reg), { spell: 1, port: 0 }, 2, reg, 0.5);
    assert.notEqual(magicHash(canonicalizeMagic(fed(two), reg)), magicHash(canonicalizeMagic(fed(one), reg)));
    const c = canonicalizeMagic(fed(two), reg);
    assert.equal(new Set(c.spells.map((_, i) => spellLexicon(c, i))).size, 2);
  });

  it('with one lexicon throughout nothing changes: no spell names a lexicon', () => {
    const m = canonicalizeMagic(composedMagic('cascade', reg), reg);
    assert.ok(m.spells.every((s) => s.lexicon === undefined));
    assert.equal(m.lexicon, 'ogmr.physical');
  });
});

describe('probes cross bridges', () => {
  it('sensing: a voxel concept reads a physical sensor, and the reverse; a frostfire concept reaches voxel through its parent', () => {
    const t = (target: string, factor: number) => ({ terms: [{ target, factor }] });
    assert.deepEqual(resolveSensing(reg, V('thermal'), [P('heat')]), t(P('heat'), 1));
    assert.deepEqual(resolveSensing(reg, P('heat'), [V('thermal')]), t(V('thermal'), 1));
    // breakage -> cohesion with sign -1; costs equal (2e-3)
    assert.deepEqual(resolveSensing(reg, V('breakage'), [P('cohesion')]), t(P('cohesion'), -1));
    const frost = resolveSensing(reg, F('frost'), [V('thermal')]);
    assert.ok(frost && frost.terms.length === 1 && frost.terms[0]!.target === V('thermal') && frost.terms[0]!.factor < 0, `frost is negative heat: ${JSON.stringify(frost)}`);
    assert.equal(resolveSensing(reg, V('thermal'), [P('kinetic')]), null, 'no bridge, no reading');
  });

  it('a split bridge reads as the weighted mean of every part the world can sense', () => {
    const M = (n: string): string => `demo.mixture:${n}`;
    const near = (a: number, b: number): boolean => Math.abs(a - b) < 1e-12;
    // blast = 0.6 heat + 0.4 kinetic, equal costs: both sensed -> both read, by weight
    const both = resolveSensing(reg, M('blast'), [P('heat'), P('kinetic')])!;
    assert.deepEqual(both.terms.map((x) => x.target), [P('heat'), P('kinetic')], 'the heaviest part comes first (the seek target)');
    assert.ok(near(both.terms[0]!.factor, 0.6) && near(both.terms[1]!.factor, 0.4), JSON.stringify(both));
    // only one part sensed -> the weights renormalise and it reads as itself
    assert.deepEqual(resolveSensing(reg, M('blast'), [P('kinetic')]), { terms: [{ target: P('kinetic'), factor: 1 }] });
    // scald = -0.5 cohesion (cost 2e-3) + 0.5 heat: cost conversion and sign apply per part
    const scald = resolveSensing(reg, M('scald'), [P('heat'), P('cohesion')])!;
    const f = Object.fromEntries(scald.terms.map((x) => [x.target, x.factor]));
    assert.ok(near(f[P('cohesion')]!, -0.5 * 2) && near(f[P('heat')]!, 0.5), JSON.stringify(scald));
    assert.equal(scald.terms[0]!.target, P('cohesion'), 'ties keep declaration order');
    assert.equal(resolveSensing(reg, M('blast'), [P('cohesion')]), null);
  });

  it('a ward reads a split bridge across all its parts', () => {
    const M = (n: string): string => `demo.mixture:${n}`;
    // The sand world senses heat and kinetic, so a ward sensing blast asks the world for both.
    const s = sandScene();
    const asked = new Set<string>();
    const sense = s.adapter.sense.bind(s.adapter);
    s.adapter.sense = (q) => (asked.add(q.concept), sense(q));
    const ward = single('demo.mixture', spell(react({ trigger: 'sense', sensor: M('blast'), threshold: 0.01, duration: 1, radius: 3, children: [emit({ radius: 1, channels: [ch(M('blast'), 1)] })] })), reg);
    const r = runSafely(s, reg, superpose(single('ogmr.physical', spell(emit({ duration: 1, radius: 3, channels: [ch(P('heat'), 1)] }))), ward, 0.5, reg), 3);
    assert.equal(r.error, null);
    assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0);
    assert.deepEqual([...asked].sort(), [P('heat'), P('kinetic')]);
    assert.ok(r.run.plan.report().includes(`sense ${M('blast')} -> ${P('heat')} ×0.6 + ${P('kinetic')} ×0.4`), r.run.plan.report().join('\n'));
    assert.ok(r.events.some((e) => e.type === 'fire'), 'the heat alone clears a low threshold');
    s.dispose?.();
  });

  it('a ward from the other family fires exactly as one from the world\'s own family', () => {
    // A heat burst with a ward riding on it. The control ward is physical and senses heat; the test
    // ward is voxel and senses thermal, which only the bridge connects to heat (and, in the voxel
    // world, the reverse). Both strike with damage (breakage is bridged to negative cohesion).
    // Wherever the control fires, the bridged ward fires the same.
    const ward = (lex: string, sensor: string, hit: string, sign = 1) =>
      single(lex, spell(react({ trigger: 'sense', sensor, threshold: 0.01, duration: 1.5, cooldown: 0.3, perFire: 0.3, radius: 3, children: [emit({ radius: 1, channels: [ch(hit, 1, sign)] })] })));
    const burn = single('ogmr.physical', spell(emit({ duration: 1.5, radius: 3, channels: [ch(P('heat'), 1)] })));
    const control = superpose(burn, ward('ogmr.physical', P('heat'), P('cohesion'), -1), 0.5, reg);
    const bridged = superpose(burn, ward('demo.voxel', V('thermal'), V('breakage')), 0.5, reg);
    const fires = (m: Magic, make: () => Scene): number => {
      const s = make();
      const r = runSafely(s, reg, m, 4);
      s.dispose?.();
      assert.equal(r.error, null, s.name);
      assert.ok(r.run.done && r.run.maxImbalance < 1e-9, s.name);
      return r.events.filter((e) => e.type === 'fire').length;
    };
    let firing = 0;
    for (const make of [rpgScene, rigidScene, sandScene, kinematicScene, rapierScene, voxelScene]) {
      const n = fires(control, make);
      assert.equal(fires(bridged, make), n, `${make.name}: same fires as the control`);
      if (n > 0) firing++;
    }
    assert.ok(firing >= 2, 'the comparison means something in at least two worlds');
  });
});

describe('the two-families example runs everywhere', () => {
  it('each world grounds one family natively and gets the other through a bridge', () => {
    const m = composedMagic('two-families', reg);
    assert.deepEqual(validateMagic(m, reg), []);
    for (const s of allScenes()) {
      const r = runSafely(s, reg, m, 6);
      assert.equal(r.error, null, s.name);
      assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, s.name);
      const plan = Object.fromEntries(r.run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e.mode]));
      if (s.name === 'voxel3d') {
        assert.equal(plan[V('breakage')], 'native', s.name);
        assert.equal(plan[P('heat')], 'bridge', s.name);
      } else if (plan[V('breakage')] !== 'dissipate') assert.equal(plan[V('breakage')], 'bridge', s.name);
      assert.ok(r.run.ledger.totalDelivered > 0, `${s.name}: delivered`);
      s.dispose?.();
    }
  });
});

describe('pins are strict: exactly the lexicons a magic depends on', () => {
  const mixed = superpose(single('ogmr.physical', heatBurst), single('demo.voxel', breakBurst), 0.5, reg);

  it('a mixed magic pins every family it uses; a frostfire spell pins its ancestor too', () => {
    assert.deepEqual(Object.keys(mixed.pins ?? {}), ['demo.voxel', 'ogmr.physical']);
    const frost = pin<Magic>({ format: FORMAT, lexicon: 'demo.frostfire', entry: [1], links: [], spells: [heatBurst] }, reg);
    assert.deepEqual(Object.keys(frost.pins ?? {}), ['demo.frostfire', 'ogmr.physical']);
  });

  it('strict validity reports a missing pin, a pin nothing uses, and a stale pin', () => {
    const { pins: _, ...unpinned } = mixed;
    assert.ok(validateMagic(unpinned, reg).includes("lexicon 'demo.voxel' is used but not pinned"));
    const extra = { ...mixed, pins: { ...mixed.pins, 'demo.frostfire': reg.hash('demo.frostfire')! } };
    assert.ok(validateMagic(extra, reg).includes("pin for lexicon 'demo.frostfire', which the magic does not use"));
    const stale = { ...mixed, pins: { ...mixed.pins, 'demo.voxel': '0'.repeat(64) } };
    assert.ok(validateMagic(stale, reg).includes("pin mismatch for lexicon 'demo.voxel'"));
  });

  it('the canonical form fills missing pins and keeps given ones, so the Performer still refuses a stale pin', () => {
    const { pins: _, ...unpinned } = mixed;
    const c = canonicalizeMagic(unpinned, reg);
    assert.deepEqual(c.pins, mixed.pins);
    assert.deepEqual(validateMagic(c, reg), []);
    const stale = canonicalizeMagic({ ...mixed, pins: { ...mixed.pins, 'demo.voxel': '0'.repeat(64) } }, reg);
    assert.equal(stale.pins?.['demo.voxel'], '0'.repeat(64));
    const s = allScenes()[0]!;
    const performer = new Performer({ registry: reg, adapter: s.adapter });
    assert.throws(() => performer.perform(stale, s.cast(300)), /pin mismatch/);
    assert.doesNotThrow(() => performer.perform(unpinned, s.cast(300)), 'an unpinned magic is performed, pinned to the current versions');
  });
});
