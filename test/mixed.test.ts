/**
 * Mixed-family magic (`ogmr/0.8`): each `SpellDef` may name its own lexicon, so spells written
 * against unrelated lexicon families compose into one Magic. Probes (`sense`, `scope`) cross
 * bridges just like deliveries do.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ch, edge, emit, gate, inst, leafSpell, port, propagate, scope, spell } from '../src/format/build.ts';
import { canonicalizeMagic, magicHash } from '../src/format/canonical.ts';
import { attach, pin, single, superpose, wire } from '../src/format/compose.ts';
import { defLexicon, projectMagic, validateMagic } from '../src/format/magic.ts';
import { resolveSensing } from '../src/format/resolve.ts';
import { FORMAT } from '../src/format/spec.ts';
import type { Magic } from '../src/format/types.ts';
import { Performer } from '../src/performer/performer.ts';
import { composedMagic } from '../examples/composed.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { spatial } from '../kits/spatial.ts';
import { allScenes, kinematicScene, rapierScene, rigidScene, rpgScene, sandScene, voxelScene, type Scene } from '../worlds/scenes.ts';
import { runSafely } from './helpers.ts';

const reg = makeRegistry();
const P = (n: string): string => `ogmr.physical:${n}`;
const F = (n: string): string => `demo.frostfire:${n}`;
const V = (n: string): string => `demo.voxel:${n}`;

const heatBurst = leafSpell(emit({ scope: spatial.sphere(2, 1), channels: [ch(P('heat'), 1)] }));
const breakBurst = leafSpell(emit({ scope: scope(V('volume'), { radius: 2, falloff: 1 }), channels: [ch(V('breakage'), 1)] }));

describe('projection and validity read concepts per SpellDef', () => {
  it("each SpellDef sees its own lexicon's concepts, and only those", () => {
    const m = projectMagic(
      { format: FORMAT, lexicon: 'ogmr.physical', defs: [heatBurst, { ...breakBurst, lexicon: 'demo.voxel' }], instances: [inst(0), inst(1)], entry: [0.5, 0.5], links: [] },
      reg,
    );
    assert.equal(m.defs[1]!.lexicon, 'demo.voxel');
    const n1 = m.defs[1]!.nodes[0]!;
    assert.deepEqual(n1.role === 'emit' && n1.channels.map((c) => c.concept), [V('breakage')]);
    const plain = projectMagic({ format: FORMAT, lexicon: 'ogmr.physical', defs: [breakBurst], instances: [inst(0)], entry: [1], links: [] }, reg);
    assert.deepEqual(plain.defs[0]!.nodes[0]!.role === 'emit' && plain.defs[0]!.nodes[0]!.channels, []);
    const wrong = projectMagic(
      { format: FORMAT, lexicon: 'ogmr.physical', defs: [{ ...heatBurst, lexicon: 'demo.voxel' }], instances: [inst(0)], entry: [1], links: [] },
      reg,
    );
    assert.deepEqual(wrong.defs[0]!.nodes[0]!.role === 'emit' && wrong.defs[0]!.nodes[0]!.channels, []);
  });

  it("a def names its lexicon only where it differs from the magic's; non-string names are ignored", () => {
    const m = projectMagic(
      { format: FORMAT, lexicon: 'ogmr.physical', defs: [{ ...heatBurst, lexicon: 'ogmr.physical' }, { ...heatBurst, lexicon: 7 }], instances: [inst(0), inst(1)], entry: [1, 0], links: [] },
      reg,
    );
    assert.ok(m.defs.every((d) => !('lexicon' in d)));
    assert.equal(defLexicon(m, 0), 'ogmr.physical');
  });

  it('a descendant lexicon def may call its macros inside a physical magic', () => {
    const boltDef = { lexicon: 'demo.frostfire', nodes: [{ role: 'macro', macro: F('bolt'), args: { element: F('frost') } }], entry: [1], edges: [] };
    const m = pin({ format: FORMAT, lexicon: 'ogmr.physical', defs: [heatBurst, boltDef], instances: [inst(0), inst(1)], entry: [0.5, 0.5], links: [] }, reg);
    const p = projectMagic(m, reg);
    assert.equal(p.defs[1]!.nodes[0]?.role, 'propagate');
    assert.deepEqual(validateMagic(m, reg), []);
    assert.equal(
      projectMagic({ ...m, defs: [heatBurst, { ...boltDef, lexicon: undefined }] }, reg).defs[1]!.nodes.length,
      0,
      'not callable from root lexicon',
    );
  });

  it('strict validity reports unregistered def lexicon and concepts invisible from the def', () => {
    const ok = canonicalizeMagic(superpose(single('ogmr.physical', heatBurst, reg), single('demo.voxel', breakBurst, reg), 0.5, reg), reg);
    assert.deepEqual(validateMagic(ok, reg), []);
    const bad = { ...ok, defs: [{ ...ok.defs[0]!, lexicon: 'nope' }, ok.defs[1]!] };
    assert.ok(validateMagic(bad, reg).some((e) => e.includes("defs[0]: lexicon 'nope' is not registered")));
    const invisible = { format: FORMAT, lexicon: 'ogmr.physical', defs: [{ ...heatBurst, lexicon: 'demo.voxel' }], instances: [inst(0)], entry: [1], links: [] };
    assert.ok(validateMagic(invisible, reg).some((e) => e.includes(`concept '${P('heat')}' is not visible from 'demo.voxel'`)));
  });
});

describe('composition and canonical form across families', () => {
  const a = single('ogmr.physical', heatBurst, reg);
  const b = single('demo.voxel', breakBurst, reg);

  it('superpose and attach keep each def in its own lexicon', () => {
    const s = superpose(a, b, 0.4, reg);
    assert.deepEqual([defLexicon(s, s.instances[0]!.spell), defLexicon(s, s.instances[1]!.spell)], ['ogmr.physical', 'demo.voxel']);
    const hop = spell([propagate({ duration: 0.3, scope: scope(V('throw'), { speed: 8 }) }), port(0)], [edge(0, 'end', 1, 1)]);
    const t = attach(single('demo.voxel', hop, reg), { instance: 0, port: 0 }, a, reg);
    assert.deepEqual([defLexicon(t, t.instances[0]!.spell), defLexicon(t, t.instances[1]!.spell)], ['demo.voxel', 'ogmr.physical']);
  });

  it("superpose commutes across families: the canonical magic's lexicon is the least of its defs'", () => {
    const ab = canonicalizeMagic(superpose(a, b, 0.3, reg), reg);
    const ba = canonicalizeMagic(superpose(b, a, 0.7, reg), reg);
    assert.equal(magicHash(ab), magicHash(ba));
    assert.equal(ab.lexicon, 'demo.voxel');
    assert.deepEqual(ab.defs.map((d) => d.lexicon).sort(), ['ogmr.physical', undefined]);
    assert.deepEqual(canonicalizeMagic(ab, reg), ab);
  });

  it('the same content in two lexicons stays distinct', () => {
    const hop = spell([propagate({ duration: 0.3 }), port(0)], [edge(0, 'end', 1, 1)]);
    const two = superpose(single('ogmr.physical', hop, reg), single('demo.voxel', hop, reg), 0.5, reg);
    const one = superpose(single('ogmr.physical', hop, reg), single('ogmr.physical', hop, reg), 0.5, reg);
    const fed = (m: Magic): Magic =>
      wire(wire(superpose(m, single('ogmr.physical', heatBurst, reg), 1, reg), { instance: 0, port: 0 }, 2, reg), { instance: 1, port: 0 }, 2, reg, 0.5);
    assert.notEqual(magicHash(canonicalizeMagic(fed(two), reg)), magicHash(canonicalizeMagic(fed(one), reg)));
    const c = canonicalizeMagic(fed(two), reg);
    assert.equal(new Set(c.defs.map((_, i) => defLexicon(c, i))).size, 2);
  });

  it('with one lexicon throughout no def names a lexicon', () => {
    const m = canonicalizeMagic(composedMagic('cascade', reg), reg);
    assert.ok(m.defs.every((d) => d.lexicon === undefined));
    assert.equal(m.lexicon, 'ogmr.physical');
  });
});

describe('probes cross bridges', () => {
  it('sensing crosses voxel <-> physical bridges and refinement chains', () => {
    const t = (target: string, factor: number) => ({ terms: [{ target, factor }] });
    assert.deepEqual(resolveSensing(reg, V('thermal'), [P('heat')]), t(P('heat'), 1));
    assert.deepEqual(resolveSensing(reg, P('heat'), [V('thermal')]), t(V('thermal'), 1));
    assert.deepEqual(resolveSensing(reg, V('breakage'), [P('cohesion')]), t(P('cohesion'), -1));
    const frost = resolveSensing(reg, F('frost'), [V('thermal')]);
    assert.ok(frost && frost.terms.length === 1 && frost.terms[0]!.target === V('thermal') && frost.terms[0]!.factor < 0);
    assert.equal(resolveSensing(reg, V('thermal'), [P('kinetic')]), null);
  });

  it('a split bridge reads as the weighted mean of every part the world can sense', () => {
    const M = (n: string): string => `demo.mixture:${n}`;
    const near = (a: number, b: number): boolean => Math.abs(a - b) < 1e-12;
    const both = resolveSensing(reg, M('blast'), [P('heat'), P('kinetic')])!;
    assert.deepEqual(both.terms.map((x) => x.target), [P('heat'), P('kinetic')]);
    assert.ok(near(both.terms[0]!.factor, 0.6) && near(both.terms[1]!.factor, 0.4));
    assert.deepEqual(resolveSensing(reg, M('blast'), [P('kinetic')]), { terms: [{ target: P('kinetic'), factor: 1 }] });
    const scald = resolveSensing(reg, M('scald'), [P('heat'), P('cohesion')])!;
    const f = Object.fromEntries(scald.terms.map((x) => [x.target, x.factor]));
    assert.ok(near(f[P('cohesion')]!, -0.5 * 2) && near(f[P('heat')]!, 0.5));
    assert.equal(scald.terms[0]!.target, P('cohesion'));
    assert.equal(resolveSensing(reg, M('blast'), [P('cohesion')]), null);
  });

  it('a gate reads a split bridge across all its parts', () => {
    const M = (n: string): string => `demo.mixture:${n}`;
    const s = sandScene();
    const asked = new Set<string>();
    const sense = s.adapter.sense.bind(s.adapter);
    s.adapter.sense = (q) => (asked.add(q.concept), sense(q));
    const wardSp = spell(
      [gate({ trigger: 'sense', sensor: M('blast'), threshold: 0.01, duration: 1 }), emit({ channels: [ch(M('blast'), 1)] })],
      [edge(0, 'start', 1, 1)],
    );
    const heatSp = leafSpell(emit({ duration: 1, scope: spatial.sphere(3, 1), channels: [ch(P('heat'), 1)] }));
    const r = runSafely(s, reg, superpose(single('ogmr.physical', heatSp, reg), single('demo.mixture', wardSp, reg), 0.5, reg), 3);
    assert.equal(r.error, null);
    assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0);
    assert.deepEqual([...asked].sort(), [P('heat'), P('kinetic')]);
    assert.ok(r.run.plan.report().includes(`sense ${M('blast')} -> ${P('heat')} ×0.6 + ${P('kinetic')} ×0.4`));
    assert.ok(r.events.some((e) => e.type === 'fire'));
    s.dispose?.();
  });

  it("a gate from another family fires identically to one from the world's own family", () => {
    const mkGate = (lex: string, sensor: string, hit: string, sc: ReturnType<typeof scope>, sign = 1) =>
      single(
        lex,
        spell(
          [
            gate({ trigger: 'sense', sensor, threshold: 0.01, duration: 1.5, cooldown: 0.3, perFire: 0.3, scope: sc }),
            emit({ scope: sc, channels: [ch(hit, 1, sign)] }),
          ],
          [edge(0, 'start', 1, 1)],
        ),
        reg,
      );
    const burn = single('ogmr.physical', leafSpell(emit({ duration: 1.5, scope: spatial.sphere(3, 1), channels: [ch(P('heat'), 1)] })), reg);
    const control = superpose(burn, mkGate('ogmr.physical', P('heat'), P('cohesion'), spatial.sphere(3, 1), -1), 0.5, reg);
    const bridged = superpose(burn, mkGate('demo.voxel', V('thermal'), V('breakage'), scope(V('volume'), { radius: 3, falloff: 1 }), 1), 0.5, reg);
    const fires = (m: Magic, make: () => Scene<any, any>): number => {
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
      assert.equal(fires(bridged, make), n, `${make.name}: same fires as control`);
      if (n > 0) firing++;
    }
    assert.ok(firing >= 2);
  });
});

describe('multi-family examples run everywhere (spatial + 0D)', () => {
  it('two-families runs safely on all 8 worlds (bridging voxel <-> physical)', () => {
    const m = composedMagic('two-families', reg);
    assert.deepEqual(validateMagic(m, reg), []);
    for (const s of allScenes()) {
      const r = runSafely(s, reg, m, 6);
      assert.equal(r.error, null, s.name);
      assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, s.name);
      const plan = Object.fromEntries(r.run.plan.entries().filter((e) => !e.use).map((e) => [e.concept, e.mode]));
      if (s.name === 'voxel3d') {
        assert.equal(plan[V('breakage')], 'native');
        assert.equal(plan[P('heat')], 'bridge');
      } else if (s.domain !== 'graph-0d' && plan[V('breakage')] !== 'dissipate') {
        assert.equal(plan[V('breakage')], 'bridge', s.name);
      }
      if (s.domain !== 'graph-0d') assert.ok(r.run.ledger.totalDelivered > 0, `${s.name}: delivered`);
      s.dispose?.();
    }
  });

  it('three-family-ritual (physical -> occult -> social) runs and delivers on BOTH spatial and 0D worlds', () => {
    const m = composedMagic('three-family-ritual', reg);
    assert.deepEqual(validateMagic(m, reg), []);
    for (const s of allScenes()) {
      const r = runSafely(s, reg, m, 6);
      assert.equal(r.error, null, s.name);
      assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, s.name);
      if (s.name === 'social' || s.name === 'occult' || s.name === 'rpg') {
        assert.ok(r.run.ledger.totalDelivered > 0, `${s.name} received bridged flux`);
      }
      s.dispose?.();
    }
  });
});

describe('pins are strict: exactly the lexicons a magic depends on', () => {
  const mixed = superpose(single('ogmr.physical', heatBurst, reg), single('demo.voxel', breakBurst, reg), 0.5, reg);

  it('a mixed magic pins every family it uses; a frostfire spell pins its ancestor too', () => {
    assert.deepEqual(Object.keys(mixed.pins ?? {}), ['demo.voxel', 'ogmr.physical']);
    const frost = pin<Magic>({ format: FORMAT, lexicon: 'demo.frostfire', defs: [heatBurst], instances: [inst(0)], entry: [1], links: [] }, reg);
    assert.deepEqual(Object.keys(frost.pins ?? {}), ['demo.frostfire', 'ogmr.physical']);
  });

  it('strict validity reports missing, unused, and stale pins', () => {
    const { pins: _, ...unpinned } = mixed;
    assert.ok(validateMagic(unpinned, reg).includes("lexicon 'demo.voxel' is used but not pinned"));
    const extra = { ...mixed, pins: { ...mixed.pins, 'demo.frostfire': reg.hash('demo.frostfire')! } };
    assert.ok(validateMagic(extra, reg).includes("pin for lexicon 'demo.frostfire', which the magic does not use"));
    const stale = { ...mixed, pins: { ...mixed.pins, 'demo.voxel': '0'.repeat(64) } };
    assert.ok(validateMagic(stale, reg).includes("pin mismatch for lexicon 'demo.voxel'"));
  });

  it('the canonical form fills missing pins and keeps given ones, so the Performer refuses stale pins', () => {
    const { pins: _, ...unpinned } = mixed;
    const c = canonicalizeMagic(unpinned, reg);
    assert.deepEqual(c.pins, mixed.pins);
    assert.deepEqual(validateMagic(c, reg), []);
    const stale = canonicalizeMagic({ ...mixed, pins: { ...mixed.pins, 'demo.voxel': '0'.repeat(64) } }, reg);
    assert.equal(stale.pins?.['demo.voxel'], '0'.repeat(64));
    const s = allScenes()[0]!;
    const performer = new Performer({ registry: reg, adapter: s.adapter });
    assert.throws(() => performer.perform(stale, s.cast(300)), /pin mismatch/);
    assert.doesNotThrow(() => performer.perform(unpinned, s.cast(300)));
  });
});
