import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { validateMagic } from '../src/format/magic.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { ReferenceAdapter, type ReferenceOptions } from '../kits/reference.ts';
import { makeSpatialLocus, type SpatialLocus } from '../kits/spatial.ts';
import { compileWand } from '../examples/wand/compiler.ts';
import { WANDS } from '../examples/wand/wands.ts';
import { NOITA_PRESETS } from '../examples/noita.ts';
import { auditImplementation } from '../studies/noita/coverage.ts';
import { SPELL_NODES } from '../src/format/spec.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { allScenes, rapierScene, rpgScene, runMagic, sandScene, socialScene, type Scene } from '../worlds/scenes.ts';
import { runSafely, withCarrierKit } from './helpers.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
const W = (n: string) => `demo.wand:${n}`;
const compiled = (id: string) => {
  const w = WANDS.find((x) => x.id === id)!;
  return compileWand(w.cards, w.spellsPerCast);
};

/** The reference world, its carriers moved by the root lexicon's kit (the wands ask for gravity, bounce, pierce, ...). */
const onReference = (id: string, opts: ReferenceOptions = {}) => {
  const ad = new ReferenceAdapter(opts);
  const w = withCarrierKit(ad);
  const events: PerformerEvent<SpatialLocus>[] = [];
  const p = new Performer<SpatialLocus>({ registry: reg, adapter: w.adapter, onEvent: (e) => events.push(e) });
  const run = p.perform(compiled(id).magic, { locus: makeSpatialLocus([0, 0, 1], [1, 0, 0], [0, 0, 1]), budget: 1000 });
  for (let t = 0; t < 10 && !run.done; t += 1 / 30) {
    p.tick(1 / 30);
    w.step(1 / 30);
  }
  return { run, events, ad };
};

describe('deck wands compile to ogmr/0.8 Flow-DAG Magic graphs (zero overflow)', () => {
  it(`all ${WANDS.length} example wands compile to strictly valid magic, with nothing dropped`, () => {
    for (const w of WANDS) {
      const r = compileWand(w.cards, w.spellsPerCast);
      assert.deepEqual(r.dropped, [], w.id);
      assert.deepEqual(validateMagic(r.magic, reg), [], w.id);
      assert.ok(canonicalizeMagic(r.magic, reg).instances.length >= 1, `${w.id}: not empty`);
    }
  });

  it('every example wand runs on all 8 worlds (6 spatial + 2 0D): terminates, conserves flux, zero adapter errors', () => {
    for (const w of WANDS) {
      const m = compileWand(w.cards, w.spellsPerCast).magic;
      for (const s of allScenes()) {
        const r = runSafely(s, reg, m);
        assert.equal(r.error, null, `${w.id}@${s.name}`);
        assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, `${w.id}@${s.name}`);
        s.dispose?.();
      }
    }
  });

  it('one wand card can be a node, a flow fragment, or a sub-graph of instances sharing SpellDefs', () => {
    const instances = (id: string) => canonicalizeMagic(compiled(id).magic, reg).instances.length;
    assert.equal(instances('spark'), 1);
    assert.equal(instances('trigger'), 2, 'trigger + payload');
    assert.equal(instances('double-trigger'), 3, 'one relay feeds two payload instances');
    assert.equal(instances('timer'), 5, 'timer + continuation + three payloads');
    assert.equal(instances('pentagon'), 5);
    const div = canonicalizeMagic(compiled('divide').magic, reg);
    const root = div.defs[div.instances[0]!.spell]!.nodes[0]!;
    assert.ok(root.role === 'propagate' && root.count === 4, 'a divide card is propagate count');
  });
});

describe('the compiled wands behave as the mechanics they stand for', () => {
  it('a trigger casts its payload where it hits, and only on contact', () => {
    const hit = onReference('trigger');
    const payload = hit.events.find((e) => e.type === 'activate' && e.instance === 1)!;
    assert.ok(Math.abs(payload.locus!.pos[0] - 10) < 0.3, `payload at the wall (x=${payload.locus!.pos[0].toFixed(2)})`);
    const miss = onReference('trigger', { wallX: 1e6 });
    assert.ok(!miss.events.some((e) => e.type === 'activate' && e.instance === 1), 'no contact, no payload');
  });

  it('a timer fires at the first contact, and only a timeout launches the continuation', () => {
    const early = onReference('timer');
    assert.ok((early.run.ledger.dissipated.get('expire-missed') ?? 0) > 0, 'hit the wall before the timer: no continuation');
    const late = onReference('timer', { wallX: 1e6 });
    const t = late.events.find((e) => e.type === 'arrive')!.t;
    assert.ok(Math.abs(t - 0.5) < 0.05, `payload when the timer ran out (${t.toFixed(2)} s)`);
    assert.ok(late.events.filter((e) => e.type === 'carrier-spawn').length >= 5, 'continuation + three payload sparks');
  });

  it('an expiry trigger casts only if the projectile expires', () => {
    const expires = onReference('expiry', { wallX: 1e6 });
    assert.ok(expires.events.some((e) => e.type === 'activate' && e.instance === 1));
    const hits = onReference('expiry', { wallX: 5 });
    assert.ok(!hits.events.some((e) => e.type === 'activate' && e.instance === 1));
  });

  it('a bouncing bolt bounces off surfaces and explodes at every contact', () => {
    // The reference wall at x = 10 reflects it; falling slowly, it then meets the ground.
    const { run, events, ad } = onReference('bounce');
    const contacts = events.filter((e) => e.type === 'carrier-contact').length;
    const bounces = contacts - (events.some((e) => e.type === 'carrier-end' && e.detail === 'contact') ? 1 : 0);
    assert.ok(bounces >= 2, `bounced ${bounces} times`);
    const explosions = ad.log.filter((c) => c.call === 'deliver' && c.radius === 2).length / 2; // two channels each
    assert.equal(explosions, contacts, 'an explosion at every contact');
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it('crit on wet fires the extra strike only on a wet target', () => {
    const body = (id: number) => ({ bodies: [{ id, center: [6, 0, 1] as [number, number, number], radius: 0.5 }], subjectSensed: { 1: 5, 2: 0 } });
    const strikes = (id: number) =>
      onReference('crit-on-wet', body(id)).ad.log.filter((c) => c.call === 'deliver' && c.concept === P('cohesion') && c.radius === 1.25).length;
    assert.equal(strikes(1), 1);
    assert.equal(strikes(2), 0);
  });

  it('carrier modifiers: Rapier realises drag and the wave path on its native projectile; a kit world realises drag but not the wave', () => {
    const r = rapierScene();
    const { run } = runMagic(r, reg, compiled('carrier-modifiers').magic);
    const modes = Object.fromEntries(run.plan.entries().filter((e) => e.use === 'aspect').map((e) => [e.concept, e.mode]));
    assert.equal(modes[P('gravity')], 'native');
    assert.equal(modes[P('drag')], 'native');
    assert.equal(modes[W('wave')], 'native');
    assert.ok((run.ledger.delivered.get(P('drag')) ?? 0) > 0);
    r.dispose?.();
    const g = runMagic(rpgScene(), reg, compiled('carrier-modifiers').magic).run;
    assert.ok((g.ledger.dissipated.get('unsupported') ?? 0) > 0, 'the wave is unsupported in rpg');
    assert.ok((g.ledger.delivered.get(P('drag')) ?? 0) > 0, 'drag is realised by the root kit in rpg');
  });

  it('a copy card is resolved by the compiler: canonical OGMR deduplicates the two identical bolts into 1 SpellDef', () => {
    const c = canonicalizeMagic(compiled('echo').magic, reg);
    assert.equal(c.instances.length, 2);
    assert.equal(c.defs.length, 1, 'identical bolts share a single canonical SpellDef');
  });
});

describe(`Full Noita ${NOITA_PRESETS.length}-preset arsenal in unmodified ogmr/0.8 (single-stage <= 5-node atomic Spells + Magic graphs)`, () => {
  it('covers 100% (364/364) of every expressible Noita spell across all 8 wiki types with unique IDs and <= SPELL_NODES=5', () => {
    const audit = auditImplementation();
    assert.deepEqual(audit.missingExpressible, [], `missing expressible Noita spells: ${audit.missingExpressible.join(', ')}`);
    assert.equal(audit.implementedExpressible, audit.totalExpressible);
    assert.ok(audit.implementedSingleSpells >= 370, `single spells=${audit.implementedSingleSpells}`);
    assert.ok(audit.implementedGodWands >= 15, `god-wands=${audit.implementedGodWands}`);

    const seen = new Set<string>();
    for (const np of NOITA_PRESETS) {
      assert.ok(!seen.has(np.id), `duplicate preset id: ${np.id}`);
      seen.add(np.id);
      assert.deepEqual(validateMagic(np.magic, reg), [], np.id);
      for (const d of np.magic.defs) {
        assert.ok(d.nodes.length >= 1 && d.nodes.length <= SPELL_NODES, `${np.id}: def nodes=${d.nodes.length}`);
      }
    }
  });

  it(`all ${NOITA_PRESETS.length} Noita presets run cleanly across spatial (rpg, sand) and bridged 0D (social) worlds`, () => {
    const quickWorlds: Array<() => Scene<any, any>> = [() => rpgScene(), () => sandScene(), () => socialScene()];
    for (const np of NOITA_PRESETS) {
      for (const make of quickWorlds) {
        const s = make();
        const r = runSafely(s, reg, np.magic, 12);
        assert.equal(r.error, null, `${np.id}@${s.name}`);
        assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, `${np.id}@${s.name}`);
        s.dispose?.();
      }
    }
  });

  it('all featured Noita spells & God-Wands run cleanly on all 8 worlds (6 spatial + 2 0D)', () => {
    for (const np of NOITA_PRESETS.filter((p) => p.featured)) {
      for (const s of allScenes()) {
        const r = runSafely(s, reg, np.magic, 16);
        assert.equal(r.error, null, `${np.id}@${s.name}`);
        assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, `${np.id}@${s.name}`);
        s.dispose?.();
      }
    }
  });
});
