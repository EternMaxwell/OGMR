import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { validateMagic } from '../src/format/magic.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { ReferenceAdapter, type ReferenceOptions } from '../src/performer/reference.ts';
import { compileWand } from '../examples/wand/compiler.ts';
import { WANDS } from '../examples/wand/wands.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { allScenes, rapierScene, rpgScene, runMagic } from '../worlds/scenes.ts';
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
  const events: PerformerEvent[] = [];
  const p = new Performer({ registry: reg, adapter: w.adapter, onEvent: (e) => events.push(e) });
  const run = p.perform(compiled(id).magic, { origin: [0, 0, 1], forward: [1, 0, 0], normal: [0, 0, 1], budget: 1000 });
  for (let t = 0; t < 10 && !run.done; t += 1 / 30) {
    p.tick(1 / 30);
    w.step(1 / 30);
  }
  return { run, events, ad };
};

describe('deck wands compile to OGMR graphs', () => {
  it(`all ${WANDS.length} example wands compile to strictly valid magic, with nothing dropped`, () => {
    for (const w of WANDS) {
      const r = compileWand(w.cards, w.spellsPerCast);
      assert.deepEqual(r.dropped, [], w.id);
      assert.deepEqual(validateMagic(r.magic, reg), [], w.id);
      assert.ok(canonicalizeMagic(r.magic, reg).spells.length >= 1, `${w.id}: not empty`);
    }
  });

  it('every example wand runs on all six worlds: terminates, conserves energy, no adapter errors', () => {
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

  it('one wand card can be a node, a subtree or a sub-graph of several spells', () => {
    const spells = (id: string) => canonicalizeMagic(compiled(id).magic, reg).spells.length;
    assert.equal(spells('spark'), 1);
    assert.equal(spells('trigger'), 2, 'trigger + payload');
    assert.equal(spells('double-trigger'), 3, 'one relay feeds two payload spells');
    assert.equal(spells('timer'), 4, 'timer + three payloads');
    assert.equal(spells('pentagon'), 5);
    const root = canonicalizeMagic(compiled('divide').magic, reg).spells[0]!.root!;
    assert.ok(root.role === 'carrier' && root.count === 4, 'a divide card is carrier count');
  });
});

describe('the compiled wands behave as the mechanics they stand for', () => {
  it('a trigger casts its payload where it hits, and only on contact', () => {
    const hit = onReference('trigger');
    const payload = hit.events.find((e) => e.type === 'activate' && e.spell === 1)!;
    assert.ok(Math.abs(payload.pos![0] - 10) < 0.3, `payload at the wall (x=${payload.pos![0].toFixed(2)})`);
    const miss = onReference('trigger', { wallX: 1e6 });
    assert.ok(!miss.events.some((e) => e.type === 'activate' && e.spell === 1), 'no contact, no payload');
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
    assert.ok(expires.events.some((e) => e.type === 'activate' && e.spell === 1));
    const hits = onReference('expiry', { wallX: 5 });
    assert.ok(!hits.events.some((e) => e.type === 'activate' && e.spell === 1));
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
    const strikes = (id: number) => onReference('crit-on-wet', body(id)).ad.log.filter((c) => c.call === 'deliver' && c.concept === P('cohesion') && c.radius === 1.25).length;
    assert.equal(strikes(1), 1);
    assert.equal(strikes(2), 0);
  });

  it('carrier modifiers: Rapier realises drag and the wave path on its native projectile; a kit world realises drag but not the wave', () => {
    const r = rapierScene();
    const { run } = runMagic(r, reg, compiled('carrier-modifiers').magic);
    const modes = Object.fromEntries(run.plan.entries().filter((e) => e.use === 'carrier').map((e) => [e.concept, e.mode]));
    assert.deepEqual(modes, { [P('gravity')]: 'native', [P('drag')]: 'native', [W('wave')]: 'native' });
    assert.ok((run.ledger.delivered.get(P('drag')) ?? 0) > 0);
    r.dispose?.();
    const g = runMagic(rpgScene(), reg, compiled('carrier-modifiers').magic).run;
    assert.ok((g.ledger.dissipated.get('unsupported') ?? 0) > 0, 'the wave is unsupported in rpg');
    assert.ok((g.ledger.delivered.get(P('drag')) ?? 0) > 0, 'drag is realised by the root kit in rpg');
  });

  it('a copy card is resolved by the compiler: OGMR sees two identical bolts', () => {
    const c = canonicalizeMagic(compiled('echo').magic, reg);
    assert.equal(c.spells.length, 2);
    assert.equal(JSON.stringify(c.spells[0]!.root), JSON.stringify(c.spells[1]!.root));
  });
});
