import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { describe, it } from 'node:test';
import { Ajv2020 } from 'ajv/dist/2020.js';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp, mutate, sample } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec, VOCAB_SIZE } from '../src/format/codec/tokens.ts';
import { pin, single } from '../src/format/compose.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import { Rng } from '../src/util/prng.ts';
import { frostfire, makeRegistry, voxel, voxelToPhysical } from '../fixtures/lexicons.ts';
import { bloodlineHex, converge, firebolt, frostNova, frostVolley, phased, rumorWave, threeWorldChain, voxelBlast, ward } from '../fixtures/spells.ts';
import { occult, occultToSocial } from '../lexicons/occult.ts';
import { physical } from '../lexicons/physical.ts';
import { social } from '../lexicons/social.ts';

const load = (name: string): object => JSON.parse(readFileSync(new URL(`../spec/schemas/${name}.schema.json`, import.meta.url), 'utf8'));
const ajv = new Ajv2020({ allErrors: true, strict: true, strictRequired: false });
const lexiconOk = ajv.compile(load('lexicon'));
const bridgeOk = ajv.compile(load('bridge'));
const magicOk = ajv.compile(load('magic'));
const why = (v: { errors?: unknown[] | null }): string => JSON.stringify(v.errors?.slice(0, 3));

const reg = makeRegistry();
const space = new ConceptSpace(reg, 'ogmr.physical');
const fixtures = { firebolt, ward, phased, converge: converge(), frostNova, voxelBlast, rumorWave, bloodlineHex, threeWorldChain };

describe('JSON Schemas (spec/schemas) agree with the 0013 reference validators', () => {
  it('accept all root and fixture lexicons (physical, social, occult, frostfire, voxel) and bridges', () => {
    for (const lex of [physical, social, occult, frostfire, voxel]) assert.ok(lexiconOk(lex), `${lex.id}: ${why(lexiconOk)}`);
    assert.ok(bridgeOk(voxelToPhysical), why(bridgeOk));
    assert.ok(bridgeOk(occultToSocial), why(bridgeOk));
  });

  it('accept every fixture magic (spatial, 0D social/occult, 3-family, authored & canonical) and macro magic', () => {
    for (const [name, m] of Object.entries(fixtures)) {
      assert.ok(magicOk(m), `${name} authored: ${why(magicOk)}`);
      assert.ok(magicOk(canonicalizeMagic(m, reg)), `${name} canonical: ${why(magicOk)}`);
    }
    assert.ok(magicOk(frostVolley), `frostVolley: ${why(magicOk)}`);
    assert.ok(magicOk(canonicalizeMagic(frostVolley, reg)), why(magicOk));
  });

  it('accept everything the codecs and projection produce (sampled, blended, mutated, random tokens, garbage)', () => {
    const codec = new TensorCodec(space);
    const toks = new TokenCodec(space);
    const rng = new Rng(77);
    const physFixtures = [firebolt, ward, phased, converge(), frostNova, voxelBlast];
    const enc = physFixtures.flatMap((m) => canonicalizeMagic(m, reg).defs.map((d) => codec.encode(d, d.lexicon ?? m.lexicon)));
    const outputs = [
      ...Array.from({ length: 20 }, () => single('ogmr.physical', codec.decode(sample(codec.size, 2, rng), 'ogmr.physical'), reg)),
      ...Array.from({ length: 20 }, (_, k) => single('ogmr.physical', codec.decode(lerp(enc[k % enc.length]!, enc[(k + 1) % enc.length]!, rng.next()), 'ogmr.physical'), reg)),
      ...Array.from({ length: 20 }, (_, k) => single('demo.voxel', codec.decode(mutate(enc[k % enc.length]!, 1, rng), 'demo.voxel'), reg)),
      ...Array.from({ length: 40 }, () => single('demo.frostfire', toks.decode(Array.from({ length: 200 }, () => rng.int(VOCAB_SIZE)), 'demo.frostfire'), reg)),
      ...[{ defs: 'x' }, { entry: [NaN], defs: [{ nodes: [{ role: 'propagate', count: 1e9 }], entry: [1], edges: [] }], instances: [{ spell: 0, join: 'each', window: 1 }] }].map((j) =>
        pin(projectMagic({ ...j, lexicon: 'ogmr.physical' }, reg), reg),
      ),
    ];
    for (const m of outputs) {
      assert.deepEqual(validateMagic(m, reg), []);
      assert.ok(magicOk(m), why(magicOk));
    }
  });

  it('reject what the reference validators reject: unknown fields, >5 nodes, >1 driver, legacy spatial fields', () => {
    assert.equal(lexiconOk({ ...frostfire, colour: 'red' }), false);
    assert.equal(lexiconOk({ ...frostfire, concepts: [{ ...frostfire.concepts[0]!, costt: 1 }] }), false);
    const c = canonicalizeMagic(firebolt, reg);
    assert.equal(magicOk({ ...c, extra: 1 }), false);
    // Reject legacy spatial fields like `radius` directly on an emit node
    const badEmit = { role: 'emit', onset: 0, duration: 0, radius: 3, channels: [], aspects: [] };
    assert.equal(magicOk({ ...c, defs: [{ nodes: [badEmit], entry: [1], edges: [] }] }), false);
    // Accept 1 driver + 4 leaves (= 5 nodes), reject 6 nodes (> SPELL_NODES=5) and >1 driver
    const leaf = { role: 'emit', onset: 0, duration: 0, channels: [], aspects: [] };
    const drv = { role: 'propagate', onset: 0, duration: 1, count: 1, perContact: 1, modifiers: [] };
    const five = { ...c, defs: [{ nodes: [drv, leaf, leaf, leaf, leaf], entry: [1, 0, 0, 0, 0], edges: [] }], instances: [{ spell: 0, join: 'each', window: 1 }], entry: [1], links: [] };
    const six = { ...five, defs: [{ nodes: [drv, leaf, leaf, leaf, leaf, leaf], entry: [1, 0, 0, 0, 0, 0], edges: [] }] };
    const twoDrv = { ...five, defs: [{ nodes: [drv, drv, leaf], entry: [1, 0, 0], edges: [{ from: 0, event: 'end', to: 1, weight: 1 }, { from: 1, event: 'end', to: 2, weight: 1 }] }] };
    const fiveLeaves = { ...five, defs: [{ nodes: [leaf, leaf, leaf, leaf, leaf], entry: [0.2, 0.2, 0.2, 0.2, 0.2], edges: [] }] };
    assert.ok(magicOk(five), why(magicOk));
    assert.equal(magicOk(six), false);
    assert.equal(magicOk(twoDrv), false);
    assert.equal(magicOk(fiveLeaves), false);
    assert.ok(validateMagic(six, reg).some((e) => e.includes('exceed limit 5')));
    assert.ok(validateMagic(twoDrv, reg).some((e) => e.includes('exceed single-stage Spell limit 1')));
    assert.ok(validateMagic(fiveLeaves, reg).some((e) => e.includes('exceed limit 4')));
  });
});
