import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { describe, it } from 'node:test';
import { Ajv2020 } from 'ajv/dist/2020.js';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp, mutate, sample } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec, VOCAB_SIZE } from '../src/format/codec/tokens.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import { pin, single } from '../src/format/compose.ts';
import { Rng } from '../src/util/prng.ts';
import { frostfire, makeRegistry, voxel, voxelToPhysical } from '../fixtures/lexicons.ts';
import { converge, firebolt, frostNova, frostVolley, phased, voxelBlast, ward } from '../fixtures/spells.ts';
import { physical } from '../lexicons/physical.ts';

const load = (name: string): object => JSON.parse(readFileSync(new URL(`../spec/schemas/${name}.schema.json`, import.meta.url), 'utf8'));
const ajv = new Ajv2020({ allErrors: true, strict: true, strictRequired: false });
const lexiconOk = ajv.compile(load('lexicon'));
const bridgeOk = ajv.compile(load('bridge'));
const magicOk = ajv.compile(load('magic'));
const why = (v: { errors?: unknown[] | null }): string => JSON.stringify(v.errors?.slice(0, 3));

const reg = makeRegistry();
const space = new ConceptSpace(reg, 'ogmr.physical');
const fixtures = { firebolt, ward, phased, converge: converge(), frostNova, voxelBlast };

describe('JSON Schemas (spec/schemas) agree with the reference validators', () => {
  it('accept the root and fixture lexicons and the bridge', () => {
    for (const lex of [physical, frostfire, voxel]) assert.ok(lexiconOk(lex), `${lex.id}: ${why(lexiconOk)}`);
    assert.ok(bridgeOk(voxelToPhysical), why(bridgeOk));
  });

  it('accept every fixture magic, authored and canonical, and macro magic as authored', () => {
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
    // The codecs produce spells; a spell is performed as a magic of one spell.
    const enc = Object.values(fixtures).flatMap((m) => canonicalizeMagic(m, reg).spells.map((s) => codec.encode(s, m.lexicon)));
    const outputs = [
      ...Array.from({ length: 20 }, () => single('ogmr.physical', codec.decode(sample(codec.size, 2, rng), 'ogmr.physical'), reg)),
      ...Array.from({ length: 20 }, (_, k) => single('ogmr.physical', codec.decode(lerp(enc[k % enc.length]!, enc[(k + 1) % enc.length]!, rng.next()), 'ogmr.physical'), reg)),
      ...Array.from({ length: 20 }, (_, k) => single('demo.voxel', codec.decode(mutate(enc[k % enc.length]!, 1, rng), 'demo.voxel'), reg)),
      ...Array.from({ length: 40 }, () => single('demo.frostfire', toks.decode(Array.from({ length: 200 }, () => rng.int(VOCAB_SIZE)), 'demo.frostfire'), reg)),
      ...[{ spells: 'x' }, { entry: [NaN], spells: [{ root: { role: 'carrier', count: 1e9, speed: -4, children: [{ role: 'emit', channels: [{ concept: 'ogmr.physical:heat', weight: 9 }] }] } }] }].map((j) => pin(projectMagic({ ...j, lexicon: 'ogmr.physical' }, reg), reg)),
    ];
    for (const m of outputs) {
      assert.deepEqual(validateMagic(m, reg), []);
      assert.ok(magicOk(m), why(magicOk));
    }
  });

  it('reject what the reference validators reject: unknown fields, out-of-range values, a fourth level', () => {
    assert.equal(lexiconOk({ ...frostfire, colour: 'red' }), false);
    assert.equal(lexiconOk({ ...frostfire, concepts: [{ ...frostfire.concepts[0]!, costt: 1 }] }), false);
    const c = canonicalizeMagic(firebolt, reg);
    assert.equal(magicOk({ ...c, extra: 1 }), false);
    const root = c.spells[0]!.root as { speed: number };
    assert.equal(magicOk({ ...c, spells: [{ ...c.spells[0]!, root: { ...root, speed: 301 } }] }), false);
    const leaf = { role: 'emit', share: 1, onset: 0, when: 'start', duration: 0, radius: 1, coneCos: -1, falloff: 1, dir: [0, 0, 0], growth: 1, channels: [] };
    const hub = (children: unknown[]) => ({ role: 'carrier', share: 1, onset: 0, when: 'start', duration: 1, speed: 0, yaw: 0, pitch: 0, spread: 0, fan: 0, count: 1, gravityScale: 1, bodyRadius: 0.1, bounces: 0, restitution: 1, pierce: 0, accel: 0, steer: 0, range: 10, seek: null, modifiers: [], children });
    const three = { ...c, spells: [{ root: hub([hub([leaf])]), join: 'each', window: 1 }] };
    const four = { ...c, spells: [{ root: hub([hub([hub([leaf])])]), join: 'each', window: 1 }] };
    assert.ok(magicOk(three), why(magicOk));
    assert.equal(magicOk(four), false);
    assert.ok(validateMagic(four, reg).some((e) => e.includes('deeper than 3 levels')));
  });
});
