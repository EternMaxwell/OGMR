import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { call, ch, edge, emit, inst, magic, param, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec } from '../src/format/codec/tokens.ts';
import { pin } from '../src/format/compose.ts';
import { LexiconError, LexiconRegistry } from '../src/format/lexicon.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import { FORMAT, LEXICON_FORMAT } from '../src/format/spec.ts';
import type { Lexicon, MacroDecl } from '../src/format/types.ts';
import { canonicalJson } from '../src/util/hash.ts';
import { frostfire, makeRegistry } from '../fixtures/lexicons.ts';
import { frostVolley } from '../fixtures/spells.ts';
import { motion } from '../kits/physical-carriers.ts';
import { spatial } from '../kits/spatial.ts';
import { physical } from '../lexicons/physical.ts';

const reg = makeRegistry();
const toks = new TokenCodec(new ConceptSpace(reg, 'ogmr.physical'));
const P = (n: string) => `ogmr.physical:${n}`;
const F = (n: string) => `demo.frostfire:${n}`;

const withNodes = (lexicon: string, nodes: unknown[], edges: unknown[] = [], entry?: number[]) =>
  pin(
    {
      format: FORMAT,
      lexicon,
      defs: [{ nodes, entry: entry ?? nodes.map((_, i) => (i === 0 ? 1 : 0)), edges }],
      instances: [inst(0)],
      entry: [1],
      links: [],
    },
    reg,
  );

function register(macros: unknown[]): string[] {
  const lex = { format: LEXICON_FORMAT, id: 'test.macros', version: '1', extends: ['demo.frostfire'], concepts: [], macros } as unknown as Lexicon;
  try {
    makeRegistry().add(lex);
    return [];
  } catch (e) {
    if (e instanceof LexiconError) return e.errors;
    throw e;
  }
}

const leaf = {
  role: 'emit',
  onset: 0,
  duration: 0,
  scope: { concept: P('sphere'), args: { radius: 1, falloff: 1 } },
  aspects: [],
  channels: [{ concept: P('heat'), weight: 1, value: 1 }],
};
const macro = (name: string, body: unknown, params: MacroDecl['params'] = {}) => ({ name, params, body });
const frag = (nodes: unknown[], edges: unknown[] = []) => ({ nodes, entry: nodes.map((_, i) => (i === 0 ? 1 : 0)), edges });

describe('R8 flow-fragment macros expand cleanly before anything else sees the magic', () => {
  it('reports how many internal nodes each macro occupies', () => {
    assert.deepEqual(['burst', 'trail', 'bolt', 'volley'].map((n) => reg.macro(F(n))!.nodes), [1, 1, 3, 3]);
  });

  it('a volley macro calling trail & burst expands identically to the hand-written atomic Spell', () => {
    const byHand = magic('demo.frostfire', [
      spell(
        [
          propagate({ duration: 3, count: 5, scope: spatial.ballistic({ speed: 30, spread: 0.6, bodyRadius: 0.15 }), modifiers: [motion.gravity(0.2)] }),
          emit({ duration: 0.6, scope: spatial.sphere(0.8, 1), channels: [ch(F('frost'), 1)] }),
          emit({ scope: spatial.sphere(3.5, 1.5), aspects: spatial.dir([1, 0, 0]), channels: [ch(F('frost'), 0.7), ch(P('kinetic'), 0.3)] }),
        ],
        [edge(0, 'start', 1, 0.15), edge(0, 'end', 2, 0.8)],
      ),
    ]);
    assert.equal(canonicalJson(canonicalizeMagic(frostVolley, reg)), canonicalJson(canonicalizeMagic(byHand, reg)));
    assert.deepEqual(validateMagic(pin(frostVolley, reg), reg), []);
  });

  it('binds numeric parameters affinely inside scopes and leaves the rest to projection', () => {
    const at = (size: number) => {
      const def = projectMagic(withNodes('demo.frostfire', [call(F('bolt'), { size })]), reg).defs[0]!;
      const burst = def.nodes[2]!;
      return burst.role === 'emit' ? burst.scope?.args.radius : NaN;
    };
    assert.equal(at(1), 2);
    assert.equal(at(4), 6.5);
  });

  it('missing arguments take defaults; bad ones are clamped or defaulted and reported by strict validation', () => {
    const ok = withNodes('demo.frostfire', [call(F('bolt'))]);
    assert.deepEqual(validateMagic(ok, reg), []);
    const bad = withNodes('demo.frostfire', [call(F('bolt'), { speed: 500, element: P('gravity'), colour: 3 } as never)]);
    const errs = validateMagic(bad, reg);
    assert.ok(errs.some((e) => e.includes("'speed' = 500 is outside [5, 60]")), errs.join('\n'));
    assert.ok(errs.some((e) => e.includes("'element' must be a visible signal concept")), errs.join('\n'));
    assert.ok(errs.some((e) => e.includes("unknown argument 'colour'")), errs.join('\n'));
    const def = projectMagic(bad, reg).defs[0]!;
    assert.ok(def.nodes[0]!.role === 'propagate' && def.nodes[0]!.scope?.args.speed === 60);
    assert.ok(def.nodes[1]!.role === 'emit' && def.nodes[1]!.channels[0]!.concept === P('heat'));
  });

  it("macros are visible only through the declaring lexicon's lineage", () => {
    const m = withNodes('ogmr.physical', [call(F('bolt'))]);
    assert.equal(projectMagic(m, reg).defs[0]!.nodes.length, 0);
    assert.ok(validateMagic(m, reg).some((e) => e.includes('is not visible')));
  });

  it('the call onset adds onto the expanded entry nodes', () => {
    const m = withNodes('demo.frostfire', [call(F('burst'), {}, 0.75)]);
    const n = projectMagic(m, reg).defs[0]!.nodes[0]!;
    assert.equal(n.onset, 0.75);
    assert.deepEqual(validateMagic(m, reg), []);
  });

  it('overflowing SPELL_NODES=5 or single-driver limit via macro expansion is projected and rejected by strict validation', () => {
    // 2 calls to `volley` = 6 nodes > 5 (and 2 drivers > 1)
    const m = withNodes('demo.frostfire', [call(F('volley')), call(F('volley'))], [], [0.5, 0.5]);
    const errs = validateMagic(m, reg);
    assert.ok(errs.some((e) => e.includes('exceed limit 5')), errs.join('\n'));
    assert.ok(errs.some((e) => e.includes('exceed single-stage Spell limit 1')), errs.join('\n'));
    assert.ok(projectMagic(m, reg).defs[0]!.nodes.length <= 5);
    assert.deepEqual(validateMagic(pin(projectMagic(m, reg), reg), reg), []);
  });

  it('codecs only ever see the expanded Flow DAG', () => {
    const c = canonicalizeMagic(frostVolley, reg);
    assert.ok(!JSON.stringify(c).includes('"macro"'));
    const tokens = toks.encode(c.defs[0]!, c.lexicon);
    assert.deepEqual(toks.encode(toks.decode(tokens, 'demo.frostfire'), 'demo.frostfire'), tokens, 'token stream is a fixed point');
    const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));
    const back = codec.decode(codec.encode(c.defs[0]!, c.lexicon), 'demo.frostfire');
    assert.equal(back.nodes[0]!.role, 'propagate');
  });

  it('a macro is part of its lexicon: changing a body changes the pinned hash', () => {
    const hashOf = (lex: Lexicon) => new LexiconRegistry().add(physical).add(lex).hash(lex.id)!;
    const edited = structuredClone(frostfire);
    ((edited.macros![0]!.body as { scope: { args: { falloff: number } } }).scope.args).falloff = 2;
    assert.equal(hashOf(frostfire), reg.hash('demo.frostfire'));
    assert.notEqual(hashOf(edited), hashOf(frostfire));
    assert.ok(validateMagic({ ...frostVolley, pins: { 'demo.frostfire': hashOf(edited) } }, reg).some((e) => e.includes('pin mismatch')));
  });
});

describe('macro declaration rules (R8) are enforced at registration', () => {
  it('accepts a well-formed flow-fragment macro', () => {
    const body = { ...leaf, scope: { concept: P('sphere'), args: { radius: param('r'), falloff: 1 } } };
    assert.deepEqual(register([macro('spark', body, { r: { type: 'number', min: 0.1, max: 2, default: 1 } })]), []);
  });

  it('non-recursive by construction: may call only earlier macros or ancestor macros', () => {
    const self = register([macro('loop', frag([{ role: 'macro', macro: 'loop' }]))]);
    assert.ok(self.some((e) => e.includes('not callable here')), self.join('\n'));
    const forward = register([macro('a', frag([{ role: 'macro', macro: 'b' }])), macro('b', leaf)]);
    assert.ok(forward.some((e) => e.includes("'b' is not callable here")), forward.join('\n'));
    const ancestor = register([
      macro('twin', frag([
        propagate({ duration: 1, scope: spatial.ballistic({ speed: 10 }) }),
        { role: 'macro', macro: F('burst') },
        { role: 'macro', macro: F('burst') },
      ], [edge(0, 'end', 1, 0.5), edge(0, 'contact', 2, 0.5)])),
    ]);
    assert.deepEqual(ancestor, []);
  });

  it('parameters are typed and bounded, and bindings must match their field', () => {
    assert.ok(register([macro('m', leaf, { x: { type: 'number', min: 0, max: Infinity, default: 1 } } as never)]).some((e) => e.includes('finite')));
    assert.ok(register([macro('m', { ...leaf, duration: param('nope') })]).some((e) => e.includes("unknown parameter 'nope'")));
    const kinds = register([
      macro('m', { ...leaf, channels: [{ concept: param('c'), weight: 1, value: 1 }] }, { c: { type: 'concept', kinds: ['modulation'], default: P('gravity') } }),
    ]);
    assert.ok(kinds.some((e) => e.includes('allows modulation')), kinds.join('\n'));
    const asNumber = register([
      macro('m', { ...leaf, duration: param('c') }, { c: { type: 'concept', kinds: ['signal'], default: P('heat') } }),
    ]);
    assert.ok(asNumber.some((e) => e.includes('where a number is expected')));
  });

  it('macros are context-free (no ports) and must fit within SPELL_NODES=5', () => {
    assert.ok(register([macro('m', { role: 'port', port: 0 })]).some((e) => e.includes('cannot contain port')));
    // 2 nested volleys = 6 nodes > 5
    const tooLarge = register([macro('m', frag([{ role: 'macro', macro: F('volley') }, { role: 'macro', macro: F('volley') }]))]);
    assert.ok(tooLarge.some((e) => e.includes('at most 5')), tooLarge.join('\n'));
  });

  it('with default arguments a macro body must already be in projected form', () => {
    const badScope = { ...leaf, scope: { concept: P('sphere'), args: { radius: 100, falloff: 1 } } };
    const errs = register([macro('m', badScope)]);
    assert.ok(errs.some((e) => e.includes('not in projected form')), errs.join('\n'));
    const r = makeRegistry();
    assert.throws(() => r.add({ format: LEXICON_FORMAT, id: 'test.bad', version: '1', extends: ['demo.frostfire'], concepts: [], macros: [macro('m', badScope)] } as unknown as Lexicon));
    assert.equal(r.has('test.bad'), false);
    assert.equal(r.macro('test.bad:m'), undefined);
  });
});
