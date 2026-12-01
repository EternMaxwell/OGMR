import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { call, carrier, ch, emit, magic, param, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { pin } from '../src/format/compose.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec } from '../src/format/codec/tokens.ts';
import { LexiconError, LexiconRegistry } from '../src/format/lexicon.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import type { Lexicon, MacroDecl } from '../src/format/types.ts';
import { canonicalJson } from '../src/util/hash.ts';
import { frostfire, makeRegistry } from '../fixtures/lexicons.ts';
import { frostVolley } from '../fixtures/spells.ts';
import { physical } from '../lexicons/physical.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const reg = makeRegistry();
const toks = new TokenCodec(new ConceptSpace(reg, 'ogmr.physical'));
const P = (n: string) => `ogmr.physical:${n}`;
const F = (n: string) => `demo.frostfire:${n}`;
/** A one-spell magic around `root`, pinned as strict validity requires. */
const withRoot = (lexicon: string, root: unknown) => pin({ format: 'ogmr/0.7', lexicon, entry: [1], spells: [{ join: 'each', window: 1, root }], links: [] }, reg);

/** Register a throwaway lexicon extending frostfire with the given macros; returns the errors. */
function register(macros: unknown[]): string[] {
  const lex = { format: 'ogmr-lexicon/0.5', id: 'test.macros', version: '1', extends: ['demo.frostfire'], concepts: [], macros } as unknown as Lexicon;
  try {
    makeRegistry().add(lex);
    return [];
  } catch (e) {
    if (e instanceof LexiconError) return e.errors;
    throw e;
  }
}
const leaf = { role: 'emit', duration: 0, radius: 1, coneCos: -1, falloff: 1, dir: [0, 0, 0], growth: 1, channels: [{ concept: P('heat'), weight: 1, value: 1 }] };
const macro = (name: string, body: unknown, params: MacroDecl['params'] = {}) => ({ name, params, body });
/** A carrier body root (no share/onset/when: those come from the call). */
const hub = (children: unknown[]) => {
  const { share: _s, onset: _o, when: _w, ...rest } = carrier({ duration: 1, children: [] });
  return { ...rest, children };
};

describe('macros expand before anything else sees the magic', () => {
  it('reports how many levels each macro occupies', () => {
    assert.deepEqual(['burst', 'bolt', 'volley'].map((n) => reg.macro(F(n))!.levels), [1, 2, 3]);
  });

  it('a volley of bolts of bursts expands to exactly the hand-written magic', () => {
    const bolt = (when: 'start' | 'end') =>
      carrier({
        when, speed: 30, duration: 3, bodyRadius: 0.15,
        children: [
          emit({ share: 0.15, duration: 0.6, radius: 0.8, channels: [ch(F('frost'), 1)] }),
          emit({ share: 0.8, when: 'end', radius: 3.5, falloff: 1.5, dir: [1, 0, 0], channels: [ch(F('frost'), 0.7), ch(P('kinetic'), 0.3)] }),
        ],
        modifiers: [motion.gravity(0.2)],
      });
    const byHand = magic('demo.frostfire', [spell(carrier({ duration: 0.05, count: 5, spread: 0.6, children: [bolt('end')], modifiers: [motion.gravity(0)] }))]);
    assert.equal(canonicalJson(canonicalizeMagic(frostVolley, reg)), canonicalJson(canonicalizeMagic(byHand, reg)));
    assert.deepEqual(validateMagic(pin(frostVolley, reg), reg), []);
  });

  it('binds number parameters affinely and leaves the rest to projection', () => {
    const at = (size: number) => {
      const root = projectMagic(withRoot('demo.frostfire', call(F('bolt'), { size })), reg).spells[0]!.root!;
      const burst = root.role === 'carrier' ? root.children[1]! : null;
      return burst?.role === 'emit' ? burst.radius : NaN;
    };
    assert.equal(at(1), 2); // 1.5 x 1 + 0.5
    assert.equal(at(4), 6.5);
  });

  it('missing arguments take defaults; bad ones are clamped or defaulted and reported by strict validation', () => {
    const ok = withRoot('demo.frostfire', call(F('bolt')));
    assert.deepEqual(validateMagic(ok, reg), []);
    const bad = withRoot('demo.frostfire', call(F('bolt'), { speed: 500, element: P('gravity'), colour: 3 } as never));
    const errs = validateMagic(bad, reg);
    assert.ok(errs.some((e) => e.includes("'speed' = 500 is outside [5, 60]")), errs.join('\n'));
    assert.ok(errs.some((e) => e.includes("'element' must be a visible quantity|substance concept")), errs.join('\n'));
    assert.ok(errs.some((e) => e.includes("unknown argument 'colour'")), errs.join('\n'));
    const root = projectMagic(bad, reg).spells[0]!.root!;
    assert.ok(root.role === 'carrier' && root.speed === 60, 'speed clamped to the parameter range');
    assert.ok(root.role === 'carrier' && root.children[0]!.role === 'emit' && root.children[0]!.channels[0]!.concept === P('heat'), 'modifier argument replaced by the default element');
  });

  it("macros are visible only through the declaring lexicon's lineage", () => {
    const m = withRoot('ogmr.physical', call(F('bolt')));
    assert.equal(projectMagic(m, reg).spells[0]!.root, null);
    assert.ok(validateMagic(m, reg).some((e) => e.includes('is not visible')));
  });

  it("the call's share, onset and when position the expansion", () => {
    const m = withRoot('demo.frostfire', { ...carrier({ duration: 1, children: [] }), children: [call(F('burst'), {}, { share: 0.4, onset: 0.5, when: 'end' })] });
    const kid = (projectMagic(m, reg).spells[0]!.root as { children: Array<{ share: number; onset: number; when: string }> }).children[0]!;
    assert.deepEqual([kid.share, kid.onset, kid.when], [0.4, 0.5, 'end']);
    assert.deepEqual(validateMagic(m, reg), []);
  });

  it('a macro placed deeper than it fits is truncated by projection and rejected by strict validation', () => {
    const m = withRoot('demo.frostfire', { ...carrier({ duration: 1, children: [] }), children: [call(F('volley'), {}, { when: 'end' })] });
    const errs = validateMagic(m, reg);
    assert.ok(errs.some((e) => e.includes('needs 3 levels but only 2 remain')), errs.join('\n'));
    assert.ok(validateMagic(pin(projectMagic(m, reg), reg), reg).length === 0, 'the projection is valid');
  });

  it('codecs only ever see the expansion', () => {
    const c = canonicalizeMagic(frostVolley, reg);
    assert.ok(!JSON.stringify(c).includes('"macro"'));
    const tokens = toks.encode(c.spells[0]!, c.lexicon);
    assert.deepEqual(toks.encode(toks.decode(tokens, 'demo.frostfire'), 'demo.frostfire'), tokens, 'token stream is a fixed point');
    const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));
    const back = codec.decode(codec.encode(c.spells[0]!, c.lexicon), 'demo.frostfire');
    assert.equal(back.root!.role, 'carrier');
  });

  it('a macro is part of its lexicon: changing a body changes the pinned hash', () => {
    const hashOf = (lex: Lexicon) => new LexiconRegistry().add(physical).add(lex).hash(lex.id)!;
    const edited = structuredClone(frostfire);
    (edited.macros![0]!.body as { falloff: number }).falloff = 2;
    assert.equal(hashOf(frostfire), reg.hash('demo.frostfire'));
    assert.notEqual(hashOf(edited), hashOf(frostfire));
    // So a magic pinned to the old lexicon is refused rather than silently running the new body.
    assert.ok(validateMagic({ ...frostVolley, pins: { 'demo.frostfire': hashOf(edited) } }, reg).some((e) => e.includes('pin mismatch')));
  });
});

describe('macro declaration rules (R8) are enforced at registration', () => {
  it('accepts a well-formed macro', () => {
    assert.deepEqual(register([macro('spark', { ...leaf, radius: param('r') }, { r: { type: 'number', min: 0.1, max: 2, default: 1 } })]), []);
  });

  it('non-recursive by construction: a body may call only earlier macros or ancestors\' macros', () => {
    const self = register([macro('loop', hub([{ role: 'macro', macro: 'loop' }]))]);
    assert.ok(self.some((e) => e.includes('not callable here')), self.join('\n'));
    const forward = register([macro('a', hub([{ role: 'macro', macro: 'b' }])), macro('b', leaf)]);
    assert.ok(forward.some((e) => e.includes("'b' is not callable here")), forward.join('\n'));
    const ancestor = register([macro('twin', hub([{ role: 'macro', macro: F('burst'), share: 0.5 }, { role: 'macro', macro: F('burst'), share: 0.5 }]))]);
    assert.deepEqual(ancestor, []);
  });

  it('parameters are typed and bounded, and bindings must match their field', () => {
    assert.ok(register([macro('m', leaf, { x: { type: 'number', min: 0, max: Infinity, default: 1 } } as never)]).some((e) => e.includes('bounded')));
    assert.ok(register([macro('m', { ...leaf, radius: param('nope') })]).some((e) => e.includes("unknown parameter 'nope'")));
    const kinds = register([macro('m', { ...leaf, channels: [{ concept: param('c'), weight: 1, value: 1 }] }, { c: { type: 'concept', kinds: ['modifier'], default: P('gravity') } })]);
    assert.ok(kinds.some((e) => e.includes('allows modifier but this field takes quantity|substance')), kinds.join('\n'));
    const asNumber = register([macro('m', { ...leaf, radius: param('c') }, { c: { type: 'concept', kinds: ['quantity'], default: P('heat') } })]);
    assert.ok(asNumber.some((e) => e.includes('where a number is expected')));
  });

  it('macros are context-free: no relays, and the root takes share/onset/when from the call', () => {
    assert.ok(register([macro('m', hub([{ role: 'relay', share: 1, onset: 0, when: 'end', targets: [{ spell: 1, weight: 1 }] }]))]).some((e) => e.includes('cannot contain relays')));
    assert.ok(register([macro('m', { ...leaf, share: 0.5 })]).some((e) => e.includes("takes 'share' from the call")));
  });

  it('a body must fit in a spell', () => {
    const deep = register([macro('m', hub([{ role: 'macro', macro: F('volley') }]))]);
    assert.ok(deep.some((e) => e.includes('expands to 4 levels')), deep.join('\n'));
  });

  it('with default arguments a body must already be in projected form', () => {
    const errs = register([macro('m', { ...leaf, radius: 100 })]);
    assert.ok(errs.some((e) => e.includes('not in projected form') && e.includes('radius')), errs.join('\n'));
    // A rejected lexicon leaves the registry untouched.
    const r = makeRegistry();
    assert.throws(() => r.add({ format: 'ogmr-lexicon/0.5', id: 'test.bad', version: '1', extends: ['demo.frostfire'], concepts: [], macros: [macro('m', { ...leaf, radius: 100 })] } as unknown as Lexicon));
    assert.equal(r.has('test.bad'), false);
    assert.equal(r.macro('test.bad:m'), undefined);
  });
});
