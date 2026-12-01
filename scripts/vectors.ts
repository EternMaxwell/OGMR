/**
 * Generates the published test vectors in spec/vectors/ from the reference implementation.
 *
 *   npm run vectors          (writes spec/vectors/*.json)
 *
 * test/vectors.test.ts rebuilds them in memory and compares, so the files always describe what
 * this implementation does. Another implementation conforms when it reproduces them: exactly for
 * strings, booleans and structure, and within a relative 1e-9 for numbers (spec §1.3).
 */
import { mkdirSync, writeFileSync } from 'node:fs';
import { call, carrier, ch, emit, magic, react, spell } from '../src/format/build.ts';
import { canonicalizeMagic, magicHash } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec, VOCAB_SIZE } from '../src/format/codec/tokens.ts';
import { validateLexicon } from '../src/format/lexicon.ts';
import { projectMagic, spellLexicon } from '../src/format/magic.ts';
import { resolveDelivery, resolveSensing } from '../src/format/resolve.ts';
import { BRIDGE_FORMAT, FORMAT, LEXICON_FORMAT, TENSOR_FORMAT, TOKEN_FORMAT } from '../src/format/spec.ts';
import type { Lexicon, Magic } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { ReferenceAdapter, type ReferenceOptions } from '../src/performer/reference.ts';
import { canonicalJson, sha256 } from '../src/util/hash.ts';
import { r12 } from '../src/util/math.ts';
import { frostfire, makeRegistry, voxel } from '../fixtures/lexicons.ts';
import { converge, firebolt, frostNova, frostVolley, phased, voxelBlast, ward } from '../fixtures/spells.ts';
import { physical } from '../lexicons/physical.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const F = (n: string): string => `demo.frostfire:${n}`;
const V = (n: string): string => `demo.voxel:${n}`;

/** Round every number to 12 significant digits (the canonical precision). */
function round<T>(x: T): T {
  if (typeof x === 'number') return r12(x) as T;
  if (Array.isArray(x)) return x.map(round) as T;
  if (x && typeof x === 'object') return Object.fromEntries(Object.entries(x).filter(([, v]) => v !== undefined).map(([k, v]) => [k, round(v)])) as T;
  return x;
}

export function buildVectors(): Record<string, unknown> {
  const reg = makeRegistry();
  const space = new ConceptSpace(reg, 'ogmr.physical');
  const tensor = new TensorCodec(space);
  const tokens = new TokenCodec(space);
  const formats = { magic: FORMAT, lexicon: LEXICON_FORMAT, bridge: BRIDGE_FORMAT, tensor: TENSOR_FORMAT, tokens: TOKEN_FORMAT };
  const registry = { lexicons: ['ogmr.physical', 'demo.frostfire', 'demo.voxel'], bridges: ['demo.voxel-to-physical'], note: 'lexicons/physical.ts and fixtures/lexicons.ts, registered in this order' };
  const head = (about: string): Record<string, unknown> => ({ about, formats, registry });
  const fixtures: Record<string, unknown> = { firebolt, ward, phased, converge: converge(), convergeEach: converge('each'), frostNova, voxelBlast, frostVolley };

  // ---- canonical JSON ---------------------------------------------------------------------
  const values: unknown[] = [
    0, 1, -1, 2.5, 0.1 + 0.2, 1 / 3, -1 / 3, 123456789012345, 9007199254740992, 1e21, 1e-7, 1.5e-7, 0.00000123456789012345, 6.02214076e23, -0.000999999999999,
    'plain', 'quote " and \\ backslash', 'line\nbreak\ttab', '\u0001 control', 'é ü ß', '😀 non-BMP', '',
    true, false, null, [], {}, [3, 1, 2], { b: 1, a: 2, B: 3, é: 4, _: 5, aa: 6 }, { nested: { z: [1, { y: 2, x: 1 }], a: null } },
  ];
  const canonicalJsonVectors = { ...head('canonicalJson(value) and sha256 of its UTF-8 bytes (§2.1)'), cases: values.map((value) => ({ value, text: canonicalJson(value), sha256: sha256(canonicalJson(value)) })) };

  // ---- lexicons ---------------------------------------------------------------------------
  const bad = (name: string, rule: string, lex: unknown) => ({ name, rule, input: lex, valid: validateLexicon(lex, reg).length === 0 });
  const base = (concepts: unknown[], extra: Record<string, unknown> = {}) => ({ format: LEXICON_FORMAT, id: 'test.bad', version: '1', extends: ['ogmr.physical'], concepts, ...extra });
  const q = (name: string, extra: Record<string, unknown> = {}) => ({ kind: 'quantity', name, dim: { A: 1 }, algebra: 'additive', signed: false, vector: false, support: 'any', cost: 1, ...extra });
  const lexiconVectors = {
    ...head('Lexicon normalisation and content hash (§3.6); invalid lexicons must be rejected (§3)'),
    valid: [physical, frostfire, voxel].map((lex: Lexicon) => ({ input: lex, normalized: reg.get(lex.id), hash: reg.hash(lex.id) })),
    invalid: [
      bad('a new kind', 'R1', base([{ ...q('a'), kind: 'spellword' }])),
      bad('missing cost', 'R5', base([q('a', { cost: 0 })])),
      bad('saturating without bounds', 'R3', base([q('a', { algebra: 'saturating' })])),
      bad('degrade weights above 1', 'R6', base([q('a', { degrade: [{ to: P('heat'), weight: 0.7 }, { to: P('kinetic'), weight: 0.6 }] })])),
      bad('refines across kinds', 'R6', base([q('a', { refines: { parent: P('gravity') } })])),
      bad('relation cycle', 'R6', base([q('a', { refines: { parent: 'b' } }), q('b', { degrade: [{ to: 'a', weight: 1 }] })])),
      bad('emulation onto an unsigned scalar', 'R10', base([{ kind: 'modifier', name: 'm', algebra: 'offset', neutral: 0, bounds: [-1, 1], support: 'any', cost: 1, emulate: [{ to: P('radiance'), weight: 0.5, dir: [1, 0, 0, 0] }] }])),
      bad('unknown field', '§3.1', base([q('a', { colour: 'red' })])),
      bad('recursive macro', 'M2', base([], { macros: [{ name: 'loop', params: {}, body: { role: 'carrier', duration: 1, speed: 0, yaw: 0, pitch: 0, spread: 0, count: 1, gravityScale: 1, bodyRadius: 0.1, children: [{ role: 'macro', macro: 'loop' }] } }] })),
      bad('macro with a relay', 'M5', base([], { macros: [{ name: 'm', params: {}, body: { role: 'relay', targets: [] } }] })),
    ],
  };

  // ---- resolution -------------------------------------------------------------------------
  const worlds: Array<{ name: string; grounded: string[]; gravity: [number, number, number] }> = [
    { name: 'root', grounded: reg.visible('ogmr.physical').filter((r) => reg.energetic(r)), gravity: [0, 0, -9.81] },
    { name: 'reference', grounded: [P('heat'), P('kinetic'), P('cohesion'), P('gravity')], gravity: [0, 0, -9.81] },
    { name: 'kinetic only', grounded: [P('kinetic')], gravity: [0, 0, -9.81] },
    { name: 'kinetic only, no gravity', grounded: [P('kinetic')], gravity: [0, 0, 0] },
    { name: 'frostfire statuses', grounded: [F('burn'), F('frost'), F('vigor'), F('fear'), P('kinetic'), P('cohesion'), F('haste')], gravity: [0, 0, 0] },
    { name: 'nothing', grounded: [], gravity: [0, 0, 0] },
  ];
  const concepts = reg.allConcepts().filter((c) => c.decl.kind !== 'predicate').map((c) => c.ref);
  const resolutionVectors = {
    ...head('Delivery resolution with R10 emulation enabled (§4.1-4.2) and sensing resolution (§4.3)'),
    delivery: worlds.map((w) => ({ world: w.name, grounded: w.grounded, gravity: w.gravity, routes: Object.fromEntries(concepts.map((c) => [c, round(resolveDelivery(reg, c, w.grounded, { emulate: { gravity: w.gravity } }))])) })),
    sensing: [[P('kinetic')], [P('heat')], [F('burn'), P('kinetic')], [V('thermal'), V('force')], [P('cohesion')], [P('heat'), P('kinetic'), P('cohesion')]].map((sensed) => ({
      sensed,
      routes: Object.fromEntries(concepts.filter((c) => reg.kindOf(c) === 'quantity').map((c) => [c, round(resolveSensing(reg, c, sensed))])),
    })),
  };

  // ---- projection and canonical form ------------------------------------------------------
  const projectionInputs: Record<string, unknown> = {
    'not an object': 42,
    'unknown lexicon': { lexicon: 'nope', spells: [{ root: { role: 'emit' } }] },
    'defaults and clamping': { lexicon: 'ogmr.physical', entry: [NaN, 3], spells: [{ root: { role: 'carrier', count: 1e9, speed: -5, yaw: 9, children: [{ role: 'emit', channels: [{ concept: P('heat'), weight: 99, value: -1 }] }] } }] },
    'duplicate channels merge; unsigned values become +1': { lexicon: 'ogmr.physical', entry: [1], spells: [{ root: { role: 'emit', channels: [{ concept: P('kinetic'), weight: 0.2, value: -1 }, { concept: P('kinetic'), weight: 0.3 }, { concept: P('heat'), weight: 0.2, value: -1 }] } }] },
    'soft channel cap': { lexicon: 'ogmr.physical', entry: [1], spells: [{ root: { role: 'emit', channels: [P('heat'), P('kinetic'), P('cohesion'), P('radiance')].map((concept, i) => ({ concept, weight: [0.4, 0.3, 0.2, 0.1][i], value: 1 })) } }] },
    'children beyond depth 3 and branching 4 are dropped': { lexicon: 'ogmr.physical', entry: [1], spells: [{ root: { role: 'carrier', children: [{ role: 'carrier', children: [{ role: 'carrier', children: [{ role: 'emit', channels: [{ concept: P('heat'), weight: 1 }] }] }] }, ...Array.from({ length: 5 }, (_, k) => ({ role: 'emit', share: 0.1 * (k + 1), channels: [{ concept: P('heat'), weight: 1 }] }))] } }] },
    'inline relay targets become links; links must point forward': { lexicon: 'ogmr.physical', entry: [1, 0], spells: [{ root: { role: 'relay', targets: [{ spell: 0, weight: 1 }, { spell: 1, weight: 0.5 }, { spell: 1, weight: 0.25 }, { spell: 9, weight: 1 }] } }, { root: { role: 'emit', channels: [{ concept: P('heat'), weight: 1 }] } }] },
    'explicit links: ports, duplicates merged, sums capped, bad links dropped': {
      lexicon: 'ogmr.physical', entry: [1, 0, 0],
      spells: [{ root: { role: 'carrier', children: [{ role: 'relay', port: 7 }, { role: 'relay', port: 7 }] } }, { root: { role: 'emit', channels: [{ concept: P('heat'), weight: 1 }] } }, { root: { role: 'emit', channels: [{ concept: P('kinetic'), weight: 1 }] } }],
      links: [{ from: { spell: 0, port: 7 }, to: 1, weight: 0.6 }, { from: { spell: 0, port: 7 }, to: 1, weight: 0.3 }, { from: { spell: 0, port: 7 }, to: 2, weight: 0.4 }, { from: { spell: 0, port: 0 }, to: 2, weight: 1 }, { from: { spell: 0, port: 3 }, to: 1, weight: 1 }, { from: { spell: 1, port: 0 }, to: 0, weight: 1 }],
    },
    'no structural limit: a chain of 12 spells and a fan-out to 10': {
      lexicon: 'ogmr.physical', entry: [1, ...Array.from({ length: 21 }, () => 0)],
      spells: Array.from({ length: 22 }, (_, i) => ({ root: i < 11 ? { role: 'carrier', speed: 5, duration: 0.1, children: [{ role: 'relay', when: 'end' }] } : { role: 'emit', channels: [{ concept: P('heat'), weight: 1 }] } })),
      links: [...Array.from({ length: 11 }, (_, i) => ({ from: { spell: i, port: 0 }, to: i + 1, weight: i < 10 ? 1 : 0.1 })), ...Array.from({ length: 10 }, (_, k) => ({ from: { spell: 10, port: 0 }, to: 12 + k, weight: 0.09 }))],
    },
    'macro call with bad arguments': { lexicon: 'demo.frostfire', entry: [1], spells: [{ root: call(F('bolt'), { speed: 500, element: P('gravity'), colour: 3 } as never) }] },
    'macro called where it does not fit': { lexicon: 'demo.frostfire', entry: [1], spells: [{ root: { role: 'carrier', children: [call(F('volley'), {}, { when: 'end' })] } }] },
    'a spell in another lexicon family sees only the concepts of its own lexicon': {
      lexicon: 'ogmr.physical', entry: [0.5, 0.5],
      spells: [
        { lexicon: 'demo.voxel', root: { role: 'emit', channels: [{ concept: V('breakage'), weight: 0.6 }, { concept: P('heat'), weight: 0.4 }] } },
        { lexicon: 'ogmr.physical', root: { role: 'emit', channels: [{ concept: V('thermal'), weight: 0.5 }, { concept: P('heat'), weight: 0.5 }] } },
      ],
    },
    'macro not visible from the lexicon': { lexicon: 'ogmr.physical', entry: [1], spells: [{ root: call(F('bolt')) }] },
  };
  const projectionVectors = { ...head('projectMagic(input) (§5); the output is always a valid magic'), cases: Object.entries(projectionInputs).map(([name, input]) => ({ name, input, projected: round(projectMagic(input, reg)) })) };
  // Graph cases: pruning, and pairs of inputs that number the same graph differently (`sameAs`):
  // each pair must canonicalise to the same magic and hash.
  const emitOf = (c: string, o: Record<string, unknown> = {}) => ({ root: { role: 'emit', channels: [{ concept: P(c), weight: 1 }] }, ...o });
  const hopOf = (ports: number[]) => ({ root: { role: 'carrier', speed: 5, duration: 0.1, children: ports.map((port) => ({ role: 'relay', when: 'end', port, share: 1 / ports.length })) } });
  const twinsOf = (ports: [number, number]) => ({ root: { role: 'carrier', speed: 5, duration: 0.1, children: ports.map((port) => ({ role: 'carrier', speed: 2, duration: 0.1, children: [{ role: 'relay', when: 'end', port }] })) } });
  const L = (spell: number, port: number, to: number, weight = 1) => ({ from: { spell, port }, to, weight });
  const graphInputs: Array<[string, unknown, string?]> = [
    ['graph: a fork into heat and kinetic (numbering A)', { lexicon: 'ogmr.physical', entry: [1, 0, 0], spells: [hopOf([0, 1]), emitOf('heat'), emitOf('kinetic')], links: [L(0, 0, 1), L(0, 1, 2)] }],
    ['graph: a fork into heat and kinetic (numbering B)', { lexicon: 'ogmr.physical', entry: [1, 0, 0], spells: [hopOf([1, 0]), emitOf('kinetic'), emitOf('heat')], links: [L(0, 0, 2), L(0, 1, 1)] }, 'graph: a fork into heat and kinetic (numbering A)'],
    ['graph: identical relays wired differently (numbering A)', {
      lexicon: 'ogmr.physical', entry: [0.5, 0.5, 0, 0, 0],
      spells: [emitOf('kinetic', { join: 'all' }), twinsOf([0, 1]), emitOf('kinetic', { join: 'all' }), emitOf('kinetic'), emitOf('kinetic')],
      links: [L(1, 0, 4, 0.25), L(1, 1, 2, 0.25), L(1, 1, 3, 0.25)],
    }],
    ['graph: identical relays wired differently (numbering B)', {
      lexicon: 'ogmr.physical', entry: [0.5, 0.5, 0, 0, 0],
      spells: [twinsOf([1, 0]), emitOf('kinetic', { join: 'all' }), emitOf('kinetic'), emitOf('kinetic'), emitOf('kinetic', { join: 'all' })],
      links: [L(0, 1, 2, 0.25), L(0, 0, 3, 0.25), L(0, 0, 4, 0.25)],
    }, 'graph: identical relays wired differently (numbering A)'],
    ['graph: two families, physical first', { lexicon: 'ogmr.physical', entry: [0.3, 0.7], spells: [emitOf('heat'), { lexicon: 'demo.voxel', root: { role: 'emit', channels: [{ concept: V('breakage'), weight: 1 }] } }] }],
    ['graph: two families, voxel first', { lexicon: 'demo.voxel', entry: [0.7, 0.3], spells: [{ root: { role: 'emit', channels: [{ concept: V('breakage'), weight: 1 }] } }, { ...emitOf('heat'), lexicon: 'ogmr.physical' }] }, 'graph: two families, physical first'],
    ['graph: a dead tail prunes the whole chain back', { lexicon: 'ogmr.physical', entry: [1, 0, 0, 0, 0, 0], spells: [hopOf([0]), hopOf([0]), hopOf([0]), hopOf([0]), hopOf([0]), { root: null }], links: [0, 1, 2, 3, 4].map((i) => L(i, 0, i + 1)) }],
    ['graph: an unfed spell feeds nothing', { lexicon: 'ogmr.physical', entry: [1, 0, 0, 0], spells: [emitOf('heat'), hopOf([0]), emitOf('kinetic'), emitOf('cohesion')], links: [L(1, 0, 2)] }],
  ];
  const canonicalVectors = {
    ...head('canonicalizeMagic(input) and magicHash (§6); a case with `sameAs` numbers the same graph as that case and has the same canonical form'),
    cases: [
      ...Object.entries(fixtures).map(([name, input]) => {
        const c = canonicalizeMagic(input, reg);
        return { name, input, canonical: c, hash: magicHash(c) };
      }),
      ...graphInputs.map(([name, input, sameAs]) => {
        const c = canonicalizeMagic(input, reg);
        return { name, ...(sameAs ? { sameAs } : {}), input, canonical: c, hash: magicHash(c) };
      }),
    ],
  };

  // ---- codecs -----------------------------------------------------------------------------
  const lexicons = ['ogmr.physical', 'demo.frostfire', 'demo.voxel'];
  // The codecs' unit is the spell: one case per spell of each fixture's canonical magic.
  const fixtureSpells = Object.entries(fixtures).flatMap(([name, input]) => {
    const c = canonicalizeMagic(input, reg);
    return c.spells.map((spell, i) => ({ name: c.spells.length > 1 ? `${name} (spell ${i})` : name, lexicon: spellLexicon(c, i), spell }));
  });
  const tokenVectors = {
    ...head('TokenCodec with root ogmr.physical (§8): encode(spell, lexicon) and decode(tokens, lexicon) under each lexicon of the family'),
    root: 'ogmr.physical', rootHash: reg.hash('ogmr.physical'), vocabSize: VOCAB_SIZE,
    cases: fixtureSpells.map(({ name, lexicon, spell }) => {
      const t = tokens.encode(spell, lexicon);
      return { name, lexicon, spell, tokens: t, decoded: Object.fromEntries(lexicons.map((l) => [l, tokens.decode(t, l)])) };
    }),
  };
  const empty = tensor.encode({ root: null, join: 'each', window: 1 }, 'ogmr.physical');
  const sparse = (x: Float64Array, from: Float64Array | null): Array<[number, number]> => {
    const out: Array<[number, number]> = [];
    x.forEach((v, i) => {
      if (from ? v !== from[i] : v !== 0) out.push([i, r12(v)]);
    });
    return out;
  };
  const tensorVectors = {
    ...head('TensorCodec with root ogmr.physical (§7): sizes, the empty spell (as [index, value] pairs that differ from 0), each fixture spell (pairs that differ from the empty spell), and decode(encode(s)) under each lexicon'),
    root: 'ogmr.physical', rootHash: reg.hash('ogmr.physical'), size: tensor.size, slotSize: tensor.slotSize, descriptorSize: space.dim,
    empty: sparse(empty, null),
    cases: fixtureSpells.map(({ name, lexicon, spell }) => {
      const x = tensor.encode(spell, lexicon);
      return { name, lexicon, encoded: sparse(x, empty), decoded: Object.fromEntries(lexicons.map((l) => [l, round(tensor.decode(x, l))])) };
    }),
  };

  // ---- Performer --------------------------------------------------------------------------
  const burst = (when: 'contact' | 'expire' | 'end') => emit({ when, share: 0.4, radius: 1, channels: [ch(P('kinetic'), 1)] });
  const scenario = (name: string, m: unknown, opts: ReferenceOptions = {}, budget = 1000) => {
    const ad = new ReferenceAdapter(opts);
    const events: PerformerEvent[] = [];
    const p = new Performer({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
    const cast = { origin: [0, 0, 1] as [number, number, number], forward: [1, 0, 0] as [number, number, number], normal: [0, 0, 1] as [number, number, number], budget };
    const run = p.perform(m, cast);
    const dt = 1 / 30;
    let ticks = 0;
    while (!run.done && ticks < 30 * 25) {
      p.tick(dt);
      ticks++;
    }
    return round({
      name, magic: canonicalizeMagic(m, reg), adapter: { wallX: ad.wallX, sensed: ad.sensed, absorb: ad.absorb, bodies: ad.bodies, subjectSensed: ad.subjectSensed, sourcePos: ad.sourcePos }, cast, dt, ticks,
      expected: {
        done: run.done, t: run.t,
        delivered: Object.fromEntries([...run.ledger.delivered].sort()), dissipated: Object.fromEntries([...run.ledger.dissipated].sort()),
        stats: run.stats,
        events: events.map((e) => ({ t: e.t, type: e.type, spell: e.spell, role: e.role, energy: e.energy, pos: e.pos, detail: e.detail, ...(e.from ? { from: e.from } : {}) })),
        calls: ad.log,
      },
    });
  };
  const performerVectors = {
    ...head('Performer runs against the reference adapter (§9, Appendix B): ledger, stats, the full event list and the adapter call log'),
    scenarios: [
      scenario('firebolt hits the wall at x = 10', firebolt),
      scenario('ward, sensed value far above the threshold', ward, { sensed: 100 }, 10),
      scenario('ward, sensed value mid-band (strength 0.5)', ward, { sensed: 22.5 }, 10),
      scenario('ward, nothing sensed', ward, { sensed: 0 }, 10),
      scenario('phased: timed modifier and emissions', phased),
      scenario("converge, 'all' join in time", converge('all')),
      scenario("converge, 'all' join with a late partner (fading pool)", converge('all', 0.2, 0.6)),
      scenario('frostNova (frostfire lexicon): refinement and dissipation', frostNova),
      scenario('voxelBlast: bridge routes', voxelBlast),
      scenario('frostVolley: macro expansion', frostVolley),
      scenario('a single instant emission', magic('ogmr.physical', [spell(emit({ radius: 2, channels: [ch(P('heat'), 0.5), ch(P('kinetic'), 0.5)] }))])),
      // Format 0.3 carrier features, against the reference world's planes and bodies.
      scenario('bounce off the ground, end on the wall, contact payload at both', magic('ogmr.physical', [spell(carrier({ speed: 20, duration: 2, pitch: -Math.PI / 6, children: [burst('contact'), burst('expire')], modifiers: [motion.gravity(0), motion.bounce(1)], perContact: 1 / (1 + 1) }))])),
      scenario('pierce one body, end on the next', magic('ogmr.physical', [spell(carrier({ speed: 20, duration: 2, children: [burst('contact')], modifiers: [motion.gravity(0), motion.pierce(1)], perContact: 1 / (1 + 1) }))]), { bodies: [{ id: 1, center: [4, 0, 1], radius: 0.5 }, { id: 2, center: [7, 0, 1], radius: 0.5 }] }),
      scenario('home on a creature off the line of flight', magic('ogmr.physical', [spell(carrier({ speed: 20, duration: 2, children: [burst('contact')], modifiers: [motion.gravity(0), motion.homing(3)] }))]), { bodies: [{ id: 9, center: [8, 4, 1], radius: 0.6 }] }),
      scenario('boomerang back toward the caster', magic('ogmr.physical', [spell(carrier({ speed: 20, duration: 3, children: [burst('end')], modifiers: [motion.gravity(0), motion.recall(4)] }))]), { sourcePos: [0, 0, 1] }),
      scenario('accelerate under negative gravity, payload on expiry only', magic('ogmr.physical', [spell(carrier({ speed: 10, duration: 0.5, children: [burst('expire'), burst('contact')], modifiers: [motion.gravity(-1), motion.thrust(1.5)] }))])),
      scenario('a growing emission', magic('ogmr.physical', [spell(emit({ duration: 1, radius: 2, growth: 4, channels: [ch(P('kinetic'), 1)] }))])),
      scenario('crit on a wet struck body (the subject is sensed)', magic('ogmr.physical', [spell(carrier({ speed: 20, duration: 2, children: [burst('contact'), react({ when: 'contact', share: 0.4, trigger: 'sense', sensor: P('liquid'), threshold: 0.5, duration: 0, children: [emit({ radius: 1.25, channels: [ch(P('cohesion'), 1, -1)] })] })], modifiers: [motion.gravity(0)] }))]), { bodies: [{ id: 1, center: [5, 0, 1], radius: 0.5 }], subjectSensed: { 1: 5 } }),
      scenario('carrier modifiers on a simulated carrier are unsupported', magic('ogmr.physical', [spell(carrier({ speed: 20, duration: 2, modifiers: [motion.gravity(0), ch(P('drag'), 0.2, 0.5)], children: [burst('contact')] }))])),
    ],
  };

  return {
    'canonical-json.json': canonicalJsonVectors,
    'lexicons.json': lexiconVectors,
    'resolution.json': resolutionVectors,
    'projection.json': projectionVectors,
    'canonical.json': canonicalVectors,
    'tokens.json': tokenVectors,
    'tensor.json': tensorVectors,
    'performer.json': performerVectors,
  };
}

/** Stable JSON for the files: 2-space indentation, keys in insertion order. */
export const serialise = (v: unknown): string => `${JSON.stringify(v, null, 1)}\n`;

if (import.meta.main) {
  const dir = new URL('../spec/vectors/', import.meta.url);
  mkdirSync(dir, { recursive: true });
  for (const [name, v] of Object.entries(buildVectors())) {
    writeFileSync(new URL(name, dir), serialise(v));
    console.log(`wrote spec/vectors/${name}`);
  }
}
