/**
 * Generates the published conformance test vectors in `spec/vectors/` from the reference
 * `ogmr/0.8` (0013) implementation.
 *
 *   npm run vectors          (writes spec/vectors/*.json)
 *
 * `test/vectors.test.ts` rebuilds them in memory and compares byte-for-byte.
 */
import { mkdirSync, writeFileSync } from 'node:fs';
import { call, ch, edge, emit, gate, inst, leafSpell, link, magic, modulate, port, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic, magicHash } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec, VOCAB_SIZE } from '../src/format/codec/tokens.ts';
import { validateLexicon } from '../src/format/lexicon.ts';
import { defLexicon, projectMagic } from '../src/format/magic.ts';
import { resolveDelivery, resolveScope, resolveSensing } from '../src/format/resolve.ts';
import { BRIDGE_FORMAT, FORMAT, LEXICON_FORMAT, TENSOR_FORMAT, TOKEN_FORMAT } from '../src/format/spec.ts';
import type { Lexicon } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { canonicalJson, sha256 } from '../src/util/hash.ts';
import { r12 } from '../src/util/math.ts';
import { frostfire, makeRegistry, mixture, mixtureToPhysical, physicalToVoxel, voxel, voxelToPhysical } from '../fixtures/lexicons.ts';
import { bloodlineHex, converge, firebolt, frostNova, frostVolley, phased, rumorWave, threeWorldChain, voxelBlast, ward } from '../fixtures/spells.ts';
import { wandLexicon } from '../examples/wand/lexicon.ts';
import { motion } from '../kits/physical-carriers.ts';
import { ReferenceAdapter, type ReferenceOptions } from '../kits/reference.ts';
import { makeSpatialLocus, spatial, type SpatialLocus } from '../kits/spatial.ts';
import { occult, occultToPhysical, occultToSocial, physicalToOccult, socialToOccult } from '../lexicons/occult.ts';
import { physical } from '../lexicons/physical.ts';
import { social } from '../lexicons/social.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const F = (n: string): string => `demo.frostfire:${n}`;
const V = (n: string): string => `demo.voxel:${n}`;

function round<T>(x: T): T {
  if (typeof x === 'number') return r12(x) as T;
  if (Array.isArray(x)) return x.map(round) as T;
  if (x && typeof x === 'object') {
    return Object.fromEntries(Object.entries(x).filter(([, v]) => v !== undefined).map(([k, v]) => [k, round(v)])) as T;
  }
  return x;
}

export function buildVectors(): Record<string, unknown> {
  const reg = makeRegistry();
  const space = new ConceptSpace(reg, 'ogmr.physical');
  const tensor = new TensorCodec(space);
  const tokens = new TokenCodec(space);
  const formats = { magic: FORMAT, lexicon: LEXICON_FORMAT, bridge: BRIDGE_FORMAT, tensor: TENSOR_FORMAT, tokens: TOKEN_FORMAT };
  const allLexicons: Lexicon[] = [physical, frostfire, voxel, wandLexicon, mixture, social, occult];
  const allBridges = [voxelToPhysical, physicalToVoxel, mixtureToPhysical, occultToSocial, socialToOccult, occultToPhysical, physicalToOccult];
  const registry = {
    lexicons: allLexicons.map((l) => l.id),
    bridges: allBridges.map((b) => b.id),
    note: 'self-contained JSON copies of all lexicons and bridges are included in lexicons.json',
  };
  const head = (about: string): Record<string, unknown> => ({ about, formats, registry });
  const fixtures: Record<string, unknown> = {
    firebolt, ward, phased, converge: converge(), convergeEach: converge('each'),
    frostNova, voxelBlast, frostVolley, rumorWave, bloodlineHex, threeWorldChain,
  };

  // ---- canonical JSON ----
  const values: unknown[] = [
    0, 1, -1, 2.5, 0.1 + 0.2, 1 / 3, -1 / 3, 123456789012345, 9007199254740992, 1e21, 1e-7, 1.5e-7, 0.00000123456789012345, 6.02214076e23, -0.000999999999999,
    'plain', 'quote " and \\ backslash', 'line\nbreak\ttab', '\u0001 control', 'é ü ß', '😀 non-BMP', '',
    true, false, null, [], {}, [3, 1, 2], { b: 1, a: 2, B: 3, é: 4, _: 5, aa: 6 }, { nested: { z: [1, { y: 2, x: 1 }], a: null } },
  ];
  const canonicalJsonVectors = {
    ...head('canonicalJson(value) and sha256 of its UTF-8 bytes'),
    cases: values.map((value) => ({ value, text: canonicalJson(value), sha256: sha256(canonicalJson(value)) })),
  };

  // ---- lexicons (3-kind ogmr-lexicon/0.7) ----
  const bad = (name: string, rule: string, lex: unknown) => ({ name, rule, input: lex, valid: validateLexicon(lex, reg).length === 0 });
  const base = (concepts: unknown[], extra: Record<string, unknown> = {}) => ({
    format: LEXICON_FORMAT, id: 'test.bad', version: '1', extends: ['ogmr.physical'], concepts, ...extra,
  });
  const sig = (name: string, extra: Record<string, unknown> = {}) => ({ kind: 'signal', name, cost: 1, ...extra });
  const lexiconVectors = {
    ...head('Lexicon normalisation and content hash (ogmr-lexicon/0.7), full bridge table, and invalid lexicon rejections'),
    valid: allLexicons.map((lex: Lexicon) => ({
      input: lex, normalized: reg.get(lex.id), hash: reg.hash(lex.id),
    })),
    bridges: allBridges,
    invalid: [
      bad('a new kind', 'R1', base([{ ...sig('a'), kind: 'spellword' }])),
      bad('removed kind predicate', 'R1', base([{ kind: 'predicate', name: 'burning', of: P('heat'), threshold: 5, above: true }])),
      bad('missing cost', 'R5', base([sig('a', { cost: 0 })])),
      bad('modulation neutral outside bounds', 'R3', base([{ kind: 'modulation', name: 'm', algebra: 'offset', neutral: 5, bounds: [0, 2], cost: 1 }])),
      bad('degrade weights above 1', 'R6', base([sig('a', { degrade: [{ to: P('heat'), weight: 0.7 }, { to: P('kinetic'), weight: 0.6 }] })])),
      bad('refines across kinds', 'R6', base([sig('a', { refines: { parent: P('gravity') } })])),
      bad('relation cycle', 'R6', base([sig('a', { refines: { parent: 'b' } }), sig('b', { degrade: [{ to: 'a', weight: 1 }] })])),
      bad('unknown field', '§3.1', base([sig('a', { colour: 'red' })])),
      bad('scope inherited params exceed 6', 'R7', base([{
        kind: 'scope', name: 'too-big', refines: { parent: P('ballistic') },
        params: { extra: { min: 0, max: 1, default: 0 } },
      }])),
      bad('recursive macro', 'M2', base([], { macros: [{ name: 'loop', params: {}, body: { nodes: [{ role: 'macro', macro: 'loop' }], entry: [1], edges: [] } }] })),
      bad('macro with a port', 'M5', base([], { macros: [{ name: 'm', params: {}, body: { role: 'port', port: 0 } }] })),
    ],
  };

  // ---- resolution (delivery, sensing, and scopes) ----
  const worlds: Array<{ name: string; grounded: string[]; scopes: string[] }> = [
    { name: 'root', grounded: reg.visible('ogmr.physical').filter((r) => reg.flux(r) !== undefined), scopes: reg.visible('ogmr.physical').filter((r) => reg.kindOf(r) === 'scope') },
    { name: 'reference', grounded: [P('heat'), P('kinetic'), P('cohesion'), P('gravity')], scopes: [P('sphere'), P('cone'), P('ballistic')] },
    { name: 'frostfire', grounded: [F('burn'), F('frost'), F('vigor'), F('fear'), P('kinetic'), P('cohesion'), F('haste')], scopes: [P('sphere'), P('cone'), P('ballistic')] },
    { name: 'social-0d', grounded: reg.visible('ogmr.social').filter((r) => reg.flux(r) !== undefined), scopes: reg.visible('ogmr.social').filter((r) => reg.kindOf(r) === 'scope') },
    { name: 'nothing', grounded: [], scopes: [] },
  ];
  const fluxConcepts = reg.allConcepts().filter((c) => c.decl.kind !== 'scope').map((c) => c.ref);
  const scopeConcepts = reg.allConcepts().filter((c) => c.decl.kind === 'scope').map((c) => c.ref);
  const resolutionVectors = {
    ...head('Delivery, sensing, and scope resolution (0013)'),
    delivery: worlds.map((w) => ({
      world: w.name, grounded: w.grounded,
      routes: Object.fromEntries(fluxConcepts.map((c) => [c, round(resolveDelivery(reg, c, w.grounded))])),
    })),
    sensing: [[P('kinetic')], [P('heat')], [F('burn'), P('kinetic')], [V('thermal'), V('force')], [P('cohesion')], [P('heat'), P('kinetic'), P('cohesion')]].map((sensed) => ({
      sensed,
      routes: Object.fromEntries(fluxConcepts.filter((c) => reg.kindOf(c) === 'signal').map((c) => [c, round(resolveSensing(reg, c, sensed))])),
    })),
    scopes: worlds.map((w) => ({
      world: w.name, scopes: w.scopes,
      resolved: Object.fromEntries(scopeConcepts.map((c) => [c, resolveScope(reg, c, w.scopes)])),
    })),
  };

  // ---- projection and canonical form ----
  const projectionInputs: Record<string, unknown> = {
    'not an object': 42,
    'unknown lexicon': { lexicon: 'nope', defs: [{ nodes: [{ role: 'emit' }], entry: [1], edges: [] }], instances: [inst(0)], entry: [1], links: [] },
    'defaults and clamping': {
      lexicon: 'ogmr.physical',
      defs: [{
        nodes: [
          { role: 'propagate', count: 1e9, scope: { concept: P('ballistic'), args: { speed: -5, yaw: 9 } } },
          { role: 'emit', channels: [{ concept: P('heat'), weight: 99, value: -1 }] },
        ],
        entry: [3, 0],
        edges: [{ from: 0, event: 'end', to: 1, weight: 5 }],
      }],
      instances: [inst(0)],
      entry: [NaN],
      links: [],
    },
    'duplicate channels merge; unsigned values become +1': {
      lexicon: 'ogmr.physical',
      defs: [{
        nodes: [{ role: 'emit', channels: [{ concept: P('kinetic'), weight: 0.2, value: -1 }, { concept: P('kinetic'), weight: 0.3 }, { concept: P('heat'), weight: 0.2, value: -1 }] }],
        entry: [1],
        edges: [],
      }],
      instances: [inst(0)],
      entry: [1],
      links: [],
    },
    'soft channel cap': {
      lexicon: 'ogmr.physical',
      defs: [{
        nodes: [{ role: 'emit', channels: [P('heat'), P('kinetic'), P('cohesion'), P('radiance')].map((concept, i) => ({ concept, weight: [0.4, 0.3, 0.2, 0.1][i], value: 1 })) }],
        entry: [1],
        edges: [],
      }],
      instances: [inst(0)],
      entry: [1],
      links: [],
    },
    'nodes beyond SPELL_LEAVES=4 (and SPELL_NODES=5) are dropped': {
      lexicon: 'ogmr.physical',
      defs: [{
        nodes: Array.from({ length: 10 }, () => ({ role: 'emit', channels: [{ concept: P('heat'), weight: 1 }] })),
        entry: Array.from({ length: 10 }, () => 0.1),
        edges: [],
      }],
      instances: [inst(0)],
      entry: [1],
      links: [],
    },
    'single-stage Spell keeps at most SPELL_DRIVERS=1 driver and driver->leaf edges': {
      lexicon: 'ogmr.physical',
      defs: [{
        nodes: [
          { role: 'propagate', duration: 1 },
          { role: 'gate', trigger: 'periodic', duration: 1 },
          { role: 'emit', channels: [{ concept: P('heat'), weight: 1 }] },
        ],
        entry: [1, 0, 0],
        edges: [
          { from: 0, event: 'end', to: 1, weight: 0.5 },
          { from: 0, event: 'end', to: 2, weight: 0.5 },
          { from: 1, event: 'start', to: 2, weight: 1 },
        ],
      }],
      instances: [inst(0)],
      entry: [1],
      links: [],
    },
    'explicit links: duplicate ports assigned distinct ids, duplicates merged, sums capped, backward dropped': {
      lexicon: 'ogmr.physical',
      defs: [
        { nodes: [{ role: 'propagate', duration: 1 }, { role: 'port', port: 7 }, { role: 'port', port: 7 }], entry: [1, 0, 0], edges: [{ from: 0, event: 'end', to: 1, weight: 0.5 }, { from: 0, event: 'end', to: 2, weight: 0.5 }] },
        { nodes: [{ role: 'emit', channels: [{ concept: P('heat'), weight: 1 }] }], entry: [1], edges: [] },
        { nodes: [{ role: 'emit', channels: [{ concept: P('kinetic'), weight: 1 }] }], entry: [1], edges: [] },
      ],
      instances: [inst(0), inst(1), inst(2)],
      entry: [1, 0, 0],
      links: [
        { from: { instance: 0, port: 7 }, to: 1, weight: 0.6 },
        { from: { instance: 0, port: 7 }, to: 1, weight: 0.3 },
        { from: { instance: 0, port: 7 }, to: 2, weight: 0.4 },
        { from: { instance: 0, port: 0 }, to: 2, weight: 1 },
        { from: { instance: 0, port: 3 }, to: 1, weight: 1 },
        { from: { instance: 1, port: 0 }, to: 0, weight: 1 },
      ],
    },
    'macro call with bad arguments': {
      lexicon: 'demo.frostfire',
      defs: [{ nodes: [call(F('bolt'), { speed: 500, element: P('gravity'), colour: 3 } as never)], entry: [1], edges: [] }],
      instances: [inst(0)],
      entry: [1],
      links: [],
    },
    'a def in another lexicon family sees only concepts of its own lexicon': {
      lexicon: 'ogmr.physical',
      defs: [
        { lexicon: 'demo.voxel', nodes: [{ role: 'emit', channels: [{ concept: V('breakage'), weight: 0.6 }, { concept: P('heat'), weight: 0.4 }] }], entry: [1], edges: [] },
        { lexicon: 'ogmr.physical', nodes: [{ role: 'emit', channels: [{ concept: V('thermal'), weight: 0.5 }, { concept: P('heat'), weight: 0.5 }] }], entry: [1], edges: [] },
      ],
      instances: [inst(0), inst(1)],
      entry: [0.5, 0.5],
      links: [],
    },
    'macro not visible from lexicon': {
      lexicon: 'ogmr.physical',
      defs: [{ nodes: [call(F('bolt'))], entry: [1], edges: [] }],
      instances: [inst(0)],
      entry: [1],
      links: [],
    },
  };
  const projectionVectors = {
    ...head('projectMagic(input) (ogmr/0.8); output is always a valid magic'),
    cases: Object.entries(projectionInputs).map(([name, input]) => ({ name, input, projected: round(projectMagic(input, reg)) })),
  };

  // ---- canonical form & defs deduplication ----
  const emitDef = (c: string, lex?: string) => ({
    ...(lex ? { lexicon: lex } : {}),
    nodes: [emit({ scope: spatial.sphere(1, 1), channels: [ch(c, 1)] })],
    entry: [1],
    edges: [],
  });
  const hopDef = (ports: number[]) =>
    spell(
      [propagate({ duration: 0.1, scope: spatial.ballistic({ speed: 5 }) }), ...ports.map((p) => port(p))],
      ports.map((_, k) => edge(0, 'end', k + 1, 1 / ports.length)),
    );
  const graphInputs: Array<[string, unknown, string?]> = [
    [
      'graph: fork into heat and kinetic (numbering A)',
      magic('ogmr.physical', [hopDef([0, 1]), emitDef(P('heat')), emitDef(P('kinetic'))], {
        instances: [inst(0), inst(1), inst(2)], entry: [1, 0, 0], links: [link(0, 0, 1), link(0, 1, 2)],
      }),
    ],
    [
      'graph: fork into heat and kinetic (numbering B)',
      magic('ogmr.physical', [hopDef([1, 0]), emitDef(P('kinetic')), emitDef(P('heat'))], {
        instances: [inst(0), inst(1), inst(2)], entry: [1, 0, 0], links: [link(0, 0, 2), link(0, 1, 1)],
      }),
      'graph: fork into heat and kinetic (numbering A)',
    ],
    [
      'graph: defs deduplication (duplicate defs vs shared def)',
      magic('ogmr.physical', [emitDef(P('heat')), emitDef(P('heat'))], {
        instances: [inst(0), inst(1)], entry: [0.5, 0.5], links: [],
      }),
    ],
    [
      'graph: defs deduplication (already shared def)',
      magic('ogmr.physical', [emitDef(P('heat'))], {
        instances: [inst(0), inst(0)], entry: [0.5, 0.5], links: [],
      }),
      'graph: defs deduplication (duplicate defs vs shared def)',
    ],
    [
      'graph: two families, physical first',
      magic('ogmr.physical', [emitDef(P('heat')), emitDef(V('breakage'), 'demo.voxel')], {
        instances: [inst(0), inst(1)], entry: [0.3, 0.7], links: [],
      }),
    ],
    [
      'graph: two families, voxel first',
      magic('demo.voxel', [emitDef(V('breakage')), emitDef(P('heat'), 'ogmr.physical')], {
        instances: [inst(0), inst(1)], entry: [0.7, 0.3], links: [],
      }),
      'graph: two families, physical first',
    ],
    [
      'graph: dead tail prunes chain back',
      magic('ogmr.physical', [hopDef([0]), { nodes: [], entry: [], edges: [] }], {
        instances: [inst(0), inst(0), inst(0), inst(1)],
        entry: [1, 0, 0, 0],
        links: [link(0, 0, 1), link(1, 0, 2), link(2, 0, 3)],
      }),
    ],
    [
      'graph: unfed instance pruned',
      magic('ogmr.physical', [emitDef(P('heat')), hopDef([0]), emitDef(P('kinetic'))], {
        instances: [inst(0), inst(1), inst(2)], entry: [1, 0, 0], links: [link(1, 0, 2)],
      }),
    ],
  ];
  const canonicalVectors = {
    ...head('canonicalizeMagic(input) and magicHash (ogmr/0.8)'),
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

  // ---- codecs (physical family SpellDefs) ----
  const physicalLexicons = ['ogmr.physical', 'demo.frostfire', 'demo.voxel'];
  const fixtureSpells = Object.entries(fixtures)
    .filter(([name]) => !['rumorWave', 'bloodlineHex', 'threeWorldChain'].includes(name))
    .flatMap(([name, input]) => {
      const c = canonicalizeMagic(input, reg);
      return c.defs.map((sp, i) => ({ name: c.defs.length > 1 ? `${name} (def ${i})` : name, lexicon: defLexicon(c, i), spell: sp }));
    });
  const tokenVectors = {
    ...head('TokenCodec with root ogmr.physical (ogmr-tokens/0.7)'),
    root: 'ogmr.physical', rootHash: reg.hash('ogmr.physical'), vocabSize: VOCAB_SIZE,
    cases: fixtureSpells.map(({ name, lexicon, spell: sp }) => {
      const t = tokens.encode(sp, lexicon);
      return { name, lexicon, spell: sp, tokens: t, decoded: Object.fromEntries(physicalLexicons.map((l) => [l, tokens.decode(t, l)])) };
    }),
  };
  const empty = tensor.encode({ nodes: [], entry: [], edges: [] }, 'ogmr.physical');
  const sparse = (x: Float64Array, from: Float64Array | null): Array<[number, number]> => {
    const out: Array<[number, number]> = [];
    x.forEach((v, i) => {
      if (from ? v !== from[i] : v !== 0) out.push([i, r12(v)]);
    });
    return out;
  };
  const tensorVectors = {
    ...head('TensorCodec with root ogmr.physical (ogmr-tensor/0.8)'),
    root: 'ogmr.physical', rootHash: reg.hash('ogmr.physical'), size: tensor.size, driverSize: tensor.driverSize, leafSize: tensor.leafSize, descriptorSize: space.dim,
    empty: sparse(empty, null),
    cases: fixtureSpells.map(({ name, lexicon, spell: sp }) => {
      const x = tensor.encode(sp, lexicon);
      return { name, lexicon, encoded: sparse(x, empty), decoded: Object.fromEntries(physicalLexicons.map((l) => [l, round(tensor.decode(x, l))])) };
    }),
  };

  // ---- Performer (M2+P3 on ReferenceAdapter) ----
  const burstNode = () => emit({ scope: spatial.sphere(1, 1), channels: [ch(P('kinetic'), 1)] });
  const scenario = (name: string, m: unknown, opts: ReferenceOptions = {}, budget = 1000) => {
    const ad = new ReferenceAdapter(opts);
    const events: PerformerEvent<SpatialLocus>[] = [];
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
    const cast = { locus: makeSpatialLocus([0, 0, 1], [1, 0, 0], [0, 0, 1], 3), budget };
    const run = p.perform(m, cast);
    const dt = 1 / 30;
    let ticks = 0;
    while (!run.done && ticks < 30 * 25) {
      ad.step(dt);
      p.tick(dt);
      ticks++;
    }
    return round({
      name, magic: canonicalizeMagic(m, reg),
      adapter: { wallX: ad.wallX, sensed: ad.sensed, absorb: ad.absorb, bodies: ad.bodies, subjectSensed: ad.subjectSensed, sourcePos: ad.sourcePos, carriers: ad.carriers !== null },
      cast, dt, ticks,
      expected: {
        done: run.done, t: run.t,
        delivered: Object.fromEntries([...run.ledger.delivered].sort()),
        dissipated: Object.fromEntries([...run.ledger.dissipated].sort()),
        stats: run.stats,
        events: events.map((e) => ({
          t: e.t, type: e.type, instance: e.instance, node: e.node, role: e.role, flux: e.flux,
          pos: e.locus?.pos, detail: e.detail, ...(e.from ? { from: e.from } : {}),
        })),
        calls: ad.log,
      },
    });
  };
  const performerVectors = {
    ...head('Performer runs against ReferenceAdapter (ogmr/0.8, M2+P3 billing)'),
    scenarios: [
      scenario('firebolt hits wall at x = 10', firebolt),
      scenario('ward, sensed far above threshold', ward, { sensed: 100 }, 10),
      scenario('ward, sensed mid-band (strength 0.5)', ward, { sensed: 22.5 }, 10),
      scenario('ward, nothing sensed', ward, { sensed: 0 }, 10),
      scenario('phased: M2 gravity modifier + timed emits', phased),
      scenario("converge, 'all' join in time", converge('all')),
      scenario("converge, 'all' join with late partner (fading pool)", converge('all', 0.2, 0.6)),
      scenario('frostNova: refinement and dissipation', frostNova),
      scenario('voxelBlast: bridge routes', voxelBlast),
      scenario('frostVolley: R8 flow-fragment macro expansion', frostVolley),
      scenario('single instant emission', magic('ogmr.physical', [leafSpell(emit({ scope: spatial.sphere(2, 1), channels: [ch(P('heat'), 0.5), ch(P('kinetic'), 0.5)] }))])),
      scenario('pitched carrier ends on ground: contact fires, expire missed', magic('ogmr.physical', [spell([propagate({ duration: 2, scope: spatial.ballistic({ speed: 20, pitch: -Math.PI / 6 }) }), burstNode(), burstNode()], [edge(0, 'contact', 1, 0.4), edge(0, 'expire', 2, 0.4)])])),
      scenario('carrier ends on first body struck', magic('ogmr.physical', [spell([propagate({ duration: 2, scope: spatial.ballistic({ speed: 20 }) }), burstNode()], [edge(0, 'contact', 1, 0.4)])]), { bodies: [{ id: 1, center: [4, 0, 1], radius: 0.5 }, { id: 2, center: [7, 0, 1], radius: 0.5 }] }),
      scenario('short carrier expires in flight: expire fires, contact unused', magic('ogmr.physical', [spell([propagate({ duration: 0.3, scope: spatial.ballistic({ speed: 10 }) }), burstNode(), burstNode()], [edge(0, 'expire', 1, 0.4), edge(0, 'contact', 2, 0.4)])])),
      scenario('growing emission (P3 aspect)', magic('ogmr.physical', [leafSpell(emit({ duration: 1, scope: spatial.sphere(2, 1), aspects: [spatial.growth(4)], channels: [ch(P('kinetic'), 1)] }))])),
      scenario('crit on wet struck body (subject sensed across Magic port into instant duration=0 gate)', magic('ogmr.physical', [
        spell(
          [propagate({ duration: 2, scope: spatial.ballistic({ speed: 20 }), modifiers: [motion.gravity(0)] }), burstNode(), port(0)],
          [edge(0, 'contact', 1, 0.4), edge(0, 'contact', 2, 0.4)],
        ),
        spell(
          [gate({ trigger: 'sense', sensor: P('liquid'), threshold: 0.5, duration: 0, scope: spatial.sphere(1, 1) }), emit({ scope: spatial.sphere(1.25, 1), channels: [ch(P('cohesion'), 1, -1)] })],
          [edge(0, 'start', 1, 1)],
        ),
      ], { instances: [inst(0), inst(1)], entry: [1, 0], links: [link(0, 0, 1)] }), { bodies: [{ id: 1, center: [5, 0, 1], radius: 0.5 }], subjectSensed: { 1: 5 } }),
      scenario('sweep gate evolves locus across periodic fires via evolveLocus', magic('ogmr.physical', [
        spell(
          [gate({ trigger: 'periodic', duration: 0.5, cooldown: 0.25, perFire: 0.5, aspects: [spatial.sweep(Math.PI)], scope: spatial.sphere(1, 1) }), burstNode()],
          [edge(0, 'start', 1, 1)],
        ),
      ])),
      scenario('live carrier tracking across Magic port (start -> port -> modulate) + host-ended', magic('ogmr.physical', [
        spell(
          [propagate({ duration: 0.4, scope: spatial.ballistic({ speed: 12 }), modifiers: [motion.gravity(0)] }), port(0)],
          [edge(0, 'start', 1, 1)],
        ),
        leafSpell(modulate({ duration: 2, scope: spatial.sphere(1, 1), channels: [ch(P('gravity'), 1, -0.5)] })),
      ], { instances: [inst(0), inst(1)], entry: [1, 0], links: [link(0, 0, 1)] })),
      scenario('direct entry + link into join:all barrier', magic('ogmr.physical', [
        spell([propagate({ duration: 0.2, scope: spatial.ballistic({ speed: 10 }), modifiers: [motion.gravity(0)] }), port(0)], [edge(0, 'end', 1, 1)]),
        leafSpell(burstNode()),
      ], { instances: [inst(0), inst(1, 'all', 1)], entry: [0.5, 0.5], links: [link(0, 0, 1)] })),
      scenario('carrier modifier unsupported by reference world', magic('ogmr.physical', [spell([propagate({ duration: 2, scope: spatial.ballistic({ speed: 20 }), modifiers: [motion.gravity(0), ch(P('drag'), 0.2, 0.5)] }), burstNode()], [edge(0, 'contact', 1, 0.4)])])),
      scenario('world moving no carriers dissipates propagate', magic('ogmr.physical', [spell([propagate({ duration: 2, scope: spatial.ballistic({ speed: 20 }) }), burstNode(), burstNode()], [edge(0, 'contact', 1, 0.4), edge(0, 'end', 2, 0.4)])]), { carriers: false }),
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

export const serialise = (v: unknown): string => `${JSON.stringify(v, null, 1)}\n`;

if (import.meta.main) {
  const dir = new URL('../spec/vectors/', import.meta.url);
  mkdirSync(dir, { recursive: true });
  for (const [name, v] of Object.entries(buildVectors())) {
    writeFileSync(new URL(name, dir), serialise(v));
    console.log(`wrote spec/vectors/${name}`);
  }
}
