import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ch, edge, emit, inst, leafSpell, port, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic, canonicalizeSpell } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { crossover, lerp, mutate, sample, slerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec, VOCAB_SIZE } from '../src/format/codec/tokens.ts';
import { pin, single } from '../src/format/compose.ts';
import { defLexicon, projectMagic, validateMagic } from '../src/format/magic.ts';
import { EVENTS, SPELL_LEAVES, SPELL_NODES } from '../src/format/spec.ts';
import type { Magic, PortNode, PropagateNode, Spell } from '../src/format/types.ts';
import { canonicalJson } from '../src/util/hash.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { converge, firebolt, frostNova, phased, physicalSet, voxelBlast, ward } from '../fixtures/spells.ts';
import { motion } from '../kits/physical-carriers.ts';
import { spatial } from '../kits/spatial.ts';
import { allScenes, sandScene } from '../worlds/scenes.ts';
import { runSafely } from './helpers.ts';

const reg = makeRegistry();
const space = new ConceptSpace(reg, 'ogmr.physical');
const codec = new TensorCodec(space);
const toks = new TokenCodec(space);
const fixtures: Record<string, Magic> = { firebolt, ward, phased, convergeAll: converge('all'), convergeEach: converge('each'), frostNova, voxelBlast };
const fixtureSpells = Object.entries(fixtures).flatMap(([name, m]) => {
  const c = canonicalizeMagic(m, reg);
  return c.defs.map((d, i) => ({ name: c.defs.length > 1 ? `${name}#${i}` : name, lexicon: defLexicon(c, i), spell: d }));
});
const first = (m: Magic): Spell => canonicalizeMagic(m, reg).defs[0]!;

function approx(a: unknown, b: unknown, tol: number, path = '$'): string | null {
  if (typeof a === 'number' && typeof b === 'number') {
    return Math.abs(a - b) <= tol * Math.max(1, Math.abs(a), Math.abs(b)) ? null : `${path}: ${a} vs ${b}`;
  }
  if (Array.isArray(a) && Array.isArray(b)) {
    if (a.length !== b.length) return `${path}: length ${a.length} vs ${b.length}`;
    for (let i = 0; i < a.length; i++) {
      const e = approx(a[i], b[i], tol, `${path}[${i}]`);
      if (e) return e;
    }
    return null;
  }
  if (a && b && typeof a === 'object' && typeof b === 'object') {
    const ka = Object.keys(a).sort();
    const kb = Object.keys(b).sort();
    if (ka.join() !== kb.join()) return `${path}: keys ${ka} vs ${kb}`;
    for (const k of ka) {
      const e = approx((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k], tol, `${path}.${k}`);
      if (e) return e;
    }
    return null;
  }
  return a === b ? null : `${path}: ${String(a)} vs ${String(b)}`;
}

function signature(s: Spell): string {
  return canonicalJson({
    nodes: s.nodes.map((n) => ({
      r: n.role,
      sc: 'scope' in n ? n.scope?.concept : undefined,
      c: 'channels' in n ? n.channels.map((c) => `${c.concept}${n.role === 'emit' && c.value < 0 ? '-' : ''}`) : undefined,
      s: n.role === 'gate' ? n.sensor : undefined,
      p: n.role === 'port' ? n.port : undefined,
    })),
    edges: s.edges.map((e) => [e.from, e.event, e.to]),
  });
}

const valid = (s: Spell, lexicon = 'ogmr.physical'): string[] => validateMagic(single(lexicon, s, reg), reg);

describe('canonical form and total projection (0013)', () => {
  for (const [name, m] of Object.entries(fixtures)) {
    it(`${name}: canonical, idempotent, strictly valid`, () => {
      const c = canonicalizeMagic(m, reg);
      assert.equal(canonicalJson(canonicalizeMagic(c, reg)), canonicalJson(c));
      assert.deepEqual(validateMagic(c, reg), []);
    });
  }

  it('orders instances topologically and prunes backward-wired graphs', () => {
    const m = converge('all');
    const reversed = { ...m, entry: [0, 0.5, 0.5], instances: [m.instances[2]!, m.instances[1]!, m.instances[0]!] };
    assert.equal(canonicalizeMagic(reversed, reg).instances.length, 0);
    const swapped = { ...m, entry: [0.5, 0.5, 0], instances: [m.instances[1]!, m.instances[0]!, m.instances[2]!] };
    assert.equal(canonicalJson(canonicalizeMagic(swapped, reg)), canonicalJson(canonicalizeMagic(m, reg)));
  });

  it('projects arbitrary garbage onto valid magic', () => {
    const rng = new Rng(3);
    const junk: unknown[] = [
      null, 42, 'spell', [], { defs: 'x' },
      { lexicon: 'nope', defs: [{ nodes: [{ role: 'emit' }], entry: [1], edges: [] }], instances: [inst(0)], entry: [1], links: [] },
      { lexicon: 'ogmr.physical', entry: [NaN, Infinity], defs: [{ nodes: [{ role: 'propagate', count: 1e9 }, { role: 'emit', channels: [{ concept: 'ogmr.physical:heat', weight: 99, value: NaN }] }], entry: [1, 0], edges: [{ from: 0, event: 'end', to: 1, weight: 5 }] }], instances: [inst(0)], links: [] },
    ];
    for (let k = 0; k < 50; k++) {
      junk.push(JSON.parse(JSON.stringify(canonicalizeMagic(converge('all'), reg), (_key, v) => (typeof v === 'number' && rng.next() < 0.3 ? rng.range(-1e6, 1e6) : v))));
    }
    for (const j of junk) {
      assert.deepEqual(validateMagic(pin(projectMagic(j, reg), reg), reg).filter((e) => !e.includes('not registered')), []);
    }
  });

  it('caps channels at 3 continuously: a 4th concept fades the others instead of evicting one', () => {
    const P = (n: string) => `ogmr.physical:${n}`;
    const node = (w4: number) => {
      const m = {
        format: firebolt.format,
        lexicon: 'ogmr.physical',
        defs: [{
          nodes: [{
            role: 'emit',
            channels: [
              { concept: P('heat'), weight: 0.4, value: 1 },
              { concept: P('kinetic'), weight: 0.3, value: 1 },
              { concept: P('cohesion'), weight: 0.2, value: 1 },
              { concept: P('radiance'), weight: w4, value: 1 },
            ],
          }],
          entry: [1],
          edges: [],
        }],
        instances: [inst(0)],
        entry: [1],
        links: [],
      };
      const n0 = projectMagic(m, reg).defs[0]!.nodes[0]!;
      const ws = Object.fromEntries((n0.role === 'emit' ? n0.channels : []).map((c) => [c.concept.split(':')[1], c.weight]));
      return ['heat', 'kinetic', 'cohesion', 'radiance'].map((k) => ws[k] ?? 0);
    };
    assert.deepEqual(node(0), [0.4, 0.3, 0.2, 0]);
    assert.deepEqual(node(0.1).map((x) => +x.toFixed(12)), [0.3, 0.2, 0.1, 0]);
    let prev = node(0.1);
    for (let w = 0.1; w <= 0.3 + 1e-9; w += 0.01) {
      const cur = node(w);
      assert.ok(cur.length === 4 && cur.filter((x) => x > 0).length <= 3);
      assert.ok(Math.max(...cur.map((x, i) => Math.abs(x - prev[i]!))) <= 0.0100001);
      prev = cur;
    }
  });
});

describe('tensor codec (ogmr-tensor/0.8): typed 1-driver + 4-leaf atomic Spell', () => {
  it(`has fixed typed shape (1 driver + ${SPELL_LEAVES} leaves + entry + driver->leaf edges)`, () => {
    assert.equal(codec.size, codec.driverSize + SPELL_LEAVES * codec.leafSize + (SPELL_NODES + 1) + (SPELL_LEAVES * EVENTS.length + 1));
  });

  for (const { name, lexicon, spell: s } of fixtureSpells) {
    it(`${name}: decode(encode(s)) == canonical(s)`, () => {
      const c = canonicalizeSpell(s, reg, lexicon);
      const d = codec.decode(codec.encode(s, lexicon), lexicon);
      assert.equal(signature(d), signature(c));
      assert.equal(approx(d, c, 5e-3), null);
    });
  }

  it('ports are open in a Spell and numbered in node order', () => {
    const s = spell(
      [propagate({ duration: 1 }), port(9), emit({ scope: spatial.sphere(1, 1), channels: [ch('ogmr.physical:heat', 1)] }), port(3)],
      [edge(0, 'contact', 1, 0.5), edge(0, 'start', 2, 0.2), edge(0, 'end', 3, 0.2)],
    );
    const d = codec.decode(codec.encode(s, 'ogmr.physical'), 'ogmr.physical');
    const ports = d.nodes.filter((n): n is PortNode => n.role === 'port').map((p) => p.port);
    assert.deepEqual(ports.sort(), [0, 1]);
  });

  it('decodes across lexicons by anchor: voxel & frostfire land on physical concepts (and vice versa)', () => {
    const v = codec.decode(codec.encode(first(voxelBlast), 'demo.voxel'), 'ogmr.physical');
    const emitV = v.nodes.find((n) => n.role === 'emit')!;
    assert.ok(emitV.role === 'emit');
    assert.deepEqual(Object.fromEntries(emitV.channels.map((c) => [c.concept, c.value])), {
      'ogmr.physical:heat': 1, 'ogmr.physical:kinetic': 1, 'ogmr.physical:cohesion': -1,
    });
    const f = codec.decode(codec.encode(first(frostNova), 'demo.frostfire'), 'ogmr.physical');
    const emitF = f.nodes[0]!;
    assert.ok(emitF.role === 'emit' && emitF.channels.some((c) => c.concept === 'ogmr.physical:heat' && c.value === -1));
    assert.deepEqual(emitF.channels.map((c) => c.concept).sort(), ['ogmr.physical:heat', 'ogmr.physical:kinetic']);
    const b = codec.decode(codec.encode(first(firebolt), 'ogmr.physical'), 'demo.voxel');
    const burst = b.nodes.find((n) => n.role === 'emit' && n.channels.length === 3)!;
    assert.ok(burst.role === 'emit');
    assert.deepEqual(Object.fromEntries(burst.channels.map((c) => [c.concept, c.value])), {
      'demo.voxel:breakage': 1, 'demo.voxel:force': 1, 'demo.voxel:thermal': 1,
    });
  });
});

describe('token codec (ogmr-tokens/0.7): bounded 8-node Flow DAG Spell', () => {
  for (const { name, lexicon, spell: s } of fixtureSpells) {
    it(`${name}: tokens are a fixed point after one round trip`, () => {
      const c = canonicalizeSpell(s, reg, lexicon);
      const t1 = toks.encode(c, lexicon);
      const d = toks.decode(t1, lexicon);
      assert.equal(signature(d), signature(c));
      assert.deepEqual(toks.encode(d, lexicon), t1);
      assert.ok(t1.every((t) => t >= 0 && t < VOCAB_SIZE));
    });
  }

  it('decodes uniformly random token sequences to valid spells', () => {
    const rng = new Rng(11);
    for (let k = 0; k < 300; k++) {
      const stream = Array.from({ length: 20 + rng.int(200) }, () => rng.int(VOCAB_SIZE));
      assert.deepEqual(valid(toks.decode(stream, 'ogmr.physical')), []);
    }
  });

  it('decodes corrupted token streams to valid spells; 2% corruption mostly survives', () => {
    const streams = Object.values(physicalSet).flatMap((m) => canonicalizeMagic(m, reg).defs.map((d) => toks.encode(d, m.lexicon)));
    const N = 300;
    for (const rate of [0.02, 0.05, 0.1]) {
      const rng = new Rng(12);
      let nonEmpty = 0;
      for (let k = 0; k < N; k++) {
        const out: number[] = [];
        for (const t of streams[k % streams.length]!) {
          const r = rng.next();
          if (r < rate / 3) continue;
          if (r < (2 * rate) / 3) out.push(rng.int(VOCAB_SIZE));
          out.push(r < rate ? rng.int(VOCAB_SIZE) : t);
        }
        const s = toks.decode(out, 'ogmr.physical');
        assert.deepEqual(valid(s), [], `rate ${rate}`);
        if (s.nodes.length > 0) nonEmpty++;
      }
      if (rate === 0.02) assert.ok(nonEmpty > 0.6 * N, `${nonEmpty}/${N} survived 2% corruption`);
    }
  });
});

describe('codecs carry scopes, inherited scope params, aspects, and all 6 carrier modifiers', () => {
  const P = (n: string) => `ogmr.physical:${n}`;
  const rich = spell(
    [
      propagate({
        duration: 2.5,
        perContact: 1 / 4,
        scope: spatial.ballistic({ speed: 25, fan: 0.5 }),
        modifiers: [motion.gravity(-0.5), motion.thrust(0.8), motion.bounce(2), motion.restitution(0.7), motion.pierce(1), ch(P('drag'), 0.2, 0.4)],
      }),
      emit({ scope: spatial.wall(1.5, 1.2, 1), channels: [ch(P('kinetic'), 1)] }),
      emit({ duration: 1, scope: spatial.sphere(1, 1), aspects: [spatial.growth(3)], channels: [ch(P('heat'), 1)] }),
      emit({ onset: 0.25, scope: spatial.shell(2, 0.5, 1), channels: [ch(P('heat'), 1)] }),
      port(0),
    ],
    [edge(0, 'contact', 1, 0.3), edge(0, 'expire', 2, 0.25), edge(0, 'end', 3, 0.25), edge(0, 'end', 4, 0.2)],
  );

  it('tensor round trip reproduces scopes, inherited args, aspects, and 6 modifiers', () => {
    const c = canonicalizeSpell(rich, reg, 'ogmr.physical');
    assert.equal((c.nodes[0] as PropagateNode).modifiers.length, 6);
    assert.equal(approx(codec.decode(codec.encode(c, 'ogmr.physical'), 'ogmr.physical'), c, 5e-3), null);
  });

  it('token round trip is a fixed point and preserves scopes & modifiers', () => {
    const c = canonicalizeSpell(rich, reg, 'ogmr.physical');
    const t = toks.encode(c, 'ogmr.physical');
    const d = toks.decode(t, 'ogmr.physical');
    assert.deepEqual(toks.encode(d, 'ogmr.physical'), t);
    assert.equal(signature(d), signature(c));
    const root = d.nodes[0] as PropagateNode;
    assert.deepEqual(root.modifiers.map((m) => m.concept), ['bounce', 'drag', 'gravity', 'pierce', 'restitution', 'thrust'].map(P));
    const wall = d.nodes.find((n) => n.role === 'emit' && n.scope?.concept === P('wall'));
    assert.ok(wall && wall.role === 'emit' && Math.abs((wall.scope!.args.thickness ?? 0) - 1.2) < 0.04);
  });
});

describe('token codec: concept tokens are portable across a root family (all 3 kinds)', () => {
  const P = (n: string) => `ogmr.physical:${n}`;
  const F = (n: string) => `demo.frostfire:${n}`;
  const V = (n: string) => `demo.voxel:${n}`;
  const channels = (s: Spell): string[] => {
    const out: string[] = [];
    for (const n of s.nodes) {
      if (n.role === 'emit' || n.role === 'modulate') {
        for (const c of n.channels) out.push(`${c.concept}:${+c.value.toFixed(3)}`);
      }
    }
    return [...new Set(out)].sort();
  };
  const transfer = (m: Magic, to: string): Spell => toks.decode(toks.encode(first(m), m.lexicon), to);

  it('every concept of every physical-family lexicon (signal, modulation, scope) recovers cleanly', () => {
    for (const lex of ['ogmr.physical', 'demo.frostfire', 'demo.voxel']) {
      for (const ref of reg.visible(lex)) {
        const kind = reg.kindOf(ref)!;
        const field = kind === 'modulation' ? 'modulate' : kind === 'scope' ? 'scope' : 'emit';
        const hit = space.match(kind, space.anchor(ref), space.bucket(ref), lex, field, 1);
        assert.equal(hit?.ref, ref, `${ref} in ${lex}`);
        assert.equal(hit?.sign, 1);
      }
    }
  });

  it('frostfire -> physical: frost becomes negative heat; fear drops', () => {
    assert.deepEqual(channels(transfer(frostNova, 'ogmr.physical')), [`${P('heat')}:-1`, `${P('kinetic')}:1`]);
  });

  it('voxel -> physical: thermal, force, breakage land on heat, kinetic, -cohesion', () => {
    assert.deepEqual(channels(transfer(voxelBlast, 'ogmr.physical')), [`${P('cohesion')}:-1`, `${P('heat')}:1`, `${P('kinetic')}:1`]);
  });

  it('physical -> voxel: cohesion damage -> breakage, low gravity -> positive lift', () => {
    assert.deepEqual(channels(transfer(firebolt, 'demo.voxel')), [`${V('breakage')}:1`, `${V('force')}:1`, `${V('thermal')}:1`]);
    assert.deepEqual(channels(transfer(phased, 'demo.voxel')), [`${V('force')}:1`, `${V('lift')}:0.453`, `${V('thermal')}:1`]);
  });

  it('physical -> frostfire keeps root concepts as they are', () => {
    assert.deepEqual(channels(transfer(firebolt, 'demo.frostfire')), channels(first(firebolt)));
    assert.ok(!channels(transfer(firebolt, 'demo.frostfire')).some((c) => c.startsWith(F('burn'))));
  });

  it('a transferred spell does nearly the same thing in the same world', () => {
    const ra = runSafely(sandScene(), reg, single('ogmr.physical', first(firebolt), reg)).run;
    const rb = runSafely(sandScene(), reg, single('demo.voxel', transfer(firebolt, 'demo.voxel'), reg)).run;
    for (const c of [P('heat'), P('kinetic'), P('cohesion')]) {
      const da = ra.ledger.delivered.get(c) ?? 0;
      const db = rb.ledger.delivered.get(c) ?? 0;
      assert.ok(Math.abs(db - da) <= 0.08 * Math.max(da, 1e-9) + 0.5, `${c}: ${da.toFixed(2)} vs ${db.toFixed(2)}`);
    }
  });
});

describe('generative safety: 100% of sampled / blended / crossed decodings run safely on all 8 worlds', () => {
  const rng = new Rng(2026);
  const enc = Object.values(physicalSet).flatMap((m) => canonicalizeMagic(m, reg).defs.map((d) => codec.encode(d, m.lexicon)));
  const pairs = enc.flatMap((a, i) => enc.map((b, j) => [a, b, i, j] as const)).filter(([, , i, j]) => i !== j);
  const cases: Array<{ kind: string; x: Float64Array }> = [];
  for (const sigma of [0.5, 1, 2, 4]) for (let k = 0; k < 6; k++) cases.push({ kind: `gaussian σ=${sigma}`, x: sample(codec.size, sigma, rng) });
  for (let k = 0; k < 16; k++) {
    const [a, b] = pairs[k % pairs.length]!;
    cases.push({ kind: 'lerp', x: lerp(a, b, rng.next()) });
  }
  for (let k = 0; k < 12; k++) {
    const [a, b] = pairs[k % pairs.length]!;
    cases.push({ kind: 'slerp', x: slerp(a, b, rng.next()) });
  }
  for (let k = 0; k < 16; k++) {
    const [a, b] = pairs[k % pairs.length]!;
    cases.push({ kind: 'crossover', x: crossover(codec, a, b, 1 + rng.int(SPELL_NODES - 1)) });
  }
  for (let k = 0; k < 16; k++) cases.push({ kind: 'mutate', x: mutate(enc[k % enc.length]!, [0.3, 1, 3][k % 3]!, rng) });

  it(`${cases.length} decodings x 8 worlds: valid, terminate, conserve flux, no errors`, () => {
    let nodes = 0;
    for (const c of cases) {
      const s = codec.decode(c.x, 'ogmr.physical');
      assert.deepEqual(valid(s), [], c.kind);
      nodes += s.nodes.length;
      for (const sc of allScenes()) {
        const r = runSafely(sc, reg, single('ogmr.physical', s, reg));
        assert.equal(r.error, null, `${c.kind}@${sc.name}: ${String(r.error)}`);
        assert.ok(r.run.done, `${c.kind}@${sc.name}: terminated`);
        assert.ok(r.run.maxImbalance < 1e-9, `${c.kind}@${sc.name}: imbalance ${r.run.maxImbalance}`);
        assert.equal(r.run.stats.adapterErrors, 0, `${c.kind}@${sc.name}`);
        sc.dispose?.();
      }
    }
    assert.ok(nodes > cases.length, `decodings are non-trivial (${nodes} nodes)`);
  });

  it('interpolation endpoints reproduce the endpoint spells', () => {
    const a = codec.encode(first(firebolt), 'ogmr.physical');
    const b = codec.encode(first(ward), 'ogmr.physical');
    assert.equal(approx(codec.decode(lerp(a, b, 0), 'ogmr.physical'), first(firebolt), 5e-3), null);
    assert.equal(approx(codec.decode(lerp(a, b, 1), 'ogmr.physical'), first(ward), 5e-3), null);
  });
});
