import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { crossover, lerp, mutate, sample, slerp, superpose } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec, VOCAB_SIZE } from '../src/format/codec/tokens.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import { MAGIC_SPELLS, SLOTS } from '../src/format/spec.ts';
import type { Magic, SpellNode } from '../src/format/types.ts';
import { canonicalJson } from '../src/util/hash.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { converge, firebolt, frostNova, phased, physicalSet, voxelBlast, ward } from '../fixtures/spells.ts';
import { carrier, ch, emit, magic, spell } from '../src/format/build.ts';
import { allScenes, sandScene } from '../worlds/scenes.ts';
import { runSafely } from './helpers.ts';

const reg = makeRegistry();
const space = new ConceptSpace(reg, 'ogmr.physical');
const codec = new TensorCodec(space);
const toks = new TokenCodec(space);
const fixtures: Record<string, Magic> = { firebolt, ward, phased, convergeAll: converge('all'), convergeEach: converge('each'), frostNova, voxelBlast };

function approx(a: unknown, b: unknown, tol: number, path = '$'): string | null {
  if (typeof a === 'number' && typeof b === 'number') return Math.abs(a - b) <= tol * Math.max(1, Math.abs(a), Math.abs(b)) ? null : `${path}: ${a} vs ${b}`;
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

/** Structure only: roles, timing class, concepts and signs. */
function signature(m: Magic): string {
  const node = (n: SpellNode): unknown => ({
    r: n.role, w: n.when,
    c: 'channels' in n ? n.channels.map((c) => `${c.concept}${n.role === 'emit' && c.value < 0 ? '-' : ''}`) : undefined,
    s: n.role === 'react' ? n.sensor : undefined,
    t: n.role === 'relay' ? n.targets.map((t) => t.spell) : undefined,
    k: n.role === 'carrier' || n.role === 'react' ? n.children.map(node) : undefined,
  });
  return canonicalJson(m.spells.map((s) => ({ j: s.join, r: s.root && node(s.root) })));
}

describe('canonical form and total projection', () => {
  for (const [name, m] of Object.entries(fixtures)) {
    it(`${name}: canonical, idempotent, strictly valid`, () => {
      const c = canonicalizeMagic(m, reg);
      assert.equal(canonicalJson(canonicalizeMagic(c, reg)), canonicalJson(c));
      assert.deepEqual(validateMagic(c, reg), []);
    });
  }

  it('orders spells topologically and remaps relays', () => {
    const m = converge('all');
    const reversed = { ...m, entry: [0, 0.5, 0.5], spells: [m.spells[2]!, m.spells[1]!, m.spells[0]!] };
    // Relays must point forward. In this order they cannot reach the burst, every relay and
    // carrier becomes inert, and the whole magic prunes away instead of running half-wired.
    assert.equal(canonicalizeMagic(reversed, reg).spells.length, 0);
    // ...but any forward-pointing order converges to the same canonical form.
    const swapped = { ...m, entry: [0.5, 0.5, 0], spells: [m.spells[1]!, m.spells[0]!, m.spells[2]!] };
    assert.equal(canonicalJson(canonicalizeMagic(swapped, reg)), canonicalJson(canonicalizeMagic(m, reg)));
  });

  it('projects arbitrary garbage onto valid magic', () => {
    const rng = new Rng(3);
    const junk: unknown[] = [null, 42, 'spell', [], { spells: 'x' }, { lexicon: 'nope', spells: [{ root: { role: 'emit' } }] },
      { lexicon: 'ogmr.physical', entry: [NaN, Infinity], spells: [{ root: { role: 'carrier', count: 1e9, speed: -5, children: [{ role: 'emit', channels: [{ concept: 'ogmr.physical:heat', weight: 99, value: NaN }] }] } }] }];
    for (let k = 0; k < 50; k++) junk.push(JSON.parse(JSON.stringify(canonicalizeMagic(firebolt, reg), (key, v) => (typeof v === 'number' && rng.next() < 0.3 ? rng.range(-1e6, 1e6) : v))));
    for (const j of junk) assert.deepEqual(validateMagic(projectMagic(j, reg), reg).filter((e) => !e.includes('not registered')), []);
  });

  it('caps channels at 3 continuously: a 4th concept fades the others instead of evicting one', () => {
    const P = (n: string) => `ogmr.physical:${n}`;
    const node = (w4: number) => {
      const m = { format: firebolt.format, lexicon: 'ogmr.physical', entry: [1], spells: [{ join: 'each', window: 1, root: { role: 'emit', channels: [
        { concept: P('heat'), weight: 0.4, value: 1 }, { concept: P('kinetic'), weight: 0.3, value: 1 }, { concept: P('cohesion'), weight: 0.2, value: 1 }, { concept: P('radiance'), weight: w4, value: 1 },
      ] } }] };
      const root = projectMagic(m, reg).spells[0]!.root!;
      const ws = Object.fromEntries((root.role === 'emit' ? root.channels : []).map((c) => [c.concept.split(':')[1], c.weight]));
      return ['heat', 'kinetic', 'cohesion', 'radiance'].map((k) => ws[k] ?? 0);
    };
    assert.deepEqual(node(0), [0.4, 0.3, 0.2, 0]);
    // radiance (0.1) is the 4th: everything drops by 0.1 and only three survive.
    assert.deepEqual(node(0.1).map((x) => +x.toFixed(12)), [0.3, 0.2, 0.1, 0]);
    // Sweep radiance past cohesion: every weight moves continuously.
    let prev = node(0.1);
    for (let w = 0.1; w <= 0.3 + 1e-9; w += 0.01) {
      const cur = node(w);
      assert.ok(cur.length === 4 && cur.filter((x) => x > 0).length <= 3);
      assert.ok(Math.max(...cur.map((x, i) => Math.abs(x - prev[i]!))) <= 0.0100001, `jump at radiance ${w.toFixed(2)}: ${prev} -> ${cur}`);
      prev = cur;
    }
  });
});

describe('tensor codec: canonical round trip', () => {
  it(`has a fixed shape (${MAGIC_SPELLS} spells x ${SLOTS} slots)`, () => {
    assert.equal(codec.size, MAGIC_SPELLS * codec.spellSize + 1);
    assert.ok(codec.size > 0);
  });

  for (const [name, m] of Object.entries(fixtures)) {
    it(`${name}: decode(encode(m)) == canonical(m)`, () => {
      const c = canonicalizeMagic(m, reg);
      const d = codec.decode(codec.encode(m), c.lexicon);
      assert.equal(signature(d), signature(c));
      assert.equal(approx(d, c, 5e-3), null);
    });
  }

  it('decodes across lexicons by anchor: voxel and frostfire concepts land on root concepts', () => {
    const v = codec.decode(codec.encode(voxelBlast), 'ogmr.physical');
    const emitV = (v.spells[0]!.root as Extract<SpellNode, { role: 'carrier' }>).children[0] as Extract<SpellNode, { role: 'emit' }>;
    const got = Object.fromEntries(emitV.channels.map((c) => [c.concept, c.value]));
    assert.deepEqual(got, { 'ogmr.physical:heat': 1, 'ogmr.physical:kinetic': 1, 'ogmr.physical:cohesion': -1 });
    const f = codec.decode(codec.encode(frostNova), 'ogmr.physical');
    const emitF = f.spells[0]!.root as Extract<SpellNode, { role: 'emit' }>;
    assert.ok(emitF.channels.some((c) => c.concept === 'ogmr.physical:heat' && c.value === -1), 'frost -> negative heat');
    // fear has no root meaning: it fades out instead of leaking into some root concept.
    assert.deepEqual(emitF.channels.map((c) => c.concept).sort(), ['ogmr.physical:heat', 'ogmr.physical:kinetic']);
    // ...and the other direction: identity noise never pulls kinetic onto breakage (meaning decides).
    const b = codec.decode(codec.encode(firebolt), 'demo.voxel');
    const burst = (b.spells[0]!.root as Extract<SpellNode, { role: 'carrier' }>).children.find((c) => c.role === 'emit' && c.when === 'end') as Extract<SpellNode, { role: 'emit' }>;
    assert.deepEqual(Object.fromEntries(burst.channels.map((c) => [c.concept, c.value])), { 'demo.voxel:breakage': 1, 'demo.voxel:force': 1, 'demo.voxel:thermal': 1 });
  });
});

describe('token codec', () => {
  for (const [name, m] of Object.entries(fixtures)) {
    it(`${name}: tokens are a fixed point after one round trip`, () => {
      const c = canonicalizeMagic(m, reg);
      const t1 = toks.encode(c);
      const d = toks.decode(t1, c.lexicon);
      assert.equal(signature(d), signature(c));
      assert.deepEqual(toks.encode(d), t1);
      assert.ok(t1.every((t) => t >= 0 && t < VOCAB_SIZE));
    });
  }

  it('decodes uniformly random token sequences to valid magic', () => {
    const rng = new Rng(11);
    for (let k = 0; k < 300; k++) {
      const stream = Array.from({ length: 20 + rng.int(200) }, () => rng.int(VOCAB_SIZE));
      assert.deepEqual(validateMagic(toks.decode(stream, 'ogmr.physical'), reg), []);
    }
  });

  it('decodes corrupted streams (substitutions, insertions, deletions) to valid magic; light corruption mostly survives', () => {
    const streams = Object.values(physicalSet).map((m) => toks.encode(m));
    const N = 300;
    for (const rate of [0.02, 0.05, 0.1]) {
      const rng = new Rng(12);
      let nonEmpty = 0;
      for (let k = 0; k < N; k++) {
        const out: number[] = [];
        for (const t of streams[k % streams.length]!) {
          const r = rng.next();
          if (r < rate / 3) continue; // delete
          if (r < (2 * rate) / 3) out.push(rng.int(VOCAB_SIZE)); // insert
          out.push(r < rate ? rng.int(VOCAB_SIZE) : t); // substitute or keep
        }
        const m = toks.decode(out, 'ogmr.physical');
        assert.deepEqual(validateMagic(m, reg), [], `rate ${rate}`);
        if (m.spells.length) nonEmpty++;
      }
      if (rate === 0.02) assert.ok(nonEmpty > 0.6 * N, `${nonEmpty}/${N} streams with 2% corruption still decode to runnable magic`);
    }
  });
});

describe('codecs carry every 0.3 carrier feature', () => {
  const P = (n: string) => `ogmr.physical:${n}`;
  const rich = magic('ogmr.physical', [
    spell(
      carrier({
        speed: 25, duration: 2.5, gravityScale: -0.5, bounces: 2, restitution: 0.7, pierce: 1, accel: 0.8, steer: 2, range: 15, seek: P('creature'),
        modifiers: [ch(P('drag'), 0.2, 0.4)],
        children: [
          emit({ when: 'contact', share: 0.3, radius: 1.5, channels: [ch(P('kinetic'), 1)] }),
          emit({ when: 'expire', share: 0.3, duration: 1, radius: 1, growth: 3, channels: [ch(P('heat'), 1)] }),
          carrier({ when: 'end', share: 0.3, speed: 10, duration: 1, steer: -1, seek: null, children: [emit({ when: 'start', channels: [ch(P('heat'), 1)] })] }),
        ],
      }),
    ),
  ]);

  it('tensor round trip reproduces contact/expire timing, bounce, pierce, steering, modifiers and growth', () => {
    const c = canonicalizeMagic(rich, reg);
    assert.equal(approx(codec.decode(codec.encode(c), 'ogmr.physical'), c, 5e-3), null);
  });

  it('token round trip is a fixed point and keeps the same structure', () => {
    const c = canonicalizeMagic(rich, reg);
    const t = toks.encode(c);
    const d = toks.decode(t, 'ogmr.physical');
    assert.deepEqual(toks.encode(d), t);
    assert.equal(signature(d), signature(c));
    const root = d.spells[0]!.root as Extract<SpellNode, { role: 'carrier' }>;
    assert.deepEqual([root.seek, root.modifiers.map((m) => m.concept), root.children.map((k) => k.when)], [P('creature'), [P('drag')], ['contact', 'expire', 'end']]); // emits sort before the carrier
  });
});

describe('token codec: concept tokens are portable across a root family', () => {
  const P = (n: string) => `ogmr.physical:${n}`;
  const F = (n: string) => `demo.frostfire:${n}`;
  const V = (n: string) => `demo.voxel:${n}`;
  /** Channels of every emit/modify node, as "concept:value". */
  const channels = (m: Magic): string[] => {
    const out: string[] = [];
    const walk = (n: SpellNode): void => {
      if (n.role === 'emit' || n.role === 'modify') for (const c of n.channels) out.push(`${c.concept}:${+c.value.toFixed(3)}`);
      if (n.role === 'carrier' || n.role === 'react') n.children.forEach(walk);
    };
    m.spells.forEach((s) => s.root && walk(s.root));
    return [...new Set(out)].sort();
  };
  const transfer = (m: Magic, to: string) => toks.decode(toks.encode(m), to);

  it('every concept of every fixture lexicon is recovered from its own tokens (no identity collisions)', () => {
    for (const lex of ['ogmr.physical', 'demo.frostfire', 'demo.voxel']) {
      for (const ref of reg.visible(lex)) {
        const kind = reg.kindOf(ref)!;
        if (kind === 'predicate') continue;
        const field = kind === 'modifier' ? 'modify' : 'emit';
        const hit = space.match(kind, space.anchor(ref), space.bucket(ref), lex, field, 1);
        assert.equal(hit?.ref, ref, `${ref} in ${lex}`);
        assert.equal(hit?.sign, 1);
      }
    }
  });

  it('frostfire -> physical: frost becomes negative heat; fear has no root meaning and is dropped', () => {
    assert.deepEqual(channels(transfer(frostNova, 'ogmr.physical')), [`${P('heat')}:-1`, `${P('kinetic')}:1`]);
  });

  it('voxel -> physical: thermal, force and breakage land on heat, kinetic and negative cohesion', () => {
    assert.deepEqual(channels(transfer(voxelBlast, 'ogmr.physical')), [`${P('cohesion')}:-1`, `${P('heat')}:1`, `${P('kinetic')}:1`]);
  });

  it('physical -> voxel: cohesion damage becomes breakage, and low gravity becomes positive lift', () => {
    assert.deepEqual(channels(transfer(firebolt, 'demo.voxel')), [`${V('breakage')}:1`, `${V('force')}:1`, `${V('thermal')}:1`]);
    assert.deepEqual(channels(transfer(phased, 'demo.voxel')), [`${V('force')}:1`, `${V('lift')}:0.453`, `${V('thermal')}:1`]);
  });

  it('physical -> frostfire keeps root concepts as they are (the identity bucket breaks the tie with burn)', () => {
    assert.deepEqual(channels(transfer(firebolt, 'demo.frostfire')), channels(canonicalizeMagic(firebolt, reg)));
    assert.ok(!channels(transfer(firebolt, 'demo.frostfire')).some((c) => c.startsWith(F('burn'))));
  });

  it('a transferred magic does nearly the same thing in the same world', () => {
    // firebolt written in the physical root vs. transferred into the voxel lexicon, both run in the
    // sand world (voxel reaches it only through the bridge: force -> kinetic at 0.95).
    {
      const mk = sandScene;
      const a = mk();
      const b = mk();
      const ra = runSafely(a, reg, firebolt).run;
      const rb = runSafely(b, reg, transfer(firebolt, 'demo.voxel')).run;
      for (const c of [P('heat'), P('kinetic'), P('cohesion')]) {
        const da = ra.ledger.delivered.get(c) ?? 0;
        const db = rb.ledger.delivered.get(c) ?? 0;
        assert.ok(Math.abs(db - da) <= 0.08 * Math.max(da, 1e-9) + 0.5, `${c}: ${da.toFixed(2)} vs ${db.toFixed(2)}`);
      }
    }
  });
});

describe('generative safety: 100% of sampled / blended / fused decodings run safely on every adapter', () => {
  const rng = new Rng(2026);
  const enc = Object.values(physicalSet).map((m) => codec.encode(m));
  const pairs = enc.flatMap((a, i) => enc.map((b, j) => [a, b, i, j] as const)).filter(([, , i, j]) => i !== j);
  const cases: Array<{ kind: string; x: Float64Array }> = [];
  for (const sigma of [0.5, 1, 2, 4]) for (let k = 0; k < 10; k++) cases.push({ kind: `gaussian σ=${sigma}`, x: sample(codec.size, sigma, rng) });
  for (let k = 0; k < 30; k++) {
    const [a, b] = pairs[k % pairs.length]!;
    cases.push({ kind: 'lerp', x: lerp(a, b, rng.next()) });
  }
  for (let k = 0; k < 20; k++) {
    const [a, b] = pairs[k % pairs.length]!;
    cases.push({ kind: 'slerp', x: slerp(a, b, rng.next()) });
  }
  for (let k = 0; k < 30; k++) {
    const [a, b] = pairs[k % pairs.length]!;
    cases.push({ kind: 'crossover', x: crossover(codec, a, b, rng.int(MAGIC_SPELLS), rng.int(SLOTS)) });
  }
  for (let k = 0; k < 30; k++) cases.push({ kind: 'mutate', x: mutate(enc[k % enc.length]!, [0.3, 1, 3][k % 3]!, rng) });

  it(`${cases.length} decodings x 6 worlds: valid, terminate, conserve energy, no errors`, () => {
    const tally: Record<string, number> = {};
    let nodes = 0;
    for (const c of cases) {
      const m = codec.decode(c.x, 'ogmr.physical');
      assert.deepEqual(validateMagic(m, reg), [], c.kind);
      nodes += JSON.stringify(m).split('"role"').length - 1;
      for (const s of allScenes()) {
        const r = runSafely(s, reg, m);
        assert.equal(r.error, null, `${c.kind}@${s.name}: ${String(r.error)}`);
        assert.ok(r.run.done, `${c.kind}@${s.name}: terminated`);
        assert.ok(r.run.maxImbalance < 1e-9, `${c.kind}@${s.name}: imbalance ${r.run.maxImbalance}`);
        assert.equal(r.run.stats.adapterErrors, 0, `${c.kind}@${s.name}`);
        s.dispose?.();
      }
      tally[c.kind] = (tally[c.kind] ?? 0) + 1;
    }
    assert.ok(nodes > cases.length, `decodings are non-trivial (${nodes} nodes in total)`);
  });

  it('symbolic superposition of two magics is valid and runs', () => {
    const m = superpose(firebolt, ward, 0.6, reg);
    assert.deepEqual(validateMagic(m, reg), []);
    assert.equal(m.spells.length, 2);
    for (const s of allScenes()) {
      assert.equal(runSafely(s, reg, m).error, null);
      s.dispose?.();
    }
  });

  it('interpolation endpoints reproduce the endpoint magics', () => {
    const a = codec.encode(firebolt);
    const b = codec.encode(ward);
    assert.equal(approx(codec.decode(lerp(a, b, 0), 'ogmr.physical'), canonicalizeMagic(firebolt, reg), 5e-3), null);
    assert.equal(approx(codec.decode(lerp(a, b, 1), 'ogmr.physical'), canonicalizeMagic(ward, reg), 5e-3), null);
  });
});
