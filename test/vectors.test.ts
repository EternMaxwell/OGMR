import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { describe, it } from 'node:test';
import { buildVectors } from '../scripts/vectors.ts';

/**
 * The published vectors (spec/vectors) must describe this implementation. Comparison follows
 * spec §1.3: exact for strings, booleans, null and structure; numbers within a relative 1e-9
 * (absolute 1e-12 near zero).
 */
function mismatch(want: unknown, got: unknown, path = '$'): string | null {
  if (typeof want === 'number' && typeof got === 'number') return Math.abs(want - got) <= 1e-9 * Math.max(Math.abs(want), Math.abs(got)) + 1e-12 ? null : `${path}: ${want} vs ${got}`;
  if (Array.isArray(want) || Array.isArray(got)) {
    if (!Array.isArray(want) || !Array.isArray(got) || want.length !== got.length) {
      return `${path}: array length ${Array.isArray(want) ? want.length : typeof want} vs ${Array.isArray(got) ? got.length : typeof got}`;
    }
    for (let i = 0; i < want.length; i++) {
      const m = mismatch(want[i], got[i], `${path}[${i}]`);
      if (m) return m;
    }
    return null;
  }
  if (want && got && typeof want === 'object' && typeof got === 'object') {
    const a = Object.keys(want).sort().join();
    const b = Object.keys(got).sort().join();
    if (a !== b) return `${path}: keys {${a}} vs {${b}}`;
    for (const k of Object.keys(want)) {
      const m = mismatch((want as Record<string, unknown>)[k], (got as Record<string, unknown>)[k], `${path}.${k}`);
      if (m) return m;
    }
    return null;
  }
  return want === got ? null : `${path}: ${JSON.stringify(want)} vs ${JSON.stringify(got)}`;
}

describe('published test vectors (spec/vectors) match the reference implementation', () => {
  const built = JSON.parse(JSON.stringify(buildVectors())) as Record<string, unknown>;
  for (const [file, got] of Object.entries(built)) {
    it(file, () => {
      const want = JSON.parse(readFileSync(new URL(`../spec/vectors/${file}`, import.meta.url), 'utf8'));
      assert.equal(mismatch(want, got), null, `regenerate with 'npm run vectors' if the change is intended`);
    });
  }

  it('canonical cases that number the same graph differently have the same canonical form', () => {
    const cases = (built['canonical.json'] as { cases: Array<{ name: string; sameAs?: string; hash: string }> }).cases;
    const pairs = cases.filter((c) => c.sameAs);
    assert.ok(pairs.length >= 2);
    for (const c of pairs) assert.equal(c.hash, cases.find((x) => x.name === c.sameAs)!.hash, c.name);
  });

  it('every invalid lexicon vector is rejected', () => {
    const lex = built['lexicons.json'] as { invalid: Array<{ name: string; valid: boolean }> };
    for (const c of lex.invalid) assert.equal(c.valid, false, c.name);
  });
});
