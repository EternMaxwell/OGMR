/**
 * Automated exploratory suite & interactive viewer server smoke tests (`0013` / `ogmr/0.8`).
 *
 * Verifies:
 * 1. The design-decoupled exploratory harness (`harness/explore.ts`) passes 100% across all
 *    8 interactive worlds (6 spatial + 2 0D) and the full SpellVariant catalogue, plus random Flow DAG /
 *    Magic fuzz, codec fuzz, mid-flight cancel fuzz, and renumbering invariance.
 * 2. The interactive viewer HTTP server (`viz/server.ts`) cleanly serves the catalogue, spatial
 *    traces, 0D graph traces (with custom budget & interactive world actions), composed traces,
 *    and summary views.
 */
import assert from 'node:assert/strict';
import type { AddressInfo } from 'node:net';
import { describe, it } from 'node:test';
import { runExploratorySuite } from '../harness/explore.ts';
import { allSpellVariants } from '../examples/variants.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { createViewerServer } from '../viz/server.ts';
import { SCENARIO_FACTORIES } from '../worlds/scenes.ts';

const reg = makeRegistry();

describe('exploratory verification suite (8 worlds × SpellVariant catalogue + fuzzing)', () => {
  it('passes all 6 exploratory batteries with 0 failures', () => {
    const report = runExploratorySuite(reg, SCENARIO_FACTORIES, allSpellVariants(), {
      seed: 42,
      randomMagics: 6,
      codecSamples: 10,
      cancelRuns: 4,
      invarianceTrials: 15,
      budgets: [100],
      maxDuration: 5,
    });
    assert.equal(
      report.failures.length,
      0,
      report.failures.slice(0, 8).map((f) => `[${f.battery} @ ${f.scenario}] ${f.detail}`).join('\n'),
    );
    assert.equal(report.conformancePassed, SCENARIO_FACTORIES.length);
    assert.equal(report.matrixPassed, report.matrixRuns);
    assert.ok(report.matrixRuns >= 400, `matrix runs ${report.matrixRuns}`);
    assert.equal(report.randomPassed, report.randomRuns);
    assert.ok(report.randomRuns >= 30);
    assert.equal(report.codecPassed, report.codecRuns);
    assert.ok(report.codecRuns >= 40);
    assert.equal(report.cancelPassed, report.cancelRuns);
    assert.ok(report.cancelRuns >= 20);
    assert.equal(report.invariancePassed, report.invarianceTotal);
  });
});

describe('interactive viewer server API (spatial & 0D graph worlds)', () => {
  it('serves catalogue, spatial traces, 0D graph traces with actions & budget, composed traces, and summaries', async () => {
    const server = createViewerServer();
    await new Promise<void>((resolve) => server.listen(0, '127.0.0.1', () => resolve()));
    const { port } = server.address() as AddressInfo;
    const base = `http://127.0.0.1:${port}`;
    try {
      const getJson = async (path: string): Promise<Record<string, unknown>> => {
        const res = await fetch(`${base}${path}`);
        assert.equal(res.status, 200, `${path} -> HTTP ${res.status}`);
        return (await res.json()) as Record<string, unknown>;
      };

      // 1. Static HTML entry points
      const home = await fetch(`${base}/`);
      assert.equal(home.status, 200);
      assert.ok((await home.text()).includes('OGMR'));

      // 2. Catalogue includes all 8 worlds (6 spatial + social + occult)
      const cat = await getJson('/api/catalogue');
      const worlds = cat.worlds as string[];
      assert.ok(worlds.includes('rpg') && worlds.includes('social') && worlds.includes('occult'), `worlds: ${worlds.join(',')}`);
      assert.ok((cat.entries as unknown[]).length >= 70);

      // 3. Spatial trace
      const spatial = await getJson('/api/trace?id=fixture:firebolt&world=rpg&budget=250');
      assert.equal(spatial.domain, 'spatial-2d');
      assert.equal((spatial.result as { done: boolean }).done, true);
      assert.ok((spatial.result as { imbalance: number }).imbalance < 1e-9);

      // 4. 0D social trace with budget + interactive action + actor click-override
      const social = await getJson('/api/trace?id=fixture:rumor-wave&world=social&budget=180&actions=toggle-censorship&actor=broker');
      assert.equal(social.domain, 'graph-0d');
      assert.equal((social.result as { done: boolean }).done, true);
      assert.ok((social.result as { imbalance: number }).imbalance < 1e-9);
      assert.ok((social.frames as unknown[]).length >= 2);
      assert.ok(typeof (social.metrics as { before: Record<string, number> }).before.totalRumor === 'number');

      // 5. 0D occult trace with 3-family composed ritual
      const occult = await getJson('/api/trace?id=composed:three-family-ritual&world=occult&budget=300');
      assert.equal(occult.domain, 'graph-0d');
      assert.equal((occult.result as { done: boolean }).done, true);
      assert.ok((occult.result as { imbalance: number }).imbalance < 1e-9);

      // 6. Summary endpoint + custom wand cards endpoint
      const sum = await getJson('/api/summary?id=laser-beam&world=kinematic3d');
      assert.equal((sum.result as { done: boolean }).done, true);
      const custom = await getJson('/api/trace?cards=homing,bolt&world=rpg');
      assert.equal((custom.result as { done: boolean }).done, true);

      // 7. Interactive Blueprint Studio API: lexicons, preset, inspect, live game session cast & control
      const lex = await getJson('/api/lexicons');
      assert.equal(lex.spellNodes, 5);
      assert.equal(lex.spellDrivers, 1);
      assert.equal(lex.spellLeaves, 4);
      assert.ok((lex.lexicons as unknown[]).length >= 6);

      const preset = await getJson('/api/magic/preset?id=composed:three-family-ritual');
      assert.ok((preset.magic as { defs: unknown[] }).defs.length === 3);

      const postJson = async (path: string, body: unknown): Promise<Record<string, unknown>> => {
        const res = await fetch(`${base}${path}`, {
          method: 'POST',
          headers: { 'content-type': 'application/json' },
          body: JSON.stringify(body),
        });
        assert.equal(res.status, 200, `POST ${path} -> HTTP ${res.status}`);
        return (await res.json()) as Record<string, unknown>;
      };

      const insp = await postJson('/api/magic/inspect', { world: 'occult', magic: preset.magic });
      assert.equal(insp.valid, true);
      assert.ok(Array.isArray((insp.plan as { report: unknown[] }).report));

      const sess = await postJson('/api/session', { world: 'social' });
      const sid = sess.sessionId as string;
      assert.ok(sid && sid.length >= 8);
      const castRes = await postJson(`/api/session/${sid}/cast`, { magic: preset.magic, budget: 200, actorId: 'tavern' });
      assert.equal(castRes.ok, true);
      const stepRes = await postJson(`/api/session/${sid}/control`, { action: 'step' });
      assert.equal(stepRes.ok, true);
      const delRes = await fetch(`${base}/api/session/${sid}`, { method: 'DELETE' });
      assert.equal(delRes.status, 200);
    } finally {
      await new Promise<void>((resolve) => server.close(() => resolve()));
    }
  });
});
