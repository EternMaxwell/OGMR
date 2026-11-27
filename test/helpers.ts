import { Performer, type MagicRun, type PerformerEvent } from '../src/performer/performer.ts';
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Scene } from '../worlds/scenes.ts';

/**
 * Behavioural descriptor: delivered essence per grounded concept (fraction of budget), plus the
 * energy-weighted delivery centroid and mean delivery time, both scaled by the total delivered fraction
 * (so a vanishing delivery moves the descriptor continuously to zero instead of jumping).
 */
export function behaviour(run: MagicRun, scene: Scene, metres = 10, seconds = 5): number[] {
  const caps = scene.adapter.capabilities();
  const b = run.ledger.budget || 1;
  const c = run.ledger.centroid;
  const f = run.ledger.totalDelivered / b;
  return [...caps.groundings.map((g) => (run.ledger.delivered.get(g.concept) ?? 0) / b), (f * c[0]) / metres, (f * c[1]) / metres, (f * c[2]) / metres, (f * run.ledger.meanTime) / seconds];
}

export const l2 = (a: readonly number[], b: readonly number[]): number => Math.sqrt(a.reduce((s, x, i) => s + (x - (b[i] ?? 0)) ** 2, 0));

export interface SafeRun {
  run: MagicRun;
  events: PerformerEvent[];
  error: unknown;
}

/** Run a magic with tightened host limits (allowed by the spec) until it finishes. Never throws. */
export function runSafely(scene: Scene, reg: LexiconRegistry, magic: unknown, maxDuration = 10, dt = 1 / 20): SafeRun {
  const events: PerformerEvent[] = [];
  let run: MagicRun | undefined;
  try {
    const p = new Performer({ registry: reg, adapter: scene.adapter, limits: { maxDuration }, onEvent: (e) => events.push(e) });
    run = p.perform(magic, scene.cast(300));
    for (let t = 0; t < maxDuration + 2 && !run.done; t += dt) {
      p.tick(dt);
      scene.step(dt);
    }
    return { run, events, error: null };
  } catch (error) {
    return { run: run!, events, error };
  }
}
