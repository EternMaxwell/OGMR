/**
 * Unified deterministic scenario runner & invariant checker (`harness/runner.ts`).
 */
import { canonicalizeMagic } from '../src/format/canonical.ts';
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import { Performer, type MagicRun, type PerformerEvent, type RunView } from '../src/performer/performer.ts';
import { canonicalJson } from '../src/util/hash.ts';
import type { DomainScenario } from './types.ts';

export interface RunOptions {
  budget?: number;
  preset?: string;
  castOverride?: Record<string, unknown>;
  maxDuration?: number;
  dt?: number;
  /** Optional time at which to cancel the run mid-flight (tests revocation & conservation). */
  cancelAt?: number;
  /** Record snapshots + `run.view()` at every step for `viz/` playback. */
  recordFrames?: boolean;
  /** Keep full delivery trace in `ledger.records` (default true). */
  recordTrace?: boolean;
}

export interface RecordedFrame<L = unknown, Snap = unknown> {
  t: number;
  world: Snap;
  view: RunView<L>;
}

export interface ScenarioRunResult<L = unknown, Snap = unknown> {
  run: MagicRun<L>;
  events: PerformerEvent<L>[];
  frames: RecordedFrame<L, Snap>[];
  metricsBefore: Record<string, number>;
  metricsAfter: Record<string, number>;
  metricsDelta: Record<string, number>;
  violations: string[];
  error: unknown;
}

export function runScenario<L, W, Snap>(
  scenario: DomainScenario<L, W, Snap>,
  reg: LexiconRegistry,
  magicInput: unknown,
  opts: RunOptions = {},
): ScenarioRunResult<L, Snap> {
  const budget = opts.budget ?? 100;
  const maxDuration = opts.maxDuration ?? 10;
  const dt = opts.dt ?? 1 / 20;
  const events: PerformerEvent<L>[] = [];
  const frames: RecordedFrame<L, Snap>[] = [];
  const violations: string[] = [];
  const metricsBefore = scenario.metrics();
  let run: MagicRun<L> | undefined;

  try {
    const p = new Performer<L>({
      registry: reg,
      adapter: scenario.adapter,
      limits: { maxDuration },
      onEvent: (e) => events.push(e),
      recordTrace: opts.recordTrace ?? true,
    });
    const cast = scenario.cast(budget, opts.preset, opts.castOverride);
    run = p.perform(magicInput, cast);

    // Check canonical idempotence on the performed magic.
    const twice = canonicalizeMagic(run.magic, reg);
    if (canonicalJson(run.magic) !== canonicalJson(twice)) {
      violations.push('canonicalizeMagic is not idempotent');
    }

    if (opts.recordFrames) frames.push({ t: 0, world: scenario.snapshot(), view: run.view() });

    let cancelledSent = false;
    for (let step = 0; step < Math.ceil((maxDuration + 2) / dt) && !run.done; step++) {
      if (opts.cancelAt !== undefined && !cancelledSent && run.t >= opts.cancelAt) {
        p.cancel(run);
        cancelledSent = true;
        if (opts.recordFrames) frames.push({ t: run.t, world: scenario.snapshot(), view: run.view() });
        break;
      }
      scenario.step(dt);
      p.tick(dt);
      if (opts.recordFrames) frames.push({ t: run.t, world: scenario.snapshot(), view: run.view() });
    }

    if (!run.done) violations.push(`run did not terminate within ${maxDuration + 2}s`);
    if (run.maxImbalance >= 1e-9) violations.push(`ledger imbalance ${run.maxImbalance.toExponential(2)} >= 1e-9`);
    if (run.stats.adapterErrors > 0) violations.push(`adapterErrors = ${run.stats.adapterErrors}`);
    if (run.stats.modifiersApplied !== run.stats.modifiersRevoked) {
      violations.push(`modifier leak: applied=${run.stats.modifiersApplied}, revoked=${run.stats.modifiersRevoked}`);
    }
    if (run.held() > 1e-9) violations.push(`residual held flux after done: ${run.held()}`);

    const metricsAfter = scenario.metrics();
    const metricsDelta: Record<string, number> = {};
    for (const k of new Set([...Object.keys(metricsBefore), ...Object.keys(metricsAfter)])) {
      metricsDelta[k] = (metricsAfter[k] ?? 0) - (metricsBefore[k] ?? 0);
    }
    return { run, events, frames, metricsBefore, metricsAfter, metricsDelta, violations, error: null };
  } catch (error) {
    const metricsAfter = scenario.metrics();
    return {
      run: run!,
      events,
      frames,
      metricsBefore,
      metricsAfter,
      metricsDelta: {},
      violations: [...violations, `threw: ${error instanceof Error ? error.message : String(error)}`],
      error,
    };
  }
}
