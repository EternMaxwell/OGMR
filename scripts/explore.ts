/**
 * Automated Randomized & Exploratory Verification CLI (`npm run explore`).
 *
 * Exercises ALL 8 interactive scenarios (6 spatial + 2 native 0D graph worlds) against the full
 * SpellVariant catalogue, random Flow DAG Spells, composed Magics, Tensor/Token codec fuzzing,
 * mid-flight cancellation, and renumbering/composition invariance.
 *
 *   node scripts/explore.ts [--quick] [--seed 42] [--json]
 */
import { runExploratorySuite } from '../harness/explore.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { allSpellVariants } from '../examples/variants.ts';
import { SCENARIO_FACTORIES } from '../worlds/scenes.ts';

const args = process.argv.slice(2);
const quick = args.includes('--quick') || process.env.OGMR_QUICK === '1';
const asJson = args.includes('--json');
const seedIdx = args.indexOf('--seed');
const seed = seedIdx >= 0 ? Number(args[seedIdx + 1] ?? 42) : 42;

const reg = makeRegistry();
const variants = allSpellVariants();

const t0 = performance.now();
const report = runExploratorySuite(reg, SCENARIO_FACTORIES, variants, {
  seed,
  randomMagics: quick ? 6 : 16,
  codecSamples: quick ? 10 : 30,
  cancelRuns: quick ? 4 : 10,
  invarianceTrials: quick ? 15 : 40,
  budgets: quick ? [100] : [20, 200],
  maxDuration: 5,
});
const elapsedSec = ((performance.now() - t0) / 1000).toFixed(2);

if (asJson) {
  console.log(JSON.stringify({ elapsedSec: Number(elapsedSec), ...report }, null, 2));
} else {
  console.log(`\nOGMR 0013 Exploratory Verification (seed=${seed}, ${elapsedSec}s)`);
  console.log(`Scenarios (${SCENARIO_FACTORIES.length}): ${SCENARIO_FACTORIES.map((s) => `${s.id}[${s.domain}]`).join(', ')}`);
  console.log(`Variants: ${variants.length}\n`);
  console.table({
    'Adapter Conformance': { passed: report.conformancePassed, total: report.conformanceTotal },
    'Matrix (variants x scenarios x budgets)': { passed: report.matrixPassed, total: report.matrixRuns },
    'Random Flow DAG & Magic Fuzz': { passed: report.randomPassed, total: report.randomRuns },
    'Tensor & Token Codec Fuzz': { passed: report.codecPassed, total: report.codecRuns },
    'Mid-Flight Cancel Stress': { passed: report.cancelPassed, total: report.cancelRuns },
    'Renumbering & Order Invariance': { passed: report.invariancePassed, total: report.invarianceTotal },
  });
  if (report.highlights.length) {
    console.log('\nExploratory highlights:');
    for (const h of report.highlights) console.log(' •', h);
  }
  if (report.failures.length) {
    console.error(`\nFOUND ${report.failures.length} FAILURE(S):`);
    for (const f of report.failures.slice(0, 25)) console.error(` - [${f.battery} @ ${f.scenario}] ${f.detail}`);
    process.exit(1);
  } else {
    console.log('\nPASS: 0 failures across every battery!');
  }
}
