/**
 * Automated Randomized & Exploratory Testing Framework (`harness/explore.ts`).
 *
 * Design-version-decoupled: given any `LexiconRegistry`, any set of `ScenarioFactory` worlds and
 * any `SpellVariant` catalogue, automatically runs:
 * 1. Matrix sweep (all variants x compatible scenarios x budget scales);
 * 2. Random bounded Flow DAG Spell & mixed-family composed Magic fuzzing;
 * 3. Tensor latent (random, lerp, slerp, crossover, mutate) + random/corrupted Token codec fuzzing;
 * 4. Mid-flight cancellation stress (guaranteed revocation & flux conservation);
 * 5. Renumbering & composition-order invariance checks;
 * 6. Exploratory novelty summary (deepest chains, most contacts, richest cross-family bridges).
 */
import { canonicalizeMagic, canonicalizeSpell, magicHash } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { crossover, lerp, mutate, sample, slerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { TokenCodec, VOCAB_SIZE } from '../src/format/codec/tokens.ts';
import { attach, instantiateDef, single, superpose, wire } from '../src/format/compose.ts';
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import { validateMagic } from '../src/format/magic.ts';
import { EVENTS, RATIO_RANGES, SPELL_LEAVES, SPELL_NODES, rangeFromUnit, type FlowEvent, type Range } from '../src/format/spec.ts';
import type { Channel, FlowEdge, FlowNode, Magic, ScopeUse, Spell } from '../src/format/types.ts';
import { checkAdapter } from '../src/performer/conformance.ts';
import { Rng } from '../src/util/prng.ts';
import { runScenario } from './runner.ts';
import type { ScenarioFactory, SpellVariant } from './types.ts';

function pick<T>(rng: Rng, xs: readonly T[]): T {
  return xs[rng.int(xs.length)]!;
}
function sampleRange(rng: Rng, r: Range): number {
  return rangeFromUnit(r, rng.next());
}

/** Generate a random valid bounded Flow DAG Spell (<= SPELL_NODES) for any registered lexicon. */
export function randomFlowSpell(reg: LexiconRegistry, lexicon: string, rng: Rng, opts: { openPorts?: boolean; maxNodes?: number } = {}): Spell {
  const vis = reg.visible(lexicon);
  const signals = vis.filter((c) => reg.kindOf(c) === 'signal');
  const mods = vis.filter((c) => reg.kindOf(c) === 'modulation');
  const scopes = vis.filter((c) => reg.kindOf(c) === 'scope');
  const ranges = reg.rangesOf(lexicon);
  const maxN = Math.min(SPELL_NODES, Math.max(1, opts.maxNodes ?? SPELL_NODES));
  const count = 1 + rng.int(maxN);

  const randScope = (): ScopeUse | undefined => {
    if (!scopes.length || rng.next() < 0.25) return undefined;
    const concept = pick(rng, scopes);
    const args: Record<string, number> = {};
    for (const [k, r] of reg.scopeParams(concept)) args[k] = sampleRange(rng, r);
    return { concept, args };
  };

  const randChans = (pool: readonly string[], mode: 'signal' | 'modulation', maxK: number): Channel[] => {
    if (!pool.length) return [];
    const k = 1 + rng.int(Math.min(maxK, pool.length));
    const chosen = new Set<string>();
    const raw: Array<{ concept: string; w: number; v: number }> = [];
    for (let i = 0; i < k; i++) {
      const c = pick(rng, pool);
      if (chosen.has(c)) continue;
      chosen.add(c);
      const decl = reg.flux(c);
      const v =
        mode === 'signal'
          ? decl?.kind === 'signal' && decl.signed && rng.next() < 0.3
            ? -1
            : 1
          : rng.range(-1, 1);
      raw.push({ concept: c, w: 0.1 + rng.next(), v });
    }
    const sum = raw.reduce((a, x) => a + x.w, 0);
    const scale = mode === 'modulation' ? 0.05 + rng.next() * 0.25 : 0.8 + rng.next() * 0.2;
    return raw.map((x) => ({ concept: x.concept, weight: (x.w / sum) * scale, value: x.v }));
  };

  // Generate native Route 2 single-stage Spells: 0 or 1 driver at index 0 + 1..4 leaves,
  // with edges strictly from driver (0) -> leaf (1..k).
  const nodes: FlowNode[] = [];
  const hasDriver = count >= 2 && rng.next() < 0.7;
  const leafCount = hasDriver ? Math.min(SPELL_LEAVES, count - 1) : Math.min(SPELL_LEAVES, count);

  if (hasDriver) {
    const role = rng.next() < 0.65 ? 'propagate' : 'gate';
    const onset = rng.next() < 0.7 ? 0 : sampleRange(rng, ranges.onset) * 0.2;
    const sc = randScope();
    if (role === 'propagate') {
      nodes.push({
        role: 'propagate',
        onset,
        duration: 0.25 + sampleRange(rng, ranges.duration) * 0.08,
        count: rng.next() < 0.6 ? 1 : 1 + rng.int(4),
        perContact: sampleRange(rng, RATIO_RANGES.perContact),
        ...(sc ? { scope: sc } : {}),
        modifiers: mods.length && rng.next() < 0.6 ? randChans(mods, 'modulation', 3) : [],
      });
    } else {
      const trigger = signals.length && rng.next() < 0.5 ? 'sense' : 'periodic';
      const sensor = trigger === 'sense' ? pick(rng, signals) : null;
      const thRange = reg.thresholdRange(lexicon, sensor);
      nodes.push({
        role: 'gate',
        onset,
        duration: 0.5 + sampleRange(rng, ranges.duration) * 0.08,
        trigger,
        sensor,
        polarity: rng.next() < 0.8 ? 1 : -1,
        threshold: sampleRange(rng, thRange),
        cooldown: 0.1 + sampleRange(rng, ranges.cooldown) * 0.1,
        perFire: sampleRange(rng, RATIO_RANGES.perFire),
        ...(sc ? { scope: sc } : {}),
        aspects: mods.length && rng.next() < 0.25 ? randChans(mods, 'modulation', 1) : [],
      });
    }
  }

  let nextPort = 0;
  for (let l = 0; l < leafCount; l++) {
    const rolePool: Array<'emit' | 'modulate' | 'port'> = [];
    if (signals.length) rolePool.push('emit', 'emit');
    if (mods.length) rolePool.push('modulate');
    if (opts.openPorts && hasDriver) rolePool.push('port');
    const role = pick(rng, rolePool.length ? rolePool : ['emit']);
    const onset = rng.next() < 0.7 ? 0 : sampleRange(rng, ranges.onset) * 0.2;
    const sc = randScope();
    if (role === 'emit') {
      nodes.push({
        role: 'emit',
        onset,
        duration: rng.next() < 0.6 ? 0 : sampleRange(rng, ranges.duration) * 0.1,
        ...(sc ? { scope: sc } : {}),
        channels: randChans(signals, 'signal', 3),
        aspects: mods.length && rng.next() < 0.35 ? randChans(mods, 'modulation', 2) : [],
      });
    } else if (role === 'modulate') {
      nodes.push({
        role: 'modulate',
        onset,
        duration: 0.2 + sampleRange(rng, ranges.duration) * 0.1,
        ...(sc ? { scope: sc } : {}),
        channels: randChans(mods, 'modulation', 2),
      });
    } else {
      nodes.push({ role: 'port', onset, port: nextPort++ });
    }
  }

  const edges: FlowEdge[] = [];
  const entry = new Array<number>(nodes.length).fill(0);
  if (hasDriver) {
    const drv = nodes[0]!;
    const chosen: Array<{ to: number; ev: FlowEvent; w: number }> = [];
    for (let to = 1; to < nodes.length; to++) {
      const ev: FlowEvent = drv.role === 'propagate' ? pick(rng, EVENTS) : 'start';
      chosen.push({ to, ev, w: 0.2 + rng.next() });
    }
    const sum = chosen.reduce((a, x) => a + x.w, 0);
    for (const c of chosen) edges.push({ from: 0, event: c.ev, to: c.to, weight: c.w / sum });
    entry[0] = 1;
  } else {
    for (let i = 0; i < nodes.length; i++) entry[i] = 1 / Math.max(1, nodes.length);
  }

  return canonicalizeSpell({ nodes, entry, edges }, reg, lexicon);
}

/** Generate a random multi-instance (optionally mixed-family, definition-reusing) Magic. */
export function randomComposedMagic(reg: LexiconRegistry, lexicons: readonly string[], rng: Rng, targetInstances = 4): Magic {
  const firstLex = pick(rng, lexicons);
  let m = single(firstLex, randomFlowSpell(reg, firstLex, rng, { openPorts: true }), reg);
  for (let k = 1; k < targetInstances; k++) {
    const lex = pick(rng, lexicons);
    const op = rng.int(4);
    if (op === 0 && m.defs.length > 0) {
      // Reuse an existing SpellDef via instantiateDef!
      const defIdx = rng.int(m.defs.length);
      m = instantiateDef(m, defIdx, reg, {
        entry: rng.next() < 0.5 ? 0.3 : 0,
        join: rng.next() < 0.35 ? 'all' : 'each',
        window: 0.5 + rng.next() * 2,
      });
      // Wire a random earlier open port into this new instance if one exists
      const target = m.instances.length - 1;
      for (let prev = target - 1; prev >= 0; prev--) {
        const ports = m.defs[m.instances[prev]!.spell]!.nodes.filter((n) => n.role === 'port');
        if (ports.length) {
          m = wire(m, { instance: prev, port: pick(rng, ports).port }, target, reg, 0.5 + 0.5 * rng.next());
          break;
        }
      }
    } else if (op === 1) {
      // Attach onto a random existing open port
      const candidates: Array<{ instance: number; port: number }> = [];
      m.instances.forEach((inst, ii) => {
        for (const n of m.defs[inst.spell]!.nodes) if (n.role === 'port') candidates.push({ instance: ii, port: n.port });
      });
      const sub = single(lex, randomFlowSpell(reg, lex, rng, { openPorts: k < targetInstances - 1 }), reg, {
        join: rng.next() < 0.3 ? 'all' : 'each',
      });
      if (candidates.length) m = attach(m, pick(rng, candidates), sub, reg, 0.5 + 0.5 * rng.next());
      else m = superpose(m, sub, 0.5, reg);
    } else {
      const sub = single(lex, randomFlowSpell(reg, lex, rng, { openPorts: k < targetInstances - 1 }), reg);
      m = superpose(m, sub, 0.3 + 0.4 * rng.next(), reg);
    }
  }
  return m;
}

export interface ExploreOptions {
  seed?: number;
  /** Random composed magics to fuzz per scenario. */
  randomMagics?: number;
  /** Random tensor + token codec samples per root lexicon. */
  codecSamples?: number;
  /** Mid-flight cancel runs per scenario. */
  cancelRuns?: number;
  /** Renumbering invariance trials. */
  invarianceTrials?: number;
  /** Budget levels to sweep across variants. */
  budgets?: readonly number[];
  /** Max sim duration per exploratory run. */
  maxDuration?: number;
}

export interface ExploreReport {
  conformancePassed: number;
  conformanceTotal: number;
  matrixRuns: number;
  matrixPassed: number;
  randomRuns: number;
  randomPassed: number;
  codecRuns: number;
  codecPassed: number;
  cancelRuns: number;
  cancelPassed: number;
  invariancePassed: number;
  invarianceTotal: number;
  failures: Array<{ battery: string; scenario: string; detail: string }>;
  highlights: string[];
}

export function runExploratorySuite(
  reg: LexiconRegistry,
  scenarios: readonly ScenarioFactory[],
  variants: readonly SpellVariant[],
  opts: ExploreOptions = {},
): ExploreReport {
  const rng = new Rng(opts.seed ?? 42);
  const nRandom = opts.randomMagics ?? 12;
  const nCodec = opts.codecSamples ?? 15;
  const nCancel = opts.cancelRuns ?? 6;
  const nInv = opts.invarianceTrials ?? 30;
  const budgets = opts.budgets ?? [10, 100];
  const maxDuration = opts.maxDuration ?? 4;

  const report: ExploreReport = {
    conformancePassed: 0,
    conformanceTotal: scenarios.length,
    matrixRuns: 0,
    matrixPassed: 0,
    randomRuns: 0,
    randomPassed: 0,
    codecRuns: 0,
    codecPassed: 0,
    cancelRuns: 0,
    cancelPassed: 0,
    invariancePassed: 0,
    invarianceTotal: nInv,
    failures: [],
    highlights: [],
  };

  let maxContacts = { n: 0, label: '' };
  let maxDelivered = { frac: 0, label: '' };
  let maxDefsReused = { insts: 0, defs: 0, label: '' };

  const withScenario = <T>(sf: ScenarioFactory, seed: number, fn: (sc: ReturnType<ScenarioFactory['create']>) => T): T => {
    const sc = sf.create({ stage: true, seed });
    try {
      return fn(sc);
    } finally {
      sc.dispose?.();
    }
  };

  // 1. Conformance checks on every scenario
  for (const sf of scenarios) {
    const errs = withScenario(sf, 1, (sc) => checkAdapter(sc.adapter, reg, sc.probe));
    if (!errs.length) report.conformancePassed++;
    else report.failures.push({ battery: 'conformance', scenario: sf.id, detail: errs.join('; ') });
  }

  // 2. Variant x Scenario x Budget matrix
  for (const v of variants) {
    const m = v.build(reg);
    const valErrs = validateMagic(m, reg);
    if (valErrs.length) {
      report.failures.push({ battery: 'validate-variant', scenario: v.id, detail: valErrs.join('; ') });
    }
    const canon = canonicalizeMagic(m, reg);
    if (canon.instances.length > canon.defs.length && canon.instances.length > maxDefsReused.insts) {
      maxDefsReused = { insts: canon.instances.length, defs: canon.defs.length, label: v.id };
    }
    for (const sf of scenarios) {
      if (v.domains?.length && !v.domains.includes(sf.domain)) continue;
      for (const B of budgets) {
        report.matrixRuns++;
        const res = withScenario(sf, 1, (sc) => runScenario(sc, reg, m, { budget: B, preset: v.defaultPreset, maxDuration }));
        if (!res.violations.length) {
          report.matrixPassed++;
          const contacts = res.events.filter((e) => e.type === 'carrier-contact').length;
          if (contacts > maxContacts.n) maxContacts = { n: contacts, label: `${v.id}@${sf.id}(B=${B})` };
          const frac = res.run.ledger.totalDelivered / Math.max(res.run.ledger.budget, 1e-12);
          if (frac > maxDelivered.frac) maxDelivered = { frac, label: `${v.id}@${sf.id}(B=${B})` };
        } else {
          report.failures.push({ battery: 'matrix', scenario: `${v.id}@${sf.id}(B=${B})`, detail: res.violations.join('; ') });
        }
      }
    }
  }

  // 3. Random DAG & mixed-family composed magic fuzzing across ALL scenarios
  const allLexes = [...new Set(scenarios.map((s) => s.lexicon))];
  for (const sf of scenarios) {
    const pool = [...new Set([sf.lexicon, ...allLexes])];
    for (let k = 0; k < nRandom; k++) {
      report.randomRuns++;
      const m = randomComposedMagic(reg, k % 3 === 0 ? pool : [sf.lexicon], rng, 1 + rng.int(5));
      const res = withScenario(sf, 100 + k, (sc) => runScenario(sc, reg, m, { budget: 1 + rng.next() * 200, maxDuration }));
      if (!res.violations.length) report.randomPassed++;
      else report.failures.push({ battery: 'random-dag', scenario: `${sf.id}#${k}`, detail: res.violations.join('; ') });
    }
  }

  // 4. Codec fuzzing (random tensor samples, lerp/slerp/crossover/mutate, random/corrupted tokens)
  const roots = [...new Set(scenarios.map((s) => s.lexicon))];
  for (const root of roots) {
    if (!reg.has(root)) continue;
    const space = new ConceptSpace(reg, root);
    const tc = new TensorCodec(space);
    const tok = new TokenCodec(space);
    const targetScenarios = scenarios.filter((s) => s.lexicon === root);
    const seedSpells = Array.from({ length: 4 }, () => randomFlowSpell(reg, root, rng));
    const seedVecs = seedSpells.map((s) => tc.encode(s, root));

    for (let k = 0; k < nCodec; k++) {
      let decoded: Spell;
      if (k % 5 === 0) decoded = tc.decode(sample(tc.size, 2.0, rng), root);
      else if (k % 5 === 1) decoded = tc.decode(lerp(pick(rng, seedVecs), pick(rng, seedVecs), rng.next()), root);
      else if (k % 5 === 2) decoded = tc.decode(slerp(pick(rng, seedVecs), pick(rng, seedVecs), rng.next()), root);
      else if (k % 5 === 3) decoded = tc.decode(mutate(crossover(tc, pick(rng, seedVecs), pick(rng, seedVecs), 1 + rng.int(SPELL_NODES - 1)), 0.5, rng), root);
      else {
        const randToks = Array.from({ length: 8 + rng.int(40) }, () => rng.int(VOCAB_SIZE));
        decoded = tok.decode(randToks, root);
      }
      const m = single(root, decoded, reg);
      const valErrs = validateMagic(m, reg);
      const sf = pick(rng, targetScenarios);
      report.codecRuns++;
      const res = withScenario(sf, 200 + k, (sc) => runScenario(sc, reg, m, { budget: 100, maxDuration }));
      if (!valErrs.length && !res.violations.length) report.codecPassed++;
      else report.failures.push({ battery: 'codec-fuzz', scenario: `${sf.id}#${k}`, detail: [...valErrs, ...res.violations].join('; ') });
    }
  }

  // 5. Mid-flight cancellation stress
  for (const sf of scenarios) {
    for (let k = 0; k < nCancel; k++) {
      report.cancelRuns++;
      const m = randomComposedMagic(reg, [sf.lexicon], rng, 3);
      const res = withScenario(sf, 300 + k, (sc) => runScenario(sc, reg, m, { budget: 120, maxDuration, cancelAt: 0.05 + rng.next() * 1.2 }));
      if (!res.violations.length) report.cancelPassed++;
      else report.failures.push({ battery: 'cancel', scenario: `${sf.id}#${k}`, detail: res.violations.join('; ') });
    }
  }

  // 6. Renumbering & definition-order invariance fuzz
  for (let k = 0; k < nInv; k++) {
    const m = canonicalizeMagic(randomComposedMagic(reg, allLexes, rng, 2 + rng.int(5)), reg);
    // Permute `defs` in reverse and check canonical hash matches identically!
    const permDefs = [...m.defs].reverse();
    const nDefs = m.defs.length;
    const permInsts = m.instances.map((i) => ({ ...i, spell: nDefs - 1 - i.spell }));
    const m2 = canonicalizeMagic({ ...m, defs: permDefs, instances: permInsts }, reg);
    if (magicHash(m) === magicHash(m2)) report.invariancePassed++;
    else report.failures.push({ battery: 'invariance', scenario: `trial#${k}`, detail: 'def permutation changed magicHash' });
  }

  if (maxContacts.n > 0) report.highlights.push(`most carrier contacts: ${maxContacts.n} (${maxContacts.label})`);
  if (maxDelivered.frac > 0) report.highlights.push(`peak flux delivery: ${(100 * maxDelivered.frac).toFixed(1)}% (${maxDelivered.label})`);
  if (maxDefsReused.insts > 0) report.highlights.push(`max def sharing: ${maxDefsReused.insts} instances sharing ${maxDefsReused.defs} defs (${maxDefsReused.label})`);
  return report;
}
