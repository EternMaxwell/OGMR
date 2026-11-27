/**
 * Total projection of arbitrary input onto a valid Magic, plus strict validation for authoring.
 * `projectMagic` never throws: it is the safety boundary every decoder and the Performer use.
 */
import { canonicalJson } from '../util/hash.ts';
import { clamp, finiteOr } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { BRANCHING, CHANNELS, FORMAT, MAGIC_SPELLS, SPELL_DEPTH, clampParam } from './spec.ts';
import type { Channel, Kind, Magic, Spell, SpellNode } from './types.ts';

type Obj = Record<string, unknown>;
const isObj = (x: unknown): x is Obj => !!x && typeof x === 'object' && !Array.isArray(x);
const arr = (x: unknown): unknown[] => (Array.isArray(x) ? x : []);
const unit = (x: unknown, d = 0): number => clamp(finiteOr(x, d), 0, 1);

/**
 * Scale weights down so they sum to at most 1 (never up: the remainder is a deliberate sink).
 * Sums within 1e-9 of 1 are left alone so 12-digit canonical rounding stays a projection fixed point.
 */
export function capWeights(ws: number[]): number[] {
  const s = ws.reduce((a, b) => a + b, 0);
  return s > 1 + 1e-9 ? ws.map((w) => w / s) : ws;
}

interface Ctx {
  reg: LexiconRegistry | undefined;
  visible: ReadonlySet<string> | null;
  spellIndex: number;
  spellCount: number;
}

function conceptOk(ctx: Ctx, ref: unknown, kinds: readonly Kind[]): ref is string {
  if (typeof ref !== 'string' || !ref.includes(':')) return false;
  if (!ctx.reg) return true;
  if (ctx.visible && !ctx.visible.has(ref)) return false;
  const k = ctx.reg.kindOf(ref);
  return k !== undefined && kinds.includes(k);
}

function projectChannels(ctx: Ctx, input: unknown, kinds: readonly Kind[], mode: 'sign' | 'strength'): Channel[] {
  const out: Channel[] = [];
  for (const c of arr(input)) {
    if (!isObj(c) || !conceptOk(ctx, c.concept, kinds)) continue;
    const weight = Math.max(0, finiteOr(c.weight, 0));
    let value: number;
    if (mode === 'sign') {
      const decl = ctx.reg?.energetic(c.concept);
      const signed = !ctx.reg || (decl?.kind === 'quantity' && decl.signed);
      value = finiteOr(c.value, 1) < 0 && signed ? -1 : 1;
    } else value = clampParam('strength', c.value);
    const same = out.find((x) => x.concept === c.concept && (mode === 'strength' || x.value === value));
    if (same) same.weight += weight;
    else out.push({ concept: c.concept, weight, value });
  }
  // Keep the CHANNELS heaviest, but preserve input order (ordering is the canonicaliser's job).
  const kept = out
    .map((c, i) => ({ c, i }))
    .sort((a, b) => b.c.weight - a.c.weight || a.i - b.i)
    .slice(0, CHANNELS)
    .sort((a, b) => a.i - b.i)
    .map((x) => x.c);
  const ws = capWeights(kept.map((c) => c.weight));
  return kept.map((c, i) => ({ ...c, weight: ws[i]! }));
}

function projectChildren(ctx: Ctx, input: unknown, depth: number): SpellNode[] {
  if (depth >= SPELL_DEPTH) return [];
  const nodes = arr(input)
    .map((x) => projectNode(ctx, x, depth))
    .filter((n): n is SpellNode => n !== null);
  const kept = nodes
    .map((n, i) => ({ n, i }))
    .sort((a, b) => b.n.share - a.n.share || a.i - b.i)
    .slice(0, BRANCHING)
    .sort((a, b) => a.i - b.i)
    .map((x) => x.n);
  const ws = capWeights(kept.map((n) => n.share));
  kept.forEach((n, i) => (n.share = ws[i]!));
  return kept;
}

export function projectNode(ctx: Ctx, x: unknown, depth: number): SpellNode | null {
  if (!isObj(x)) return null;
  const base = {
    share: unit(x.share, 1),
    onset: clampParam('onset', x.onset),
    when: x.when === 'end' ? ('end' as const) : ('start' as const),
  };
  const region = { radius: clampParam('radius', x.radius), coneCos: clampParam('coneCos', x.coneCos) };
  switch (x.role) {
    case 'emit': {
      const d = arr(x.dir);
      return {
        role: 'emit',
        ...base,
        duration: clampParam('duration', x.duration),
        ...region,
        falloff: clampParam('falloff', x.falloff),
        dir: [clampParam('dir', d[0]), clampParam('dir', d[1]), clampParam('dir', d[2])],
        channels: projectChannels(ctx, x.channels, ['quantity', 'substance'], 'sign'),
      };
    }
    case 'modify':
      return {
        role: 'modify',
        ...base,
        duration: clampParam('duration', x.duration),
        ...region,
        channels: projectChannels(ctx, x.channels, ['modifier'], 'strength'),
      };
    case 'carrier':
      return {
        role: 'carrier',
        ...base,
        duration: clampParam('duration', x.duration),
        speed: clampParam('speed', x.speed),
        yaw: clampParam('yaw', x.yaw),
        pitch: clampParam('pitch', x.pitch),
        spread: clampParam('spread', x.spread),
        count: clampParam('count', x.count),
        gravityScale: clampParam('gravityScale', x.gravityScale),
        bodyRadius: clampParam('bodyRadius', x.bodyRadius),
        children: projectChildren(ctx, x.children, depth + 1),
      };
    case 'react': {
      const trigger = x.trigger === 'sense' ? 'sense' : 'periodic';
      return {
        role: 'react',
        ...base,
        duration: clampParam('duration', x.duration),
        trigger,
        sensor: trigger === 'sense' && conceptOk(ctx, x.sensor, ['quantity']) ? x.sensor : null,
        polarity: finiteOr(x.polarity, 1) < 0 ? -1 : 1,
        threshold: clampParam('threshold', x.threshold),
        cooldown: clampParam('cooldown', x.cooldown),
        perFire: clampParam('perFire', x.perFire),
        ...region,
        children: projectChildren(ctx, x.children, depth + 1),
      };
    }
    case 'relay': {
      const targets: Array<{ spell: number; weight: number }> = [];
      for (const t of arr(x.targets)) {
        if (!isObj(t)) continue;
        const j = finiteOr(t.spell, -1);
        if (!Number.isInteger(j) || j <= ctx.spellIndex || j >= ctx.spellCount) continue;
        const w = Math.max(0, finiteOr(t.weight, 0));
        const same = targets.find((y) => y.spell === j);
        if (same) same.weight += w;
        else targets.push({ spell: j, weight: w });
      }
      targets.sort((a, b) => a.spell - b.spell);
      const ws = capWeights(targets.map((t) => t.weight));
      return { role: 'relay', ...base, targets: targets.map((t, i) => ({ spell: t.spell, weight: ws[i]! })) };
    }
    default:
      return null;
  }
}

/** Project anything onto a structurally valid Magic. Unknown concepts are dropped when a registry is given. */
export function projectMagic(input: unknown, reg?: LexiconRegistry): Magic {
  const o = isObj(input) ? input : {};
  const lexicon = typeof o.lexicon === 'string' ? o.lexicon : '';
  const visible = reg && reg.has(lexicon) ? new Set(reg.visible(lexicon)) : reg ? new Set<string>() : null;
  const spellsIn = arr(o.spells).slice(0, MAGIC_SPELLS);
  const n = spellsIn.length;
  const spells: Spell[] = spellsIn.map((s, i) => {
    const so = isObj(s) ? s : {};
    const ctx: Ctx = { reg, visible, spellIndex: i, spellCount: n };
    const root = projectNode(ctx, so.root, 0);
    if (root) root.share = 1;
    return { root, join: so.join === 'all' ? 'all' : 'each', window: clampParam('window', so.window) };
  });
  const entryIn = arr(o.entry);
  const entry = capWeights(spells.map((_, i) => Math.max(0, finiteOr(entryIn[i], 0))));
  const pins: Record<string, string> = {};
  if (isObj(o.pins)) for (const [k, v] of Object.entries(o.pins)) if (typeof v === 'string') pins[k] = v;
  return { format: FORMAT, lexicon, ...(Object.keys(pins).length ? { pins } : {}), entry, spells };
}

/** Strict authoring validation. Anything `projectMagic` would change is reported. */
export function validateMagic(m: unknown, reg: LexiconRegistry): string[] {
  const errs: string[] = [];
  if (!isObj(m)) return ['magic must be an object'];
  if (m.format !== FORMAT) errs.push(`format must be '${FORMAT}'`);
  if (typeof m.lexicon !== 'string' || !reg.has(m.lexicon)) errs.push(`lexicon '${String(m.lexicon)}' is not registered`);
  if (isObj(m.pins))
    for (const [id, h] of Object.entries(m.pins)) if (reg.hash(id) !== h) errs.push(`pin mismatch for lexicon '${id}'`);
  const spells = arr(m.spells);
  if (spells.length > MAGIC_SPELLS) errs.push(`at most ${MAGIC_SPELLS} spells`);
  if (arr(m.entry).length !== spells.length) errs.push('entry must have one weight per spell');
  const visible = typeof m.lexicon === 'string' && reg.has(m.lexicon) ? new Set(reg.visible(m.lexicon)) : new Set<string>();
  const walk = (n: unknown, path: string, depth: number, i: number): void => {
    if (!isObj(n)) return;
    if (depth >= SPELL_DEPTH) errs.push(`${path}: deeper than ${SPELL_DEPTH} levels`);
    for (const c of arr(n.channels)) {
      if (isObj(c) && typeof c.concept === 'string' && !visible.has(c.concept)) errs.push(`${path}: concept '${c.concept}' is not visible from '${String(m.lexicon)}'`);
    }
    if (n.role === 'relay')
      for (const t of arr(n.targets)) if (isObj(t) && !(finiteOr(t.spell, -1) > i)) errs.push(`${path}: relay targets must point to later spells`);
    const kids = arr(n.children);
    if (kids.length > BRANCHING) errs.push(`${path}: more than ${BRANCHING} children`);
    kids.forEach((k, j) => walk(k, `${path}.children[${j}]`, depth + 1, i));
  };
  spells.forEach((s, i) => walk(isObj(s) ? s.root : null, `spells[${i}].root`, 0, i));
  if (!errs.length && canonicalJson(projectMagic(m, reg)) !== canonicalJson(m))
    errs.push('magic is not in projected form (a value is out of range, a share sum exceeds 1, or a field is missing)');
  return errs;
}
