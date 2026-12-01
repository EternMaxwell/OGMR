/**
 * Total projection of arbitrary input onto a valid Magic, plus strict validation for authoring.
 * `projectMagic` never throws: it is the safety boundary every decoder and the Performer use.
 */
import { canonicalJson } from '../util/hash.ts';
import { clamp, finiteOr } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { expandCall, MAX_NESTING, type CallEnv } from './macro.ts';
import { BRANCHING, CARRIER_MODIFIERS, CHANNELS, FORMAT, SPELL_DEPTH, WHENS, clampParam, parentSlot, type When } from './spec.ts';
import type { Channel, Kind, Link, Magic, RelayNode, ShapeUse, Spell, SpellNode } from './types.ts';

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
  /** Macros callable from the magic's lexicon (null without a registry: calls are dropped). */
  macros: ReadonlySet<string> | null;
  nesting: number;
}

function conceptOk(ctx: Ctx, ref: unknown, kinds: readonly Kind[]): ref is string {
  if (typeof ref !== 'string' || !ref.includes(':')) return false;
  if (!ctx.reg) return true;
  if (ctx.visible && !ctx.visible.has(ref)) return false;
  const k = ctx.reg.kindOf(ref);
  return k !== undefined && kinds.includes(k);
}

function projectChannels(ctx: Ctx, input: unknown, kinds: readonly Kind[], mode: 'sign' | 'strength', cap = CHANNELS): Channel[] {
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
  return softCap(out, cap);
}

/**
 * Keep at most `k` channels, continuously. Every weight is reduced by the (k+1)-th largest weight,
 * so a channel that falls out of the top k has already faded to zero as it does, and the dropped
 * mass dissipates through the channel sink. With k or fewer channels nothing changes. Input order
 * is preserved (ordering is the canonicaliser's job).
 */
export function softCap(channels: Channel[], k: number): Channel[] {
  let kept = channels;
  if (channels.length > k) {
    const cut = channels.map((c) => c.weight).sort((a, b) => b - a)[k]!;
    // At most k weights are strictly above the (k+1)-th largest, so at most k survive.
    kept = channels.map((c) => ({ ...c, weight: c.weight - cut })).filter((c) => c.weight > 0);
  }
  const ws = capWeights(kept.map((c) => c.weight));
  return kept.map((c, i) => ({ ...c, weight: ws[i]! }));
}

/**
 * A region's shape: kept only if it names a visible shape concept. Every declared parameter takes the
 * given argument clamped to its range, or its default; anything else is dropped. Without a registry
 * the finite arguments are kept as given.
 */
function projectShape(ctx: Ctx, x: unknown): ShapeUse | null {
  if (!isObj(x) || !conceptOk(ctx, x.concept, ['shape'])) return null;
  const given = isObj(x.args) ? x.args : {};
  const decl = ctx.reg?.concept(x.concept)?.decl;
  const args: Record<string, number> = {};
  if (decl?.kind === 'shape') for (const [k, p] of Object.entries(decl.params ?? {})) args[k] = clamp(finiteOr(given[k], p.default), p.min, p.max);
  else if (!ctx.reg) for (const [k, v] of Object.entries(given)) if (typeof v === 'number' && Number.isFinite(v)) args[k] = v;
  return { concept: x.concept, args };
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
    when: (WHENS as readonly unknown[]).includes(x.when) ? (x.when as When) : ('start' as const),
  };
  const shape = projectShape(ctx, x.shape);
  const region = { radius: clampParam('radius', x.radius), coneCos: clampParam('coneCos', x.coneCos), ...(shape ? { shape } : {}) };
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
        growth: clampParam('growth', x.growth),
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
        fan: clampParam('fan', x.fan),
        count: clampParam('count', x.count),
        bodyRadius: clampParam('bodyRadius', x.bodyRadius),
        perContact: clampParam('perContact', x.perContact),
        modifiers: projectChannels(ctx, x.modifiers, ['modifier'], 'strength', CARRIER_MODIFIERS),
        children: projectChildren(ctx, x.children, depth + 1),
      };
    case 'react': {
      const trigger = x.trigger === 'sense' ? 'sense' : 'periodic';
      return {
        role: 'react',
        ...base,
        duration: clampParam('duration', x.duration),
        trigger,
        sensor: trigger === 'sense' && conceptOk(ctx, x.sensor, ['quantity', 'substance']) ? x.sensor : null,
        polarity: finiteOr(x.polarity, 1) < 0 ? -1 : 1,
        threshold: clampParam('threshold', x.threshold),
        cooldown: clampParam('cooldown', x.cooldown),
        perFire: clampParam('perFire', x.perFire),
        sweep: clampParam('sweep', x.sweep),
        ...region,
        children: projectChildren(ctx, x.children, depth + 1),
      };
    }
    case 'relay': {
      const port = finiteOr(x.port, -1);
      const r: RelayNode & { targets?: unknown[] } = { role: 'relay', ...base, port: Number.isInteger(port) && port >= 0 ? port : -1 };
      // Inline targets are authoring shorthand; projectMagic turns them into links and removes them.
      if (Array.isArray(x.targets)) r.targets = x.targets;
      return r;
    }
    case 'macro': {
      // R8: macros expand before anything else sees the magic, then the expansion is projected.
      if (!ctx.reg || !ctx.macros || ctx.nesting >= MAX_NESTING) return null;
      const ex = expandCall(x, { reg: ctx.reg, concepts: ctx.visible ?? new Set(), macros: ctx.macros });
      return ex ? projectNode({ ...ctx, nesting: ctx.nesting + 1 }, ex, depth) : null;
    }
    default:
      return null;
  }
}

/** The first path at which two JSON values differ, for error messages. */
function firstDifference(a: unknown, b: unknown, path = '$'): string | null {
  if (canonicalJson(a) === canonicalJson(b)) return null;
  if (isObj(a) && isObj(b)) {
    for (const k of new Set([...Object.keys(a), ...Object.keys(b)])) {
      const d = firstDifference(a[k], b[k], `${path}.${k}`);
      if (d) return d;
    }
  } else if (Array.isArray(a) && Array.isArray(b) && a.length === b.length) {
    for (let i = 0; i < a.length; i++) {
      const d = firstDifference(a[i], b[i], `${path}[${i}]`);
      if (d) return d;
    }
  }
  return `${path} (${JSON.stringify(a) ?? 'missing'} would become ${JSON.stringify(b) ?? 'missing'})`;
}

/** Replace each macro call in a node tree by its projected expansion, reporting bad calls. */
function inlineCalls(ctx: Ctx, env: CallEnv, n: unknown, path: string, depth: number, errs: string[]): unknown {
  if (!isObj(n)) return n;
  if (n.role === 'macro') {
    const ex = expandCall(n, env, errs, path);
    if (!ex) return null;
    const levels = env.reg.macro(String(n.macro))?.levels ?? 0;
    if (depth + levels > SPELL_DEPTH) errs.push(`${path}: macro '${String(n.macro)}' needs ${levels} levels but only ${SPELL_DEPTH - depth} remain here`);
    return projectNode({ ...ctx, nesting: ctx.nesting + 1 }, ex, depth);
  }
  if (Array.isArray(n.children)) return { ...n, children: n.children.map((c, k) => inlineCalls(ctx, env, c, `${path}.children[${k}]`, depth + 1, errs)) };
  return n;
}

/**
 * Registration check for a lexicon's macros: each body, expanded with its default arguments at a
 * spell root, must already be in projected form.
 */
export function checkMacroDefaults(reg: LexiconRegistry, lexId: string): string[] {
  const errs: string[] = [];
  const visible = new Set(reg.visible(lexId));
  const macros = new Set(reg.visibleMacros(lexId));
  const env: CallEnv = { reg, concepts: visible, macros };
  const ctx: Ctx = { reg, visible, macros, nesting: 0 };
  for (const m of reg.get(lexId)?.macros ?? []) {
    const at = `macro '${m.name}'`;
    const ex = expandCall({ role: 'macro', macro: `${lexId}:${m.name}` }, env, errs, at);
    if (!ex) continue;
    const body = inlineCalls(ctx, env, { ...ex, share: 1, onset: 0, when: 'start' }, `${at} body`, 0, errs);
    const diff = firstDifference(body, projectNode(ctx, body, 0));
    if (diff) errs.push(`${at}: with default arguments the body is not in projected form at ${diff}`);
  }
  return errs;
}

function ctxFor(reg: LexiconRegistry | undefined, lexicon: string): Ctx {
  const visible = reg && reg.has(lexicon) ? new Set(reg.visible(lexicon)) : reg ? new Set<string>() : null;
  const macros = reg && reg.has(lexicon) ? new Set(reg.visibleMacros(lexicon)) : null;
  return { reg, visible, macros, nesting: 0 };
}

/** The relay nodes of a tree in pre-order. */
export function relaysOf(n: SpellNode | null, out: RelayNode[] = []): RelayNode[] {
  if (!n) return out;
  if (n.role === 'relay') out.push(n);
  if (n.role === 'carrier' || n.role === 'react') for (const c of n.children) relaysOf(c, out);
  return out;
}

/**
 * Project one spell. Its relays get distinct ports: a valid port is kept the first time it appears,
 * and every other relay takes the smallest unused number, in pre-order. Returns the inline relay
 * targets (authoring shorthand) by port, for the magic to turn into links.
 */
function projectSpellIn(ctx: Ctx, input: unknown): { spell: Spell; inline: Map<number, unknown[]> } {
  const so = isObj(input) ? input : {};
  const root = projectNode(ctx, so.root, 0);
  if (root) root.share = 1;
  const relays = relaysOf(root) as Array<RelayNode & { targets?: unknown[] }>;
  const used = new Set<number>();
  const fresh: Array<RelayNode & { targets?: unknown[] }> = [];
  for (const r of relays) {
    if (r.port >= 0 && !used.has(r.port)) used.add(r.port);
    else fresh.push(r);
  }
  let next = 0;
  for (const r of fresh) {
    while (used.has(next)) next++;
    r.port = next;
    used.add(next);
  }
  const inline = new Map<number, unknown[]>();
  for (const r of relays) {
    if (r.targets) inline.set(r.port, r.targets);
    delete r.targets;
  }
  return { spell: { root, join: so.join === 'all' ? 'all' : 'each', window: clampParam('window', so.window) }, inline };
}

/**
 * Project one spell on its own (the unit the codecs work on): its relays are open ports. Its lexicon
 * is the argument; a `lexicon` field on the input belongs to a magic and is ignored and dropped.
 */
export function projectSpell(input: unknown, reg: LexiconRegistry | undefined, lexicon: string): Spell {
  return projectSpellIn(ctxFor(reg, lexicon), input).spell;
}

/** The lexicon a spell of a magic is written against: its own, or else the magic's. */
/** What lexicon bookkeeping needs of a magic, authored (with macro calls) or projected. */
export interface LexiconView {
  lexicon: string;
  spells: readonly object[];
}

export const spellLexicon = (m: LexiconView, i: number): string => {
  const own = (m.spells[i] as { lexicon?: unknown } | undefined)?.lexicon;
  return typeof own === 'string' ? own : m.lexicon;
};

/**
 * Every lexicon a magic depends on, sorted: its own, each spell's, and all their ancestors (an
 * ancestor's declarations are part of what a descendant's concepts mean). A strictly valid magic
 * pins exactly these.
 */
export function usedLexicons(m: LexiconView, reg: LexiconRegistry): string[] {
  const out = new Set<string>();
  const ids = new Set([m.lexicon, ...m.spells.map((_, i) => spellLexicon(m, i))]);
  for (const id of ids) {
    const line = reg.lineage(id);
    for (const l of line.length ? line : [id]) out.add(l);
  }
  return [...out].sort();
}

/** The lexicon an input spell names, if it names one (a string); otherwise the magic's. */
const lexiconOfInput = (s: unknown, fallback: string): string => (isObj(s) && typeof s.lexicon === 'string' ? s.lexicon : fallback);

/**
 * Merge links that share a source port and a target, cap each port's weights at a total of 1, and
 * order them by source spell, source port, target.
 */
export function mergeLinks(links: readonly Link[]): Link[] {
  const byPort = new Map<string, Map<number, number>>();
  for (const l of links) {
    const k = `${l.from.spell}:${l.from.port}`;
    const m = byPort.get(k) ?? new Map<number, number>();
    m.set(l.to, (m.get(l.to) ?? 0) + l.weight);
    byPort.set(k, m);
  }
  const out: Link[] = [];
  for (const [k, m] of byPort) {
    const [spell, port] = k.split(':').map(Number) as [number, number];
    const tos = [...m.keys()].sort((a, b) => a - b);
    const ws = capWeights(tos.map((t) => m.get(t)!));
    tos.forEach((to, i) => out.push({ from: { spell, port }, to, weight: ws[i]! }));
  }
  return out.sort((a, b) => a.from.spell - b.from.spell || a.from.port - b.from.port || a.to - b.to);
}

/**
 * Project anything onto a structurally valid Magic. Unknown concepts are dropped when a registry is
 * given. There is no limit on spells or links: a link is kept when it leaves an existing port and
 * points to a later spell.
 */
export function projectMagic(input: unknown, reg?: LexiconRegistry): Magic {
  const o = isObj(input) ? input : {};
  const lexicon = typeof o.lexicon === 'string' ? o.lexicon : '';
  // Each spell sees its own lexicon's lineage; a spell names a lexicon only where it differs.
  const ctxs = new Map<string, Ctx>();
  const ctxOf = (lex: string): Ctx => ctxs.get(lex) ?? ctxs.set(lex, ctxFor(reg, lex)).get(lex)!;
  const projected = arr(o.spells).map((s) => {
    const lex = lexiconOfInput(s, lexicon);
    const x = projectSpellIn(ctxOf(lex), s);
    if (lex !== lexicon) x.spell = { lexicon: lex, ...x.spell };
    return x;
  });
  const spells = projected.map((x) => x.spell);
  const n = spells.length;
  const ports = spells.map((s) => new Set(relaysOf(s.root).map((r) => r.port)));
  const raw: Link[] = [];
  const add = (spell: unknown, port: unknown, to: unknown, weight: unknown): void => {
    const i = finiteOr(spell, -1);
    const k = finiteOr(port, -1);
    const j = finiteOr(to, -1);
    if (!Number.isInteger(i) || i < 0 || i >= n || !ports[i]!.has(k) || !Number.isInteger(j) || j <= i || j >= n) return;
    raw.push({ from: { spell: i, port: k }, to: j, weight: Math.max(0, finiteOr(weight, 0)) });
  };
  projected.forEach(({ inline }, i) => inline.forEach((ts, port) => ts.forEach((t) => isObj(t) && add(i, port, t.spell, t.weight))));
  for (const l of arr(o.links)) if (isObj(l) && isObj(l.from)) add(l.from.spell, l.from.port, l.to, l.weight);
  const entryIn = arr(o.entry);
  const entry = capWeights(spells.map((_, i) => Math.max(0, finiteOr(entryIn[i], 0))));
  const pins: Record<string, string> = {};
  if (isObj(o.pins)) for (const [k, v] of Object.entries(o.pins)) if (typeof v === 'string') pins[k] = v;
  return { format: FORMAT, lexicon, ...(Object.keys(pins).length ? { pins } : {}), entry, spells, links: mergeLinks(raw) };
}

/** Strict authoring validation. Anything `projectMagic` would change is reported. */
export function validateMagic(m: unknown, reg: LexiconRegistry): string[] {
  const errs: string[] = [];
  if (!isObj(m)) return ['magic must be an object'];
  if (m.format !== FORMAT) errs.push(`format must be '${FORMAT}'`);
  if (typeof m.lexicon !== 'string' || !reg.has(m.lexicon)) errs.push(`lexicon '${String(m.lexicon)}' is not registered`);
  if (m.pins !== undefined && !isObj(m.pins)) errs.push('pins must be an object');
  const pinned = isObj(m.pins) ? m.pins : {};
  for (const [id, h] of Object.entries(pinned)) if (reg.hash(id) !== h) errs.push(`pin mismatch for lexicon '${id}'`);
  // Pins are strict: exactly the lexicons the magic depends on, so a performed magic always says
  // which versions it means (a mixed magic pins every family it uses).
  if (Array.isArray(m.spells)) {
    const used = usedLexicons({ lexicon: typeof m.lexicon === 'string' ? m.lexicon : '', spells: (m.spells as unknown[]).map((s) => (isObj(s) && typeof s.lexicon === 'string' ? { lexicon: s.lexicon } : {})) }, reg);
    for (const id of used) if (reg.has(id) && !(id in pinned)) errs.push(`lexicon '${id}' is used but not pinned`);
    for (const id of Object.keys(pinned)) if (!used.includes(id)) errs.push(`pin for lexicon '${id}', which the magic does not use`);
  }
  const spells = arr(m.spells);
  if (arr(m.entry).length !== spells.length) errs.push('entry must have one weight per spell');
  if (!Array.isArray(m.links)) errs.push('links must be an array (it may be empty)');
  arr(m.links).forEach((l, k) => {
    if (!isObj(l) || !isObj(l.from)) return errs.push(`links[${k}]: must be {from: {spell, port}, to, weight}`);
    if (!(finiteOr(l.to, -1) > finiteOr(l.from.spell, Infinity))) errs.push(`links[${k}]: must point to a later spell`);
  });
  const magicLex = typeof m.lexicon === 'string' ? m.lexicon : '';
  // Each spell is checked against its own lexicon (the magic's unless it names another).
  const views = new Map<string, { visible: Set<string>; macros: Set<string> }>();
  const viewOf = (lex: string): { visible: Set<string>; macros: Set<string> } => {
    let v = views.get(lex);
    if (!v) {
      const known = reg.has(lex);
      v = { visible: new Set(known ? reg.visible(lex) : []), macros: new Set(known ? reg.visibleMacros(lex) : []) };
      views.set(lex, v);
    }
    return v;
  };
  spells.forEach((s, i) => {
    if (!isObj(s) || s.lexicon === undefined) return;
    if (typeof s.lexicon !== 'string' || !reg.has(s.lexicon)) errs.push(`spells[${i}]: lexicon '${String(s.lexicon)}' is not registered`);
  });
  // Macro calls are checked, then replaced by their projected expansion: a call must be valid,
  // but clamping inside an expansion is the macro's defined semantics, not an authoring error.
  const inlined = spells.map((s, i) => {
    if (!isObj(s)) return s;
    const { visible, macros } = viewOf(lexiconOfInput(s, magicLex));
    const env: CallEnv = { reg, concepts: visible, macros };
    const ctx: Ctx = { reg, visible, macros, nesting: 0 };
    return { ...s, root: inlineCalls(ctx, env, s.root, `spells[${i}].root`, 0, errs) };
  });
  const x: Obj = { ...m, spells: inlined };
  const walk = (n: unknown, path: string, depth: number, lex: string): void => {
    if (!isObj(n)) return;
    const { visible } = viewOf(lex);
    if (depth >= SPELL_DEPTH) errs.push(`${path}: deeper than ${SPELL_DEPTH} levels`);
    if (isObj(n.shape) && typeof n.shape.concept === 'string' && !visible.has(n.shape.concept)) errs.push(`${path}: shape '${n.shape.concept}' is not visible from '${lex}'`);
    for (const c of [...arr(n.channels), ...arr(n.modifiers)]) {
      if (isObj(c) && typeof c.concept === 'string' && !visible.has(c.concept)) errs.push(`${path}: concept '${c.concept}' is not visible from '${lex}'`);
    }
    if (n.role === 'relay' && n.targets !== undefined) errs.push(`${path}: relay targets are authoring shorthand; a strictly valid magic wires ports with links`);
    const kids = arr(n.children);
    if (kids.length > BRANCHING) errs.push(`${path}: more than ${BRANCHING} children`);
    kids.forEach((k, j) => walk(k, `${path}.children[${j}]`, depth + 1, lex));
  };
  inlined.forEach((s, i) => walk(isObj(s) ? s.root : null, `spells[${i}].root`, 0, lexiconOfInput(s, magicLex)));
  const diff = errs.length ? null : firstDifference(x, projectMagic(x, reg));
  if (diff) errs.push(`magic is not in projected form at ${diff}`);
  return errs;
}

/**
 * The node at a complete-tree slot of one spell, as Performer events and run views name it, or null.
 * Slots refer to the canonical magic a run performs (`run.magic`), not to the input.
 */
export function nodeAt(m: Magic, spell: number, slot: number): SpellNode | null {
  const path: number[] = [];
  for (let s = slot; s > 0; s = parentSlot(s)) path.unshift((s - 1) % BRANCHING);
  let n: SpellNode | null = m.spells[spell]?.root ?? null;
  for (const k of path) n = n && (n.role === 'carrier' || n.role === 'react') ? (n.children[k] ?? null) : null;
  return n;
}
