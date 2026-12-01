/**
 * Lexicon macros (R8): named, parameterised node subtrees declared by a lexicon.
 *
 * - Macros are authoring sugar. Projection expands them, so the canonical form, the codecs and the
 *   Performer never see one.
 * - Non-recursive by construction: a body may call only macros of ancestor lexicons or macros
 *   declared earlier in its own lexicon.
 * - Parameters are typed and bounded: a number in [min, max], or a concept of given kinds.
 *   A body field binds a number parameter affinely (`scale x value + offset`, then clamped by
 *   projection) or takes a concept parameter as is. There are no expressions.
 * - Macros are context-free: bodies cannot contain relays, because wiring belongs to the magic.
 */
import { clamp, finiteOr } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { BRANCHING, SPELL_DEPTH, WHENS } from './spec.ts';
import type { Binding, ConceptRef, Kind, MacroCall, MacroDecl } from './types.ts';

type Obj = Record<string, unknown>;
const isObj = (x: unknown): x is Obj => !!x && typeof x === 'object' && !Array.isArray(x);
const finite = (x: unknown): x is number => typeof x === 'number' && Number.isFinite(x);
const NAME_RE = /^[a-z][a-z0-9_-]*$/;

/** At most this many parameters per macro. */
export const MAX_PARAMS = 8;
/** Guard for nested expansion (unreachable for registered macros, which are acyclic). */
export const MAX_NESTING = 8;

export interface MacroInfo {
  ref: string;
  lexicon: string;
  decl: MacroDecl;
  /** Levels the expanded body occupies (1 = a single leaf node). It fits where depth + levels <= SPELL_DEPTH. */
  levels: number;
}

export function isBinding(x: unknown): x is Binding {
  return isObj(x) && typeof x.param === 'string' && Object.keys(x).every((k) => k === 'param' || k === 'scale' || k === 'offset');
}
export const isMacroCall = (x: unknown): x is MacroCall => isObj(x) && x.role === 'macro';

const qualify = (lexId: string, ref: string): string => (ref.includes(':') ? ref : `${lexId}:${ref}`);

// ---- expansion (total) ---------------------------------------------------------------------

export interface CallEnv {
  reg: LexiconRegistry;
  /** Concepts visible from the calling spell's lexicon. */
  concepts: ReadonlySet<ConceptRef>;
  /** Macros visible from the calling spell's lexicon. */
  macros: ReadonlySet<string>;
}

export type Args = Map<string, number | ConceptRef>;

/** Bind call arguments: valid ones are used (numbers clamped), anything else falls back to the default. */
export function bindArgs(decl: MacroDecl, input: unknown, env: CallEnv, errors?: string[], at = ''): Args {
  const args: Args = new Map();
  const given = isObj(input) ? input : {};
  for (const k of Object.keys(given)) if (!Object.hasOwn(decl.params, k)) errors?.push(`${at}: unknown argument '${k}' for macro '${decl.name}'`);
  for (const [name, p] of Object.entries(decl.params)) {
    const v = given[name];
    if (p.type === 'number') {
      if (finite(v)) {
        if (v < p.min || v > p.max) errors?.push(`${at}: argument '${name}' = ${v} is outside [${p.min}, ${p.max}]`);
        args.set(name, clamp(v, p.min, p.max));
      } else {
        if (v !== undefined) errors?.push(`${at}: argument '${name}' must be a finite number`);
        args.set(name, p.default);
      }
    } else {
      const kind = typeof v === 'string' && env.concepts.has(v) ? env.reg.kindOf(v) : undefined;
      const ok = kind !== undefined && (p.kinds as readonly Kind[]).includes(kind);
      if (v !== undefined && !ok) errors?.push(`${at}: argument '${name}' must be a visible ${p.kinds.join('|')} concept`);
      args.set(name, ok ? (v as string) : p.default);
    }
  }
  return args;
}

/** Substitute bindings: number bindings become scale x value + offset, concept bindings the concept. */
export function instantiate(t: unknown, args: ReadonlyMap<string, number | ConceptRef>): unknown {
  if (isBinding(t)) {
    const v = args.get(t.param);
    return typeof v === 'number' ? finiteOr(t.scale, 1) * v + finiteOr(t.offset, 0) : v;
  }
  if (Array.isArray(t)) return t.map((x) => instantiate(x, args));
  if (isObj(t)) {
    const o: Obj = {};
    for (const [k, v] of Object.entries(t)) o[k] = instantiate(v, args);
    return o;
  }
  return t;
}

/**
 * Expand one call into the macro body with its arguments bound, positioned by the call's share,
 * onset and when. Nested calls inside the body are left for projection to expand in turn.
 * Returns null when the macro is not visible from the calling spell's lexicon.
 */
export function expandCall(call: Obj, env: CallEnv, errors?: string[], at = ''): Obj | null {
  const ref = call.macro;
  const m = typeof ref === 'string' && env.macros.has(ref) ? env.reg.macro(ref) : undefined;
  if (!m) {
    errors?.push(`${at}: macro '${String(ref)}' is not visible from this spell's lexicon`);
    return null;
  }
  const body = instantiate(m.decl.body, bindArgs(m.decl, call.args, env, errors, at)) as Obj;
  return { ...body, share: call.share, onset: call.onset, when: call.when };
}

// ---- declaration rules ---------------------------------------------------------------------

/** Levels a template occupies, counting a nested call as its callee's levels. */
export function templateLevels(n: unknown, levelsOf: (ref: string) => number | undefined, lexId: string): number {
  if (!isObj(n)) return 0;
  if (n.role === 'macro') return typeof n.macro === 'string' ? (levelsOf(qualify(lexId, n.macro)) ?? 0) : 0;
  const kids = Array.isArray(n.children) ? n.children : [];
  return 1 + kids.reduce((m: number, c) => Math.max(m, templateLevels(c, levelsOf, lexId)), 0);
}

export interface MacroScope {
  lexId: string;
  /** Kind of a concept visible from the declaring lexicon (refs already qualified), or undefined. */
  kindOf: (ref: ConceptRef) => Kind | undefined;
  /** Macros callable from the body being checked: ancestors' plus earlier own macros. */
  callable: (ref: string) => MacroInfo | undefined;
}

const ENERGETIC = ['quantity', 'substance', 'modifier'] as const;
const CHANNEL_KINDS: Record<string, readonly Kind[]> = { emit: ['quantity', 'substance'], modify: ['modifier'] };
const NODE_ROLES = new Set(['emit', 'modify', 'carrier', 'react']);
const NON_NUMERIC = new Set(['role', 'children', 'channels', 'modifiers', 'sensor', 'shape', 'trigger', 'when', 'dir']);

/** Check one macro declaration (R8). `scope.callable` must not include the macro itself or later ones. */
export function validateMacro(m: unknown, scope: MacroScope): string[] {
  const errs: string[] = [];
  if (!isObj(m) || typeof m.name !== 'string' || !NAME_RE.test(m.name)) return [`macro name must match ${NAME_RE}`];
  const at = `macro '${m.name}'`;
  const params = isObj(m.params) ? m.params : null;
  if (!params) return [`${at}: params must be an object`];
  const names = Object.keys(params);
  if (names.length > MAX_PARAMS) errs.push(`${at}: at most ${MAX_PARAMS} parameters`);
  for (const [name, p] of Object.entries(params)) {
    const pa = `${at}: parameter '${name}'`;
    if (!NAME_RE.test(name)) errs.push(`${pa}: name must match ${NAME_RE}`);
    if (!isObj(p)) {
      errs.push(`${pa}: must be an object`);
      continue;
    }
    if (p.type === 'number') {
      if (!(finite(p.min) && finite(p.max) && p.min <= p.max)) errs.push(`${pa}: needs finite min <= max (parameters are bounded)`);
      else if (!(finite(p.default) && p.default >= p.min && p.default <= p.max)) errs.push(`${pa}: default must lie in [min, max]`);
    } else if (p.type === 'concept') {
      const kinds = Array.isArray(p.kinds) ? p.kinds : [];
      if (!kinds.length || kinds.some((k) => !(ENERGETIC as readonly unknown[]).includes(k))) errs.push(`${pa}: kinds must be a non-empty subset of ${ENERGETIC.join(', ')}`);
      const k = typeof p.default === 'string' ? scope.kindOf(qualify(scope.lexId, p.default)) : undefined;
      if (!k || !kinds.includes(k)) errs.push(`${pa}: default must be a visible concept of one of its kinds`);
    } else errs.push(`${pa}: type must be 'number' or 'concept'`);
  }
  if (errs.length) return errs;
  const P = params as MacroDecl['params'];

  const numeric = (v: unknown, where: string): void => {
    if (finite(v)) return;
    if (isBinding(v)) {
      const p = P[v.param];
      if (!p) errs.push(`${where}: binds unknown parameter '${v.param}'`);
      else if (p.type !== 'number') errs.push(`${where}: binds concept parameter '${v.param}' where a number is expected`);
      else if ((v.scale !== undefined && !finite(v.scale)) || (v.offset !== undefined && !finite(v.offset))) errs.push(`${where}: scale and offset must be finite`);
      return;
    }
    errs.push(`${where}: must be a number or a number binding`);
  };
  const concept = (v: unknown, kinds: readonly Kind[], where: string): void => {
    if (typeof v === 'string') {
      const k = scope.kindOf(qualify(scope.lexId, v));
      if (!k || !kinds.includes(k)) errs.push(`${where}: '${v}' must be a visible ${kinds.join('|')} concept`);
      return;
    }
    if (isBinding(v)) {
      const p = P[v.param];
      if (!p) errs.push(`${where}: binds unknown parameter '${v.param}'`);
      else if (p.type !== 'concept') errs.push(`${where}: binds number parameter '${v.param}' where a concept is expected`);
      else if (v.scale !== undefined || v.offset !== undefined) errs.push(`${where}: concept bindings take no scale or offset`);
      else if (p.kinds.some((k) => !kinds.includes(k))) errs.push(`${where}: parameter '${v.param}' allows ${p.kinds.join('|')} but this field takes ${kinds.join('|')}`);
      return;
    }
    errs.push(`${where}: must be a concept or a concept binding`);
  };

  const call = (n: Obj, where: string): void => {
    const ref = typeof n.macro === 'string' ? qualify(scope.lexId, n.macro) : '';
    const callee = scope.callable(ref);
    if (!callee) {
      errs.push(`${where}: macro '${String(n.macro)}' is not callable here (only ancestors' macros and earlier ones in this lexicon)`);
      return;
    }
    const args = isObj(n.args) ? n.args : {};
    for (const [k, v] of Object.entries(args)) {
      const cp = callee.decl.params[k];
      if (!cp) errs.push(`${where}: unknown argument '${k}' for '${ref}'`);
      else if (cp.type === 'number') numeric(v, `${where}.args.${k}`);
      else concept(v, cp.kinds, `${where}.args.${k}`);
    }
    for (const k of ['share', 'onset'] as const) if (n[k] !== undefined) numeric(n[k], `${where}.${k}`);
    if (n.when !== undefined && !(WHENS as readonly unknown[]).includes(n.when)) errs.push(`${where}.when: must be one of ${WHENS.join(', ')}`);
  };

  const node = (n: unknown, where: string, isRoot: boolean): void => {
    if (!isObj(n)) {
      errs.push(`${where}: must be a node object`);
      return;
    }
    if (isRoot) for (const k of ['share', 'onset', 'when']) if (k in n) errs.push(`${where}: the body root takes '${k}' from the call`);
    if (n.role === 'macro') return call(n, where);
    if (n.role === 'relay') {
      errs.push(`${where}: macros cannot contain relays (wiring between spells belongs to the magic)`);
      return;
    }
    if (typeof n.role !== 'string' || !NODE_ROLES.has(n.role)) {
      errs.push(`${where}: role must be emit, modify, carrier, react or macro`);
      return;
    }
    for (const [k, v] of Object.entries(n)) if (!NON_NUMERIC.has(k)) numeric(v, `${where}.${k}`);
    if (Array.isArray(n.dir)) n.dir.forEach((v, i) => numeric(v, `${where}.dir[${i}]`));
    const chans = (list: unknown, kinds: readonly Kind[], key: string): void =>
      (Array.isArray(list) ? list : []).forEach((c, i) => {
        const w = `${where}.${key}[${i}]`;
        if (!isObj(c)) return errs.push(`${w}: must be an object`);
        concept(c.concept, kinds, `${w}.concept`);
        numeric(c.weight, `${w}.weight`);
        numeric(c.value, `${w}.value`);
      });
    const ck = CHANNEL_KINDS[n.role];
    if (ck) chans(n.channels, ck, 'channels');
    if (n.role === 'carrier') chans(n.modifiers, ['modifier'], 'modifiers');
    if (n.shape !== undefined && n.role !== 'carrier') {
      // A region shape: a visible shape concept (never bound: concept parameters are energetic), numeric args.
      const sh = n.shape;
      if (!isObj(sh)) errs.push(`${where}.shape: must be {concept, args}`);
      else {
        concept(sh.concept, ['shape'], `${where}.shape.concept`);
        for (const [k, v] of Object.entries(isObj(sh.args) ? sh.args : {})) numeric(v, `${where}.shape.args.${k}`);
      }
    }
    if (n.role === 'react' && n.sensor !== null && n.sensor !== undefined) concept(n.sensor, ['quantity', 'substance'], `${where}.sensor`);
    const kids = n.role === 'carrier' || n.role === 'react' ? (Array.isArray(n.children) ? n.children : []) : [];
    if (kids.length > BRANCHING) errs.push(`${where}: more than ${BRANCHING} children`);
    kids.forEach((c, i) => node(c, `${where}.children[${i}]`, false));
  };

  node(m.body, `${at} body`, true);
  if (!errs.length) {
    const levels = templateLevels(m.body, (r) => scope.callable(r)?.levels, scope.lexId);
    if (levels > SPELL_DEPTH) errs.push(`${at}: expands to ${levels} levels; a spell has only ${SPELL_DEPTH}`);
  }
  return errs;
}

/** Qualify every concept and macro reference inside a template (for storage and hashing). */
export function qualifyTemplate(lexId: string, t: unknown, key = ''): unknown {
  if (typeof t === 'string') return key === 'macro' || key === 'concept' || key === 'sensor' || key === 'arg' ? qualify(lexId, t) : t;
  if (Array.isArray(t)) return t.map((x) => qualifyTemplate(lexId, x, key === 'dir' ? 'dir' : ''));
  if (isObj(t)) {
    const o: Obj = {};
    for (const [k, v] of Object.entries(t)) {
      if (k === 'args' && isObj(v)) {
        const a: Obj = {};
        for (const [ak, av] of Object.entries(v)) a[ak] = qualifyTemplate(lexId, av, 'arg');
        o[k] = a;
      } else o[k] = qualifyTemplate(lexId, v, k);
    }
    return o;
  }
  return t;
}
