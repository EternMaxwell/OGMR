/**
 * Lexicon macros (R8, `ogmr-lexicon/0.7`): named, parameterised micro-flow templates declared by a lexicon.
 *
 * A macro body is either a single FlowNode template or a bounded micro-flow fragment
 * `{ nodes, entry, edges }` (context-free: no `port` nodes). Projection expands macro calls before
 * canonicalisation, codecs or the Performer ever see them. Non-recursive by construction.
 */
import { clamp, finiteOr } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { EVENTS, SPELL_NODES } from './spec.ts';
import { KINDS, type Binding, type ConceptRef, type Kind, type MacroCall, type MacroDecl } from './types.ts';

type Obj = Record<string, unknown>;
const isObj = (x: unknown): x is Obj => !!x && typeof x === 'object' && !Array.isArray(x);
const finite = (x: unknown): x is number => typeof x === 'number' && Number.isFinite(x);
const NAME_RE = /^[a-z][a-z0-9_-]*$/;
const PARAM_RE = /^[a-z][a-zA-Z0-9_-]*$/;

export const MAX_PARAMS = 8;
export const MAX_NESTING = 8;

export interface MacroInfo {
  ref: string;
  lexicon: string;
  decl: MacroDecl;
  /** Total internal nodes the expanded fragment occupies (must be <= SPELL_NODES). */
  nodes: number;
}

export function isBinding(x: unknown): x is Binding {
  return isObj(x) && typeof x.param === 'string' && Object.keys(x).every((k) => k === 'param' || k === 'scale' || k === 'offset');
}
export const isMacroCall = (x: unknown): x is MacroCall => isObj(x) && x.role === 'macro';
export const isFlowFragment = (x: unknown): x is { nodes: unknown[]; entry?: unknown[]; edges?: unknown[] } => isObj(x) && Array.isArray(x.nodes);

const qualify = (lexId: string, ref: string): string => (ref.includes(':') ? ref : `${lexId}:${ref}`);

// ---- expansion (total) ---------------------------------------------------------------------

export interface CallEnv {
  reg: LexiconRegistry;
  concepts: ReadonlySet<ConceptRef>;
  macros: ReadonlySet<string>;
}

export type Args = Map<string, number | ConceptRef>;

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
 * Expand a macro call into a flow fragment `{ nodes, entry, edges }`.
 * A single-node body is wrapped as `{ nodes: [body], entry: [1], edges: [] }`.
 * If `call.onset` is supplied (> 0), it is added onto the entry nodes' onsets.
 */
export function expandCall(call: Obj, env: CallEnv, errors?: string[], at = ''): { nodes: unknown[]; entry: number[]; edges: unknown[] } | null {
  const ref = call.macro;
  const m = typeof ref === 'string' && env.macros.has(ref) ? env.reg.macro(ref) : undefined;
  if (!m) {
    errors?.push(`${at}: macro '${String(ref)}' is not visible from this spell's lexicon`);
    return null;
  }
  const body = instantiate(m.decl.body, bindArgs(m.decl, call.args, env, errors, at));
  const extraOnset = finite(call.onset) ? call.onset : 0;
  if (isFlowFragment(body)) {
    const nodes = body.nodes.map((n, i) => {
      const e = Array.isArray(body.entry) ? finiteOr(body.entry[i], 0) : i === 0 ? 1 : 0;
      if (extraOnset > 0 && e > 0 && isObj(n)) return { ...n, onset: finiteOr(n.onset, 0) + extraOnset };
      return n;
    });
    const entry = Array.isArray(body.entry) ? body.nodes.map((_, i) => finiteOr(body.entry![i], 0)) : body.nodes.map((_, i) => (i === 0 ? 1 : 0));
    const edges = Array.isArray(body.edges) ? body.edges : [];
    return { nodes, entry, edges };
  }
  if (isObj(body)) {
    const n = extraOnset > 0 ? { ...body, onset: finiteOr(body.onset, 0) + extraOnset } : body;
    return { nodes: [n], entry: [1], edges: [] };
  }
  return null;
}

// ---- declaration rules ---------------------------------------------------------------------

/** Total nodes a template expands to, counting nested macro calls as their callee's node count. */
export function templateNodes(t: unknown, nodesOf: (ref: string) => number | undefined, lexId: string): number {
  if (!isObj(t)) return 0;
  if (isFlowFragment(t)) return t.nodes.reduce((sum: number, n) => sum + templateNodes(n, nodesOf, lexId), 0);
  if (t.role === 'macro') return typeof t.macro === 'string' ? (nodesOf(qualify(lexId, t.macro)) ?? 0) : 0;
  return 1;
}

export interface MacroScope {
  lexId: string;
  kindOf: (ref: ConceptRef) => Kind | undefined;
  callable: (ref: string) => MacroInfo | undefined;
}

const NODE_ROLES = new Set(['emit', 'modulate', 'propagate', 'gate']);
const NON_NUMERIC = new Set(['role', 'channels', 'aspects', 'modifiers', 'sensor', 'scope', 'trigger']);

const NUMBER_PARAM_KEYS = new Set(['type', 'min', 'max', 'default', 'doc']);
const CONCEPT_PARAM_KEYS = new Set(['type', 'kinds', 'default', 'doc']);
const FRAGMENT_KEYS = new Set(['nodes', 'entry', 'edges']);

export function validateMacro(m: unknown, scope: MacroScope): string[] {
  const errs: string[] = [];
  if (!isObj(m) || typeof m.name !== 'string' || !NAME_RE.test(m.name)) return [`macro name must match ${NAME_RE}`];
  const at = `macro '${m.name}'`;
  if (m.doc !== undefined && typeof m.doc !== 'string') errs.push(`${at}: doc must be a string`);
  const params = isObj(m.params) ? m.params : null;
  if (!params) return [...errs, `${at}: params must be an object`];
  if (Object.keys(params).length > MAX_PARAMS) errs.push(`${at}: at most ${MAX_PARAMS} parameters`);
  for (const [name, p] of Object.entries(params)) {
    const pa = `${at}: parameter '${name}'`;
    if (!PARAM_RE.test(name)) errs.push(`${pa}: name must match ${PARAM_RE}`);
    if (!isObj(p)) {
      errs.push(`${pa}: must be an object`);
      continue;
    }
    if (p.doc !== undefined && typeof p.doc !== 'string') errs.push(`${pa}: doc must be a string`);
    if (p.type === 'number') {
      for (const k of Object.keys(p)) if (!NUMBER_PARAM_KEYS.has(k)) errs.push(`${pa}: unknown field '${k}'`);
      if (!(finite(p.min) && finite(p.max) && p.min <= p.max)) errs.push(`${pa}: needs finite min <= max`);
      else if (!(finite(p.default) && p.default >= p.min && p.default <= p.max)) errs.push(`${pa}: default must lie in [min, max]`);
    } else if (p.type === 'concept') {
      for (const k of Object.keys(p)) if (!CONCEPT_PARAM_KEYS.has(k)) errs.push(`${pa}: unknown field '${k}'`);
      const kinds = Array.isArray(p.kinds) ? p.kinds : [];
      if (!kinds.length || kinds.some((k) => !(KINDS as readonly unknown[]).includes(k))) errs.push(`${pa}: kinds must be a non-empty subset of ${KINDS.join(', ')}`);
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
      else if (p.kinds.some((k) => !kinds.includes(k))) errs.push(`${where}: parameter '${v.param}' allows ${p.kinds.join('|')} but field takes ${kinds.join('|')}`);
      return;
    }
    errs.push(`${where}: must be a concept or a concept binding`);
  };

  const checkCall = (n: Obj, where: string): void => {
    const ref = typeof n.macro === 'string' ? qualify(scope.lexId, n.macro) : '';
    const callee = scope.callable(ref);
    if (!callee) {
      errs.push(`${where}: macro '${String(n.macro)}' is not callable here`);
      return;
    }
    const args = isObj(n.args) ? n.args : {};
    for (const [k, v] of Object.entries(args)) {
      const cp = callee.decl.params[k];
      if (!cp) errs.push(`${where}: unknown argument '${k}' for '${ref}'`);
      else if (cp.type === 'number') numeric(v, `${where}.args.${k}`);
      else concept(v, cp.kinds, `${where}.args.${k}`);
    }
    if (n.onset !== undefined) numeric(n.onset, `${where}.onset`);
  };

  const checkNode = (n: unknown, where: string): void => {
    if (!isObj(n)) {
      errs.push(`${where}: must be a node object`);
      return;
    }
    if (n.role === 'macro') return checkCall(n, where);
    if (n.role === 'port') {
      errs.push(`${where}: macros cannot contain ports (wiring between spells belongs to Magic)`);
      return;
    }
    if (typeof n.role !== 'string' || !NODE_ROLES.has(n.role)) {
      errs.push(`${where}: role must be emit, modulate, propagate, gate or macro`);
      return;
    }
    for (const [k, v] of Object.entries(n)) if (!NON_NUMERIC.has(k)) numeric(v, `${where}.${k}`);
    const chans = (list: unknown, kinds: readonly Kind[], key: string): void =>
      (Array.isArray(list) ? list : []).forEach((c, i) => {
        const w = `${where}.${key}[${i}]`;
        if (!isObj(c)) return errs.push(`${w}: must be an object`);
        concept(c.concept, kinds, `${w}.concept`);
        numeric(c.weight, `${w}.weight`);
        numeric(c.value, `${w}.value`);
      });
    if (n.role === 'emit') {
      chans(n.channels, ['signal'], 'channels');
      chans(n.aspects, ['modulation'], 'aspects');
    } else if (n.role === 'modulate') {
      chans(n.channels, ['modulation'], 'channels');
    } else if (n.role === 'propagate') {
      chans(n.modifiers, ['modulation'], 'modifiers');
    } else if (n.role === 'gate') {
      if (n.trigger !== undefined && n.trigger !== 'periodic' && n.trigger !== 'sense') {
        errs.push(`${where}.trigger: must be 'periodic' or 'sense'`);
      }
      if (n.sensor !== null && n.sensor !== undefined) concept(n.sensor, ['signal'], `${where}.sensor`);
      chans(n.aspects, ['modulation'], 'aspects');
    }
    if (n.scope !== undefined) {
      const sc = n.scope;
      if (!isObj(sc)) errs.push(`${where}.scope: must be {concept, args}`);
      else {
        concept(sc.concept, ['scope'], `${where}.scope.concept`);
        for (const [k, v] of Object.entries(isObj(sc.args) ? sc.args : {})) numeric(v, `${where}.scope.args.${k}`);
      }
    }
  };

  if (isFlowFragment(m.body)) {
    for (const k of Object.keys(m.body)) if (!FRAGMENT_KEYS.has(k)) errs.push(`${at} body: unknown field '${k}'`);
    const count = m.body.nodes.length;
    if (count < 1) errs.push(`${at} body: fragment must have at least 1 node`);
    m.body.nodes.forEach((n, i) => checkNode(n, `${at} body.nodes[${i}]`));
    if (m.body.entry !== undefined) {
      if (!Array.isArray(m.body.entry) || m.body.entry.length !== count) errs.push(`${at} body.entry: must have one weight per node`);
      else m.body.entry.forEach((w, i) => numeric(w, `${at} body.entry[${i}]`));
    }
    if (m.body.edges !== undefined) {
      if (!Array.isArray(m.body.edges)) errs.push(`${at} body.edges: must be an array`);
      else
        m.body.edges.forEach((e, i) => {
          const w = `${at} body.edges[${i}]`;
          if (!isObj(e)) return errs.push(`${w}: must be {from, event, to, weight}`);
          if (!Number.isInteger(e.from) || !Number.isInteger(e.to) || (e.from as number) < 0 || (e.to as number) >= count || (e.from as number) >= (e.to as number))
            errs.push(`${w}: edges must satisfy 0 <= from < to < ${count}`);
          if (!(EVENTS as readonly unknown[]).includes(e.event)) errs.push(`${w}.event: must be one of ${EVENTS.join(', ')}`);
          numeric(e.weight, `${w}.weight`);
        });
    }
  } else {
    checkNode(m.body, `${at} body`);
  }

  if (!errs.length) {
    const total = templateNodes(m.body, (r) => scope.callable(r)?.nodes, scope.lexId);
    if (total > SPELL_NODES) errs.push(`${at}: expands to ${total} nodes; a spell has at most ${SPELL_NODES}`);
  }
  return errs;
}

export function qualifyTemplate(lexId: string, t: unknown, key = ''): unknown {
  if (typeof t === 'string') return key === 'macro' || key === 'concept' || key === 'sensor' || key === 'arg' ? qualify(lexId, t) : t;
  if (Array.isArray(t)) return t.map((x) => qualifyTemplate(lexId, x, ''));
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
