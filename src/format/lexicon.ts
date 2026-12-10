/**
 * Lexicon declaration rules (`ogmr-lexicon/0.7` / 0013) and registry for lexicons and bridges.
 * Three operational kinds: `signal`, `modulation`, `scope`, plus lexicon-declared parameter ranges
 * and non-recursive flow-fragment macros.
 */
import { contentHash } from '../util/hash.ts';
import { qualifyTemplate, templateNodes, validateMacro, type MacroInfo } from './macro.ts';
import { checkMacroDefaults } from './magic.ts';
import {
  BRIDGE_FORMAT, DEFAULT_RANGES, LEXICON_FORMAT, LEXICON_RANGE_KEYS, SCOPE_PARAMS,
  type LexiconRangeKey, type Range,
} from './spec.ts';
import {
  KINDS,
  type Bridge,
  type ConceptDecl,
  type ConceptRef,
  type Degrade,
  type FluxDecl,
  type Kind,
  type Lexicon,
  type LexiconRanges,
  type MacroDecl,
  type ScopeDecl,
  type SignalDecl,
} from './types.ts';

export class LexiconError extends Error {
  readonly errors: string[];
  constructor(what: string, errors: string[]) {
    super(`${what}:\n  - ${errors.join('\n  - ')}`);
    this.errors = errors;
  }
}

export interface ResolvedConcept {
  ref: ConceptRef;
  lexicon: string;
  decl: ConceptDecl;
}

const ID_RE = /^[a-z][a-z0-9_.-]*$/;
const NAME_RE = /^[a-z][a-z0-9_-]*$/;
const PARAM_RE = /^[a-z][a-zA-Z0-9_-]*$/;

const LEXICON_KEYS = new Set(['format', 'id', 'version', 'extends', 'doc', 'ranges', 'concepts', 'macros']);
const BASE_KEYS = ['kind', 'name', 'doc', 'meta'];
const CONCEPT_KEYS: Record<Kind, Set<string>> = {
  signal: new Set([...BASE_KEYS, 'cost', 'signed', 'senseRange', 'refines', 'degrade']),
  modulation: new Set([...BASE_KEYS, 'cost', 'algebra', 'neutral', 'bounds', 'refines', 'degrade']),
  scope: new Set([...BASE_KEYS, 'params', 'refines']),
};
const RANGE_KEYS = new Set(['min', 'max', 'default', 'log', 'doc']);

export const qualify = (lexId: string, ref: string): ConceptRef => (ref.includes(':') ? ref : `${lexId}:${ref}`);

const isObj = (x: unknown): x is Record<string, unknown> => !!x && typeof x === 'object' && !Array.isArray(x);
const finite = (x: unknown): x is number => typeof x === 'number' && Number.isFinite(x);

function validateDegradeTargets(
  list: readonly unknown[],
  at: string,
  srcKind: Kind,
  targetLexId: string,
  resolveKind: (ref: ConceptRef) => Kind | undefined,
  errs: string[],
  label: string,
  sumNote: string,
): void {
  let sum = 0;
  for (const d of list) {
    if (!isObj(d) || typeof d.to !== 'string' || !finite(d.weight)) {
      errs.push(`${at}: ${label} must be {to, weight, sign?}`);
      continue;
    }
    for (const k of Object.keys(d)) if (k !== 'to' && k !== 'weight' && k !== 'sign') errs.push(`${at}: unknown ${label} field '${k}'`);
    if (d.weight < 0 || d.weight > 1) errs.push(`${at}: weight ${d.weight} outside [0,1]`);
    if (d.sign !== undefined && d.sign !== 1 && d.sign !== -1) errs.push(`${at}: sign must be 1 or -1`);
    sum += d.weight;
    const dst = qualify(targetLexId, d.to);
    const dk = resolveKind(dst);
    if (!dk) errs.push(`${at}: target '${dst}' is not visible from '${targetLexId}'`);
    else if (dk !== srcKind) errs.push(`${at}: target '${dst}' (${dk}) incompatible with ${srcKind}`);
  }
  if (sum > 1 + 1e-9) errs.push(`${at}: weights sum to ${sum} > 1 (${sumNote})`);
}

function validateRange(r: unknown, at: string, errs: string[]): void {
  if (!isObj(r)) {
    errs.push(`${at}: must be {min, max, default, log?, doc?}`);
    return;
  }
  for (const k of Object.keys(r)) if (!RANGE_KEYS.has(k)) errs.push(`${at}: unknown field '${k}'`);
  if (!(finite(r.min) && finite(r.max) && r.min < r.max)) errs.push(`${at}: needs finite min < max`);
  else if (!(finite(r.default) && r.default >= r.min && r.default <= r.max)) errs.push(`${at}: default must lie in [min, max]`);
  if (r.log !== undefined && typeof r.log !== 'boolean') errs.push(`${at}: log must be boolean`);
  if (r.log === true && finite(r.min) && !(r.min > 0)) errs.push(`${at}: log range requires min > 0`);
  if (r.doc !== undefined && typeof r.doc !== 'string') errs.push(`${at}: doc must be a string`);
}

export class LexiconRegistry {
  private readonly lexicons = new Map<string, Lexicon>();
  private readonly hashes = new Map<string, string>();
  private readonly concepts = new Map<ConceptRef, ResolvedConcept>();
  private readonly bridgeMaps = new Map<ConceptRef, Degrade[][]>();
  private readonly bridgeList: Bridge[] = [];
  private readonly macroMap = new Map<string, MacroInfo>();
  private readonly rangeCache = new Map<string, Record<LexiconRangeKey, Range>>();
  private readonly scopeParamCache = new Map<ConceptRef, Array<[string, Range]>>();
  private readonly refinesCache = new Map<ConceptRef, ReadonlyArray<{ ref: ConceptRef; sign: 1 | -1 }>>();

  /** Validate and register a lexicon. All refs are stored fully qualified. Throws LexiconError. */
  add(input: Lexicon): this {
    const errors = validateLexicon(input, this);
    if (errors.length) throw new LexiconError(`invalid lexicon '${String((input as { id?: unknown }).id)}'`, errors);
    this.registerNormalized(normalizeLexicon(input));
    return this;
  }

  /** @internal Insert an already-validated normalized lexicon. */
  registerNormalized(lex: Lexicon): void {
    this.lexicons.set(lex.id, lex);
    this.hashes.set(lex.id, contentHash(lex));
    this.rangeCache.delete(lex.id);
    for (const c of lex.concepts) {
      const ref = `${lex.id}:${c.name}`;
      this.concepts.set(ref, { ref, lexicon: lex.id, decl: c });
      this.scopeParamCache.delete(ref);
      this.refinesCache.delete(ref);
    }
    for (const m of lex.macros ?? []) {
      const ref = `${lex.id}:${m.name}`;
      this.macroMap.set(ref, {
        ref,
        lexicon: lex.id,
        decl: m,
        nodes: templateNodes(m.body, (r) => this.macroMap.get(r)?.nodes, lex.id),
      });
    }
  }

  /** @internal Lightweight copy containing only `exts` lineage, for pure dry-run macro checks. */
  scratchWith(exts: readonly string[], lex: Lexicon): LexiconRegistry {
    const tmp = new LexiconRegistry();
    const added = new Set<string>();
    for (const p of exts) {
      for (const id of this.lineage(p)) {
        if (added.has(id)) continue;
        added.add(id);
        const existing = this.lexicons.get(id);
        if (existing) tmp.registerNormalized(existing);
      }
    }
    tmp.registerNormalized(lex);
    return tmp;
  }

  macro(ref: string): MacroInfo | undefined {
    return this.macroMap.get(ref);
  }

  visibleMacros(id: string): string[] {
    const out: string[] = [];
    for (const l of this.lineage(id)) for (const m of this.lexicons.get(l)!.macros ?? []) out.push(`${l}:${m.name}`);
    return out;
  }

  addBridge(input: Bridge): this {
    const errors = validateBridge(input, this);
    if (errors.length) throw new LexiconError(`invalid bridge '${String((input as { id?: unknown }).id)}'`, errors);
    const b: Bridge = {
      ...input,
      map: input.map.map((m) => ({
        from: qualify(input.from, m.from),
        to: m.to.map((d) => ({ to: qualify(input.to, d.to), weight: d.weight, sign: d.sign ?? 1 })),
      })),
    };
    this.bridgeList.push(b);
    for (const m of b.map) {
      const list = this.bridgeMaps.get(m.from) ?? [];
      list.push(m.to);
      this.bridgeMaps.set(m.from, list);
    }
    return this;
  }

  has(id: string): boolean {
    return this.lexicons.has(id);
  }
  get(id: string): Lexicon | undefined {
    return this.lexicons.get(id);
  }
  hash(id: string): string | undefined {
    return this.hashes.get(id);
  }
  get bridges(): readonly Bridge[] {
    return this.bridgeList;
  }
  concept(ref: ConceptRef): ResolvedConcept | undefined {
    return this.concepts.get(ref);
  }
  allConcepts(): ResolvedConcept[] {
    return [...this.concepts.values()];
  }
  flux(ref: ConceptRef): FluxDecl | undefined {
    const d = this.concepts.get(ref)?.decl;
    return d && d.kind !== 'scope' ? d : undefined;
  }
  kindOf(ref: ConceptRef): Kind | undefined {
    return this.concepts.get(ref)?.decl.kind;
  }
  costOf(ref: ConceptRef): number {
    return this.flux(ref)?.cost ?? Number.NaN;
  }
  bridgeTargets(ref: ConceptRef): readonly Degrade[][] {
    return this.bridgeMaps.get(ref) ?? [];
  }

  /** Effective parameter ranges for a lexicon (defaults -> ancestors -> own). */
  rangesOf(id: string): Record<LexiconRangeKey, Range> {
    const hit = this.rangeCache.get(id);
    if (hit) return hit;
    const out: Record<LexiconRangeKey, Range> = { ...DEFAULT_RANGES };
    for (const l of this.lineage(id)) {
      const rs = this.lexicons.get(l)?.ranges;
      if (rs) for (const k of LEXICON_RANGE_KEYS) if (rs[k]) out[k] = rs[k]!;
    }
    if (this.lexicons.has(id)) this.rangeCache.set(id, out);
    return out;
  }

  /** Threshold range for a `gate` observing `sensor` in `lexicon`: nearest `senseRange` along `refines`, else lexicon's `threshold`. */
  thresholdRange(lexicon: string, sensor: ConceptRef | null): Range {
    if (sensor) {
      const decl = this.concepts.get(sensor)?.decl;
      if (decl?.kind === 'signal' && decl.senseRange) return decl.senseRange;
      for (const anc of this.refinesChain(sensor)) {
        const ad = this.concepts.get(anc.ref)?.decl;
        if (ad?.kind === 'signal' && ad.senseRange) return ad.senseRange;
      }
    }
    return this.rangesOf(lexicon).threshold;
  }

  /** Effective parameters of a `scope` concept: parent's effective params in order, then own params. */
  scopeParams(ref: ConceptRef): Array<[string, Range]> {
    const hit = this.scopeParamCache.get(ref);
    if (hit) return hit;
    const d = this.concepts.get(ref)?.decl;
    if (d?.kind !== 'scope') return [];
    const chain: ScopeDecl[] = [];
    const seen = new Set<string>();
    let cur: ConceptRef | undefined = ref;
    while (cur && !seen.has(cur)) {
      seen.add(cur);
      const decl: ConceptDecl | undefined = this.concepts.get(cur)?.decl;
      if (decl?.kind !== 'scope') break;
      chain.unshift(decl);
      cur = decl.refines?.parent;
    }
    const out: Array<[string, Range]> = [];
    for (const sc of chain) {
      for (const [k, r] of Object.entries(sc.params ?? {})) out.push([k, r]);
    }
    this.scopeParamCache.set(ref, out);
    return out;
  }

  /** All lexicons in `id`'s lineage (ancestors depth-first, then `id`), deduplicated. */
  lineage(id: string): string[] {
    const out: string[] = [];
    const seen = new Set<string>();
    const walk = (x: string): void => {
      if (seen.has(x) || !this.lexicons.has(x)) return;
      seen.add(x);
      for (const p of this.lexicons.get(x)!.extends ?? []) walk(p);
      out.push(x);
    };
    walk(id);
    return out;
  }

  /** Every concept visible from `id` (its lineage), in deterministic declaration order. */
  visible(id: string): ConceptRef[] {
    const out: ConceptRef[] = [];
    for (const l of this.lineage(id)) for (const c of this.lexicons.get(l)!.concepts) out.push(`${l}:${c.name}`);
    return out;
  }

  /** Ancestors along `refines`, nearest first, with cumulative sign (+1 for scopes). */
  refinesChain(ref: ConceptRef): ReadonlyArray<{ ref: ConceptRef; sign: 1 | -1 }> {
    const hit = this.refinesCache.get(ref);
    if (hit) return hit;
    const out: Array<{ ref: ConceptRef; sign: 1 | -1 }> = [];
    const seen = new Set<string>([ref]);
    let cur = this.concepts.get(ref)?.decl;
    let sign: 1 | -1 = 1;
    while (cur && cur.refines) {
      const next = cur.refines.parent;
      const stepSign: 1 | -1 = 'sign' in cur.refines && cur.refines.sign === -1 ? -1 : 1;
      sign = (sign * stepSign) as 1 | -1;
      if (seen.has(next)) break;
      seen.add(next);
      out.push({ ref: next, sign });
      cur = this.concepts.get(next)?.decl;
    }
    if (this.concepts.has(ref)) this.refinesCache.set(ref, out);
    return out;
  }
}

function normalizeRange(r: Range): Range {
  const out: { min: number; max: number; default: number; log?: boolean; doc?: string } = {
    min: r.min,
    max: r.max,
    default: r.default,
  };
  if (r.log) out.log = true;
  if (r.doc) out.doc = r.doc;
  return out;
}

/** Qualify every reference inside a lexicon and drop empty optional fields so the hash is canonical. */
export function normalizeLexicon(lex: Lexicon): Lexicon {
  const q = (r: string): string => qualify(lex.id, r);
  const concepts = lex.concepts.map((c): ConceptDecl => {
    const baseMeta = c.meta && Object.keys(c.meta).length ? { meta: structuredClone(c.meta) } : {};
    const baseDoc = c.doc ? { doc: c.doc } : {};
    if (c.kind === 'scope') {
      const params: Record<string, Range> = {};
      if (c.params) for (const [k, r] of Object.entries(c.params)) params[k] = normalizeRange(r);
      return {
        kind: 'scope',
        name: c.name,
        ...baseDoc,
        ...baseMeta,
        ...(Object.keys(params).length ? { params } : {}),
        ...(c.refines ? { refines: { parent: q(c.refines.parent) } } : {}),
      };
    }
    const rels = {
      ...(c.refines ? { refines: { parent: q(c.refines.parent), sign: c.refines.sign ?? (1 as const) } } : {}),
      ...(c.degrade?.length ? { degrade: c.degrade.map((d) => ({ to: q(d.to), weight: d.weight, sign: d.sign ?? (1 as const) })) } : {}),
    };
    if (c.kind === 'signal') {
      const s: SignalDecl = {
        kind: 'signal',
        name: c.name,
        ...baseDoc,
        ...baseMeta,
        cost: c.cost,
        ...(c.signed ? { signed: true } : {}),
        ...(c.senseRange ? { senseRange: normalizeRange(c.senseRange) } : {}),
        ...rels,
      };
      return s;
    }
    return {
      kind: 'modulation',
      name: c.name,
      ...baseDoc,
      ...baseMeta,
      algebra: c.algebra,
      neutral: c.neutral,
      bounds: [c.bounds[0], c.bounds[1]],
      cost: c.cost,
      ...rels,
    };
  });
  const macros = lex.macros?.map((m): MacroDecl => {
    const params: MacroDecl['params'] = {};
    for (const [k, p] of Object.entries(m.params)) {
      params[k] = p.type === 'concept' ? { ...p, kinds: [...p.kinds], default: q(p.default) } : { ...p };
    }
    return { ...m, params, body: qualifyTemplate(lex.id, m.body) as MacroDecl['body'] };
  });
  const ranges: LexiconRanges = {};
  if (lex.ranges) for (const k of LEXICON_RANGE_KEYS) if (lex.ranges[k]) ranges[k] = normalizeRange(lex.ranges[k]!);
  return {
    format: LEXICON_FORMAT,
    id: lex.id,
    version: lex.version,
    ...(lex.extends?.length ? { extends: [...lex.extends] } : {}),
    ...(lex.doc ? { doc: lex.doc } : {}),
    ...(Object.keys(ranges).length ? { ranges } : {}),
    concepts,
    ...(macros?.length ? { macros } : {}),
  };
}

/** Check all lexicon declaration rules without mutating `reg`. */
export function validateLexicon(lex: unknown, reg: LexiconRegistry): string[] {
  const errs: string[] = [];
  if (!isObj(lex)) return ['lexicon must be an object'];
  for (const k of Object.keys(lex)) if (!LEXICON_KEYS.has(k)) errs.push(`lexicon: unknown field '${k}'`);
  if (lex.format !== LEXICON_FORMAT) errs.push(`format must be '${LEXICON_FORMAT}'`);
  if (typeof lex.id !== 'string' || !ID_RE.test(lex.id)) errs.push(`id '${String(lex.id)}' must match ${ID_RE}`);
  else if (reg.has(lex.id)) errs.push(`lexicon '${lex.id}' is already registered`);
  if (typeof lex.version !== 'string' || !lex.version.length) errs.push('version must be a non-empty string');
  if (lex.doc !== undefined && typeof lex.doc !== 'string') errs.push('doc must be a string');
  const exts = Array.isArray(lex.extends) ? lex.extends : lex.extends === undefined ? [] : null;
  if (exts === null) errs.push('extends must be an array of lexicon ids');
  else {
    const seenExts = new Set<string>();
    for (const p of exts) {
      if (typeof p !== 'string' || !reg.has(p)) errs.push(`extended lexicon '${String(p)}' is not registered (R9)`);
      else if (seenExts.has(p)) errs.push(`duplicate extended lexicon '${p}'`);
      else seenExts.add(p);
      if (p === lex.id) errs.push('lexicon cannot extend itself (R9)');
    }
  }
  if (lex.ranges !== undefined) {
    if (!isObj(lex.ranges)) errs.push('ranges must be an object');
    else {
      const allowed = new Set<string>(LEXICON_RANGE_KEYS);
      for (const [k, v] of Object.entries(lex.ranges)) {
        if (!allowed.has(k)) errs.push(`ranges.${k}: unknown range key (allowed: ${LEXICON_RANGE_KEYS.join(', ')})`);
        else validateRange(v, `ranges.${k}`, errs);
      }
    }
  }
  if (!Array.isArray(lex.concepts)) {
    errs.push('concepts must be an array');
    return errs;
  }
  if (lex.macros !== undefined && !Array.isArray(lex.macros)) errs.push('macros must be an array');
  if (errs.length) return errs;

  const lexId = lex.id as string;
  const visible = new Map<ConceptRef, Kind>();
  for (const p of exts!) for (const r of reg.visible(p)) visible.set(r, reg.kindOf(r)!);

  const own = new Map<ConceptRef, Record<string, unknown>>();
  for (const [i, c] of (lex.concepts as unknown[]).entries()) {
    const at = `concepts[${i}]`;
    if (!isObj(c)) {
      errs.push(`${at} must be an object`);
      continue;
    }
    if (typeof c.name !== 'string' || !NAME_RE.test(c.name)) errs.push(`${at}: name '${String(c.name)}' invalid`);
    const kind = c.kind as Kind;
    if (!(KINDS as readonly unknown[]).includes(kind)) {
      errs.push(`${at}: unknown kind '${String(c.kind)}' (R1)`);
      continue;
    }
    for (const k of Object.keys(c)) if (!CONCEPT_KEYS[kind].has(k)) errs.push(`${at} (${String(c.name)}): unknown field '${k}'`);
    if (c.doc !== undefined && typeof c.doc !== 'string') errs.push(`${at} (${String(c.name)}): doc must be a string`);
    if (c.meta !== undefined && !isObj(c.meta)) errs.push(`${at} (${String(c.name)}): meta must be an object`);
    const ref = `${lexId}:${String(c.name)}`;
    if (own.has(ref)) errs.push(`${at}: duplicate concept name '${String(c.name)}'`);
    own.set(ref, c);
    visible.set(ref, kind);
  }

  for (const [ref, c] of own) {
    const at = `concept '${ref}'`;
    const kind = c.kind as Kind;
    if (kind === 'scope') {
      if (c.params !== undefined) {
        if (!isObj(c.params)) errs.push(`${at}: params must be an object`);
        else {
          for (const [k, p] of Object.entries(c.params)) {
            if (!PARAM_RE.test(k)) errs.push(`${at}.params.${k}: parameter name must match ${PARAM_RE}`);
            validateRange(p, `${at}.params.${k}`, errs);
          }
        }
      }
      if (c.refines !== undefined) {
        if (!isObj(c.refines) || typeof c.refines.parent !== 'string') errs.push(`${at}: refines must be {parent}`);
        else {
          for (const k of Object.keys(c.refines)) if (k !== 'parent') errs.push(`${at}.refines: unknown field '${k}'`);
          const target = qualify(lexId, c.refines.parent);
          const tk = visible.get(target);
          if (!tk) errs.push(`${at}: refines target '${target}' is not visible`);
          else if (tk !== 'scope') errs.push(`${at}: scope refines target '${target}' must be a scope`);
        }
      }
      continue;
    }

    // Flux-carrying kinds (`signal`, `modulation`)
    if (!finite(c.cost) || c.cost <= 0) errs.push(`${at}: cost must be finite and > 0 (R5)`);
    if (kind === 'signal') {
      if (c.signed !== undefined && typeof c.signed !== 'boolean') errs.push(`${at}: signed must be boolean`);
      if (c.senseRange !== undefined) validateRange(c.senseRange, `${at}.senseRange`, errs);
    } else if (kind === 'modulation') {
      if (c.algebra !== 'multiplicative' && c.algebra !== 'offset') errs.push(`${at}: modulation algebra must be multiplicative|offset (R3)`);
      const b = c.bounds;
      if (!Array.isArray(b) || b.length !== 2 || !finite(b[0]) || !finite(b[1]) || !finite(c.neutral) || !(b[0] <= c.neutral && c.neutral <= b[1]))
        errs.push(`${at}: modulation needs bounds [lo, hi] with lo <= neutral <= hi (R3)`);
      else if (c.algebra === 'multiplicative' && (b[0] <= 0 || c.neutral <= 0)) errs.push(`${at}: multiplicative modulation needs positive bounds and neutral`);
    }

    if (c.refines !== undefined) {
      if (!isObj(c.refines) || typeof c.refines.parent !== 'string') errs.push(`${at}: refines must be {parent, sign?}`);
      else {
        for (const k of Object.keys(c.refines)) if (k !== 'parent' && k !== 'sign') errs.push(`${at}.refines: unknown field '${k}'`);
        const target = qualify(lexId, c.refines.parent);
        const tk = visible.get(target);
        if (!tk) errs.push(`${at}: refines target '${target}' is not visible`);
        else if (tk !== kind) errs.push(`${at}: refines target '${target}' must be the same kind (${kind}, got ${tk})`);
        if (c.refines.sign !== undefined && c.refines.sign !== 1 && c.refines.sign !== -1) errs.push(`${at}: refines sign must be 1 or -1`);
      }
    }
    if (c.degrade !== undefined) {
      if (!Array.isArray(c.degrade)) errs.push(`${at}: degrade must be an array`);
      else validateDegradeTargets(c.degrade, at, kind, lexId, (r) => visible.get(r), errs, 'degrade entry', 'R6');
    }
  }

  // R6: acyclicity of refines and degrade edges among this lexicon's own concepts.
  const edges = (ref: ConceptRef): ConceptRef[] => {
    const c = own.get(ref);
    if (!c) return [];
    const out: ConceptRef[] = [];
    if (isObj(c.refines) && typeof c.refines.parent === 'string') out.push(qualify(lexId, c.refines.parent));
    if (Array.isArray(c.degrade)) for (const d of c.degrade) if (isObj(d) && typeof d.to === 'string') out.push(qualify(lexId, d.to));
    return out;
  };
  const state = new Map<ConceptRef, 1 | 2>();
  const dfs = (u: ConceptRef): boolean => {
    state.set(u, 1);
    for (const v of edges(u)) {
      if (!own.has(v)) continue;
      if (state.get(v) === 1 || (!state.has(v) && dfs(v))) return true;
    }
    state.set(u, 2);
    return false;
  };
  for (const r of own.keys()) if (!state.has(r) && dfs(r)) errs.push(`lexicon '${lexId}': cycle in refines/degrade relations (R6)`);

  // Check inherited scope parameter counts and name collisions (once acyclic).
  if (!errs.length) {
    const collectScopeParams = (ref: ConceptRef): string[] => {
      const c = own.get(ref);
      if (!c) return reg.scopeParams(ref).map(([k]) => k);
      const parent = isObj(c.refines) && typeof c.refines.parent === 'string' ? collectScopeParams(qualify(lexId, c.refines.parent)) : [];
      const ownNames = isObj(c.params) ? Object.keys(c.params) : [];
      for (const k of ownNames) if (parent.includes(k)) errs.push(`concept '${ref}': parameter '${k}' already declared by ancestor scope`);
      return [...parent, ...ownNames];
    };
    for (const [ref, c] of own) {
      if (c.kind !== 'scope') continue;
      const all = collectScopeParams(ref);
      if (all.length > SCOPE_PARAMS) errs.push(`concept '${ref}': ${all.length} total parameters (including inherited) exceed limit ${SCOPE_PARAMS}`);
    }
  }

  // R8: macros.
  const macros = Array.isArray(lex.macros) ? (lex.macros as unknown[]) : [];
  if (macros.length && !errs.length) {
    const callable = new Map<string, MacroInfo>();
    for (const p of exts!) for (const r of reg.visibleMacros(p)) callable.set(r, reg.macro(r)!);
    const seenMacros = new Set<string>();
    const MACRO_KEYS = new Set(['name', 'doc', 'params', 'body']);
    for (const m of macros) {
      if (isObj(m)) for (const k of Object.keys(m)) if (!MACRO_KEYS.has(k)) errs.push(`macro '${String(m.name)}': unknown field '${k}'`);
      if (isObj(m) && typeof m.name === 'string') {
        if (own.has(`${lexId}:${m.name}`)) errs.push(`macro '${m.name}': name collides with a concept in '${lexId}'`);
        if (seenMacros.has(m.name)) errs.push(`duplicate macro name '${m.name}'`);
        seenMacros.add(m.name);
      }
      const me = validateMacro(m, { lexId, kindOf: (r) => visible.get(r), callable: (r) => callable.get(r) });
      errs.push(...me);
      if (!me.length && isObj(m)) {
        const ref = `${lexId}:${String(m.name)}`;
        const nodes = templateNodes(m.body, (r) => callable.get(r)?.nodes, lexId);
        callable.set(ref, { ref, lexicon: lexId, decl: m as unknown as MacroDecl, nodes });
      }
    }
    if (!errs.length) {
      const tmp = reg.scratchWith(exts!, normalizeLexicon(lex as unknown as Lexicon));
      errs.push(...checkMacroDefaults(tmp, lexId));
    }
  }
  return errs;
}

export function validateBridge(b: unknown, reg: LexiconRegistry): string[] {
  const errs: string[] = [];
  if (!isObj(b)) return ['bridge must be an object'];
  const BRIDGE_KEYS = new Set(['format', 'id', 'from', 'to', 'map']);
  for (const k of Object.keys(b)) if (!BRIDGE_KEYS.has(k)) errs.push(`bridge: unknown field '${k}'`);
  if (b.format !== BRIDGE_FORMAT) errs.push(`format must be '${BRIDGE_FORMAT}'`);
  if (typeof b.id !== 'string' || !ID_RE.test(b.id)) errs.push('invalid bridge id');
  else if (reg.bridges.some((x) => x.id === b.id)) errs.push(`bridge '${b.id}' is already registered`);
  if (typeof b.from !== 'string' || !reg.has(b.from)) errs.push(`source lexicon '${String(b.from)}' not registered`);
  if (typeof b.to !== 'string' || !reg.has(b.to)) errs.push(`target lexicon '${String(b.to)}' not registered`);
  if (!Array.isArray(b.map)) errs.push('map must be an array');
  if (errs.length) return errs;
  const fromVis = new Set(reg.visible(b.from as string));
  const toVis = new Set(reg.visible(b.to as string));
  for (const [i, entry] of (b.map as unknown[]).entries()) {
    const at = `map[${i}]`;
    if (!isObj(entry) || typeof entry.from !== 'string' || !Array.isArray(entry.to)) {
      errs.push(`${at} must be {from, to: [...]}`);
      continue;
    }
    for (const k of Object.keys(entry)) if (k !== 'from' && k !== 'to') errs.push(`${at}: unknown field '${k}'`);
    const src = qualify(b.from as string, entry.from);
    const sk = fromVis.has(src) ? reg.kindOf(src) : undefined;
    if (!sk) {
      errs.push(`${at}: source '${src}' is not visible from '${String(b.from)}'`);
      continue;
    }
    validateDegradeTargets(entry.to, at, sk, b.to as string, (r) => (toVis.has(r) ? reg.kindOf(r) : undefined), errs, 'target', 'bridges cannot create flux');
  }
  return errs;
}
