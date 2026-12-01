/**
 * Lexicon declaration rules (R1-R9) and the registry that holds validated lexicons and bridges.
 * The core is concept-free: everything here is about the *grammar* of concepts.
 */
import { contentHash } from '../util/hash.ts';
import { qualifyTemplate, templateLevels, validateMacro, type MacroInfo } from './macro.ts';
import { checkMacroDefaults } from './magic.ts';
import { BRIDGE_FORMAT, LEXICON_FORMAT, SHAPE_PARAMS } from './spec.ts';
import {
  KINDS,
  type Bridge,
  type ConceptDecl,
  type ConceptRef,
  type Degrade,
  type EnergeticDecl,
  type Kind,
  type Lexicon,
  type MacroDecl,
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
const DIM_KEYS = new Set(['L', 'T', 'M', 'A']);

const LEXICON_KEYS = new Set(['format', 'id', 'version', 'extends', 'doc', 'concepts', 'macros']);
const BASE_KEYS = ['kind', 'name', 'doc', 'refines', 'degrade'];
const CONCEPT_KEYS: Record<string, Set<string>> = {
  quantity: new Set([...BASE_KEYS, 'dim', 'algebra', 'bounds', 'signed', 'vector', 'support', 'decay', 'cost']),
  modifier: new Set([...BASE_KEYS, 'algebra', 'neutral', 'bounds', 'support', 'cost', 'emulate']),
  substance: new Set([...BASE_KEYS, 'measure', 'phase', 'cost']),
  predicate: new Set(['kind', 'name', 'doc', 'of', 'threshold', 'above']),
  shape: new Set(['kind', 'name', 'doc', 'params']),
};

export const qualify = (lexId: string, ref: string): ConceptRef => (ref.includes(':') ? ref : `${lexId}:${ref}`);
export const refLexicon = (ref: ConceptRef): string => ref.slice(0, ref.lastIndexOf(':'));

/** Kinds a relation may point to (R6): same kind, or substance -> quantity. */
export function kindCompatible(from: Kind, to: Kind): boolean {
  return from === to || (from === 'substance' && to === 'quantity');
}

const isObj = (x: unknown): x is Record<string, unknown> => !!x && typeof x === 'object' && !Array.isArray(x);
const finite = (x: unknown): x is number => typeof x === 'number' && Number.isFinite(x);

export class LexiconRegistry {
  private readonly lexicons = new Map<string, Lexicon>();
  private readonly hashes = new Map<string, string>();
  private readonly concepts = new Map<ConceptRef, ResolvedConcept>();
  private readonly bridgeMaps = new Map<ConceptRef, Degrade[][]>();
  private readonly bridgeList: Bridge[] = [];
  private readonly macroMap = new Map<string, MacroInfo>();

  /** Validate and register a lexicon. All refs are stored fully qualified. Throws LexiconError. */
  add(input: Lexicon): this {
    const errors = validateLexicon(input, this);
    if (errors.length) throw new LexiconError(`invalid lexicon '${String((input as { id?: unknown }).id)}'`, errors);
    const lex = normalizeLexicon(input);
    this.lexicons.set(lex.id, lex);
    this.hashes.set(lex.id, contentHash(lex));
    for (const c of lex.concepts) this.concepts.set(`${lex.id}:${c.name}`, { ref: `${lex.id}:${c.name}`, lexicon: lex.id, decl: c });
    for (const m of lex.macros ?? []) {
      const ref = `${lex.id}:${m.name}`;
      this.macroMap.set(ref, { ref, lexicon: lex.id, decl: m, levels: templateLevels(m.body, (r) => this.macroMap.get(r)?.levels, lex.id) });
    }
    // A body expanded with its default arguments must already be in projected form, so authoring
    // mistakes surface here instead of as silent clamping at every call.
    const late = checkMacroDefaults(this, lex.id);
    if (late.length) {
      this.lexicons.delete(lex.id);
      this.hashes.delete(lex.id);
      for (const c of lex.concepts) this.concepts.delete(`${lex.id}:${c.name}`);
      for (const m of lex.macros ?? []) this.macroMap.delete(`${lex.id}:${m.name}`);
      throw new LexiconError(`invalid lexicon '${lex.id}'`, late);
    }
    return this;
  }

  macro(ref: string): MacroInfo | undefined {
    return this.macroMap.get(ref);
  }

  /** Every macro visible from a lexicon (its lineage), in deterministic order. */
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
  energetic(ref: ConceptRef): EnergeticDecl | undefined {
    const d = this.concepts.get(ref)?.decl;
    return d && d.kind !== 'predicate' && d.kind !== 'shape' ? d : undefined;
  }
  kindOf(ref: ConceptRef): Kind | undefined {
    return this.concepts.get(ref)?.decl.kind;
  }
  costOf(ref: ConceptRef): number {
    return this.energetic(ref)?.cost ?? Number.NaN;
  }
  bridgeTargets(ref: ConceptRef): readonly Degrade[][] {
    return this.bridgeMaps.get(ref) ?? [];
  }
  allConcepts(): ResolvedConcept[] {
    return [...this.concepts.values()];
  }

  /** Lexicon ids visible from `id`: ancestors first (depth-first, declaration order), then itself. */
  lineage(id: string): string[] {
    const out: string[] = [];
    const seen = new Set<string>();
    const visit = (x: string): void => {
      if (seen.has(x)) return;
      seen.add(x);
      for (const p of this.lexicons.get(x)?.extends ?? []) visit(p);
      if (this.lexicons.has(x)) out.push(x);
    };
    visit(id);
    return out;
  }

  /** Every concept visible from a lexicon, in deterministic order. */
  visible(id: string): ConceptRef[] {
    const out: ConceptRef[] = [];
    for (const l of this.lineage(id)) for (const c of this.lexicons.get(l)!.concepts) out.push(`${l}:${c.name}`);
    return out;
  }

  /** The refines chain above `ref` (excluding itself) with cumulative signs. */
  refinesChain(ref: ConceptRef): Array<{ ref: ConceptRef; sign: 1 | -1 }> {
    const out: Array<{ ref: ConceptRef; sign: 1 | -1 }> = [];
    let sign: 1 | -1 = 1;
    let cur = this.concepts.get(ref)?.decl;
    const seen = new Set<string>([ref]);
    while (cur && cur.kind !== 'predicate' && cur.kind !== 'shape' && cur.refines) {
      const p = cur.refines.parent;
      if (seen.has(p)) break;
      seen.add(p);
      sign = (sign * (cur.refines.sign ?? 1)) as 1 | -1;
      out.push({ ref: p, sign });
      cur = this.concepts.get(p)?.decl;
    }
    return out;
  }
}

function normalizeLexicon(lex: Lexicon): Lexicon {
  const q = (r: string): string => qualify(lex.id, r);
  return {
    format: LEXICON_FORMAT,
    id: lex.id,
    version: lex.version,
    ...(lex.extends?.length ? { extends: [...lex.extends] } : {}),
    ...(lex.doc ? { doc: lex.doc } : {}),
    concepts: lex.concepts.map((c): ConceptDecl => {
      if (c.kind === 'predicate') return { ...c, of: q(c.of) };
      if (c.kind === 'shape') return { ...c, ...(c.params ? { params: Object.fromEntries(Object.entries(c.params).map(([k, p]) => [k, { ...p }])) } : {}) };
      return {
        ...c,
        ...(c.refines ? { refines: { parent: q(c.refines.parent), sign: c.refines.sign ?? 1 } } : {}),
        ...(c.degrade ? { degrade: c.degrade.map((d) => ({ to: q(d.to), weight: d.weight, sign: d.sign ?? 1 })) } : {}),
        ...(c.kind === 'modifier' && c.emulate ? { emulate: c.emulate.map((e) => ({ to: q(e.to), weight: e.weight, sign: e.sign ?? 1, dir: [...e.dir] })) } : {}),
      } as ConceptDecl;
    }),
    ...(lex.macros?.length
      ? {
          macros: lex.macros.map((m): MacroDecl => ({
            ...m,
            params: Object.fromEntries(Object.entries(m.params).map(([k, p]) => [k, p.type === 'concept' ? { ...p, default: q(p.default) } : { ...p }])),
            body: qualifyTemplate(lex.id, m.body) as MacroDecl['body'],
          })),
        }
      : {}),
  };
}

/** Check a lexicon against the declaration rules. `registry` supplies already-registered ancestors. */
export function validateLexicon(input: unknown, registry: LexiconRegistry): string[] {
  const errs: string[] = [];
  if (!isObj(input)) return ['lexicon must be an object'];
  const lex = input as unknown as Lexicon;
  if (lex.format !== LEXICON_FORMAT) errs.push(`format must be '${LEXICON_FORMAT}'`);
  if (typeof lex.id !== 'string' || !ID_RE.test(lex.id)) errs.push(`id must match ${ID_RE}`);
  if (typeof lex.version !== 'string' || !lex.version) errs.push('version must be a non-empty string');
  if (typeof lex.id === 'string' && registry.has(lex.id)) errs.push(`lexicon '${lex.id}' is already registered`);
  const parents = lex.extends ?? [];
  if (!Array.isArray(parents)) errs.push('extends must be an array');
  else for (const p of parents) if (p === lex.id || !registry.has(p)) errs.push(`extends '${String(p)}': not a registered lexicon`);
  if (!Array.isArray(lex.concepts)) return [...errs, 'concepts must be an array'];
  if (errs.length) return errs;

  // Unknown fields are errors: every field takes part in the content hash, so a typo must not
  // silently re-pin a lexicon.
  for (const k of Object.keys(input)) if (!LEXICON_KEYS.has(k)) errs.push(`unknown lexicon field '${k}'`);
  for (const c of lex.concepts) {
    if (!isObj(c)) continue;
    const allowed = CONCEPT_KEYS[String(c.kind)];
    if (allowed) for (const k of Object.keys(c)) if (!allowed.has(k)) errs.push(`concept '${String(c.name)}': unknown field '${k}'`);
    const rel = (x: unknown, keys: Set<string>, what: string): void => {
      for (const r of Array.isArray(x) ? x : [x]) if (isObj(r)) for (const k of Object.keys(r)) if (!keys.has(k)) errs.push(`concept '${String(c.name)}': unknown ${what} field '${k}'`);
    };
    if (c.kind === 'shape' && isObj(c.params)) rel(Object.values(c.params), new Set(['min', 'max', 'default', 'doc']), 'parameter');
    if (c.refines !== undefined) rel(c.refines, new Set(['parent', 'sign']), 'refines');
    if (c.degrade !== undefined) rel(c.degrade, new Set(['to', 'weight', 'sign']), 'degrade');
    if (c.emulate !== undefined) rel(c.emulate, new Set(['to', 'weight', 'sign', 'dir']), 'emulate');
  }
  for (const m of Array.isArray(lex.macros) ? (lex.macros as unknown[]) : []) {
    if (!isObj(m)) continue;
    for (const k of Object.keys(m)) if (!['name', 'doc', 'params', 'body'].includes(k)) errs.push(`macro '${String(m.name)}': unknown field '${k}'`);
    if (isObj(m.params))
      for (const [pn, p] of Object.entries(m.params))
        if (isObj(p)) for (const k of Object.keys(p)) if (!(p.type === 'concept' ? ['type', 'kinds', 'default', 'doc'] : ['type', 'min', 'max', 'default', 'doc']).includes(k)) errs.push(`macro '${String(m.name)}': parameter '${pn}': unknown field '${k}'`);
  }
  if (errs.length) return errs;

  // Local view: own concepts + everything visible through ancestors.
  const own = new Map<string, ConceptDecl>();
  for (const c of lex.concepts) {
    if (!isObj(c) || typeof c.name !== 'string' || !NAME_RE.test(c.name)) {
      errs.push(`concept name must match ${NAME_RE}: ${JSON.stringify((c as { name?: unknown })?.name)}`);
      continue;
    }
    if (own.has(c.name)) errs.push(`duplicate concept '${c.name}'`);
    own.set(c.name, c);
  }
  const visibleAncestors = new Set(parents.flatMap((p) => registry.visible(p)));
  const lookup = (ref: string): { kind: Kind; decl: ConceptDecl } | undefined => {
    const q = qualify(lex.id, ref);
    if (q.startsWith(`${lex.id}:`)) {
      const d = own.get(q.slice(lex.id.length + 1));
      return d ? { kind: d.kind, decl: d } : undefined;
    }
    if (!visibleAncestors.has(q)) return undefined;
    const d = registry.concept(q)!.decl;
    return { kind: d.kind, decl: d };
  };

  for (const c of own.values()) {
    const at = `concept '${c.name}'`;
    if (!(KINDS as readonly string[]).includes(c.kind)) {
      errs.push(`${at}: kind must be one of ${KINDS.join(', ')} (lexicons may add concepts, never kinds)`);
      continue;
    }
    if (c.kind === 'predicate') {
      const t = typeof c.of === 'string' ? lookup(c.of) : undefined;
      if (!t || t.kind !== 'quantity') errs.push(`${at}: 'of' must reference a visible quantity`);
      if (!finite(c.threshold)) errs.push(`${at}: threshold must be finite`);
      if (typeof c.above !== 'boolean') errs.push(`${at}: above must be boolean`);
      if ('refines' in c || 'degrade' in c) errs.push(`${at}: predicates cannot declare relations`);
      continue;
    }
    if (c.kind === 'shape') {
      // A shape is realised by worlds; it carries no energy, so it has no cost and no relations.
      const ps = c.params === undefined ? {} : c.params;
      if (!isObj(ps)) errs.push(`${at}: params must be an object`);
      else {
        const names = Object.keys(ps);
        if (names.length > SHAPE_PARAMS) errs.push(`${at}: at most ${SHAPE_PARAMS} parameters`);
        for (const [pn, p] of Object.entries(ps)) {
          if (!NAME_RE.test(pn)) errs.push(`${at}: parameter name must match ${NAME_RE}: ${JSON.stringify(pn)}`);
          if (!isObj(p) || !finite(p.min) || !finite(p.max) || !finite(p.default) || !(p.min <= p.default && p.default <= p.max && p.min < p.max))
            errs.push(`${at}: parameter '${pn}' needs finite min < max with min <= default <= max`);
        }
      }
      continue;
    }
    if (!finite(c.cost) || c.cost <= 0) errs.push(`${at}: cost must be a positive finite number (R5)`);
    if (c.kind === 'quantity') {
      if (!isObj(c.dim) || Object.entries(c.dim).some(([k, v]) => !DIM_KEYS.has(k) || !finite(v)))
        errs.push(`${at}: dim must map L/T/M/A to finite exponents (R4)`);
      if (c.algebra !== 'additive' && c.algebra !== 'saturating') errs.push(`${at}: quantity algebra must be additive|saturating (R3)`);
      if (c.algebra === 'saturating' && !(Array.isArray(c.bounds) && finite(c.bounds[0]) && finite(c.bounds[1]) && c.bounds[0] < c.bounds[1]))
        errs.push(`${at}: saturating quantities need bounds [lo, hi] with lo < hi`);
      if (typeof c.signed !== 'boolean' || typeof c.vector !== 'boolean') errs.push(`${at}: signed and vector must be boolean`);
      if (!['field', 'entity', 'any'].includes(c.support)) errs.push(`${at}: support must be field|entity|any`);
      if (c.decay !== undefined && (!finite(c.decay) || c.decay < 0)) errs.push(`${at}: decay must be >= 0`);
    } else if (c.kind === 'modifier') {
      if (c.algebra !== 'multiplicative' && c.algebra !== 'offset') errs.push(`${at}: modifier algebra must be multiplicative|offset (R3)`);
      const b = c.bounds;
      if (!(Array.isArray(b) && finite(b[0]) && finite(b[1]) && b[0] < b[1] && finite(c.neutral) && b[0] <= c.neutral && c.neutral <= b[1]))
        errs.push(`${at}: modifiers need bounds [lo, hi] containing a finite neutral value`);
      else if (c.algebra === 'multiplicative' && (b[0] <= 0 || c.neutral <= 0)) errs.push(`${at}: multiplicative modifiers need positive bounds and neutral`);
      if (!['field', 'entity', 'any'].includes(c.support)) errs.push(`${at}: support must be field|entity|any`);
      if (c.emulate !== undefined) {
        // R10: emulation targets are vector or signed quantities, in budget terms.
        if (!Array.isArray(c.emulate)) errs.push(`${at}: emulate must be an array`);
        else {
          let total = 0;
          for (const e of c.emulate) {
            const t = isObj(e) && typeof e.to === 'string' ? lookup(e.to) : undefined;
            const q = t?.decl.kind === 'quantity' ? t.decl : undefined;
            if (!q || !(q.vector || q.signed)) errs.push(`${at}: emulate target ${JSON.stringify((e as { to?: unknown })?.to)} must be a visible vector or signed quantity (R10)`);
            if (!finite(e.weight) || e.weight < 0 || e.weight > 1) errs.push(`${at}: emulate weight must be in [0, 1]`);
            else total += e.weight;
            if (e.sign !== undefined && e.sign !== 1 && e.sign !== -1) errs.push(`${at}: emulate sign must be 1 or -1`);
            if (!Array.isArray(e.dir) || e.dir.length !== 4 || e.dir.some((x) => !finite(x) || x < -1 || x > 1))
              errs.push(`${at}: emulate dir must be [radial, forward, vortex, down], each in [-1, 1]`);
          }
          if (total > 1 + 1e-9) errs.push(`${at}: emulate weights sum to ${total} > 1 (relations may never create energy)`);
        }
      }
    } else if (c.kind === 'substance') {
      if (!['mass', 'volume', 'count'].includes(c.measure)) errs.push(`${at}: measure must be mass|volume|count`);
      if (typeof c.phase !== 'string' || !NAME_RE.test(c.phase)) errs.push(`${at}: phase must be a label matching ${NAME_RE}`);
    }
    if (c.refines !== undefined) {
      const p = isObj(c.refines) && typeof c.refines.parent === 'string' ? lookup(c.refines.parent) : undefined;
      if (!p) errs.push(`${at}: refines.parent must reference a visible concept`);
      else if (p.kind !== c.kind) errs.push(`${at}: refines must stay within kind '${c.kind}' (R6)`);
      if (isObj(c.refines) && c.refines.sign !== undefined && c.refines.sign !== 1 && c.refines.sign !== -1) errs.push(`${at}: refines.sign must be 1 or -1`);
    }
    if (c.degrade !== undefined) {
      if (!Array.isArray(c.degrade)) errs.push(`${at}: degrade must be an array`);
      else {
        let total = 0;
        for (const d of c.degrade) {
          const t = isObj(d) && typeof d.to === 'string' ? lookup(d.to) : undefined;
          if (!t) errs.push(`${at}: degrade target ${JSON.stringify((d as { to?: unknown })?.to)} is not visible`);
          else if (!kindCompatible(c.kind, t.kind)) errs.push(`${at}: cannot degrade ${c.kind} to ${t.kind} (R6)`);
          if (!finite(d.weight) || d.weight < 0 || d.weight > 1) errs.push(`${at}: degrade weight must be in [0, 1]`);
          else total += d.weight;
          if (d.sign !== undefined && d.sign !== 1 && d.sign !== -1) errs.push(`${at}: degrade sign must be 1 or -1`);
        }
        if (total > 1 + 1e-9) errs.push(`${at}: degrade weights sum to ${total} > 1 (relations may never create energy)`);
      }
    }
  }
  if (errs.length) return errs;

  // R6: relations must be acyclic. Only own concepts can close a cycle.
  const edges = (name: string): string[] => {
    const c = own.get(name);
    if (!c || c.kind === 'predicate' || c.kind === 'shape') return [];
    const out = [...(c.refines ? [c.refines.parent] : []), ...(c.degrade ?? []).map((d) => d.to)];
    return out.map((r) => qualify(lex.id, r)).filter((r) => r.startsWith(`${lex.id}:`)).map((r) => r.slice(lex.id.length + 1));
  };
  const state = new Map<string, 1 | 2>();
  const dfs = (n: string, stack: string[]): void => {
    state.set(n, 1);
    for (const m of edges(n)) {
      if (state.get(m) === 1) errs.push(`relation cycle: ${[...stack, n, m].join(' -> ')}`);
      else if (!state.has(m)) dfs(m, [...stack, n]);
    }
    state.set(n, 2);
  };
  for (const n of own.keys()) if (!state.has(n)) dfs(n, []);
  if (errs.length || lex.macros === undefined) return errs;

  // R8: macros. Each body may call only ancestors' macros and macros declared before it here.
  if (!Array.isArray(lex.macros)) return ['macros must be an array'];
  const callable = new Map<string, MacroInfo>();
  for (const p of parents) for (const r of registry.visibleMacros(p)) callable.set(r, registry.macro(r)!);
  const kindOf = (ref: ConceptRef): Kind | undefined => lookup(ref)?.kind;
  const names = new Set<string>();
  for (const m of lex.macros as unknown[]) {
    const name = isObj(m) && typeof m.name === 'string' ? m.name : '';
    if (names.has(name)) errs.push(`duplicate macro '${name}'`);
    if (own.has(name)) errs.push(`macro '${name}' has the same name as a concept`);
    const found = validateMacro(m, { lexId: lex.id, kindOf, callable: (r) => callable.get(r) });
    errs.push(...found);
    names.add(name);
    if (name && !found.length) {
      const decl = m as MacroDecl;
      callable.set(`${lex.id}:${name}`, { ref: `${lex.id}:${name}`, lexicon: lex.id, decl, levels: templateLevels(decl.body, (r) => callable.get(r)?.levels, lex.id) });
    }
  }
  return errs;
}

export function validateBridge(input: unknown, registry: LexiconRegistry): string[] {
  const errs: string[] = [];
  if (!isObj(input)) return ['bridge must be an object'];
  const b = input as unknown as Bridge;
  if (b.format !== BRIDGE_FORMAT) errs.push(`format must be '${BRIDGE_FORMAT}'`);
  if (typeof b.id !== 'string' || !ID_RE.test(b.id)) errs.push(`id must match ${ID_RE}`);
  if (!registry.has(b.from)) errs.push(`from '${String(b.from)}' is not registered`);
  if (!registry.has(b.to)) errs.push(`to '${String(b.to)}' is not registered`);
  if (!Array.isArray(b.map)) errs.push('map must be an array');
  if (errs.length) return errs;
  for (const k of Object.keys(input)) if (!['format', 'id', 'from', 'to', 'map'].includes(k)) errs.push(`unknown bridge field '${k}'`);
  for (const m of b.map) {
    if (!isObj(m)) continue;
    for (const k of Object.keys(m)) if (k !== 'from' && k !== 'to') errs.push(`map entry: unknown field '${k}'`);
    for (const d of Array.isArray(m.to) ? m.to : []) if (isObj(d)) for (const k of Object.keys(d)) if (!['to', 'weight', 'sign'].includes(k)) errs.push(`map entry: unknown field '${k}'`);
  }
  if (errs.length) return errs;
  const fromVis = new Set(registry.visible(b.from));
  const toVis = new Set(registry.visible(b.to));
  for (const m of b.map) {
    const src = qualify(b.from, String(m.from));
    const sk = fromVis.has(src) ? registry.kindOf(src) : undefined;
    if (!sk || sk === 'predicate') {
      errs.push(`map.from '${src}' must be a visible energetic concept of '${b.from}'`);
      continue;
    }
    let total = 0;
    for (const d of m.to ?? []) {
      const t = qualify(b.to, String(d.to));
      const tk = toVis.has(t) ? registry.kindOf(t) : undefined;
      if (!tk) errs.push(`${src} -> '${t}': not visible in '${b.to}'`);
      else if (!kindCompatible(sk, tk)) errs.push(`${src} -> ${t}: cannot bridge ${sk} to ${tk}`);
      if (!finite(d.weight) || d.weight < 0 || d.weight > 1) errs.push(`${src} -> ${t}: weight must be in [0, 1]`);
      else total += d.weight;
    }
    if (total > 1 + 1e-9) errs.push(`${src}: bridge weights sum to ${total} > 1 (bridges may never create energy)`);
  }
  return errs;
}
