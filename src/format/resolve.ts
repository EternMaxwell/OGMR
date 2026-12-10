/**
 * Concept resolution (`0013`):
 * - Delivery / modulation routing (`resolveDelivery`): native -> descendant -> degrade -> bridge -> refines -> dissipate.
 * - Sensing (`resolveSensing`): native -> descendant -> ancestor -> split bridges (weighted mean) -> refines parent -> null.
 * - Scope resolution (`resolveScope`): native -> descendant -> refines ancestor (projecting inherited params) -> null.
 *
 * Resolution never invents behaviour: it only follows declared relations.
 */
import type { LexiconRegistry } from './lexicon.ts';
import { clampRange } from './spec.ts';
import type { ConceptRef, Degrade, ScopeUse } from './types.ts';

export type RouteStep = 'native' | 'descendant' | 'degrade' | 'bridge' | 'refines';

export interface Route {
  target: ConceptRef;
  /** Fraction of flux reaching `target` (product of weights along the path). */
  weight: number;
  sign: 1 | -1;
  steps: RouteStep[];
}

export interface Resolution {
  concept: ConceptRef;
  routes: Route[];
  /** Sum of route weights; the remainder dissipates. */
  efficiency: number;
}

const MAX_DEPTH = 16;

/** Root lexicon family ids of a concept's declaring lexicon (ancestors with no `extends`). */
function familyRoots(reg: LexiconRegistry, ref: ConceptRef): string[] {
  const i = ref.indexOf(':');
  if (i < 0) return [];
  const lexId = ref.slice(0, i);
  const lin = reg.lineage(lexId);
  const roots = lin.filter((id) => !(reg.get(id)?.extends?.length));
  return roots.length ? roots : [lexId];
}

function sharesAny(a: readonly string[], set: ReadonlySet<string>): boolean {
  for (const x of a) if (set.has(x)) return true;
  return false;
}

export function resolveDelivery(reg: LexiconRegistry, ref: ConceptRef, grounded: readonly ConceptRef[]): Resolution {
  const routes = merge(resolve(reg, ref, new Set(grounded), grounded, new Set(), new Set(), 0, 1));
  return { concept: ref, routes, efficiency: routes.reduce((a, r) => a + r.weight, 0) };
}

function resolve(
  reg: LexiconRegistry,
  ref: ConceptRef,
  set: ReadonlySet<ConceptRef>,
  order: readonly ConceptRef[],
  visited: ReadonlySet<ConceptRef>,
  leftFamilies: ReadonlySet<string>,
  depth: number,
  desiredSign: 1 | -1,
): Route[] {
  if (depth > MAX_DEPTH || visited.has(ref)) return [];
  const decl = reg.flux(ref);
  if (!decl) return [];
  // 1. native
  if (set.has(ref)) return [{ target: ref, weight: 1, sign: 1, steps: ['native'] }];
  // 2. grounded descendant: prefer the first grounded descendant matching `desiredSign` (so e.g.
  //    `demo.wand:freeze` -> `-heat` picks `+frost` rather than `-burn`), falling back to opposite sign.
  let oppositeHit: Route | null = null;
  for (const g of order) {
    const hit = reg.refinesChain(g).find((x) => x.ref === ref);
    if (hit && reg.kindOf(g) === decl.kind) {
      if (hit.sign === desiredSign) return [{ target: g, weight: 1, sign: hit.sign, steps: ['descendant'] }];
      if (!oppositeHit) oppositeHit = { target: g, weight: 1, sign: hit.sign, steps: ['descendant'] };
    }
  }
  if (oppositeHit) return [oppositeHit];
  const seen = new Set(visited).add(ref);
  const curFamilies = familyRoots(reg, ref);
  const through = (list: readonly Degrade[], step: RouteStep, nextLeft: ReadonlySet<string>): Route[] => {
    const out: Route[] = [];
    for (const d of list) {
      if (step === 'bridge' && sharesAny(familyRoots(reg, d.to), nextLeft)) continue;
      const stepSign = (d.sign ?? 1) as 1 | -1;
      for (const r of resolve(reg, d.to, set, order, seen, nextLeft, depth + 1, (desiredSign * stepSign) as 1 | -1)) {
        out.push({ target: r.target, weight: d.weight * r.weight, sign: (stepSign * r.sign) as 1 | -1, steps: [step, ...r.steps] });
      }
    }
    return out;
  };
  // 3. explicit degrade: prefer in-family degrade immediately; if degrade only resolves by crossing a
  //    bridge later, keep it as a fallback behind any direct bridge declared on `ref` itself.
  let degradeViaBridge: Route[] | null = null;
  if (decl.degrade?.length) {
    const out = through(decl.degrade, 'degrade', leftFamilies);
    if (out.length) {
      if (out.every((r) => !r.steps.includes('bridge'))) return out;
      degradeViaBridge = out;
    }
  }
  // 4. bridges from this concept (never re-enter a lexicon family we already bridged out of)
  const afterBridge = new Set(leftFamilies);
  for (const f of curFamilies) afterBridge.add(f);
  for (const map of reg.bridgeTargets(ref)) {
    const out = through(map, 'bridge', afterBridge);
    if (out.length) return out;
  }
  if (degradeViaBridge) return degradeViaBridge;
  // 5. refines parent
  if (decl.refines) {
    const out = through([{ to: decl.refines.parent, weight: 1, sign: decl.refines.sign ?? 1 }], 'refines', leftFamilies);
    if (out.length) return out;
  }
  // 6. dissipate
  return [];
}

function merge(routes: Route[]): Route[] {
  // Net signed routes targeting the exact same concept so opposing +X / -X paths cancel honestly
  // instead of inflating efficiency or simultaneously heating & cooling the same target.
  const byTarget = new Map<ConceptRef, { net: number; posSteps: RouteStep[] | null; negSteps: RouteStep[] | null }>();
  for (const r of routes) {
    const cur = byTarget.get(r.target) ?? { net: 0, posSteps: null, negSteps: null };
    cur.net += r.sign * r.weight;
    if (r.sign > 0 && !cur.posSteps) cur.posSteps = [...r.steps];
    if (r.sign < 0 && !cur.negSteps) cur.negSteps = [...r.steps];
    byTarget.set(r.target, cur);
  }
  const out: Route[] = [];
  for (const [target, info] of byTarget) {
    if (Math.abs(info.net) <= 1e-12) continue;
    const sign: 1 | -1 = info.net >= 0 ? 1 : -1;
    out.push({ target, weight: Math.abs(info.net), sign, steps: (sign > 0 ? info.posSteps : info.negSteps) ?? [] });
  }
  return out;
}

export interface SenseTerm {
  target: ConceptRef;
  factor: number;
}

export interface SenseRoute {
  terms: SenseTerm[];
}

export function resolveSensing(reg: LexiconRegistry, ref: ConceptRef, sensed: readonly ConceptRef[]): SenseRoute | null {
  return senseVia(reg, ref, new Set(sensed), sensed, new Set(), new Set(), 0);
}

const one = (target: ConceptRef, factor: number): SenseRoute => ({ terms: [{ target, factor }] });

function combine(parts: ReadonlyArray<{ k: number; r: SenseRoute }>): SenseRoute | null {
  const terms: SenseTerm[] = [];
  for (const { k, r } of parts) {
    for (const t of r.terms) {
      const m = terms.find((x) => x.target === t.target);
      if (m) m.factor += k * t.factor;
      else terms.push({ target: t.target, factor: k * t.factor });
    }
  }
  const live = terms.filter((t) => Math.abs(t.factor) > 1e-12);
  return live.length ? { terms: live } : null;
}

function senseVia(
  reg: LexiconRegistry,
  ref: ConceptRef,
  sensedSet: ReadonlySet<ConceptRef>,
  sensed: readonly ConceptRef[],
  visited: ReadonlySet<ConceptRef>,
  leftFamilies: ReadonlySet<string>,
  depth: number,
): SenseRoute | null {
  const cost = reg.costOf(ref);
  if (!(cost > 0) || depth > MAX_DEPTH || visited.has(ref)) return null;
  if (sensedSet.has(ref)) return one(ref, 1);
  for (const g of sensed) {
    const hit = reg.refinesChain(g).find((x) => x.ref === ref);
    const gc = hit ? reg.costOf(g) : 0;
    if (hit && gc > 0) return one(g, (hit.sign * gc) / cost);
  }
  for (const a of reg.refinesChain(ref)) {
    const ac = sensedSet.has(a.ref) ? reg.costOf(a.ref) : 0;
    if (ac > 0) return one(a.ref, (a.sign * ac) / cost);
  }
  const seen = new Set(visited).add(ref);
  const afterBridge = new Set(leftFamilies);
  for (const f of familyRoots(reg, ref)) afterBridge.add(f);
  // 4. bridges: weighted mean of every sensible target (never re-enter a left lexicon family)
  for (const map of reg.bridgeTargets(ref)) {
    const order = map.map((d, k) => ({ d, k })).sort((a, b) => b.d.weight - a.d.weight || a.k - b.k);
    const parts: Array<{ w: number; k: number; r: SenseRoute }> = [];
    for (const { d } of order) {
      if (!(d.weight > 0) || sharesAny(familyRoots(reg, d.to), afterBridge)) continue;
      const tc = reg.costOf(d.to);
      if (!(tc > 0)) continue;
      const r = senseVia(reg, d.to, sensedSet, sensed, seen, afterBridge, depth + 1);
      if (r) parts.push({ w: d.weight, k: ((d.sign ?? 1) * tc) / cost, r });
    }
    const total = parts.reduce((a, p) => a + p.w, 0);
    if (parts.length && total > 0) {
      const merged = combine(parts.map((p) => ({ k: (p.w / total) * p.k, r: p.r })));
      if (merged) return merged;
    }
  }
  // 5. refines parent
  const decl = reg.flux(ref);
  if (decl?.refines) {
    const p = decl.refines.parent;
    const pc = reg.costOf(p);
    if (pc > 0) {
      const r = senseVia(reg, p, sensedSet, sensed, seen, leftFamilies, depth + 1);
      if (r) return combine([{ k: ((decl.refines.sign ?? 1) * pc) / cost, r }]);
    }
  }
  return null;
}

export interface ScopeResolution {
  concept: ConceptRef;
  target: ConceptRef | null;
  mode: 'native' | 'descendant' | 'refines' | 'bridge' | 'default';
}

function resolveScopeLocal(reg: LexiconRegistry, ref: ConceptRef, set: ReadonlySet<ConceptRef>, supported: readonly ConceptRef[]): ScopeResolution | null {
  if (reg.kindOf(ref) !== 'scope') return null;
  if (set.has(ref)) return { concept: ref, target: ref, mode: 'native' };
  for (const s of supported) {
    if (reg.kindOf(s) === 'scope' && reg.refinesChain(s).some((x) => x.ref === ref)) {
      return { concept: ref, target: s, mode: 'descendant' };
    }
  }
  for (const a of reg.refinesChain(ref)) {
    if (set.has(a.ref)) return { concept: ref, target: a.ref, mode: 'refines' };
  }
  return null;
}

/**
 * Resolve a `scope` concept against the scopes a world lays out:
 * 1. native;
 * 2. first supported descendant whose `refines` chain reaches `ref`;
 * 3. nearest supported ancestor along `ref`'s `refines` chain (e.g. `wall -> sphere`, `hops -> direct`);
 * 4. declared cross-family bridge from `ref` (or its ancestors) to a supported scope (up to 4 hops);
 * 5. null (`default`: the world uses its locus default).
 */
export function resolveScope(reg: LexiconRegistry, ref: ConceptRef, supported: readonly ConceptRef[]): ScopeResolution {
  if (reg.kindOf(ref) !== 'scope') return { concept: ref, target: null, mode: 'default' };
  const set = new Set(supported);
  const direct = resolveScopeLocal(reg, ref, set, supported);
  if (direct) return direct;

  // Cross-family bridge search (BFS up to depth 4 over bridge maps + refines ancestors, never re-entering left families)
  const visited = new Set<ConceptRef>([ref]);
  const frontier: Array<{ cur: ConceptRef; depth: number; left: ReadonlySet<string> }> = [{ cur: ref, depth: 0, left: new Set() }];
  const enqueueWithAncestors = (c: ConceptRef, depth: number, left: ReadonlySet<string>): void => {
    for (const a of reg.refinesChain(c)) {
      if (!visited.has(a.ref)) {
        visited.add(a.ref);
        frontier.push({ cur: a.ref, depth, left });
      }
    }
  };
  enqueueWithAncestors(ref, 0, new Set());
  while (frontier.length) {
    const { cur, depth, left } = frontier.shift()!;
    if (depth >= 4) continue;
    const nextLeft = new Set(left);
    for (const f of familyRoots(reg, cur)) nextLeft.add(f);
    for (const alts of reg.bridgeTargets(cur)) {
      const sorted = [...alts].sort((a, b) => b.weight - a.weight);
      for (const d of sorted) {
        if (!(d.weight > 0) || sharesAny(familyRoots(reg, d.to), nextLeft)) continue;
        if (visited.has(d.to)) continue;
        visited.add(d.to);
        const hit = resolveScopeLocal(reg, d.to, set, supported);
        if (hit && hit.target) return { concept: ref, target: hit.target, mode: 'bridge' };
        frontier.push({ cur: d.to, depth: depth + 1, left: nextLeft });
        enqueueWithAncestors(d.to, depth + 1, nextLeft);
      }
    }
  }
  return { concept: ref, target: null, mode: 'default' };
}

/** Project a ScopeUse's arguments onto a resolved target scope (clamping shared params, defaulting new ones). */
export function adaptScope(reg: LexiconRegistry, use: ScopeUse, target: ConceptRef): ScopeUse {
  if (use.concept === target) return use;
  const args: Record<string, number> = {};
  for (const [k, r] of reg.scopeParams(target)) args[k] = clampRange(r, use.args[k]);
  return { concept: target, args };
}
