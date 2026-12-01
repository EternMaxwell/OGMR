/**
 * Concept resolution: how a concept is realised in terms of a set of *grounded* concepts.
 * Used by the Performer (grounded = what an Adapter supports) and by the codec
 * (grounded = the root basis, to compute anchor vectors). Everything is in the budget domain.
 *
 * Resolution only reroutes energy between concepts along relations a lexicon or bridge declares. It
 * never makes up a behaviour: a concept no route reaches dissipates, and a world that wants to
 * approximate it grounds it and does so itself.
 */
import type { LexiconRegistry } from './lexicon.ts';
import type { ConceptRef, Degrade } from './types.ts';

export type RouteStep = 'native' | 'descendant' | 'degrade' | 'bridge' | 'refines';

export interface Route {
  target: ConceptRef;
  /** Fraction of the essence that reaches `target` (product of weights along the path). */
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

export function resolveDelivery(reg: LexiconRegistry, ref: ConceptRef, grounded: readonly ConceptRef[]): Resolution {
  const routes = merge(resolve(reg, ref, new Set(grounded), grounded, new Set(), 0));
  return { concept: ref, routes, efficiency: routes.reduce((a, r) => a + r.weight, 0) };
}

function resolve(
  reg: LexiconRegistry,
  ref: ConceptRef,
  set: ReadonlySet<ConceptRef>,
  order: readonly ConceptRef[],
  visited: ReadonlySet<ConceptRef>,
  depth: number,
): Route[] {
  if (depth > MAX_DEPTH || visited.has(ref)) return [];
  const decl = reg.energetic(ref);
  if (!decl) return [];
  // 1. native
  if (set.has(ref)) return [{ target: ref, weight: 1, sign: 1, steps: ['native'] }];
  // 2. a grounded descendant (first in grounding order wins)
  for (const g of order) {
    const hit = reg.refinesChain(g).find((x) => x.ref === ref);
    if (hit && reg.kindOf(g) === decl.kind) return [{ target: g, weight: 1, sign: hit.sign, steps: ['descendant'] }];
  }
  const seen = new Set(visited).add(ref);
  const through = (list: readonly Degrade[], step: RouteStep): Route[] => {
    const out: Route[] = [];
    for (const d of list) {
      for (const r of resolve(reg, d.to, set, order, seen, depth + 1)) {
        out.push({ target: r.target, weight: d.weight * r.weight, sign: ((d.sign ?? 1) * r.sign) as 1 | -1, steps: [step, ...r.steps] });
      }
    }
    return out;
  };
  // 3. explicit degrade
  if (decl.degrade?.length) {
    const out = through(decl.degrade, 'degrade');
    if (out.length) return out;
  }
  // 4. bridges from this concept
  for (const map of reg.bridgeTargets(ref)) {
    const out = through(map, 'bridge');
    if (out.length) return out;
  }
  // 5. refines parent
  if (decl.refines) {
    const out = through([{ to: decl.refines.parent, weight: 1, sign: decl.refines.sign ?? 1 }], 'refines');
    if (out.length) return out;
  }
  // 6. dissipate
  return [];
}

function merge(routes: Route[]): Route[] {
  const out: Route[] = [];
  const key = (r: Route): string => `${r.target}|${r.sign}`;
  for (const r of routes) {
    const m = out.find((x) => key(x) === key(r));
    if (m) m.weight += r.weight;
    else out.push({ ...r, steps: [...r.steps] });
  }
  return out;
}

export interface SenseTerm {
  target: ConceptRef;
  factor: number;
}

/**
 * sensed(ref) = the sum of factor × sensed(target) over the terms, which are never empty. They are
 * ordered by descending bridge weight (ties: declaration order). The first is the *dominant* term:
 * the one a carrier seeks (§9.7).
 */
export interface SenseRoute {
  terms: SenseTerm[];
}

/** How to sense `ref` using the concepts a world can sense. Null = insensible (never triggers). */
export function resolveSensing(reg: LexiconRegistry, ref: ConceptRef, sensed: readonly ConceptRef[]): SenseRoute | null {
  return senseVia(reg, ref, sensed, new Set(), 0);
}

const one = (target: ConceptRef, factor: number): SenseRoute => ({ terms: [{ target, factor }] });

/** Scale and concatenate routes, merging the terms that read the same target. */
function combine(parts: ReadonlyArray<{ k: number; r: SenseRoute }>): SenseRoute {
  const terms: SenseTerm[] = [];
  for (const { k, r } of parts) {
    for (const t of r.terms) {
      const m = terms.find((x) => x.target === t.target);
      if (m) m.factor += k * t.factor;
      else terms.push({ target: t.target, factor: k * t.factor });
    }
  }
  return { terms };
}

/**
 * Sensing rules 1-3 stay within a lexicon family; rule 4 crosses bridges, so a spell of one family
 * can read a world grounded in another. A bridge says how a concept is *delivered* there. Read the
 * other way, an amount of a target is worth `cost(target) / cost(ref)` of the concept: weights are
 * delivery losses, not exchange rates, exactly as for refines. A map entry that splits the concept
 * over several targets reads as the weighted mean of every target that can be sensed. The weights are
 * the bridge weights renormalised over those targets, so a single sensible target reads as itself.
 */
function senseVia(reg: LexiconRegistry, ref: ConceptRef, sensed: readonly ConceptRef[], visited: ReadonlySet<ConceptRef>, depth: number): SenseRoute | null {
  const cost = reg.costOf(ref);
  if (!(cost > 0) || depth > MAX_DEPTH || visited.has(ref)) return null;
  if (sensed.includes(ref)) return one(ref, 1);
  for (const g of sensed) {
    const hit = reg.refinesChain(g).find((x) => x.ref === ref);
    if (hit) return one(g, (hit.sign * reg.costOf(g)) / cost);
  }
  for (const a of reg.refinesChain(ref)) {
    if (sensed.includes(a.ref)) return one(a.ref, (a.sign * reg.costOf(a.ref)) / cost);
  }
  const seen = new Set(visited).add(ref);
  // 4. bridges: the weighted mean of every sensible target, in the first map that has one
  for (const map of reg.bridgeTargets(ref)) {
    const order = map.map((d, k) => ({ d, k })).sort((a, b) => b.d.weight - a.d.weight || a.k - b.k);
    const parts: Array<{ w: number; k: number; r: SenseRoute }> = [];
    for (const { d } of order) {
      if (!(d.weight > 0)) continue;
      const r = senseVia(reg, d.to, sensed, seen, depth + 1);
      if (r) parts.push({ w: d.weight, k: ((d.sign ?? 1) * reg.costOf(d.to)) / cost, r });
    }
    const total = parts.reduce((a, p) => a + p.w, 0);
    if (parts.length) return combine(parts.map((p) => ({ k: (p.w / total) * p.k, r: p.r })));
  }
  // 5. the refines parent, read across its own bridges in turn (as delivery falls back to it)
  const decl = reg.energetic(ref);
  if (decl?.refines) {
    const p = decl.refines.parent;
    const r = senseVia(reg, p, sensed, seen, depth + 1);
    if (r) return combine([{ k: ((decl.refines.sign ?? 1) * reg.costOf(p)) / cost, r }]);
  }
  return null;
}
