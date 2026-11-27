/**
 * Concept resolution: how a concept is realised in terms of a set of *grounded* concepts.
 * Used by the Performer (grounded = what an Adapter supports) and by the codec
 * (grounded = the root basis, to compute anchor vectors). Everything is in the budget domain.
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
  const set = new Set(grounded);
  const routes = merge(resolve(reg, ref, set, grounded, new Set(), 0));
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
  for (const r of routes) {
    const m = out.find((x) => x.target === r.target && x.sign === r.sign);
    if (m) m.weight += r.weight;
    else out.push({ ...r, steps: [...r.steps] });
  }
  return out;
}

export interface SenseRoute {
  target: ConceptRef;
  /** sensed(ref) = factor x sensed(target). */
  factor: number;
}

/** How to sense `ref` using the concepts a world can sense. Null = insensible (never triggers). */
export function resolveSensing(reg: LexiconRegistry, ref: ConceptRef, sensed: readonly ConceptRef[]): SenseRoute | null {
  const cost = reg.costOf(ref);
  if (!(cost > 0)) return null;
  if (sensed.includes(ref)) return { target: ref, factor: 1 };
  for (const g of sensed) {
    const hit = reg.refinesChain(g).find((x) => x.ref === ref);
    if (hit) return { target: g, factor: (hit.sign * reg.costOf(g)) / cost };
  }
  for (const a of reg.refinesChain(ref)) {
    if (sensed.includes(a.ref)) return { target: a.ref, factor: (a.sign * reg.costOf(a.ref)) / cost };
  }
  return null;
}
