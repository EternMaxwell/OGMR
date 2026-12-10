/**
 * Capability negotiation (`0013`): resolve every signal, modulation, aspect, sensor and scope a
 * Magic uses against what the Adapter declares.
 */
import type { LexiconRegistry } from '../format/lexicon.ts';
import {
  adaptScope, resolveDelivery, resolveScope, resolveSensing,
  type Resolution, type ScopeResolution, type SenseRoute,
} from '../format/resolve.ts';
import type { ConceptRef, Magic, ScopeUse } from '../format/types.ts';
import type { WorldCapabilities } from './port.ts';

export interface PlanEntry {
  concept: ConceptRef;
  mode: 'native' | 'descendant' | 'degrade' | 'bridge' | 'refines' | 'partial' | 'dissipate';
  efficiency: number;
  targets: string[];
  approx?: ConceptRef[];
  use?: 'aspect';
}

export class BindingPlan {
  readonly delivery = new Map<ConceptRef, Resolution>();
  readonly sensing = new Map<ConceptRef, SenseRoute | null>();
  readonly aspects = new Map<ConceptRef, Resolution>();
  readonly scopes = new Map<ConceptRef, ScopeResolution>();
  readonly carriers: boolean;
  hasCarriers = false;

  private readonly reg: LexiconRegistry;
  private readonly grounded: ConceptRef[];
  private readonly sensed: ConceptRef[];
  private readonly approx: ReadonlySet<ConceptRef>;
  private readonly aspectGrounded: ConceptRef[];
  private readonly supportedScopes: ConceptRef[];

  constructor(reg: LexiconRegistry, caps: WorldCapabilities, carriers = true) {
    this.reg = reg;
    this.carriers = carriers;
    this.grounded = caps.groundings.map((g) => g.concept).filter((c) => reg.flux(c) !== undefined);
    this.sensed = caps.senses.filter((c) => reg.kindOf(c) === 'signal');
    this.approx = new Set(caps.groundings.filter((g) => g.fidelity === 'approx').map((g) => g.concept));
    this.aspectGrounded = (caps.aspects ?? []).filter((c) => reg.kindOf(c) === 'modulation');
    this.supportedScopes = (caps.scopes ?? []).filter((c) => reg.kindOf(c) === 'scope');
  }

  route(concept: ConceptRef): Resolution {
    let r = this.delivery.get(concept);
    if (!r) {
      r = resolveDelivery(this.reg, concept, this.grounded);
      this.delivery.set(concept, r);
    }
    return r;
  }

  aspectRoute(concept: ConceptRef): Resolution {
    let r = this.aspects.get(concept);
    if (!r) {
      r = resolveDelivery(this.reg, concept, this.aspectGrounded);
      this.aspects.set(concept, r);
    }
    return r;
  }

  senseRoute(concept: ConceptRef): SenseRoute | null {
    if (!this.sensing.has(concept)) this.sensing.set(concept, resolveSensing(this.reg, concept, this.sensed));
    return this.sensing.get(concept)!;
  }

  scopeRoute(concept: ConceptRef): ScopeResolution {
    let r = this.scopes.get(concept);
    if (!r) {
      r = resolveScope(this.reg, concept, this.supportedScopes);
      this.scopes.set(concept, r);
    }
    return r;
  }

  /** Adapt a node's scope to the world's resolved target scope (or undefined -> world locus default). */
  resolveScopeUse(use: ScopeUse | undefined): ScopeUse | undefined {
    if (!use) return undefined;
    const res = this.scopeRoute(use.concept);
    return res.target ? adaptScope(this.reg, use, res.target) : undefined;
  }

  prepare(m: Magic): this {
    for (const def of m.defs) {
      for (const n of def.nodes) {
        if (n.role === 'emit' || n.role === 'modulate') n.channels.forEach((c) => this.route(c.concept));
        if (n.role === 'emit' || n.role === 'gate') n.aspects.forEach((c) => this.aspectRoute(c.concept));
        if (n.role === 'propagate') {
          this.hasCarriers = true;
          n.modifiers.forEach((c) => this.aspectRoute(c.concept));
        }
        if (n.role === 'gate' && n.sensor) this.senseRoute(n.sensor);
        if (n.role !== 'port' && n.scope) this.scopeRoute(n.scope.concept);
      }
    }
    return this;
  }

  entries(): PlanEntry[] {
    const entry = (r: Resolution, use?: 'aspect'): PlanEntry => {
      const first = r.routes[0]?.steps[0];
      const mode: PlanEntry['mode'] =
        r.routes.length === 0 ? 'dissipate' : r.efficiency < 1 - 1e-9 && r.routes.every((x) => x.steps[0] === 'native') ? 'partial' : (first ?? 'dissipate');
      const approx = use ? [] : r.routes.map((x) => x.target).filter((t) => this.approx.has(t));
      return {
        concept: r.concept,
        mode,
        efficiency: r.efficiency,
        targets: r.routes.map((x) => `${x.sign < 0 ? '-' : ''}${x.target}×${+x.weight.toFixed(4)}`),
        ...(approx.length ? { approx } : {}),
        ...(use ? { use } : {}),
      };
    };
    return [...[...this.delivery.values()].map((r) => entry(r)), ...[...this.aspects.values()].map((r) => entry(r, 'aspect'))];
  }

  report(): string[] {
    const lines = this.entries().map(
      (e) =>
        `${e.concept}${e.use ? ' (aspect)' : ''} -> ${e.mode}${e.targets.length ? ` [${e.targets.join(', ')}]` : ''} (eff ${e.efficiency.toFixed(3)})${e.approx ? `, approximated by the world: ${e.approx.join(', ')}` : ''}`,
    );
    if (this.hasCarriers && !this.carriers) lines.push('propagate -> dissipate (the world moves none)');
    for (const [c, r] of this.scopes) lines.push(`scope ${c} -> ${r.mode}${r.target && r.target !== c ? ` [${r.target}]` : ''}`);
    for (const [c, s] of this.sensing) lines.push(`sense ${c} -> ${s ? s.terms.map((t) => `${t.target} ×${+t.factor.toFixed(4)}`).join(' + ') : 'insensible'}`);
    return lines;
  }
}
