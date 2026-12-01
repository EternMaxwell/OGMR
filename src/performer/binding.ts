/**
 * Capability negotiation: resolve every concept a magic uses against what the Adapter grounds.
 * The result is an inspectable, deterministic binding plan. How closely a world realises what it
 * grounds is the adapter's choice; the plan only repeats what the adapter says about it, and says
 * when the magic has carriers that the world cannot move.
 */
import type { LexiconRegistry } from '../format/lexicon.ts';
import { resolveDelivery, resolveSensing, type Resolution, type SenseRoute } from '../format/resolve.ts';
import type { ConceptRef, Magic, SpellNode } from '../format/types.ts';
import type { WorldCapabilities } from './port.ts';

export interface PlanEntry {
  concept: ConceptRef;
  mode: 'native' | 'descendant' | 'degrade' | 'bridge' | 'refines' | 'partial' | 'dissipate';
  efficiency: number;
  targets: string[];
  /** Targets the adapter says it only approximates (its grounding's `fidelity: 'approx'`). */
  approx?: ConceptRef[];
  /** Present for carrier modifiers, which resolve against the world's carrier-modifier groundings. */
  use?: 'carrier';
}

export class BindingPlan {
  readonly delivery = new Map<ConceptRef, Resolution>();
  readonly sensing = new Map<ConceptRef, SenseRoute | null>();
  readonly carrier = new Map<ConceptRef, Resolution>();
  /** Region shapes the magic names, and whether the world lays them out (otherwise the sphere/cone stands in). */
  readonly shapes = new Map<ConceptRef, boolean>();
  /** Does the world move carriers? Without, every carrier dissipates. */
  readonly carriers: boolean;
  /** Does the prepared magic have carriers? */
  hasCarriers = false;
  private readonly carrierGrounded: ConceptRef[];
  private readonly shaped: ReadonlySet<ConceptRef>;
  private readonly reg: LexiconRegistry;
  private readonly grounded: ConceptRef[];
  private readonly sensed: ConceptRef[];
  private readonly approx: ReadonlySet<ConceptRef>;

  constructor(reg: LexiconRegistry, caps: WorldCapabilities, carriers = true) {
    this.reg = reg;
    this.carriers = carriers;
    this.grounded = caps.groundings.map((g) => g.concept).filter((c) => reg.energetic(c) !== undefined);
    this.sensed = caps.senses.filter((c) => reg.kindOf(c) === 'quantity' || reg.kindOf(c) === 'substance');
    this.approx = new Set(caps.groundings.filter((g) => g.fidelity === 'approx').map((g) => g.concept));
    this.carrierGrounded = (caps.carrierModifiers ?? []).filter((c) => reg.kindOf(c) === 'modifier');
    this.shaped = new Set((caps.shapes ?? []).filter((c) => reg.kindOf(c) === 'shape'));
  }

  /** Does the world lay this shape out? A shape is passed on exactly as named, or not at all. */
  shapeKnown(concept: ConceptRef): boolean {
    let k = this.shapes.get(concept);
    if (k === undefined) this.shapes.set(concept, (k = this.shaped.has(concept)));
    return k;
  }

  /** Carrier modifiers resolve against the world's carrier-modifier groundings. */
  carrierRoute(concept: ConceptRef): Resolution {
    let r = this.carrier.get(concept);
    if (!r) {
      r = resolveDelivery(this.reg, concept, this.carrierGrounded);
      this.carrier.set(concept, r);
    }
    return r;
  }

  route(concept: ConceptRef): Resolution {
    let r = this.delivery.get(concept);
    if (!r) {
      r = resolveDelivery(this.reg, concept, this.grounded);
      this.delivery.set(concept, r);
    }
    return r;
  }

  senseRoute(concept: ConceptRef): SenseRoute | null {
    if (!this.sensing.has(concept)) this.sensing.set(concept, resolveSensing(this.reg, concept, this.sensed));
    return this.sensing.get(concept)!;
  }

  /** Pre-resolve every concept in a magic so the plan can be inspected before anything runs. */
  prepare(m: Magic): this {
    const visit = (n: SpellNode): void => {
      if (n.role === 'emit' || n.role === 'modify') n.channels.forEach((c) => this.route(c.concept));
      if (n.role === 'react' && n.sensor) this.senseRoute(n.sensor);
      if (n.role !== 'carrier' && n.role !== 'relay' && n.shape) this.shapeKnown(n.shape.concept);
      if (n.role === 'carrier') {
        this.hasCarriers = true;
        n.modifiers.forEach((c) => this.carrierRoute(c.concept));
      }
      if (n.role === 'carrier' || n.role === 'react') n.children.forEach(visit);
    };
    m.spells.forEach((s) => s.root && visit(s.root));
    return this;
  }

  entries(): PlanEntry[] {
    const entry = (r: Resolution, use?: 'carrier'): PlanEntry => {
      const first = r.routes[0]?.steps[0];
      const mode: PlanEntry['mode'] =
        r.routes.length === 0 ? 'dissipate' : r.efficiency < 1 - 1e-9 && r.routes.every((x) => x.steps[0] === 'native') ? 'partial' : (first ?? 'dissipate');
      const approx = use ? [] : r.routes.map((x) => x.target).filter((t) => this.approx.has(t));
      return {
        concept: r.concept, mode, efficiency: r.efficiency, targets: r.routes.map((x) => `${x.sign < 0 ? '-' : ''}${x.target}×${+x.weight.toFixed(4)}`),
        ...(approx.length ? { approx } : {}), ...(use ? { use } : {}),
      };
    };
    return [...[...this.delivery.values()].map((r) => entry(r)), ...[...this.carrier.values()].map((r) => entry(r, 'carrier'))];
  }

  /** Human-readable degradation report. */
  report(): string[] {
    const lines = this.entries().map((e) => `${e.concept} -> ${e.mode}${e.targets.length ? ` [${e.targets.join(', ')}]` : ''} (eff ${e.efficiency.toFixed(3)})${e.approx ? `, approximated by the world: ${e.approx.join(', ')}` : ''}`);
    if (this.hasCarriers && !this.carriers) lines.push(`carriers -> dissipate (the world moves none)`);
    for (const [c, k] of this.shapes) lines.push(`shape ${c} -> ${k ? 'native' : 'sphere'}`);
    for (const [c, s] of this.sensing) lines.push(`sense ${c} -> ${s ? s.terms.map((t) => `${t.target} ×${+t.factor.toFixed(4)}`).join(' + ') : 'insensible'}`);
    return lines;
  }
}
