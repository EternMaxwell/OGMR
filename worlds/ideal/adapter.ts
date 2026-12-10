/**
 * Reference "ideal" world (`0013` / SpatialLocus): grounds every flux concept of a lexicon,
 * absorbs everything, has no obstacles or gravity, and senses nothing. Carriers fly straight until
 * expiry. Isolates a magic's intrinsic continuity from world discontinuities.
 */
import type { LexiconRegistry } from '../../src/format/lexicon.ts';
import type {
  Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, ModifierApplication,
  ModifierResult, Receipt, ResolvedAspect, WorldCapabilities,
} from '../../src/performer/port.ts';
import { ReferenceCarriers } from '../../kits/reference.ts';
import { ALL_PHYSICAL_SCOPES, ALL_SPATIAL_ASPECTS, evolveSpatialLocus, mergeSpatialLoci, type SpatialLocus } from '../../kits/spatial.ts';

export class IdealAdapter implements Adapter<SpatialLocus> {
  private readonly concepts: string[];
  private readonly scopes: string[];
  private readonly aspects: string[];
  private readonly carriers = new ReferenceCarriers([0, 0, 0], null, 3);
  private next = 1;

  constructor(reg: LexiconRegistry, lexicon: string) {
    const vis = reg.visible(lexicon);
    this.concepts = vis.filter((c) => reg.flux(c) !== undefined);
    this.scopes = vis.filter((c) => reg.kindOf(c) === 'scope');
    this.aspects = vis.filter((c) => reg.kindOf(c) === 'modulation');
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'ideal',
      groundings: this.concepts.map((concept) => ({ concept, fidelity: 'native' })),
      senses: [],
      scopes: this.scopes.length ? this.scopes : ALL_PHYSICAL_SCOPES,
      aspects: this.aspects.length ? this.aspects : ALL_SPATIAL_ASPECTS,
    };
  }

  step(dt: number): void {
    this.carriers.step(dt);
  }

  deliver(d: Delivery<SpatialLocus>): Receipt {
    return { absorbed: Math.abs(d.amount) };
  }

  sense(): number {
    return 0;
  }

  applyModifier(_m: ModifierApplication<SpatialLocus>): ModifierResult {
    return { handle: this.next++, costScale: 1 };
  }

  revokeModifier(): void {}

  launchCarrier(l: CarrierLaunch<SpatialLocus>): CarrierHandle {
    return this.carriers.launch(l);
  }

  trackCarrier(h: CarrierHandle): CarrierState<SpatialLocus> | null {
    return this.carriers.track(h);
  }

  releaseCarrier(h: CarrierHandle): void {
    this.carriers.release(h);
  }

  mergeLoci(entries: ReadonlyArray<{ locus: SpatialLocus; weight: number }>): SpatialLocus {
    return mergeSpatialLoci(entries);
  }

  evolveLocus(locus: SpatialLocus, aspects: readonly ResolvedAspect[], elapsed: number): SpatialLocus {
    return evolveSpatialLocus(locus, aspects, elapsed, 3);
  }
}
