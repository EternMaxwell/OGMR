/**
 * Reference "ideal" world: grounds every energetic concept of a lexicon, absorbs everything, has no
 * obstacles and no gravity, and senses nothing. Its carriers fly straight until they expire. It
 * isolates a magic's INTRINSIC behaviour from world discontinuities (hit/miss, saturation), which is
 * what the codec continuity measurements need.
 */
import type { LexiconRegistry } from '../../src/format/lexicon.ts';
import type { Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, ModifierApplication, Receipt, WorldCapabilities } from '../../src/performer/port.ts';
import { ReferenceCarriers } from '../../src/performer/reference.ts';

export class IdealAdapter implements Adapter {
  private readonly concepts: string[];
  private readonly carriers = new ReferenceCarriers([0, 0, 0], null);
  private next = 1;
  constructor(reg: LexiconRegistry, lexicon: string) {
    this.concepts = reg.visible(lexicon).filter((c) => reg.energetic(c));
  }
  capabilities(): WorldCapabilities {
    return { name: 'ideal', dims: 3, metersPerUnit: 1, groundings: this.concepts.map((concept) => ({ concept, fidelity: 'native' })), senses: [] };
  }
  /** Advance the world: move its carriers. */
  step(dt: number): void {
    this.carriers.step(dt);
  }
  deliver(d: Delivery): Receipt {
    return { absorbed: Math.abs(d.amount) };
  }
  sense(): number {
    return 0;
  }
  applyModifier(_m: ModifierApplication): number {
    return this.next++;
  }
  revokeModifier(): void {}
  launchCarrier(l: CarrierLaunch): CarrierHandle {
    return this.carriers.launch(l);
  }
  trackCarrier(h: CarrierHandle): CarrierState | null {
    return this.carriers.track(h);
  }
  releaseCarrier(h: CarrierHandle): void {
    this.carriers.release(h);
  }
}
