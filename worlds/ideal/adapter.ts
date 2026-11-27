/**
 * Reference "ideal" world: grounds every energetic concept of a lexicon, absorbs everything, has no
 * obstacles and no gravity, and senses nothing. It isolates a magic's INTRINSIC behaviour from world
 * discontinuities (hit/miss, saturation), which is what the codec continuity measurements need.
 */
import type { LexiconRegistry } from '../../src/format/lexicon.ts';
import type { Adapter, Delivery, Hit, ModifierApplication, Receipt, WorldCapabilities } from '../../src/performer/port.ts';

export class IdealAdapter implements Adapter {
  private readonly concepts: string[];
  private next = 1;
  constructor(reg: LexiconRegistry, lexicon: string) {
    this.concepts = reg.visible(lexicon).filter((c) => reg.energetic(c));
  }
  capabilities(): WorldCapabilities {
    return { name: 'ideal', dims: 3, metersPerUnit: 1, gravity: [0, 0, 0], groundings: this.concepts.map((concept) => ({ concept, fidelity: 'native' })), senses: [] };
  }
  deliver(d: Delivery): Receipt {
    return { absorbed: Math.abs(d.amount) };
  }
  sense(): number {
    return 0;
  }
  probe(): Hit | null {
    return null;
  }
  applyModifier(_m: ModifierApplication): number {
    return this.next++;
  }
  revokeModifier(): void {}
}
