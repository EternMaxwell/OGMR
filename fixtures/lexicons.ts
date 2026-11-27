/**
 * Fixture lexicons and bridges used by tests (not deliverables).
 * - demo.frostfire: an RPG-style lexicon that EXTENDS the physical root (compatible by ancestry).
 * - demo.voxel: an unrelated family, made compatible with the root only through an explicit bridge.
 */
import { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Bridge, Lexicon } from '../src/format/types.ts';
import { physical } from '../lexicons/physical.ts';

export const frostfire: Lexicon = {
  format: 'ogmr-lexicon/0.1',
  id: 'demo.frostfire',
  version: '0.1.0',
  extends: ['ogmr.physical'],
  concepts: [
    { kind: 'quantity', name: 'burn', dim: { A: 1 }, algebra: 'saturating', bounds: [0, 100], signed: true, vector: false, support: 'entity', decay: 0.3, cost: 0.1, refines: { parent: 'ogmr.physical:heat' } },
    { kind: 'quantity', name: 'frost', dim: { A: 1 }, algebra: 'saturating', bounds: [0, 100], signed: true, vector: false, support: 'entity', decay: 0.2, cost: 0.1, refines: { parent: 'ogmr.physical:heat', sign: -1 } },
    { kind: 'quantity', name: 'vigor', dim: { A: 1 }, algebra: 'saturating', bounds: [0, 1000], signed: true, vector: false, support: 'entity', cost: 0.05, degrade: [{ to: 'ogmr.physical:cohesion', weight: 0.8 }] },
    { kind: 'quantity', name: 'fear', dim: { A: 1 }, algebra: 'saturating', bounds: [0, 1], signed: false, vector: false, support: 'entity', decay: 0.5, cost: 2 },
    { kind: 'modifier', name: 'haste', algebra: 'multiplicative', neutral: 1, bounds: [0.25, 4], support: 'entity', cost: 0.5 },
    { kind: 'predicate', name: 'burning', of: 'burn', threshold: 5, above: true },
    { kind: 'predicate', name: 'frozen', of: 'frost', threshold: 20, above: true },
    { kind: 'predicate', name: 'afraid', of: 'fear', threshold: 0.5, above: true },
  ],
};

export const voxel: Lexicon = {
  format: 'ogmr-lexicon/0.1',
  id: 'demo.voxel',
  version: '0.1.0',
  concepts: [
    { kind: 'quantity', name: 'thermal', dim: { M: 1, L: 2, T: -2 }, algebra: 'additive', signed: true, vector: false, support: 'field', cost: 1e-3 },
    { kind: 'quantity', name: 'force', dim: { M: 1, L: 2, T: -2 }, algebra: 'additive', signed: false, vector: true, support: 'any', cost: 1e-3 },
    { kind: 'quantity', name: 'breakage', dim: { M: 1, L: 2, T: -2 }, algebra: 'additive', signed: false, vector: false, support: 'any', cost: 2e-3 },
    { kind: 'modifier', name: 'lift', algebra: 'offset', neutral: 0, bounds: [-2, 2], support: 'any', cost: 0.05 },
  ],
};

export const voxelToPhysical: Bridge = {
  format: 'ogmr-bridge/0.1',
  id: 'demo.voxel-to-physical',
  from: 'demo.voxel',
  to: 'ogmr.physical',
  map: [
    { from: 'thermal', to: [{ to: 'heat', weight: 1 }] },
    { from: 'force', to: [{ to: 'kinetic', weight: 0.95 }] },
    { from: 'breakage', to: [{ to: 'cohesion', weight: 1, sign: -1 }] },
    { from: 'lift', to: [{ to: 'gravity', weight: 1, sign: -1 }] },
  ],
};

/** A registry with the root, both fixture lexicons and the bridge. */
export function makeRegistry(): LexiconRegistry {
  return new LexiconRegistry().add(physical).add(frostfire).add(voxel).addBridge(voxelToPhysical);
}
