/**
 * Fixture lexicons and bridges used by tests (not deliverables).
 * - demo.frostfire: an RPG-style lexicon that EXTENDS the physical root (compatible by ancestry).
 * - demo.voxel: an unrelated family, made compatible with the root only through an explicit bridge.
 */
import { param } from '../src/format/build.ts';
import { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Bridge, Lexicon } from '../src/format/types.ts';
import { physical } from '../lexicons/physical.ts';
import { wandLexicon } from '../examples/wand/lexicon.ts';

/** Carrier fields a plain carrier takes (one fan of instances; the first contact fires every contact child). */
const STILL = { fan: 0, perContact: 1 };
/** Gravity scale s, asked of the world as the root's gravity carrier modifier (g x (1 + value), strength value / 2). */
const gravity = (s: number) => ({ concept: 'ogmr.physical:gravity', weight: 0.01, value: (s - 1) / 2 });

export const frostfire: Lexicon = {
  format: 'ogmr-lexicon/0.6',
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
  // Game-declared macros (R8). Bodies are ordinary nodes whose fields may bind parameters.
  macros: [
    {
      name: 'burst',
      doc: 'An instant radial blast of an element plus a kinetic shove.',
      params: {
        radius: { type: 'number', min: 0.5, max: 8, default: 3 },
        element: { type: 'concept', kinds: ['quantity', 'substance'], default: 'ogmr.physical:heat' },
      },
      body: {
        role: 'emit', duration: 0, radius: param('radius'), coneCos: -1, falloff: 1.5, dir: [1, 0, 0], growth: 1,
        channels: [{ concept: param('element'), weight: 0.7, value: 1 }, { concept: 'ogmr.physical:kinetic', weight: 0.3, value: 1 }],
      },
    },
    {
      name: 'bolt',
      doc: 'A projectile that trails its element and bursts on contact. Occupies 2 levels.',
      params: {
        speed: { type: 'number', min: 5, max: 60, default: 25 },
        size: { type: 'number', min: 0.5, max: 4, default: 2 },
        element: { type: 'concept', kinds: ['quantity', 'substance'], default: 'ogmr.physical:heat' },
      },
      body: {
        role: 'carrier', duration: 3, speed: param('speed'), yaw: 0, pitch: 0, spread: 0, count: 1, bodyRadius: 0.15, ...STILL, modifiers: [gravity(0.2)],
        children: [
          { role: 'emit', share: 0.15, onset: 0, when: 'start', duration: 0.6, radius: 0.8, coneCos: -1, falloff: 1, dir: [0, 0, 0], growth: 1, channels: [{ concept: param('element'), weight: 1, value: 1 }] },
          { role: 'macro', macro: 'burst', share: 0.8, onset: 0, when: 'end', args: { radius: param('size', 1.5, 0.5), element: param('element') } },
        ],
      },
    },
    {
      name: 'volley',
      doc: 'A fan of bolts. Occupies all 3 levels, so it fits only at a spell root.',
      params: {
        count: { type: 'number', min: 1, max: 8, default: 3 },
        spread: { type: 'number', min: 0, max: 1.2, default: 0.5 },
        speed: { type: 'number', min: 5, max: 60, default: 25 },
        element: { type: 'concept', kinds: ['quantity', 'substance'], default: 'ogmr.physical:heat' },
      },
      body: {
        role: 'carrier', duration: 0.05, speed: 0, yaw: 0, pitch: 0, spread: param('spread'), count: param('count'), bodyRadius: 0.1, ...STILL, modifiers: [gravity(0)],
        children: [{ role: 'macro', macro: 'bolt', share: 1, onset: 0, when: 'end', args: { speed: param('speed'), element: param('element') } }],
      },
    },
  ],
};

export const voxel: Lexicon = {
  format: 'ogmr-lexicon/0.6',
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


/** The reverse bridge, so physical magic reaches worlds grounded only in the voxel family. */
export const physicalToVoxel: Bridge = {
  format: 'ogmr-bridge/0.1',
  id: 'demo.physical-to-voxel',
  from: 'ogmr.physical',
  to: 'demo.voxel',
  map: [
    { from: 'heat', to: [{ to: 'thermal', weight: 1 }] },
    { from: 'kinetic', to: [{ to: 'force', weight: 0.95 }] },
    { from: 'cohesion', to: [{ to: 'breakage', weight: 1, sign: -1 }] },
    { from: 'gravity', to: [{ to: 'lift', weight: 1, sign: -1 }] },
  ],
};
/** A family whose concepts the bridge to the root *splits* over several targets (sensing, §4.3 rule 4). */
export const mixture: Lexicon = {
  format: 'ogmr-lexicon/0.6',
  id: 'demo.mixture',
  version: '0.1.0',
  concepts: [
    { kind: 'quantity', name: 'blast', dim: { M: 1, L: 2, T: -2 }, algebra: 'additive', signed: false, vector: false, support: 'any', cost: 1e-3, doc: 'Heat and impact at once.' },
    { kind: 'quantity', name: 'scald', dim: { M: 1, L: 2, T: -2 }, algebra: 'additive', signed: false, vector: false, support: 'any', cost: 1e-3, doc: 'Heat that also breaks things.' },
  ],
};

export const mixtureToPhysical: Bridge = {
  format: 'ogmr-bridge/0.1',
  id: 'demo.mixture-to-physical',
  from: 'demo.mixture',
  to: 'ogmr.physical',
  map: [
    { from: 'blast', to: [{ to: 'heat', weight: 0.6 }, { to: 'kinetic', weight: 0.4 }] },
    { from: 'scald', to: [{ to: 'cohesion', weight: 0.5, sign: -1 }, { to: 'heat', weight: 0.5 }] },
  ],
};

/** A registry with the root, the fixture lexicons and their bridges. */
export function makeRegistry(): LexiconRegistry {
  return new LexiconRegistry()
    .add(physical)
    .add(frostfire)
    .add(voxel)
    .addBridge(voxelToPhysical)
    .addBridge(physicalToVoxel)
    .add(wandLexicon)
    .add(mixture)
    .addBridge(mixtureToPhysical);
}
