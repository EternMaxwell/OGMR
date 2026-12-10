/**
 * Fixture lexicons and bridges used by tests, examples, and the scenario harness (`ogmr-lexicon/0.7`).
 * - `demo.frostfire`: an RPG-style lexicon that EXTENDS `ogmr.physical` (with R8 flow-fragment macros).
 * - `demo.voxel`: an unrelated spatial family connected to `ogmr.physical` via explicit bridges.
 * - `demo.mixture`: a family whose bridge splits signals over several targets (sensing rule 4).
 * - `makeRegistry()` also registers the 0D root lexicons `ogmr.social` and `ogmr.occult` and all
 *   cross-family bridges (`occult <-> social`, `occult <-> physical`, `voxel <-> physical`, `mixture -> physical`).
 */
import { param } from '../src/format/build.ts';
import { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Bridge, Lexicon } from '../src/format/types.ts';
import { occult, occultToPhysical, occultToSocial, physicalToOccult, socialToOccult } from '../lexicons/occult.ts';
import { physical } from '../lexicons/physical.ts';
import { social } from '../lexicons/social.ts';
import { wandLexicon } from '../examples/wand/lexicon.ts';

const gravity = (s: number) => ({ concept: 'ogmr.physical:gravity', weight: 0.01, value: (s - 1) / 2 });

export const frostfire: Lexicon = {
  format: 'ogmr-lexicon/0.7',
  id: 'demo.frostfire',
  version: '0.2.0',
  extends: ['ogmr.physical'],
  concepts: [
    {
      kind: 'signal', name: 'burn', signed: true, cost: 0.1,
      senseRange: { min: 0.1, max: 100, default: 10, log: true },
      refines: { parent: 'ogmr.physical:heat' },
      meta: { support: 'entity', decay: 0.3, status: { name: 'burning', threshold: 5, above: true } },
    },
    {
      kind: 'signal', name: 'frost', signed: true, cost: 0.1,
      senseRange: { min: 0.1, max: 100, default: 20, log: true },
      refines: { parent: 'ogmr.physical:heat', sign: -1 },
      meta: { support: 'entity', decay: 0.2, status: { name: 'frozen', threshold: 20, above: true } },
    },
    {
      kind: 'signal', name: 'vigor', signed: true, cost: 0.05,
      senseRange: { min: 0.1, max: 1000, default: 50, log: true },
      degrade: [{ to: 'ogmr.physical:cohesion', weight: 0.8 }],
      meta: { support: 'entity' },
    },
    {
      kind: 'signal', name: 'fear', cost: 2,
      senseRange: { min: 0.05, max: 10, default: 0.5, log: true },
      meta: { support: 'entity', decay: 0.5, status: { name: 'afraid', threshold: 0.5, above: true } },
    },
    {
      kind: 'modulation', name: 'haste', algebra: 'multiplicative', neutral: 1, bounds: [0.25, 4], cost: 0.5,
      meta: { support: 'entity' },
    },
  ],
  // Game-declared R8 flow-fragment macros (0013): single node or bounded `{ nodes, entry, edges }`.
  macros: [
    {
      name: 'burst',
      doc: 'An instant radial blast of an element plus a kinetic shove (1 node).',
      params: {
        radius: { type: 'number', min: 0.5, max: 8, default: 3 },
        element: { type: 'concept', kinds: ['signal'], default: 'ogmr.physical:heat' },
      },
      body: {
        role: 'emit',
        onset: 0,
        duration: 0,
        scope: { concept: 'ogmr.physical:sphere', args: { radius: param('radius'), falloff: 1.5 } },
        aspects: [{ concept: 'ogmr.physical:dir-radial', weight: 0.005, value: 1 }],
        channels: [
          { concept: param('element'), weight: 0.7, value: 1 },
          { concept: 'ogmr.physical:kinetic', weight: 0.3, value: 1 },
        ],
      },
    },
    {
      name: 'trail',
      doc: 'A lingering elemental trail emit (1 node).',
      params: {
        element: { type: 'concept', kinds: ['signal'], default: 'ogmr.physical:heat' },
      },
      body: {
        role: 'emit',
        onset: 0,
        duration: 0.6,
        scope: { concept: 'ogmr.physical:sphere', args: { radius: 0.8, falloff: 1 } },
        aspects: [],
        channels: [{ concept: param('element'), weight: 1, value: 1 }],
      },
    },
    {
      name: 'bolt',
      doc: 'A projectile that trails its element and bursts on contact (3 nodes: propagate -> trail + burst).',
      params: {
        speed: { type: 'number', min: 5, max: 60, default: 25 },
        size: { type: 'number', min: 0.5, max: 4, default: 2 },
        element: { type: 'concept', kinds: ['signal'], default: 'ogmr.physical:heat' },
      },
      body: {
        nodes: [
          {
            role: 'propagate',
            onset: 0,
            duration: 3,
            count: 1,
            perContact: 1,
            scope: { concept: 'ogmr.physical:ballistic', args: { speed: param('speed'), yaw: 0, pitch: 0, spread: 0, fan: 0, bodyRadius: 0.15 } },
            modifiers: [gravity(0.2)],
          },
          {
            role: 'macro',
            macro: 'trail',
            args: { element: param('element') },
          },
          {
            role: 'macro',
            macro: 'burst',
            args: { radius: param('size', 1.5, 0.5), element: param('element') },
          },
        ],
        entry: [1, 0, 0],
        edges: [
          { from: 0, event: 'start', to: 1, weight: 0.15 },
          { from: 0, event: 'end', to: 2, weight: 0.8 },
        ],
      },
    },
    {
      name: 'volley',
      doc: 'A multi-bolt fan calling trail & burst macros (3 nodes, single-stage atomic Spell).',
      params: {
        count: { type: 'number', min: 1, max: 8, default: 3 },
        spread: { type: 'number', min: 0, max: 1.2, default: 0.5 },
        speed: { type: 'number', min: 5, max: 60, default: 25 },
        element: { type: 'concept', kinds: ['signal'], default: 'ogmr.physical:heat' },
      },
      body: {
        nodes: [
          {
            role: 'propagate',
            onset: 0,
            duration: 3,
            count: param('count'),
            perContact: 1,
            scope: { concept: 'ogmr.physical:ballistic', args: { speed: param('speed'), yaw: 0, pitch: 0, spread: param('spread'), fan: 0, bodyRadius: 0.15 } },
            modifiers: [gravity(0.2)],
          },
          {
            role: 'macro',
            macro: 'trail',
            args: { element: param('element') },
          },
          {
            role: 'macro',
            macro: 'burst',
            args: { radius: 3.5, element: param('element') },
          },
        ],
        entry: [1, 0, 0],
        edges: [
          { from: 0, event: 'start', to: 1, weight: 0.15 },
          { from: 0, event: 'end', to: 2, weight: 0.8 },
        ],
      },
    },
  ],
};

export const voxel: Lexicon = {
  format: 'ogmr-lexicon/0.7',
  id: 'demo.voxel',
  version: '0.2.0',
  concepts: [
    { kind: 'signal', name: 'thermal', signed: true, cost: 1e-3, senseRange: { min: 0.1, max: 1e6, default: 100, log: true } },
    { kind: 'signal', name: 'force', cost: 1e-3, senseRange: { min: 0.1, max: 1e6, default: 50, log: true }, meta: { vector: true } },
    { kind: 'signal', name: 'breakage', cost: 2e-3, senseRange: { min: 1, max: 1e6, default: 100, log: true } },
    { kind: 'modulation', name: 'lift', algebra: 'offset', neutral: 0, bounds: [-2, 2], cost: 0.05 },
    {
      kind: 'scope', name: 'volume',
      params: {
        radius: { min: 0.05, max: 30, default: 1, log: true },
        falloff: { min: 0, max: 4, default: 1 },
      },
      doc: 'Spherical block region in the voxel family.',
    },
    {
      kind: 'scope', name: 'throw',
      params: {
        speed: { min: 0, max: 300, default: 0 },
        yaw: { min: -Math.PI, max: Math.PI, default: 0 },
        pitch: { min: -Math.PI / 2, max: Math.PI / 2, default: 0 },
        spread: { min: 0, max: Math.PI, default: 0 },
        fan: { min: 0, max: 1, default: 0 },
        bodyRadius: { min: 0.02, max: 2, default: 0.1, log: true },
      },
      doc: 'Ballistic throw parameters in the voxel family.',
    },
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
    { from: 'volume', to: [{ to: 'sphere', weight: 1 }] },
    { from: 'throw', to: [{ to: 'ballistic', weight: 1 }] },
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
    { from: 'sphere', to: [{ to: 'volume', weight: 1 }] },
    { from: 'ballistic', to: [{ to: 'throw', weight: 1 }] },
  ],
};

/** A family whose concepts the bridge to the root *splits* over several targets (sensing, §4.3 rule 4). */
export const mixture: Lexicon = {
  format: 'ogmr-lexicon/0.7',
  id: 'demo.mixture',
  version: '0.2.0',
  concepts: [
    { kind: 'signal', name: 'blast', cost: 1e-3, senseRange: { min: 0.1, max: 1e6, default: 100, log: true }, doc: 'Heat and impact at once.' },
    { kind: 'signal', name: 'scald', cost: 1e-3, senseRange: { min: 0.1, max: 1e6, default: 100, log: true }, doc: 'Heat that also breaks things.' },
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

/** A registry with all root lexicons (`physical`, `social`, `occult`), fixture lexicons, and bridges. */
export function makeRegistry(): LexiconRegistry {
  return new LexiconRegistry()
    .add(physical)
    .add(frostfire)
    .add(voxel)
    .addBridge(voxelToPhysical)
    .addBridge(physicalToVoxel)
    .add(wandLexicon)
    .add(mixture)
    .addBridge(mixtureToPhysical)
    .add(social)
    .add(occult)
    .addBridge(occultToSocial)
    .addBridge(socialToOccult)
    .addBridge(occultToPhysical)
    .addBridge(physicalToOccult);
}
