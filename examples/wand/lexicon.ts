/**
 * `demo.wand`: a game lexicon for a deck-wand spell system (the genre mechanic of Noita-like games:
 * a wand is a linear list of cards). It extends the physical root and declares only what that kind
 * of game needs beyond it. Every concept says how it degrades, so any world of the root family can
 * still run the magic. Names are generic; the coverage study maps them to Noita spells.
 */
import type { Lexicon } from '../../src/format/types.ts';

export const wandLexicon: Lexicon = {
  format: 'ogmr-lexicon/0.6',
  id: 'demo.wand',
  version: '0.1.0',
  extends: ['ogmr.physical'],
  doc: 'Concepts of a deck-wand spell system: elemental damage types, liquids and two flight-path carrier modifiers.',
  concepts: [
    {
      kind: 'quantity', name: 'electricity', dim: { M: 1, L: 2, T: -2 }, algebra: 'additive', signed: false, vector: false, support: 'any', cost: 2e-3,
      doc: 'Electrical damage in J. Worlds without it get heat and a shock.', degrade: [{ to: 'ogmr.physical:heat', weight: 0.6 }, { to: 'ogmr.physical:kinetic', weight: 0.3 }],
    },
    {
      kind: 'quantity', name: 'poison', dim: { A: 1 }, algebra: 'saturating', bounds: [0, 100], signed: true, vector: false, support: 'entity', decay: 0.1, cost: 0.1,
      doc: 'Toxin on a creature. Worlds without it get structural damage.', degrade: [{ to: 'ogmr.physical:cohesion', weight: 0.5, sign: -1 }],
    },
    {
      kind: 'quantity', name: 'healing', dim: { A: 1 }, algebra: 'additive', signed: false, vector: false, support: 'entity', cost: 0.05,
      doc: 'Restored health. Worlds without it get repair.', degrade: [{ to: 'ogmr.physical:cohesion', weight: 0.8 }],
    },
    { kind: 'substance', name: 'oil', measure: 'mass', phase: 'liquid', cost: 0.03, doc: 'Flammable liquid in kg.', refines: { parent: 'ogmr.physical:liquid' } },
    {
      kind: 'substance', name: 'acid', measure: 'mass', phase: 'liquid', cost: 0.04, doc: 'Corrosive liquid in kg; worlds without it get liquid and corrosion.',
      degrade: [{ to: 'ogmr.physical:liquid', weight: 0.5 }, { to: 'ogmr.physical:cohesion', weight: 0.4, sign: -1 }],
    },
    { kind: 'modifier', name: 'wave', algebra: 'offset', neutral: 0, bounds: [0, 1], support: 'entity', cost: 0.01, doc: 'Carrier modifier: a sideways wave in the flight path (amplitude in metres).' },
    { kind: 'modifier', name: 'orbit', algebra: 'offset', neutral: 0, bounds: [0, 1], support: 'entity', cost: 0.01, doc: 'Carrier modifier: the carrier circles its launch point (radius in metres, 0..1 x 4 m).' },
  ],
};
