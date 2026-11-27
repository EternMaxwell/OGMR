/**
 * `ogmr.physical` — the first shared ROOT lexicon. A companion package: it is NOT part of the
 * OGMR core (which is concept-free). Game lexicons extend it to become mutually compatible.
 *
 * Essence costs make 1 essence ~ 1 kJ of heat or kinetic energy.
 */
import type { Lexicon } from '../src/format/types.ts';

const ENERGY = { M: 1, L: 2, T: -2 };

export const physical: Lexicon = {
  format: 'ogmr-lexicon/0.3',
  id: 'ogmr.physical',
  version: '0.1.0',
  doc: 'Root lexicon of physical concepts: energy forms, bulk matter phases, and field modifiers.',
  concepts: [
    { kind: 'quantity', name: 'heat', dim: ENERGY, algebra: 'additive', signed: true, vector: false, support: 'field', cost: 1e-3, doc: 'Thermal energy in J; negative = cooling.' },
    { kind: 'quantity', name: 'kinetic', dim: ENERGY, algebra: 'additive', signed: false, vector: true, support: 'any', cost: 1e-3, doc: 'Kinetic energy in J imparted along the direction field.' },
    { kind: 'quantity', name: 'cohesion', dim: ENERGY, algebra: 'additive', signed: true, vector: false, support: 'any', cost: 2e-3, doc: 'Structural binding energy in J; negative = damage, positive = repair.' },
    {
      kind: 'quantity', name: 'radiance', dim: ENERGY, algebra: 'additive', signed: false, vector: false, support: 'field', cost: 5e-4,
      doc: 'Light in J.', degrade: [{ to: 'heat', weight: 0.5 }],
    },
    { kind: 'substance', name: 'solid', measure: 'mass', phase: 'solid', cost: 0.05, doc: 'Rigid matter in kg.', degrade: [{ to: 'cohesion', weight: 0.5 }] },
    { kind: 'substance', name: 'liquid', measure: 'mass', phase: 'liquid', cost: 0.02, doc: 'Liquid matter in kg.', degrade: [{ to: 'heat', weight: 0.3, sign: -1 }] },
    { kind: 'substance', name: 'granular', measure: 'mass', phase: 'granular', cost: 0.02, doc: 'Loose granular matter in kg.', degrade: [{ to: 'solid', weight: 0.8 }] },
    { kind: 'substance', name: 'creature', measure: 'count', phase: 'entity', cost: 50, doc: 'Living beings, counted. Delivering it summons creatures where a world can; worlds locate and sense it to find creatures.' },
    {
      kind: 'modifier', name: 'gravity', algebra: 'offset', neutral: 0, bounds: [-2, 2], support: 'any', cost: 0.05,
      doc: 'Offset to local gravity as a fraction of g: g_eff = g * (1 + value). Where a world cannot change gravity it is approximated by a push along gravity (against it for negative offsets).',
      emulate: [{ to: 'kinetic', weight: 0.1, dir: [0, 0, 0, 1] }],
    },
    { kind: 'modifier', name: 'drag', algebra: 'offset', neutral: 0, bounds: [0, 5], support: 'any', cost: 0.02, doc: 'Extra linear damping per second.' },
    { kind: 'predicate', name: 'scorching', of: 'heat', threshold: 5e4, above: true, doc: 'More than 50 kJ of excess heat present.' },
  ],
};
