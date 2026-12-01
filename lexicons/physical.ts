/**
 * `ogmr.physical` — the first shared ROOT lexicon. A companion package: it is NOT part of the
 * OGMR core (which is concept-free). Game lexicons extend it to become mutually compatible.
 *
 * Essence costs make 1 essence ~ 1 kJ of heat or kinetic energy.
 */
import type { Lexicon } from '../src/format/types.ts';

const ENERGY = { M: 1, L: 2, T: -2 };

export const physical: Lexicon = {
  format: 'ogmr-lexicon/0.5',
  id: 'ogmr.physical',
  version: '0.2.0',
  doc: 'Root lexicon of physical concepts: energy forms, bulk matter phases, field and carrier modifiers, and region shapes.',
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
    // Carrier modifiers: how a carrier moves and what a contact does to it. They are physics, so worlds
    // realise them (lexicons/physical-carriers.ts is a kit that does it for any adapter).
    { kind: 'modifier', name: 'thrust', algebra: 'offset', neutral: 0, bounds: [-5, 5], support: 'entity', cost: 0.02, doc: 'Speed growth rate of a carrier per second: speed x exp(value x dt); negative slows it.' },
    { kind: 'modifier', name: 'bounce', algebra: 'offset', neutral: 0, bounds: [0, 16], support: 'entity', cost: 0.02, doc: 'Surface contacts a carrier reflects off (the whole part of the value) before a surface contact stops it.' },
    { kind: 'modifier', name: 'restitution', algebra: 'offset', neutral: 1, bounds: [0, 1], support: 'entity', cost: 0.01, doc: 'Fraction of its speed a carrier keeps at each reflection.' },
    { kind: 'modifier', name: 'pierce', algebra: 'offset', neutral: 0, bounds: [0, 16], support: 'entity', cost: 0.05, doc: 'Bodies a carrier passes through (the whole part of the value) before a body contact stops it. A pierced body is not struck again.' },
    { kind: 'modifier', name: 'homing', algebra: 'offset', neutral: 0, bounds: [-6, 6], support: 'entity', cost: 0.05, doc: 'Turn rate in rad/s toward the nearest creature the world locates (negative: away), never past it.' },
    { kind: 'modifier', name: 'recall', algebra: 'offset', neutral: 0, bounds: [-6, 6], support: 'entity', cost: 0.05, doc: 'Turn rate in rad/s toward the caster, or where the cast began when the world cannot locate the caster.' },
    { kind: 'modifier', name: 'jitter', algebra: 'offset', neutral: 0, bounds: [0, 6], support: 'entity', cost: 0.02, doc: 'Random turning: each step turns the heading by a random angle of at most value x dt rad. The world draws the randomness (from its own seed, if it wants runs to repeat).' },
    // Shapes: how a region is laid out inside its sphere/cone. Worlds that do not know one use the sphere/cone.
    { kind: 'shape', name: 'line', doc: 'A segment from the region centre along its forward direction, radius long and width thick.', params: { width: { min: 0.05, max: 10, default: 0.5, doc: 'Thickness in metres.' } } },
    { kind: 'shape', name: 'wall', doc: 'A slab through the centre, across the forward direction: within radius of the centre and thickness/2 of the plane.', params: { thickness: { min: 0.05, max: 5, default: 0.5, doc: 'Thickness in metres.' } } },
    { kind: 'shape', name: 'shell', doc: 'A hollow sphere (a ring in 2D): within width/2 of the region radius from the centre.', params: { width: { min: 0.05, max: 10, default: 1, doc: 'Thickness in metres.' } } },
    { kind: 'predicate', name: 'scorching', of: 'heat', threshold: 5e4, above: true, doc: 'More than 50 kJ of excess heat present.' },
  ],
};
