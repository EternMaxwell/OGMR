/**
 * `ogmr.physical` — the spatial/physical shared ROOT lexicon (`ogmr-lexicon/0.7` / 0013).
 * Optional companion package, NOT part of the dimension-agnostic OGMR core.
 *
 * Declares:
 * - SI time/multiplicity ranges;
 * - physical signals (heat, kinetic, cohesion, radiance, solid, liquid, granular, creature);
 * - field, emit/gate aspect, and carrier-motion modulations;
 * - spatial scopes (`sphere`, `cone`, `line`, `wall`, `shell`, `ballistic`) with `refines` inheritance.
 */
import type { Lexicon } from '../src/format/types.ts';

const ENERGY = { M: 1, L: 2, T: -2 };

export const physical: Lexicon = {
  format: 'ogmr-lexicon/0.7',
  id: 'ogmr.physical',
  version: '0.4.0',
  doc: 'Root lexicon of physical/spatial concepts: signals, field/aspect/motion modulations, and spatial scopes.',
  ranges: {
    onset: { min: 0, max: 10, default: 0, doc: 'Delay in seconds.' },
    duration: { min: 0, max: 60, default: 0, doc: 'Lifetime/duration in seconds.' },
    cooldown: { min: 0.05, max: 30, default: 1, log: true, doc: 'Gate recharge time in seconds.' },
    window: { min: 0, max: 10, default: 1, doc: 'Join synchronisation window in seconds.' },
    count: { min: 1, max: 64, default: 1, log: true, doc: 'Propagating instance multiplicity.' },
    threshold: { min: 1e-2, max: 1e6, default: 1, log: true, doc: 'Default observation threshold.' },
  },
  concepts: [
    // ---- Signals (unifies quantities & substances; physical metadata lives in `meta`) ----
    {
      kind: 'signal', name: 'heat', cost: 1e-3, signed: true,
      senseRange: { min: 1e-1, max: 1e6, default: 100, log: true },
      meta: { dim: ENERGY, unit: 'J', support: 'field' },
      doc: 'Thermal energy in J; negative = cooling.',
    },
    {
      kind: 'signal', name: 'kinetic', cost: 1e-3,
      senseRange: { min: 1e-1, max: 1e6, default: 50, log: true },
      meta: { dim: ENERGY, unit: 'J', vector: true, support: 'any' },
      doc: 'Kinetic energy in J imparted along the direction mix.',
    },
    {
      kind: 'signal', name: 'cohesion', cost: 2e-3, signed: true,
      senseRange: { min: 1, max: 1e6, default: 100, log: true },
      meta: { dim: ENERGY, unit: 'J', support: 'any' },
      doc: 'Structural binding energy in J; negative = damage, positive = repair.',
    },
    {
      kind: 'signal', name: 'radiance', cost: 5e-4,
      senseRange: { min: 1e-1, max: 1e6, default: 50, log: true },
      degrade: [{ to: 'heat', weight: 0.5 }],
      meta: { dim: ENERGY, unit: 'J', support: 'field' },
      doc: 'Light in J.',
    },
    {
      kind: 'signal', name: 'solid', cost: 0.05,
      senseRange: { min: 0.1, max: 1e4, default: 10, log: true },
      degrade: [{ to: 'cohesion', weight: 0.5 }],
      meta: { measure: 'mass', phase: 'solid', unit: 'kg' },
      doc: 'Rigid matter in kg.',
    },
    {
      kind: 'signal', name: 'liquid', cost: 0.02,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      degrade: [{ to: 'heat', weight: 0.3, sign: -1 }],
      meta: { measure: 'mass', phase: 'liquid', unit: 'kg' },
      doc: 'Liquid matter in kg.',
    },
    {
      kind: 'signal', name: 'granular', cost: 0.02,
      senseRange: { min: 0.1, max: 1e4, default: 10, log: true },
      degrade: [{ to: 'solid', weight: 0.8 }],
      meta: { measure: 'mass', phase: 'granular', unit: 'kg' },
      doc: 'Loose granular matter in kg.',
    },
    {
      kind: 'signal', name: 'creature', cost: 50,
      senseRange: { min: 0.1, max: 100, default: 1, log: true },
      meta: { measure: 'count', phase: 'entity' },
      doc: 'Living beings, counted.',
    },

    // ---- Field & carrier modulations ----
    { kind: 'modulation', name: 'gravity', algebra: 'offset', neutral: 0, bounds: [-2, 2], cost: 0.05, doc: 'Offset to local gravity as a fraction of g: g_eff = g * (1 + value).' },
    { kind: 'modulation', name: 'drag', algebra: 'offset', neutral: 0, bounds: [0, 5], cost: 0.02, doc: 'Extra linear damping per second.' },
    { kind: 'modulation', name: 'thrust', algebra: 'offset', neutral: 0, bounds: [-5, 5], cost: 0.02, doc: 'Carrier speed growth rate per second: speed * exp(value * dt).' },
    { kind: 'modulation', name: 'bounce', algebra: 'offset', neutral: 0, bounds: [0, 16], cost: 0.02, doc: 'Surface reflections before a surface contact stops the carrier.' },
    { kind: 'modulation', name: 'restitution', algebra: 'offset', neutral: 1, bounds: [0, 1], cost: 0.01, doc: 'Fraction of speed kept at each reflection.' },
    { kind: 'modulation', name: 'pierce', algebra: 'offset', neutral: 0, bounds: [0, 16], cost: 0.05, doc: 'Bodies a carrier passes through before a body contact stops it.' },
    { kind: 'modulation', name: 'homing', algebra: 'offset', neutral: 0, bounds: [-6, 6], cost: 0.05, doc: 'Turn rate in rad/s toward the nearest creature (negative: away).' },
    { kind: 'modulation', name: 'recall', algebra: 'offset', neutral: 0, bounds: [-6, 6], cost: 0.05, doc: 'Turn rate in rad/s toward the caster or cast origin.' },
    { kind: 'modulation', name: 'jitter', algebra: 'offset', neutral: 0, bounds: [0, 6], cost: 0.02, doc: 'Random heading turn up to value * dt rad per step (world-seeded).' },

    // ---- Emit / gate spatial aspects (moved cleanly out of core node fields!) ----
    { kind: 'modulation', name: 'growth', algebra: 'multiplicative', neutral: 1, bounds: [0.1, 10], cost: 0.01, doc: 'Final/initial scope radius ratio over continuous emission.' },
    { kind: 'modulation', name: 'sweep', algebra: 'offset', neutral: 0, bounds: [-6, 6], cost: 0.01, doc: 'Aim turn rate in rad/s about frame normal across gate fires.' },
    { kind: 'modulation', name: 'dir-radial', algebra: 'offset', neutral: 0, bounds: [-1, 1], cost: 0.005, doc: 'Radial component of vector delivery direction mix.' },
    { kind: 'modulation', name: 'dir-forward', algebra: 'offset', neutral: 0, bounds: [-1, 1], cost: 0.005, doc: 'Forward component of vector delivery direction mix.' },
    { kind: 'modulation', name: 'dir-vortex', algebra: 'offset', neutral: 0, bounds: [-1, 1], cost: 0.005, doc: 'Vortex (tangential) component of vector delivery direction mix.' },

    // ---- Spatial scopes (with `refines` inheritance and bounded parameter ranges) ----
    {
      kind: 'scope', name: 'sphere',
      params: {
        radius: { min: 0.05, max: 30, default: 1, log: true, doc: 'Radius in metres.' },
        falloff: { min: 0, max: 4, default: 1, doc: 'Distance falloff exponent (1 - d/R)^p.' },
      },
      doc: 'Full sphere (disc in 2D) around locus position.',
    },
    {
      kind: 'scope', name: 'cone', refines: { parent: 'sphere' },
      params: {
        coneCos: { min: -1, max: 1, default: 0, doc: 'Half-angle cosine around locus forward (-1 = sphere).' },
      },
      doc: 'Directional cone (sector in 2D) cut from sphere.',
    },
    {
      kind: 'scope', name: 'line', refines: { parent: 'sphere' },
      params: {
        width: { min: 0.05, max: 10, default: 0.5, doc: 'Segment thickness in metres.' },
      },
      doc: 'Segment from locus centre along forward, `radius` long and `width` thick.',
    },
    {
      kind: 'scope', name: 'wall', refines: { parent: 'sphere' },
      params: {
        thickness: { min: 0.05, max: 5, default: 0.5, doc: 'Slab thickness in metres.' },
      },
      doc: 'Slab through locus centre across forward direction.',
    },
    {
      kind: 'scope', name: 'shell', refines: { parent: 'sphere' },
      params: {
        width: { min: 0.05, max: 10, default: 1, doc: 'Ring/shell thickness in metres.' },
      },
      doc: 'Hollow sphere (ring in 2D) within width/2 of radius.',
    },
    {
      kind: 'scope', name: 'ballistic',
      params: {
        speed: { min: 0, max: 300, default: 0, doc: 'Initial speed in m/s.' },
        yaw: { min: -Math.PI, max: Math.PI, default: 0, doc: 'Launch yaw about frame normal (rad).' },
        pitch: { min: -Math.PI / 2, max: Math.PI / 2, default: 0, doc: 'Launch pitch toward up (rad).' },
        spread: { min: 0, max: Math.PI, default: 0, doc: 'Multi-instance spread half-angle (rad).' },
        fan: { min: 0, max: 1, default: 0, doc: '3D spread shape: 0 = cone, 1 = level fan.' },
        bodyRadius: { min: 0.02, max: 2, default: 0.1, log: true, doc: 'Probe/collider radius in metres.' },
      },
      doc: 'Spatial launch geometry for `propagate` instances.',
    },
  ],
};
