/**
 * `demo.wand`: complete game lexicon for a Noita-style deck-wand spell system (`ogmr-lexicon/0.7` / 0013).
 *
 * Extends `ogmr.physical` WITHOUT changing a single field of the core OGMR format (`src/format/`).
 * Every declared signal refines or degrades cleanly into `ogmr.physical`, so every world in the
 * repository can execute all 380+ Noita spells natively or via declared degradation.
 */
import type { Lexicon } from '../../src/format/types.ts';

export const wandLexicon: Lexicon = {
  format: 'ogmr-lexicon/0.7',
  id: 'demo.wand',
  version: '0.4.0',
  extends: ['ogmr.physical'],
  doc: 'Complete Noita-style deck-wand lexicon: elemental signals, alchemical materials, curses, utility signals, and flight-path modulations.',
  concepts: [
    // ---- Elemental & Energy Signals ----
    {
      kind: 'signal', name: 'electricity', cost: 2e-3,
      senseRange: { min: 1e-1, max: 1e6, default: 50, log: true },
      meta: { unit: 'J', support: 'any' },
      doc: 'Electrical energy. Worlds without it get heat and kinetic shock.',
      degrade: [{ to: 'ogmr.physical:heat', weight: 0.6 }, { to: 'ogmr.physical:kinetic', weight: 0.3 }],
    },
    {
      kind: 'signal', name: 'freeze', cost: 1e-3, signed: true,
      senseRange: { min: 1e-1, max: 1e6, default: 50, log: true },
      meta: { unit: 'J', support: 'any' },
      doc: 'Cryogenic freezing energy; refines physical heat with flipped sign.',
      refines: { parent: 'ogmr.physical:heat', sign: -1 },
    },
    {
      kind: 'signal', name: 'poison', cost: 0.1, signed: true,
      senseRange: { min: 0.1, max: 100, default: 10, log: true },
      meta: { support: 'entity', decay: 0.1 },
      doc: 'Toxin on a creature. Worlds without it get structural damage.',
      degrade: [{ to: 'ogmr.physical:cohesion', weight: 0.5, sign: -1 }],
    },
    {
      kind: 'signal', name: 'toxic', cost: 0.06,
      senseRange: { min: 0.1, max: 1e4, default: 5, log: true },
      meta: { measure: 'mass', phase: 'liquid' },
      doc: 'Toxic sludge liquid; degrades to liquid and structural damage.',
      degrade: [{ to: 'ogmr.physical:liquid', weight: 0.55 }, { to: 'ogmr.physical:cohesion', weight: 0.35, sign: -1 }],
    },
    {
      kind: 'signal', name: 'healing', cost: 0.05,
      senseRange: { min: 0.1, max: 1000, default: 20, log: true },
      meta: { support: 'entity' },
      doc: 'Restored health. Worlds without it get repair.',
      degrade: [{ to: 'ogmr.physical:cohesion', weight: 0.8 }],
    },
    {
      kind: 'signal', name: 'curse', cost: 0.08, signed: true,
      senseRange: { min: 0.1, max: 100, default: 10, log: true },
      meta: { support: 'entity' },
      doc: 'Weakening or venomous hex; degrades to cohesion damage.',
      degrade: [{ to: 'ogmr.physical:cohesion', weight: 0.65, sign: -1 }],
    },
    {
      kind: 'signal', name: 'charm', cost: 0.15,
      senseRange: { min: 0.1, max: 100, default: 10, log: true },
      meta: { support: 'entity' },
      doc: 'Pheromone/berzerk/charm status on creatures; degrades to gentle radiance.',
      degrade: [{ to: 'ogmr.physical:radiance', weight: 0.4 }],
    },
    {
      kind: 'signal', name: 'polymorph', cost: 0.25,
      senseRange: { min: 0.1, max: 100, default: 10, log: true },
      meta: { support: 'entity' },
      doc: 'Transmogrification / unstable metamorphosis signal; degrades to radiance.',
      degrade: [{ to: 'ogmr.physical:radiance', weight: 0.5 }],
    },
    {
      kind: 'signal', name: 'teleport', cost: 0.2,
      senseRange: { min: 0.1, max: 100, default: 10, log: true },
      meta: { support: 'entity' },
      doc: 'Spatial displacement (Teleport Bolt, Swapper, Return, Homebringer); degrades to kinetic impulse.',
      degrade: [{ to: 'ogmr.physical:kinetic', weight: 0.6 }],
    },
    {
      kind: 'signal', name: 'shield', cost: 0.08,
      senseRange: { min: 0.1, max: 1000, default: 20, log: true },
      meta: { support: 'any' },
      doc: 'Defensive ward/deflection barrier; degrades to positive cohesion & kinetic push.',
      degrade: [{ to: 'ogmr.physical:cohesion', weight: 0.5 }, { to: 'ogmr.physical:kinetic', weight: 0.4 }],
    },
    {
      kind: 'signal', name: 'vision', cost: 0.05,
      senseRange: { min: 0.1, max: 1000, default: 20, log: true },
      meta: { support: 'field' },
      doc: 'All-Seeing revelation light; refines physical radiance.',
      refines: { parent: 'ogmr.physical:radiance' },
    },
    {
      kind: 'signal', name: 'transmute', cost: 0.12,
      senseRange: { min: 0.1, max: 1000, default: 20, log: true },
      meta: { support: 'field' },
      doc: 'Alchemical material conversion (Touch of X, Blood to Acid, Ground to Sand); degrades to granular + radiance.',
      degrade: [{ to: 'ogmr.physical:granular', weight: 0.5 }, { to: 'ogmr.physical:radiance', weight: 0.3 }],
    },
    {
      kind: 'signal', name: 'convert-spell', cost: 0.2,
      senseRange: { min: 0.1, max: 1000, default: 20, log: true },
      meta: { support: 'field' },
      doc: 'Projectile-field conversion (Spells to X, Explosive Detonator); degrades to kinetic + radiance.',
      degrade: [{ to: 'ogmr.physical:kinetic', weight: 0.5 }, { to: 'ogmr.physical:radiance', weight: 0.3 }],
    },

    // ---- Alchemical Materials (Liquid / Powder / Solid / Gas) ----
    {
      kind: 'signal', name: 'oil', cost: 0.03,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'liquid' },
      doc: 'Flammable oil.',
      refines: { parent: 'ogmr.physical:liquid' },
    },
    {
      kind: 'signal', name: 'blood', cost: 0.03,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'liquid' },
      doc: 'Blood liquid.',
      refines: { parent: 'ogmr.physical:liquid' },
    },
    {
      kind: 'signal', name: 'alcohol', cost: 0.03,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'liquid' },
      doc: 'Whiskey / spirits liquid; refines liquid.',
      refines: { parent: 'ogmr.physical:liquid' },
    },
    {
      kind: 'signal', name: 'acid', cost: 0.04,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'liquid' },
      doc: 'Corrosive acid; degrades to liquid and structural damage.',
      degrade: [{ to: 'ogmr.physical:liquid', weight: 0.5 }, { to: 'ogmr.physical:cohesion', weight: 0.4, sign: -1 }],
    },
    {
      kind: 'signal', name: 'slime', cost: 0.04,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'liquid' },
      doc: 'Viscous slime; degrades to liquid and cohesion.',
      degrade: [{ to: 'ogmr.physical:liquid', weight: 0.7 }, { to: 'ogmr.physical:cohesion', weight: 0.2 }],
    },
    {
      kind: 'signal', name: 'glue', cost: 0.05,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'liquid' },
      doc: 'Sticky binding glue; degrades to solid cohesion.',
      degrade: [{ to: 'ogmr.physical:cohesion', weight: 0.7 }],
    },
    {
      kind: 'signal', name: 'lava', cost: 0.05,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'liquid' },
      doc: 'Molten lava; degrades into intense heat and magma matter.',
      degrade: [{ to: 'ogmr.physical:heat', weight: 0.65 }, { to: 'ogmr.physical:granular', weight: 0.25 }],
    },
    {
      kind: 'signal', name: 'gunpowder', cost: 0.04,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'granular' },
      doc: 'Explosive powder; degrades into granular matter and heat.',
      degrade: [{ to: 'ogmr.physical:granular', weight: 0.65 }, { to: 'ogmr.physical:heat', weight: 0.3 }],
    },
    {
      kind: 'signal', name: 'cement', cost: 0.05,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'solid' },
      doc: 'Hardening cement; refines solid.',
      refines: { parent: 'ogmr.physical:solid' },
    },
    {
      kind: 'signal', name: 'gold', cost: 0.08,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'granular' },
      doc: 'Gold dust; refines granular.',
      refines: { parent: 'ogmr.physical:granular' },
    },
    {
      kind: 'signal', name: 'smoke', cost: 0.02,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'gas' },
      doc: 'Smoke / flammable gas cloud; degrades to gentle heat.',
      degrade: [{ to: 'ogmr.physical:heat', weight: 0.35 }],
    },
    {
      kind: 'signal', name: 'swamp', cost: 0.04,
      senseRange: { min: 0.1, max: 1e4, default: 1, log: true },
      meta: { measure: 'mass', phase: 'liquid' },
      doc: 'Peat & swamp slurry; degrades to liquid + granular.',
      degrade: [{ to: 'ogmr.physical:liquid', weight: 0.55 }, { to: 'ogmr.physical:granular', weight: 0.45 }],
    },

    // ---- Flight-Path & Carrier Behaviour Modulations ----
    { kind: 'modulation', name: 'wave', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.01, doc: 'Slithering Path: sideways sine wave in flight.' },
    { kind: 'modulation', name: 'orbit', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.01, doc: 'Orbiting Arc: carrier circles its launch point.' },
    { kind: 'modulation', name: 'true-orbit', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.015, doc: 'True Orbit / Magic Guard: carrier orbits the moving caster.' },
    { kind: 'modulation', name: 'ping-pong', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.01, doc: 'Ping-Pong Path: oscillates forward and back along aim line.' },
    { kind: 'modulation', name: 'spiral', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.01, doc: 'Spiral Arc: spirals outward along trajectory.' },
    { kind: 'modulation', name: 'phase', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.015, doc: 'Phasing Arc: teleports in discrete forward leaps.' },
    { kind: 'modulation', name: 'float-arc', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.01, doc: 'Floating Arc: hovers at fixed height above terrain.' },
    { kind: 'modulation', name: 'arc-link', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.02, doc: 'Projectile Arc (Fire/Electric/Poison/Gunpowder Arc): links sibling projectiles.' },
    { kind: 'modulation', name: 'recoil', algebra: 'offset', neutral: 0, bounds: [-1, 1], cost: 0.01, doc: 'Recoil / Recoil Damper modulation.' },
    { kind: 'modulation', name: 'motion-trigger', algebra: 'offset', neutral: 0, bounds: [-1, 1], cost: 0.015, doc: 'Triggers payload on velocity direction/stall (Downwards/Octagonal Bolt Bundle).' },
  ],
};
