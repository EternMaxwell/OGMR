/**
 * `ogmr.occult` — a 0D sympathetic-ritual / causality graph ROOT lexicon (`0013`), plus cross-family
 * bridges connecting `ogmr.occult` with `ogmr.social` and `ogmr.physical` so one mixed Magic can
 * span physical physics, occult covenants, and social panic without a single spatial assumption in core.
 */
import type { Bridge, Lexicon } from '../src/format/types.ts';

export const occult: Lexicon = {
  format: 'ogmr-lexicon/0.7',
  id: 'ogmr.occult',
  version: '0.1.0',
  doc: '0D occult / sympathetic-causality root lexicon: spirit, corruption, resonance, omen, ritual seals and sympathetic links.',
  ranges: {
    onset: { min: 0, max: 15, default: 0, doc: 'seconds before a ritual node activates' },
    duration: { min: 0, max: 90, default: 0, doc: 'seconds; 0 = instant invocation' },
    cooldown: { min: 0.2, max: 30, default: 1.5, log: true, doc: 'seconds between occult gate firings' },
    window: { min: 0, max: 20, default: 3, doc: 'seconds for join:all ritual convergence' },
    count: { min: 1, max: 16, default: 1, log: true, doc: 'propagated ritual threads' },
    threshold: { min: 0.05, max: 500, default: 5, log: true, doc: 'fallback sensing threshold' },
  },
  concepts: [
    // ---- Occult signals ----
    {
      kind: 'signal', name: 'spirit', cost: 0.05,
      senseRange: { min: 0.1, max: 500, default: 10, log: true },
      doc: 'Pure spiritual / symbolic potency.',
    },
    {
      kind: 'signal', name: 'corruption', cost: 0.08, signed: true,
      senseRange: { min: 0.1, max: 200, default: 10, log: true },
      degrade: [{ to: 'spirit', weight: 0.4 }],
      doc: 'Ritual taint / madness; negative = purification.',
    },
    {
      kind: 'signal', name: 'resonance', cost: 0.05,
      senseRange: { min: 0.1, max: 200, default: 5, log: true },
      degrade: [{ to: 'spirit', weight: 0.7 }],
      doc: 'Sympathetic coupling charge between linked entities or relics.',
    },
    {
      kind: 'signal', name: 'omen', cost: 0.1,
      senseRange: { min: 0.1, max: 100, default: 3, log: true },
      degrade: [{ to: 'resonance', weight: 0.6 }],
      doc: 'Portent / prophetic sign registered across a covenant.',
    },
    {
      kind: 'signal', name: 'vitality', cost: 0.06, signed: true,
      senseRange: { min: 0.1, max: 500, default: 20, log: true },
      doc: 'Life force / ritual anchor integrity; negative = drain.',
    },

    // ---- Occult modulations ----
    { kind: 'modulation', name: 'ward-seal', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.15, doc: 'Blocks incoming corruption and hostile sympathetic threads.' },
    { kind: 'modulation', name: 'conceal', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.1, doc: 'Veils entities or propagating curses from divination and wards.' },
    { kind: 'modulation', name: 'sympathy', algebra: 'multiplicative', neutral: 1, bounds: [0.2, 4], cost: 0.12, doc: 'Amplifies sympathetic link transmission across bloodline/relic ties.' },
    { kind: 'modulation', name: 'fate-tether', algebra: 'offset', neutral: 0, bounds: [0, 8], cost: 0.06, doc: 'Extra sympathetic hops a ritual curse follows along lineage/covenant edges.' },
    { kind: 'modulation', name: 'hex-drift', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.04, doc: 'Chaotic branching onto random resonant relics (world-seeded).' },

    // ---- 0D Occult scopes ----
    {
      kind: 'scope', name: 'true-name',
      doc: 'Targets the exact entity/relic bound at the locus.',
    },
    {
      kind: 'scope', name: 'bloodline', refines: { parent: 'true-name' },
      params: {
        generations: { min: 0, max: 4, default: 1, doc: 'Lineage/sympathetic link steps.' },
      },
      doc: 'Entities sharing bloodline or relic sympathy within `generations`.',
    },
    {
      kind: 'scope', name: 'covenant', refines: { parent: 'true-name' },
      params: {
        circle: { min: 0, max: 3, default: 1, doc: 'Inner/outer covenant ring inclusion.' },
      },
      doc: 'Members bound to the same covenant or ritual circle.',
    },
    {
      kind: 'scope', name: 'ritual-thread',
      params: {
        stepDelay: { min: 0.1, max: 5, default: 0.4, log: true, doc: 'Time per sympathetic link traversal.' },
        maxSteps: { min: 1, max: 10, default: 4, doc: 'Base sympathetic link hops.' },
        resonanceMin: { min: 0, max: 1, default: 0.15, doc: 'Minimum link sympathy required.' },
      },
      doc: 'Propagation parameters for a curse/omen travelling sympathetic links.',
    },
  ],
};

/** Bridge: `ogmr.occult` -> `ogmr.social` (occult omens and corruption manifest as rumours and panic in society). */
export const occultToSocial: Bridge = {
  format: 'ogmr-bridge/0.1',
  id: 'ogmr.occult-to-social',
  from: 'ogmr.occult',
  to: 'ogmr.social',
  map: [
    { from: 'spirit', to: [{ to: 'attention', weight: 0.6 }, { to: 'influence', weight: 0.3 }] },
    { from: 'corruption', to: [{ to: 'fear', weight: 0.7 }, { to: 'trust', weight: 0.2, sign: -1 }] },
    { from: 'omen', to: [{ to: 'rumor', weight: 0.8 }] },
    { from: 'resonance', to: [{ to: 'influence', weight: 0.7 }] },
    { from: 'vitality', to: [{ to: 'reputation', weight: 0.6 }] },
    { from: 'ward-seal', to: [{ to: 'silence', weight: 0.8 }] },
    { from: 'conceal', to: [{ to: 'stealth', weight: 0.9 }] },
    { from: 'sympathy', to: [{ to: 'amplify', weight: 0.8 }] },
    { from: 'fate-tether', to: [{ to: 'viral', weight: 0.8 }] },
    { from: 'true-name', to: [{ to: 'direct', weight: 1 }] },
    { from: 'bloodline', to: [{ to: 'hops', weight: 0.9 }] },
    { from: 'covenant', to: [{ to: 'faction', weight: 0.9 }] },
    { from: 'ritual-thread', to: [{ to: 'rumor-spread', weight: 0.9 }] },
  ],
};

/** Bridge: `ogmr.social` -> `ogmr.occult` (collective belief, panic and rumours feed occult spirit/corruption/omens). */
export const socialToOccult: Bridge = {
  format: 'ogmr-bridge/0.1',
  id: 'ogmr.social-to-occult',
  from: 'ogmr.social',
  to: 'ogmr.occult',
  map: [
    { from: 'attention', to: [{ to: 'spirit', weight: 0.7 }] },
    { from: 'fear', to: [{ to: 'corruption', weight: 0.75 }] },
    { from: 'rumor', to: [{ to: 'omen', weight: 0.8 }] },
    { from: 'influence', to: [{ to: 'resonance', weight: 0.75 }] },
    { from: 'trust', to: [{ to: 'vitality', weight: 0.6 }] },
    { from: 'reputation', to: [{ to: 'vitality', weight: 0.6 }] },
    { from: 'silence', to: [{ to: 'ward-seal', weight: 0.8 }] },
    { from: 'stealth', to: [{ to: 'conceal', weight: 0.9 }] },
    { from: 'amplify', to: [{ to: 'sympathy', weight: 0.8 }] },
    { from: 'viral', to: [{ to: 'fate-tether', weight: 0.8 }] },
    { from: 'direct', to: [{ to: 'true-name', weight: 1 }] },
    { from: 'hops', to: [{ to: 'bloodline', weight: 0.9 }] },
    { from: 'faction', to: [{ to: 'covenant', weight: 0.9 }] },
    { from: 'broadcast', to: [{ to: 'covenant', weight: 0.8 }] },
    { from: 'rumor-spread', to: [{ to: 'ritual-thread', weight: 0.9 }] },
  ],
};

/** Bridge: `ogmr.occult` -> `ogmr.physical` (occult spells degrade into physical heat, radiance, cohesion). */
export const occultToPhysical: Bridge = {
  format: 'ogmr-bridge/0.1',
  id: 'ogmr.occult-to-physical',
  from: 'ogmr.occult',
  to: 'ogmr.physical',
  map: [
    { from: 'spirit', to: [{ to: 'radiance', weight: 0.8 }] },
    { from: 'corruption', to: [{ to: 'cohesion', weight: 0.6, sign: -1 }, { to: 'heat', weight: 0.2, sign: -1 }] },
    { from: 'resonance', to: [{ to: 'heat', weight: 0.7 }] },
    { from: 'omen', to: [{ to: 'radiance', weight: 0.6 }] },
    { from: 'vitality', to: [{ to: 'cohesion', weight: 0.85 }] },
    { from: 'ward-seal', to: [{ to: 'drag', weight: 0.8 }] },
    { from: 'true-name', to: [{ to: 'sphere', weight: 1 }] },
    { from: 'bloodline', to: [{ to: 'sphere', weight: 0.9 }] },
    { from: 'covenant', to: [{ to: 'sphere', weight: 0.9 }] },
    { from: 'ritual-thread', to: [{ to: 'ballistic', weight: 0.8 }] },
  ],
};

/** Bridge: `ogmr.physical` -> `ogmr.occult` (physical energies resonate in occult worlds). */
export const physicalToOccult: Bridge = {
  format: 'ogmr-bridge/0.1',
  id: 'ogmr.physical-to-occult',
  from: 'ogmr.physical',
  to: 'ogmr.occult',
  map: [
    { from: 'heat', to: [{ to: 'resonance', weight: 0.75 }] },
    { from: 'radiance', to: [{ to: 'spirit', weight: 0.85 }] },
    { from: 'cohesion', to: [{ to: 'vitality', weight: 0.8 }] },
    { from: 'kinetic', to: [{ to: 'omen', weight: 0.5 }] },
    { from: 'drag', to: [{ to: 'ward-seal', weight: 0.7 }] },
    { from: 'sphere', to: [{ to: 'bloodline', weight: 0.9 }] },
    { from: 'cone', to: [{ to: 'covenant', weight: 0.9 }] },
    { from: 'ballistic', to: [{ to: 'ritual-thread', weight: 0.85 }] },
  ],
};
