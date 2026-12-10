/**
 * `ogmr.social` — a 0D non-spatial ROOT lexicon for social / rumour / information networks (`0013`).
 * Demonstrates OGMR operating natively with zero coordinates, zero vectors, and domain-native ranges.
 */
import type { Lexicon } from '../src/format/types.ts';

export const social: Lexicon = {
  format: 'ogmr-lexicon/0.7',
  id: 'ogmr.social',
  version: '0.1.0',
  doc: '0D social & information-flow root lexicon: rumours, trust, fear, reputation, attention, social scopes and propagation traits.',
  ranges: {
    onset: { min: 0, max: 20, default: 0, doc: 'Delay in narrative ticks / hours.' },
    duration: { min: 0, max: 120, default: 0, doc: 'Duration in narrative ticks / hours.' },
    cooldown: { min: 0.25, max: 40, default: 2, log: true, doc: 'Gate observation cadence.' },
    window: { min: 0, max: 30, default: 4, doc: 'Join convergence window.' },
    count: { min: 1, max: 32, default: 1, log: true, doc: 'Parallel rumour/messenger threads.' },
    threshold: { min: 0.01, max: 100, default: 1, log: true, doc: 'Default social observation threshold.' },
  },
  concepts: [
    // ---- Social signals ----
    {
      kind: 'signal', name: 'attention', cost: 0.1,
      senseRange: { min: 0.05, max: 100, default: 5, log: true },
      doc: 'Focus / notice directed at an actor or topic.',
    },
    {
      kind: 'signal', name: 'trust', cost: 0.2, signed: true,
      senseRange: { min: 0.05, max: 100, default: 10, log: true },
      doc: 'Social trust; negative = suspicion / distrust.',
    },
    {
      kind: 'signal', name: 'fear', cost: 0.15, signed: true,
      senseRange: { min: 0.05, max: 100, default: 10, log: true },
      degrade: [{ to: 'attention', weight: 0.6 }],
      doc: 'Anxiety or panic; negative = calm / reassurance.',
    },
    {
      kind: 'signal', name: 'rumor', cost: 0.1,
      senseRange: { min: 0.05, max: 100, default: 5, log: true },
      degrade: [{ to: 'attention', weight: 0.5 }, { to: 'fear', weight: 0.3 }],
      doc: 'Circulating claim / meme intensity.',
    },
    {
      kind: 'signal', name: 'reputation', cost: 0.25, signed: true,
      senseRange: { min: 0.05, max: 100, default: 10, log: true },
      degrade: [{ to: 'trust', weight: 0.7 }],
      doc: 'Public standing; negative = infamy / scandal.',
    },
    {
      kind: 'signal', name: 'influence', cost: 0.3,
      senseRange: { min: 0.05, max: 100, default: 5, log: true },
      degrade: [{ to: 'trust', weight: 0.5 }, { to: 'attention', weight: 0.4 }],
      doc: 'Persuasive authority / political leverage.',
    },

    // ---- Social modulations (reversible rules & propagation traits) ----
    { kind: 'modulation', name: 'silence', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.2, doc: 'Suppresses outgoing rumour spread from affected actors (0 = none, 1 = total blackout).' },
    { kind: 'modulation', name: 'amplify', algebra: 'multiplicative', neutral: 1, bounds: [0.25, 4], cost: 0.15, doc: 'Multiplies signal impact on affected actors.' },
    { kind: 'modulation', name: 'viral', algebra: 'offset', neutral: 0, bounds: [0, 6], cost: 0.08, doc: 'Extra social hops a propagating rumour traverses before dying out.' },
    { kind: 'modulation', name: 'stealth', algebra: 'offset', neutral: 0, bounds: [0, 1], cost: 0.05, doc: 'Chance/degree to bypass watchmen or censorship nodes while propagating.' },
    { kind: 'modulation', name: 'faction-bias', algebra: 'offset', neutral: 0, bounds: [-1, 1], cost: 0.05, doc: 'Preference for staying within same faction (+1) or crossing into rival factions (-1).' },
    { kind: 'modulation', name: 'echo', algebra: 'offset', neutral: 0, bounds: [0, 4], cost: 0.06, doc: 'Allows a rumour to revisit high-centrality hubs up to value times.' },

    // ---- 0D Social scopes ----
    {
      kind: 'scope', name: 'direct',
      doc: 'Acts strictly on the current actor at the locus.',
    },
    {
      kind: 'scope', name: 'hops', refines: { parent: 'direct' },
      params: {
        depth: { min: 0, max: 4, default: 1, doc: 'Graph hop distance from the locus actor.' },
        decay: { min: 0.1, max: 1, default: 0.6, doc: 'Per-hop weight attenuation factor.' },
      },
      doc: 'Actors within `depth` edges in the social graph.',
    },
    {
      kind: 'scope', name: 'faction', refines: { parent: 'direct' },
      params: {
        affinity: { min: 0, max: 1, default: 0.5, doc: 'Minimum faction alignment required.' },
      },
      doc: 'All actors sharing the locus actor’s faction.',
    },
    {
      kind: 'scope', name: 'broadcast', refines: { parent: 'direct' },
      doc: 'Entire social network.',
    },
    {
      kind: 'scope', name: 'rumor-spread',
      params: {
        hopDelay: { min: 0.1, max: 5, default: 0.5, log: true, doc: 'Time per social edge hop.' },
        maxHops: { min: 1, max: 12, default: 4, doc: 'Base hop limit before the thread stops.' },
        minTrust: { min: 0, max: 1, default: 0.2, doc: 'Minimum edge trust weight required to cross.' },
      },
      doc: 'Propagation parameters for a rumour/messenger thread traversing social edges.',
    },
  ],
};
