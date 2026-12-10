// Deliverable 1: the format (`ogmr/0.8` — 3-kind lexicons, bounded Flow DAG Spells, unbounded
// defs/instances Magics, canonicaliser, spell codecs, projection, composition).
export * from './format/types.ts';
export * from './format/spec.ts';
export { LexiconRegistry, LexiconError, validateLexicon, validateBridge, normalizeLexicon, qualify, type ResolvedConcept } from './format/lexicon.ts';
export {
  resolveDelivery, resolveSensing, resolveScope, adaptScope,
  type Route, type RouteStep, type Resolution, type SenseRoute, type SenseTerm, type ScopeResolution,
} from './format/resolve.ts';
export { projectMagic, projectSpell, validateMagic, portsOf, defLexicon, usedLexicons, type LexiconView } from './format/magic.ts';
export { isMacroCall, MAX_PARAMS, type MacroInfo } from './format/macro.ts';
export { canonicalizeMagic, canonicalizeSpell, magicHash, spellHash } from './format/canonical.ts';
export { pin, single, superpose, attach, wire, instantiateDef } from './format/compose.ts';
export * as build from './format/build.ts';
export { ConceptSpace, type Field, type Pick } from './format/codec/descriptor.ts';
export { TensorCodec, type DecodeOptions } from './format/codec/tensor.ts';
export { TokenCodec, TOK, VOCAB_SIZE } from './format/codec/tokens.ts';
export { lerp, slerp, crossover, mutate, sample } from './format/codec/fusion.ts';
export { canonicalJson, contentHash } from './util/hash.ts';
export { Rng } from './util/prng.ts';

// Deliverable 2: the dimension-agnostic Performer and its Adapter<L> port.
export { Performer, modifierValue, type MagicRun, type PerformerEvent, type PerformerOptions, type RunStats, type RunView } from './performer/performer.ts';
export type * from './performer/port.ts';
export { BindingPlan, type PlanEntry } from './performer/binding.ts';
export { Ledger, type DeliveryRecord } from './performer/ledger.ts';
export { checkAdapter, type ConformanceProbe } from './performer/conformance.ts';
