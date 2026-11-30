// Deliverable 1: the format (lexicon rules, bounded spells and the unbounded magic graph, canonicaliser,
// spell codecs, projection, composition).
export * from './format/types.ts';
export * from './format/spec.ts';
export { LexiconRegistry, LexiconError, validateLexicon, validateBridge, qualify } from './format/lexicon.ts';
export { resolveDelivery, resolveSensing, type Route, type Resolution, type ResolveOptions, type SenseRoute, type SenseTerm } from './format/resolve.ts';
export { projectMagic, projectSpell, validateMagic, softCap, mergeLinks } from './format/magic.ts';
export { isMacroCall, isBinding, MAX_PARAMS, type MacroInfo } from './format/macro.ts';
export { canonicalizeMagic, canonicalizeSpell, magicHash, portCount } from './format/canonical.ts';
export { single, superpose, attach, wire } from './format/compose.ts';
export * as build from './format/build.ts';
export { ConceptSpace } from './format/codec/descriptor.ts';
export { TensorCodec, type DecodeOptions } from './format/codec/tensor.ts';
export { TokenCodec, TOK, VOCAB_SIZE } from './format/codec/tokens.ts';
export { lerp, slerp, crossover, mutate, sample } from './format/codec/fusion.ts';

// Deliverable 2: the target-independent Performer and its Adapter port.
export { Performer, modifierValue, type MagicRun, type PerformerEvent, type PerformerOptions, type RunStats } from './performer/performer.ts';
export type * from './performer/port.ts';
export { BindingPlan } from './performer/binding.ts';
export { Ledger } from './performer/ledger.ts';
export * as kit from './performer/kit.ts';
export { checkAdapter, type ConformanceProbe } from './performer/conformance.ts';
