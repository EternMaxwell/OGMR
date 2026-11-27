// Deliverable 1: the format (lexicon rules, spell/magic structures, canonicaliser, codecs, projection).
export * from './format/types.ts';
export * from './format/spec.ts';
export { LexiconRegistry, LexiconError, validateLexicon, validateBridge, qualify } from './format/lexicon.ts';
export { resolveDelivery, resolveSensing, type Route, type Resolution, type ResolveOptions } from './format/resolve.ts';
export { projectMagic, validateMagic, softCap } from './format/magic.ts';
export { isMacroCall, isBinding, MAX_PARAMS, type MacroInfo } from './format/macro.ts';
export { canonicalizeMagic, magicHash } from './format/canonical.ts';
export * as build from './format/build.ts';
export { ConceptSpace } from './format/codec/descriptor.ts';
export { TensorCodec, type DecodeOptions } from './format/codec/tensor.ts';
export { encodeTokens, decodeTokens, TOK, VOCAB_SIZE } from './format/codec/tokens.ts';
export { lerp, slerp, crossover, mutate, sample, superpose } from './format/codec/fusion.ts';

// Deliverable 2: the target-independent Performer and its Adapter port.
export { Performer, modifierValue, type MagicRun, type PerformerEvent, type PerformerOptions, type RunStats } from './performer/performer.ts';
export type * from './performer/port.ts';
export { BindingPlan } from './performer/binding.ts';
export { Ledger } from './performer/ledger.ts';
export * as kit from './performer/kit.ts';
export { checkAdapter, type ConformanceProbe } from './performer/conformance.ts';
