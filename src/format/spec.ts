/**
 * OGMR spec constants (0013 / ogmr/0.8 — dimension-agnostic information-flow core).
 * Changing anything here is a spec-version change: graph bounds, default ranges and gates are
 * shared by the Performer, the canonicaliser and every codec.
 */
import { clamp, finiteOr } from '../util/math.ts';

export const FORMAT = 'ogmr/0.8' as const;
export const LEXICON_FORMAT = 'ogmr-lexicon/0.7' as const;
export const BRIDGE_FORMAT = 'ogmr-bridge/0.1' as const;
/** Codec layouts. A tensor or token stream is meaningful only with its codec version and root lexicon (id + hash). */
export const TENSOR_FORMAT = 'ogmr-tensor/0.8' as const;
export const TOKEN_FORMAT = 'ogmr-tokens/0.7' as const;

/**
 * Bounded single-stage atomic Spell size (Route 2 / 0014):
 * - At most SPELL_DRIVERS (1) control driver (`propagate` or `gate`).
 * - At most SPELL_LEAVES (4) leaf actions/outputs (`emit`, `modulate`, or `port`), keeping per-leaf
 *   `onset` staggering and same-driver multi-event branching (`start` / `contact` / `end` / `expire`).
 * - Zero control-to-control chaining inside a Spell: every multi-stage flow lives exclusively in the
 *   unbounded `Magic` DAG via `port -> instance` links.
 */
export const SPELL_DRIVERS = 1;
export const SPELL_LEAVES = 4;
export const SPELL_NODES = SPELL_DRIVERS + SPELL_LEAVES;
/** Signal / modulation channels per emit or modulate node. */
export const CHANNELS = 3;
/** Modulation aspect / behaviour slots per node (flight/propagation modifiers or emit/gate aspects). */
export const ASPECTS = 6;
/** Maximum total parameters a scope concept may declare (including inherited parent parameters). */
export const SCOPE_PARAMS = 6;

/** Probability margin (top1 - top2) at which a discrete choice carries full flux. */
export const GATE_MARGIN = 0.5;
/** Absent edge logit in TensorCodec: avoids PCA/MLP variance spikes while keeping round-trip drift < 1e-5. */
export const EDGE_NEG = -15;
/**
 * Soft concept decoding reads a descriptor as a non-negative mixture of concepts: MIX_RIDGE makes the
 * fit strictly convex (one continuous answer), a relative residual between MIX_FADE[0] and MIX_FADE[1]
 * fades what no mixture explains, and weights fade out below MIX_THRESHOLD.
 */
export const MIX_RIDGE = 1e-4;
export const MIX_FADE = [0.05, 0.25] as const;
export const MIX_THRESHOLD = 0.05;
/** Temperature of the identity term when identity splits a meaning among candidates. */
export const CONCEPT_TEMPERATURE = 0.04;
/** Width (squared distance) of the meaning kernel inside soft concept decoding. */
export const CONCEPT_KERNEL = 2e-4;
/** Concept matching across lexicons in discrete codecs. */
export const ANCHOR_TOKENS = 3;
export const ACCEPT_D2 = 0.25;

/** Fraction of a propagate node's flux spent on launch overhead (dissipated). */
export const PROPAGATE_OVERHEAD = 0.02;
/** Activation quantum, relative to the cast budget. */
export const QUANTUM = 1e-6;
/** Shares / weights below this are pruned by the canonicaliser. */
export const PRUNE_EPS = 1e-6;
/** Emissions shorter than this are delivered instantly. */
export const INSTANT = 1e-3;

/**
 * Soft `all` joins (owned exclusively by Magic instances). Pooled flux is kept in full while the
 * join is younger than `window`, then fades smoothly to zero over JOIN_FADE x max(window, JOIN_FADE_MIN).
 */
export const JOIN_FADE = 2;
export const JOIN_FADE_MIN = 0.25;
export function joinFactor(age: number, window: number): number {
  const fade = JOIN_FADE * Math.max(window, JOIN_FADE_MIN);
  const t = clamp((age - window) / fade, 0, 1);
  return 1 - t * t * (3 - 2 * t);
}
export const joinLifetime = (window: number): number => window + JOIN_FADE * Math.max(window, JOIN_FADE_MIN);

/**
 * Soft sense gates. Fire strength ramps from 0 at the threshold to 1 at threshold x (1 + SENSE_BAND)
 * (polarity +1), or from 0 at the threshold to 1 at threshold / (1 + SENSE_BAND) (polarity -1).
 */
export const SENSE_BAND = 0.25;
export function senseStrength(value: number, threshold: number, polarity: 1 | -1): number {
  const v = finiteOr(value, 0);
  const th = Math.max(Math.abs(threshold), 1e-12);
  const t = polarity > 0 ? (v - threshold) / (th * SENSE_BAND) : (threshold - v) / (th - th / (1 + SENSE_BAND));
  const u = clamp(t, 0, 1);
  return u * u * (3 - 2 * u);
}

/** Pure information-flow node roles inside a Spell. */
export const ROLES = ['null', 'emit', 'modulate', 'propagate', 'gate', 'port'] as const;
export type Role = (typeof ROLES)[number];
export const ACTIVE_ROLES = ['emit', 'modulate', 'propagate', 'gate', 'port'] as const;
export type ActiveRole = (typeof ACTIVE_ROLES)[number];
export const DRIVER_ROLES = ['propagate', 'gate'] as const;
export type DriverRole = (typeof DRIVER_ROLES)[number];
export const LEAF_ROLES = ['emit', 'modulate', 'port'] as const;
export type LeafRole = (typeof LEAF_ROLES)[number];
export const isDriverRole = (role: unknown): role is DriverRole => role === 'propagate' || role === 'gate';
export const isLeafRole = (role: unknown): role is LeafRole => role === 'emit' || role === 'modulate' || role === 'port';
export const TRIGGERS = ['periodic', 'sense'] as const;
export const JOINS = ['each', 'all'] as const;
/**
 * Outgoing event channels of a node edge inside a Spell:
 * - On `propagate`: 'start' (live locus while active), 'end' (however it ends), 'contact' (each reported contact), 'expire' (timeout only).
 * - On `gate`: 'start' (each fire).
 */
export const EVENTS = ['start', 'end', 'contact', 'expire'] as const;
export type FlowEvent = (typeof EVENTS)[number];

/** Bounded parameter range. Lexicons may override the domain-scale ranges in LEXICON_RANGE_KEYS. */
export interface Range {
  readonly min: number;
  readonly max: number;
  readonly default: number;
  readonly log?: boolean;
  readonly doc?: string;
}
const R = (min: number, max: number, def: number, log = false): Range => (log ? { min, max, default: def, log: true } : { min, max, default: def });

/** Grammar-level dimensionless ratios (fixed across all lexicons). */
export const RATIO_RANGES = {
  perContact: R(0.01, 1, 1, true),
  perFire: R(0.01, 1, 1, true),
  strength: R(-1, 1, 0),
} as const satisfies Record<string, Range>;

/** Domain-scale parameter ranges that lexicons may declare and override via `Lexicon.ranges`. */
export const LEXICON_RANGE_KEYS = ['onset', 'duration', 'cooldown', 'window', 'count', 'threshold'] as const;
export type LexiconRangeKey = (typeof LEXICON_RANGE_KEYS)[number];

export const DEFAULT_RANGES: Record<LexiconRangeKey, Range> = {
  onset: R(0, 10, 0),
  duration: R(0, 60, 0),
  cooldown: R(0.05, 30, 1, true),
  window: R(0, 10, 1),
  count: R(1, 64, 1, true),
  threshold: R(1e-2, 1e6, 1, true),
};

export const RANGES = { ...DEFAULT_RANGES, ...RATIO_RANGES } as const;
export type ParamName = keyof typeof RANGES;

/** Clamp a value into a Range (non-finite -> range.default). */
export function clampRange(r: Range, v: unknown): number {
  return clamp(finiteOr(v, r.default), r.min, r.max);
}

/** Map a value inside a Range to [0, 1] (log-scaled when r.log is true). */
export function rangeToUnit(r: Range, v: number): number {
  const x = clamp(finiteOr(v, r.default), r.min, r.max);
  if (r.max <= r.min) return 0;
  if (r.log) return (Math.log(x) - Math.log(r.min)) / (Math.log(r.max) - Math.log(r.min));
  return (x - r.min) / (r.max - r.min);
}

/** Map a unit value in [0, 1] back to a Range. */
export function rangeFromUnit(r: Range, u: number): number {
  const t = clamp(finiteOr(u, 0), 0, 1);
  if (r.log) return Math.exp(Math.log(r.min) + t * (Math.log(r.max) - Math.log(r.min)));
  return r.min + t * (r.max - r.min);
}

export function clampParam(name: ParamName, v: unknown, override?: Range): number {
  return clampRange(override ?? RANGES[name], v);
}
export function toUnit(name: ParamName, v: number, override?: Range): number {
  return rangeToUnit(override ?? RANGES[name], v);
}
export function fromUnit(name: ParamName, u: number, override?: Range): number {
  return rangeFromUnit(override ?? RANGES[name], u);
}

/** Spec defaults for Performer safety limits. Hosts may tighten, never loosen past spec defaults. */
export interface SafetyLimits {
  maxBudget: number;
  maxCarriers: number;
  maxActivationsPerTick: number;
  maxDeliveriesPerTick: number;
  maxProcesses: number;
  maxDuration: number;
}
export const DEFAULT_LIMITS: SafetyLimits = {
  maxBudget: 1e7,
  maxCarriers: 256,
  maxActivationsPerTick: 2048,
  maxDeliveriesPerTick: 4096,
  maxProcesses: 1024,
  maxDuration: 120,
};
