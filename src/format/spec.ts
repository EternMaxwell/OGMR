/**
 * OGMR spec constants. Changing anything here is a spec-version change: tree shapes, ranges and
 * gates are shared by the Performer, the canonicaliser and every codec.
 */
import { clamp, finiteOr } from '../util/math.ts';

export const FORMAT = 'ogmr/0.7' as const;
export const LEXICON_FORMAT = 'ogmr-lexicon/0.6' as const;
export const BRIDGE_FORMAT = 'ogmr-bridge/0.1' as const;
/** Codec layouts. A tensor or token stream is meaningful only with its codec version and root lexicon (id + hash). */
export const TENSOR_FORMAT = 'ogmr-tensor/0.7' as const;
export const TOKEN_FORMAT = 'ogmr-tokens/0.6' as const;

/**
 * Spell tree shape: complete BRANCHING-ary tree with SPELL_DEPTH levels. These bounds are the SPELL's:
 * a spell is the unit codecs generate. A magic composes spells into a graph with no limits of its own.
 */
export const SPELL_DEPTH = 3;
export const BRANCHING = 4;
export const SLOTS = (BRANCHING ** SPELL_DEPTH - 1) / (BRANCHING - 1); // 21
/** Concept channels per emit/modify node. */
export const CHANNELS = 3;
/**
 * Carrier modifiers per carrier node. Motion is physics a carrier asks of the world through modifier
 * concepts (gravity, thrust, bounce, pierce, homing, ...), so a carrier has more of them than a
 * node has channels.
 */
export const CARRIER_MODIFIERS = 6;
/** Parameters a shape concept may declare (the codecs give every region this many argument slots). */
export const SHAPE_PARAMS = 3;

/** Probability margin (top1 - top2) at which a discrete choice carries full energy. */
export const GATE_MARGIN = 0.5;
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
/**
 * Width (squared distance) of the meaning kernel inside soft concept decoding. Identity may move
 * probability only between candidates closer than about this; it is far below CONCEPT_TEMPERATURE
 * so no identity difference (at most 8 at IDENTITY_SCALE 0.5) can outweigh a difference in meaning.
 */
export const CONCEPT_KERNEL = 2e-4;
/**
 * Concept matching across lexicons. Tokens write ANCHOR_TOKENS anchor components per concept and accept
 * a match within ACCEPT_D2 (squared kind + anchor distance); the tensor decoder fades a request from full
 * weight at ACCEPT_D2 / 2 to none at 2 x ACCEPT_D2. Farther requests have no counterpart and are dropped.
 */
export const ANCHOR_TOKENS = 3;
export const ACCEPT_D2 = 0.25;
/** Fraction of a carrier node's energy spent on launch (dissipated). */
export const CARRIER_OVERHEAD = 0.02;
/** Activation quantum, relative to the cast budget. */
export const QUANTUM = 1e-6;
/** Shares / weights below this are pruned by the canonicaliser. */
export const PRUNE_EPS = 1e-6;
/** Emissions shorter than this are delivered instantly. */
export const INSTANT = 1e-3;

/**
 * Soft `all` joins. Pooled energy is kept in full while the join is younger than `window`, then
 * fades smoothly to zero over JOIN_FADE x max(window, JOIN_FADE_MIN) seconds. A late partner
 * therefore costs energy in proportion to its lateness instead of discarding the whole pool.
 */
export const JOIN_FADE = 2;
export const JOIN_FADE_MIN = 0.25;
/** Fraction of a join's pooled energy still available `age` seconds after its first arrival. */
export function joinFactor(age: number, window: number): number {
  const fade = JOIN_FADE * Math.max(window, JOIN_FADE_MIN);
  const t = clamp((age - window) / fade, 0, 1);
  return 1 - t * t * (3 - 2 * t);
}
/** Age at which a join's pool has faded to zero and the join is closed. */
export const joinLifetime = (window: number): number => window + JOIN_FADE * Math.max(window, JOIN_FADE_MIN);

/**
 * Soft sense triggers. Fire strength ramps from 0 at the threshold to 1 at threshold x (1 + SENSE_BAND)
 * (polarity +1), or from 0 at the threshold to 1 at threshold / (1 + SENSE_BAND) (polarity -1).
 */
export const SENSE_BAND = 0.25;
export function senseStrength(value: number, threshold: number, polarity: 1 | -1): number {
  const v = finiteOr(value, 0);
  const t = polarity > 0 ? (v - threshold) / (threshold * SENSE_BAND) : (threshold - v) / (threshold - threshold / (1 + SENSE_BAND));
  const u = clamp(t, 0, 1);
  return u * u * (3 - 2 * u);
}

export const ROLES = ['null', 'emit', 'modify', 'carrier', 'react', 'relay'] as const;
export type Role = (typeof ROLES)[number];
export const TRIGGERS = ['periodic', 'sense'] as const;
export const JOINS = ['each', 'all'] as const;
/**
 * When a child of a carrier activates: at spawn in the moving frame (start), at the carrier's end
 * however it ends (end), at every contact (contact), or only if the carrier expires (expire).
 */
export const WHENS = ['start', 'end', 'contact', 'expire'] as const;
export type When = (typeof WHENS)[number];

export interface Range {
  readonly min: number;
  readonly max: number;
  readonly log: boolean;
  readonly def: number;
}
const R = (min: number, max: number, def: number, log = false): Range => ({ min, max, def, log });

export const RANGES = {
  onset: R(0, 10, 0),
  duration: R(0, 60, 0),
  radius: R(0.05, 30, 1, true),
  coneCos: R(-1, 1, -1),
  falloff: R(0, 4, 1),
  dir: R(-1, 1, 0),
  speed: R(0, 300, 0),
  yaw: R(-Math.PI, Math.PI, 0),
  pitch: R(-Math.PI / 2, Math.PI / 2, 0),
  spread: R(0, Math.PI, 0),
  count: R(1, 64, 1, true),
  /** Fraction of a carrier's contact children fired at each contact the world reports. */
  perContact: R(0.01, 1, 1, true),
  growth: R(0.1, 10, 1, true),
  /** 3D spread shape: 0 = a cone around the aim, 1 = a flat fan about the frame normal. */
  fan: R(0, 1, 0),
  /** How fast a react's aim turns about the frame normal, rad/s (each fire aims where it points then). */
  sweep: R(-6, 6, 0),
  bodyRadius: R(0.02, 2, 0.1, true),
  threshold: R(1e-2, 1e6, 1, true),
  cooldown: R(0.05, 30, 1, true),
  perFire: R(0.01, 1, 1, true),
  window: R(0, 10, 1),
  strength: R(-1, 1, 0),
} as const satisfies Record<string, Range>;
export type ParamName = keyof typeof RANGES;

/** Clamp a value into a parameter range (NaN -> default). */
export function clampParam(name: ParamName, v: unknown): number {
  const r = RANGES[name];
  return clamp(finiteOr(v, r.def), r.min, r.max);
}

/** Map a parameter value to [0,1] (log-scaled where the range says so). */
export function toUnit(name: ParamName, v: number): number {
  const r = RANGES[name];
  const x = clamp(v, r.min, r.max);
  if (r.log) return (Math.log(x) - Math.log(r.min)) / (Math.log(r.max) - Math.log(r.min));
  return (x - r.min) / (r.max - r.min);
}

export function fromUnit(name: ParamName, u: number): number {
  const r = RANGES[name];
  const t = clamp(u, 0, 1);
  if (r.log) return Math.exp(Math.log(r.min) + t * (Math.log(r.max) - Math.log(r.min)));
  return r.min + t * (r.max - r.min);
}

// ---- complete-tree slot addressing --------------------------------------------------------

export const childSlot = (s: number, k: number): number => s * BRANCHING + 1 + k;
export const parentSlot = (s: number): number => Math.floor((s - 1) / BRANCHING);
export function slotDepth(s: number): number {
  let d = 0;
  while (s > 0) {
    s = parentSlot(s);
    d++;
  }
  return d;
}
/** Can a node at this slot have children inside the fixed tree? */
export const hasChildSlots = (s: number): boolean => childSlot(s, 0) < SLOTS;

/** The slot and all of its descendants, in breadth-first order. */
export function subtreeSlots(s: number): number[] {
  const out: number[] = [];
  const q = [s];
  while (q.length) {
    const x = q.shift()!;
    out.push(x);
    if (hasChildSlots(x)) for (let k = 0; k < BRANCHING; k++) q.push(childSlot(x, k));
  }
  return out;
}

/** Spec defaults for Performer safety limits. Hosts may tighten, never disable. */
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
