/**
 * Token codec `ogmr-tokens/0.3`: a fixed-vocabulary, pre-order token stream for sequence models.
 *
 * Concepts are written by MEANING, not by position in a lexicon:
 *
 *   CONCEPT <kind> <id> (<root_i> <POS|NEG> <weight>)*
 *
 * - `root_i` indexes the root lexicon's energetic concepts (the codec's root basis), and the triples
 *   are the largest ANCHOR_TOKENS components of the concept's anchor: its signed, budget-weighted
 *   resolution onto that basis.
 * - `id` is an 8-bit identity bucket, a tie-breaker between concepts of the same kind and anchor.
 *
 * So a stream written under one lexicon decodes under any lexicon of the same root family: each
 * concept becomes the decoding lexicon's nearest counterpart (signs may flip where meaningful),
 * and a concept with no counterpart is dropped. decode() is TOTAL: it parses any integer sequence.
 */
import { clamp } from '../../util/math.ts';
import { canonicalizeSpell } from '../canonical.ts';
import { ANCHOR_TOKENS, BRANCHING, RANGES, SHAPE_PARAMS, SPELL_DEPTH, fromUnit, toUnit, type ParamName, type When } from '../spec.ts';
import type { Channel, ConceptRef, Kind, ShapeUse, Spell, SpellNode } from '../types.ts';
import { FIELD_KINDS, type ConceptSpace, type Field } from './descriptor.ts';

/** A concept reference as written in the stream, before it is matched in the decoding lexicon. */
interface RawConcept {
  kind: Kind | undefined;
  bucket: number;
  anchor: Float64Array;
}

/** Token ids. 3, 4 and 22 (once SPELL, END_SPELL and TARGET) are reserved: a stream is one spell, and wiring is the magic's. */
export const TOK = {
  PAD: 0, BOS: 1, EOS: 2,
  EMIT: 5, MODIFY: 6, CARRIER: 7, REACT: 8, RELAY: 9, END: 10,
  WHEN_START: 11, WHEN_END: 12, PERIODIC: 13, SENSE: 14, ABOVE: 15, BELOW: 16,
  EACH: 17, ALL: 18, CHAN: 19, POS: 20, NEG: 21, NO_SENSOR: 23,
  CONCEPT: 24, KIND_QUANTITY: 25, KIND_MODIFIER: 26, KIND_SUBSTANCE: 27, WHEN_CONTACT: 28, WHEN_EXPIRE: 29,
  SHAPE: 30, KIND_SHAPE: 31,
} as const;
export const Q_BASE = 32;
export const Q_BINS = 256;
/** Root-basis index tokens: a root lexicon may have at most MAX_ROOT energetic concepts. */
export const R_BASE = Q_BASE + Q_BINS;
export const MAX_ROOT = 64;
export const VOCAB_SIZE = R_BASE + MAX_ROOT;

const ROLE_TOK = { emit: TOK.EMIT, modify: TOK.MODIFY, carrier: TOK.CARRIER, react: TOK.REACT, relay: TOK.RELAY } as const;
const TOK_ROLE = new Map<number, SpellNode['role']>(Object.entries(ROLE_TOK).map(([r, t]): [number, SpellNode['role']] => [t, r as SpellNode['role']]));
const KIND_TOK: Partial<Record<Kind, number>> = { quantity: TOK.KIND_QUANTITY, modifier: TOK.KIND_MODIFIER, substance: TOK.KIND_SUBSTANCE, shape: TOK.KIND_SHAPE };
const TOK_KIND = new Map<number, Kind>([[TOK.KIND_QUANTITY, 'quantity'], [TOK.KIND_MODIFIER, 'modifier'], [TOK.KIND_SUBSTANCE, 'substance'], [TOK.KIND_SHAPE, 'shape']]);
const WHEN_TOK: Record<When, number> = { start: TOK.WHEN_START, end: TOK.WHEN_END, contact: TOK.WHEN_CONTACT, expire: TOK.WHEN_EXPIRE };
const TOK_WHEN = new Map<number, When>(Object.entries(WHEN_TOK).map(([w, t]): [number, When] => [t, w as When]));

/**
 * Parameters quantise piecewise-linearly around their default: the default's unit position is pinned
 * to the nearest bin D, [0, d] maps onto bins 0..D and [d, 1] onto D..255. So the default (a zero yaw,
 * a neutral gravity scale) and both ends of every range survive a round trip exactly.
 */
function pin(name: ParamName): { d: number; D: number } {
  const d = toUnit(name, RANGES[name].def);
  return { d, D: Math.round(d * (Q_BINS - 1)) };
}
export function paramBin(name: ParamName, v: number): number {
  const u = clamp(toUnit(name, v), 0, 1);
  const { d, D } = pin(name);
  return Math.round(u <= d ? (d > 0 ? (u / d) * D : 0) : D + ((u - d) / (1 - d)) * (Q_BINS - 1 - D));
}
export function binParam(name: ParamName, k: number): number {
  const { d, D } = pin(name);
  if (k === D) return RANGES[name].def;
  return fromUnit(name, k < D ? (k / D) * d : d + ((k - D) / (Q_BINS - 1 - D)) * (1 - d));
}
const qp = (name: ParamName, v: number): number => Q_BASE + paramBin(name, v);
/** Weights and shares quantise DOWN, so quantised siblings never sum past 1 (keeps decode->encode a fixed point). */
const q = (w: number): number => Q_BASE + Math.floor(clamp(w, 0, 1) * (Q_BINS - 1) + 1e-9);
/** Anchor weights quantise to the nearest bin. */
const qa = (w: number): number => Q_BASE + Math.round(clamp(w, 0, 1) * (Q_BINS - 1));
const isQ = (t: number | undefined): t is number => t !== undefined && t >= Q_BASE && t < Q_BASE + Q_BINS;
const isRoot = (t: number | undefined): t is number => t !== undefined && t >= R_BASE && t < R_BASE + MAX_ROOT;

export class TokenCodec {
  readonly space: ConceptSpace;

  constructor(space: ConceptSpace) {
    if (space.basis.length > MAX_ROOT) throw new Error(`root lexicon '${space.root}' has ${space.basis.length} energetic concepts; tokens address at most ${MAX_ROOT}`);
    this.space = space;
  }

  /** The tokens naming one concept. */
  concept(ref: ConceptRef): number[] {
    const kind = this.space.reg.kindOf(ref);
    const out: number[] = [TOK.CONCEPT, (kind && KIND_TOK[kind]) ?? TOK.KIND_QUANTITY, Q_BASE + this.space.bucket(ref)];
    const a = this.space.anchor(ref);
    const parts = Array.from(a, (w, i) => ({ w, i }))
      .filter((p) => Math.abs(p.w) >= 0.5 / (Q_BINS - 1))
      .sort((x, y) => Math.abs(y.w) - Math.abs(x.w) || x.i - y.i)
      .slice(0, ANCHOR_TOKENS)
      .sort((x, y) => x.i - y.i);
    for (const p of parts) out.push(R_BASE + p.i, p.w < 0 ? TOK.NEG : TOK.POS, qa(Math.abs(p.w)));
    return out;
  }

  /** A region's shape: SHAPE, the shape concept, then its arguments in unit space (declaration order). */
  private shape(s: ShapeUse | undefined): number[] {
    if (!s) return [];
    const decl = this.space.reg.concept(s.concept)?.decl;
    const ps = decl?.kind === 'shape' ? Object.entries(decl.params ?? {}).slice(0, SHAPE_PARAMS) : [];
    return [TOK.SHAPE, ...this.concept(s.concept), ...ps.map(([k, p]) => qa(((s.args[k] ?? p.default) - p.min) / (p.max - p.min)))];
  }

  /** Encode one spell, written against `lexicon`. Its relays are written as open ports. */
  encode(input: Spell, lexicon: string): number[] {
    const sp = canonicalizeSpell(input, this.space.reg, lexicon);
    const out: number[] = [TOK.BOS, sp.join === 'all' ? TOK.ALL : TOK.EACH, qp('window', sp.window)];
    const node = (n: SpellNode): void => {
      out.push(ROLE_TOK[n.role], WHEN_TOK[n.when], q(n.share), qp('onset', n.onset));
      switch (n.role) {
        case 'emit':
          out.push(qp('duration', n.duration), qp('radius', n.radius), qp('coneCos', n.coneCos), qp('falloff', n.falloff), ...n.dir.map((d) => qp('dir', d)), qp('growth', n.growth), ...this.shape(n.shape));
          for (const c of n.channels) out.push(TOK.CHAN, ...this.concept(c.concept), c.value < 0 ? TOK.NEG : TOK.POS, q(c.weight));
          break;
        case 'modify':
          out.push(qp('duration', n.duration), qp('radius', n.radius), qp('coneCos', n.coneCos), ...this.shape(n.shape));
          for (const c of n.channels) out.push(TOK.CHAN, ...this.concept(c.concept), qp('strength', c.value), q(c.weight));
          break;
        case 'carrier':
          out.push(qp('duration', n.duration), qp('speed', n.speed), qp('yaw', n.yaw), qp('pitch', n.pitch), qp('spread', n.spread), qp('count', n.count), qp('bodyRadius', n.bodyRadius),
            qp('perContact', n.perContact), qp('fan', n.fan));
          for (const c of n.modifiers) out.push(TOK.CHAN, ...this.concept(c.concept), qp('strength', c.value), q(c.weight));
          n.children.forEach((c) => node(c));
          break;
        case 'react':
          out.push(qp('duration', n.duration), n.trigger === 'sense' ? TOK.SENSE : TOK.PERIODIC, ...(n.sensor ? this.concept(n.sensor) : [TOK.NO_SENSOR]), n.polarity > 0 ? TOK.ABOVE : TOK.BELOW,
            qp('threshold', n.threshold), qp('cooldown', n.cooldown), qp('perFire', n.perFire), qp('radius', n.radius), qp('coneCos', n.coneCos), qp('sweep', n.sweep), ...this.shape(n.shape));
          n.children.forEach((c) => node(c));
          break;
        case 'relay':
          break; // a port
      }
      out.push(TOK.END);
    };
    if (sp.root) node(sp.root);
    out.push(TOK.EOS);
    return out;
  }

  /** Decode any integer sequence into a valid spell written against `lexicon` (any lexicon of the root family). */
  decode(tokens: readonly number[], lexicon: string): Spell {
    const space = this.space;
    let pos = 0;
    const peek = (): number | undefined => tokens[pos];
    const take = (): number | undefined => tokens[pos++];
    const readQ = (d: number): number => (isQ(peek()) ? (take()! - Q_BASE) / (Q_BINS - 1) : d);
    const readP = (name: ParamName, d: number): number => (isQ(peek()) ? binParam(name, take()! - Q_BASE) : d);
    /** Parse a concept reference (kind, identity bucket, anchor). Null when there is none here. */
    const readConcept = (): RawConcept | null => {
      if (peek() !== TOK.CONCEPT) return null;
      pos++;
      const kind = TOK_KIND.get(peek()!);
      if (kind) pos++;
      const bucket = isQ(peek()) ? take()! - Q_BASE : -1;
      const anchor = new Float64Array(space.basis.length);
      while (isRoot(peek())) {
        const i = take()! - R_BASE;
        let sign = 1;
        if (peek() === TOK.NEG || peek() === TOK.POS) sign = take() === TOK.NEG ? -1 : 1;
        const w = readQ(0);
        if (i < anchor.length) anchor[i] = sign * w;
      }
      return { kind, bucket, anchor };
    };
    /**
     * Find the decoding lexicon's counterpart of a concept used with `sign` in `field`: the visible
     * concept (and the sign it must take) nearest to the signed meaning sign x anchor.
     */
    const resolve = (c: RawConcept | null, field: Field, sign: 1 | -1): { ref: ConceptRef; sign: 1 | -1 } | null => {
      if (!c?.kind || !FIELD_KINDS[field].includes(c.kind)) return null;
      const target = sign < 0 ? c.anchor.map((x) => -x) : c.anchor;
      const hit = space.match(c.kind, target, c.bucket, lexicon, field, sign);
      return hit ? { ref: hit.ref, sign: hit.sign } : null;
    };
    const isRole = (t: number | undefined): boolean => t !== undefined && TOK_ROLE.has(t);
    /**
     * A region's shape, if one is written here. A shape has no meaning on the root basis, so it is
     * found by its identity bucket among the decoding lexicon's shapes, and dropped when none matches.
     */
    const readShape = (): ShapeUse | null => {
      if (peek() !== TOK.SHAPE) return null;
      pos++;
      const raw = readConcept();
      const units: number[] = [];
      while (units.length < SHAPE_PARAMS && isQ(peek())) units.push(readQ(0));
      if (raw?.kind !== 'shape') return null;
      const ref = space.reg.visible(lexicon).find((r) => space.reg.kindOf(r) === 'shape' && space.bucket(r) === raw.bucket);
      const decl = ref ? space.reg.concept(ref)?.decl : undefined;
      if (!ref || decl?.kind !== 'shape') return null;
      const args: Record<string, number> = {};
      Object.entries(decl.params ?? {}).slice(0, SHAPE_PARAMS).forEach(([k, p], i) => (args[k] = units[i] === undefined ? p.default : p.min + units[i]! * (p.max - p.min)));
      return { concept: ref, args };
    };

    const parseNode = (depth: number): Record<string, unknown> | null => {
      const role = TOK_ROLE.get(take()!)!;
      let when: When = 'start';
      const wt = peek();
      if (wt !== undefined && TOK_WHEN.has(wt)) when = TOK_WHEN.get(take()!)!;
      const n: Record<string, unknown> = { role, when, share: readQ(1), onset: readP('onset', 0) };
      const kids = (): unknown[] => {
        const out: unknown[] = [];
        while (isRole(peek())) {
          const c = parseNode(depth + 1);
          if (c && depth + 1 < SPELL_DEPTH && out.length < BRANCHING) out.push(c);
        }
        return out;
      };
      const channels = (mode: 'emit' | 'modify'): Channel[] => {
        const out: Channel[] = [];
        while (peek() === TOK.CHAN) {
          pos++;
          const raw = readConcept();
          if (mode === 'emit') {
            let sign: 1 | -1 = 1;
            if (peek() === TOK.NEG || peek() === TOK.POS) sign = take() === TOK.NEG ? -1 : 1;
            const weight = readQ(0);
            const c = resolve(raw, 'emit', sign);
            if (c) out.push({ concept: c.ref, weight, value: c.sign });
          } else {
            const strength = readP('strength', 0);
            const weight = readQ(0);
            const c = resolve(raw, 'modify', 1);
            if (c) out.push({ concept: c.ref, weight, value: strength * c.sign });
          }
        }
        return out;
      };
      switch (role) {
        case 'emit':
          Object.assign(n, { duration: readP('duration', 0), radius: readP('radius', 1), coneCos: readP('coneCos', -1), falloff: readP('falloff', 1) });
          n.dir = [readP('dir', 0), readP('dir', 0), readP('dir', 0)];
          n.growth = readP('growth', 1);
          n.shape = readShape();
          n.channels = channels('emit');
          break;
        case 'modify':
          Object.assign(n, { duration: readP('duration', 1), radius: readP('radius', 1), coneCos: readP('coneCos', -1) });
          n.shape = readShape();
          n.channels = channels('modify');
          break;
        case 'carrier':
          Object.assign(n, {
            duration: readP('duration', 1), speed: readP('speed', 0), yaw: readP('yaw', 0), pitch: readP('pitch', 0), spread: readP('spread', 0),
            count: readP('count', 1), bodyRadius: readP('bodyRadius', 0.1), perContact: readP('perContact', 1), fan: readP('fan', 0),
          });
          n.modifiers = channels('modify');
          n.children = kids();
          break;
        case 'react': {
          n.duration = readP('duration', 1);
          if (peek() === TOK.SENSE || peek() === TOK.PERIODIC) n.trigger = take() === TOK.SENSE ? 'sense' : 'periodic';
          if (peek() === TOK.NO_SENSOR) pos++;
          else n.sensor = resolve(readConcept(), 'sense', 1)?.ref ?? null;
          if (peek() === TOK.ABOVE || peek() === TOK.BELOW) n.polarity = take() === TOK.BELOW ? -1 : 1;
          Object.assign(n, { threshold: readP('threshold', 1), cooldown: readP('cooldown', 1), perFire: readP('perFire', 1), radius: readP('radius', 1), coneCos: readP('coneCos', -1), sweep: readP('sweep', 0) });
          n.shape = readShape();
          n.children = kids();
          break;
        }
        case 'relay':
          break; // a port; the canonicaliser numbers it
      }
      // Skip anything unexpected up to this node's END (or a token that clearly belongs elsewhere).
      while (pos < tokens.length && peek() !== TOK.END && peek() !== TOK.EOS && !isRole(peek())) pos++;
      if (peek() === TOK.END) pos++;
      return n;
    };

    // A spell: optional BOS, join, window, then the first node found is the root. The rest is ignored.
    if (peek() === TOK.BOS) pos++;
    let join = 'each';
    if (peek() === TOK.ALL || peek() === TOK.EACH) join = take() === TOK.ALL ? 'all' : 'each';
    const window = readP('window', 1);
    while (pos < tokens.length && !isRole(peek()) && peek() !== TOK.EOS) pos++;
    const root = isRole(peek()) ? parseNode(0) : null;
    return canonicalizeSpell({ root, join, window }, space.reg, lexicon);
  }
}
