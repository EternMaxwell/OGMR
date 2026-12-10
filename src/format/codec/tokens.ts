/**
 * Token codec (`ogmr-tokens/0.7` / 0013): fixed-vocabulary, meaning-based sequence codec for ONE
 * bounded Spell (<= SPELL_NODES Flow DAG).
 *
 * - Concepts (signals, modulations, AND scopes) are written by root-basis anchor meaning + 8-bit bucket.
 * - Parameters quantise piecewise-linearly around each range's default in normalised [0, 1] unit space.
 * - `decode()` is total and `decode -> encode` is a fixed point.
 */
import { clamp } from '../../util/math.ts';
import { canonicalizeSpell } from '../canonical.ts';
import {
  ANCHOR_TOKENS, EVENTS, RATIO_RANGES, SCOPE_PARAMS, SPELL_NODES,
  rangeFromUnit, rangeToUnit, type FlowEvent, type Range,
} from '../spec.ts';
import type { Channel, ConceptRef, FlowEdge, FlowNode, Kind, ScopeUse, Spell } from '../types.ts';
import { FIELD_KINDS, type ConceptSpace, type Field } from './descriptor.ts';

interface RawConcept {
  kind: Kind | undefined;
  bucket: number;
  anchor: Float64Array;
}

export const TOK = {
  PAD: 0, BOS: 1, EOS: 2,
  ENTRY: 3, EDGE: 4,
  EMIT: 5, MODULATE: 6, PROPAGATE: 7, GATE: 8, PORT: 9, END: 10,
  EV_START: 11, EV_END: 12, PERIODIC: 13, SENSE: 14, ABOVE: 15, BELOW: 16,
  ASPECT: 17, CHAN: 19, POS: 20, NEG: 21, NO_SENSOR: 23,
  CONCEPT: 24, KIND_SIGNAL: 25, KIND_MODULATION: 26, KIND_SCOPE: 27,
  EV_CONTACT: 28, EV_EXPIRE: 29, SCOPE: 30,
} as const;
export const Q_BASE = 32;
export const Q_BINS = 256;
export const R_BASE = Q_BASE + Q_BINS;
export const MAX_ROOT = 64;
export const VOCAB_SIZE = R_BASE + MAX_ROOT;

const ROLE_TOK = { emit: TOK.EMIT, modulate: TOK.MODULATE, propagate: TOK.PROPAGATE, gate: TOK.GATE, port: TOK.PORT } as const;
const TOK_ROLE = new Map<number, FlowNode['role']>(Object.entries(ROLE_TOK).map(([r, t]): [number, FlowNode['role']] => [t, r as FlowNode['role']]));
const KIND_TOK: Record<Kind, number> = { signal: TOK.KIND_SIGNAL, modulation: TOK.KIND_MODULATION, scope: TOK.KIND_SCOPE };
const TOK_KIND = new Map<number, Kind>([[TOK.KIND_SIGNAL, 'signal'], [TOK.KIND_MODULATION, 'modulation'], [TOK.KIND_SCOPE, 'scope']]);
const EV_TOK: Record<FlowEvent, number> = { start: TOK.EV_START, end: TOK.EV_END, contact: TOK.EV_CONTACT, expire: TOK.EV_EXPIRE };
const TOK_EV = new Map<number, FlowEvent>(Object.entries(EV_TOK).map(([w, t]): [number, FlowEvent] => [t, w as FlowEvent]));

function pinRange(r: Range): { d: number; D: number } {
  const d = rangeToUnit(r, r.default);
  const D = d <= 0 ? 0 : d >= 1 ? Q_BINS - 1 : clamp(Math.round(d * (Q_BINS - 1)), 1, Q_BINS - 2);
  return { d, D };
}
export function rangeBin(r: Range, v: number): number {
  const u = clamp(rangeToUnit(r, v), 0, 1);
  const { d, D } = pinRange(r);
  return Math.round(u <= d ? (d > 0 ? (u / d) * D : 0) : D + ((u - d) / (1 - d)) * (Q_BINS - 1 - D));
}
export function binRange(r: Range, k: number): number {
  const idx = clamp(Math.round(k), 0, Q_BINS - 1);
  const { d, D } = pinRange(r);
  if (idx === D) return r.default;
  return rangeFromUnit(r, idx < D ? (idx / D) * d : d + ((idx - D) / (Q_BINS - 1 - D)) * (1 - d));
}
const qr = (r: Range, v: number): number => Q_BASE + rangeBin(r, v);
const q = (w: number): number => Q_BASE + Math.floor(clamp(w, 0, 1) * (Q_BINS - 1) + 1e-9);
const qa = (w: number): number => Q_BASE + Math.round(clamp(w, 0, 1) * (Q_BINS - 1));
const qi = (i: number): number => Q_BASE + clamp(Math.floor(i), 0, Q_BINS - 1);
const isQ = (t: number | undefined): t is number => t !== undefined && Number.isInteger(t) && t >= Q_BASE && t < Q_BASE + Q_BINS;
const isRoot = (t: number | undefined): t is number => t !== undefined && Number.isInteger(t) && t >= R_BASE && t < R_BASE + MAX_ROOT;

export class TokenCodec {
  readonly space: ConceptSpace;

  constructor(space: ConceptSpace) {
    if (space.basis.length > MAX_ROOT) throw new Error(`root lexicon '${space.root}' has ${space.basis.length} concepts; tokens address at most ${MAX_ROOT}`);
    this.space = space;
  }

  concept(ref: ConceptRef): number[] {
    const kind = this.space.reg.kindOf(ref);
    const out: number[] = [TOK.CONCEPT, (kind && KIND_TOK[kind]) ?? TOK.KIND_SIGNAL, Q_BASE + this.space.bucket(ref)];
    const a = this.space.anchor(ref);
    const parts = Array.from(a, (w, i) => ({ w, i }))
      .filter((p) => Math.abs(p.w) >= 0.5 / (Q_BINS - 1))
      .sort((x, y) => Math.abs(y.w) - Math.abs(x.w) || x.i - y.i)
      .slice(0, ANCHOR_TOKENS)
      .sort((x, y) => x.i - y.i);
    for (const p of parts) out.push(R_BASE + p.i, p.w < 0 ? TOK.NEG : TOK.POS, qa(Math.abs(p.w)));
    return out;
  }

  private scopeTokens(s: ScopeUse | undefined): number[] {
    if (!s) return [];
    const ps = this.space.reg.scopeParams(s.concept).slice(0, SCOPE_PARAMS);
    return [TOK.SCOPE, ...this.concept(s.concept), ...ps.map(([k, r]) => qr(r, s.args[k] ?? r.default))];
  }

  encode(input: Spell, lexicon: string): number[] {
    const sp = canonicalizeSpell(input, this.space.reg, lexicon);
    const ranges = this.space.reg.rangesOf(lexicon);
    const out: number[] = [TOK.BOS];

    const pushMod = (tok: number, list: readonly Channel[]): void => {
      for (const c of list) {
        const qw = q(c.weight);
        if (qw > Q_BASE) out.push(tok, ...this.concept(c.concept), qr(RATIO_RANGES.strength, c.value), qw);
      }
    };

    for (let i = 0; i < sp.nodes.length; i++) {
      const n = sp.nodes[i]!;
      out.push(ROLE_TOK[n.role], qr(ranges.onset, n.onset));
      switch (n.role) {
        case 'emit':
          out.push(qr(ranges.duration, n.duration), ...this.scopeTokens(n.scope));
          for (const c of n.channels) {
            const qw = q(c.weight);
            if (qw > Q_BASE) out.push(TOK.CHAN, ...this.concept(c.concept), c.value < 0 ? TOK.NEG : TOK.POS, qw);
          }
          pushMod(TOK.ASPECT, n.aspects);
          break;
        case 'modulate':
          out.push(qr(ranges.duration, n.duration), ...this.scopeTokens(n.scope));
          pushMod(TOK.CHAN, n.channels);
          break;
        case 'propagate':
          out.push(qr(ranges.duration, n.duration), qr(ranges.count, n.count), qr(RATIO_RANGES.perContact, n.perContact), ...this.scopeTokens(n.scope));
          pushMod(TOK.ASPECT, n.modifiers);
          break;
        case 'gate': {
          const thRange = this.space.reg.thresholdRange(lexicon, n.sensor);
          out.push(
            qr(ranges.duration, n.duration),
            n.trigger === 'sense' ? TOK.SENSE : TOK.PERIODIC,
            ...(n.sensor ? this.concept(n.sensor) : [TOK.NO_SENSOR]),
            n.polarity > 0 ? TOK.ABOVE : TOK.BELOW,
            qr(thRange, n.threshold),
            qr(ranges.cooldown, n.cooldown),
            qr(RATIO_RANGES.perFire, n.perFire),
            ...this.scopeTokens(n.scope),
          );
          pushMod(TOK.ASPECT, n.aspects);
          break;
        }
        case 'port':
          break;
      }
      out.push(TOK.END);
    }

    sp.entry.forEach((w, i) => {
      const qw = q(w);
      if (qw > Q_BASE) out.push(TOK.ENTRY, qi(i), qw);
    });
    for (const e of sp.edges) {
      const qw = q(e.weight);
      if (qw > Q_BASE) out.push(TOK.EDGE, qi(e.from), EV_TOK[e.event], qi(e.to), qw);
    }
    out.push(TOK.EOS);
    return out;
  }

  decode(tokens: readonly number[], lexicon: string): Spell {
    const space = this.space;
    const ranges = space.reg.rangesOf(lexicon);
    let pos = 0;
    const peek = (): number | undefined => tokens[pos];
    const take = (): number | undefined => tokens[pos++];
    const readQ = (d: number): number => (isQ(peek()) ? (take()! - Q_BASE) / (Q_BINS - 1) : d);
    const readInt = (d: number): number => (isQ(peek()) ? take()! - Q_BASE : d);
    const readR = (r: Range): number => (isQ(peek()) ? binRange(r, take()! - Q_BASE) : r.default);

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

    const resolve = (c: RawConcept | null, field: Field, sign: 1 | -1): { ref: ConceptRef; sign: 1 | -1 } | null => {
      if (!c?.kind || !FIELD_KINDS[field].includes(c.kind)) return null;
      const target = sign < 0 ? c.anchor.map((x) => -x) : c.anchor;
      const hit = space.match(c.kind, target, c.bucket, lexicon, field, sign);
      return hit ? { ref: hit.ref, sign: hit.sign } : null;
    };

    const readScope = (): ScopeUse | undefined => {
      if (peek() !== TOK.SCOPE) return undefined;
      pos++;
      const raw = readConcept();
      const bins: number[] = [];
      while (bins.length < SCOPE_PARAMS && isQ(peek())) bins.push(take()! - Q_BASE);
      const hit = resolve(raw, 'scope', 1);
      if (!hit) return undefined;
      const args: Record<string, number> = {};
      space.reg
        .scopeParams(hit.ref)
        .slice(0, SCOPE_PARAMS)
        .forEach(([k, r], i) => {
          args[k] = bins[i] === undefined ? r.default : binRange(r, bins[i]!);
        });
      return { concept: hit.ref, args };
    };

    const readChannels = (tok: number, mode: 'emit' | 'modulate'): Channel[] => {
      const out: Channel[] = [];
      while (peek() === tok) {
        pos++;
        const raw = readConcept();
        if (mode === 'emit') {
          let sign: 1 | -1 = 1;
          if (peek() === TOK.NEG || peek() === TOK.POS) sign = take() === TOK.NEG ? -1 : 1;
          const weight = readQ(0);
          const c = resolve(raw, 'emit', sign);
          if (c) out.push({ concept: c.ref, weight, value: c.sign });
        } else {
          const strength = readR(RATIO_RANGES.strength);
          const weight = readQ(0);
          const c = resolve(raw, 'modulate', 1);
          if (c) out.push({ concept: c.ref, weight, value: strength * c.sign });
        }
      }
      return out;
    };

    const isRole = (t: number | undefined): boolean => t !== undefined && TOK_ROLE.has(t);
    const nodes: Record<string, unknown>[] = [];
    const entry: number[] = [];
    const edges: FlowEdge[] = [];

    if (peek() === TOK.BOS) pos++;
    while (pos < tokens.length && peek() !== TOK.EOS) {
      const t = peek();
      if (isRole(t)) {
        const role = TOK_ROLE.get(take()!)!;
        const n: Record<string, unknown> = { role, onset: readR(ranges.onset) };
        switch (role) {
          case 'emit':
            n.duration = readR(ranges.duration);
            n.scope = readScope();
            n.channels = readChannels(TOK.CHAN, 'emit');
            n.aspects = readChannels(TOK.ASPECT, 'modulate');
            break;
          case 'modulate':
            n.duration = readR(ranges.duration);
            n.scope = readScope();
            n.channels = readChannels(TOK.CHAN, 'modulate');
            break;
          case 'propagate':
            n.duration = readR(ranges.duration);
            n.count = readR(ranges.count);
            n.perContact = readR(RATIO_RANGES.perContact);
            n.scope = readScope();
            n.modifiers = readChannels(TOK.ASPECT, 'modulate');
            break;
          case 'gate': {
            n.duration = readR(ranges.duration);
            if (peek() === TOK.SENSE || peek() === TOK.PERIODIC) n.trigger = take() === TOK.SENSE ? 'sense' : 'periodic';
            let sensor: string | null = null;
            if (peek() === TOK.NO_SENSOR) pos++;
            else sensor = resolve(readConcept(), 'sense', 1)?.ref ?? null;
            n.sensor = sensor;
            if (peek() === TOK.ABOVE || peek() === TOK.BELOW) n.polarity = take() === TOK.BELOW ? -1 : 1;
            const thRange = space.reg.thresholdRange(lexicon, sensor);
            n.threshold = readR(thRange);
            n.cooldown = readR(ranges.cooldown);
            n.perFire = readR(RATIO_RANGES.perFire);
            n.scope = readScope();
            n.aspects = readChannels(TOK.ASPECT, 'modulate');
            break;
          }
          case 'port':
            break;
        }
        while (pos < tokens.length && peek() !== TOK.END && peek() !== TOK.EOS && peek() !== TOK.ENTRY && peek() !== TOK.EDGE && !isRole(peek())) pos++;
        if (peek() === TOK.END) pos++;
        if (nodes.length < SPELL_NODES) {
          nodes.push(n);
          entry.push(0);
        }
      } else if (t === TOK.ENTRY) {
        pos++;
        const idx = readInt(-1);
        const w = readQ(0);
        if (idx >= 0 && idx < nodes.length) entry[idx] = (entry[idx] ?? 0) + w;
      } else if (t === TOK.EDGE) {
        pos++;
        const from = readInt(-1);
        const ev = TOK_EV.get(peek()!) ?? 'start';
        if (TOK_EV.has(peek()!)) pos++;
        const to = readInt(-1);
        const weight = readQ(0);
        if (from >= 0 && to > from && to < nodes.length && weight > 0) edges.push({ from, event: ev, to, weight });
      } else {
        pos++;
      }
    }

    return canonicalizeSpell({ nodes, entry, edges }, space.reg, lexicon);
  }
}
