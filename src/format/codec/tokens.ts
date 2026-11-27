/**
 * Fixed-vocabulary token stream for sequence models (pre-order, quantised parameters).
 * Concept tokens are lexicon-local indices into `registry.visible(lexicon)`.
 * decodeTokens() is TOTAL: it parses any integer sequence, skipping what it cannot use.
 */
import { clamp } from '../../util/math.ts';
import { canonicalizeMagic } from '../canonical.ts';
import type { LexiconRegistry } from '../lexicon.ts';
import { FORMAT, MAGIC_SPELLS, SPELL_DEPTH, BRANCHING, fromUnit, toUnit, type ParamName } from '../spec.ts';
import type { Channel, Magic, SpellNode } from '../types.ts';

export const TOK = {
  PAD: 0, BOS: 1, EOS: 2, SPELL: 3, END_SPELL: 4,
  EMIT: 5, MODIFY: 6, CARRIER: 7, REACT: 8, RELAY: 9, END: 10,
  WHEN_START: 11, WHEN_END: 12, PERIODIC: 13, SENSE: 14, ABOVE: 15, BELOW: 16,
  EACH: 17, ALL: 18, CHAN: 19, POS: 20, NEG: 21, TARGET: 22, NO_SENSOR: 23,
} as const;
export const Q_BASE = 32;
export const Q_BINS = 256;
export const C_BASE = Q_BASE + Q_BINS;
export const MAX_CONCEPTS = 128;
export const T_BASE = C_BASE + MAX_CONCEPTS;
export const VOCAB_SIZE = T_BASE + MAGIC_SPELLS - 1;

const ROLE_TOK = { emit: TOK.EMIT, modify: TOK.MODIFY, carrier: TOK.CARRIER, react: TOK.REACT, relay: TOK.RELAY } as const;
const TOK_ROLE = new Map<number, SpellNode['role']>(Object.entries(ROLE_TOK).map(([r, t]): [number, SpellNode['role']] => [t, r as SpellNode['role']]));

/** Parameters quantise to the nearest bin. */
const qp = (name: ParamName, v: number): number => Q_BASE + Math.round(clamp(toUnit(name, v), 0, 1) * (Q_BINS - 1));
/** Weights and shares quantise DOWN, so quantised siblings never sum past 1 (keeps decode->encode a fixed point). */
const q = (w: number): number => Q_BASE + Math.floor(clamp(w, 0, 1) * (Q_BINS - 1) + 1e-9);
const isQ = (t: number | undefined): t is number => t !== undefined && t >= Q_BASE && t < Q_BASE + Q_BINS;

export function encodeTokens(input: Magic, reg: LexiconRegistry): number[] {
  const m = canonicalizeMagic(input, reg);
  const concepts = reg.visible(m.lexicon);
  const cid = (ref: string): number => C_BASE + Math.min(MAX_CONCEPTS - 1, Math.max(0, concepts.indexOf(ref)));
  const out: number[] = [TOK.BOS];
  const node = (n: SpellNode, i: number): void => {
    out.push(ROLE_TOK[n.role], n.when === 'end' ? TOK.WHEN_END : TOK.WHEN_START, q(n.share), qp('onset', n.onset));
    switch (n.role) {
      case 'emit':
        out.push(qp('duration', n.duration), qp('radius', n.radius), qp('coneCos', n.coneCos), qp('falloff', n.falloff), ...n.dir.map((d) => qp('dir', d)));
        for (const c of n.channels) out.push(TOK.CHAN, cid(c.concept), c.value < 0 ? TOK.NEG : TOK.POS, q(c.weight));
        break;
      case 'modify':
        out.push(qp('duration', n.duration), qp('radius', n.radius), qp('coneCos', n.coneCos));
        for (const c of n.channels) out.push(TOK.CHAN, cid(c.concept), qp('strength', c.value), q(c.weight));
        break;
      case 'carrier':
        out.push(qp('duration', n.duration), qp('speed', n.speed), qp('yaw', n.yaw), qp('pitch', n.pitch), qp('spread', n.spread), qp('count', n.count), qp('gravityScale', n.gravityScale), qp('bodyRadius', n.bodyRadius));
        n.children.forEach((c) => node(c, i));
        break;
      case 'react':
        out.push(qp('duration', n.duration), n.trigger === 'sense' ? TOK.SENSE : TOK.PERIODIC, n.sensor ? cid(n.sensor) : TOK.NO_SENSOR, n.polarity > 0 ? TOK.ABOVE : TOK.BELOW,
          qp('threshold', n.threshold), qp('cooldown', n.cooldown), qp('perFire', n.perFire), qp('radius', n.radius), qp('coneCos', n.coneCos));
        n.children.forEach((c) => node(c, i));
        break;
      case 'relay':
        for (const t of n.targets) out.push(TOK.TARGET, T_BASE + (t.spell - i - 1), q(t.weight));
        break;
    }
    out.push(TOK.END);
  };
  m.spells.forEach((s, i) => {
    out.push(TOK.SPELL, q(m.entry[i] ?? 0), s.join === 'all' ? TOK.ALL : TOK.EACH, qp('window', s.window));
    if (s.root) node(s.root, i);
    out.push(TOK.END_SPELL);
  });
  out.push(TOK.EOS);
  return out;
}

export function decodeTokens(tokens: readonly number[], reg: LexiconRegistry, lexicon: string): Magic {
  const concepts = reg.visible(lexicon);
  let pos = 0;
  const peek = (): number | undefined => tokens[pos];
  const take = (): number | undefined => tokens[pos++];
  const readQ = (d: number): number => (isQ(peek()) ? (take()! - Q_BASE) / (Q_BINS - 1) : d);
  const readP = (name: ParamName, d: number): number => fromUnit(name, readQ(toUnit(name, d)));
  const readConcept = (): string | null => {
    const t = peek();
    if (t !== undefined && t >= C_BASE && t < C_BASE + MAX_CONCEPTS) {
      pos++;
      return concepts[t - C_BASE] ?? null;
    }
    return null;
  };
  const isRole = (t: number | undefined): boolean => t !== undefined && TOK_ROLE.has(t);

  const parseNode = (depth: number, i: number): Record<string, unknown> | null => {
    const role = TOK_ROLE.get(take()!)!;
    let when = 'start';
    if (peek() === TOK.WHEN_END || peek() === TOK.WHEN_START) when = take() === TOK.WHEN_END ? 'end' : 'start';
    const n: Record<string, unknown> = { role, when, share: readQ(1), onset: readP('onset', 0) };
    const kids = (): unknown[] => {
      const out: unknown[] = [];
      while (isRole(peek())) {
        const c = parseNode(depth + 1, i);
        if (c && depth + 1 < SPELL_DEPTH && out.length < BRANCHING) out.push(c);
      }
      return out;
    };
    const channels = (mode: 'emit' | 'modify'): Channel[] => {
      const out: Channel[] = [];
      while (peek() === TOK.CHAN) {
        pos++;
        const concept = readConcept();
        let value = 1;
        if (mode === 'emit') {
          if (peek() === TOK.NEG || peek() === TOK.POS) value = take() === TOK.NEG ? -1 : 1;
        } else value = readP('strength', 0);
        const weight = readQ(0);
        if (concept) out.push({ concept, weight, value });
      }
      return out;
    };
    switch (role) {
      case 'emit':
        Object.assign(n, { duration: readP('duration', 0), radius: readP('radius', 1), coneCos: readP('coneCos', -1), falloff: readP('falloff', 1) });
        n.dir = [readP('dir', 0), readP('dir', 0), readP('dir', 0)];
        n.channels = channels('emit');
        break;
      case 'modify':
        Object.assign(n, { duration: readP('duration', 1), radius: readP('radius', 1), coneCos: readP('coneCos', -1) });
        n.channels = channels('modify');
        break;
      case 'carrier':
        Object.assign(n, {
          duration: readP('duration', 1), speed: readP('speed', 0), yaw: readP('yaw', 0), pitch: readP('pitch', 0), spread: readP('spread', 0),
          count: readP('count', 1), gravityScale: readP('gravityScale', 1), bodyRadius: readP('bodyRadius', 0.1),
        });
        n.children = kids();
        break;
      case 'react': {
        n.duration = readP('duration', 1);
        if (peek() === TOK.SENSE || peek() === TOK.PERIODIC) n.trigger = take() === TOK.SENSE ? 'sense' : 'periodic';
        if (peek() === TOK.NO_SENSOR) pos++;
        else n.sensor = readConcept();
        if (peek() === TOK.ABOVE || peek() === TOK.BELOW) n.polarity = take() === TOK.BELOW ? -1 : 1;
        Object.assign(n, { threshold: readP('threshold', 1), cooldown: readP('cooldown', 1), perFire: readP('perFire', 1), radius: readP('radius', 1), coneCos: readP('coneCos', -1) });
        n.children = kids();
        break;
      }
      case 'relay': {
        const targets: Array<{ spell: number; weight: number }> = [];
        while (peek() === TOK.TARGET) {
          pos++;
          const t = peek();
          if (t !== undefined && t >= T_BASE && t < VOCAB_SIZE) {
            pos++;
            targets.push({ spell: i + 1 + (t - T_BASE), weight: readQ(0) });
          }
        }
        n.targets = targets;
        break;
      }
    }
    // Skip anything unexpected up to this node's END (or a token that clearly belongs elsewhere).
    while (pos < tokens.length && peek() !== TOK.END && peek() !== TOK.END_SPELL && peek() !== TOK.SPELL && peek() !== TOK.EOS && !isRole(peek())) pos++;
    if (peek() === TOK.END) pos++;
    return n;
  };

  const spells: unknown[] = [];
  const entry: number[] = [];
  while (pos < tokens.length && spells.length < MAGIC_SPELLS) {
    const t = take();
    if (t === TOK.EOS) break;
    if (t !== TOK.SPELL) continue;
    const i = spells.length;
    entry.push(readQ(0));
    let join = 'each';
    if (peek() === TOK.ALL || peek() === TOK.EACH) join = take() === TOK.ALL ? 'all' : 'each';
    const window = readP('window', 1);
    const root = isRole(peek()) ? parseNode(0, i) : null;
    while (pos < tokens.length && peek() !== TOK.END_SPELL && peek() !== TOK.SPELL && peek() !== TOK.EOS) pos++;
    if (peek() === TOK.END_SPELL) pos++;
    spells.push({ root, join, window });
  }
  return canonicalizeMagic({ format: FORMAT, lexicon, entry, spells }, reg);
}
