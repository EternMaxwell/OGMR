/**
 * Fixed-shape tensor view of ONE SPELL: SLOTS x slot features + spell features (join, window).
 * The spell is the unit generative models work on; composing spells into a magic graph is not the
 * codec's business. decode() is TOTAL: any real vector (random, blended, crossed) yields a valid
 * canonical spell, whose relays are open ports for a magic to wire.
 *
 * Continuity principle: every discrete choice is an argmax times a confidence gate on energy,
 * gate = smoothstep(0, GATE_MARGIN, p1 - p2). Crossing a decision boundary passes through zero energy.
 */
import { clamp, logit, sigmoid, smoothstep, softmax, topMargin } from '../../util/math.ts';
import { canonicalizeSpell } from '../canonical.ts';
import {
  CHANNELS, GATE_MARGIN, RANGES, ROLES, SLOTS, WHENS, childSlot, fromUnit, hasChildSlots, toUnit, BRANCHING, type ParamName, type Role, type When,
} from '../spec.ts';
import type { Channel, Spell, SpellNode } from '../types.ts';
import type { ConceptSpace } from './descriptor.ts';

const CONF = 3;
const SIGN = 4;
const NEG = -30;

class Layout {
  size = 0;
  take(n = 1): number {
    const o = this.size;
    this.size += n;
    return o;
  }
}

export interface DecodeOptions {
  /** Confidence gates on energy (default true). `false` = hard argmax baseline, for ablations. */
  gates?: boolean;
}

const lg = (w: number): number => (w > 1e-13 ? Math.log(w) : NEG);
/**
 * Parameters live in a stretched logit space: the unit interval maps onto [EDGE, 1 - EDGE] before the
 * logit, and decoding clamps back. The ends of a range (speed 0, onset 0, no bounces: most defaults)
 * then sit at about +-4.6 rather than at an extreme, so a blend away from them moves roughly evenly
 * in value instead of staying pinned at the end, and they still decode exactly.
 */
const EDGE = 0.01;
const enc = (name: ParamName, v: number): number => logit(EDGE + (1 - 2 * EDGE) * toUnit(name, v));
const dec = (name: ParamName, x: number): number => fromUnit(name, clamp((sigmoid(x) - EDGE) / (1 - 2 * EDGE), 0, 1));

export class TensorCodec {
  readonly space: ConceptSpace;
  readonly slotSize: number;
  readonly size: number;
  private readonly f;
  private readonly g;

  constructor(space: ConceptSpace) {
    this.space = space;
    const D = space.dim;
    const L = new Layout();
    this.f = {
      role: L.take(ROLES.length), share: L.take(), sink: L.take(), onset: L.take(), when: L.take(WHENS.length), duration: L.take(),
      radius: L.take(), coneCos: L.take(), falloff: L.take(), dir: L.take(3), speed: L.take(), yaw: L.take(), pitch: L.take(),
      spread: L.take(), count: L.take(), gravityScale: L.take(), bodyRadius: L.take(), trigger: L.take(2), polarity: L.take(),
      threshold: L.take(), cooldown: L.take(), perFire: L.take(), sensor: L.take(D),
      ch: Array.from({ length: CHANNELS }, () => ({ desc: L.take(D), weight: L.take(), value: L.take() })),
      chSink: L.take(),
      growth: L.take(), bounces: L.take(), restitution: L.take(), pierce: L.take(), accel: L.take(), steer: L.take(), range: L.take(),
      seek: L.take(D), seekOn: L.take(),
      mods: Array.from({ length: CHANNELS }, () => ({ desc: L.take(D), weight: L.take(), value: L.take() })), modSink: L.take(),
      fan: L.take(), sweep: L.take(),
    };
    this.slotSize = L.size;
    const S = new Layout();
    S.take(SLOTS * this.slotSize);
    this.g = { join: S.take(2), window: S.take() };
    this.size = S.size;
  }

  private slot(s: number): number {
    return s * this.slotSize;
  }

  // ---- encode ----------------------------------------------------------------------------

  /** Encode one spell, written against `lexicon` (its concepts must be visible from there). */
  encode(input: Spell, lexicon: string): Float64Array {
    const sp = canonicalizeSpell(input, this.space.reg, lexicon);
    const x = new Float64Array(this.size);
    for (let s = 0; s < SLOTS; s++) this.setNull(x, this.slot(s));
    x[this.g.join] = sp.join === 'each' ? CONF : -CONF;
    x[this.g.join + 1] = -x[this.g.join]!;
    x[this.g.window] = enc('window', sp.window);
    if (sp.root) this.encNode(x, 0, sp.root);
    return x;
  }

  /**
   * An empty slot. Every field holds a value: the fields a node does not use hold the parameter's
   * default (and the default timing, trigger, polarity and no seek), so a blend between spells of
   * different roles moves from the default towards the other spell's value (a burst is a carrier that
   * does not fly), never from the middle of a range.
   */
  private setNull(x: Float64Array, o: number): void {
    const f = this.f;
    ROLES.forEach((_, r) => (x[o + f.role + r] = r === 0 ? CONF : -CONF));
    x[o + f.share] = NEG;
    for (const c of [...f.ch, ...f.mods]) x[o + c.weight] = NEG;
    const d = (name: ParamName, field: number): void => void (x[o + field] = enc(name, RANGES[name].def));
    d('onset', f.onset); d('duration', f.duration); d('radius', f.radius); d('coneCos', f.coneCos); d('falloff', f.falloff);
    for (let k = 0; k < 3; k++) d('dir', f.dir + k);
    d('speed', f.speed); d('yaw', f.yaw); d('pitch', f.pitch); d('spread', f.spread); d('count', f.count); d('gravityScale', f.gravityScale);
    d('bodyRadius', f.bodyRadius); d('threshold', f.threshold); d('cooldown', f.cooldown); d('perFire', f.perFire); d('growth', f.growth);
    d('bounces', f.bounces); d('restitution', f.restitution); d('pierce', f.pierce); d('accel', f.accel); d('steer', f.steer); d('range', f.range);
    d('fan', f.fan); d('sweep', f.sweep);
    WHENS.forEach((w, k) => (x[o + f.when + k] = w === 'start' ? CONF : -CONF));
    x[o + f.trigger] = CONF;
    x[o + f.trigger + 1] = -CONF;
    x[o + f.polarity] = SIGN;
    x[o + f.seekOn] = -CONF;
  }

  private encNode(x: Float64Array, slot: number, n: SpellNode): void {
    const o = this.slot(slot);
    const f = this.f;
    ROLES.forEach((r, k) => (x[o + f.role + k] = r === n.role ? CONF : -CONF));
    x[o + f.share] = slot === 0 ? 0 : lg(n.share);
    x[o + f.onset] = enc('onset', n.onset);
    WHENS.forEach((w, k) => (x[o + f.when + k] = w === n.when ? CONF : -CONF));
    const p = (name: ParamName, field: number, v: number): void => void (x[o + field] = enc(name, v));
    switch (n.role) {
      case 'emit':
        p('duration', f.duration, n.duration); p('radius', f.radius, n.radius); p('coneCos', f.coneCos, n.coneCos); p('falloff', f.falloff, n.falloff);
        n.dir.forEach((d, k) => p('dir', f.dir + k, d));
        p('growth', f.growth, n.growth);
        this.encChannels(x, o, n.channels, 'emit', this.f.ch, this.f.chSink);
        break;
      case 'modify':
        p('duration', f.duration, n.duration); p('radius', f.radius, n.radius); p('coneCos', f.coneCos, n.coneCos);
        this.encChannels(x, o, n.channels, 'modify', this.f.ch, this.f.chSink);
        break;
      case 'carrier':
        p('duration', f.duration, n.duration); p('speed', f.speed, n.speed); p('yaw', f.yaw, n.yaw); p('pitch', f.pitch, n.pitch);
        p('spread', f.spread, n.spread); p('count', f.count, n.count); p('gravityScale', f.gravityScale, n.gravityScale); p('bodyRadius', f.bodyRadius, n.bodyRadius);
        p('bounces', f.bounces, n.bounces); p('restitution', f.restitution, n.restitution); p('pierce', f.pierce, n.pierce);
        p('accel', f.accel, n.accel); p('steer', f.steer, n.steer); p('range', f.range, n.range); p('fan', f.fan, n.fan);
        x[o + f.seekOn] = n.seek ? CONF : -CONF;
        if (n.seek) x.set(this.space.descriptor(n.seek), o + f.seek);
        this.encChannels(x, o, n.modifiers, 'modify', this.f.mods, this.f.modSink);
        this.encChildren(x, slot, n.children);
        break;
      case 'react':
        p('duration', f.duration, n.duration); p('threshold', f.threshold, n.threshold); p('cooldown', f.cooldown, n.cooldown);
        p('perFire', f.perFire, n.perFire); p('radius', f.radius, n.radius); p('coneCos', f.coneCos, n.coneCos); p('sweep', f.sweep, n.sweep);
        x[o + f.trigger] = n.trigger === 'periodic' ? CONF : -CONF;
        x[o + f.trigger + 1] = -x[o + f.trigger]!;
        x[o + f.polarity] = n.polarity * SIGN;
        if (n.sensor) x.set(this.space.descriptor(n.sensor), o + f.sensor);
        this.encChildren(x, slot, n.children);
        break;
      case 'relay':
        break; // a port: its role, share, onset and timing are all it is
    }
  }

  private encChannels(x: Float64Array, o: number, chans: Channel[], mode: 'emit' | 'modify', fields: Array<{ desc: number; weight: number; value: number }>, sink: number): void {
    let used = 0;
    fields.forEach((c, k) => {
      const ch = chans[k];
      if (!ch) return;
      x.set(this.space.descriptor(ch.concept), o + c.desc);
      x[o + c.weight] = lg(ch.weight);
      x[o + c.value] = mode === 'emit' ? (ch.value < 0 ? -SIGN : SIGN) : Math.atanh(clamp(ch.value, -0.999999, 0.999999));
      used += ch.weight;
    });
    x[o + sink] = lg(1 - used);
  }

  private encChildren(x: Float64Array, slot: number, children: SpellNode[]): void {
    if (!hasChildSlots(slot)) return;
    let used = 0;
    children.slice(0, BRANCHING).forEach((c, k) => {
      this.encNode(x, childSlot(slot, k), c);
      used += c.share;
    });
    x[this.slot(slot) + this.f.sink] = lg(1 - used);
  }

  // ---- decode ----------------------------------------------------------------------------

  /** Decode any vector into a valid canonical spell written against `lexicon` (any lexicon of the root family). */
  decode(input: ArrayLike<number>, lexicon: string, opts: DecodeOptions = {}): Spell {
    const gates = opts.gates !== false;
    const x = Float64Array.from({ length: this.size }, (_, k) => {
      const v = input[k];
      return typeof v === 'number' && Number.isFinite(v) ? clamp(v, -1e6, 1e6) : 0;
    });
    const gate = (margin: number): number => (gates ? smoothstep(0, GATE_MARGIN, margin) : 1);
    const roleOf = (o: number): { role: Role; margin: number } => {
      const { index, margin } = topMargin(softmax(Array.from({ length: ROLES.length }, (_, r) => x[o + this.f.role + r]!)));
      return { role: ROLES[index]!, margin };
    };

    const decChannels = (o: number, mode: 'emit' | 'modify', fields = this.f.ch, sink = this.f.chSink): Channel[] => {
      const ws = softmax([...fields.map((c) => x[o + c.weight]!), x[o + sink]!]);
      const out: Channel[] = [];
      fields.forEach((c, k) => {
        const desc = x.subarray(o + c.desc, o + c.desc + this.space.dim);
        const v = x[o + c.value]!;
        if (mode === 'emit') {
          const s = Math.tanh(v);
          const sg = gate(Math.abs(s));
          // Match the channel's signed meaning: the value sign multiplies the anchor, and the pick's
          // sign is the decoded value (-1 only for signed quantities).
          for (const pk of this.space.decode(this.space.signed(desc, s >= 0 ? 1 : -1), lexicon, 'emit', !gates))
            out.push({ concept: pk.ref, weight: ws[k]! * pk.weight * sg, value: pk.sign });
        } else {
          for (const pk of this.space.decode(desc, lexicon, 'modify', !gates)) out.push({ concept: pk.ref, weight: ws[k]! * pk.weight, value: Math.tanh(v) * pk.sign });
        }
      });
      return out;
    };

    const decNode = (slot: number, parent: Role | null, share: number): SpellNode | null => {
      const o = this.slot(slot);
      const f = this.f;
      const { role, margin } = roleOf(o);
      if (role === 'null') return null;
      // Every slot's role is gated, the root's too: a change of role passes through zero energy, but
      // only where the role itself is in doubt.
      let g = gate(margin);
      let when: When = 'start';
      if (parent === 'carrier') {
        const w = topMargin(softmax(WHENS.map((_, k) => x[o + f.when + k]!)));
        when = WHENS[w.index]!;
        g *= gate(w.margin);
      }
      const d = (name: ParamName, field: number): number => dec(name, x[o + field]!);
      const children = (): SpellNode[] => {
        if (!hasChildSlots(slot)) return [];
        const ws = softmax([...Array.from({ length: BRANCHING }, (_, k) => x[this.slot(childSlot(slot, k)) + f.share]!), x[o + f.sink]!]);
        return Array.from({ length: BRANCHING }, (_, k) => decNode(childSlot(slot, k), role, ws[k]!)).filter((c): c is SpellNode => c !== null);
      };
      const base = { onset: d('onset', f.onset), when };
      switch (role) {
        case 'emit':
          return { role, share: share * g, ...base, duration: d('duration', f.duration), radius: d('radius', f.radius), coneCos: d('coneCos', f.coneCos),
            falloff: d('falloff', f.falloff), dir: [d('dir', f.dir), d('dir', f.dir + 1), d('dir', f.dir + 2)], growth: d('growth', f.growth), channels: decChannels(o, 'emit') };
        case 'modify':
          return { role, share: share * g, ...base, duration: d('duration', f.duration), radius: d('radius', f.radius), coneCos: d('coneCos', f.coneCos), channels: decChannels(o, 'modify') };
        case 'carrier': {
          // Seek target: a located concept, or the caster. Steering is gated by both confidences, so
          // switching target passes through zero steering.
          const so = sigmoid(x[o + f.seekOn]!);
          let steerGate = gate(Math.abs(2 * so - 1));
          let seek: string | null = null;
          if (so >= 0.5) {
            const picks = this.space.decode(x.subarray(o + f.seek, o + f.seek + this.space.dim), lexicon, 'seek', !gates);
            seek = picks[0]?.ref ?? null;
            steerGate *= picks[0] ? gate(picks[0].weight - (picks[1]?.weight ?? 0)) : 0;
          }
          return { role, share: share * g, ...base, duration: d('duration', f.duration), speed: d('speed', f.speed), yaw: d('yaw', f.yaw), pitch: d('pitch', f.pitch),
            spread: d('spread', f.spread), fan: d('fan', f.fan), count: d('count', f.count), gravityScale: d('gravityScale', f.gravityScale), bodyRadius: d('bodyRadius', f.bodyRadius),
            bounces: d('bounces', f.bounces), restitution: d('restitution', f.restitution), pierce: d('pierce', f.pierce), accel: d('accel', f.accel),
            steer: d('steer', f.steer) * steerGate, range: d('range', f.range), seek, modifiers: decChannels(o, 'modify', f.mods, f.modSink), children: children() };
        }
        case 'react': {
          const tp = softmax([x[o + f.trigger]!, x[o + f.trigger + 1]!]);
          const trigger = tp[1]! > tp[0]! ? 'sense' : 'periodic';
          g *= gate(Math.abs(tp[1]! - tp[0]!));
          const pt = Math.tanh(x[o + f.polarity]!);
          g *= gate(Math.abs(pt));
          let sensor: string | null = null;
          if (trigger === 'sense') {
            const picks = this.space.decode(x.subarray(o + f.sensor, o + f.sensor + this.space.dim), lexicon, 'sense', !gates);
            sensor = picks[0]?.ref ?? null;
            if (picks[0]) g *= gate(picks[0].weight - (picks[1]?.weight ?? 0));
          }
          return { role, share: share * g, ...base, duration: d('duration', f.duration), trigger, sensor, polarity: pt >= 0 ? 1 : -1,
            threshold: d('threshold', f.threshold), cooldown: d('cooldown', f.cooldown), perFire: d('perFire', f.perFire), sweep: d('sweep', f.sweep),
            radius: d('radius', f.radius), coneCos: d('coneCos', f.coneCos), children: children() };
        }
        case 'relay':
          return { role, share: share * g, ...base, port: -1 }; // ports are numbered by the canonicaliser
      }
    };

    // The root's share is always 1 (§5.2), so the root's own role gate scales what it passes on: an
    // emit's or modify's channels, a carrier's or react's children (and carrier modifiers).
    const fade = (n: SpellNode | null, g: number): SpellNode | null => {
      if (!n || g >= 1) return n;
      switch (n.role) {
        case 'emit':
        case 'modify':
          return { ...n, channels: n.channels.map((c) => ({ ...c, weight: c.weight * g })) } as SpellNode;
        case 'carrier':
          return { ...n, modifiers: n.modifiers.map((c) => ({ ...c, weight: c.weight * g })), children: n.children.map((c) => ({ ...c, share: c.share * g })) };
        case 'react':
          return { ...n, children: n.children.map((c) => ({ ...c, share: c.share * g })) };
        case 'relay':
          return n;
      }
    };
    const root = decNode(0, null, 1);
    const jp = softmax([x[this.g.join]!, x[this.g.join + 1]!]);
    const raw: Spell = { root: fade(root, root ? root.share : 1), join: jp[1]! > jp[0]! ? 'all' : 'each', window: dec('window', x[this.g.window]!) };
    return canonicalizeSpell(raw, this.space.reg, lexicon);
  }
}
