/**
 * Fixed-shape tensor view of a magic: MAGIC_SPELLS x (SLOTS x slot features + spell features) + 1.
 * decode() is TOTAL: any real vector (random, blended, crossed) yields a valid canonical magic.
 *
 * Continuity principle: every discrete choice is an argmax times a confidence gate on energy,
 * gate = smoothstep(0, GATE_MARGIN, p1 - p2). Crossing a decision boundary passes through zero energy.
 */
import { clamp, logit, sigmoid, smoothstep, softmax, topMargin } from '../../util/math.ts';
import { canonicalizeMagic } from '../canonical.ts';
import {
  CHANNELS, FORMAT, GATE_MARGIN, MAGIC_SPELLS, ROLES, SLOTS, WHENS, childSlot, fromUnit, hasChildSlots, toUnit, BRANCHING, type ParamName, type Role, type When,
} from '../spec.ts';
import type { Channel, Magic, SpellNode } from '../types.ts';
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
const enc = (name: ParamName, v: number): number => logit(clamp(toUnit(name, v), 1e-6, 1 - 1e-6));
const dec = (name: ParamName, x: number): number => fromUnit(name, sigmoid(x));

export class TensorCodec {
  readonly space: ConceptSpace;
  readonly slotSize: number;
  readonly spellSize: number;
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
      chSink: L.take(), relay: L.take(MAGIC_SPELLS - 1), relaySink: L.take(),
      growth: L.take(), bounces: L.take(), restitution: L.take(), pierce: L.take(), accel: L.take(), steer: L.take(), range: L.take(),
      seek: L.take(D), seekOn: L.take(),
      mods: Array.from({ length: CHANNELS }, () => ({ desc: L.take(D), weight: L.take(), value: L.take() })), modSink: L.take(),
      fan: L.take(), sweep: L.take(),
    };
    this.slotSize = L.size;
    const S = new Layout();
    S.take(SLOTS * this.slotSize);
    this.g = { entry: S.take(), join: S.take(2), window: S.take() };
    this.spellSize = S.size;
    this.size = MAGIC_SPELLS * this.spellSize + 1;
  }

  private slot(i: number, s: number): number {
    return i * this.spellSize + s * this.slotSize;
  }

  // ---- encode ----------------------------------------------------------------------------

  encode(input: Magic): Float64Array {
    const m = canonicalizeMagic(input, this.space.reg);
    const x = new Float64Array(this.size);
    for (let i = 0; i < MAGIC_SPELLS; i++) {
      for (let s = 0; s < SLOTS; s++) this.setNull(x, this.slot(i, s));
      const b = i * this.spellSize;
      x[b + this.g.entry] = NEG;
      x[b + this.g.join] = CONF;
      x[b + this.g.join + 1] = -CONF;
      x[b + this.g.window] = enc('window', 1);
    }
    let used = 0;
    m.spells.slice(0, MAGIC_SPELLS).forEach((sp, i) => {
      const b = i * this.spellSize;
      x[b + this.g.entry] = lg(m.entry[i] ?? 0);
      used += m.entry[i] ?? 0;
      x[b + this.g.join] = sp.join === 'each' ? CONF : -CONF;
      x[b + this.g.join + 1] = -x[b + this.g.join]!;
      x[b + this.g.window] = enc('window', sp.window);
      if (sp.root) this.encNode(x, i, 0, sp.root);
    });
    x[this.size - 1] = lg(1 - used);
    return x;
  }

  private setNull(x: Float64Array, o: number): void {
    ROLES.forEach((_, r) => (x[o + this.f.role + r] = r === 0 ? CONF : -CONF));
    x[o + this.f.share] = NEG;
    for (const c of [...this.f.ch, ...this.f.mods]) x[o + c.weight] = NEG;
    for (let k = 0; k < MAGIC_SPELLS - 1; k++) x[o + this.f.relay + k] = NEG;
  }

  private encNode(x: Float64Array, i: number, slot: number, n: SpellNode): void {
    const o = this.slot(i, slot);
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
        this.encChildren(x, i, slot, n.children);
        break;
      case 'react':
        p('duration', f.duration, n.duration); p('threshold', f.threshold, n.threshold); p('cooldown', f.cooldown, n.cooldown);
        p('perFire', f.perFire, n.perFire); p('radius', f.radius, n.radius); p('coneCos', f.coneCos, n.coneCos); p('sweep', f.sweep, n.sweep);
        x[o + f.trigger] = n.trigger === 'periodic' ? CONF : -CONF;
        x[o + f.trigger + 1] = -x[o + f.trigger]!;
        x[o + f.polarity] = n.polarity * SIGN;
        if (n.sensor) x.set(this.space.descriptor(n.sensor), o + f.sensor);
        this.encChildren(x, i, slot, n.children);
        break;
      case 'relay': {
        let used = 0;
        for (const t of n.targets) {
          const k = t.spell - i;
          if (k >= 1 && k < MAGIC_SPELLS) {
            x[o + f.relay + k - 1] = lg(t.weight);
            used += t.weight;
          }
        }
        x[o + f.relaySink] = lg(1 - used);
        break;
      }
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

  private encChildren(x: Float64Array, i: number, slot: number, children: SpellNode[]): void {
    if (!hasChildSlots(slot)) return;
    let used = 0;
    children.slice(0, BRANCHING).forEach((c, k) => {
      this.encNode(x, i, childSlot(slot, k), c);
      used += c.share;
    });
    x[this.slot(i, slot) + this.f.sink] = lg(1 - used);
  }

  // ---- decode ----------------------------------------------------------------------------

  decode(input: ArrayLike<number>, lexicon: string, opts: DecodeOptions = {}): Magic {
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
    // Pre-pass: spell-level gates (root role confidence, join confidence) feed entry and relay weights.
    const rootGate: number[] = [];
    const joinGate: number[] = [];
    const joins: Array<'each' | 'all'> = [];
    for (let i = 0; i < MAGIC_SPELLS; i++) {
      const r = roleOf(this.slot(i, 0));
      rootGate.push(r.role === 'null' ? 0 : gate(r.margin));
      const b = i * this.spellSize + this.g.join;
      const jp = softmax([x[b]!, x[b + 1]!]);
      joins.push(jp[1]! > jp[0]! ? 'all' : 'each');
      joinGate.push(gate(Math.abs(jp[1]! - jp[0]!)));
    }
    const entryP = softmax([...Array.from({ length: MAGIC_SPELLS }, (_, i) => x[i * this.spellSize + this.g.entry]!), x[this.size - 1]!]);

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

    const decNode = (i: number, slot: number, parent: Role | null, share: number): SpellNode | null => {
      const o = this.slot(i, slot);
      const f = this.f;
      const { role, margin } = roleOf(o);
      if (role === 'null') return null;
      let g = slot === 0 ? 1 : gate(margin);
      let when: When = 'start';
      if (parent === 'carrier') {
        const w = topMargin(softmax(WHENS.map((_, k) => x[o + f.when + k]!)));
        when = WHENS[w.index]!;
        g *= gate(w.margin);
      }
      const d = (name: ParamName, field: number): number => dec(name, x[o + field]!);
      const children = (): SpellNode[] => {
        if (!hasChildSlots(slot)) return [];
        const ws = softmax([...Array.from({ length: BRANCHING }, (_, k) => x[this.slot(i, childSlot(slot, k)) + f.share]!), x[o + f.sink]!]);
        return Array.from({ length: BRANCHING }, (_, k) => decNode(i, childSlot(slot, k), role, ws[k]!)).filter((c): c is SpellNode => c !== null);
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
        case 'relay': {
          const ws = softmax([...Array.from({ length: MAGIC_SPELLS - 1 }, (_, k) => x[o + f.relay + k]!), x[o + f.relaySink]!]);
          const targets: Array<{ spell: number; weight: number }> = [];
          for (let k = 1; k < MAGIC_SPELLS; k++) {
            const j = i + k;
            if (j < MAGIC_SPELLS) targets.push({ spell: j, weight: ws[k - 1]! * rootGate[j]! * joinGate[j]! });
          }
          return { role, share: share * g, ...base, targets };
        }
      }
    };

    const spells = Array.from({ length: MAGIC_SPELLS }, (_, i) => ({
      root: decNode(i, 0, null, 1),
      join: joins[i]!,
      window: dec('window', x[i * this.spellSize + this.g.window]!),
    }));
    const raw = { format: FORMAT, lexicon, entry: spells.map((_, i) => entryP[i]! * rootGate[i]!), spells };
    return canonicalizeMagic(raw, this.space.reg);
  }
}
