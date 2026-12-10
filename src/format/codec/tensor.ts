/**
 * Fixed-shape typed tensor codec (`ogmr-tensor/0.8` / Route 2 single-stage atomic Spell).
 *
 * Layout:
 * - 1 dedicated **Driver slot** (`null | propagate | gate`) — holds only control-driver fields
 *   (no signal `channels` waste).
 * - `SPELL_LEAVES` (4) dedicated **Leaf slots** (`null | emit | modulate | port`) — hold only
 *   leaf fields (`onset`, `duration`, `scope`, `channels`, `aspects`; no driver/gate waste).
 * - Compact routing block: `entry` (`1 driver + 4 leaves + 1 sink = 6` logits) + `driverEdges`
 *   (`4 leaves × 4 events + 1 outSink = 17` logits) — replacing the 120-logit arbitrary DAG matrix!
 *
 * Benefits:
 * - ~2× smaller tensor, 7× fewer routing edges, zero role collision between drivers and leaves.
 * - 0-driver spells (`heat burst`) and 1-driver spells (`heat bolt`) align their `emit` payloads
 *   in the exact same Leaf slots so latent `lerp` smoothly turns the Driver on/off without slot jumps.
 * - Absent routing logits use `EDGE_NEG = -15` for smooth PCA/MLP training (round-trip drift < 1e-5).
 */
import { clamp, logit, sigmoid, smoothstep, softmax, topMargin } from '../../util/math.ts';
import { canonicalizeSpell } from '../canonical.ts';
import {
  ASPECTS, CHANNELS, EDGE_NEG, EVENTS, GATE_MARGIN, RATIO_RANGES, SCOPE_PARAMS,
  SPELL_LEAVES, SPELL_NODES, isDriverRole, rangeFromUnit, rangeToUnit, type Range,
} from '../spec.ts';
import type { Channel, FlowEdge, FlowNode, GateNode, PropagateNode, ScopeUse, Spell } from '../types.ts';
import type { ConceptSpace } from './descriptor.ts';

const DRIVER_SLOT_ROLES = ['null', 'propagate', 'gate'] as const;
const LEAF_SLOT_ROLES = ['null', 'emit', 'modulate', 'port'] as const;

const CONF = 3;
const SIGN = 4;
const NEG = -30;
const EDGE = 0.01;

class Layout {
  size = 0;
  take(n = 1): number {
    const o = this.size;
    this.size += n;
    return o;
  }
}

export interface DecodeOptions {
  /** Confidence gates on flux (default true). `false` = hard argmax baseline for ablations. */
  gates?: boolean;
}

const lg = (w: number): number => (w > 1e-13 ? Math.log(w) : NEG);
const elg = (w: number): number => (w > 1e-6 ? Math.max(EDGE_NEG, Math.log(w)) : EDGE_NEG);
const finiteArg = (v: unknown, d: number): number => (typeof v === 'number' && Number.isFinite(v) ? v : d);
const encU = (u: number): number => logit(EDGE + (1 - 2 * EDGE) * clamp(u, 0, 1));
const decU = (x: number): number => clamp((sigmoid(x) - EDGE) / (1 - 2 * EDGE), 0, 1);
const encR = (r: Range, v: number): number => encU(rangeToUnit(r, v));
const decR = (r: Range, x: number): number => rangeFromUnit(r, decU(x));

interface ChannelSlots {
  desc: number;
  weight: number;
  value: number;
}

export class TensorCodec {
  readonly space: ConceptSpace;
  readonly driverSize: number;
  readonly leafBase: number;
  readonly leafSize: number;
  readonly entryOff: number;
  readonly entrySinkOff: number;
  readonly edgeOff: number;
  readonly edgeSinkOff: number;
  readonly size: number;

  private readonly df: {
    role: number;
    onset: number;
    duration: number;
    count: number;
    perContact: number;
    trigger: number;
    polarity: number;
    threshold: number;
    cooldown: number;
    perFire: number;
    sensor: number;
    scope: number;
    scopeOn: number;
    scopeArgs: number;
    mods: ChannelSlots[];
    modSink: number;
  };

  private readonly lf: {
    role: number;
    onset: number;
    duration: number;
    scope: number;
    scopeOn: number;
    scopeArgs: number;
    ch: ChannelSlots[];
    chSink: number;
    aspects: ChannelSlots[];
    aspectSink: number;
  };

  constructor(space: ConceptSpace) {
    this.space = space;
    const D = space.dim;

    // 1. Driver slot fields (propagate | gate only — zero signal channels)
    const DL = new Layout();
    this.df = {
      role: DL.take(DRIVER_SLOT_ROLES.length),
      onset: DL.take(),
      duration: DL.take(),
      count: DL.take(),
      perContact: DL.take(),
      trigger: DL.take(2),
      polarity: DL.take(),
      threshold: DL.take(),
      cooldown: DL.take(),
      perFire: DL.take(),
      sensor: DL.take(D),
      scope: DL.take(D),
      scopeOn: DL.take(),
      scopeArgs: DL.take(SCOPE_PARAMS),
      mods: Array.from({ length: ASPECTS }, () => ({ desc: DL.take(D), weight: DL.take(), value: DL.take() })),
      modSink: DL.take(),
    };
    this.driverSize = DL.size;

    // 2. Leaf slot fields (emit | modulate | port only — zero driver/gate fields)
    const LL = new Layout();
    this.lf = {
      role: LL.take(LEAF_SLOT_ROLES.length),
      onset: LL.take(),
      duration: LL.take(),
      scope: LL.take(D),
      scopeOn: LL.take(),
      scopeArgs: LL.take(SCOPE_PARAMS),
      ch: Array.from({ length: CHANNELS }, () => ({ desc: LL.take(D), weight: LL.take(), value: LL.take() })),
      chSink: LL.take(),
      aspects: Array.from({ length: ASPECTS }, () => ({ desc: LL.take(D), weight: LL.take(), value: LL.take() })),
      aspectSink: LL.take(),
    };
    this.leafSize = LL.size;

    // 3. Full Spell vector: [Driver (1)] [Leaves (4)] [Entry (1+4+1)] [Driver->Leaf Edges (4×4+1)]
    const S = new Layout();
    S.take(this.driverSize);
    this.leafBase = S.take(SPELL_LEAVES * this.leafSize);
    this.entryOff = S.take(SPELL_NODES);
    this.entrySinkOff = S.take();
    this.edgeOff = S.take(SPELL_LEAVES * EVENTS.length);
    this.edgeSinkOff = S.take();
    this.size = S.size;
  }

  leafOffset(leafIdx: number): number {
    return this.leafBase + leafIdx * this.leafSize;
  }

  /** Encode one single-stage Spell written against `lexicon`. */
  encode(input: Spell, lexicon: string): Float64Array {
    const sp = canonicalizeSpell(input, this.space.reg, lexicon);
    const ranges = this.space.reg.rangesOf(lexicon);
    const x = new Float64Array(this.size);

    this.setNullDriver(x, ranges);
    for (let k = 0; k < SPELL_LEAVES; k++) this.setNullLeaf(x, this.leafOffset(k), ranges);

    const hasDriver = sp.nodes.length > 0 && isDriverRole(sp.nodes[0]!.role);
    const leafStart = hasDriver ? 1 : 0;

    // Entry logits: index 0 = driver, indices 1..SPELL_LEAVES = leaves 0..3
    let esum = 0;
    const drvEntry = hasDriver ? (sp.entry[0] ?? 0) : 0;
    x[this.entryOff] = elg(drvEntry);
    esum += drvEntry;
    for (let k = 0; k < SPELL_LEAVES; k++) {
      const ni = leafStart + k;
      const w = ni < sp.nodes.length ? (sp.entry[ni] ?? 0) : 0;
      x[this.entryOff + 1 + k] = elg(w);
      esum += w;
    }
    x[this.entrySinkOff] = elg(Math.max(0, 1 - esum));

    // Driver -> Leaf edge logits (16 edges + 1 outSink)
    for (let k = 0; k < SPELL_LEAVES * EVENTS.length; k++) x[this.edgeOff + k] = EDGE_NEG;
    let outSum = 0;
    if (hasDriver) {
      for (const e of sp.edges) {
        if (e.from !== 0 || e.weight <= 0) continue;
        const leafIdx = e.to - 1;
        if (leafIdx < 0 || leafIdx >= SPELL_LEAVES) continue;
        const ev = EVENTS.indexOf(e.event);
        x[this.edgeOff + leafIdx * EVENTS.length + ev] = elg(e.weight);
        outSum += e.weight;
      }
    }
    x[this.edgeSinkOff] = elg(Math.max(0, 1 - outSum));

    // Encode Driver (if present) and Leaves
    if (hasDriver) this.encDriver(x, sp.nodes[0] as PropagateNode | GateNode, lexicon, ranges);
    for (let k = 0; k < SPELL_LEAVES && leafStart + k < sp.nodes.length; k++) {
      this.encLeaf(x, this.leafOffset(k), sp.nodes[leafStart + k]!, ranges);
    }
    return x;
  }

  private setNullDriver(x: Float64Array, ranges: ReturnType<ConceptSpace['reg']['rangesOf']>): void {
    const f = this.df;
    DRIVER_SLOT_ROLES.forEach((_, r) => (x[f.role + r] = r === 0 ? CONF : -CONF));
    for (const c of f.mods) x[c.weight] = NEG;
    x[f.modSink] = 0;
    x[f.onset] = encR(ranges.onset, ranges.onset.default);
    x[f.duration] = encR(ranges.duration, ranges.duration.default);
    x[f.count] = encR(ranges.count, ranges.count.default);
    x[f.perContact] = encR(RATIO_RANGES.perContact, RATIO_RANGES.perContact.default);
    x[f.threshold] = encR(ranges.threshold, ranges.threshold.default);
    x[f.cooldown] = encR(ranges.cooldown, ranges.cooldown.default);
    x[f.perFire] = encR(RATIO_RANGES.perFire, RATIO_RANGES.perFire.default);
    x[f.trigger] = CONF;
    x[f.trigger + 1] = -CONF;
    x[f.polarity] = SIGN;
    x[f.scopeOn] = -CONF;
  }

  private setNullLeaf(x: Float64Array, o: number, ranges: ReturnType<ConceptSpace['reg']['rangesOf']>): void {
    const f = this.lf;
    LEAF_SLOT_ROLES.forEach((_, r) => (x[o + f.role + r] = r === 0 ? CONF : -CONF));
    for (const c of [...f.ch, ...f.aspects]) x[o + c.weight] = NEG;
    x[o + f.chSink] = 0;
    x[o + f.aspectSink] = 0;
    x[o + f.onset] = encR(ranges.onset, ranges.onset.default);
    x[o + f.duration] = encR(ranges.duration, ranges.duration.default);
    x[o + f.scopeOn] = -CONF;
  }

  private encScope(x: Float64Array, o: number, scopeOff: number, scopeOnOff: number, argsOff: number, s: ScopeUse | undefined): void {
    x[o + scopeOnOff] = s ? CONF : -CONF;
    if (!s) return;
    x.set(this.space.descriptor(s.concept), o + scopeOff);
    const ps = this.space.reg.scopeParams(s.concept);
    ps.slice(0, SCOPE_PARAMS).forEach(([k, r], i) => {
      x[o + argsOff + i] = encR(r, finiteArg(s.args[k], r.default));
    });
  }

  private encChannels(
    x: Float64Array,
    o: number,
    cs: readonly Channel[],
    mode: 'emit' | 'modulate',
    slots: readonly ChannelSlots[],
    sink: number,
  ): void {
    let used = 0;
    cs.slice(0, slots.length).forEach((ch, k) => {
      const s = slots[k]!;
      x.set(this.space.descriptor(ch.concept), o + s.desc);
      x[o + s.weight] = lg(ch.weight);
      x[o + s.value] = mode === 'emit' ? (ch.value < 0 ? -SIGN : SIGN) : Math.atanh(clamp(ch.value, -0.999999, 0.999999));
      used += ch.weight;
    });
    x[o + sink] = lg(Math.max(0, 1 - used));
  }

  private encDriver(
    x: Float64Array,
    n: PropagateNode | GateNode,
    lexicon: string,
    ranges: ReturnType<ConceptSpace['reg']['rangesOf']>,
  ): void {
    const f = this.df;
    DRIVER_SLOT_ROLES.forEach((r, k) => (x[f.role + k] = r === n.role ? CONF : -CONF));
    x[f.onset] = encR(ranges.onset, n.onset);
    x[f.duration] = encR(ranges.duration, n.duration);
    this.encScope(x, 0, f.scope, f.scopeOn, f.scopeArgs, n.scope);
    if (n.role === 'propagate') {
      x[f.count] = encR(ranges.count, n.count);
      x[f.perContact] = encR(RATIO_RANGES.perContact, n.perContact);
      this.encChannels(x, 0, n.modifiers, 'modulate', f.mods, f.modSink);
    } else {
      x[f.trigger] = n.trigger === 'periodic' ? CONF : -CONF;
      x[f.trigger + 1] = -x[f.trigger]!;
      x[f.polarity] = n.polarity * SIGN;
      const thRange = this.space.reg.thresholdRange(lexicon, n.sensor);
      x[f.threshold] = encR(thRange, n.threshold);
      x[f.cooldown] = encR(ranges.cooldown, n.cooldown);
      x[f.perFire] = encR(RATIO_RANGES.perFire, n.perFire);
      if (n.sensor) x.set(this.space.descriptor(n.sensor), f.sensor);
      this.encChannels(x, 0, n.aspects, 'modulate', f.mods, f.modSink);
    }
  }

  private encLeaf(
    x: Float64Array,
    o: number,
    n: FlowNode,
    ranges: ReturnType<ConceptSpace['reg']['rangesOf']>,
  ): void {
    const f = this.lf;
    LEAF_SLOT_ROLES.forEach((r, k) => (x[o + f.role + k] = r === n.role ? CONF : -CONF));
    x[o + f.onset] = encR(ranges.onset, n.onset);
    if (n.role === 'emit') {
      x[o + f.duration] = encR(ranges.duration, n.duration);
      this.encScope(x, o, f.scope, f.scopeOn, f.scopeArgs, n.scope);
      this.encChannels(x, o, n.channels, 'emit', f.ch, f.chSink);
      this.encChannels(x, o, n.aspects, 'modulate', f.aspects, f.aspectSink);
    } else if (n.role === 'modulate') {
      x[o + f.duration] = encR(ranges.duration, n.duration);
      this.encScope(x, o, f.scope, f.scopeOn, f.scopeArgs, n.scope);
      this.encChannels(x, o, n.channels, 'modulate', f.ch, f.chSink);
    }
  }

  /** Total decoder: any real vector yields a valid canonical single-stage Spell written against `lexicon`. */
  decode(input: ArrayLike<number>, lexicon: string, opts: DecodeOptions = {}): Spell {
    const gates = opts.gates !== false;
    const ranges = this.space.reg.rangesOf(lexicon);
    const x = Float64Array.from({ length: this.size }, (_, k) => {
      const v = input[k];
      return typeof v === 'number' && Number.isFinite(v) ? clamp(v, -1e6, 1e6) : 0;
    });
    const gate = (margin: number): number => (gates ? smoothstep(0, GATE_MARGIN, margin) : 1);

    const decChannels = (
      o: number,
      mode: 'emit' | 'modulate',
      slots: readonly ChannelSlots[],
      sink: number,
    ): Channel[] => {
      const ws = softmax([...slots.map((c) => x[o + c.weight]!), x[o + sink]!]);
      const out: Channel[] = [];
      slots.forEach((c, k) => {
        const w = ws[k]!;
        if (w < 1e-6) return;
        const desc = x.subarray(o + c.desc, o + c.desc + this.space.dim);
        if (mode === 'emit') {
          const s = Math.tanh(x[o + c.value]!);
          const sg: 1 | -1 = s < 0 ? -1 : 1;
          const g = gate(Math.abs(s));
          for (const pk of this.space.decode(this.space.signed(desc, sg), lexicon, 'emit', !gates)) {
            const cw = w * pk.weight * g;
            if (cw > 1e-6) out.push({ concept: pk.ref, weight: cw, value: pk.sign });
          }
        } else {
          const str = Math.tanh(x[o + c.value]!);
          for (const pk of this.space.decode(desc, lexicon, 'modulate', !gates)) {
            const cw = w * pk.weight;
            if (cw > 1e-6) out.push({ concept: pk.ref, weight: cw, value: str * pk.sign });
          }
        }
      });
      return out;
    };

    const decScope = (o: number, scopeOff: number, scopeOnOff: number, argsOff: number): ScopeUse | undefined => {
      if (sigmoid(x[o + scopeOnOff]!) < 0.5) return undefined;
      const pk = this.space.decode(x.subarray(o + scopeOff, o + scopeOff + this.space.dim), lexicon, 'scope', !gates)[0];
      if (!pk) return undefined;
      const args: Record<string, number> = {};
      this.space.reg
        .scopeParams(pk.ref)
        .slice(0, SCOPE_PARAMS)
        .forEach(([k, r], i) => {
          args[k] = decR(r, x[o + argsOff + i]!);
        });
      return { concept: pk.ref, args };
    };

    // 1. Decode Driver slot (0)
    const df = this.df;
    let driverNode: PropagateNode | GateNode | null = null;
    let driverGate = 0;
    {
      const r = topMargin(softmax(Array.from(x.subarray(df.role, df.role + DRIVER_SLOT_ROLES.length))));
      const role = DRIVER_SLOT_ROLES[r.index]!;
      if (role !== 'null') {
        let g = gate(r.margin);
        const onset = decR(ranges.onset, x[df.onset]!);
        const duration = decR(ranges.duration, x[df.duration]!);
        const scope = decScope(0, df.scope, df.scopeOn, df.scopeArgs);
        if (role === 'propagate') {
          driverNode = {
            role: 'propagate',
            onset,
            duration,
            count: decR(ranges.count, x[df.count]!),
            perContact: decR(RATIO_RANGES.perContact, x[df.perContact]!),
            ...(scope ? { scope } : {}),
            modifiers: decChannels(0, 'modulate', df.mods, df.modSink),
          };
        } else {
          const tp = softmax([x[df.trigger]!, x[df.trigger + 1]!]);
          const trigger: 'periodic' | 'sense' = tp[1]! > tp[0]! ? 'sense' : 'periodic';
          g *= gate(Math.abs(tp[1]! - tp[0]!));
          const pol = Math.tanh(x[df.polarity]!);
          g *= gate(Math.abs(pol));
          let sensor: string | null = null;
          if (trigger === 'sense') {
            const picks = this.space.decode(x.subarray(df.sensor, df.sensor + this.space.dim), lexicon, 'sense', !gates);
            sensor = picks[0]?.ref ?? null;
            g *= gate((picks[0]?.weight ?? 0) - (picks[1]?.weight ?? 0));
          }
          const thRange = this.space.reg.thresholdRange(lexicon, sensor);
          driverNode = {
            role: 'gate',
            onset,
            duration,
            trigger,
            sensor,
            polarity: pol < 0 ? -1 : 1,
            threshold: decR(thRange, x[df.threshold]!),
            cooldown: decR(ranges.cooldown, x[df.cooldown]!),
            perFire: decR(RATIO_RANGES.perFire, x[df.perFire]!),
            ...(scope ? { scope } : {}),
            aspects: decChannels(0, 'modulate', df.mods, df.modSink),
          };
        }
        driverGate = g;
      }
    }

    // 2. Decode Leaf slots (0..SPELL_LEAVES-1)
    const lf = this.lf;
    const leafNodes: Array<FlowNode | null> = Array.from({ length: SPELL_LEAVES }, () => null);
    const leafGates = Array.from({ length: SPELL_LEAVES }, () => 0);
    let portSeq = 0;
    for (let k = 0; k < SPELL_LEAVES; k++) {
      const o = this.leafOffset(k);
      const r = topMargin(softmax(Array.from(x.subarray(o + lf.role, o + lf.role + LEAF_SLOT_ROLES.length))));
      const role = LEAF_SLOT_ROLES[r.index]!;
      if (role === 'null') continue;
      const g = gate(r.margin);
      const onset = decR(ranges.onset, x[o + lf.onset]!);
      if (role === 'emit') {
        const scope = decScope(o, lf.scope, lf.scopeOn, lf.scopeArgs);
        leafNodes[k] = {
          role: 'emit',
          onset,
          duration: decR(ranges.duration, x[o + lf.duration]!),
          ...(scope ? { scope } : {}),
          channels: decChannels(o, 'emit', lf.ch, lf.chSink),
          aspects: decChannels(o, 'modulate', lf.aspects, lf.aspectSink),
        };
      } else if (role === 'modulate') {
        const scope = decScope(o, lf.scope, lf.scopeOn, lf.scopeArgs);
        leafNodes[k] = {
          role: 'modulate',
          onset,
          duration: decR(ranges.duration, x[o + lf.duration]!),
          ...(scope ? { scope } : {}),
          channels: decChannels(o, 'modulate', lf.ch, lf.chSink),
        };
      } else {
        leafNodes[k] = { role: 'port', onset, port: portSeq++ };
      }
      leafGates[k] = g;
    }

    // 3. Compact live slots and scale incoming routing weights by target gates
    const rawEntry = softmax(Array.from(x.subarray(this.entryOff, this.entryOff + SPELL_NODES + 1)));
    const denseNodes: FlowNode[] = [];
    const denseEntry: number[] = [];
    const driverDense = driverNode && driverGate > 1e-9 ? 0 : -1;
    if (driverDense === 0) {
      denseNodes.push(driverNode!);
      denseEntry.push(rawEntry[0]! * driverGate);
    }

    const leafToDense = new Map<number, number>();
    for (let k = 0; k < SPELL_LEAVES; k++) {
      if (!leafNodes[k] || leafGates[k]! <= 1e-9) continue;
      leafToDense.set(k, denseNodes.length);
      denseNodes.push(leafNodes[k]!);
      denseEntry.push(rawEntry[1 + k]! * leafGates[k]!);
    }

    const edges: FlowEdge[] = [];
    if (driverDense === 0 && driverNode) {
      const ws = softmax(Array.from(x.subarray(this.edgeOff, this.edgeOff + SPELL_LEAVES * EVENTS.length + 1)));
      for (let k = 0; k < SPELL_LEAVES; k++) {
        const dt = leafToDense.get(k);
        if (dt === undefined) continue;
        if (driverNode.role === 'gate') {
          const w = ws[k * EVENTS.length]! * leafGates[k]!;
          if (w > 1e-6) edges.push({ from: 0, event: 'start', to: dt, weight: w });
        } else {
          for (let ev = 0; ev < EVENTS.length; ev++) {
            const w = ws[k * EVENTS.length + ev]! * leafGates[k]!;
            if (w > 1e-6) edges.push({ from: 0, event: EVENTS[ev]!, to: dt, weight: w });
          }
        }
      }
    }

    return canonicalizeSpell({ nodes: denseNodes, entry: denseEntry, edges }, this.space.reg, lexicon);
  }
}
