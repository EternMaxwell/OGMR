/** Small authoring helpers that fill spec defaults. Output still goes through projection. */
import { FORMAT } from './spec.ts';
import type { Binding, CarrierNode, Channel, ConceptRef, EmitNode, MacroCall, Magic, ModifyNode, ReactNode, RelayNode, Spell, SpellNode } from './types.ts';

type Opt<T, K extends keyof T> = Partial<Omit<T, 'role'>> & Pick<T, K>;

export const ch = (concept: ConceptRef, weight: number, value = 1): Channel => ({ concept, weight, value });

export const emit = (o: Opt<EmitNode, 'channels'>): EmitNode => ({
  role: 'emit', share: 1, onset: 0, when: 'start', duration: 0, radius: 1, coneCos: -1, falloff: 1, dir: [0, 0, 0], growth: 1, ...o,
});

export const modify = (o: Opt<ModifyNode, 'channels'>): ModifyNode => ({
  role: 'modify', share: 1, onset: 0, when: 'start', duration: 1, radius: 1, coneCos: -1, ...o,
});

export const carrier = (o: Opt<CarrierNode, 'children'>): CarrierNode => ({
  role: 'carrier', share: 1, onset: 0, when: 'start', duration: 1, speed: 0, yaw: 0, pitch: 0, spread: 0, count: 1, gravityScale: 1, bodyRadius: 0.1,
  fan: 0, bounces: 0, restitution: 1, pierce: 0, accel: 0, steer: 0, range: 10, seek: null, modifiers: [], ...o,
});

export const react = (o: Opt<ReactNode, 'children'>): ReactNode => ({
  role: 'react', share: 1, onset: 0, when: 'start', duration: 1, trigger: 'periodic', sensor: null, polarity: 1, threshold: 1, cooldown: 1, perFire: 1, sweep: 0, radius: 1, coneCos: -1, ...o,
});

export const relay = (targets: RelayNode['targets'], o: Partial<Omit<RelayNode, 'role' | 'targets'>> = {}): RelayNode => ({
  role: 'relay', share: 1, onset: 0, when: 'start', targets, ...o,
});

export const spell = (root: SpellNode | null, o: Partial<Omit<Spell, 'root'>> = {}): Spell => ({ root, join: 'each', window: 1, ...o });

export const magic = (lexicon: string, spells: Spell[], entry?: number[]): Magic => ({
  format: FORMAT,
  lexicon,
  entry: entry ?? spells.map((_, i) => (i === 0 ? 1 : 0)),
  spells,
});

/** A macro call (R8). Projection expands it; `args` are literals in a magic, Bindings inside a macro body. */
export const call = (
  macroRef: string,
  args: MacroCall['args'] = {},
  o: { share?: number | Binding; onset?: number | Binding; when?: 'start' | 'end' } = {},
): MacroCall => ({ role: 'macro', macro: macroRef, args, ...o });

/** A parameter binding inside a macro body: the field becomes scale x value + offset. */
export const param = (name: string, scale = 1, offset = 0): Binding => (scale === 1 && offset === 0 ? { param: name } : { param: name, scale, offset });
