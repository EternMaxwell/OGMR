/**
 * Everything the interactive OGMR Studio & Overview can load (~485 playable presets):
 * - Complete Noita Arsenal: 373 single-spell presets (364/364 = 100% expressible + 9 Greek/Dup)
 *   across all 8 Noita wiki types + 16 Multi-Spell Noita God-Wands = 389 Noita presets
 * - Gallery use cases (spatial, 0013 shaped/DAG, 0D social, 0D occult)
 * - Deck-wand compiled magics (28 wands + 105 clickable deck cards)
 * - Composed magics (shared defs, join: all, cross-family bridges, 3-family chain)
 * - Tensor-space blends & Fixture magics
 */
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { pin, single } from '../src/format/compose.ts';
import type { Magic } from '../src/format/types.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { bloodlineHex, converge, firebolt, frostNova, phased, rumorWave, threeWorldChain, voxelBlast, ward } from '../fixtures/spells.ts';
import { PAIRS } from '../bench/fusion.ts';
import { COMPOSED, composedMagic } from '../examples/composed.ts';
import { GALLERY } from '../examples/gallery.ts';
import { NOITA_PRESETS, type NoitaGroup } from '../examples/noita.ts';
import { CARDS, compileWand } from '../examples/wand/compiler.ts';
import { WANDS } from '../examples/wand/wands.ts';
import { auditImplementation } from '../studies/noita/coverage.ts';
import { SCENARIO_FACTORIES, scenarioFactory, type Scene } from '../worlds/scenes.ts';

export type EntryKind =
  | `noita:${NoitaGroup}`
  | 'use case'
  | 'social & occult (0D)'
  | 'wand'
  | 'composed'
  | 'blend'
  | 'fixture';

export interface Entry {
  id: string;
  kind: EntryKind;
  title: string;
  what: string;
  lexicon?: string;
  group?: string;
  noitaType?: string;
  technique?: string;
  featured?: boolean;
  stats?: { defs: number; insts: number; nodes: number };
  cards?: string[];
  noita?: string[];
  preset?: string;
  magic: () => Magic;
}

const magicStats = (m: Magic): { defs: number; insts: number; nodes: number } => ({
  defs: m.defs.length,
  insts: m.instances.length,
  nodes: m.defs.reduce((acc, d) => acc + d.nodes.length, 0),
});

export const NOITA_AUDIT = auditImplementation();

const canonReg = makeRegistry();
const canonize = (m: Magic): Magic => pin(canonicalizeMagic(m, canonReg), canonReg);

export const ENTRIES: Entry[] = ([
  ...NOITA_PRESETS.map((n): Entry => ({
    id: n.id,
    kind: `noita:${n.group}`,
    title: n.title,
    what: n.what,
    group: n.group,
    noitaType: n.noitaType,
    technique: n.technique,
    ...(n.featured ? { featured: true } : {}),
    stats: magicStats(n.magic),
    noita: n.noita,
    lexicon: n.magic.lexicon,
    ...(n.aim ? { preset: n.aim } : {}),
    magic: () => n.magic,
  })),
  ...GALLERY.map((g): Entry => ({
    id: g.id,
    kind: g.group === 'social' || g.group === 'occult' ? 'social & occult (0D)' : 'use case',
    title: g.id,
    what: g.what,
    group: g.group,
    stats: magicStats(g.magic),
    lexicon: g.magic.lexicon,
    ...(g.preset ?? g.aim ? { preset: g.preset ?? g.aim } : {}),
    magic: () => g.magic,
  })),
  ...COMPOSED.map((c): Entry => ({
    id: `composed:${c.id}`,
    kind: 'composed',
    title: c.id,
    what: `${c.what}. Shows ${c.shows}.`,
    lexicon: 'ogmr.physical',
    ...(c.aim ? { preset: c.aim } : {}),
    magic: () => composedMagic(c.id),
  })),
  ...WANDS.map((w): Entry => ({
    id: `wand:${w.id}`,
    kind: 'wand',
    title: w.id,
    what: w.shows,
    lexicon: 'demo.wand',
    cards: w.cards,
    noita: w.noita,
    ...(w.aim ? { preset: w.aim } : {}),
    magic: () => compileWand(w.cards, w.spellsPerCast).magic,
  })),
  ...blendEntries(),
  { id: 'fixture:firebolt', kind: 'fixture', title: 'firebolt', lexicon: 'ogmr.physical', stats: magicStats(firebolt), what: 'hot bolt: heat trail, explosion on contact, 12 fragments', magic: () => firebolt },
  { id: 'fixture:ward', kind: 'fixture', title: 'ward', lexicon: 'ogmr.physical', stats: magicStats(ward), what: 'sense-triggered ward around the caster', magic: () => ward },
  { id: 'fixture:phased', kind: 'fixture', title: 'phased', lexicon: 'ogmr.physical', stats: magicStats(phased), what: 'stationary anchor: low gravity, then delayed heat & kinetic blast', magic: () => phased },
  { id: 'fixture:converge', kind: 'fixture', title: 'converge', lexicon: 'ogmr.physical', stats: magicStats(converge('all')), what: 'two bolts converging via Magic join: all', magic: () => converge('all') },
  { id: 'fixture:frost-nova', kind: 'fixture', title: 'frost-nova', lexicon: 'demo.frostfire', stats: magicStats(frostNova), what: 'frostfire extension AoE burst', magic: () => frostNova },
  { id: 'fixture:voxel-blast', kind: 'fixture', title: 'voxel-blast', lexicon: 'demo.voxel', stats: magicStats(voxelBlast), what: 'voxel-family magic (bridged to physical worlds)', magic: () => voxelBlast },
  { id: 'fixture:rumor-wave', kind: 'fixture', title: 'rumor-wave', lexicon: 'ogmr.social', stats: magicStats(rumorWave), preset: 'tavern', what: '0D social rumour wave across trust edges', magic: () => rumorWave },
  { id: 'fixture:bloodline-hex', kind: 'fixture', title: 'bloodline-hex', lexicon: 'ogmr.occult', stats: magicStats(bloodlineHex), preset: 'chalice', what: '0D occult bloodline hex across sympathetic ties', magic: () => bloodlineHex },
  { id: 'fixture:three-world-chain', kind: 'fixture', title: 'three-world-chain', lexicon: 'ogmr.physical', stats: magicStats(threeWorldChain), what: '3-family bridged chain (physical -> occult -> social)', magic: () => threeWorldChain },
] as Entry[]).map((e) => {
  const m = canonize(e.magic());
  return { ...e, lexicon: m.lexicon, stats: magicStats(m), magic: () => structuredClone(m) };
});

export const WORLDS: Record<string, () => Scene<any, any>> = Object.fromEntries(
  SCENARIO_FACTORIES.map((f) => [f.id, () => f.create({ stage: true })]),
);

export const WORLD_META = SCENARIO_FACTORIES.map((f) => {
  const s = f.create({ stage: true });
  const meta = {
    id: f.id,
    name: f.name,
    domain: f.domain,
    lexicon: f.lexicon,
    description: f.description,
    presets: s.presets(),
    actions: s.actions?.() ?? [],
  };
  s.dispose?.();
  return meta;
});

export function createWorld(id: string): Scene<any, any> | undefined {
  return scenarioFactory(id)?.create({ stage: true });
}

export const CARD_NAMES = Object.keys(CARDS);

export const CARD_GROUPS: Record<string, string[]> = {
  projectile: Object.entries(CARDS).filter(([, c]) => c.kind === 'projectile').map(([k]) => k),
  static: Object.entries(CARDS).filter(([, c]) => c.kind === 'static').map(([k]) => k),
  modifier: Object.entries(CARDS).filter(([, c]) => c.kind === 'modifier').map(([k]) => k),
  multicast: Object.entries(CARDS).filter(([, c]) => c.kind === 'multicast' || c.kind === 'divide').map(([k]) => k),
  trigger: Object.entries(CARDS).filter(([, c]) => c.kind === 'add-trigger' || c.kind === 'copy').map(([k]) => k),
};

export function customEntry(cards: string[]): Entry & { dropped: string[]; mana: number } {
  const r = compileWand(cards);
  return {
    id: `cards:${cards.join(',')}`,
    kind: 'wand',
    title: cards.join(' '),
    what: 'custom card list',
    lexicon: 'demo.wand',
    cards,
    magic: () => r.magic,
    dropped: r.dropped,
    mana: r.mana,
  };
}

function blendEntries(): Entry[] {
  const reg = makeRegistry();
  const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));
  const shown = ['heat burst -> liquid burst', 'heat burst -> heat bolt', 'kinetic burst -> heat bolt', 'firebolt -> phased'];
  return PAIRS.filter((p) => shown.includes(p.name)).flatMap((p) =>
    [0, 0.25, 0.5, 0.75, 1].map((t): Entry => ({
      id: `blend:${p.name}@${t}`,
      kind: 'blend',
      title: `${p.name.replace(' -> ', ' → ')} at t = ${t}`,
      lexicon: 'ogmr.physical',
      what: `decoded from lerp(encode(A), encode(B), ${t}) in Flow-DAG tensor space; changes: ${p.changes}`,
      magic: () => single('ogmr.physical', codec.decode(lerp(codec.encode(p.a, 'ogmr.physical'), codec.encode(p.b, 'ogmr.physical'), t), 'ogmr.physical')),
    })),
  );
}
