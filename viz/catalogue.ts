/** Everything the viewer can show: gallery use cases, example wands, the fixture magics, and custom card lists. */
import type { Magic } from '../src/format/types.ts';
import { converge, firebolt, frostNova, phased, voxelBlast, ward } from '../fixtures/spells.ts';
import { COMPOSED, composedMagic } from '../examples/composed.ts';
import { PAIRS } from '../bench/fusion.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { single } from '../src/format/compose.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { GALLERY } from '../examples/gallery.ts';
import { CARDS, compileWand } from '../examples/wand/compiler.ts';
import { WANDS } from '../examples/wand/wands.ts';
import { kinematicScene, rapierScene, rigidScene, rpgScene, sandScene, voxelScene, type Aim, type Scene } from '../worlds/scenes.ts';

export interface Entry {
  id: string;
  kind: 'use case' | 'wand' | 'composed' | 'blend' | 'fixture';
  title: string;
  what: string;
  cards?: string[];
  noita?: string[];
  aim?: Aim;
  magic: () => Magic;
}

export const ENTRIES: Entry[] = [
  ...GALLERY.map((g): Entry => ({ id: g.id, kind: 'use case', title: g.id, what: g.what, ...(g.aim ? { aim: g.aim } : {}), magic: () => g.magic })),
  ...WANDS.map((w): Entry => ({ id: `wand:${w.id}`, kind: 'wand', title: w.id, what: w.shows, cards: w.cards, noita: w.noita, ...(w.aim ? { aim: w.aim } : {}), magic: () => compileWand(w.cards, w.spellsPerCast).magic })),
  ...COMPOSED.map((c): Entry => ({ id: `composed:${c.id}`, kind: 'composed', title: c.id, what: `${c.what}. Shows ${c.shows}.`, ...(c.aim ? { aim: c.aim } : {}), magic: () => composedMagic(c.id) })),
  ...blendEntries(),
  { id: 'fixture:firebolt', kind: 'fixture', title: 'firebolt', what: 'hot bolt: heat trail, explosion on contact, 12 fragments', magic: () => firebolt },
  { id: 'fixture:ward', kind: 'fixture', title: 'ward', what: 'a sense-triggered ward around the caster', magic: () => ward },
  { id: 'fixture:phased', kind: 'fixture', title: 'phased', what: 'staged magic: low gravity, then a delayed blast', magic: () => phased },
  { id: 'fixture:converge', kind: 'fixture', title: 'converge', what: 'two spells that must both arrive to fire a third', magic: () => converge('all') },
  { id: 'fixture:frost-nova', kind: 'fixture', title: 'frost-nova', what: 'frostfire macro magic', magic: () => frostNova },
  { id: 'fixture:voxel-blast', kind: 'fixture', title: 'voxel-blast', what: 'voxel-family magic (bridged to physical worlds)', magic: () => voxelBlast },
];

/** The viewer shows staged scenes: casts leave the caster's hand, and there is something to act on. */
const staged = { stage: true };
export const WORLDS: Record<string, () => Scene> = {
  rpg: () => rpgScene(staged), rigid2d: () => rigidScene(staged), sand: () => sandScene(staged),
  kinematic3d: () => kinematicScene(staged), rapier3d: () => rapierScene(staged), voxel3d: () => voxelScene(staged),
};

export const CARD_NAMES = Object.keys(CARDS);

export function customEntry(cards: string[]): Entry & { dropped: string[]; mana: number } {
  const r = compileWand(cards);
  return { id: `cards:${cards.join(',')}`, kind: 'wand', title: cards.join(' '), what: 'custom card list', cards, magic: () => r.magic, dropped: r.dropped, mana: r.mana };
}

/** Points along tensor-space blends (bench/fusion.ts): what a generative model gets between two spells. */
function blendEntries(): Entry[] {
  const reg = makeRegistry();
  const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));
  const shown = ['heat burst -> liquid burst', 'heat burst -> heat bolt', 'kinetic burst -> heat bolt'];
  return PAIRS.filter((p) => shown.includes(p.name)).flatMap((p) =>
    [0, 0.25, 0.5, 0.75, 1].map((t): Entry => ({
      id: `blend:${p.name}@${t}`, kind: 'blend', title: `${p.name.replace(' -> ', ' → ')} at t = ${t}`,
      what: `the spell decoded from lerp(encode(A), encode(B), ${t}) in the tensor codec; what changes: ${p.changes}`,
      magic: () => single('ogmr.physical', codec.decode(lerp(codec.encode(p.a, 'ogmr.physical'), codec.encode(p.b, 'ogmr.physical'), t), 'ogmr.physical')),
    })),
  );
}
