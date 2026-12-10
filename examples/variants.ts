/**
 * Unified `SpellVariant[]` Catalogue (`examples/variants.ts`) for the reusable `harness/` framework.
 *
 * Unifies Gallery use cases (spatial, 0013 shaped/DAG, 0D social, 0D occult), Composed magics,
 * Deck-Wand compiled magics, and Fixture magics under one design-decoupled `SpellVariant` contract.
 */
import type { SpellVariant } from '../harness/types.ts';
import { bloodlineHex, converge, firebolt, frostNova, frostVolley, phased, rumorWave, threeWorldChain, voxelBlast, ward } from '../fixtures/spells.ts';
import { COMPOSED } from './composed.ts';
import { GALLERY } from './gallery.ts';
import { NOITA_PRESETS } from './noita.ts';
import { compileWand } from './wand/compiler.ts';
import { WANDS } from './wand/wands.ts';
import { pin } from '../src/format/compose.ts';
import { projectMagic } from '../src/format/magic.ts';

export function allSpellVariants(): SpellVariant[] {
  const out: SpellVariant[] = [];

  for (const g of GALLERY) {
    out.push({
      id: g.id,
      name: g.id,
      group: `gallery:${g.group}`,
      lexicon: g.magic.lexicon,
      description: g.what,
      tags: [g.group, g.magic.lexicon],
      ...(g.preset ?? g.aim ? { defaultPreset: g.preset ?? g.aim } : {}),
      ...(g.domains ? { domains: g.domains } : {}),
      build: () => g.magic,
    });
  }

  for (const c of COMPOSED) {
    out.push({
      id: `composed:${c.id}`,
      name: c.id,
      group: 'composed',
      lexicon: 'ogmr.physical',
      description: `${c.what}. Shows ${c.shows}.`,
      tags: ['composed', c.id],
      ...(c.aim ? { defaultPreset: c.aim } : {}),
      build: (reg) => c.build(reg),
    });
  }

  for (const w of WANDS) {
    out.push({
      id: `wand:${w.id}`,
      name: w.id,
      group: 'wand',
      lexicon: 'demo.wand',
      description: w.shows,
      tags: ['wand', ...w.cards.slice(0, 3)],
      ...(w.aim ? { defaultPreset: w.aim } : {}),
      domains: ['spatial-2d', 'spatial-3d'],
      build: () => compileWand(w.cards, w.spellsPerCast).magic,
    });
  }

  for (const np of NOITA_PRESETS) {
    if (!np.featured) continue;
    out.push({
      id: np.id,
      name: np.title,
      group: `noita:${np.group}`,
      lexicon: np.magic.lexicon,
      description: np.what,
      tags: ['noita', np.group, ...np.noita.slice(0, 2)],
      ...(np.aim ? { defaultPreset: np.aim } : {}),
      domains: ['spatial-2d', 'spatial-3d'],
      build: () => np.magic,
    });
  }

  out.push(
    { id: 'fixture:firebolt', name: 'firebolt', group: 'fixture', lexicon: 'ogmr.physical', description: 'Hot bolt with trail, burst, and 12 shrapnel', tags: ['fixture', 'physical'], build: (reg) => pin(projectMagic(firebolt, reg), reg) },
    { id: 'fixture:ward', name: 'ward', group: 'fixture', lexicon: 'ogmr.physical', description: 'Kinetic sense-triggered defensive ward', tags: ['fixture', 'physical'], build: (reg) => pin(projectMagic(ward, reg), reg) },
    { id: 'fixture:phased', name: 'phased', group: 'fixture', lexicon: 'ogmr.physical', description: 'Stationary anchor with timed gravity/heat/kinetic phases', tags: ['fixture', 'physical'], build: (reg) => pin(projectMagic(phased, reg), reg) },
    { id: 'fixture:converge', name: 'converge', group: 'fixture', lexicon: 'ogmr.physical', description: 'Two bolts converging via Magic join: all', tags: ['fixture', 'physical', 'join'], build: (reg) => pin(projectMagic(converge('all'), reg), reg) },
    { id: 'fixture:frost-nova', name: 'frost-nova', group: 'fixture', lexicon: 'demo.frostfire', description: 'Frostfire extension AoE burst', tags: ['fixture', 'frostfire'], build: (reg) => pin(projectMagic(frostNova, reg), reg) },
    { id: 'fixture:frost-volley', name: 'frost-volley', group: 'fixture', lexicon: 'demo.frostfire', description: 'Nested R8 flow-fragment macro (volley -> bolt -> burst)', tags: ['fixture', 'macro'], build: (reg) => pin(projectMagic(frostVolley, reg), reg) },
    { id: 'fixture:voxel-blast', name: 'voxel-blast', group: 'fixture', lexicon: 'demo.voxel', description: 'Voxel-family projectile (bridges to physical worlds)', tags: ['fixture', 'voxel'], build: (reg) => pin(projectMagic(voxelBlast, reg), reg) },
    { id: 'fixture:rumor-wave', name: 'rumor-wave', group: 'fixture', lexicon: 'ogmr.social', description: '0D viral rumour wave across trust edges', tags: ['fixture', 'social', '0d'], defaultPreset: 'tavern', domains: ['graph-0d'], build: (reg) => pin(projectMagic(rumorWave, reg), reg) },
    { id: 'fixture:bloodline-hex', name: 'bloodline-hex', group: 'fixture', lexicon: 'ogmr.occult', description: '0D concealed bloodline curse across sympathetic links', tags: ['fixture', 'occult', '0d'], defaultPreset: 'chalice', domains: ['graph-0d'], build: (reg) => pin(projectMagic(bloodlineHex, reg), reg) },
    { id: 'fixture:three-world-chain', name: 'three-world-chain', group: 'fixture', lexicon: 'ogmr.physical', description: '3-family bridged Magic (physical -> occult -> social)', tags: ['fixture', 'cross-family'], build: (reg) => pin(projectMagic(threeWorldChain, reg), reg) },
  );

  return out;
}
