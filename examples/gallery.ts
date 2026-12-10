/**
 * Rich Spell Gallery (`ogmr/0.8`):
 * - All 16 classic everyday physical/RPG/wand use cases migrated to 8-node Flow DAG Spells;
 * - New 0013 spatial showcases (shaped `line`/`wall`/`shell` scopes, internal diamond DAG, deep single-Spell chain, vortex);
 * - Native 0D Social Network spells (`ogmr.social`);
 * - Native 0D Occult Sympathetic-Causality spells (`ogmr.occult`).
 */
import type { DomainKind } from '../harness/types.ts';
import { ch, edge, emit, gate, inst, leafSpell, link, magic, modulate, port, propagate, scope, spell } from '../src/format/build.ts';
import { pin } from '../src/format/compose.ts';
import { projectMagic } from '../src/format/magic.ts';
import type { FlowNode, Magic, Spell } from '../src/format/types.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { motion } from '../kits/physical-carriers.ts';
import { spatial } from '../kits/spatial.ts';
import type { Aim } from '../worlds/scenes.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const F = (n: string): string => `demo.frostfire:${n}`;
const W = (n: string): string => `demo.wand:${n}`;
const S = (n: string): string => `ogmr.social:${n}`;
const O = (n: string): string => `ogmr.occult:${n}`;

/** Throw a lobbed carrier ahead, then trigger one or more nodes at its end. */
function lobSpell(then: Array<{ node: FlowNode; weight?: number }>, speed = 8): Spell {
  const carrier = propagate({
    duration: 0.6,
    scope: spatial.ballistic({ speed, bodyRadius: 0.2 }),
    modifiers: [motion.gravity(0.3)],
  });
  const nodes: FlowNode[] = [carrier, ...then.map((t) => t.node)];
  const edges = then.map((t, i) => edge(0, 'end', i + 1, t.weight ?? 1 / then.length));
  return spell(nodes, edges);
}

export interface UseCase {
  id: string;
  what: string;
  group: 'spatial' | 'spatial-0013' | 'social' | 'occult';
  magic: Magic;
  aim?: Aim;
  preset?: string;
  domains?: readonly DomainKind[];
}

const unpinned: UseCase[] = [
  // ---- Classic 16 Spatial / RPG / Wand Use Cases ----
  {
    id: 'heal-over-time', group: 'spatial', what: 'healing around the caster for 5 s',
    magic: magic('demo.wand', [leafSpell(emit({ duration: 5, scope: spatial.sphere(3, 0), channels: [ch(W('healing'), 1)] }))]),
  },
  {
    id: 'haste-aura', group: 'spatial', what: 'allies nearby act faster for 6 s',
    magic: magic('demo.frostfire', [leafSpell(modulate({ duration: 6, scope: spatial.sphere(4, 1), channels: [ch(F('haste'), 1, 0.6)] }))]),
  },
  {
    id: 'slow-field', group: 'spatial', what: 'a field ahead that slows whatever is in it',
    magic: magic('demo.frostfire', [lobSpell([{ node: modulate({ duration: 6, scope: spatial.sphere(3, 1), channels: [ch(F('haste'), 1, -0.6)] }) }])]),
  },
  {
    id: 'stone-wall', group: 'spatial', what: 'an arc of rock raised ahead',
    magic: magic('ogmr.physical', [
      spell(
        [
          propagate({ duration: 0.5, count: 5, scope: spatial.ballistic({ speed: 6, spread: 0.5, fan: 1 }), modifiers: [motion.gravity(0)] }),
          emit({ scope: spatial.sphere(0.6, 1), channels: [ch(P('solid'), 1)] }),
        ],
        [edge(0, 'end', 1, 1)],
      ),
    ]),
  },
  {
    id: 'flood', group: 'spatial', what: 'water poured out ahead for 3 s',
    magic: magic('ogmr.physical', [lobSpell([{ node: emit({ duration: 3, scope: spatial.sphere(2.5, 1), channels: [ch(P('liquid'), 1)] }) }])]),
  },
  {
    id: 'freeze', group: 'spatial', what: 'everything ahead is chilled hard',
    magic: magic('demo.frostfire', [lobSpell([{ node: emit({ duration: 2, scope: spatial.sphere(4, 0.5), channels: [ch(F('frost'), 1)] }) }])]),
  },
  {
    id: 'chain-lightning', group: 'spatial', what: 'a bolt that seeks creatures and passes through three of them', aim: 'off-target',
    magic: magic('demo.wand', [
      spell(
        [
          propagate({
            duration: 1.5, perContact: 1 / 4,
            scope: spatial.ballistic({ speed: 30 }),
            modifiers: [motion.gravity(0), motion.pierce(3), motion.homing(4)],
          }),
          emit({ scope: spatial.sphere(1, 1), channels: [ch(W('electricity'), 1)] }),
        ],
        [edge(0, 'contact', 1, 1)],
      ),
    ]),
  },
  {
    id: 'meteor-storm', group: 'spatial', what: 'heavy rocks rain down across the field ahead, every half second for 3 s (2-stage Magic)',
    magic: magic(
      'ogmr.physical',
      [
        spell([gate({ duration: 3, cooldown: 0.5, perFire: 0.15, aspects: [spatial.sweep(0.4)] }), port(0)], [edge(0, 'start', 1, 1)]),
        spell(
          [
            propagate({ duration: 3, scope: spatial.ballistic({ speed: 14, pitch: 0.4, yaw: -0.6, bodyRadius: 0.3 }) }),
            emit({ scope: spatial.sphere(2.5, 1.5), aspects: spatial.dir([1, 0, 0]), channels: [ch(P('kinetic'), 0.5), ch(P('cohesion'), 0.3, -1), ch(P('heat'), 0.2)] }),
          ],
          [edge(0, 'end', 1, 1)],
        ),
      ],
      { instances: [inst(0), inst(1)], entry: [1, 0], links: [link(0, 0, 1)] },
    ),
  },
  {
    id: 'proximity-mine', group: 'spatial', what: 'a mine thrown ahead that explodes when something moves near it (2-stage Magic)',
    magic: magic(
      'ogmr.physical',
      [
        spell(
          [propagate({ duration: 0.6, scope: spatial.ballistic({ speed: 5, bodyRadius: 0.2 }), modifiers: [motion.gravity(0.3)] }), port(0)],
          [edge(0, 'end', 1, 1)],
        ),
        spell(
          [
            gate({ trigger: 'sense', sensor: P('kinetic'), threshold: 30, scope: spatial.sphere(2.5, 1), duration: 15, cooldown: 1, perFire: 1 }),
            emit({ scope: spatial.sphere(3, 1.5), aspects: spatial.dir([1, 0, 0]), channels: [ch(P('kinetic'), 0.6), ch(P('cohesion'), 0.4, -1)] }),
          ],
          [edge(0, 'start', 1, 1)],
        ),
      ],
      { instances: [inst(0), inst(1)], entry: [1, 0], links: [link(0, 0, 1)] },
    ),
  },
  {
    id: 'summon-ally', group: 'spatial', what: 'a creature appears beside the caster',
    magic: magic('ogmr.physical', [leafSpell(emit({ scope: spatial.sphere(1, 1), channels: [ch(P('creature'), 1)] }))]),
  },
  {
    id: 'earthquake', group: 'spatial', what: 'the ground ahead shakes and cracks for 3 s',
    magic: magic('ogmr.physical', [
      lobSpell([{ node: emit({ duration: 3, scope: spatial.sphere(6, 0.5), aspects: spatial.dir([0, 0, 1]), channels: [ch(P('cohesion'), 0.6, -1), ch(P('kinetic'), 0.4)] }) }], 12),
    ]),
  },
  {
    id: 'delayed-blast', group: 'spatial', what: 'a charge placed ahead explodes after 2 s (2-stage Magic)',
    magic: magic(
      'ogmr.physical',
      [
        spell(
          [propagate({ duration: 0.6, scope: spatial.ballistic({ speed: 8, bodyRadius: 0.2 }), modifiers: [motion.gravity(0.3)] }), port(0)],
          [edge(0, 'end', 1, 1)],
        ),
        spell(
          [
            propagate({ duration: 2, scope: spatial.ballistic({ speed: 0 }), modifiers: [motion.gravity(0)] }),
            emit({ scope: spatial.sphere(3.5, 1.5), aspects: spatial.dir([1, 0, 0]), channels: [ch(P('cohesion'), 0.5, -1), ch(P('kinetic'), 0.3), ch(P('heat'), 0.2)] }),
          ],
          [edge(0, 'expire', 1, 1)],
        ),
      ],
      { instances: [inst(0), inst(1)], entry: [1, 0], links: [link(0, 0, 1)] },
    ),
  },
  {
    id: 'missile-swarm', group: 'spatial', what: 'six homing missiles that seek the nearest creatures', aim: 'off-target',
    magic: magic('demo.wand', [
      spell(
        [
          propagate({ duration: 3, count: 6, scope: spatial.ballistic({ speed: 15, spread: 0.6 }), modifiers: [motion.gravity(0), motion.homing(3)] }),
          emit({ scope: spatial.sphere(1.5, 1), aspects: spatial.dir([1, 0, 0]), channels: [ch(P('kinetic'), 0.6), ch(P('cohesion'), 0.4, -1)] }),
        ],
        [edge(0, 'contact', 1, 1)],
      ),
    ]),
  },
  {
    id: 'gravity-well', group: 'spatial', what: 'heavy gravity ahead that pulls things in',
    magic: magic('ogmr.physical', [
      lobSpell([
        { node: modulate({ duration: 4, scope: spatial.sphere(4, 1), channels: [ch(P('gravity'), 1, 0.5)] }), weight: 0.5 },
        { node: emit({ duration: 4, scope: spatial.sphere(4, 0), aspects: spatial.dir([-1, 0, 0]), channels: [ch(P('kinetic'), 1)] }), weight: 0.5 },
      ], 10),
    ]),
  },
  {
    id: 'fear-shout', group: 'spatial', what: 'a frightening shout in a cone ahead',
    magic: magic('demo.frostfire', [leafSpell(emit({ scope: spatial.cone(9.5, 0.5, 1), channels: [ch(F('fear'), 1)] }))]),
  },
  {
    id: 'poison-cloud', group: 'spatial', what: 'a lingering toxic cloud thrown ahead',
    magic: magic('demo.wand', [lobSpell([{ node: emit({ duration: 4, scope: spatial.sphere(3, 0), channels: [ch(W('poison'), 1)] }) }])]),
  },

  // ---- New 0013 Spatial Flow-DAG & Shaped-Scope Showcases ----
  {
    id: 'laser-beam', group: 'spatial-0013', what: 'a scorching line-scoped beam cutting straight ahead',
    magic: magic('ogmr.physical', [
      leafSpell(emit({ duration: 1.5, scope: spatial.line(14, 1.1, 0.5), aspects: spatial.dir([0, 1, 0]), channels: [ch(P('heat'), 0.6), ch(P('radiance'), 0.25), ch(P('kinetic'), 0.15)] })),
    ]),
  },
  {
    id: 'flame-wall', group: 'spatial-0013', what: 'a blazing slab barrier raised across the caster’s forward line',
    magic: magic('ogmr.physical', [
      lobSpell([{ node: emit({ duration: 4, scope: spatial.wall(4, 1.2, 0.5), channels: [ch(P('heat'), 0.7), ch(P('solid'), 0.3)] }) }], 9),
    ]),
  },
  {
    id: 'shock-ring', group: 'spatial-0013', what: 'an expanding hollow shockwave ring (shell scope + growth aspect)',
    magic: magic('ogmr.physical', [
      lobSpell([{ node: emit({ duration: 2.2, scope: spatial.shell(1.2, 1.2, 0.5), aspects: [spatial.growth(5), ...spatial.dir([1, 0, 0])], channels: [ch(P('kinetic'), 0.65), ch(P('cohesion'), 0.35, -1)] }) }], 10),
    ]),
  },
  {
    id: 'cyclone-vortex', group: 'spatial-0013', what: 'a spinning low-gravity cyclone (vortex direction + light gravity)',
    magic: magic('ogmr.physical', [
      lobSpell([
        { node: modulate({ duration: 3.5, scope: spatial.sphere(4.5, 1), channels: [ch(P('gravity'), 1, -0.45)] }), weight: 0.45 },
        { node: emit({ duration: 3.5, scope: spatial.sphere(4.5, 0.5), aspects: spatial.dir([-0.2, 0, 0.9]), channels: [ch(P('kinetic'), 0.8), ch(P('heat'), 0.2)] }), weight: 0.55 },
      ], 10),
    ]),
  },
  {
    id: 'single-spell-chain', group: 'spatial-0013', what: 'a 4-hop zig-zag ricochet & burst chain orchestrated in Magic (4 atomic hops)',
    magic: magic(
      'ogmr.physical',
      [
        spell(
          [
            propagate({ duration: 0.4, scope: spatial.ballistic({ speed: 12, yaw: 0.25 }), modifiers: [motion.gravity(0)] }),
            emit({ scope: spatial.sphere(1.2, 1), channels: [ch(P('heat'), 0.6), ch(P('kinetic'), 0.4)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 0.25), edge(0, 'end', 2, 0.75)],
        ),
        spell(
          [
            propagate({ duration: 0.4, scope: spatial.ballistic({ speed: 12, yaw: -0.5 }), modifiers: [motion.gravity(0)] }),
            emit({ scope: spatial.sphere(1.2, 1), channels: [ch(P('heat'), 0.6), ch(P('kinetic'), 0.4)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 0.25), edge(0, 'end', 2, 0.75)],
        ),
        spell(
          [
            propagate({ duration: 0.4, scope: spatial.ballistic({ speed: 12, yaw: 0.5 }), modifiers: [motion.gravity(0)] }),
            emit({ scope: spatial.sphere(1.2, 1), channels: [ch(P('heat'), 0.6), ch(P('kinetic'), 0.4)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 0.25), edge(0, 'end', 2, 0.75)],
        ),
        spell(
          [
            propagate({ duration: 0.4, scope: spatial.ballistic({ speed: 12, yaw: -0.25 }), modifiers: [motion.gravity(0)] }),
            emit({ scope: spatial.sphere(3, 1.5), aspects: spatial.dir([1, 0, 0]), channels: [ch(P('heat'), 0.5), ch(P('kinetic'), 0.5)] }),
          ],
          [edge(0, 'end', 1, 1)],
        ),
      ],
      {
        instances: [inst(0), inst(1), inst(2), inst(3)],
        entry: [1, 0, 0, 0],
        links: [link(0, 0, 1), link(1, 0, 2), link(2, 0, 3)],
      },
    ),
  },

  // ---- 0D Social Network Spells (`ogmr.social`) ----
  {
    id: 'social-rumor-wave', group: 'social', preset: 'tavern', domains: ['graph-0d'],
    what: 'two viral rumour threads fan out from the Tavern across high-trust ties, spiking fear at the end',
    magic: magic('ogmr.social', [
      spell(
        [
          propagate({
            duration: 6, count: 2, perContact: 0.45,
            scope: scope(S('rumor-spread'), { hopDelay: 0.45, maxHops: 4, minTrust: 0.25 }),
            modifiers: [ch(S('viral'), 0.08, 0.5), ch(S('echo'), 0.05, 0.35)],
          }),
          emit({ scope: scope(S('direct')), channels: [ch(S('rumor'), 0.6), ch(S('attention'), 0.4)] }),
          emit({ scope: scope(S('hops'), { depth: 1, decay: 0.6 }), channels: [ch(S('fear'), 0.55), ch(S('trust'), 0.45, -1)] }),
        ],
        [edge(0, 'contact', 1, 0.65), edge(0, 'end', 2, 0.35)],
      ),
    ]),
  },
  {
    id: 'social-stealth-leak', group: 'social', preset: 'whisper', domains: ['graph-0d'],
    what: 'a covert underground whisper that skirts Watchmen and censors to erode Court reputation',
    magic: magic('ogmr.social', [
      spell(
        [
          propagate({
            duration: 7, count: 2, perContact: 0.4,
            scope: scope(S('rumor-spread'), { hopDelay: 0.4, maxHops: 5, minTrust: 0.2 }),
            modifiers: [ch(S('stealth'), 0.1, 0.9), ch(S('faction-bias'), 0.06, -0.7)],
          }),
          emit({ scope: scope(S('direct')), channels: [ch(S('rumor'), 0.5), ch(S('reputation'), 0.5, -1)] }),
          emit({ scope: scope(S('faction'), { affinity: 0.5 }), channels: [ch(S('trust'), 0.6, -1), ch(S('attention'), 0.4)] }),
        ],
        [edge(0, 'contact', 1, 0.6), edge(0, 'end', 2, 0.4)],
      ),
    ]),
  },
  {
    id: 'social-faction-rally', group: 'social', preset: 'herald', domains: ['graph-0d'],
    what: 'an amplified Court proclamation boosting trust, reputation and influence inside the faction',
    magic: magic('ogmr.social', [
      spell(
        [
          modulate({ duration: 5, scope: scope(S('faction'), { affinity: 0.5 }), channels: [ch(S('amplify'), 1, 0.7)] }),
          emit({ onset: 0.3, duration: 2.5, scope: scope(S('faction'), { affinity: 0.5 }), channels: [ch(S('trust'), 0.45), ch(S('reputation'), 0.35), ch(S('fear'), 0.2, -1)] }),
        ],
        [],
        [0.35, 0.65],
      ),
    ]),
  },
  {
    id: 'social-city-blackout', group: 'social', preset: 'captain', domains: ['graph-0d'],
    what: 'broadcast censorship silencing the entire network (M2 costScale = 12 actors, draining faster than single-actor silence)',
    magic: magic('ogmr.social', [
      leafSpell(modulate({ duration: 8, scope: scope(S('broadcast')), channels: [ch(S('silence'), 1, 0.9)] })),
    ]),
  },
  {
    id: 'social-panic-crackdown', group: 'social', preset: 'captain', domains: ['graph-0d'],
    what: 'reactive Watch gate: senses rising rumour within 2 hops and enforces temporary silence + influence surge',
    magic: magic('ogmr.social', [
      spell(
        [
          gate({ trigger: 'sense', sensor: S('rumor'), threshold: 12, scope: scope(S('hops'), { depth: 2, decay: 0.7 }), duration: 8, cooldown: 1.5, perFire: 0.5 }),
          modulate({ duration: 3, scope: scope(S('hops'), { depth: 1, decay: 0.8 }), channels: [ch(S('silence'), 1, 0.85)] }),
          emit({ scope: scope(S('hops'), { depth: 1, decay: 0.8 }), channels: [ch(S('influence'), 0.55), ch(S('fear'), 0.45, -1)] }),
        ],
        [edge(0, 'start', 1, 0.55), edge(0, 'start', 2, 0.45)],
      ),
    ]),
  },
  {
    id: 'social-dual-scandal', group: 'social', preset: 'tavern', domains: ['graph-0d'],
    what: 'two rumour threads diverge and converge via Magic `join: all`, triggering a reputation collapse where they meet',
    magic: magic(
      'ogmr.social',
      [
        spell(
          [
            propagate({ duration: 3.5, scope: scope(S('rumor-spread'), { hopDelay: 0.4, maxHops: 2, minTrust: 0.3 }), modifiers: [ch(S('faction-bias'), 0.06, 0.6)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 1)],
        ),
        spell(
          [
            propagate({ duration: 3.5, scope: scope(S('rumor-spread'), { hopDelay: 0.4, maxHops: 2, minTrust: 0.3 }), modifiers: [ch(S('faction-bias'), 0.06, -0.6)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 1)],
        ),
        leafSpell(
          emit({ scope: scope(S('hops'), { depth: 1, decay: 0.7 }), channels: [ch(S('reputation'), 0.5, -1), ch(S('rumor'), 0.3), ch(S('fear'), 0.2)] }),
        ),
      ],
      { instances: [inst(0), inst(1), inst(2, 'all', 3)], entry: [0.5, 0.5, 0], links: [link(0, 0, 2), link(1, 0, 2)] },
    ),
  },

  // ---- 0D Occult Sympathetic-Causality Spells (`ogmr.occult`) ----
  {
    id: 'occult-bloodline-hex', group: 'occult', preset: 'chalice', domains: ['graph-0d'],
    what: 'a concealed ritual thread travels House Ashford’s bloodline ties, spreading omens and draining vitality',
    magic: magic('ogmr.occult', [
      spell(
        [
          propagate({
            duration: 6, perContact: 0.4,
            scope: scope(O('ritual-thread'), { stepDelay: 0.4, maxSteps: 4, resonanceMin: 0.2 }),
            modifiers: [ch(O('fate-tether'), 0.08, 0.5), ch(O('conceal'), 0.06, 0.55)],
          }),
          emit({ scope: scope(O('true-name')), channels: [ch(O('omen'), 0.5), ch(O('corruption'), 0.5)] }),
          emit({ scope: scope(O('bloodline'), { generations: 2 }), channels: [ch(O('corruption'), 0.55), ch(O('vitality'), 0.45, -1)] }),
        ],
        [edge(0, 'contact', 1, 0.5), edge(0, 'end', 2, 0.5)],
      ),
    ]),
  },
  {
    id: 'occult-covenant-ward', group: 'occult', preset: 'altar', domains: ['graph-0d'],
    what: 'raises protective ward-seals across Circle 2 and purifies lingering corruption',
    magic: magic('ogmr.occult', [
      spell(
        [
          modulate({ duration: 7, scope: scope(O('covenant'), { circle: 2 }), channels: [ch(O('ward-seal'), 1, 0.85)] }),
          emit({ onset: 0.2, duration: 2, scope: scope(O('covenant'), { circle: 2 }), channels: [ch(O('corruption'), 0.6, -1), ch(O('vitality'), 0.4)] }),
        ],
        [],
        [0.5, 0.5],
      ),
    ]),
  },
  {
    id: 'occult-omen-divination', group: 'occult', preset: 'mirror', domains: ['graph-0d'],
    what: 'divination gate watching the Mirror of Ash: whenever omens cross threshold, resonates spirit across the covenant',
    magic: magic('ogmr.occult', [
      spell(
        [
          gate({ trigger: 'sense', sensor: O('omen'), threshold: 6, scope: scope(O('covenant'), { circle: 2 }), duration: 8, cooldown: 1.5, perFire: 0.4 }),
          emit({ scope: scope(O('covenant'), { circle: 2 }), channels: [ch(O('spirit'), 0.55), ch(O('resonance'), 0.45)] }),
        ],
        [edge(0, 'start', 1, 1)],
      ),
    ]),
  },
  {
    id: 'occult-chaotic-relic-drift', group: 'occult', preset: 'altar', domains: ['graph-0d'],
    what: 'three hex-drift threads leap unpredictably between resonant relics while amplifying sympathy',
    magic: magic('ogmr.occult', [
      spell(
        [
          propagate({
            duration: 6, count: 3, perContact: 0.35,
            scope: scope(O('ritual-thread'), { stepDelay: 0.35, maxSteps: 4, resonanceMin: 0.15 }),
            modifiers: [ch(O('hex-drift'), 0.08, 0.9), ch(O('sympathy'), 0.06, 0.6)],
          }),
          emit({ scope: scope(O('true-name')), channels: [ch(O('resonance'), 0.55), ch(O('omen'), 0.45)] }),
          modulate({ duration: 3, scope: scope(O('true-name')), channels: [ch(O('conceal'), 1, 0.6)] }),
        ],
        [edge(0, 'contact', 1, 0.7), edge(0, 'end', 2, 0.3)],
      ),
    ]),
  },
  {
    id: 'occult-fate-convergence', group: 'occult', preset: 'chalice', domains: ['graph-0d'],
    what: 'two ritual threads traverse the sanctum and converge (`join: all`) on their shared altar for a spirit surge',
    magic: magic(
      'ogmr.occult',
      [
        spell(
          [
            propagate({ duration: 3, scope: scope(O('ritual-thread'), { stepDelay: 0.35, maxSteps: 2, resonanceMin: 0.2 }), modifiers: [ch(O('sympathy'), 0.06, 0.6)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 1)],
        ),
        leafSpell(
          emit({ scope: scope(O('covenant'), { circle: 2 }), channels: [ch(O('spirit'), 0.5), ch(O('resonance'), 0.3), ch(O('vitality'), 0.2)] }),
        ),
      ],
      // Reuses Def 0 TWICE (instances 0 and 1 share def 0!) converging into instance 2 (`join: all`).
      { instances: [inst(0), inst(0), inst(1, 'all', 3)], entry: [0.5, 0.5, 0], links: [link(0, 0, 2), link(1, 0, 2)] },
    ),
  },
];

const galleryReg = makeRegistry();
export const GALLERY: UseCase[] = unpinned.map((g) => ({ ...g, magic: pin(projectMagic(g.magic, galleryReg), galleryReg) }));
