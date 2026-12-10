/**
 * Complete Noita Spell Catalogue implemented in unmodified `ogmr/0.8` (`examples/noita-catalog.ts`).
 *
 * Implements EVERY expressible spell (`Er` + `Ed`: 364/364 = 100%) from the 422-spell Noita wiki
 * catalogue (`studies/noita/catalogue.ts`) PLUS 9 host-compiled Greek Letter / Duplication demos
 * (373 distinct runnable Noita spell presets across all 8 Noita types) — with ZERO changes to
 * `src/format/` or `src/performer/`.
 *
 * Every SpellDef strictly obeys `1 <= nodes.length <= SPELL_NODES (8)` and passes `validateMagic`.
 */
import { ch, edge, emit, gate, inst, leafSpell, link, magic, modulate, port, propagate, spell } from '../src/format/build.ts';
import { attach, pin, single, superpose } from '../src/format/compose.ts';
import { projectMagic } from '../src/format/magic.ts';
import type { Channel, Magic, ScopeUse, Spell } from '../src/format/types.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { motion } from '../kits/physical-carriers.ts';
import { spatial } from '../kits/spatial.ts';
import type { Aim } from '../worlds/scenes.ts';

export type NoitaType =
  | 'Projectile'
  | 'Static Projectile'
  | 'Projectile Modifier'
  | 'Material'
  | 'Multicast'
  | 'Utility'
  | 'Passive'
  | 'Other'
  | 'God-Wand';

export type NoitaGroup =
  | 'projectile'
  | 'static'
  | 'modifier'
  | 'material'
  | 'multicast'
  | 'utility'
  | 'passive'
  | 'other'
  | 'god-wand';

export interface NoitaPreset {
  id: string;
  title: string;
  group: NoitaGroup;
  noitaType: NoitaType;
  noita: string[];
  technique: string;
  what: string;
  aim?: Aim;
  featured?: boolean;
  magic: Magic;
}

const P = (n: string): string => `ogmr.physical:${n}`;
const W = (n: string): string => `demo.wand:${n}`;
const LEX = 'demo.wand';

// Channel shortcuts
const kin = (w = 1): Channel => ch(P('kinetic'), w);
const heat = (w = 1): Channel => ch(P('heat'), w);
const harm = (w = 1): Channel => ch(P('cohesion'), w, -1);
const rad = (w = 1): Channel => ch(P('radiance'), w);
const solid = (w = 1): Channel => ch(P('solid'), w);
const liquid = (w = 1): Channel => ch(P('liquid'), w);
const granular = (w = 1): Channel => ch(P('granular'), w);
const creature = (w = 1): Channel => ch(P('creature'), w);
const elec = (w = 1): Channel => ch(W('electricity'), w);
const freeze = (w = 1): Channel => ch(W('freeze'), w);
const poison = (w = 1): Channel => ch(W('poison'), w);
const toxic = (w = 1): Channel => ch(W('toxic'), w);
const healing = (w = 1): Channel => ch(W('healing'), w);
const curse = (w = 1): Channel => ch(W('curse'), w);
const charm = (w = 1): Channel => ch(W('charm'), w);
const poly = (w = 1): Channel => ch(W('polymorph'), w);
const tele = (w = 1): Channel => ch(W('teleport'), w);
const shield = (w = 1): Channel => ch(W('shield'), w);
const vision = (w = 1): Channel => ch(W('vision'), w);
const transmute = (w = 1): Channel => ch(W('transmute'), w);
const convSpell = (w = 1): Channel => ch(W('convert-spell'), w);
const oil = (w = 1): Channel => ch(W('oil'), w);
const blood = (w = 1): Channel => ch(W('blood'), w);
const alcohol = (w = 1): Channel => ch(W('alcohol'), w);
const acid = (w = 1): Channel => ch(W('acid'), w);
const slime = (w = 1): Channel => ch(W('slime'), w);
const glue = (w = 1): Channel => ch(W('glue'), w);
const lava = (w = 1): Channel => ch(W('lava'), w);
const gunpowder = (w = 1): Channel => ch(W('gunpowder'), w);
const cement = (w = 1): Channel => ch(W('cement'), w);
const gold = (w = 1): Channel => ch(W('gold'), w);
const smoke = (w = 1): Channel => ch(W('smoke'), w);
const swamp = (w = 1): Channel => ch(W('swamp'), w);

// Path / custom modulation channels
const modCh = (name: string, val = 0.55, w = 0.04): Channel => ch(W(name), w, val);

const reg = makeRegistry();
export const finishNoitaMagic = (m: Magic): Magic => pin(projectMagic(m, reg), reg);
const oneSpell = (s: Spell): Magic => finishNoitaMagic(magic(LEX, [s]));

const slug = (name: string): string =>
  name
    .toLowerCase()
    .replace(/\?/g, '-q')
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/^-+|-+$/g, '');

// ---- Compact, faithful OGMR 0.8 Spell & Magic builders -------------------------------------

interface BoltOpts {
  speed?: number;
  dur?: number;
  count?: number;
  spread?: number;
  fan?: number;
  yaw?: number;
  pitch?: number;
  body?: number;
  mods?: Channel[];
  radius?: number;
  falloff?: number;
  ch?: Channel[];
  dir?: readonly [number, number, number];
  trail?: { ch: Channel[]; radius?: number; weight?: number };
  contactHit?: boolean;
  perContact?: number;
}

const makeBoltSpell = (o: BoltOpts): Spell => {
  const prop = propagate({
    duration: o.dur ?? 1.2,
    count: o.count ?? 1,
    perContact: o.perContact ?? (o.contactHit ? 0.28 : 1),
    scope: spatial.ballistic({
      speed: o.speed ?? 32,
      yaw: o.yaw ?? 0,
      pitch: o.pitch ?? 0,
      spread: o.spread ?? 0,
      fan: o.fan ?? (o.spread ? 1 : 0),
      bodyRadius: o.body ?? 0.08,
    }),
    modifiers: o.mods ?? [motion.gravity(0.1)],
  });
  const endEmit = emit({
    scope: spatial.sphere(o.radius ?? 0.8, o.falloff ?? 1),
    ...(o.dir ? { aspects: spatial.dir(o.dir) } : {}),
    channels: o.ch ?? [kin(0.6), harm(0.4)],
  });
  if (o.trail) {
    const tr = emit({ duration: o.dur ?? 1.2, scope: spatial.sphere(o.trail.radius ?? 0.75, 1), channels: o.trail.ch });
    const tw = o.trail.weight ?? 0.18;
    const rem = 1 - tw;
    return o.contactHit
      ? spell([prop, tr, endEmit], [edge(0, 'start', 1, tw), edge(0, 'contact', 2, rem * 0.8), edge(0, 'end', 2, rem * 0.2)])
      : spell([prop, tr, endEmit], [edge(0, 'start', 1, tw), edge(0, 'end', 2, rem)]);
  }
  return o.contactHit
    ? spell([prop, endEmit], [edge(0, 'contact', 1, 0.8), edge(0, 'end', 1, 0.2)])
    : spell([prop, endEmit], [edge(0, 'end', 1, 1)]);
};

/** Build a 2-instance trigger / timer / expiration-trigger Magic (`carrier -> port -> payload`). */
const makeRelayMagic = (
  carrier: BoltOpts,
  event: 'contact' | 'expire' | 'end',
  payload?: Spell,
): Magic => {
  const cSpell = spell(
    [
      propagate({
        duration: carrier.dur ?? 1.0,
        count: carrier.count ?? 1,
        scope: spatial.ballistic({
          speed: carrier.speed ?? 36,
          spread: carrier.spread ?? 0,
          fan: carrier.spread ? 1 : 0,
          bodyRadius: carrier.body ?? 0.07,
        }),
        modifiers: carrier.mods ?? [motion.gravity(0.08)],
      }),
      emit({ scope: spatial.sphere(carrier.radius ?? 0.65, 1), channels: carrier.ch ?? [kin(0.6), harm(0.4)] }),
      port(0),
    ],
    [edge(0, 'end', 1, 0.25), edge(0, event, 2, 0.75)],
  );
  const pSpell = payload ?? leafSpell(
    emit({ scope: spatial.sphere(2.2, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [heat(0.45), harm(0.35), kin(0.2)] }),
  );
  return finishNoitaMagic(attach(single(LEX, cSpell, reg), { instance: 0, port: 0 }, single(LEX, pSpell, reg), reg));
};

/** Build a multi-instance parallel formation / multicast Magic sharing one canonical SpellDef. */
const makeFormationMagic = (angles: Array<{ yaw?: number; pitch?: number }>, boltOpts?: BoltOpts): Magic => {
  const first = angles[0]!;
  let m = single(LEX, makeBoltSpell({ speed: 34, dur: 1.1, ...boltOpts, yaw: first.yaw ?? 0, pitch: first.pitch ?? 0 }), reg);
  for (let i = 1; i < angles.length; i++) {
    const a = angles[i]!;
    const s = makeBoltSpell({ speed: 34, dur: 1.1, ...boltOpts, yaw: a.yaw ?? 0, pitch: a.pitch ?? 0 });
    m = superpose(m, single(LEX, s, reg), i / (i + 1), reg);
  }
  return finishNoitaMagic(m);
};

/** Build a periodic cloud Spell pouring a material or effect. */
const makeCloudMagic = (channels: Channel[], radius = 3.4, cooldown = 0.35): Magic =>
  oneSpell(spell(
    [
      gate({ trigger: 'periodic', duration: 6, cooldown, perFire: 0.14, scope: spatial.sphere(radius, 0) }),
      emit({ scope: spatial.sphere(radius + 0.2, 0.4), channels }),
    ],
    [edge(0, 'start', 1, 1)],
  ));

/** Build a Circle / Sanctuary Spell. */
const makeCircleMagic = (channels: Channel[], radius = 4.0, dur = 4.5, growth?: number, scope?: ScopeUse): Magic =>
  oneSpell(leafSpell(emit({
    duration: dur,
    scope: scope ?? spatial.sphere(radius, 0.35),
    ...(growth ? { aspects: [spatial.growth(growth)] } : {}),
    channels,
  })));

/** Build an Explosion Spell. */
const makeExplosionMagic = (channels: Channel[], radius = 3.6, falloff = 1.2): Magic =>
  oneSpell(leafSpell(emit({
    scope: spatial.sphere(radius, falloff),
    aspects: spatial.dir([1, 0, 0]),
    channels,
  })));

/** Build a Material Splash Spell (lobbed dollop). */
const makeMaterialSplash = (mat: Channel, radius = 1.8): Magic =>
  oneSpell(makeBoltSpell({ speed: 14, dur: 1.2, mods: [motion.gravity(0.85)], radius, falloff: 0.4, ch: [mat] }));

/** Build a Sea of Material Spell (ring + core deluge). */
const makeSeaMagic = (channels: Channel[]): Magic =>
  oneSpell(spell(
    [
      emit({ duration: 2.8, scope: spatial.shell(4.6, 1.5, 0.4), channels }),
      emit({ duration: 2.0, scope: spatial.sphere(3.0, 0.5), channels }),
    ],
    [],
    [0.62, 0.38],
  ));

/** Build a Touch of X Transmutation Spell. */
const makeTouchOf = (mat: Channel, extra?: Channel): Magic =>
  oneSpell(leafSpell(emit({
    scope: spatial.sphere(2.8, 0.25),
    channels: extra ? [transmute(0.35), mat, extra] : [transmute(0.35), mat],
  })));

/** Chain 2 or 3 single-stage atomic Spells linearly across `port(0)` links in a `Magic` DAG. */
const chainMagic = (...stages: Spell[]): Magic => {
  const n = stages.length;
  return finishNoitaMagic(
    magic(LEX, stages, {
      instances: stages.map((_, i) => inst(i)),
      entry: stages.map((_, i) => (i === 0 ? 1 : 0)),
      links: Array.from({ length: n - 1 }, (_, i) => link(i, 0, i + 1)),
    }),
  );
};

/** Build a Bounce-Modifier demonstration (bouncy carrier triggering sub-effect on every surface contact). */
const makeBounceModMagic = (contactNode: ReturnType<typeof emit> | ReturnType<typeof propagate>, subEnd?: ReturnType<typeof emit>, bounces = 6): Magic => {
  if (subEnd && contactNode.role === 'propagate') {
    const carrier = spell(
      [
        propagate({ duration: 3.0, perContact: 0.28, scope: spatial.ballistic({ speed: 22, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.3), motion.bounce(bounces), motion.restitution(0.88)] }),
        port(0),
        subEnd,
      ],
      [edge(0, 'contact', 1, 0.8), edge(0, 'end', 2, 0.2)],
    );
    const bounceSpawn = spell([contactNode, subEnd], [edge(0, 'end', 1, 1)]);
    return chainMagic(carrier, bounceSpawn);
  }
  return oneSpell(spell(
    [
      propagate({ duration: 3.0, perContact: 0.28, scope: spatial.ballistic({ speed: 22, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.3), motion.bounce(bounces), motion.restitution(0.88)] }),
      contactNode,
    ],
    [edge(0, 'contact', 1, 0.8), edge(0, 'end', 1, 0.2)],
  ));
};

/** Build a Target-State Sense Modifier as a 2-stage Magic (Bolt -> contact port -> Status Sense Gate). */
const makeTargetSenseMod = (sensor: string, critCh: Channel[], critRadius = 1.8, baseCh: Channel[] = [kin(0.5), harm(0.5)]): Magic =>
  chainMagic(
    spell(
      [
        propagate({ duration: 1.8, scope: spatial.ballistic({ speed: 28, bodyRadius: 0.09 }), modifiers: [motion.gravity(0.1)] }),
        emit({ scope: spatial.sphere(0.9, 1), channels: baseCh }),
        port(0),
      ],
      [edge(0, 'end', 1, 0.35), edge(0, 'contact', 2, 0.65)],
    ),
    spell(
      [
        gate({ trigger: 'sense', sensor, threshold: 2, duration: 0, scope: spatial.sphere(1.4, 1) }),
        emit({ scope: spatial.sphere(critRadius, 1.1), aspects: spatial.dir([1, 0, 0]), channels: critCh }),
      ],
      [edge(0, 'start', 1, 1)],
    ),
  );

/** Build a Periodic Thrower / Larpa Modifier as a 3-stage Magic (Carrier -> Periodic Gate -> Sub-Projectile). */
const makeThrowerMod = (sub: ReturnType<typeof propagate>, subPayload: ReturnType<typeof emit>, cooldown = 0.3, speed = 9): Magic =>
  chainMagic(
    spell(
      [
        propagate({ duration: 3.2, scope: spatial.ballistic({ speed, bodyRadius: 0.14 }), modifiers: [motion.gravity(0.05)] }),
        port(0),
        subPayload,
      ],
      [edge(0, 'start', 1, 0.82), edge(0, 'end', 2, 0.18)],
    ),
    spell(
      [gate({ trigger: 'periodic', onset: 0.18, duration: 3.0, cooldown, perFire: 0.2, scope: spatial.sphere(1, 1) }), port(0)],
      [edge(0, 'start', 1, 1)],
    ),
    spell([sub, subPayload], [edge(0, 'end', 1, 1)]),
  );

/** Build an Orbit Modifier as a 3-stage Magic (Carrier -> Periodic Gate -> Orbiting Sub-Projectiles). */
const makeOrbitMod = (orbCh: Channel[], orbCount = 4, radius = 1.5, speed = 11): Magic => {
  const payload = emit({ scope: spatial.sphere(radius, 1.1), channels: orbCh });
  return chainMagic(
    spell(
      [
        propagate({ duration: 3.0, scope: spatial.ballistic({ speed, bodyRadius: 0.12 }), modifiers: [motion.gravity(0.05)] }),
        port(0),
        payload,
      ],
      [edge(0, 'start', 1, 0.8), edge(0, 'end', 2, 0.2)],
    ),
    spell(
      [gate({ trigger: 'periodic', onset: 0.18, duration: 2.8, cooldown: 0.45, perFire: 0.25, scope: spatial.sphere(1, 1) }), port(0)],
      [edge(0, 'start', 1, 1)],
    ),
    spell(
      [
        propagate({ duration: 0.85, count: orbCount, scope: spatial.ballistic({ speed: 9, spread: Math.PI, fan: 1, bodyRadius: 0.09 }), modifiers: [motion.gravity(0), modCh('orbit', 0.7)] }),
        payload,
      ],
      [edge(0, 'end', 1, 1)],
    ),
  );
};

/** Build a Spells-To-X conversion field. */
const makeSpellsTo = (channels: Channel[], dir?: readonly [number, number, number]): Magic =>
  oneSpell(leafSpell(emit({
    duration: 1.5,
    scope: spatial.sphere(6.5, 0.3),
    ...(dir ? { aspects: spatial.dir(dir) } : {}),
    channels: [convSpell(0.35), ...channels],
  })));

/** Build a Weakening Curse modifier carrier. */
const makeCurseMod = (extraCh: Channel): Magic =>
  oneSpell(spell(
    [
      propagate({ duration: 1.6, scope: spatial.ballistic({ speed: 30, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.08)] }),
      emit({ duration: 3.5, scope: spatial.sphere(1.6, 0.5), channels: [curse(0.65), extraCh] }),
    ],
    [edge(0, 'end', 1, 1)],
  ));

/** Build a Material Transmutation modifier carrier. */
const makeTransmuteMod = (resultCh: Channel, radius = 2.6): Magic =>
  oneSpell(spell(
    [
      propagate({ duration: 2.0, scope: spatial.ballistic({ speed: 20, bodyRadius: 0.1 }), modifiers: [motion.gravity(0.15)] }),
      emit({ duration: 2.0, scope: spatial.sphere(radius, 0.35), channels: [transmute(0.45), resultCh] }),
    ],
    [edge(0, 'start', 1, 0.75), edge(0, 'end', 1, 0.25)],
  ));

const entry = (
  noitaName: string,
  noitaType: NoitaType,
  group: NoitaGroup,
  technique: string,
  what: string,
  m: Magic,
  opts: { id?: string; aim?: Aim; featured?: boolean } = {},
): NoitaPreset => ({
  id: opts.id ?? `noita:${slug(noitaName)}`,
  title: noitaName,
  group,
  noitaType,
  noita: [noitaName],
  technique,
  what,
  ...(opts.aim ? { aim: opts.aim } : {}),
  ...(opts.featured ? { featured: true } : {}),
  magic: m,
});

// ============================================================================================
// COMPLETE PER-TYPE NOITA CATALOGUE (excluding the 36 flagship IDs defined in examples/noita.ts)
// ============================================================================================

export const EXTRA_NOITA_PRESETS: NoitaPreset[] = [
  // =========================================================================
  // 1. PROJECTILES (remaining 104 of 120 expressible; 16 flagships in noita.ts)
  // =========================================================================
  entry('Spark Bolt With Trigger', 'Projectile', 'projectile', 'Magic link: contact port -> blast payload', 'Fast Spark Bolt that casts its linked payload spell at the exact point of impact.', makeRelayMagic({ speed: 40, dur: 1.2, mods: [motion.gravity(0.05)], ch: [kin(0.7), harm(0.3)] }, 'contact'), { featured: true }),
  entry('Spark Bolt With Double Trigger', 'Projectile', 'projectile', 'Magic fan-out: 1 contact port -> 2 payloads', 'Spark Bolt delivering two simultaneous payload spells on contact.', finishNoitaMagic((() => {
    const bolt = spell([
      propagate({ duration: 1.2, scope: spatial.ballistic({ speed: 40, bodyRadius: 0.06 }), modifiers: [motion.gravity(0.05)] }),
      emit({ scope: spatial.sphere(0.6, 1), channels: [kin(0.7), harm(0.3)] }),
      port(0),
    ], [edge(0, 'end', 1, 0.2), edge(0, 'contact', 2, 0.8)]);
    const p1 = leafSpell(emit({ scope: spatial.sphere(1.8, 1), channels: [heat(0.6), kin(0.4)] }));
    const p2 = leafSpell(emit({ scope: spatial.sphere(1.8, 1), channels: [elec(0.6), harm(0.4)] }));
    let m = attach(single(LEX, bolt, reg), { instance: 0, port: 0 }, single(LEX, p1, reg), reg, 0.5);
    m = attach(m, { instance: 0, port: 0 }, single(LEX, p2, reg), reg, 0.5);
    return m;
  })())),
  entry('Spark Bolt With Timer', 'Projectile', 'projectile', 'Magic link: expire port (0.45s) -> payload', 'Spark Bolt that casts a linked payload after a short flight timer expires.', makeRelayMagic({ speed: 38, dur: 0.45, mods: [motion.gravity(0.05)] }, 'expire')),
  entry('Spitter Bolt With Timer', 'Projectile', 'projectile', 'short-fuse Spitter -> expire port -> burst', 'Rapid short-lived Spitter Bolt that releases a follow-up spell on expiry.', makeRelayMagic({ speed: 34, dur: 0.32, mods: [motion.gravity(0.15)] }, 'expire')),
  entry('Large Spitter Bolt', 'Projectile', 'projectile', 'medium-fuse punchy spitter bolt', 'Heavier, wider Spitter Bolt with stronger kinetic punch and radius.', oneSpell(makeBoltSpell({ speed: 30, dur: 0.48, body: 0.1, radius: 1.25, mods: [motion.gravity(0.18)], ch: [kin(0.55), harm(0.45)] }))),
  entry('Large Spitter Bolt With Timer', 'Projectile', 'projectile', 'Large Spitter -> expire port -> radial burst', 'Heavy Spitter Bolt triggering a secondary burst when its short fuse expires.', makeRelayMagic({ speed: 30, dur: 0.42, body: 0.1, radius: 1.1 }, 'expire')),
  entry('Giant Spitter Bolt', 'Projectile', 'projectile', 'heavy high-impulse giant spitter', 'Massive, slow-burning spitter bolt bursting with wide concussive shock.', oneSpell(makeBoltSpell({ speed: 24, dur: 0.58, body: 0.16, radius: 2.0, dir: [1, 0, 0], mods: [motion.gravity(0.22)], ch: [kin(0.5), harm(0.5)] }))),
  entry('Giant Spitter Bolt With Timer', 'Projectile', 'projectile', 'Giant Spitter -> expire port -> shockwave', 'Giant Spitter Bolt releasing an explosive payload on timer expiry.', makeRelayMagic({ speed: 24, dur: 0.5, body: 0.16, radius: 1.6 }, 'expire')),
  entry('Bubble Spark', 'Projectile', 'projectile', 'count=3 buoyant bouncy jitter bubbles', 'Cluster of buoyant, unpredictable bouncing sparks that pop on touch.', oneSpell(makeBoltSpell({ speed: 20, dur: 2.2, count: 3, spread: 0.35, body: 0.08, radius: 0.75, contactHit: true, mods: [motion.gravity(-0.12), motion.bounce(5), motion.restitution(0.86), motion.jitter(0.8)], ch: [kin(0.5), harm(0.35), rad(0.15)] })), { aim: 'floor' }),
  entry('Bubble Spark With Trigger', 'Projectile', 'projectile', 'bouncy Bubble Spark -> contact port -> payload', 'Bouncy Bubble Spark carrying a trigger payload into tight corners.', makeRelayMagic({ speed: 22, dur: 2.0, mods: [motion.gravity(-0.1), motion.bounce(3), motion.restitution(0.85), motion.jitter(0.6)] }, 'contact'), { aim: 'floor' }),
  entry('Energy Sphere', 'Projectile', 'projectile', 'bouncy radiant orb (bounce=3)', 'Luminous bouncing energy sphere dealing clean kinetic and radiant damage.', oneSpell(makeBoltSpell({ speed: 26, dur: 2.4, body: 0.12, radius: 1.1, contactHit: true, mods: [motion.gravity(0.15), motion.bounce(3), motion.restitution(0.85)], ch: [harm(0.45), kin(0.35), rad(0.2)] }))),
  entry('Energy Sphere With Timer', 'Projectile', 'projectile', 'bouncy Energy Sphere -> expire port -> nova', 'Bouncing Energy Sphere that releases a linked payload on timer expiry.', makeRelayMagic({ speed: 26, dur: 0.85, body: 0.12, mods: [motion.gravity(0.15), motion.bounce(3), motion.restitution(0.85)] }, 'expire')),
  entry('Energy Orb', 'Projectile', 'projectile', 'slow heavy terrain-digging orb', 'Slow, dense arcane orb that chips through stone and knocks foes back.', oneSpell(makeBoltSpell({ speed: 15, dur: 2.0, body: 0.16, radius: 1.6, mods: [motion.gravity(0.05)], ch: [harm(0.6), kin(0.25), rad(0.15)] }))),
  entry('Energy Orb With A Trigger', 'Projectile', 'projectile', 'Energy Orb -> contact port -> payload', 'Slow digging Energy Orb casting a payload at the struck rock or enemy.', makeRelayMagic({ speed: 15, dur: 2.0, body: 0.16, radius: 1.4, mods: [motion.gravity(0.05)] }, 'contact')),
  entry('Energy Orb With A Timer', 'Projectile', 'projectile', 'Energy Orb -> expire port -> payload', 'Slow Energy Orb discharging a linked spell once its timer runs down.', makeRelayMagic({ speed: 15, dur: 0.85, body: 0.16, radius: 1.4, mods: [motion.gravity(0.05)] }, 'expire')),
  entry('Magic Arrow', 'Projectile', 'projectile', 'fast accurate precision arrow', 'Crisp high-velocity enchanted arrow with minimal drop and strong pierce-feel.', oneSpell(makeBoltSpell({ speed: 46, dur: 1.4, body: 0.06, radius: 0.75, mods: [motion.gravity(0.08)], ch: [harm(0.55), kin(0.35), rad(0.1)] }))),
  entry('Magic Arrow With Trigger', 'Projectile', 'projectile', 'Magic Arrow -> contact port -> payload', 'Fast accurate Magic Arrow delivering a payload on direct hit.', makeRelayMagic({ speed: 46, dur: 1.4, body: 0.06, mods: [motion.gravity(0.08)] }, 'contact')),
  entry('Magic Arrow With Timer', 'Projectile', 'projectile', 'Magic Arrow -> expire port -> payload', 'Fast Magic Arrow firing a linked payload after mid-air timer expiry.', makeRelayMagic({ speed: 46, dur: 0.55, body: 0.06, mods: [motion.gravity(0.08)] }, 'expire')),
  entry('Magic Bolt', 'Projectile', 'projectile', 'sturdy arcane bolt with knockback', 'Reliable glowing arcane bolt with moderate speed and solid knockback.', oneSpell(makeBoltSpell({ speed: 32, dur: 1.5, body: 0.09, radius: 1.0, dir: [0.4, 0.6, 0], mods: [motion.gravity(0.12)], ch: [harm(0.45), kin(0.4), rad(0.15)] }))),
  entry('Magic Bolt With Trigger', 'Projectile', 'projectile', 'Magic Bolt -> contact port -> payload', 'Magic Bolt delivering a linked spell upon impact.', makeRelayMagic({ speed: 32, dur: 1.5, body: 0.09, mods: [motion.gravity(0.12)] }, 'contact')),
  entry('Magic Bolt With Timer', 'Projectile', 'projectile', 'Magic Bolt -> expire port -> payload', 'Magic Bolt triggering its payload when the flight fuse runs out.', makeRelayMagic({ speed: 32, dur: 0.6, body: 0.09, mods: [motion.gravity(0.12)] }, 'expire')),
  entry('Arrow', 'Projectile', 'projectile', 'parabolic gravity physical arrow', 'Sharp wooden-and-steel physical arrow following a classic gravity arc.', oneSpell(makeBoltSpell({ speed: 34, dur: 2.0, body: 0.06, radius: 0.65, mods: [motion.gravity(0.85)], ch: [harm(0.7), kin(0.3)] }))),
  entry('Firebolt', 'Projectile', 'projectile', 'arcing bouncy firebolt + heat trail', 'Classic explosive Firebolt arching through the air with a fiery tail.', oneSpell(makeBoltSpell({ speed: 22, dur: 2.0, body: 0.12, radius: 2.2, dir: [1, 0, 0], mods: [motion.gravity(0.55), motion.bounce(1), motion.restitution(0.65)], ch: [heat(0.55), harm(0.25), kin(0.2)], trail: { ch: [heat(1)], radius: 0.7 } })), { featured: true }),
  entry('Firebolt With Trigger', 'Projectile', 'projectile', 'Firebolt -> contact port -> secondary fireburst', 'Arcing Firebolt delivering a linked spell right inside its explosion.', makeRelayMagic({ speed: 22, dur: 2.0, body: 0.12, mods: [motion.gravity(0.55)], ch: [heat(0.6), kin(0.4)] }, 'contact')),
  entry('Large Firebolt', 'Projectile', 'projectile', 'heavy firebolt -> 3.2m fiery shockwave', 'Bigger, heavier Firebolt exploding into a scorching 3.2m blast.', oneSpell(makeBoltSpell({ speed: 19, dur: 2.2, body: 0.16, radius: 3.2, dir: [1, 0, 0], mods: [motion.gravity(0.65), motion.bounce(1), motion.restitution(0.6)], ch: [heat(0.55), harm(0.25), kin(0.2)], trail: { ch: [heat(1)], radius: 0.9 } }))),
  entry('Giant Firebolt', 'Projectile', 'projectile', 'massive arcing firebolt -> 4.4m blast', 'Colossal Firebolt that leaves a blazing trail and erupts in a 4.4m shockwave.', oneSpell(makeBoltSpell({ speed: 16, dur: 2.4, body: 0.22, radius: 4.4, dir: [1, 0, 0], mods: [motion.gravity(0.75)], ch: [heat(0.5), harm(0.3), kin(0.2)], trail: { ch: [heat(0.7), lava(0.3)], radius: 1.1 } }))),
  entry('Odd Firebolt', 'Projectile', 'projectile', 'erratic high-jitter bouncy firebolt', 'Unpredictably wobbling, triple-bouncing firebolt with wild flight.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.6, body: 0.12, radius: 2.4, dir: [1, 0, 0], mods: [motion.gravity(0.35), motion.bounce(3), motion.restitution(0.85), motion.jitter(2.2)], ch: [heat(0.55), harm(0.25), kin(0.2)], trail: { ch: [heat(1)], radius: 0.7 } }))),
  entry('Fireball', 'Projectile', 'projectile', 'straight blazing orb + trail + 2.8m burst', 'Straight-flying fiery sphere leaving flames and detonating cleanly.', oneSpell(makeBoltSpell({ speed: 20, dur: 1.8, body: 0.14, radius: 2.8, dir: [1, 0, 0], mods: [motion.gravity(0.15)], ch: [heat(0.6), harm(0.2), kin(0.2)], trail: { ch: [heat(1)], radius: 0.85 } }))),
  entry('Firebomb', 'Projectile', 'projectile', 'lobbed incendiary bomb -> heat + oil splash', 'Lobbed incendiary flask that splashes flammable oil and ignites it.', oneSpell(makeBoltSpell({ speed: 13, dur: 2.0, body: 0.14, radius: 2.6, dir: [1, 0, 0], mods: [motion.gravity(0.85), motion.bounce(2), motion.restitution(0.55)], ch: [heat(0.5), oil(0.3), kin(0.2)] }))),
  entry('Flamethrower', 'Projectile', 'projectile', 'count=5 high-drag buoyant flame gout', 'Short-range gout of five billowing, rising fire wisps.', oneSpell(makeBoltSpell({ speed: 18, dur: 0.65, count: 5, spread: 0.32, body: 0.1, radius: 1.1, mods: [motion.gravity(-0.25), motion.drag(2.2)], ch: [heat(0.85), rad(0.15)] }))),
  entry('Magic Missile', 'Projectile', 'projectile', 'thrust-accelerating rocket + 3.0m shockwave', 'Self-propelled arcane rocket that accelerates in flight and explodes violently.', oneSpell(makeBoltSpell({ speed: 14, dur: 2.2, body: 0.14, radius: 3.0, dir: [1, 0, 0], mods: [motion.gravity(0.05), motion.thrust(1.8)], ch: [heat(0.45), harm(0.35), kin(0.2)], trail: { ch: [heat(0.6), smoke(0.4)], radius: 0.65 } })), { featured: true }),
  entry('Large Magic Missile', 'Projectile', 'projectile', 'heavy accelerating rocket -> 4.4m shockwave', 'Heavy magic rocket punching craters with a wide 4.4m blast.', oneSpell(makeBoltSpell({ speed: 13, dur: 2.4, body: 0.18, radius: 4.4, dir: [1, 0, 0], mods: [motion.gravity(0.08), motion.thrust(1.6)], ch: [heat(0.45), harm(0.35), kin(0.2)], trail: { ch: [heat(0.6), smoke(0.4)], radius: 0.85 } }))),
  entry('Giant Magic Missile', 'Projectile', 'projectile', 'colossal rocket -> 6.2m shockwave + rubble', 'Massive guided-feel demolition rocket showering debris across 6.2m.', oneSpell(makeBoltSpell({ speed: 11, dur: 2.6, body: 0.24, radius: 6.2, dir: [1, 0, 0], mods: [motion.gravity(0.1), motion.thrust(1.5)], ch: [heat(0.45), harm(0.35), kin(0.2)], trail: { ch: [heat(0.6), smoke(0.4)], radius: 1.0 } }))),
  entry('Bomb', 'Projectile', 'projectile', 'heavy rolling timed bomb -> 4.0m blast', 'Classic iron Noita bomb: lobbed, bounces to rest, then blasts a huge crater.', oneSpell(makeBoltSpell({ speed: 8, dur: 2.4, body: 0.22, radius: 4.0, dir: [1, 0, 0], mods: [motion.gravity(0.95), motion.bounce(3), motion.restitution(0.45)], ch: [harm(0.5), kin(0.3), heat(0.2)] })), { aim: 'floor' }),
  entry('Dynamite', 'Projectile', 'projectile', 'quick-fuse thrown explosive stick', 'Fast-thrown mining stick with crisp 1.4s fuse and clean rock-blasting punch.', oneSpell(makeBoltSpell({ speed: 15, dur: 1.4, body: 0.14, radius: 3.2, dir: [1, 0, 0], mods: [motion.gravity(0.85), motion.bounce(2), motion.restitution(0.4)], ch: [harm(0.5), kin(0.3), heat(0.2)] }))),
  entry('Glitter Bomb', 'Projectile', 'projectile', 'Magic 2-stage: lobbed bomb -> 8 bouncing explosive glitter sparks', 'Explosive canister that erupts into 8 bouncing mini-bomblets scattering across the floor.', chainMagic(
    spell([
      propagate({ duration: 1.4, scope: spatial.ballistic({ speed: 12, bodyRadius: 0.18 }), modifiers: [motion.gravity(0.85), motion.bounce(2), motion.restitution(0.5)] }),
      emit({ scope: spatial.sphere(2.4, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.4), rad(0.3), kin(0.3)] }),
      port(0),
    ], [edge(0, 'end', 1, 0.35), edge(0, 'end', 2, 0.65)]),
    spell([
      propagate({ duration: 1.1, count: 8, scope: spatial.ballistic({ speed: 11, spread: Math.PI, fan: 1, bodyRadius: 0.06 }), modifiers: [motion.gravity(0.6), motion.bounce(3), motion.restitution(0.8)] }),
      emit({ scope: spatial.sphere(1.2, 1), channels: [heat(0.45), rad(0.35), kin(0.2)] }),
    ], [edge(0, 'end', 1, 1)]),
  )),
  entry('Bomb Cart', 'Projectile', 'projectile', 'self-propelled rolling explosive minecart', 'Motorized rolling bomb cart that hugs floors before exploding violently.', oneSpell(makeBoltSpell({ speed: 10, dur: 2.6, body: 0.24, radius: 4.2, dir: [1, 0, 0], mods: [motion.gravity(1.1), motion.bounce(6), motion.restitution(0.82), motion.thrust(0.5)], ch: [harm(0.45), heat(0.35), kin(0.2)] })), { aim: 'floor' }),
  entry('Fireworks!', 'Projectile', 'projectile', 'Magic 2-stage: rising rocket -> 10-way starry radial burst', 'Skyward thrust rocket that blooms into 10 dazzling incandescent firework stars.', chainMagic(
    spell([
      propagate({ duration: 0.9, scope: spatial.ballistic({ speed: 14, pitch: 0.35, bodyRadius: 0.1 }), modifiers: [motion.gravity(0.15), motion.thrust(1.2)] }),
      port(0),
    ], [edge(0, 'end', 1, 1)]),
    spell([
      propagate({ duration: 0.55, count: 10, scope: spatial.ballistic({ speed: 12, spread: Math.PI, fan: 1, bodyRadius: 0.06 }), modifiers: [motion.gravity(0.25)] }),
      emit({ scope: spatial.sphere(1.5, 1), channels: [heat(0.45), rad(0.4), kin(0.15)] }),
    ], [edge(0, 'end', 1, 1)]),
  )),
  entry('Giga Holy Bomb', 'Projectile', 'projectile', 'colossal bouncing sacred bomb -> 9.2m golden blast', 'Enormous bouncing holy warhead obliterating everything in a 9.2m radiant wave.', oneSpell(spell([
    propagate({ duration: 2.6, scope: spatial.ballistic({ speed: 8, bodyRadius: 0.34 }), modifiers: [motion.gravity(0.9), motion.bounce(4), motion.restitution(0.55)] }),
    emit({ duration: 2.6, scope: spatial.sphere(1.8, 1), channels: [rad(1)] }),
    emit({ scope: spatial.sphere(9.2, 1.3), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.45), kin(0.35), rad(0.2)] }),
  ], [edge(0, 'start', 1, 0.08), edge(0, 'end', 2, 0.92)]))),
  entry('Giga Nuke', 'Projectile', 'projectile', 'apocalyptic warhead: growing fireball + 14m wave + rubble', 'Maximum-yield thermonuclear warhead flattening terrain and burying the arena in rubble.', oneSpell(spell([
    propagate({ duration: 2.4, scope: spatial.ballistic({ speed: 10, bodyRadius: 0.36 }), modifiers: [motion.gravity(0.95)] }),
    emit({ duration: 1.2, scope: spatial.sphere(3.2, 1), aspects: [spatial.growth(4.5)], channels: [heat(0.5), harm(0.35), kin(0.15)] }),
    emit({ scope: spatial.sphere(14.0, 1.3), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.45), kin(0.4), rad(0.15)] }),
    emit({ onset: 1.0, duration: 2.0, scope: spatial.sphere(12.0, 0.4), channels: [granular(0.65), heat(0.35)] }),
  ], [edge(0, 'end', 1, 0.3), edge(0, 'end', 2, 0.52), edge(0, 'end', 3, 0.18)]))),
  entry('Earthquake', 'Projectile', 'projectile', 'seismic shock + delayed crumbling ceiling rubble', 'Triggers a violent tectonic tremor followed by crushing falling stone debris.', oneSpell(spell([
    emit({ duration: 0.6, scope: spatial.sphere(7.5, 0.8), aspects: spatial.dir([1, 0, 0]), channels: [kin(0.6), harm(0.4)] }),
    emit({ onset: 0.65, duration: 2.2, scope: spatial.sphere(7.5, 0.35), channels: [granular(0.55), harm(0.3), kin(0.15)] }),
  ], [], [0.4, 0.6]))),
  entry('Dormant Crystal', 'Projectile', 'projectile', 'stationary glowing crystal awaiting remote detonation', 'Lobbed crystal that embeds quietly on terrain until detonated by an explosion.', oneSpell(spell([
    propagate({ duration: 0.55, scope: spatial.ballistic({ speed: 11, bodyRadius: 0.14 }), modifiers: [motion.gravity(0.75)] }),
    emit({ duration: 6.0, scope: spatial.sphere(1.2, 0.8), channels: [rad(0.6), solid(0.4)] }),
  ], [edge(0, 'end', 1, 1)]))),
  entry('Dormant Crystal With Trigger', 'Projectile', 'projectile', 'Dormant Crystal -> expire/contact port -> payload', 'Lobbed crystal that releases its linked spell when shattered or triggered.', makeRelayMagic({ speed: 11, dur: 0.6, body: 0.14, mods: [motion.gravity(0.75)], ch: [rad(0.7), harm(0.3)] }, 'end')),
  entry('Unstable Crystal With Trigger', 'Projectile', 'projectile', 'Magic 3-stage: lobbed crystal -> proximity sense gate -> payload', 'Proximity-sensing crystal mine that fires a linked spell when an enemy approaches.', chainMagic(
    spell([
      propagate({ duration: 0.55, scope: spatial.ballistic({ speed: 11, bodyRadius: 0.15 }), modifiers: [motion.gravity(0.7)] }),
      port(0),
    ], [edge(0, 'end', 1, 1)]),
    spell([
      gate({ trigger: 'sense', sensor: P('kinetic'), threshold: 8, duration: 9, cooldown: 0.5, perFire: 1, scope: spatial.sphere(3.4, 1) }),
      emit({ scope: spatial.sphere(3.2, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.55), kin(0.45)] }),
      port(0),
    ], [edge(0, 'start', 1, 0.4), edge(0, 'start', 2, 0.6)]),
    leafSpell(emit({ scope: spatial.sphere(2.8, 1.1), channels: [heat(0.6), elec(0.4)] })),
  )),
  entry('Dropper Bolt', 'Projectile', 'projectile', 'heavy plummeting gravity(1.8) crater bolt', 'Dense bolt that plummets sharply downward and explodes on impact.', oneSpell(makeBoltSpell({ speed: 14, dur: 1.8, body: 0.12, radius: 2.2, dir: [1, 0, 0], mods: [motion.gravity(1.8)], ch: [harm(0.55), kin(0.45)] }))),
  entry('Burst Of Air', 'Projectile', 'projectile', 'pure forward kinetic gust cone', 'Harmless high-impulse blast of compressed air pushing creatures and debris away.', oneSpell(leafSpell(emit({ scope: spatial.cone(4.8, 0.55, 0.4), aspects: spatial.dir([0.2, 0.8, 0]), channels: [kin(1)] })))),
  entry('Digging Bolt', 'Projectile', 'projectile', 'short-range stone-chipping mining bolt', 'Very short-range excavation spark tailored for carving soft soil and rock.', oneSpell(makeBoltSpell({ speed: 18, dur: 0.16, body: 0.1, radius: 0.9, mods: [motion.gravity(0)], ch: [harm(0.85), kin(0.15)] }))),
  entry('Digging Blast', 'Projectile', 'projectile', 'wider short-range excavation cone', 'Wider, stronger mining pulse that clears soft terrain swiftly.', oneSpell(leafSpell(emit({ scope: spatial.cone(2.6, 0.35, 0.4), channels: [harm(0.8), kin(0.2)] })))),
  entry('Luminous Drill With Timer', 'Projectile', 'projectile', 'line drill beam + expire port -> continuation', 'Luminous Drill that casts a linked spell at the tip of its beam.', finishNoitaMagic((() => {
    const drill = spell([
      propagate({ duration: 0.12, scope: spatial.ballistic({ speed: 30, bodyRadius: 0.08 }), modifiers: [motion.gravity(0), motion.pierce(8)] }),
      emit({ duration: 0.14, scope: spatial.line(3.8, 0.22, 0.3), channels: [harm(0.65), rad(0.2), kin(0.15)] }),
      port(0),
    ], [edge(0, 'start', 1, 0.4), edge(0, 'expire', 2, 0.6)]);
    const pay = leafSpell(emit({ scope: spatial.line(4.5, 0.25, 0.3), channels: [harm(0.6), elec(0.4)] }));
    return attach(single(LEX, drill, reg), { instance: 0, port: 0 }, single(LEX, pay, reg), reg);
  })())),
  entry('Concentrated Light', 'Projectile', 'projectile', 'pinpoint 9.5m emerald laser beam', 'Tight, instant beam of concentrated light slicing straight along the aim line.', oneSpell(leafSpell(emit({ duration: 0.18, scope: spatial.line(9.5, 0.16, 0.25), channels: [harm(0.5), rad(0.35), heat(0.15)] })))),
  entry('Intense Concentrated Light', 'Projectile', 'projectile', 'heavy sustained 12m beam with recoil punch', 'High-powered sustained emerald laser searing enemies and stone alike.', oneSpell(spell([
    emit({ duration: 0.2, scope: spatial.line(12, 0.14, 0.2), channels: [rad(1)] }),
    emit({ onset: 0.2, duration: 0.8, scope: spatial.line(12, 0.3, 0.2), channels: [harm(0.5), heat(0.3), rad(0.2)] }),
  ], [], [0.1, 0.9]))),
  entry('Pinpoint Of Light', 'Projectile', 'projectile', 'delayed focus telegraph -> razor 14m flash-beam', 'Charges briefly as a pinpoint spark, then discharges a razor-thin long-range beam.', oneSpell(spell([
    emit({ duration: 0.38, scope: spatial.sphere(0.6, 1), channels: [rad(1)] }),
    emit({ onset: 0.38, duration: 0.16, scope: spatial.line(14, 0.14, 0.15), channels: [harm(0.65), rad(0.25), kin(0.1)] }),
  ], [], [0.1, 0.9]))),
  entry('Plasma Cutter', 'Projectile', 'projectile', 'short high-intensity rock-cutting plasma torch', 'Focused 5.5m plasma torch engineered to slice through dense brickwork and steel.', oneSpell(leafSpell(emit({ duration: 1.8, scope: spatial.line(5.5, 0.32, 0.2), channels: [harm(0.65), heat(0.35)] })))),
  entry('Death Cross', 'Projectile', 'projectile', 'delayed telegraph -> 4.5m orthogonal cross blast', 'Glowing stationary cross telegraph that erupts into orthogonal cutting beams.', oneSpell(spell([
    emit({ duration: 0.6, scope: spatial.sphere(0.8, 1), channels: [rad(1)] }),
    emit({ onset: 0.6, duration: 0.14, scope: spatial.line(4.5, 0.35, 0.4), channels: [harm(0.55), kin(0.3), heat(0.15)] }),
    emit({ onset: 0.6, duration: 0.14, scope: spatial.wall(4.5, 0.38, 0.4), channels: [harm(0.55), kin(0.3), heat(0.15)] }),
  ], [], [0.1, 0.45, 0.45]))),
  entry('Holy Lance', 'Projectile', 'projectile', 'ultra-fast pierce(8) radiant lance', 'Blazing white lance moving at 68 m/s and skewering up to eight targets.', oneSpell(makeBoltSpell({ speed: 68, dur: 1.1, body: 0.07, radius: 0.85, contactHit: true, perContact: 0.25, mods: [motion.gravity(0), motion.pierce(8)], ch: [harm(0.55), rad(0.35), kin(0.1)] }))),
  entry('Thunder Charge', 'Projectile', 'projectile', 'crackling bouncy orb -> 4.6m electric blast', 'Heavy glowing thunder orb leaving sparks before erupting in a massive shockwave.', oneSpell(makeBoltSpell({ speed: 12, dur: 2.0, body: 0.18, radius: 4.6, dir: [1, 0, 0], mods: [motion.gravity(0.45), motion.bounce(2), motion.restitution(0.65)], ch: [elec(0.65), kin(0.25), rad(0.1)], trail: { ch: [elec(1)], radius: 1.1 } }))),
  entry('Ball Lightning', 'Projectile', 'projectile', 'count=3 drifting crackling electric spheres', 'Three slow, hovering balls of lightning zapping anything that wanders close.', oneSpell(makeBoltSpell({ speed: 8, dur: 2.6, count: 3, spread: 0.45, body: 0.14, radius: 1.8, mods: [motion.gravity(0), motion.drag(1.4), motion.jitter(0.5)], ch: [elec(0.8), rad(0.2)], trail: { ch: [elec(0.8), rad(0.2)], radius: 1.4, weight: 0.6 } }))),
  entry('Chain Bolt', 'Projectile', 'projectile', 'strong homing(5.2) + pierce(4) arcing shock', 'Arcing bolt of electricity that leaps automatically from enemy to enemy.', oneSpell(makeBoltSpell({ speed: 34, dur: 2.0, body: 0.09, radius: 1.3, contactHit: true, perContact: 0.28, mods: [motion.gravity(0), motion.homing(5.2), motion.pierce(4)], ch: [elec(0.7), kin(0.3)] })), { aim: 'off-target', featured: true }),
  entry('Iceball', 'Projectile', 'projectile', 'chilling icy orb + freeze trail -> 3.0m burst', 'Frosty globe trailing rime that bursts into a flash-freezing cold blast.', oneSpell(makeBoltSpell({ speed: 18, dur: 1.9, body: 0.14, radius: 3.0, dir: [1, 0, 0], mods: [motion.gravity(0.35)], ch: [freeze(0.65), harm(0.2), kin(0.15)], trail: { ch: [freeze(1)], radius: 0.9 } }))),
  entry('Acid Ball', 'Projectile', 'projectile', 'lobbed corrosive orb + acid trail -> 2.4m pool', 'Volatile sphere of green acid dripping puddles and splashing violently on hit.', oneSpell(makeBoltSpell({ speed: 17, dur: 1.9, body: 0.14, radius: 2.4, mods: [motion.gravity(0.55)], ch: [acid(0.85), harm(0.15)], trail: { ch: [acid(1)], radius: 0.85 } }))),
  entry('Slimeball', 'Projectile', 'projectile', 'bouncy viscous glob + sticky drag cloud', 'Bouncing blob of slime that bursts and slows targets in sticky goo.', oneSpell(spell([
    propagate({ duration: 2.0, scope: spatial.ballistic({ speed: 15, bodyRadius: 0.14 }), modifiers: [motion.gravity(0.65), motion.bounce(2), motion.restitution(0.7)] }),
    emit({ scope: spatial.sphere(2.2, 0.6), channels: [slime(0.8), kin(0.2)] }),
    modulate({ duration: 3.0, scope: spatial.sphere(2.2, 0.5), channels: [ch(P('drag'), 1, 0.7)] }),
  ], [edge(0, 'end', 1, 0.7), edge(0, 'end', 2, 0.3)]))),
  entry('Glue Ball', 'Projectile', 'projectile', 'sticky binding glob -> heavy drag immobilizer', 'Fires a wad of super-glue that binds creatures and objects nearly motionless.', oneSpell(spell([
    propagate({ duration: 1.8, scope: spatial.ballistic({ speed: 17, bodyRadius: 0.14 }), modifiers: [motion.gravity(0.6)] }),
    emit({ scope: spatial.sphere(2.0, 0.5), channels: [glue(1)] }),
    modulate({ duration: 4.0, scope: spatial.sphere(2.0, 0.5), channels: [ch(P('drag'), 1, 0.95)] }),
  ], [edge(0, 'end', 1, 0.55), edge(0, 'end', 2, 0.45)]))),
  entry('Cursed Sphere', 'Projectile', 'projectile', 'slow homing orb + curse drain aura', 'Ominous purple sphere that tracks foes and drains them with a venomous hex.', oneSpell(makeBoltSpell({ speed: 14, dur: 2.8, body: 0.14, radius: 2.0, mods: [motion.gravity(0), motion.homing(2.2)], ch: [curse(0.65), harm(0.35)], trail: { ch: [curse(1)], radius: 1.1, weight: 0.35 } }))),
  entry('Deadly Heal', 'Projectile', 'projectile', 'brief harm sting -> sustained heal on struck target', 'Perilous healing shot that stings sharply on contact before restoring heavy vitality.', oneSpell(spell([
    propagate({ duration: 1.5, scope: spatial.ballistic({ speed: 28, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.05)] }),
    emit({ scope: spatial.sphere(1.0, 1), channels: [harm(1)] }),
    emit({ onset: 0.15, duration: 2.5, scope: spatial.sphere(2.2, 0.5), channels: [healing(1)] }),
  ], [edge(0, 'end', 1, 0.08), edge(0, 'end', 2, 0.92)]))),
  entry('Healing Bolt', 'Projectile', 'projectile', 'fast gentle healing bolt', 'Beneficial bolt restoring health (or repairing structure) on whatever it strikes.', oneSpell(makeBoltSpell({ speed: 32, dur: 1.4, body: 0.08, radius: 1.0, mods: [motion.gravity(0.05)], ch: [healing(1)] }))),
  entry('Disc Projectile', 'Projectile', 'projectile', 'ricocheting razor disc (bounce=4)', 'Spinning serrated steel disc bouncing fiercely off cave walls.', oneSpell(makeBoltSpell({ speed: 26, dur: 2.6, body: 0.14, radius: 0.85, contactHit: true, mods: [motion.gravity(0.15), motion.bounce(4), motion.restitution(0.9)], ch: [harm(0.75), kin(0.25)] })), { aim: 'floor' }),
  entry('Summon Omega Sawblade', 'Projectile', 'projectile', 'gigantic recalling terrain-carving sawblade', 'Terrifying giant sawblade carving straight through rock and racing back to its caster.', oneSpell(makeBoltSpell({ speed: 18, dur: 4.0, body: 0.36, radius: 1.5, contactHit: true, perContact: 0.25, mods: [motion.gravity(0), motion.recall(5.5), motion.pierce(8), motion.bounce(4), motion.restitution(0.9)], ch: [harm(0.85), kin(0.15)], trail: { ch: [harm(1)], radius: 1.2, weight: 0.45 } })), { featured: true }),
  entry('Black Hole with Death Trigger', 'Projectile', 'projectile', 'Magic 2-stage: terrain-carving Black Hole -> end port -> implosion blast', 'Tunnel-carving Black Hole that fires a linked spell when the singularity collapses.', chainMagic(
    spell([
      propagate({ duration: 3.5, scope: spatial.ballistic({ speed: 3.6, bodyRadius: 0.45 }), modifiers: [motion.gravity(0), motion.pierce(12)] }),
      emit({ duration: 3.5, scope: spatial.sphere(2.2, 0.4), aspects: spatial.dir([-0.8, 0, 0.45]), channels: [harm(0.65), kin(0.35)] }),
      port(0),
    ], [edge(0, 'start', 1, 0.6), edge(0, 'end', 2, 0.4)]),
    leafSpell(emit({ scope: spatial.sphere(3.6, 1.1), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.5), heat(0.3), kin(0.2)] })),
  )),
  entry('White Hole', 'Projectile', 'projectile', 'slow piercing repulsive singularity + outward push', 'Luminous inverse singularity pushing creatures and projectiles violently outward.', oneSpell(spell([
    propagate({ duration: 4.0, scope: spatial.ballistic({ speed: 3.6, bodyRadius: 0.45 }), modifiers: [motion.gravity(0), motion.pierce(12)] }),
    emit({ duration: 4.0, scope: spatial.sphere(2.8, 0.4), aspects: spatial.dir([0.85, 0, -0.5]), channels: [rad(0.55), kin(0.45)] }),
    modulate({ duration: 3.5, scope: spatial.sphere(3.5, 1), channels: [ch(P('gravity'), 1, -0.5)] }),
  ], [edge(0, 'start', 1, 0.8), edge(0, 'start', 2, 0.2)]))),
  entry('Expanding Sphere', 'Projectile', 'projectile', 'slow carrier + growth(4.5) continuous aura', 'Hovering orb whose damaging energy radius swells steadily over its lifetime.', oneSpell(spell([
    propagate({ duration: 3.0, scope: spatial.ballistic({ speed: 4.0, bodyRadius: 0.16 }), modifiers: [motion.gravity(0), motion.drag(1.0)] }),
    emit({ duration: 3.0, scope: spatial.sphere(0.8, 0.4), aspects: [spatial.growth(4.5)], channels: [harm(0.5), kin(0.3), rad(0.2)] }),
  ], [edge(0, 'start', 1, 1)]))),
  entry('Path Of Dark Flame', 'Projectile', 'projectile', 'slow carrier leaving persistent cursed dark flames', 'Slow orb laying down a lingering trail of scorching, cursed violet fire.', oneSpell(makeBoltSpell({ speed: 6.5, dur: 3.6, body: 0.16, radius: 1.6, mods: [motion.gravity(0), motion.pierce(6)], ch: [heat(0.5), curse(0.3), harm(0.2)], trail: { ch: [heat(0.5), curse(0.3), harm(0.2)], radius: 1.3, weight: 0.75 } }))),
  entry('Spiral Shot', 'Projectile', 'projectile', 'count=4 spiral-path arcane bolts', 'Four magical bolts spiraling rapidly outward around the aim axis.', oneSpell(makeBoltSpell({ speed: 20, dur: 2.2, count: 4, spread: 0.75, body: 0.08, radius: 1.0, mods: [motion.gravity(0), modCh('spiral', 0.75)], ch: [harm(0.5), rad(0.3), kin(0.2)] }))),
  entry('Magic Guard', 'Projectile', 'projectile', 'count=3 true-orbit protective caster orbs', 'Three glowing orbs orbiting the caster to deflect and bruise nearby foes.', oneSpell(makeBoltSpell({ speed: 10, dur: 5.5, count: 3, spread: Math.PI, body: 0.1, radius: 1.1, contactHit: true, mods: [motion.gravity(0), motion.pierce(4), modCh('true-orbit', 0.7)], ch: [shield(0.55), harm(0.25), rad(0.2)] }))),
  entry('Big Magic Guard', 'Projectile', 'projectile', 'count=6 wider true-orbit protective ring', 'Six luminous defensive orbs spinning in a wider protective orbit around the caster.', oneSpell(makeBoltSpell({ speed: 12, dur: 6.5, count: 6, spread: Math.PI, body: 0.12, radius: 1.3, contactHit: true, mods: [motion.gravity(0), motion.pierce(6), modCh('true-orbit', 0.85)], ch: [shield(0.5), harm(0.3), rad(0.2)] }))),
  entry('Prickly Spore Pod', 'Projectile', 'projectile', 'Magic 2-stage: bouncy pod -> 10-way piercing thorn burst', 'Lobbed botanical pod that settles and explodes into 10 sharp piercing spikes.', chainMagic(
    spell([
      propagate({ duration: 1.3, scope: spatial.ballistic({ speed: 12, bodyRadius: 0.16 }), modifiers: [motion.gravity(0.8), motion.bounce(2), motion.restitution(0.45)] }),
      port(0),
    ], [edge(0, 'end', 1, 1)]),
    spell([
      propagate({ duration: 0.7, count: 10, scope: spatial.ballistic({ speed: 18, spread: Math.PI, fan: 1, bodyRadius: 0.05 }), modifiers: [motion.gravity(0.2), motion.pierce(2)] }),
      emit({ scope: spatial.sphere(0.75, 1), channels: [harm(0.7), poison(0.3)] }),
    ], [edge(0, 'end', 1, 1)]),
  )),
  entry('Infestation', 'Projectile', 'projectile', 'count=12 bouncing jittering scatter swarm', 'Sprays 12 fast, erratic bouncing bolts flooding tight rooms with ricochets.', oneSpell(makeBoltSpell({ speed: 24, dur: 1.8, count: 12, spread: 1.4, body: 0.06, radius: 0.65, contactHit: true, mods: [motion.gravity(0.25), motion.bounce(3), motion.restitution(0.85), motion.jitter(1.8)], ch: [harm(0.6), kin(0.4)] }))),
  entry('Rock', 'Projectile', 'projectile', 'heavy rolling solid boulder', 'Conjures and hurls a heavy physical boulder that crushes enemies on momentum.', oneSpell(makeBoltSpell({ speed: 12, dur: 2.8, body: 0.34, radius: 1.2, contactHit: true, mods: [motion.gravity(1.0), motion.bounce(4), motion.restitution(0.45)], ch: [solid(0.55), kin(0.45)] }))),
  entry('Blood Mist', 'Projectile', 'projectile', 'slow high-drag crimson blood mist', 'Slow drifting cloud of blood that coats creatures and pools on floors.', oneSpell(makeBoltSpell({ speed: 4.0, dur: 4.5, body: 0.24, radius: 2.2, mods: [motion.gravity(0), motion.drag(1.6), motion.pierce(8)], ch: [blood(1)], trail: { ch: [blood(1)], radius: 2.0, weight: 0.8 } }))),
  entry('Mist Of Spirits', 'Projectile', 'projectile', 'slow high-drag intoxicating whiskey mist', 'Drifting vapor of volatile spirits that drenches enemies (priming Drunk explosions!).', oneSpell(makeBoltSpell({ speed: 4.0, dur: 4.5, body: 0.24, radius: 2.2, mods: [motion.gravity(0), motion.drag(1.6), motion.pierce(8)], ch: [alcohol(1)], trail: { ch: [alcohol(1)], radius: 2.0, weight: 0.8 } }))),
  entry('Slime Mist', 'Projectile', 'projectile', 'slow viscous mist + drag slow field', 'Thick cloud of sticky slime slowing everything caught inside it.', oneSpell(spell([
    propagate({ duration: 4.5, scope: spatial.ballistic({ speed: 3.6, bodyRadius: 0.24 }), modifiers: [motion.gravity(0), motion.drag(1.6), motion.pierce(8)] }),
    emit({ duration: 4.5, scope: spatial.sphere(2.2, 0.4), channels: [slime(1)] }),
    modulate({ duration: 4.5, scope: spatial.sphere(2.2, 0.4), channels: [ch(P('drag'), 1, 0.65)] }),
  ], [edge(0, 'start', 1, 0.7), edge(0, 'start', 2, 0.3)]))),
  entry('Toxic Mist', 'Projectile', 'projectile', 'slow lingering toxic sludge vapor', 'Lingering green cloud of corrosive toxic mist.', oneSpell(makeBoltSpell({ speed: 3.8, dur: 4.5, body: 0.24, radius: 2.2, mods: [motion.gravity(0), motion.drag(1.6), motion.pierce(8)], ch: [toxic(1)], trail: { ch: [toxic(1)], radius: 2.0, weight: 0.8 } }))),
  entry('Flock Of Ducks', 'Projectile', 'projectile', 'count=7 homing jittering summoned ducks', 'Unleashes a chaotic quacking flock of seven homing summoned ducks.', oneSpell(makeBoltSpell({ speed: 14, dur: 3.0, count: 7, spread: 0.8, body: 0.14, radius: 1.0, mods: [motion.gravity(0.1), motion.homing(2.4), motion.jitter(1.4)], ch: [creature(0.55), kin(0.45)] }))),
  entry('Hookbolt', 'Projectile', 'projectile', 'fast bolt -> inward radial yank (-dir)', 'Launches a grappling bolt that yanks struck targets sharply inward.', oneSpell(makeBoltSpell({ speed: 46, dur: 1.0, body: 0.08, radius: 1.6, dir: [-1, 0, 0], mods: [motion.gravity(0.05)], ch: [kin(0.75), harm(0.25)] }))),
  entry('Eldritch Portal', 'Projectile', 'projectile', 'Magic 2-stage: lobbed rift -> periodic tentacle-lashing portal', 'Opens an otherworldly void rift that periodically lashes nearby enemies.', chainMagic(
    spell([
      propagate({ duration: 0.65, scope: spatial.ballistic({ speed: 12, bodyRadius: 0.18 }), modifiers: [motion.gravity(0.35)] }),
      port(0),
    ], [edge(0, 'end', 1, 1)]),
    spell([
      gate({ trigger: 'periodic', duration: 4.5, cooldown: 0.55, perFire: 0.2, scope: spatial.sphere(3.5, 1), aspects: [spatial.sweep(2.1)] }),
      emit({ duration: 0.18, scope: spatial.line(4.5, 0.4, 0.35), channels: [harm(0.6), curse(0.4)] }),
    ], [edge(0, 'start', 1, 1)]),
  )),
  entry('Summon Deercoy', 'Projectile', 'projectile', 'summons a charming decoy creature', 'Conjures an alluring decoy creature that draws enemies toward it.', oneSpell(spell([
    propagate({ duration: 0.5, scope: spatial.ballistic({ speed: 9, bodyRadius: 0.2 }), modifiers: [motion.gravity(0.8)] }),
    emit({ duration: 4.0, scope: spatial.sphere(3.0, 0.5), channels: [creature(0.5), charm(0.5)] }),
  ], [edge(0, 'end', 1, 1)]))),
  entry('Summon Egg', 'Projectile', 'projectile', 'lobbed egg hatching a friendly creature', 'Throws a fragile egg that hatches an allied creature where it breaks.', oneSpell(makeBoltSpell({ speed: 13, dur: 1.6, body: 0.14, radius: 1.2, mods: [motion.gravity(0.85)], ch: [creature(1)] }))),
  entry('Summon Hollow Egg', 'Projectile', 'projectile', 'Magic link: lobbed egg -> end port -> stored spell', 'Lobbed hollow egg shell that releases a stored payload spell when cracked open.', makeRelayMagic({ speed: 13, dur: 1.5, body: 0.14, mods: [motion.gravity(0.85)], ch: [solid(0.5), kin(0.5)] }, 'end')),
  entry('Summon Explosive Box', 'Projectile', 'projectile', 'Magic 2-stage: gunpowder crate -> kinetic sense blast', 'Drops a volatile explosive crate that detonates violently when struck.', chainMagic(
    spell([
      propagate({ duration: 0.45, scope: spatial.ballistic({ speed: 8, bodyRadius: 0.22 }), modifiers: [motion.gravity(0.9)] }),
      emit({ scope: spatial.sphere(0.9, 0.5), channels: [solid(0.5), gunpowder(0.5)] }),
      port(0),
    ], [edge(0, 'end', 1, 0.15), edge(0, 'end', 2, 0.85)]),
    spell([
      gate({ trigger: 'sense', sensor: P('kinetic'), threshold: 6, duration: 8, cooldown: 0.5, perFire: 1, scope: spatial.sphere(2.2, 1) }),
      emit({ scope: spatial.sphere(3.6, 1.3), aspects: spatial.dir([1, 0, 0]), channels: [heat(0.45), harm(0.35), kin(0.2)] }),
    ], [edge(0, 'start', 1, 1)]),
  )),
  entry('Summon Large Explosive Box', 'Projectile', 'projectile', 'Magic 2-stage: large gunpowder crate -> 5.4m shockwave', 'Drops a massive unstable munitions crate primed for a 5.4m blast.', chainMagic(
    spell([
      propagate({ duration: 0.45, scope: spatial.ballistic({ speed: 7, bodyRadius: 0.3 }), modifiers: [motion.gravity(0.95)] }),
      emit({ scope: spatial.sphere(1.2, 0.5), channels: [solid(0.45), gunpowder(0.55)] }),
      port(0),
    ], [edge(0, 'end', 1, 0.15), edge(0, 'end', 2, 0.85)]),
    spell([
      gate({ trigger: 'sense', sensor: P('kinetic'), threshold: 6, duration: 8, cooldown: 0.5, perFire: 1, scope: spatial.sphere(2.6, 1) }),
      emit({ scope: spatial.sphere(5.4, 1.3), aspects: spatial.dir([1, 0, 0]), channels: [heat(0.45), harm(0.35), kin(0.2)] }),
    ], [edge(0, 'start', 1, 1)]),
  )),
  entry('Summon Fish', 'Projectile', 'projectile', 'flopping bouncy summoned fish', 'Conjures a slippery, flopping fish that bounces cheerfully across the floor.', oneSpell(makeBoltSpell({ speed: 11, dur: 2.2, body: 0.14, radius: 1.0, mods: [motion.gravity(0.85), motion.bounce(4), motion.restitution(0.75)], ch: [creature(0.6), liquid(0.4)] }))),
  entry('Summon Missile', 'Projectile', 'projectile', 'homing thrust-guided summoned rocket', 'Deploys a seeking guided missile that locks onto foes and detonates.', oneSpell(makeBoltSpell({ speed: 12, dur: 2.8, body: 0.16, radius: 3.2, dir: [1, 0, 0], mods: [motion.gravity(0.05), motion.homing(3.2), motion.thrust(1.4)], ch: [heat(0.45), harm(0.35), kin(0.2)] })), { aim: 'off-target' }),
  entry('Summon Rock Spirit', 'Projectile', 'projectile', 'summons a sturdy earth spirit ally', 'Summons a rocky elemental spirit that tumbles forward and batters enemies.', oneSpell(makeBoltSpell({ speed: 10, dur: 2.6, body: 0.24, radius: 1.6, mods: [motion.gravity(0.8), motion.homing(1.5)], ch: [creature(0.55), solid(0.25), kin(0.2)] }))),
  entry('Summon Tentacle', 'Projectile', 'projectile', 'whipping 6.2m line lash', 'Lashes out instantly with a shadowy eldritch tentacle that slashes and pulls.', oneSpell(leafSpell(emit({ duration: 0.24, scope: spatial.line(6.2, 0.45, 0.35), aspects: spatial.dir([-0.5, 0.5, 0]), channels: [harm(0.65), kin(0.35)] })))),
  entry('Summon Tentacle With Timer', 'Projectile', 'projectile', 'Tentacle lash + expire port -> follow-up spell', 'Eldritch tentacle that discharges a linked spell at the end of its lash.', finishNoitaMagic((() => {
    const tent = spell([
      propagate({ duration: 0.22, scope: spatial.ballistic({ speed: 26, bodyRadius: 0.14 }), modifiers: [motion.gravity(0), motion.pierce(4)] }),
      emit({ duration: 0.24, scope: spatial.line(6.0, 0.42, 0.35), channels: [harm(0.65), kin(0.35)] }),
      port(0),
    ], [edge(0, 'start', 1, 0.4), edge(0, 'expire', 2, 0.6)]);
    const pay = leafSpell(emit({ scope: spatial.sphere(2.2, 1.1), channels: [freeze(0.6), harm(0.4)] }));
    return attach(single(LEX, tent, reg), { instance: 0, port: 0 }, single(LEX, pay, reg), reg);
  })())),
  entry('Worm Launcher', 'Projectile', 'projectile', 'giant burrowing pierce(14) terrain-eating worm', 'Unleashes a massive tunnelling worm that chews clean through solid rock.', oneSpell(makeBoltSpell({ speed: 13, dur: 3.4, body: 0.32, radius: 1.8, mods: [motion.gravity(0.15), motion.pierce(14), motion.homing(1.6)], ch: [creature(0.4), harm(0.6)], trail: { ch: [harm(1)], radius: 1.5, weight: 0.65 } }))),
  entry('Teleport Bolt', 'Projectile', 'projectile', 'fast displacement bolt (demo.wand:teleport)', 'Warps the caster directly to wherever the bolt strikes or expires.', oneSpell(makeBoltSpell({ speed: 46, dur: 0.9, body: 0.06, radius: 1.0, mods: [motion.gravity(0.05)], ch: [tele(0.8), rad(0.2)] })), { featured: true }),
  entry('Small Teleport Bolt', 'Projectile', 'projectile', 'snappy short-fuse rapid teleport bolt', 'Noita’s beloved high-speed movement bolt: brief fuse, instant crisp blinks.', oneSpell(makeBoltSpell({ speed: 52, dur: 0.24, body: 0.05, radius: 0.85, mods: [motion.gravity(0)], ch: [tele(0.85), rad(0.15)] })), { featured: true }),
  entry('Homebringer Teleport Bolt', 'Projectile', 'projectile', 'inward teleport pull (-dir)', 'Warps any struck creature right back toward the caster.', oneSpell(makeBoltSpell({ speed: 42, dur: 1.0, body: 0.07, radius: 1.2, dir: [-1, 0, 0], mods: [motion.gravity(0.05)], ch: [tele(0.7), kin(0.3)] }))),
  entry('Return', 'Projectile', 'projectile', 'delayed spatial recall anchor (2.2s)', 'Marks a glowing temporal beacon and teleports the caster back to it when the fuse finishes.', oneSpell(spell([
    emit({ duration: 2.2, scope: spatial.sphere(1.2, 0.8), channels: [rad(1)] }),
    emit({ onset: 2.2, scope: spatial.sphere(2.2, 0.5), channels: [tele(0.8), rad(0.2)] }),
  ], [], [0.15, 0.85]))),
  entry('Swapper', 'Projectile', 'projectile', 'high-speed position-swapping bolt', 'Exchanges the positions of the caster and whatever creature it hits.', oneSpell(makeBoltSpell({ speed: 48, dur: 1.1, body: 0.07, radius: 1.0, mods: [motion.gravity(0.02)], ch: [tele(0.75), kin(0.25)] }))),

  // =========================================================================
  // 2. STATIC PROJECTILES (remaining 37 of 43 expressible; 6 flagships in noita.ts)
  // =========================================================================
  entry('Horizontal Barrier', 'Static Projectile', 'static', 'wall(6.5 × 0.35) sustained energy barrier', 'Suspends a lethal horizontal beam wall of crackling energy across the battlefield.', oneSpell(leafSpell(emit({ duration: 4.5, scope: spatial.wall(6.5, 0.35, 0.2), channels: [harm(0.55), elec(0.25), rad(0.2)] })))),
  entry('Vertical Barrier', 'Static Projectile', 'static', 'line(6.5 × 0.35) sustained energy beam', 'Projects a tall cutting vertical energy barrier.', oneSpell(leafSpell(emit({ duration: 4.5, scope: spatial.line(6.5, 0.35, 0.2), channels: [harm(0.55), elec(0.25), rad(0.2)] })))),
  entry('Square Barrier', 'Static Projectile', 'static', 'shell(3.6 × 0.45) perimeter energy cage', 'Surrounds the cast point with a closed cutting perimeter barrier.', oneSpell(leafSpell(emit({ duration: 4.5, scope: spatial.shell(3.6, 0.45, 0.2), channels: [harm(0.55), elec(0.25), rad(0.2)] })))),
  entry('Circle of Displacement', 'Static Projectile', 'static', 'sustained teleportation scatter ring', 'Mystic circle that randomly teleports creatures caught inside it.', makeCircleMagic([tele(0.75), rad(0.25)], 4.2, 4.0)),
  entry('Circle of Fervour', 'Static Projectile', 'static', 'sustained charm/berserk frenzy circle', 'Infuses creatures inside the circle with berserk ferocity.', makeCircleMagic([charm(0.7), heat(0.3)], 4.4, 5.0)),
  entry('Circle of Shielding', 'Static Projectile', 'static', 'shell(3.2) protective deflection dome', 'Raises a shimmering protective dome that shields against incoming projectiles.', makeCircleMagic([shield(0.75), kin(0.25)], 3.2, 5.5, undefined, spatial.shell(3.2, 0.6, 0.2)), { featured: true }),
  entry('Circle of Thunder', 'Static Projectile', 'static', 'crackling storm ring (elec + kin)', 'Electrifies a wide ring with continuous lightning arcs.', makeCircleMagic([elec(0.7), kin(0.2), rad(0.1)], 4.4, 4.5)),
  entry('Circle of Transmogrification', 'Static Projectile', 'static', 'sheep polymorph transformation ring', 'Transforms creatures entering the circle into harmless sheep.', makeCircleMagic([poly(0.8), rad(0.2)], 4.0, 4.5)),
  entry('Circle of Unstable Metamorphosis', 'Static Projectile', 'static', 'chaotic unstable polymorph ring', 'Chaotically polymorphs creatures inside into random monsters.', makeCircleMagic([poly(0.6), charm(0.25), rad(0.15)], 4.2, 4.5)),
  entry('Oil Cloud', 'Static Projectile', 'static', 'periodic gate pouring flammable oil', 'Conjures a dark cloud that rains slippery flammable oil.', makeCloudMagic([oil(1)])),
  entry('Blood Cloud', 'Static Projectile', 'static', 'periodic gate pouring crimson blood', 'Conjures an eerie cloud raining thick blood (priming Crit-on-Bloody!).', makeCloudMagic([blood(1)])),
  entry('Acid Cloud', 'Static Projectile', 'static', 'periodic gate pouring corrosive acid', 'Conjures a sizzling cloud raining rock-melting acid.', makeCloudMagic([acid(1)])),
  entry('Destruction', 'Static Projectile', 'static', 'wide 14m entity-annihilating radiant wave', 'Unleashes an immense screen-clearing purge wave obliterating nearby enemies.', oneSpell(leafSpell(emit({ scope: spatial.sphere(14, 0.3), channels: [harm(0.6), curse(0.25), rad(0.15)] })))),
  entry('Explosive Detonator', 'Static Projectile', 'static', '9m projectile/explosive detonation pulse', 'Emits a shockwave that detonates all nearby explosives and volatile projectiles.', oneSpell(leafSpell(emit({ scope: spatial.sphere(9.0, 0.4), aspects: spatial.dir([1, 0, 0]), channels: [convSpell(0.5), heat(0.25), kin(0.25)] })))),
  entry('Glittering Field', 'Static Projectile', 'static', 'periodic gate sparkling explosive field', 'Creates a glittering zone that pops with rapid mini-explosions over time.', oneSpell(spell([
    gate({ trigger: 'periodic', duration: 4.5, cooldown: 0.25, perFire: 0.12, scope: spatial.sphere(3.8, 0) }),
    emit({ scope: spatial.sphere(1.8, 1.0), channels: [heat(0.45), rad(0.35), kin(0.2)] }),
  ], [edge(0, 'start', 1, 1)]))),
  entry('Meteorisade', 'Static Projectile', 'static', 'Magic 2-stage: periodic sky gate -> falling blazing meteors', 'Calls down a cataclysmic storm of flaming meteors raining across the arena.', chainMagic(
    spell([
      gate({ trigger: 'periodic', duration: 5.5, cooldown: 0.65, perFire: 0.22, scope: spatial.sphere(6.0, 0) }),
      port(0),
    ], [edge(0, 'start', 1, 1)]),
    spell([
      propagate({ duration: 1.0, count: 2, scope: spatial.ballistic({ speed: 18, pitch: -1.1, spread: 0.4, fan: 1, bodyRadius: 0.24 }), modifiers: [motion.gravity(0.8)] }),
      emit({ scope: spatial.sphere(3.6, 1.3), aspects: spatial.dir([1, 0, 0]), channels: [heat(0.45), harm(0.35), lava(0.2)] }),
    ], [edge(0, 'end', 1, 1)]),
  ), { featured: true }),
  entry('Summon Fly Swarm', 'Static Projectile', 'static', 'count=6 homing buzzing fly swarm', 'Summons a swarm of six angry flies that pursue nearby enemies.', oneSpell(makeBoltSpell({ speed: 8, dur: 4.5, count: 6, spread: 1.2, body: 0.08, radius: 0.9, mods: [motion.gravity(0), motion.homing(2.8), motion.jitter(1.0)], ch: [creature(0.5), harm(0.5)] })), { aim: 'off-target' }),
  entry('Summon Firebug Swarm', 'Static Projectile', 'static', 'count=5 homing fiery firebug swarm', 'Summons five blazing firebugs that dive-bomb and ignite foes.', oneSpell(makeBoltSpell({ speed: 8, dur: 4.5, count: 5, spread: 1.1, body: 0.09, radius: 1.1, mods: [motion.gravity(0), motion.homing(2.6), motion.jitter(0.9)], ch: [creature(0.4), heat(0.6)] })), { aim: 'off-target' }),
  entry('Summon Wasp Swarm', 'Static Projectile', 'static', 'count=6 venomous homing wasp swarm', 'Summons six fast venomous wasps that sting and poison targets.', oneSpell(makeBoltSpell({ speed: 11, dur: 4.5, count: 6, spread: 1.0, body: 0.07, radius: 0.9, mods: [motion.gravity(0), motion.homing(3.4), motion.jitter(0.8)], ch: [creature(0.4), poison(0.6)] })), { aim: 'off-target' }),
  entry('Summon Friendly Fly', 'Static Projectile', 'static', 'persistent loyal homing fly ally', 'Conjures a hardy friendly fly companion that patrols and wards off threats.', oneSpell(makeBoltSpell({ speed: 9, dur: 6.0, body: 0.1, radius: 1.1, mods: [motion.gravity(0), motion.homing(3.0)], ch: [creature(0.6), shield(0.4)] }))),
  entry('Delayed Spellcast', 'Static Projectile', 'static', 'Magic link: stationary 1.2s timer -> triple burst', 'Suspends a glowing node in mid-air that casts a triple volley after 1.2 seconds.', finishNoitaMagic((() => {
    const timer = spell([
      propagate({ duration: 1.2, scope: spatial.ballistic({ speed: 0, bodyRadius: 0.14 }), modifiers: [motion.gravity(0)] }),
      emit({ duration: 1.2, scope: spatial.sphere(0.9, 0.8), channels: [rad(1)] }),
      port(0),
    ], [edge(0, 'start', 1, 0.12), edge(0, 'expire', 2, 0.88)]);
    const burst = makeBoltSpell({ speed: 28, dur: 1.0, count: 3, spread: 0.55, ch: [harm(0.55), kin(0.45)] });
    return attach(single(LEX, timer, reg), { instance: 0, port: 0 }, single(LEX, burst, reg), reg);
  })())),
  entry('Muodonmuutos', 'Static Projectile', 'static', 'wide polymorph + transmutation field', 'Ancient Finnish metamorphosis field warping both creatures and matter.', makeCircleMagic([poly(0.6), transmute(0.4)], 4.6, 4.5)),
  entry('Projectile Gravity Field', 'Static Projectile', 'static', 'inward vortex pulling & slowing projectiles', 'Creates a dense gravity well that captures passing projectiles and drags them inward.', oneSpell(spell([
    emit({ duration: 5.0, scope: spatial.sphere(4.8, 0.4), aspects: spatial.dir([-0.9, 0, 0.3]), channels: [kin(0.6), convSpell(0.4)] }),
    modulate({ duration: 5.0, scope: spatial.sphere(4.8, 0.5), channels: [ch(P('drag'), 1, 0.75)] }),
  ], [], [0.7, 0.3]))),
  entry('Projectile Thunder Field', 'Static Projectile', 'static', 'electrifying projectile-conversion aura', 'Electrifies projectiles crossing the field, turning them into arcing thunderbolts.', makeCircleMagic([elec(0.65), convSpell(0.35)], 4.6, 5.0)),
  entry('Projectile Transmutation Field', 'Static Projectile', 'static', 'turns incoming projectiles into harmless critters', 'Protective mystic zone transmuting hostile projectiles into harmless creatures.', makeCircleMagic([poly(0.5), convSpell(0.5)], 4.6, 5.0)),
  entry('Giga Black Hole', 'Static Projectile', 'static', 'expanding growth(3.8) stationary singularity', 'Stationary super-massive black hole expanding outward while devouring rock and bodies.', oneSpell(spell([
    emit({ duration: 5.5, scope: spatial.sphere(1.8, 0.35), aspects: [spatial.growth(3.8), ...spatial.dir([-0.85, 0, 0.55])], channels: [harm(0.65), kin(0.35)] }),
    modulate({ duration: 5.5, scope: spatial.sphere(6.5, 0.8), channels: [ch(P('gravity'), 1, -0.8)] }),
  ], [], [0.8, 0.2]))),
  entry('Omega Black Hole', 'Static Projectile', 'static', 'moving growth(4.5) super-singularity', 'Slowly drifting apocalyptic void consuming everything across an expanding 9m swath.', oneSpell(spell([
    propagate({ duration: 6.0, scope: spatial.ballistic({ speed: 2.2, bodyRadius: 0.55 }), modifiers: [motion.gravity(0), motion.pierce(16)] }),
    emit({ duration: 6.0, scope: spatial.sphere(2.2, 0.3), aspects: [spatial.growth(4.5), ...spatial.dir([-0.9, 0, 0.45])], channels: [harm(0.65), kin(0.25), rad(0.1)] }),
  ], [edge(0, 'start', 1, 1)]))),
  entry('Giga White Hole', 'Static Projectile', 'static', 'expanding growth(3.8) repulsive radiant star', 'Stationary expanding white singularity blasting debris and foes forcefully outward.', oneSpell(spell([
    emit({ duration: 5.5, scope: spatial.sphere(1.8, 0.35), aspects: [spatial.growth(3.8), ...spatial.dir([0.9, 0, -0.45])], channels: [rad(0.5), kin(0.35), harm(0.15)] }),
    modulate({ duration: 5.5, scope: spatial.sphere(6.5, 0.8), channels: [ch(P('gravity'), 1, -0.6)] }),
  ], [], [0.8, 0.2])), { featured: true }),
  entry('Omega White Hole', 'Static Projectile', 'static', 'moving growth(4.5) repulsive super-star', 'Drifting incandescent white hole hurling everything outward in a radiant tempest.', oneSpell(spell([
    propagate({ duration: 6.0, scope: spatial.ballistic({ speed: 2.2, bodyRadius: 0.55 }), modifiers: [motion.gravity(0), motion.pierce(16)] }),
    emit({ duration: 6.0, scope: spatial.sphere(2.2, 0.3), aspects: [spatial.growth(4.5), ...spatial.dir([0.9, 0, -0.45])], channels: [rad(0.45), kin(0.35), heat(0.2)] }),
  ], [edge(0, 'start', 1, 1)]))),
  entry('Explosion', 'Static Projectile', 'static', 'instant 3.4m concussive shockwave', 'Clean, instant omnidirectional concussive detonation.', makeExplosionMagic([harm(0.5), kin(0.35), heat(0.15)], 3.4)),
  entry('Explosion of Brimstone', 'Static Projectile', 'static', 'fiery sulfur detonation (3.8m)', 'Scorching sulfurous explosion bathing the area in intense flames.', makeExplosionMagic([heat(0.6), harm(0.25), kin(0.15)], 3.8)),
  entry('Explosion of Poison', 'Static Projectile', 'static', 'venomous toxin blast (3.8m)', 'Erupts into a choking green cloud of lethal poison.', makeExplosionMagic([poison(0.65), harm(0.2), kin(0.15)], 3.8)),
  entry('Explosion of Spirits', 'Static Projectile', 'static', 'drenching whiskey shockwave (4.0m)', 'Shatters a spectral cask of spirits, soaking everything nearby in alcohol.', makeExplosionMagic([alcohol(0.65), kin(0.2), heat(0.15)], 4.0)),
  entry('Explosion of Thunder', 'Static Projectile', 'static', 'blinding electric shockwave (4.2m)', 'Violent thunderclap discharging intense electrical shock across 4.2m.', makeExplosionMagic([elec(0.65), kin(0.25), rad(0.1)], 4.2)),
  entry('Magical Explosion', 'Static Projectile', 'static', 'arcane radiant blast (3.6m)', 'Pure magical shockwave bursting with radiance and force.', makeExplosionMagic([harm(0.45), rad(0.3), kin(0.25)], 3.6)),
  entry('Liquid Vacuum Field', 'Static Projectile', 'static', 'inward vortex drawing nearby liquids', 'Swirling suction field pulling all nearby liquids toward the center.', oneSpell(leafSpell(emit({ duration: 4.5, scope: spatial.sphere(5.0, 0.4), aspects: spatial.dir([-0.9, 0, 0.3]), channels: [liquid(0.5), kin(0.5)] })))),
  entry('Powder Vacuum Field', 'Static Projectile', 'static', 'inward vortex gathering powders & rubble', 'Swirling suction field drawing loose powders and granular debris inward.', oneSpell(leafSpell(emit({ duration: 4.5, scope: spatial.sphere(5.0, 0.4), aspects: spatial.dir([-0.9, 0, 0.3]), channels: [granular(0.5), kin(0.5)] })))),
  entry('Vacuum Field', 'Static Projectile', 'static', 'total suction vortex for bodies & projectiles', 'Powerful vacuum vortex dragging creatures, items, and projectiles into its core.', oneSpell(leafSpell(emit({ duration: 4.5, scope: spatial.sphere(5.6, 0.35), aspects: spatial.dir([-0.95, 0, 0.3]), channels: [kin(0.7), convSpell(0.3)] })))),

  // =========================================================================
  // 3. PASSIVE (all 4 expressible of 5; Torch is pure visual P)
  // =========================================================================
  entry('Energy Shield', 'Passive', 'passive', 'sustained 360° deflection shell around caster', 'Continuous energy dome around the caster deflecting incoming shots.', oneSpell(leafSpell(emit({ duration: 7.5, scope: spatial.shell(1.9, 0.45, 0.2), aspects: spatial.dir([1, 0, 0]), channels: [shield(0.7), kin(0.3)] }))), { featured: true }),
  entry('Energy Shield Sector', 'Passive', 'passive', 'directional forward shield cone', 'Focused forward shield arc blocking projectiles in the aim direction.', oneSpell(leafSpell(emit({ duration: 7.5, scope: spatial.cone(2.4, 0.45, 0.2), aspects: spatial.dir([0, 1, 0]), channels: [shield(0.75), kin(0.25)] })))),
  entry('Summon Tiny Ghost', 'Passive', 'passive', 'true-orbit hovering spirit companion', 'Conjures a tiny friendly ghost orbiting the caster and firing spectral sparks.', oneSpell(makeBoltSpell({ speed: 8, dur: 7.0, body: 0.1, radius: 1.0, contactHit: true, mods: [motion.gravity(0), motion.pierce(4), modCh('true-orbit', 0.65)], ch: [creature(0.5), rad(0.3), harm(0.2)] }))),
  entry('Electric Torch', 'Passive', 'passive', 'sustained short-range electrical wand aura', 'Charges the wand tip with crackling electricity that zaps nearby water and foes.', oneSpell(leafSpell(emit({ duration: 7.5, scope: spatial.sphere(1.8, 0.5), channels: [elec(0.7), rad(0.3)] })))),

  // =========================================================================
  // 4. UTILITY (remaining 20 of 21 expressible; Summon Wall is in noita.ts)
  // =========================================================================
  entry('All-Seeing Eye', 'Utility', 'utility', 'wide 14m revelation vision pulse', 'Illuminates dark caverns and reveals hidden creatures across a 14m radius.', oneSpell(leafSpell(emit({ duration: 3.0, scope: spatial.sphere(14, 0.2), channels: [vision(0.8), rad(0.2)] }))), { featured: true }),
  entry('Inner Spell', 'Utility', 'utility', 'zero-offset self-centered cast', 'Casts a concentrated pulse directly centered on the caster’s own locus.', oneSpell(leafSpell(emit({ scope: spatial.sphere(1.3, 0.4), channels: [rad(0.5), kin(0.5)] })))),
  entry('Iplicate Spell', 'Utility', 'utility', 'tight 2-shot precision volley', 'Tight dual-projectile precision spread.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 2, spread: 0.08, ch: [kin(0.6), harm(0.4)] }))),
  entry('Yplicate Spell', 'Utility', 'utility', '3-shot Y-formation spread', 'Three projectiles launched in a crisp Y-shaped spread.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 3, spread: 0.28, ch: [kin(0.6), harm(0.4)] }))),
  entry('Tiplicate Spell', 'Utility', 'utility', '4-shot T-formation spread', 'Four projectiles launched in a crisp T-shaped fan.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 4, spread: 0.42, ch: [kin(0.6), harm(0.4)] }))),
  entry('Wuplicate Spell', 'Utility', 'utility', '5-shot W-formation spread', 'Five projectiles launched across a symmetric W-fan.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 5, spread: 0.55, ch: [kin(0.6), harm(0.4)] }))),
  entry('Quplicate Spell', 'Utility', 'utility', '6-shot concentrated fan', 'Six-projectile fan volley.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 6, spread: 0.68, ch: [kin(0.6), harm(0.4)] }))),
  entry('Peplicate Spell', 'Utility', 'utility', '7-shot sweeping fan', 'Seven-projectile sweeping volley.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 7, spread: 0.8, ch: [kin(0.6), harm(0.4)] }))),
  entry('Heplicate Spell', 'Utility', 'utility', '8-shot wide arc volley', 'Eight-projectile wide arc barrage.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 8, spread: 0.92, ch: [kin(0.6), harm(0.4)] }))),
  entry('Long-Distance Cast', 'Utility', 'utility', 'piercing ghost relay -> casts payload through walls', 'Projects an invisible wall-piercing relay and casts a payload on the far side.', makeRelayMagic({ speed: 32, dur: 0.28, body: 0.05, mods: [motion.gravity(0), motion.pierce(10)], ch: [rad(1)] }, 'end'), { featured: true }),
  entry('Teleporting Cast', 'Utility', 'utility', 'homing phantom relay -> casts on nearest foe', 'Warps the cast origin directly onto the nearest enemy before firing the payload.', makeRelayMagic({ speed: 55, dur: 0.32, body: 0.05, mods: [motion.gravity(0), motion.homing(6), motion.pierce(8)], ch: [tele(1)] }, 'end'), { aim: 'off-target' }),
  entry('Warp Cast', 'Utility', 'utility', 'instant 95 m/s long-range warp relay', 'Instantaneously leaps forward along the aim line to cast from far ahead.', makeRelayMagic({ speed: 95, dur: 0.14, body: 0.05, mods: [motion.gravity(0), motion.pierce(12)], ch: [tele(0.7), rad(0.3)] }, 'end')),
  entry('Spells To Acid', 'Utility', 'utility', '6.5m field converting projectiles into acid', 'Transmutes all nearby in-flight projectiles into corrosive splashes of acid.', makeSpellsTo([acid(0.65)])),
  entry('Spells To Black Holes', 'Utility', 'utility', '6.5m field converting projectiles into black holes', 'Turns every nearby projectile into a rock-eating mini black hole.', makeSpellsTo([harm(0.45), kin(0.2)], [-0.85, 0, 0.5])),
  entry('Spells To Death Crosses', 'Utility', 'utility', '6.5m field converting projectiles into death crosses', 'Turns nearby projectiles into delayed explosive Death Crosses.', makeSpellsTo([harm(0.45), rad(0.2)])),
  entry('Spells To Magic Missiles', 'Utility', 'utility', '6.5m field converting projectiles into missiles', 'Transforms nearby projectiles into explosive Magic Missiles.', makeSpellsTo([heat(0.4), kin(0.25)])),
  entry('Spells To Nukes', 'Utility', 'utility', '7.5m apocalyptic field converting projectiles to nukes', 'Catastrophically transforms every projectile in flight into a full Nuke.', oneSpell(leafSpell(emit({ duration: 1.5, scope: spatial.sphere(7.5, 0.3), aspects: spatial.dir([1, 0, 0]), channels: [convSpell(0.3), heat(0.35), harm(0.35)] })))),
  entry('Spells To Giga Sawblades', 'Utility', 'utility', '6.5m field turning projectiles into giga sawblades', 'Converts all nearby projectiles into lethal returning Giga Sawblades.', makeSpellsTo([harm(0.5), kin(0.15)])),
  entry('Summon Taikasauva', 'Utility', 'utility', 'conjures an autonomous animated wand spirit', 'Summons a floating animated magic wand spirit that attacks nearby foes.', oneSpell(makeBoltSpell({ speed: 8, dur: 5.0, body: 0.14, radius: 1.4, mods: [motion.gravity(0), motion.homing(2.5)], ch: [creature(0.55), rad(0.25), elec(0.2)] }))),
  entry('Summon Platform', 'Utility', 'utility', 'wall(4.2 × 0.45) flat solid stone platform', 'Conjures a sturdy temporary stone ledge in mid-air.', oneSpell(leafSpell(emit({ scope: spatial.wall(4.2, 0.45, 0), channels: [solid(1)] })))),

  // =========================================================================
  // 5. MATERIAL (remaining 24 of 26; Circle of Acid & Sea Of Lava in noita.ts)
  // =========================================================================
  entry('Water', 'Material', 'material', 'lobbed liquid splash', 'Conjures a cooling splash of clean water.', makeMaterialSplash(liquid(1))),
  entry('Oil', 'Material', 'material', 'lobbed flammable oil splash', 'Conjures a slick splash of flammable oil.', makeMaterialSplash(oil(1))),
  entry('Acid', 'Material', 'material', 'lobbed corrosive acid dollop', 'Conjures a sizzling dollop of rock-dissolving acid.', makeMaterialSplash(acid(1))),
  entry('Blood', 'Material', 'material', 'lobbed blood splash', 'Conjures a splash of fresh blood.', makeMaterialSplash(blood(1))),
  entry('Cement', 'Material', 'material', 'lobbed hardening cement glob', 'Conjures wet cement that solidifies into durable stone.', makeMaterialSplash(cement(1))),
  entry('Chunk of Soil', 'Material', 'material', 'lobbed granular soil mound', 'Conjures a heavy clod of earth and gravel.', makeMaterialSplash(granular(1), 2.1)),
  entry('Circle of water', 'Material', 'material', 'expanding water pool (growth=2.6)', 'Generates a rapidly expanding sphere of clean water.', makeCircleMagic([liquid(1)], 1.6, 3.2, 2.6)),
  entry('Circle of Fire', 'Material', 'material', 'expanding fiery shell ring (growth=2.2)', 'Ignites an expanding ring of roaring fire.', makeCircleMagic([heat(0.8), rad(0.2)], 2.2, 3.2, 2.2, spatial.shell(2.2, 0.85, 0.35))),
  entry('Circle of Oil', 'Material', 'material', 'expanding flammable oil pool (growth=2.6)', 'Floods an expanding circle with flammable oil.', makeCircleMagic([oil(1)], 1.6, 3.2, 2.6)),
  entry('Sea Of Water', 'Material', 'material', 'ring + sphere flooding water deluge', 'Drowns a wide basin in a torrential sea of water.', makeSeaMagic([liquid(1)])),
  entry('Sea Of Oil', 'Material', 'material', 'ring + sphere flammable oil deluge', 'Floods the room with a vast slick of flammable oil.', makeSeaMagic([oil(1)])),
  entry('Sea Of Acid', 'Material', 'material', 'ring + sphere corrosive acid deluge', 'Unleashes an arena-melting sea of acid.', makeSeaMagic([acid(0.85), harm(0.15)]), { featured: true }),
  entry('Sea Of Alcohol', 'Material', 'material', 'ring + sphere volatile whiskey deluge', 'Floods the arena with intoxicating flammable alcohol.', makeSeaMagic([alcohol(1)])),
  entry('Sea Of Flammable Gas', 'Material', 'material', 'ring + sphere explosive gas cloud', 'Fills the air with a vast, volatile cloud of flammable gas.', makeSeaMagic([smoke(0.75), heat(0.25)])),
  entry('Sea of Mimicium', 'Material', 'material', 'alchemical mimic liquid deluge', 'Pours reactive mimicium that copies whatever liquid it touches.', makeSeaMagic([liquid(0.5), transmute(0.5)])),
  entry('Summon Swamp', 'Material', 'material', 'wide basin of peat & swamp slurry', 'Conjures a murky bog of peat and swamp water.', makeSeaMagic([swamp(1)])),
  entry('Touch Of Water', 'Material', 'material', 'alchemical transmute -> water', 'Instantly transmutes rock, foes, and everything in reach into pure water.', makeTouchOf(liquid(0.65))),
  entry('Touch Of Oil', 'Material', 'material', 'alchemical transmute -> oil', 'Instantly transmutes everything in a 2.8m sphere into flammable oil.', makeTouchOf(oil(0.65))),
  entry('Touch Of Blood', 'Material', 'material', 'alchemical transmute -> blood', 'Instantly transmutes matter and creatures in reach into blood.', makeTouchOf(blood(0.65))),
  entry('Touch Of Smoke', 'Material', 'material', 'alchemical transmute -> smoke', 'Vaporizes solid matter and targets into harmless billowing smoke.', makeTouchOf(smoke(0.65))),
  entry('Touch Of Spirits', 'Material', 'material', 'alchemical transmute -> alcohol', 'Transmutes everything in reach into pure whiskey.', makeTouchOf(alcohol(0.65))),
  entry('Touch Of Gold', 'Material', 'material', 'Midas transmute -> gold dust', 'Legendary Midas spell: turns stone and enemies alike into glittering gold.', makeTouchOf(gold(0.65)), { featured: true }),
  entry('Touch of Gold?', 'Material', 'material', 'suspicious Midas transmute -> gold + toxic twist', 'Suspicious alchemy: mostly gold, with a dubious unstable twist.', makeTouchOf(gold(0.45), poly(0.2))),
  entry('Touch of Grass', 'Material', 'material', 'verdant transmute -> fertile soil + healing', 'Turns everything in reach into peaceful fertile soil and grass.', makeTouchOf(granular(0.45), healing(0.2))),

  // =========================================================================
  // 6. MULTICAST (all 14 of 14!)
  // =========================================================================
  entry('Double Spell', 'Multicast', 'multicast', 'Magic: 2 parallel instances (shared SpellDef)', 'Casts two spells simultaneously side-by-side.', makeFormationMagic([{ yaw: -0.04 }, { yaw: 0.04 }])),
  entry('Triple Spell', 'Multicast', 'multicast', 'Magic: 3 parallel instances (shared SpellDef)', 'Casts three spells simultaneously in a crisp cluster.', makeFormationMagic([{ yaw: -0.08 }, { yaw: 0 }, { yaw: 0.08 }])),
  entry('Quadruple Spell', 'Multicast', 'multicast', 'Magic: 4 parallel instances', 'Casts four spells simultaneously in one cast.', makeFormationMagic([{ yaw: -0.12 }, { yaw: -0.04 }, { yaw: 0.04 }, { yaw: 0.12 }])),
  entry('Octuple Spell', 'Multicast', 'multicast', 'Magic: 8 parallel instances (unbounded Magic)', 'Unleashes eight spells simultaneously in a sweeping fan.', makeFormationMagic([-0.28, -0.2, -0.12, -0.04, 0.04, 0.12, 0.2, 0.28].map((yaw) => ({ yaw }))), { featured: true }),
  entry('Myriad Spell', 'Multicast', 'multicast', 'Magic: 12 radial instances (beats old 8-node cap!)', 'Casts 12 simultaneous spells in a full radiant ring — zero node-cap overflow.', makeFormationMagic(Array.from({ length: 12 }, (_, k) => ({ yaw: (2 * Math.PI * k) / 12 - Math.PI }))), { featured: true }),
  entry('Double Scatter Spell', 'Multicast', 'multicast', '2-bolt wide deterministic scatter (spread=0.45)', 'Fires two spells together with wide scatter spread.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 2, spread: 0.45 }))),
  entry('Triple Scatter Spell', 'Multicast', 'multicast', '3-bolt wide deterministic scatter (spread=0.65)', 'Fires three spells together across a wide scatter cone.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 3, spread: 0.65 }))),
  entry('Quadruple Scatter Spell', 'Multicast', 'multicast', '4-bolt wide deterministic scatter (spread=0.85)', 'Fires four spells together across a broad scatter arc.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.1, count: 4, spread: 0.85 }))),
  entry('Formation - Behind Your Back', 'Multicast', 'multicast', 'Magic: 2 instances at yaw 0 and π', 'Casts simultaneously straight ahead and directly behind your back.', makeFormationMagic([{ yaw: 0 }, { yaw: Math.PI }])),
  entry('Formation - Above And Below', 'Multicast', 'multicast', 'Magic: 2 instances at pitch +0.9 and -0.9', 'Casts simultaneously straight upward and straight downward.', makeFormationMagic([{ pitch: 0.9 }, { pitch: -0.9 }])),
  entry('Formation - Pentagon', 'Multicast', 'multicast', 'Magic: 5-way symmetric radial formation', 'Fires five projectiles symmetrically in a 72° pentagon.', makeFormationMagic(Array.from({ length: 5 }, (_, k) => ({ yaw: (2 * Math.PI * k) / 5 - Math.PI })))),
  entry('Formation - Hexagon', 'Multicast', 'multicast', 'Magic: 6-way symmetric radial formation', 'Fires six projectiles symmetrically in a 60° hexagon.', makeFormationMagic(Array.from({ length: 6 }, (_, k) => ({ yaw: (2 * Math.PI * k) / 6 - Math.PI })))),
  entry('Formation - Bifurcated', 'Multicast', 'multicast', 'Magic: 2-way V-split (yaw ±0.35)', 'Splits cast into a twin V-formation at ±20°.', makeFormationMagic([{ yaw: -0.35 }, { yaw: 0.35 }])),
  entry('Formation - Trifurcated', 'Multicast', 'multicast', 'Magic: 3-way trident (yaw -0.42, 0, +0.42)', 'Splits cast into a classic 3-prong trident formation.', makeFormationMagic([{ yaw: -0.42 }, { yaw: 0 }, { yaw: 0.42 }])),

  // =========================================================================
  // 7. PROJECTILE MODIFIERS (remaining 119 of 126 expressible; 7 flagships in noita.ts)
  // =========================================================================
  // -- Projectile Arcs (4)
  entry('Fire Arc', 'Projectile Modifier', 'modifier', 'count=2 arc-link + blazing heat tether', 'Links twin projectiles with a scorching bridge of fire.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.0, count: 2, spread: 0.35, mods: [motion.gravity(0.05), modCh('arc-link', 0.8)], ch: [heat(0.7), kin(0.3)], trail: { ch: [heat(1)], radius: 1.2, weight: 0.4 } }))),
  entry('Gunpowder Arc', 'Projectile Modifier', 'modifier', 'count=2 arc-link + volatile gunpowder curtain', 'Stretches a curtain of explosive gunpowder between sibling projectiles.', oneSpell(makeBoltSpell({ speed: 22, dur: 2.0, count: 2, spread: 0.35, mods: [motion.gravity(0.1), modCh('arc-link', 0.8)], ch: [gunpowder(0.65), heat(0.35)], trail: { ch: [gunpowder(1)], radius: 1.2, weight: 0.4 } }))),
  entry('Poison Arc', 'Projectile Modifier', 'modifier', 'count=2 arc-link + venomous poison beam', 'Connects sibling projectiles with a lethal strand of poison.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.0, count: 2, spread: 0.35, mods: [motion.gravity(0.05), modCh('arc-link', 0.8)], ch: [poison(0.75), kin(0.25)], trail: { ch: [poison(1)], radius: 1.2, weight: 0.4 } }))),
  entry('Electric Arc', 'Projectile Modifier', 'modifier', 'count=2 arc-link + high-voltage lightning tether', 'Crackles with lethal high-voltage lightning between paired projectiles.', oneSpell(makeBoltSpell({ speed: 26, dur: 2.0, count: 2, spread: 0.38, mods: [motion.gravity(0), modCh('arc-link', 0.9)], ch: [elec(0.75), kin(0.25)], trail: { ch: [elec(1)], radius: 1.3, weight: 0.45 } })), { featured: true }),

  // -- Bounce Variants (10)
  entry('Bounce', 'Projectile Modifier', 'modifier', 'bounce(6) + restitution(0.9)', 'Makes projectiles ricochet crisply off walls and floors.', makeBounceModMagic(emit({ scope: spatial.sphere(0.8, 1), channels: [kin(0.65), harm(0.35)] })), { aim: 'floor' }),
  entry('Remove Bounce', 'Projectile Modifier', 'modifier', 'bounce(0) dead-stop on first impact', 'Strips bounce so even elastic shots stop dead and explode on first touch.', oneSpell(makeBoltSpell({ speed: 28, dur: 1.5, radius: 1.1, mods: [motion.gravity(0.15), motion.bounce(0)], ch: [harm(0.6), kin(0.4)] }))),
  entry('Bubbly Bounce', 'Projectile Modifier', 'modifier', 'bounce contact -> spawns 3 bubbly sparks', 'Each bounce releases a cluster of popping bubble sparks.', makeBounceModMagic(propagate({ duration: 0.7, count: 3, scope: spatial.ballistic({ speed: 12, spread: 1.2, fan: 1, bodyRadius: 0.06 }), modifiers: [motion.gravity(-0.1), motion.bounce(2)] }), emit({ scope: spatial.sphere(0.8, 1), channels: [kin(0.55), rad(0.45)] })), { aim: 'floor' }),
  entry('Concentrated Light Bounce', 'Projectile Modifier', 'modifier', 'bounce contact -> pinpoint laser line', 'Each wall ricochet fires a slicing beam of concentrated light.', makeBounceModMagic(emit({ duration: 0.14, scope: spatial.line(6.5, 0.16, 0.25), channels: [harm(0.55), rad(0.45)] })), { aim: 'floor' }),
  entry('Sparkly Bounce', 'Projectile Modifier', 'modifier', 'bounce contact -> radiant spark volley', 'Scatters bright kinetic sparks every time the projectile bounces.', makeBounceModMagic(emit({ scope: spatial.sphere(1.4, 1), channels: [rad(0.5), kin(0.3), harm(0.2)] })), { aim: 'floor' }),
  entry('Vacuum Bounce', 'Projectile Modifier', 'modifier', 'bounce contact -> inward suction pull', 'Every bounce triggers a sudden vacuum implosion yanking objects inward.', makeBounceModMagic(emit({ scope: spatial.sphere(2.8, 0.6), aspects: spatial.dir([-1, 0, 0]), channels: [kin(0.8), harm(0.2)] })), { aim: 'floor' }),
  entry('Explosive Bounce', 'Projectile Modifier', 'modifier', 'bounce contact -> 2.4m fiery blast', 'Triggers a fiery concussive explosion on every single wall bounce.', makeBounceModMagic(emit({ scope: spatial.sphere(2.4, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [heat(0.45), harm(0.35), kin(0.2)] })), { aim: 'floor' }),
  entry('Larpa Bounce', 'Projectile Modifier', 'modifier', 'bounce contact -> spawns twin carrier clones', 'Clones the projectile outward each time it bounces off terrain.', makeBounceModMagic(propagate({ duration: 0.9, count: 2, scope: spatial.ballistic({ speed: 18, spread: 0.8, fan: 1, bodyRadius: 0.07 }), modifiers: [motion.gravity(0.2)] }), emit({ scope: spatial.sphere(1.0, 1), channels: [harm(0.55), kin(0.45)] })), { aim: 'floor' }),
  entry('Lightning Bounce', 'Projectile Modifier', 'modifier', 'bounce contact -> crackling electric blast', 'Unleashes an arcing lightning blast on every bounce.', makeBounceModMagic(emit({ scope: spatial.sphere(2.6, 1.1), aspects: spatial.dir([1, 0, 0]), channels: [elec(0.7), kin(0.3)] })), { aim: 'floor' }),
  entry('Plasma Beam Bounce', 'Projectile Modifier', 'modifier', 'bounce contact -> searing plasma line', 'Erupts a searing plasma beam outward from every ricochet point.', makeBounceModMagic(emit({ duration: 0.55, scope: spatial.line(7.0, 0.26, 0.25), channels: [heat(0.5), harm(0.35), rad(0.15)] })), { aim: 'floor' }),

  // -- Damage, Speed, Lifetime & Ballistics (21)
  entry('Damage Plus', 'Projectile Modifier', 'modifier', 'boosted cohesion-damage channel mix', 'Adds heavy flat structural/health damage to the carried projectile.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.2, radius: 1.1, ch: [harm(0.85), kin(0.15)] }))),
  entry('Heavy Shot', 'Projectile Modifier', 'modifier', 'slow massive high-damage knockback shot', 'Dramatically slows the projectile while amplifying impact damage and force.', oneSpell(makeBoltSpell({ speed: 12, dur: 2.0, body: 0.16, radius: 1.6, dir: [0.3, 0.7, 0], mods: [motion.gravity(0.35)], ch: [harm(0.75), kin(0.25)] }))),
  entry('Light Shot', 'Projectile Modifier', 'modifier', 'ultra-fast 78 m/s zero-gravity bolt', 'Accelerates a projectile to blisteringly fast sniping speed with lighter punch.', oneSpell(makeBoltSpell({ speed: 78, dur: 0.9, body: 0.05, radius: 0.55, mods: [motion.gravity(0)], ch: [kin(0.7), rad(0.3)] }))),
  entry('Null Shot', 'Projectile Modifier', 'modifier', 'zero-harm pure utility/radiance carrier', 'Strips lethal damage so a carrier delivers triggers or fields safely.', oneSpell(makeBoltSpell({ speed: 28, dur: 1.6, body: 0.08, radius: 0.8, mods: [motion.gravity(0.05)], ch: [rad(1)] }))),
  entry('Bloodlust', 'Projectile Modifier', 'modifier', 'high-lethality wide-radius damage boost', 'Supercharges projectile damage with perilous indiscriminate impact.', oneSpell(makeBoltSpell({ speed: 32, dur: 1.4, body: 0.12, radius: 1.5, ch: [harm(0.85), blood(0.15)] }))),
  entry('Critical Plus', 'Projectile Modifier', 'modifier', 'sharp precision critical damage focus', 'Sharpens projectile lethality with heightened critical impact.', oneSpell(makeBoltSpell({ speed: 38, dur: 1.2, body: 0.07, radius: 1.0, ch: [harm(0.75), kin(0.15), rad(0.1)] }))),
  entry('Random Damage', 'Projectile Modifier', 'modifier', 'jittering erratic high-variance impact bolt', 'Unpredictable surging arcane bolt swinging between gentle and devastating hits.', oneSpell(makeBoltSpell({ speed: 30, dur: 1.3, radius: 1.3, mods: [motion.gravity(0.1), motion.jitter(0.7)], ch: [harm(0.65), elec(0.2), kin(0.15)] }))),
  entry('Fizzle', 'Projectile Modifier', 'modifier', 'high-drag sputtering premature pop', 'Causes shots to sputter quickly into brief harmless sparks.', oneSpell(makeBoltSpell({ speed: 22, dur: 0.3, radius: 0.7, mods: [motion.gravity(0.2), motion.drag(3.5)], ch: [rad(0.7), smoke(0.3)] }))),
  entry('Speed Up', 'Projectile Modifier', 'modifier', 'high-velocity 66 m/s speed multiplier', 'Doubles projectile flight velocity for flat, snappy long-range arcs.', oneSpell(makeBoltSpell({ speed: 66, dur: 1.0, body: 0.06, radius: 0.8, mods: [motion.gravity(0.04)], ch: [kin(0.65), harm(0.35)] }))),
  entry('Accelerating Shot', 'Projectile Modifier', 'modifier', 'slow launch + strong thrust(3.2) acceleration', 'Starts slow, then rockets forward exponentially — classic Noita speed-damage combo!', oneSpell(makeBoltSpell({ speed: 6, dur: 2.2, body: 0.09, radius: 1.2, mods: [motion.gravity(0.02), motion.thrust(3.2)], ch: [kin(0.55), harm(0.45)] })), { featured: true }),
  entry('Decelerating Shot', 'Projectile Modifier', 'modifier', 'fast launch + heavy drag(2.8) airbrake', 'Blasts out fast and brakes rapidly to a hovering crawl.', oneSpell(makeBoltSpell({ speed: 44, dur: 2.4, body: 0.1, radius: 1.1, mods: [motion.gravity(0.02), motion.drag(2.8)], ch: [harm(0.55), kin(0.45)] }))),
  entry('Increase Lifetime', 'Projectile Modifier', 'modifier', 'extended 5.0s flight duration', 'Dramatically prolongs projectile lifespan for long-range or bouncing builds.', oneSpell(makeBoltSpell({ speed: 20, dur: 5.0, body: 0.09, radius: 0.9, mods: [motion.gravity(0.04), motion.bounce(4), motion.restitution(0.9)], ch: [harm(0.5), kin(0.5)] }))),
  entry('Reduce Lifetime', 'Projectile Modifier', 'modifier', 'tight 0.25s short-fuse detonation', 'Shortens projectile flight to a crisp close-range pop.', oneSpell(makeBoltSpell({ speed: 32, dur: 0.25, body: 0.08, radius: 1.2, mods: [motion.gravity(0.05)], ch: [harm(0.55), kin(0.45)] }))),
  entry('Nolla', 'Projectile Modifier', 'modifier', 'instant 0.02s zero-lifetime trigger pop', 'Reduces projectile lifetime to near-zero so explosions and teleports fire instantaneously.', oneSpell(leafSpell(emit({ scope: spatial.sphere(2.2, 1.1), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.5), kin(0.3), rad(0.2)] })))),
  entry('Gravity', 'Projectile Modifier', 'modifier', 'heavy downward gravity(2.2) arc', 'Pulls projectiles sharply downward to lob over cover.', oneSpell(makeBoltSpell({ speed: 24, dur: 1.8, body: 0.09, radius: 1.0, mods: [motion.gravity(2.2)], ch: [kin(0.6), harm(0.4)] }))),
  entry('Anti-Gravity', 'Projectile Modifier', 'modifier', 'inverted negative gravity(-0.9) climb', 'Makes projectiles curve gracefully upward toward ceilings.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.0, body: 0.09, radius: 1.0, mods: [motion.gravity(-0.9)], ch: [kin(0.5), rad(0.3), harm(0.2)] }))),
  entry('Knockback', 'Projectile Modifier', 'modifier', 'forward-directed high-impulse kinetic shove', 'Imparts massive forward knockback force sending enemies flying.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.2, body: 0.1, radius: 1.8, dir: [0.15, 0.85, 0], mods: [motion.gravity(0.05)], ch: [kin(0.9), harm(0.1)] }))),
  entry('Recoil', 'Projectile Modifier', 'modifier', 'demo.wand:recoil(+0.85) high-kick impulse', 'Adds heavy kickback impulse to the cast for flight-wand propulsion.', oneSpell(makeBoltSpell({ speed: 42, dur: 1.1, body: 0.1, radius: 1.2, dir: [0, 1, 0], mods: [motion.gravity(0.05), modCh('recoil', 0.85)], ch: [kin(0.7), harm(0.3)] }))),
  entry('Recoil Damper', 'Projectile Modifier', 'modifier', 'demo.wand:recoil(-0.9) stabilized zero-kick shot', 'Neutralizes wand kickback for laser-steady rapid firing.', oneSpell(makeBoltSpell({ speed: 40, dur: 1.2, body: 0.07, radius: 0.8, mods: [motion.gravity(0.03), modCh('recoil', -0.9)], ch: [kin(0.6), harm(0.4)] }))),
  entry('Reduce Spread', 'Projectile Modifier', 'modifier', 'pinpoint zero-spread concentrated volley', 'Tightens multi-pellet dispersion into a surgical pinpoint line.', oneSpell(makeBoltSpell({ speed: 42, dur: 1.2, count: 3, spread: 0.02, body: 0.06, radius: 0.7, mods: [motion.gravity(0.04)], ch: [harm(0.55), kin(0.45)] }))),
  entry('Remove Explosion', 'Projectile Modifier', 'modifier', 'strips blast wave -> tight kinetic impact', 'Neutralizes blast radius so explosive projectiles strike as safe pinpoint hits.', oneSpell(makeBoltSpell({ speed: 26, dur: 1.5, body: 0.1, radius: 0.45, mods: [motion.gravity(0.15)], ch: [kin(0.65), harm(0.35)] }))),

  // -- Explosives, Piercing & Terrain (5; Matter Eater in noita.ts)
  entry('Explosive Projectile', 'Projectile Modifier', 'modifier', 'converts standard bolt into 3.2m blast', 'Turns any ordinary projectile into an explosive shell.', oneSpell(makeBoltSpell({ speed: 28, dur: 1.4, body: 0.1, radius: 3.2, dir: [1, 0, 0], mods: [motion.gravity(0.15)], ch: [heat(0.45), harm(0.35), kin(0.2)] }))),
  entry('Concentrated Explosion', 'Projectile Modifier', 'modifier', 'tight high-density 2.0m shock blast', 'Compresses explosive energy into a denser, more lethal core.', oneSpell(makeBoltSpell({ speed: 28, dur: 1.4, body: 0.1, radius: 2.0, falloff: 0.5, dir: [1, 0, 0], mods: [motion.gravity(0.1)], ch: [harm(0.6), heat(0.25), kin(0.15)] }))),
  entry('Earthquake Shot', 'Projectile Modifier', 'modifier', 'impact -> seismic tremor + falling rubble', 'Triggers a miniature cave-in wherever the projectile strikes.', oneSpell(spell([
    propagate({ duration: 1.6, scope: spatial.ballistic({ speed: 24, bodyRadius: 0.12 }), modifiers: [motion.gravity(0.25)] }),
    emit({ scope: spatial.sphere(4.5, 0.9), aspects: spatial.dir([1, 0, 0]), channels: [kin(0.5), harm(0.5)] }),
    emit({ onset: 0.4, duration: 1.6, scope: spatial.sphere(4.5, 0.4), channels: [granular(0.6), harm(0.4)] }),
  ], [edge(0, 'end', 1, 0.45), edge(0, 'end', 2, 0.55)]))),
  entry('Drilling Shot', 'Projectile Modifier', 'modifier', 'pierce(12) wall-phasing ghost shot', 'Allows projectiles to bore smoothly through rock walls without stopping.', oneSpell(makeBoltSpell({ speed: 26, dur: 2.2, body: 0.09, radius: 0.9, contactHit: true, perContact: 0.25, mods: [motion.gravity(0), motion.pierce(12)], ch: [harm(0.65), kin(0.35)] }))),
  entry('Piercing Shot', 'Projectile Modifier', 'modifier', 'pierce(14) continuous multi-hit through bodies', 'Causes a projectile to slice right through enemies, hitting every tick.', oneSpell(makeBoltSpell({ speed: 20, dur: 2.4, body: 0.1, radius: 0.9, contactHit: true, perContact: 0.18, mods: [motion.gravity(0.05), motion.pierce(14)], ch: [harm(0.75), kin(0.25)] })), { featured: true }),

  // -- Elemental Charges & Auras (6)
  entry('Freeze Charge', 'Projectile Modifier', 'modifier', 'adds cryogenic freeze (-heat) payload', 'Imbues a projectile with freezing energy that turns targets brittle.', oneSpell(makeBoltSpell({ speed: 30, dur: 1.4, body: 0.09, radius: 1.6, mods: [motion.gravity(0.08)], ch: [freeze(0.75), kin(0.25)], trail: { ch: [freeze(1)], radius: 0.7 } }))),
  entry('Electric Charge', 'Projectile Modifier', 'modifier', 'adds crackling electricity shock payload', 'Electrifies a projectile to stun foes and energize liquids on hit.', oneSpell(makeBoltSpell({ speed: 32, dur: 1.4, body: 0.09, radius: 1.8, mods: [motion.gravity(0.08)], ch: [elec(0.75), kin(0.25)], trail: { ch: [elec(1)], radius: 0.7 } }))),
  entry('Damage Field', 'Projectile Modifier', 'modifier', 'continuous 2.2m damaging aura on carrier', 'Surrounds the flying projectile with a lethal continuous damage field.', oneSpell(spell([
    propagate({ duration: 3.4, scope: spatial.ballistic({ speed: 8, bodyRadius: 0.14 }), modifiers: [motion.gravity(0), motion.pierce(8)] }),
    emit({ duration: 3.4, scope: spatial.sphere(2.2, 0.4), channels: [harm(0.85), rad(0.15)] }),
  ], [edge(0, 'start', 1, 1)]))),
  entry('Plasma Beam Enhancer', 'Projectile Modifier', 'modifier', 'widened 13m amplified plasma beam', 'Boosts plasma beam length, width, and searing intensity.', oneSpell(leafSpell(emit({ duration: 2.2, scope: spatial.line(13.5, 0.55, 0.2), channels: [heat(0.5), harm(0.4), rad(0.1)] })))),
  entry('Projectile Energy Shield', 'Projectile Modifier', 'modifier', 'carrier wrapped in moving deflection shell', 'Wraps a slow projectile in a mobile energy shield that deflects enemy shots.', oneSpell(spell([
    propagate({ duration: 3.6, scope: spatial.ballistic({ speed: 9, bodyRadius: 0.16 }), modifiers: [motion.gravity(0)] }),
    emit({ duration: 3.6, scope: spatial.shell(1.7, 0.45, 0.2), aspects: spatial.dir([1, 0, 0]), channels: [shield(0.75), kin(0.25)] }),
  ], [edge(0, 'start', 1, 1)]))),
  entry('Petrify', 'Projectile Modifier', 'modifier', 'turns struck foes into brittle solid stone', 'Imbues a bolt with petrifying magic that turns targets to solid rock.', oneSpell(makeBoltSpell({ speed: 30, dur: 1.5, body: 0.09, radius: 1.5, mods: [motion.gravity(0.08)], ch: [solid(0.5), transmute(0.3), harm(0.2)] }))),

  // -- Target-State Crits & Detonations (8; Critical On Burning in noita.ts)
  entry('Critical On Bloody Enemies', 'Projectile Modifier', 'modifier', 'contact sense gate (blood -> critical strike)', 'Deals a devastating critical strike against blood-stained enemies.', makeTargetSenseMod(W('blood'), [harm(0.85), kin(0.15)], 1.8)),
  entry('Critical On Oiled Enemies', 'Projectile Modifier', 'modifier', 'contact sense gate (oil -> critical strike)', 'Deals a massive critical strike against oil-coated enemies.', makeTargetSenseMod(W('oil'), [harm(0.75), heat(0.25)], 1.8)),
  entry('Critical On Wet (Water) Enemies', 'Projectile Modifier', 'modifier', 'contact sense gate (liquid -> critical strike)', 'Famous Noita crit-stacker: guaranteed critical strike on drenched enemies.', makeTargetSenseMod(P('liquid'), [harm(0.8), elec(0.2)], 1.8), { featured: true }),
  entry('Explosion On Drunk Enemies', 'Projectile Modifier', 'modifier', 'contact sense gate (alcohol -> 3.0m blast)', 'Detonates alcohol-soaked foes in a fiery explosion.', makeTargetSenseMod(W('alcohol'), [heat(0.55), harm(0.3), kin(0.15)], 3.0)),
  entry('Giant Explosion On Drunk Enemies', 'Projectile Modifier', 'modifier', 'contact sense gate (alcohol -> 5.2m mega-blast)', 'Triggers a gigantic fiery detonation on intoxicated targets.', makeTargetSenseMod(W('alcohol'), [heat(0.5), harm(0.35), kin(0.15)], 5.2)),
  entry('Explosion On Slimy Enemies', 'Projectile Modifier', 'modifier', 'contact sense gate (slime -> 3.0m blast)', 'Violently explodes enemies coated in slime.', makeTargetSenseMod(W('slime'), [harm(0.5), kin(0.3), slime(0.2)], 3.0)),
  entry('Giant Explosion On Slimy Enemies', 'Projectile Modifier', 'modifier', 'contact sense gate (slime -> 5.2m mega-blast)', 'Unleashes a massive concussive blast on slimy foes.', makeTargetSenseMod(W('slime'), [harm(0.5), kin(0.35), slime(0.15)], 5.2)),
  entry('Charm On Toxic Sludge', 'Projectile Modifier', 'modifier', 'contact sense gate (toxic -> charm aura)', 'Charms enemies stained with toxic sludge into temporary allies.', makeTargetSenseMod(W('toxic'), [charm(0.85), rad(0.15)], 2.2)),

  // -- Trails (7)
  entry('Acid Trail', 'Projectile Modifier', 'modifier', 'start-frame continuous corrosive acid trail', 'Leaves a dripping trail of rock-dissolving acid along the flight path.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.0, mods: [motion.gravity(0.1)], ch: [acid(0.6), kin(0.4)], trail: { ch: [acid(1)], radius: 0.9, weight: 0.55 } }))),
  entry('Burning Trail', 'Projectile Modifier', 'modifier', 'start-frame continuous ember & heat trail', 'Sheds glowing burning embers along the projectile’s path.', oneSpell(makeBoltSpell({ speed: 26, dur: 2.0, mods: [motion.gravity(0.1)], ch: [heat(0.6), kin(0.4)], trail: { ch: [heat(0.8), smoke(0.2)], radius: 0.85, weight: 0.5 } }))),
  entry('Fire Trail', 'Projectile Modifier', 'modifier', 'start-frame continuous roaring flame trail', 'Streams roaring fire across everything the projectile flies over.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.0, mods: [motion.gravity(0.1)], ch: [heat(0.7), kin(0.3)], trail: { ch: [heat(1)], radius: 1.0, weight: 0.55 } }))),
  entry('Gunpowder Trail', 'Projectile Modifier', 'modifier', 'start-frame continuous explosive powder fuse', 'Lays down a volatile powder trail ready to chain-ignite.', oneSpell(makeBoltSpell({ speed: 22, dur: 2.0, mods: [motion.gravity(0.15)], ch: [gunpowder(0.6), heat(0.4)], trail: { ch: [gunpowder(1)], radius: 0.9, weight: 0.55 } }))),
  entry('Oil Trail', 'Projectile Modifier', 'modifier', 'start-frame continuous flammable oil trail', 'Coats the path behind the bolt in slippery flammable oil.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.0, mods: [motion.gravity(0.15)], ch: [oil(0.6), kin(0.4)], trail: { ch: [oil(1)], radius: 0.9, weight: 0.55 } }))),
  entry('Poison Trail', 'Projectile Modifier', 'modifier', 'start-frame continuous venom trail', 'Rains venomous poison droplets along the trajectory.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.0, mods: [motion.gravity(0.1)], ch: [poison(0.65), kin(0.35)], trail: { ch: [poison(1)], radius: 0.9, weight: 0.55 } }))),
  entry('Water Trail', 'Projectile Modifier', 'modifier', 'start-frame continuous drenching liquid trail', 'Streams cooling water behind the projectile (extinguishing fire & priming Crit-on-Wet!).', oneSpell(makeBoltSpell({ speed: 24, dur: 2.0, mods: [motion.gravity(0.1)], ch: [liquid(0.6), kin(0.4)], trail: { ch: [liquid(1)], radius: 0.95, weight: 0.55 } }))),

  // -- Flight Paths (12)
  entry('Horizontal Path', 'Projectile Modifier', 'modifier', 'zero-gravity flat horizontal trajectory', 'Forces a projectile to fly perfectly level with zero gravity drop.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.8, mods: [motion.gravity(0)], ch: [harm(0.55), kin(0.45)] }))),
  entry('Linear Arc', 'Projectile Modifier', 'modifier', 'rigid locked-axis zero-gravity line', 'Locks trajectory strictly to cardinal/linear flight with enhanced punch.', oneSpell(makeBoltSpell({ speed: 38, dur: 1.6, mods: [motion.gravity(0), motion.jitter(0)], ch: [harm(0.6), kin(0.4)] }))),
  entry('Fly Downwards', 'Projectile Modifier', 'modifier', 'pitched steep downward dive (pitch=-0.85)', 'Steers the projectile sharply downward toward floors and pits.', oneSpell(makeBoltSpell({ speed: 26, dur: 1.5, pitch: -0.85, mods: [motion.gravity(0.5)], ch: [harm(0.55), kin(0.45)] }))),
  entry('Fly Upwards', 'Projectile Modifier', 'modifier', 'pitched steep upward climb (pitch=+0.85)', 'Sends the projectile soaring sharply upward.', oneSpell(makeBoltSpell({ speed: 26, dur: 1.5, pitch: 0.85, mods: [motion.gravity(-0.4)], ch: [harm(0.55), kin(0.45)] }))),
  entry('Chaotic Path', 'Projectile Modifier', 'modifier', 'high jitter(3.2) unpredictable zig-zag', 'Sends the projectile careening wildly across erratic angles.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.2, mods: [motion.gravity(0), motion.jitter(3.2)], ch: [harm(0.55), kin(0.45)] }))),
  entry('Slithering Path', 'Projectile Modifier', 'modifier', 'demo.wand:wave sine-wave undulation', 'Makes the projectile weave smoothly side-to-side like a serpent.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.4, mods: [motion.gravity(0), modCh('wave', 0.75)], ch: [harm(0.55), kin(0.45)] }))),
  entry('Orbiting Arc', 'Projectile Modifier', 'modifier', 'demo.wand:orbit circular launch-point orbit', 'Causes the projectile to sweep in wide looping orbits around its trajectory.', oneSpell(makeBoltSpell({ speed: 18, dur: 3.2, mods: [motion.gravity(0), modCh('orbit', 0.75)], ch: [harm(0.5), rad(0.3), kin(0.2)] }))),
  entry('Phasing Arc', 'Projectile Modifier', 'modifier', 'demo.wand:phase + pierce(6) teleporting leaps', 'Projectile blinks forward in discrete wall-skipping phase leaps.', oneSpell(makeBoltSpell({ speed: 28, dur: 2.0, contactHit: true, perContact: 0.3, mods: [motion.gravity(0), motion.pierce(6), modCh('phase', 0.8)], ch: [tele(0.45), harm(0.35), rad(0.2)] }))),
  entry('Ping-Pong Path', 'Projectile Modifier', 'modifier', 'demo.wand:ping-pong forward-back oscillation', 'Beloved Luminous-Drill combo: oscillates back and forth along the aim line.', oneSpell(makeBoltSpell({ speed: 22, dur: 2.8, contactHit: true, perContact: 0.3, mods: [motion.gravity(0), motion.pierce(4), modCh('ping-pong', 0.8)], ch: [harm(0.6), rad(0.25), kin(0.15)] })), { featured: true }),
  entry('Spiral Arc', 'Projectile Modifier', 'modifier', 'demo.wand:spiral expanding helical flight', 'Twists the projectile into a sweeping outward spiral.', oneSpell(makeBoltSpell({ speed: 20, dur: 2.6, mods: [motion.gravity(0), modCh('spiral', 0.8)], ch: [harm(0.55), rad(0.25), kin(0.2)] }))),
  entry('True Orbit', 'Projectile Modifier', 'modifier', 'demo.wand:true-orbit caster-locked protective spin', 'Binds the projectile to orbit directly around the moving caster.', oneSpell(makeBoltSpell({ speed: 12, dur: 5.0, count: 3, spread: Math.PI, mods: [motion.gravity(0), motion.pierce(4), modCh('true-orbit', 0.8)], ch: [shield(0.45), harm(0.35), rad(0.2)] }))),
  entry('Floating Arc', 'Projectile Modifier', 'modifier', 'demo.wand:float-arc terrain-skimming hover', 'Keeps the projectile hovering gently at steady elevation above floors.', oneSpell(makeBoltSpell({ speed: 18, dur: 3.2, mods: [motion.gravity(0), modCh('float-arc', 0.75)], ch: [harm(0.5), kin(0.5)] }))),

  // -- Steering & Homing (11)
  entry('Homing', 'Projectile Modifier', 'modifier', 'homing(3.8) creature-seeking steering', 'Steers the projectile smoothly toward the nearest enemy.', oneSpell(makeBoltSpell({ speed: 22, dur: 2.8, mods: [motion.gravity(0), motion.homing(3.8)], ch: [harm(0.6), kin(0.4)] })), { aim: 'off-target', featured: true }),
  entry('Short-range Homing', 'Projectile Modifier', 'modifier', 'snappy close-quarters homing(5.5)', 'Snaps sharply onto targets once the bolt closes in.', oneSpell(makeBoltSpell({ speed: 28, dur: 1.8, mods: [motion.gravity(0), motion.homing(5.5)], ch: [harm(0.6), kin(0.4)] })), { aim: 'off-target' }),
  entry('Accelerative Homing', 'Projectile Modifier', 'modifier', 'homing(4.4) + thrust(2.2) escalating hunter', 'Relentlessly locks on and accelerates toward its prey.', oneSpell(makeBoltSpell({ speed: 10, dur: 2.8, mods: [motion.gravity(0), motion.homing(4.4), motion.thrust(2.2)], ch: [harm(0.6), kin(0.4)] })), { aim: 'off-target' }),
  entry('Anti Homing', 'Projectile Modifier', 'modifier', 'negative homing(-3.5) repulsive evasion', 'Actively curves AWAY from nearby creatures.', oneSpell(makeBoltSpell({ speed: 22, dur: 2.5, mods: [motion.gravity(0), motion.homing(-3.5)], ch: [kin(0.6), rad(0.4)] }))),
  entry('Auto-Aim', 'Projectile Modifier', 'modifier', 'instant initial target-lock steering', 'Corrects initial launch aim smoothly toward the nearest enemy.', oneSpell(makeBoltSpell({ speed: 34, dur: 1.4, mods: [motion.gravity(0.05), motion.homing(4.8)], ch: [harm(0.55), kin(0.45)] })), { aim: 'off-target' }),
  entry('Aiming Arc', 'Projectile Modifier', 'modifier', 'responsive mid-flight aim tracking', 'Guides the projectile smoothly along changing aim direction.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.4, mods: [motion.gravity(0), motion.homing(2.8)], ch: [harm(0.55), rad(0.25), kin(0.2)] })), { aim: 'off-target' }),
  entry('Avoiding Arc', 'Projectile Modifier', 'modifier', 'repulsive obstacle/foe avoidance (-2.4)', 'Curves around nearby bodies instead of colliding head-on.', oneSpell(makeBoltSpell({ speed: 20, dur: 2.8, mods: [motion.gravity(0), motion.homing(-2.4)], ch: [rad(0.6), kin(0.4)] }))),
  entry('Boomerang', 'Projectile Modifier', 'modifier', 'recall(4.8) curving return to caster', 'Curves gracefully back toward the caster — iconic healing-bolt combo!', oneSpell(makeBoltSpell({ speed: 22, dur: 2.8, mods: [motion.gravity(0), motion.recall(4.8)], ch: [harm(0.6), kin(0.4)] }))),
  entry('Rotate Towards Foes', 'Projectile Modifier', 'modifier', 'gentle homing(3.2) continuous nose-turn', 'Continuously rotates the projectile’s velocity vector to face enemies.', oneSpell(makeBoltSpell({ speed: 20, dur: 2.8, mods: [motion.gravity(0), motion.homing(3.2)], ch: [harm(0.6), kin(0.4)] })), { aim: 'off-target' }),
  entry('Wand Homing', 'Projectile Modifier', 'modifier', 'gentle recall(2.5) + homing(2.5) wand-guided tracking', 'Steers projectile toward foes near the wand’s line of sight.', oneSpell(makeBoltSpell({ speed: 24, dur: 2.6, mods: [motion.gravity(0), motion.homing(2.5), motion.recall(0.8)], ch: [harm(0.55), kin(0.45)] })), { aim: 'off-target' }),
  entry('Projectile Area Teleport', 'Projectile Modifier', 'modifier', 'fast homing(6) + pierce(6) blinking hunter', 'Blinks projectiles straight onto nearby enemies.', oneSpell(makeBoltSpell({ speed: 44, dur: 1.6, mods: [motion.gravity(0), motion.homing(6), motion.pierce(6), modCh('phase', 0.85)], ch: [tele(0.45), harm(0.55)] })), { aim: 'off-target' }),

  // -- Larpa, Bundles & Chains (8; Chaos Larpa, Orbit Larpa, Downwards Bolt Bundle, Quantum Split in noita.ts)
  entry('Copy Trail', 'Projectile Modifier', 'modifier', 'periodic gate dropping stationary clones behind', 'Leaves a trail of cloned projectiles in the wake of the primary shot.', makeThrowerMod(propagate({ duration: 0.7, count: 1, scope: spatial.ballistic({ speed: 2, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.1)] }), emit({ scope: spatial.sphere(1.2, 1), channels: [harm(0.55), kin(0.45)] }), 0.25, 16)),
  entry('Downwards Larpa', 'Projectile Modifier', 'modifier', 'periodic gate raining clones straight down', 'Continuously drops downward-firing clones beneath the flying projectile.', makeThrowerMod(propagate({ duration: 0.8, count: 1, scope: spatial.ballistic({ speed: 18, pitch: -1.35, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.4)] }), emit({ scope: spatial.sphere(1.3, 1), channels: [harm(0.55), kin(0.45)] }), 0.24, 14)),
  entry('Upwards Larpa', 'Projectile Modifier', 'modifier', 'periodic gate firing clones straight upward', 'Continuously fires upward-soaring clones above the flying projectile.', makeThrowerMod(propagate({ duration: 0.8, count: 1, scope: spatial.ballistic({ speed: 18, pitch: 1.35, bodyRadius: 0.08 }), modifiers: [motion.gravity(-0.3)] }), emit({ scope: spatial.sphere(1.3, 1), channels: [harm(0.55), kin(0.45)] }), 0.24, 14)),
  entry('Larpa Explosion', 'Projectile Modifier', 'modifier', 'Magic 2-stage: carrier end -> 8-way radial clone ring', 'Burst-clones the projectile in an 8-way radial ring upon impact or expiry.', chainMagic(
    spell([propagate({ duration: 1.2, scope: spatial.ballistic({ speed: 20, bodyRadius: 0.12 }), modifiers: [motion.gravity(0.1)] }), port(0)], [edge(0, 'end', 1, 1)]),
    spell([
      propagate({ duration: 0.8, count: 8, scope: spatial.ballistic({ speed: 16, spread: Math.PI, fan: 1, bodyRadius: 0.07 }), modifiers: [motion.gravity(0.1)] }),
      emit({ scope: spatial.sphere(1.4, 1), channels: [heat(0.45), harm(0.35), kin(0.2)] }),
    ], [edge(0, 'end', 1, 1)]),
  )),
  entry('Clusterbolt', 'Projectile Modifier', 'modifier', 'Magic 2-stage: impact -> 6 bouncing cluster bomblets', 'Splits on impact into six bouncing secondary cluster bomblets.', chainMagic(
    spell([propagate({ duration: 1.1, scope: spatial.ballistic({ speed: 22, bodyRadius: 0.12 }), modifiers: [motion.gravity(0.25)] }), port(0)], [edge(0, 'end', 1, 1)]),
    spell([
      propagate({ duration: 0.9, count: 6, scope: spatial.ballistic({ speed: 13, spread: Math.PI, fan: 1, bodyRadius: 0.07 }), modifiers: [motion.gravity(0.55), motion.bounce(2), motion.restitution(0.7)] }),
      emit({ scope: spatial.sphere(1.5, 1.1), channels: [heat(0.5), harm(0.3), kin(0.2)] }),
    ], [edge(0, 'end', 1, 1)]),
  )),
  entry('Firecrackers', 'Projectile Modifier', 'modifier', 'Magic 3-stage: carrier -> periodic gate -> mini-crackers', 'Sputters rapid crackling miniature blasts along its flight and on impact.', makeThrowerMod(propagate({ duration: 0.35, count: 2, scope: spatial.ballistic({ speed: 10, spread: Math.PI, fan: 1, bodyRadius: 0.05 }), modifiers: [motion.gravity(0.3)] }), emit({ scope: spatial.sphere(1.2, 1), channels: [heat(0.55), rad(0.3), kin(0.15)] }), 0.2, 16)),
  entry('Octagonal Bolt Bundle', 'Projectile Modifier', 'modifier', 'Magic 2-stage: motion-trigger -> 8-way octagonal split', 'Splits in mid-flight into an exact 8-point octagonal ring of bolts.', chainMagic(
    spell([propagate({ duration: 0.65, scope: spatial.ballistic({ speed: 18, bodyRadius: 0.12 }), modifiers: [motion.gravity(0.25), modCh('motion-trigger', 0.7)] }), port(0)], [edge(0, 'end', 1, 1)]),
    spell([
      propagate({ duration: 1.1, count: 8, scope: spatial.ballistic({ speed: 22, spread: Math.PI, fan: 1, bodyRadius: 0.07 }), modifiers: [motion.gravity(0.1)] }),
      emit({ scope: spatial.sphere(1.1, 1), channels: [harm(0.55), kin(0.45)] }),
    ], [edge(0, 'end', 1, 1)]),
  )),
  entry('Chain Spell', 'Projectile Modifier', 'modifier', '3-stage Magic chain: expire -> re-cast ahead!', 'Re-casts the projectile automatically 3 consecutive times along its trajectory.', finishNoitaMagic((() => {
    const hop = (): Spell => spell([
      propagate({ duration: 0.35, scope: spatial.ballistic({ speed: 24, bodyRadius: 0.08 }), modifiers: [motion.gravity(0)] }),
      emit({ scope: spatial.sphere(1.2, 1), channels: [elec(0.5), harm(0.5)] }),
      port(0),
    ], [edge(0, 'end', 1, 0.3), edge(0, 'expire', 2, 0.7)]);
    const fin = makeBoltSpell({ speed: 24, dur: 0.4, radius: 1.4, ch: [elec(0.5), harm(0.5)] });
    let m = attach(single(LEX, hop(), reg), { instance: 0, port: 0 }, single(LEX, hop(), reg), reg);
    m = attach(m, { instance: 1, port: 0 }, single(LEX, fin, reg), reg);
    return m;
  })())),

  // -- Orbits (4)
  entry('Fireball Orbit', 'Projectile Modifier', 'modifier', '4 blazing fireballs orbiting the primary shot', 'Surrounds the flying projectile with four whirling explosive fireballs.', makeOrbitMod([heat(0.55), harm(0.25), kin(0.2)], 4, 1.8, 11)),
  entry('Nuke Orbit', 'Projectile Modifier', 'modifier', '4 mini-nukes orbiting the primary shot!', 'Notoriously absurd Noita modifier: four thermonuclear warheads orbiting every shot.', makeOrbitMod([heat(0.45), harm(0.4), kin(0.15)], 4, 4.2, 9), { featured: true }),
  entry('Sawblade Orbit', 'Projectile Modifier', 'modifier', '4 spinning razor sawblades orbiting the shot', 'Encircles the projectile with four lethal slicing sawblades.', makeOrbitMod([harm(0.8), kin(0.2)], 4, 1.2, 12)),
  entry('Plasma Beam Orbit', 'Projectile Modifier', 'modifier', 'Magic 2-stage: carrier -> rotating cutting plasma beams', 'Attaches four searing plasma beams spinning around the flying bolt.', chainMagic(
    spell([propagate({ duration: 3.0, scope: spatial.ballistic({ speed: 10, bodyRadius: 0.14 }), modifiers: [motion.gravity(0)] }), port(0)], [edge(0, 'start', 1, 1)]),
    spell([
      gate({ trigger: 'periodic', duration: 2.8, cooldown: 0.18, perFire: 0.1, scope: spatial.sphere(1, 1), aspects: [spatial.sweep(3.2)] }),
      emit({ duration: 0.16, scope: spatial.line(4.5, 0.24, 0.3), channels: [heat(0.5), harm(0.35), rad(0.15)] }),
    ], [edge(0, 'start', 1, 1)]),
  )),

  // -- Throwers & Personal Casters (8; Fireball Thrower in noita.ts)
  entry('Two-Way Fireball Thrower', 'Projectile Modifier', 'modifier', 'Magic 3-stage: carrier -> periodic gate -> paired fireballs', 'Shoots twin opposed fireballs outward throughout the carrier’s flight.', makeThrowerMod(propagate({ duration: 0.8, count: 2, scope: spatial.ballistic({ speed: 14, spread: Math.PI, fan: 1, bodyRadius: 0.1 }), modifiers: [motion.gravity(0.15)] }), emit({ scope: spatial.sphere(2.0, 1.1), channels: [heat(0.55), harm(0.25), kin(0.2)] }), 0.28, 10)),
  entry('Lightning Thrower', 'Projectile Modifier', 'modifier', 'Magic 3-stage: carrier -> periodic gate -> lightning bolts', 'Periodically fires crackling lightning bolts outward as it flies.', makeThrowerMod(propagate({ duration: 0.45, count: 2, scope: spatial.ballistic({ speed: 42, spread: Math.PI, fan: 1, bodyRadius: 0.08 }), modifiers: [motion.gravity(0), motion.pierce(2)] }), emit({ scope: spatial.sphere(2.0, 1.1), channels: [elec(0.7), kin(0.3)] }), 0.32, 10)),
  entry('Tentacler', 'Projectile Modifier', 'modifier', 'Magic 2-stage: carrier -> periodic lashing tentacles', 'Lashes whipping eldritch tentacles outward along its flight.', chainMagic(
    spell([propagate({ duration: 3.2, scope: spatial.ballistic({ speed: 9, bodyRadius: 0.14 }), modifiers: [motion.gravity(0.05)] }), port(0)], [edge(0, 'start', 1, 1)]),
    spell([
      gate({ trigger: 'periodic', duration: 3.0, cooldown: 0.35, perFire: 0.18, scope: spatial.sphere(1, 1), aspects: [spatial.sweep(2.4)] }),
      emit({ duration: 0.2, scope: spatial.line(4.8, 0.36, 0.35), channels: [harm(0.7), kin(0.3)] }),
    ], [edge(0, 'start', 1, 1)]),
  )),
  entry('Plasma Beam Thrower', 'Projectile Modifier', 'modifier', 'Magic 2-stage: carrier -> periodic sweeping plasma beams', 'Emits blazing plasma beams in rotating directions all along its flight.', chainMagic(
    spell([propagate({ duration: 3.2, scope: spatial.ballistic({ speed: 8, bodyRadius: 0.14 }), modifiers: [motion.gravity(0)] }), port(0)], [edge(0, 'start', 1, 1)]),
    spell([
      gate({ trigger: 'periodic', duration: 3.0, cooldown: 0.28, perFire: 0.14, scope: spatial.sphere(1, 1), aspects: [spatial.sweep(2.6)] }),
      emit({ duration: 0.22, scope: spatial.line(6.5, 0.26, 0.3), channels: [heat(0.5), harm(0.35), rad(0.15)] }),
    ], [edge(0, 'start', 1, 1)]),
  )),
  entry('Personal Fireball Thrower', 'Projectile Modifier', 'modifier', 'Magic 3-stage: curse bolt -> periodic gate -> radial fireballs', 'Attaches a lingering fireball-spewing hex directly onto the struck enemy.', chainMagic(
    spell([propagate({ duration: 1.5, scope: spatial.ballistic({ speed: 28, bodyRadius: 0.09 }), modifiers: [motion.gravity(0.08)] }), port(0)], [edge(0, 'end', 1, 1)]),
    spell([gate({ trigger: 'periodic', duration: 5.0, cooldown: 0.45, perFire: 0.18, scope: spatial.sphere(1.5, 1) }), port(0)], [edge(0, 'start', 1, 1)]),
    spell([
      propagate({ duration: 0.65, count: 4, scope: spatial.ballistic({ speed: 12, spread: Math.PI, fan: 1, bodyRadius: 0.09 }), modifiers: [motion.gravity(0.2)] }),
      emit({ scope: spatial.sphere(2.0, 1.1), channels: [heat(0.55), harm(0.25), kin(0.2)] }),
    ], [edge(0, 'end', 1, 1)]),
  )),
  entry('Personal Gravity Field', 'Projectile Modifier', 'modifier', 'curses target with an inward projectile magnet', 'Turns the struck enemy into a walking gravity well pulling shots straight into them.', oneSpell(spell([
    propagate({ duration: 1.5, scope: spatial.ballistic({ speed: 28, bodyRadius: 0.09 }), modifiers: [motion.gravity(0.08)] }),
    emit({ duration: 5.5, scope: spatial.sphere(4.2, 0.4), aspects: spatial.dir([-0.9, 0, 0.3]), channels: [kin(0.65), convSpell(0.35)] }),
  ], [edge(0, 'end', 1, 1)]))),
  entry('Personal Tentacler', 'Projectile Modifier', 'modifier', 'Magic 2-stage: curse bolt -> periodic tentacle lashes', 'Afflicts the struck foe with wild radial tentacle lashes.', chainMagic(
    spell([propagate({ duration: 1.5, scope: spatial.ballistic({ speed: 28, bodyRadius: 0.09 }), modifiers: [motion.gravity(0.08)] }), port(0)], [edge(0, 'end', 1, 1)]),
    spell([
      gate({ trigger: 'periodic', duration: 5.0, cooldown: 0.4, perFire: 0.16, scope: spatial.sphere(1.5, 1), aspects: [spatial.sweep(2.8)] }),
      emit({ duration: 0.2, scope: spatial.line(4.5, 0.35, 0.35), channels: [harm(0.65), curse(0.35)] }),
    ], [edge(0, 'start', 1, 1)]),
  )),
  entry('Personal Lightning Caster', 'Projectile Modifier', 'modifier', 'Magic 2-stage: curse bolt -> periodic lightning discharges', 'Turns the struck creature into a walking lightning rod discharging bolts.', chainMagic(
    spell([propagate({ duration: 1.5, scope: spatial.ballistic({ speed: 28, bodyRadius: 0.09 }), modifiers: [motion.gravity(0.08)] }), port(0)], [edge(0, 'end', 1, 1)]),
    spell([
      gate({ trigger: 'periodic', duration: 5.0, cooldown: 0.55, perFire: 0.2, scope: spatial.sphere(2.0, 1) }),
      emit({ scope: spatial.sphere(3.0, 1.1), aspects: spatial.dir([1, 0, 0]), channels: [elec(0.75), kin(0.25)] }),
    ], [edge(0, 'start', 1, 1)]),
  )),

  // -- Material Transmutations (7)
  entry('Blood To Acid', 'Projectile Modifier', 'modifier', 'transmutes nearby blood into corrosive acid', 'Converts nearby pools of blood into deadly sizzling acid.', makeTransmuteMod(acid(0.55))),
  entry('Chaotic Transmutation', 'Projectile Modifier', 'modifier', 'chaotic alchemical matter conversion', 'Unpredictably transmutes nearby liquids and powders into exotic substances.', makeTransmuteMod(poly(0.55))),
  entry('Ground To Sand', 'Projectile Modifier', 'modifier', 'crumbles solid stone into loose granular sand', 'Disintegrates solid rock around the projectile into pouring sand.', makeTransmuteMod(granular(0.55), 3.0)),
  entry('Lava To Blood', 'Projectile Modifier', 'modifier', 'quenches molten lava into cool blood', 'Safely converts deadly molten lava along the flight path into blood.', makeTransmuteMod(blood(0.55), 3.0)),
  entry('Liquid Detonation', 'Projectile Modifier', 'modifier', 'Magic 2-stage: carrier -> liquid sense detonator', 'Causes liquids near the projectile to detonate explosively.', chainMagic(
    spell([propagate({ duration: 1.8, scope: spatial.ballistic({ speed: 22, bodyRadius: 0.1 }), modifiers: [motion.gravity(0.1)] }), port(0)], [edge(0, 'start', 1, 1)]),
    spell([
      gate({ trigger: 'sense', sensor: P('liquid'), threshold: 1, duration: 1.8, cooldown: 0.25, perFire: 0.25, scope: spatial.sphere(2.6, 1) }),
      emit({ scope: spatial.sphere(3.0, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [heat(0.5), harm(0.3), kin(0.2)] }),
    ], [edge(0, 'start', 1, 1)]),
  )),
  entry('Toxic Sludge To Acid', 'Projectile Modifier', 'modifier', 'upgrades toxic sludge into pure acid', 'Transmutes nearby toxic sludge into far more corrosive acid.', makeTransmuteMod(acid(0.55))),
  entry('Water To Poison', 'Projectile Modifier', 'modifier', 'corrupts nearby water into lethal poison', 'Turns nearby water pools into deadly poison along the bolt’s path.', makeTransmuteMod(poison(0.55))),

  // -- Weakening Curses, Necromancy & Power Scaling (8)
  entry('Weakening Curse - Electricity', 'Projectile Modifier', 'modifier', 'applies electrical vulnerability curse', 'Hexes struck enemies so electrical attacks deal amplified shock.', makeCurseMod(elec(0.35))),
  entry('Weakening Curse - Explosives', 'Projectile Modifier', 'modifier', 'applies explosive vulnerability curse', 'Hexes struck enemies to shatter under explosions.', makeCurseMod(heat(0.35))),
  entry('Weakening Curse - Melee', 'Projectile Modifier', 'modifier', 'applies close-quarters melee vulnerability curse', 'Weakens the target’s physical guard against slicing/melee strikes.', makeCurseMod(harm(0.35))),
  entry('Weakening Curse - Projectiles', 'Projectile Modifier', 'modifier', 'applies projectile vulnerability curse', 'Renders struck enemies vulnerable to all projectile fire.', makeCurseMod(kin(0.35))),
  entry('Venomous Curse', 'Projectile Modifier', 'modifier', 'sustained venomous poison + curse damage-over-time', 'Inflicts a lingering venomous hex that eats away vitality over 3.5s.', makeCurseMod(poison(0.35))),
  entry('Necromancy', 'Projectile Modifier', 'modifier', 'slays target -> raises loyal undead minion', 'Reanimates slain foes into fighting spectral allies.', oneSpell(spell([
    propagate({ duration: 1.5, scope: spatial.ballistic({ speed: 30, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.08)] }),
    emit({ scope: spatial.sphere(1.2, 1), channels: [harm(0.6), curse(0.4)] }),
    emit({ onset: 0.35, scope: spatial.sphere(1.8, 0.5), channels: [creature(0.75), curse(0.25)] }),
  ], [edge(0, 'end', 1, 0.55), edge(0, 'end', 2, 0.45)]))),
  entry('Essence to Power', 'Projectile Modifier', 'modifier', 'absorbs nearby foe essence into mega-bolt', 'Draws power from nearby creatures to supercharge a devastating bolt.', oneSpell(spell([
    emit({ scope: spatial.sphere(5.5, 0.5), aspects: spatial.dir([-1, 0, 0]), channels: [curse(0.5), rad(0.5)] }),
    propagate({ onset: 0.15, duration: 1.4, scope: spatial.ballistic({ speed: 36, bodyRadius: 0.14 }), modifiers: [motion.gravity(0.05)] }),
    emit({ scope: spatial.sphere(3.0, 1.1), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.6), kin(0.25), rad(0.15)] }),
  ], [edge(1, 'end', 2, 1)], [0.2, 0.8, 0]))),
  entry('Spells To Power', 'Projectile Modifier', 'modifier', 'consumes nearby projectiles -> supercharged bolt', 'Absorbs every other friendly projectile in flight to unleash an apocalyptic beam-bolt.', oneSpell(spell([
    emit({ scope: spatial.sphere(6.5, 0.4), aspects: spatial.dir([-1, 0, 0]), channels: [convSpell(0.65), rad(0.35)] }),
    propagate({ onset: 0.12, duration: 1.5, scope: spatial.ballistic({ speed: 42, bodyRadius: 0.18 }), modifiers: [motion.gravity(0)] }),
    emit({ scope: spatial.sphere(4.4, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.55), heat(0.25), kin(0.2)] }),
  ], [edge(1, 'end', 2, 1)], [0.2, 0.8, 0])), { featured: true }),

  // =========================================================================
  // 8. OTHER (all 10 Er/Ed + 9 Host-Resolved Greek Letters & Spell Duplication!)
  // =========================================================================
  entry('Add Trigger', 'Other', 'other', 'Magic link: adds contact trigger to any spell', 'Attaches a contact trigger relay to the next projectile spell.', makeRelayMagic({ speed: 32, dur: 1.3, body: 0.09, ch: [heat(0.5), harm(0.5)] }, 'contact')),
  entry('Add Timer', 'Other', 'other', 'Magic link: adds timer relay to any spell', 'Attaches a flight-timer trigger relay to the next projectile spell.', makeRelayMagic({ speed: 32, dur: 0.55, body: 0.09, ch: [elec(0.5), harm(0.5)] }, 'expire')),
  entry('Add Expiration Trigger', 'Other', 'other', 'Magic link: expire-only trigger (skips early hits)', 'Fires the linked payload ONLY if the carrier expires without hitting early.', makeRelayMagic({ speed: 24, dur: 0.8, body: 0.09, ch: [rad(0.5), harm(0.5)] }, 'expire'), { aim: 'open' }),
  entry('Divide By 2', 'Other', 'other', 'propagate count=2 twin split', 'Splits the next spell into 2 simultaneous copies.', oneSpell(makeBoltSpell({ speed: 30, dur: 1.3, count: 2, spread: 0.14, ch: [harm(0.55), kin(0.45)] }))),
  entry('Divide By 3', 'Other', 'other', 'propagate count=3 triple split', 'Splits the next spell into 3 simultaneous copies.', oneSpell(makeBoltSpell({ speed: 30, dur: 1.3, count: 3, spread: 0.22, ch: [harm(0.55), kin(0.45)] }))),
  entry('Divide By 4', 'Other', 'other', 'propagate count=4 quad split', 'Splits the next spell into 4 simultaneous copies.', oneSpell(makeBoltSpell({ speed: 30, dur: 1.3, count: 4, spread: 0.3, ch: [harm(0.55), kin(0.45)] }))),
  entry('Divide By 10', 'Other', 'other', 'propagate count=10 tenfold barrage', 'Iconic late-game Noita multiplier: fires 10 simultaneous copies in one burst.', oneSpell(makeBoltSpell({ speed: 28, dur: 1.4, count: 10, spread: 0.55, ch: [harm(0.55), kin(0.3), rad(0.15)] })), { featured: true }),
  entry('Requirement - Projectile Spells', 'Other', 'other', 'sense gate (kinetic motion) conditional burst', 'Conditional gate that fires only when projectile/motion energy crosses threshold.', oneSpell(spell([
    gate({ trigger: 'sense', sensor: P('kinetic'), threshold: 2, duration: 4.0, cooldown: 0.4, perFire: 0.5, scope: spatial.sphere(6.5, 1) }),
    emit({ scope: spatial.sphere(3.2, 1.1), channels: [harm(0.6), rad(0.4)] }),
  ], [edge(0, 'start', 1, 1)]))),
  entry('Requirement - Enemies', 'Other', 'other', 'Magic 2-stage: creature proximity gate -> triple volley', 'Conditional gate that fires only when an enemy creature is detected nearby.', chainMagic(
    spell([
      gate({ trigger: 'sense', sensor: P('creature'), threshold: 1, duration: 5.0, cooldown: 0.4, perFire: 0.5, scope: spatial.sphere(5.5, 1) }),
      port(0),
    ], [edge(0, 'start', 1, 1)]),
    spell([
      propagate({ duration: 1.0, count: 3, scope: spatial.ballistic({ speed: 36, spread: 0.35, fan: 1, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.1)] }),
      emit({ scope: spatial.sphere(1.4, 1), channels: [harm(0.65), kin(0.35)] }),
    ], [edge(0, 'end', 1, 1)]),
  )),
  entry('Summon Portal', 'Other', 'other', 'stationary sustained dimensional warp portal', 'Opens a shimmering stationary dimensional portal at the cast point.', makeCircleMagic([tele(0.6), rad(0.4)], 2.4, 6.0)),

  // -- Host-Compiled Greek Letters & Spell Duplication (9 bonus `H` demonstrations showing Magic def-sharing!)
  entry('Alpha', 'Other', 'other', 'Host->Magic: copies 1st deck spell (shared SpellDef)', 'Greek letter Alpha: duplicates the first spell on the wand, sharing 1 canonical SpellDef.', makeFormationMagic([{ yaw: 0 }, { yaw: 0.06 }], { speed: 34, ch: [harm(0.55), rad(0.25), kin(0.2)] })),
  entry('Gamma', 'Other', 'other', 'Host->Magic: copies last deck spell (shared SpellDef)', 'Greek letter Gamma: duplicates the final spell on the wand (infinite limited-charge trick!).', makeFormationMagic([{ yaw: -0.05 }, { yaw: 0.05 }], { speed: 22, radius: 2.4, ch: [heat(0.55), harm(0.3), kin(0.15)] })),
  entry('Mu', 'Other', 'other', 'Host->Magic: applies all wand modifiers to payload', 'Greek letter Mu: stacks every modifier on the wand onto a single supercharged bolt.', oneSpell(makeBoltSpell({ speed: 34, dur: 2.2, body: 0.12, radius: 2.2, mods: [motion.gravity(0), motion.homing(3.2), motion.pierce(4)], ch: [harm(0.5), heat(0.25), elec(0.25)], trail: { ch: [heat(0.5), elec(0.5)], radius: 0.9 } }))),
  entry('Omega', 'Other', 'other', 'Host->Magic: casts every spell on wand together!', 'Greek letter Omega: fires every spell in the wand simultaneously as one multi-instance Magic.', finishNoitaMagic((() => {
    let m = single(LEX, makeBoltSpell({ speed: 36, ch: [harm(0.6), kin(0.4)] }), reg);
    m = superpose(m, single(LEX, makeBoltSpell({ speed: 24, radius: 2.4, ch: [heat(0.6), kin(0.4)] }), reg), 0.5, reg);
    m = superpose(m, single(LEX, makeBoltSpell({ speed: 44, ch: [elec(0.7), rad(0.3)] }), reg), 2 / 3, reg);
    return m;
  })()), { featured: true }),
  entry('Phi', 'Other', 'other', 'Host->Magic: echoes all projectiles on wand', 'Greek letter Phi: copies every projectile spell in the wand into a parallel salvo.', makeFormationMagic([{ yaw: -0.18 }, { yaw: 0 }, { yaw: 0.18 }], { speed: 32, ch: [harm(0.55), kin(0.45)] })),
  entry('Sigma', 'Other', 'other', 'Host->Magic: echoes all static projectiles on wand', 'Greek letter Sigma: copies every static AoE spell on the wand (free Circle of Vigour!).', oneSpell(spell([
    emit({ duration: 4.5, scope: spatial.sphere(3.6, 0.2), channels: [healing(1)] }),
    emit({ duration: 4.5, scope: spatial.shell(3.6, 0.5, 0.2), channels: [shield(0.7), rad(0.3)] }),
  ], [], [0.65, 0.35]))),
  entry('Tau', 'Other', 'other', 'Host->Magic: copies the next 2 spells together', 'Greek letter Tau: duplicates the next two spells on the wand in a twin cast.', makeFormationMagic([{ yaw: -0.1 }, { yaw: 0.1 }], { speed: 28, radius: 1.6, ch: [elec(0.5), heat(0.5)] })),
  entry('Zeta', 'Other', 'other', 'Host->Magic: copies a spell from another wand', 'Greek letter Zeta: echoes a cross-wand spell seamlessly as a sibling instance.', makeFormationMagic([{ yaw: 0 }, { yaw: 0.12 }], { speed: 30, ch: [freeze(0.6), harm(0.4)] })),
  entry('Spell Duplication', 'Other', 'other', 'Host->Magic: duplicates prior cast (shared SpellDef)', 'Duplicates the preceding spell cleanly via Magic multi-instance def-sharing.', makeFormationMagic([{ yaw: -0.07 }, { yaw: 0.07 }], { speed: 34, ch: [harm(0.55), kin(0.45)] })),
];
