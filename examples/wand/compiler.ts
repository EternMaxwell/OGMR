/**
 * A deck-wand compiler for `ogmr/0.8` (0013 — 8-node Flow DAG Spells & defs/instances Magics).
 *
 * A wand is a LINEAR list of cards (Noita-style). Casting draws cards in order:
 * - modifiers stack onto the next projectile;
 * - a multicast draws N more units that fire together (or replicates across formations);
 * - a divide card multiplies a projectile's instance count;
 * - a trigger projectile wires the next unit(s) as downstream Magic instances via `port(0)`;
 * - copy cards (echo/Alpha, mirror/Gamma, tau) are resolved at compile time.
 *
 * With 8-node Flow DAG Spells, every projectile unit + trail + burst + extra modifier effects
 * + timer continuation + trigger port fits cleanly in one Spell with zero child-slot overflow.
 */
import { ch, edge, emit, gate, inst, leafSpell, link, magic, modulate, port, propagate, spell } from '../../src/format/build.ts';
import { pin } from '../../src/format/compose.ts';
import { projectMagic } from '../../src/format/magic.ts';
import { SPELL_NODES, isDriverRole, type FlowEvent } from '../../src/format/spec.ts';
import type { Channel, FlowEdge, FlowNode, Link, Magic, PropagateNode, Spell } from '../../src/format/types.ts';
import { makeRegistry } from '../../fixtures/lexicons.ts';
import { motion } from '../../kits/physical-carriers.ts';
import { spatial } from '../../kits/spatial.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const W = (n: string): string => `demo.wand:${n}`;

interface Physics {
  gravity?: number;
  thrust?: number;
  bounces?: number;
  restitution?: number;
  pierce?: number;
  homing?: number;
  recall?: number;
  jitter?: number;
}

interface ExtraFragment {
  event: FlowEvent;
  weight: number;
  nodes?: FlowNode[];
  /** Multi-stage / driver-bearing modifier compiled cleanly as a wired Magic child Unit. */
  makeUnit?: () => Unit;
}

interface Shot {
  speed: number;
  duration: number;
  damage: number;
  physics: Physics;
  modifiers: Channel[];
  extra: ExtraFragment[];
  addTrigger: 'contact' | 'timer' | 'expire' | null;
  mana: number;
}

interface BaseBallistic {
  speed?: number;
  yaw?: number;
  pitch?: number;
  spread?: number;
  fan?: number;
  bodyRadius?: number;
  duration?: number;
  count?: number;
}

type ProjectileCard = {
  kind: 'projectile';
  mana: number;
  base: BaseBallistic;
  physics?: Physics;
  burst: Channel[];
  burstWhen?: FlowEvent;
  radius?: number;
  trail?: Channel[];
  trigger?: 'contact' | 'timer' | 'expire';
  payloadDraws?: number;
};
type ModifierCard = { kind: 'modifier'; mana: number; apply: (s: Shot) => void };
type StaticCard = { kind: 'static'; mana: number; node?: FlowNode; flow?: Spell };
type MulticastCard = { kind: 'multicast'; mana: number; draws: number; yaws?: number[]; spread?: number };
type DivideCard = { kind: 'divide'; mana: number; copies: number };
type AddTriggerCard = { kind: 'add-trigger'; mana: number; trigger: 'contact' | 'timer' | 'expire' };
type CopyCard = { kind: 'copy'; mana: number; which: 'first' | 'last' | 'next2' };
export type Card = ProjectileCard | ModifierCard | StaticCard | MulticastCard | DivideCard | AddTriggerCard | CopyCard;

const kin = (w = 1): Channel => ch(P('kinetic'), w);
const heat = (w = 1): Channel => ch(P('heat'), w);
const harm = (w = 1): Channel => ch(P('cohesion'), w, -1);

/** The expanded Noita-inspired card table (all pure `ogmr/0.8` over `demo.wand`). */
export const CARDS: Record<string, Card> = {
  // ---- Projectiles ----
  spark: { kind: 'projectile', mana: 5, base: { speed: 40, duration: 1.2, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin(0.7), harm(0.3)], radius: 0.6 },
  bolt: { kind: 'projectile', mana: 15, base: { speed: 28, duration: 1.5, bodyRadius: 0.1 }, physics: { gravity: 0.1 }, burst: [kin(0.6), harm(0.4)], radius: 1 },
  spitter: { kind: 'projectile', mana: 5, base: { speed: 34, duration: 0.38, bodyRadius: 0.06 }, physics: { gravity: 0.15 }, burst: [kin(0.6), harm(0.4)], radius: 0.55 },
  triplicate: { kind: 'projectile', mana: 20, base: { speed: 36, duration: 1.1, spread: 0.16, fan: 1, count: 3, bodyRadius: 0.06 }, physics: { gravity: 0.1 }, burst: [kin(0.6), harm(0.4)], radius: 0.55 },
  fireball: { kind: 'projectile', mana: 40, base: { speed: 18, duration: 2, bodyRadius: 0.2 }, physics: { gravity: 0.3 }, burst: [heat(0.5), kin(0.3), harm(0.2)], radius: 3, trail: [heat()] },
  firebolt: { kind: 'projectile', mana: 30, base: { speed: 22, duration: 2, bodyRadius: 0.14 }, physics: { gravity: 0.25, bounces: 2, restitution: 0.8 }, burst: [heat(0.55), kin(0.25), harm(0.2)], radius: 2.2, trail: [heat()] },
  bomb: { kind: 'projectile', mana: 25, base: { speed: 8, duration: 3, bodyRadius: 0.25 }, burst: [harm(0.7), kin(0.3)], radius: 4 },
  'holy-bomb': { kind: 'projectile', mana: 150, base: { speed: 9, duration: 2.4, bodyRadius: 0.3 }, physics: { gravity: 0.8, bounces: 3, restitution: 0.65 }, burst: [harm(0.5), kin(0.3), ch(P('radiance'), 0.2)], radius: 6.5 },
  orb: { kind: 'projectile', mana: 30, base: { speed: 6, duration: 4, bodyRadius: 0.4 }, physics: { gravity: 0 }, burst: [kin(0.5), ch(W('electricity'), 0.5)], radius: 2 },
  arrow: { kind: 'projectile', mana: 10, base: { speed: 30, duration: 2, bodyRadius: 0.05 }, burst: [kin(0.8), harm(0.2)], radius: 0.4 },
  bubble: { kind: 'projectile', mana: 6, base: { speed: 15, duration: 3, bodyRadius: 0.1 }, physics: { gravity: 0.2, bounces: 6, restitution: 0.85 }, burst: [kin()], burstWhen: 'contact', radius: 0.5 },
  lance: { kind: 'projectile', mana: 30, base: { speed: 60, duration: 1, bodyRadius: 0.05 }, physics: { gravity: 0, pierce: 3 }, burst: [harm(0.6), kin(0.4)], burstWhen: 'contact', radius: 0.5 },
  disc: { kind: 'projectile', mana: 12, base: { speed: 20, duration: 2.5, bodyRadius: 0.15 }, physics: { gravity: 0 }, burst: [harm(0.7), kin(0.3)], burstWhen: 'contact', radius: 0.5 },
  'giga-disc': { kind: 'projectile', mana: 40, base: { speed: 22, duration: 3.2, bodyRadius: 0.25 }, physics: { gravity: 0, recall: 6, bounces: 4, restitution: 0.9, pierce: 2 }, burst: [harm(0.8), kin(0.2)], burstWhen: 'contact', radius: 0.9 },
  pollen: { kind: 'projectile', mana: 8, base: { speed: 6, duration: 5, bodyRadius: 0.05 }, physics: { gravity: 0, homing: 2 }, burst: [ch(W('poison'), 1)], radius: 0.5 },
  'freezing-gaze': { kind: 'projectile', mana: 50, base: { speed: 26, duration: 0.9, spread: 0.45, fan: 1, count: 10, bodyRadius: 0.06 }, physics: { gravity: 0.05 }, burst: [ch(W('freeze'), 0.7), kin(0.3)], radius: 0.6 },
  'propane-tank': { kind: 'projectile', mana: 75, base: { speed: 10, duration: 2.2, bodyRadius: 0.25 }, physics: { gravity: 0.5, thrust: 2.8, jitter: 0.85 }, burst: [ch(W('freeze'), 0.45), harm(0.35), kin(0.2)], radius: 4.5 },
  'black-hole': { kind: 'projectile', mana: 180, base: { speed: 3, duration: 4, bodyRadius: 0.5 }, physics: { gravity: 0 }, burst: [harm()], radius: 2, trail: [harm(0.6), ch(P('kinetic'), 0.4)] },
  meteor: { kind: 'projectile', mana: 110, base: { speed: 22, pitch: -0.2, duration: 2.4, bodyRadius: 0.3 }, physics: { gravity: 0.9 }, burst: [heat(0.45), harm(0.35), kin(0.2)], radius: 5.5, trail: [heat(0.7), ch(W('lava'), 0.3)] },
  lightning: { kind: 'projectile', mana: 70, base: { speed: 75, duration: 0.35, bodyRadius: 0.1 }, physics: { gravity: 0, pierce: 2 }, burst: [ch(W('electricity'), 0.7), kin(0.3)], radius: 2.6 },
  slimeball: { kind: 'projectile', mana: 20, base: { speed: 16, duration: 2.2, bodyRadius: 0.18 }, physics: { gravity: 0.5, bounces: 3, restitution: 0.7 }, burst: [ch(W('slime'), 0.6), harm(0.4)], radius: 1.5 },
  'magic-missile': { kind: 'projectile', mana: 70, base: { speed: 14, duration: 2.5, bodyRadius: 0.18 }, physics: { gravity: 0.1, thrust: 3.5 }, burst: [harm(0.45), kin(0.35), heat(0.2)], radius: 4, trail: [heat()] },
  'long-distance': { kind: 'projectile', mana: 0, base: { speed: 45, duration: 0.16, bodyRadius: 0.04 }, physics: { gravity: 0, pierce: 12 }, burst: [ch(P('radiance'), 1)], radius: 0.3, trigger: 'expire' },
  'spark-trigger': { kind: 'projectile', mana: 10, base: { speed: 40, duration: 1.2, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin(0.7), harm(0.3)], radius: 0.6, trigger: 'contact' },
  'spark-double-trigger': { kind: 'projectile', mana: 15, base: { speed: 40, duration: 1.2, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin()], radius: 0.6, trigger: 'contact', payloadDraws: 2 },
  'spark-timer': { kind: 'projectile', mana: 10, base: { speed: 40, duration: 1.2, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin(0.7), harm(0.3)], radius: 0.6, trigger: 'timer' },
  'spark-expiry': { kind: 'projectile', mana: 10, base: { speed: 40, duration: 0.6, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin(0.7), harm(0.3)], radius: 0.6, trigger: 'expire' },
  'orb-trigger': { kind: 'projectile', mana: 40, base: { speed: 10, duration: 3, bodyRadius: 0.3 }, physics: { gravity: 0 }, burst: [ch(W('electricity'), 0.6), kin(0.4)], radius: 1.8, trigger: 'contact' },

  // ---- Modifiers ----
  bounce: { kind: 'modifier', mana: 0, apply: (s) => ((s.physics.bounces = (s.physics.bounces ?? 0) + 10), (s.physics.restitution = 0.9)) },
  'remove-bounce': { kind: 'modifier', mana: 0, apply: (s) => (s.physics.bounces = 0) },
  'explosive-bounce': {
    kind: 'modifier', mana: 25,
    apply: (s) => s.extra.push({ event: 'contact', weight: 0.3, nodes: [emit({ scope: spatial.sphere(2, 1), channels: [harm(0.6), kin(0.4)] })] }),
  },
  pierce: { kind: 'modifier', mana: 75, apply: (s) => (s.physics.pierce = (s.physics.pierce ?? 0) + 5) },
  homing: { kind: 'modifier', mana: 70, apply: (s) => (s.physics.homing = 3) },
  boomerang: { kind: 'modifier', mana: 10, apply: (s) => (s.physics.recall = 5) },
  'chaotic-path': { kind: 'modifier', mana: 0, apply: (s) => (s.physics.jitter = 0.85) },
  'speed-up': { kind: 'modifier', mana: 3, apply: (s) => (s.speed *= 1.75) },
  'heavy-shot': { kind: 'modifier', mana: 7, apply: (s) => ((s.speed *= 0.5), (s.damage *= 1.6)) },
  'light-shot': { kind: 'modifier', mana: 5, apply: (s) => ((s.speed *= 1.6), (s.damage *= 0.6)) },
  'damage-plus': { kind: 'modifier', mana: 5, apply: (s) => (s.damage *= 1.5) },
  'increase-lifetime': { kind: 'modifier', mana: 40, apply: (s) => (s.duration *= 2) },
  'reduce-lifetime': { kind: 'modifier', mana: 10, apply: (s) => (s.duration *= 0.5) },
  accelerate: { kind: 'modifier', mana: 20, apply: (s) => (s.physics.thrust = (s.physics.thrust ?? 0) + 1.5) },
  decelerate: { kind: 'modifier', mana: 10, apply: (s) => (s.physics.thrust = (s.physics.thrust ?? 0) - 1.5) },
  'anti-gravity': { kind: 'modifier', mana: 15, apply: (s) => (s.physics.gravity = -0.6) },
  gravity: { kind: 'modifier', mana: 15, apply: (s) => (s.physics.gravity = 2) },
  'fire-trail': {
    kind: 'modifier', mana: 10,
    apply: (s) => s.extra.push({ event: 'start', weight: 0.1, nodes: [emit({ duration: 1, scope: spatial.sphere(0.5, 1), channels: [heat()] })] }),
  },
  'water-trail': {
    kind: 'modifier', mana: 10,
    apply: (s) => s.extra.push({ event: 'start', weight: 0.1, nodes: [emit({ duration: 1, scope: spatial.sphere(0.5, 1), channels: [ch(P('liquid'), 1)] })] }),
  },
  'oil-trail': {
    kind: 'modifier', mana: 10,
    apply: (s) => s.extra.push({ event: 'start', weight: 0.1, nodes: [emit({ duration: 1, scope: spatial.sphere(0.5, 1), channels: [ch(W('oil'), 1)] })] }),
  },
  'acid-trail': {
    kind: 'modifier', mana: 15,
    apply: (s) => s.extra.push({ event: 'start', weight: 0.12, nodes: [emit({ duration: 1, scope: spatial.sphere(0.6, 1), channels: [ch(W('acid'), 1)] })] }),
  },
  'poison-trail': {
    kind: 'modifier', mana: 10,
    apply: (s) => s.extra.push({ event: 'start', weight: 0.1, nodes: [emit({ duration: 1, scope: spatial.sphere(0.5, 1), channels: [ch(W('poison'), 1)] })] }),
  },
  'damage-field': {
    kind: 'modifier', mana: 25,
    apply: (s) => s.extra.push({ event: 'start', weight: 0.25, nodes: [emit({ duration: 3, scope: spatial.sphere(2.2, 0.5), channels: [harm(0.75), heat(0.25)] })] }),
  },
  'matter-eater': {
    kind: 'modifier', mana: 60,
    apply: (s) => s.extra.push({ event: 'start', weight: 0.22, nodes: [emit({ duration: 2.5, scope: spatial.sphere(1.2, 0), channels: [harm()] })] }),
  },
  'fireball-thrower': {
    kind: 'modifier', mana: 100,
    apply: (s) => s.extra.push({
      event: 'start',
      weight: 0.4,
      makeUnit: () => {
        const pe = edge(0, 'start', 1, 1);
        const radial: Unit = {
          spell: spell(
            [
              propagate({ duration: 0.7, count: 4, scope: spatial.ballistic({ speed: 12, spread: Math.PI, fan: 1 }), modifiers: [motion.gravity(0.2)] }),
              emit({ scope: spatial.sphere(1.8, 1), channels: [heat(0.6), kin(0.4)] }),
            ],
            [edge(0, 'end', 1, 1)],
          ),
          mana: 40,
          payloads: [],
        };
        return {
          spell: spell([gate({ trigger: 'periodic', duration: 3, cooldown: 0.35, perFire: 0.25, scope: spatial.sphere(1, 1) }), port(0)], [pe]),
          mana: 100,
          payloads: [{ unit: radial, portEdge: pe, portIdx: 0, fixedWeight: 1 }],
        };
      },
    }),
  },
  'freeze-charge': {
    kind: 'modifier', mana: 10,
    apply: (s) => s.extra.push({ event: 'contact', weight: 0.25, nodes: [emit({ scope: spatial.sphere(1.4, 1), channels: [ch(W('freeze'), 1)] })] }),
  },
  'electric-charge': {
    kind: 'modifier', mana: 20,
    apply: (s) => s.extra.push({ event: 'contact', weight: 0.25, nodes: [emit({ scope: spatial.sphere(1.8, 1), channels: [ch(W('electricity'), 1)] })] }),
  },
  explosive: {
    kind: 'modifier', mana: 30,
    apply: (s) => s.extra.push({ event: 'end', weight: 0.3, nodes: [emit({ scope: spatial.sphere(3, 1.5), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.6), kin(0.4)] })] }),
  },
  knockback: {
    kind: 'modifier', mana: 5,
    apply: (s) => s.extra.push({ event: 'contact', weight: 0.15, nodes: [emit({ scope: spatial.sphere(1.5, 1), aspects: spatial.dir([1, 0, 0]), channels: [kin()] })] }),
  },
  'crit-on-wet': {
    kind: 'modifier', mana: 10,
    apply: (s) => s.extra.push({
      event: 'contact',
      weight: 0.3,
      makeUnit: () => ({
        spell: spell(
          [
            gate({ trigger: 'sense', sensor: P('liquid'), threshold: 0.5, duration: 0, scope: spatial.sphere(1, 1) }),
            emit({ scope: spatial.sphere(1.25, 1), channels: [harm()] }),
          ],
          [edge(0, 'start', 1, 1)],
        ),
        mana: 10,
        payloads: [],
      }),
    }),
  },
  'crit-on-burning': {
    kind: 'modifier', mana: 10,
    apply: (s) => s.extra.push({
      event: 'contact',
      weight: 0.3,
      makeUnit: () => ({
        spell: spell(
          [
            gate({ trigger: 'sense', sensor: P('heat'), threshold: 5, duration: 0, scope: spatial.sphere(1.2, 1) }),
            emit({ scope: spatial.sphere(1.5, 1), channels: [harm(0.7), heat(0.3)] }),
          ],
          [edge(0, 'start', 1, 1)],
        ),
        mana: 10,
        payloads: [],
      }),
    }),
  },
  drag: { kind: 'modifier', mana: 5, apply: (s) => s.modifiers.push(ch(P('drag'), 0.05, 0.6)) },
  wave: { kind: 'modifier', mana: 0, apply: (s) => s.modifiers.push(ch(W('wave'), 0.05, 0.5)) },
  orbit: { kind: 'modifier', mana: 0, apply: (s) => s.modifiers.push(ch(W('orbit'), 0.05, 0.5)) },
  'ping-pong': { kind: 'modifier', mana: 0, apply: (s) => s.modifiers.push(ch(W('ping-pong'), 0.05, 0.6)) },
  spiral: { kind: 'modifier', mana: 0, apply: (s) => s.modifiers.push(ch(W('spiral'), 0.05, 0.5)) },

  // ---- Static projectiles, beams, clouds & materials ----
  chainsaw: { kind: 'static', mana: 1, node: emit({ scope: spatial.cone(1.8, 0.45, 0.5), channels: [harm(0.7), kin(0.3)] }) },
  'luminous-drill': { kind: 'static', mana: 10, node: emit({ duration: 0.12, scope: spatial.line(3.5, 0.22, 0.4), channels: [harm(0.65), ch(P('radiance'), 0.2), kin(0.15)] }) },
  'plasma-beam': { kind: 'static', mana: 40, node: emit({ onset: 0.2, duration: 2.0, scope: spatial.line(11, 0.28, 0.3), channels: [heat(0.5), harm(0.35), ch(P('radiance'), 0.15)] }) },
  'plasma-beam-cross': {
    kind: 'static', mana: 65,
    flow: spell(
      [
        gate({ trigger: 'periodic', duration: 2.6, cooldown: 0.12, perFire: 0.08, scope: spatial.sphere(1, 1), aspects: [spatial.sweep(2.4)] }),
        emit({ duration: 0.12, scope: spatial.line(7.5, 0.24, 0.4), channels: [heat(0.45), harm(0.4), ch(P('radiance'), 0.15)] }),
      ],
      [edge(0, 'start', 1, 1)],
    ),
  },
  'death-cross': {
    kind: 'static', mana: 40,
    flow: spell(
      [
        emit({ duration: 0.75, scope: spatial.sphere(0.9, 1), channels: [ch(P('radiance'), 1)] }),
        emit({ onset: 0.75, duration: 0.15, scope: spatial.line(6.5, 0.4, 0.5), channels: [harm(0.6), kin(0.25), heat(0.15)] }),
        emit({ onset: 0.75, duration: 0.15, scope: spatial.wall(6.5, 0.5, 0.5), channels: [harm(0.6), kin(0.25), heat(0.15)] }),
      ],
      [],
      [0.08, 0.46, 0.46],
    ),
  },
  'unstable-crystal': {
    kind: 'static', mana: 20,
    flow: spell(
      [
        gate({ trigger: 'sense', sensor: P('kinetic'), threshold: 10, duration: 10, cooldown: 0.5, perFire: 1, scope: spatial.sphere(3.2, 1) }),
        emit({ scope: spatial.sphere(3.8, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.55), kin(0.45)] }),
      ],
      [edge(0, 'start', 1, 1)],
    ),
  },
  'rain-cloud': {
    kind: 'static', mana: 20,
    flow: spell(
      [
        gate({ trigger: 'periodic', duration: 6, cooldown: 0.4, perFire: 0.15, scope: spatial.sphere(3, 0) }),
        emit({ scope: spatial.sphere(3.2, 0.5), channels: [ch(P('liquid'), 1)] }),
      ],
      [edge(0, 'start', 1, 1)],
    ),
  },
  thundercloud: {
    kind: 'static', mana: 50,
    flow: spell(
      [
        gate({ trigger: 'periodic', duration: 6, cooldown: 0.75, perFire: 0.2, scope: spatial.sphere(3.5, 0) }),
        emit({ scope: spatial.sphere(3.5, 0.5), channels: [ch(P('liquid'), 1)] }),
        emit({ scope: spatial.line(5.5, 0.4, 0.5), channels: [ch(W('electricity'), 0.75), kin(0.25)] }),
      ],
      [edge(0, 'start', 1, 0.4), edge(0, 'start', 2, 0.6)],
    ),
  },
  nuke: {
    kind: 'static', mana: 200,
    flow: spell(
      [
        emit({ scope: spatial.sphere(2.5, 1), aspects: [spatial.growth(4.5)], duration: 0.8, channels: [heat(0.45), harm(0.35), kin(0.2)] }),
        emit({ scope: spatial.sphere(9, 1.5), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.45), kin(0.4), ch(P('radiance'), 0.15)] }),
        emit({ onset: 0.85, duration: 1.5, scope: spatial.sphere(8, 0.5), channels: [ch(P('granular'), 0.6), heat(0.4)] }),
      ],
      [],
      [0.35, 0.5, 0.15],
    ),
  },
  explosion: { kind: 'static', mana: 80, node: emit({ scope: spatial.sphere(4, 1.5), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.5), kin(0.3), heat(0.2)] }) },
  'circle-of-fire': { kind: 'static', mana: 20, node: emit({ duration: 6, scope: spatial.sphere(3, 0), channels: [heat()] }) },
  'circle-of-acid': { kind: 'static', mana: 40, node: emit({ duration: 4, scope: spatial.sphere(1.5, 0.5), aspects: [spatial.growth(2.5)], channels: [ch(W('acid'), 1)] }) },
  'circle-of-stillness': { kind: 'static', mana: 40, node: emit({ duration: 5, scope: spatial.sphere(4.5, 0.5), channels: [ch(W('freeze'), 1)] }) },
  'summon-wall': { kind: 'static', mana: 25, node: emit({ scope: spatial.wall(5.5, 0.6, 0), channels: [ch(P('solid'), 1)] }) },
  'expanding-sphere': { kind: 'static', mana: 70, node: emit({ duration: 3, scope: spatial.sphere(0.5, 1), aspects: [spatial.growth(8)], channels: [kin(0.5), harm(0.5)] }) },
  'low-gravity-field': { kind: 'static', mana: 30, node: modulate({ duration: 6, scope: spatial.sphere(4, 1), channels: [ch(P('gravity'), 1, -0.4)] }) },
  water: { kind: 'static', mana: 10, node: emit({ duration: 1, scope: spatial.sphere(1, 1), channels: [ch(P('liquid'), 1)] }) },
  oil: { kind: 'static', mana: 10, node: emit({ duration: 1, scope: spatial.sphere(1, 1), channels: [ch(W('oil'), 1)] }) },
  acid: { kind: 'static', mana: 15, node: emit({ duration: 1, scope: spatial.sphere(1, 1), channels: [ch(W('acid'), 1)] }) },
  lava: { kind: 'static', mana: 25, node: emit({ duration: 1.5, scope: spatial.sphere(1.8, 0.5), channels: [ch(W('lava'), 1)] }) },
  'healing-circle': { kind: 'static', mana: 30, node: emit({ duration: 5, scope: spatial.sphere(3, 0), channels: [ch(W('healing'), 1)] }) },
  'summon-creature': { kind: 'static', mana: 60, node: emit({ scope: spatial.sphere(1, 1), channels: [ch(P('creature'), 1)] }) },

  // ---- Multicasts & Formations ----
  double: { kind: 'multicast', mana: 0, draws: 2 },
  triple: { kind: 'multicast', mana: 2, draws: 3 },
  quadruple: { kind: 'multicast', mana: 5, draws: 4 },
  'scatter-triple': { kind: 'multicast', mana: 1, draws: 3, yaws: [-0.35, 0, 0.35] },
  'quadruple-scatter': { kind: 'multicast', mana: 2, draws: 4, yaws: [-0.45, -0.15, 0.15, 0.45] },
  bifurcated: { kind: 'multicast', mana: 1, draws: 1, yaws: [-0.32, 0.32] },
  'behind-your-back': { kind: 'multicast', mana: 0, draws: 1, yaws: [0, Math.PI] },
  pentagon: { kind: 'multicast', mana: 5, draws: 1, spread: Math.PI, yaws: [0, 0, 0, 0, 0] },
  hexagon: { kind: 'multicast', mana: 8, draws: 1, spread: Math.PI, yaws: [0, 0, 0, 0, 0, 0] },

  // ---- Divide & Trigger Adders & Greek Copies ----
  'divide-2': { kind: 'divide', mana: 35, copies: 2 },
  'divide-3': { kind: 'divide', mana: 50, copies: 3 },
  'divide-4': { kind: 'divide', mana: 70, copies: 4 },
  'divide-10': { kind: 'divide', mana: 200, copies: 10 },
  'add-trigger': { kind: 'add-trigger', mana: 10, trigger: 'contact' },
  'add-timer': { kind: 'add-trigger', mana: 10, trigger: 'timer' },
  'add-expiry': { kind: 'add-trigger', mana: 10, trigger: 'expire' },
  echo: { kind: 'copy', mana: 30, which: 'first' },
  mirror: { kind: 'copy', mana: 30, which: 'last' },
  tau: { kind: 'copy', mana: 90, which: 'next2' },
};

interface Unit {
  spell: Spell;
  mana: number;
  payloads: Array<{ unit: Unit; portEdge: FlowEdge; portIdx: number; fixedWeight?: number }>;
}

export interface CompileResult {
  magic: Magic;
  dropped: string[];
  mana: number;
}

let reg: ReturnType<typeof makeRegistry> | undefined;
const registry = (): ReturnType<typeof makeRegistry> => (reg ??= makeRegistry());

export function compileWand(cards: string[], spellsPerCast = 1): CompileResult {
  const deck = cards.filter((c) => CARDS[c]);
  const dropped = cards.filter((c) => !CARDS[c]);
  let pos = 0;
  const draw = (): string | null => (pos < deck.length ? deck[pos++]! : null);

  const freshShot = (): Shot => ({ speed: 1, duration: 1, damage: 1, physics: {}, modifiers: [], extra: [], addTrigger: null, mana: 0 });

  const unit = (shot: Shot, depth = 0): Unit[] => {
    if (depth > 12) return [];
    const name = draw();
    if (!name) return [];
    let card = CARDS[name]!;
    if (card.kind === 'copy') {
      if (card.which === 'next2') {
        const out: Unit[] = [];
        const baseMana = shot.mana;
        for (let k = 0; k < 2 && pos + k < deck.length; k++) {
          const targetName = deck[pos + k]!;
          const tc = CARDS[targetName];
          if (tc && tc.kind !== 'copy') {
            out.push(...resolve(tc, { ...shot, mana: baseMana, physics: { ...shot.physics }, modifiers: [...shot.modifiers], extra: [...shot.extra] }, depth + 1));
          }
        }
        const share = card.mana / Math.max(1, out.length);
        for (const u of out) u.mana += share;
        return out;
      }
      const target = card.which === 'first' ? deck[0] : deck[deck.length - 1];
      if (!target || CARDS[target]!.kind === 'copy') return [];
      shot.mana += card.mana;
      card = CARDS[target]!;
      return resolve(card, shot, depth);
    }
    return resolve(card, shot, depth);
  };

  const resolve = (card: Card, shot: Shot, depth: number): Unit[] => {
    switch (card.kind) {
      case 'modifier':
        card.apply(shot);
        shot.mana += card.mana;
        return unit(shot, depth + 1);
      case 'add-trigger':
        shot.addTrigger = card.trigger;
        shot.mana += card.mana;
        return unit(shot, depth + 1);
      case 'multicast': {
        const out: Unit[] = [];
        const yaws = card.yaws ?? [];
        const draws = card.yaws && card.draws === 1 ? 1 : card.draws;
        for (let k = 0; k < draws; k++) {
          out.push(...unit({ ...shot, physics: { ...shot.physics }, modifiers: [...shot.modifiers], extra: [...shot.extra] }, depth + 1));
        }
        if (card.yaws && card.draws === 1 && out[0]) {
          const first = out[0];
          const copies = yaws.map((yaw, k) => withYaw(first, card.spread ? (2 * Math.PI * k) / yaws.length : yaw));
          return copies.map((u) => ({ ...u, mana: (first.mana + card.mana) / copies.length }));
        }
        if (card.yaws) out.forEach((u, k) => { out[k] = withYaw(u, yaws[k] ?? 0); });
        out.forEach((u) => (u.mana += card.mana / Math.max(1, out.length)));
        return out;
      }
      case 'divide': {
        const out = unit(shot, depth + 1);
        for (const u of out) {
          const root = u.spell.nodes[0];
          if (root?.role === 'propagate') {
            const args = { ...(root.scope?.args ?? {}) };
            args.spread = Math.max(args.spread ?? 0, 0.15);
            u.spell.nodes[0] = {
              ...root,
              count: Math.min(64, root.count * card.copies),
              scope: { concept: root.scope?.concept ?? P('ballistic'), args },
            };
          }
          u.mana += card.mana;
        }
        return out;
      }
      case 'static':
        return [{
          spell: card.flow ? structuredClone(card.flow) : leafSpell(structuredClone(card.node!)),
          mana: card.mana + shot.mana,
          payloads: [],
        }];
      case 'projectile':
        return [projectile(card, shot, depth)];
      case 'copy':
        return [];
    }
  };

  const projectile = (card: ProjectileCard, shot: Shot, depth: number): Unit => {
    const physics = { ...card.physics, ...shot.physics };
    const mods = [...physicsChannels(physics), ...shot.modifiers];
    const perContact = 1 / (1 + (physics.bounces ?? 0) + (physics.pierce ?? 0));
    const speed = Math.min(300, (card.base.speed ?? 10) * shot.speed);
    const fullDur = Math.min(60, (card.base.duration ?? 1) * shot.duration);
    const rootScope = spatial.ballistic({
      speed,
      yaw: card.base.yaw ?? 0,
      pitch: card.base.pitch ?? 0,
      spread: card.base.spread ?? 0,
      fan: card.base.fan ?? 0,
      bodyRadius: card.base.bodyRadius ?? 0.1,
    });
    const root: PropagateNode = propagate({ duration: fullDur, count: card.base.count ?? 1, perContact, scope: rootScope, modifiers: mods });

    const nodes: FlowNode[] = [root];
    const edges: FlowEdge[] = [];
    const payloads: Unit['payloads'] = [];
    let nextPort = 0;

    const addPortUnit = (when: FlowEvent, child: Unit, fixedWeight?: number): FlowEdge | null => {
      // Reuse existing port on the same event if we're close to the 4-leaf single-stage cap.
      if (nodes.length >= SPELL_NODES) {
        const reuse = edges.find((e) => e.from === 0 && e.event === when && nodes[e.to]?.role === 'port');
        if (reuse) {
          const pNode = nodes[reuse.to]!;
          if (pNode.role === 'port') {
            payloads.push({ unit: child, portEdge: reuse, portIdx: pNode.port, ...(fixedWeight !== undefined ? { fixedWeight } : {}) });
            return reuse;
          }
        }
        dropped.push('port-overflow');
        return null;
      }
      const pIdx = nextPort++;
      const pNodeIdx = nodes.length;
      nodes.push(port(pIdx));
      const pe = edge(0, when, pNodeIdx, fixedWeight ?? 0);
      edges.push(pe);
      payloads.push({ unit: child, portEdge: pe, portIdx: pIdx, ...(fixedWeight !== undefined ? { fixedWeight } : {}) });
      return pe;
    };

    const addFrag = (frag: ExtraFragment): FlowEdge | null => {
      if (frag.makeUnit) return addPortUnit(frag.event, frag.makeUnit(), frag.weight);
      const ns = frag.nodes ?? [];
      if (!ns.length) return null;
      if (ns.some((n) => isDriverRole(n.role))) {
        return addPortUnit(frag.event, { spell: spell(ns.map((n) => structuredClone(n))), mana: 10, payloads: [] }, frag.weight);
      }
      if (nodes.length + ns.length > SPELL_NODES) {
        // Spill overflow leaf modifiers cleanly to a Magic leafSpell instead of dropping!
        const leafUnit: Unit = { spell: leafSpell(structuredClone(ns[0]!)), mana: 10, payloads: [] };
        return addPortUnit(frag.event, leafUnit, frag.weight);
      }
      const base = nodes.length;
      for (const n of ns) nodes.push(structuredClone(n));
      const e = edge(0, frag.event, base, frag.weight);
      edges.push(e);
      return e;
    };

    const trigger = card.trigger ?? shot.addTrigger;
    let innerPayloads: Unit[] = [];
    if (trigger) {
      const draws = card.payloadDraws ?? 1;
      for (let k = 0; k < draws; k++) innerPayloads.push(...unit(freshShot(), depth + 1));
    }

    if (trigger && innerPayloads.length) {
      const when: FlowEvent = trigger === 'contact' ? 'contact' : trigger === 'expire' ? 'expire' : 'end';
      const pIdx = nextPort++;
      const portNodeIdx = nodes.length;
      nodes.push(port(pIdx));
      const portEdge = edge(0, when, portNodeIdx, 0);
      edges.push(portEdge);
      for (const u of innerPayloads) payloads.push({ unit: u, portEdge, portIdx: pIdx });
    }

    if (card.trail) {
      addFrag({ event: 'start', weight: 0.1, nodes: [emit({ duration: fullDur, scope: spatial.sphere(0.6, 1), channels: card.trail })] });
    }
    addFrag({
      event: card.burstWhen ?? 'end',
      weight: 0.5,
      nodes: [emit({ scope: spatial.sphere(card.radius ?? 1, 1), aspects: spatial.dir([1, 0, 0]), channels: card.burst })],
    });

    if (trigger === 'timer') {
      const timer = Math.min(root.duration, 0.5);
      const cont = propagate({ duration: Math.max(0.05, root.duration - timer), count: 1, perContact, scope: structuredClone(rootScope), modifiers: structuredClone(mods) });
      const contBurst = emit({ scope: spatial.sphere(card.radius ?? 1, 1), channels: card.burst });
      const contUnit: Unit = { spell: spell([cont, contBurst], [edge(0, 'end', 1, 1)]), mana: card.mana * 0.3, payloads: [] };
      addPortUnit('expire', contUnit, 0.2);
      root.duration = timer;
    }

    for (const ex of shot.extra) addFrag(ex);

    return { spell: spell(nodes, edges), mana: card.mana * shot.damage + shot.mana, payloads };
  };

  const roots: Unit[] = [];
  for (let k = 0; k < spellsPerCast; k++) roots.push(...unit(freshShot()));

  const subtreeMana = (u: Unit): number => u.mana + u.payloads.reduce((s, p) => s + subtreeMana(p.unit), 0);
  const order: Array<{ unit: Unit; entry: number }> = roots.map((u) => ({ unit: u, entry: Math.max(1, subtreeMana(u)) }));
  for (let i = 0; i < order.length; i++) for (const p of order[i]!.unit.payloads) order.push({ unit: p.unit, entry: 0 });
  const index = new Map(order.map((o, i) => [o.unit, i]));

  const links: Link[] = [];
  order.forEach((o, i) => {
    const byEdge = new Map<FlowEdge, Array<{ unit: Unit; portIdx: number; fixedWeight?: number }>>();
    for (const p of o.unit.payloads) {
      const list = byEdge.get(p.portEdge) ?? [];
      list.push({ unit: p.unit, portIdx: p.portIdx, ...(p.fixedWeight !== undefined ? { fixedWeight: p.fixedWeight } : {}) });
      byEdge.set(p.portEdge, list);
    }
    for (const [pe, ps] of byEdge) {
      const sum = ps.reduce((a, p) => a + p.unit.mana, 0);
      for (const p of ps) links.push(link(i, p.portIdx, index.get(p.unit)!, sum > 0 ? p.unit.mana / sum : 1 / ps.length));
      if (ps.every((p) => p.fixedWeight !== undefined)) {
        pe.weight = Math.min(0.9, ps.reduce((a, p) => a + (p.fixedWeight ?? 0), 0));
      } else {
        pe.weight = Math.min(0.9, sum / (o.unit.mana + sum));
      }
    }
  });

  for (const o of order) {
    const s = o.unit.spell;
    const from0 = s.edges.filter((e) => e.from === 0);
    const portEdges = from0.filter((e) => s.nodes[e.to]?.role === 'port');
    const otherEdges = from0.filter((e) => s.nodes[e.to]?.role !== 'port');
    const portSum = portEdges.reduce((a, e) => a + e.weight, 0);
    const otherSum = otherEdges.reduce((a, e) => a + e.weight, 0);
    const room = Math.max(0, 1 - portSum);
    if (otherSum > 0) for (const e of otherEdges) e.weight *= room / otherSum;
  }

  const total = order.filter((o) => o.entry > 0).reduce((a, o) => a + o.entry, 0) || 1;
  const raw = magic('demo.wand', order.map((o) => o.unit.spell), {
    instances: order.map((_, i) => inst(i)),
    entry: order.map((o) => o.entry / total),
    links,
  });
  const m = pin(projectMagic(raw, registry()), registry());
  return { magic: m, dropped, mana: total };
}

function physicsChannels(p: Physics): Channel[] {
  const out: Channel[] = [];
  if (p.gravity !== undefined && p.gravity !== 1) out.push(motion.gravity(p.gravity));
  if (p.thrust) out.push(motion.thrust(p.thrust));
  if (p.bounces) out.push(motion.bounce(p.bounces));
  if (p.bounces && p.restitution !== undefined && p.restitution !== 1) out.push(motion.restitution(p.restitution));
  if (p.pierce) out.push(motion.pierce(p.pierce));
  if (p.homing) out.push(motion.homing(p.homing));
  if (p.recall) out.push(motion.recall(p.recall));
  if (p.jitter) out.push(motion.jitter(p.jitter));
  return out;
}

function cloneUnit(u: Unit): Unit {
  const sp = structuredClone(u.spell);
  const payloads = u.payloads.map((p) => {
    const idx = u.spell.edges.indexOf(p.portEdge);
    const portEdge = idx >= 0 ? sp.edges[idx]! : p.portEdge;
    return { ...p, unit: cloneUnit(p.unit), portEdge };
  });
  return { ...u, spell: sp, payloads };
}

function withYaw(u: Unit, yaw: number): Unit {
  const copy = cloneUnit(u);
  const root = copy.spell.nodes[0];
  if (root?.role === 'propagate') {
    const args = { ...(root.scope?.args ?? {}) };
    args.yaw = wrapAngle((args.yaw ?? 0) + yaw);
    copy.spell.nodes[0] = { ...root, scope: { concept: root.scope?.concept ?? P('ballistic'), args } };
  }
  return copy;
}

const wrapAngle = (a: number): number => Math.atan2(Math.sin(a), Math.cos(a));
