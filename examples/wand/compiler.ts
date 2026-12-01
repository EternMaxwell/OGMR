/**
 * A deck-wand compiler: the genre mechanic of Noita-like games, compiled to OGMR.
 *
 * A wand is a LINEAR list of cards. Casting draws cards in order:
 * - modifiers stack onto the next projectile;
 * - a multicast draws N more units that fire together;
 * - a divide card copies the next unit N times;
 * - a trigger projectile takes the next unit(s) as its payload, cast where it hits, when its timer
 *   runs out, or when it expires;
 * - copy cards (echo, mirror) are resolved by the compiler, not by OGMR.
 *
 * OGMR has no deck. The compiler turns one cast into a DAG of spells (a magic, which has no size
 * limit). A projectile is a carrier (a bounded spell); its physics (gravity, bounce, pierce, homing,
 * ...) are carrier modifiers the world realises, and its other modifiers are children, multicasts are sibling spells, and a payload is a separate spell linked from a relay
 * port of the trigger. One card in the wand may
 * therefore become a node, a subtree or a whole sub-graph of spells: this is the point of the
 * comparison. Mana becomes the budget share.
 */
import { carrier, ch, emit, link, magic, react, relay, spell } from '../../src/format/build.ts';
import { pin } from '../../src/format/compose.ts';
import { makeRegistry } from '../../fixtures/lexicons.ts';
import type { When } from '../../src/format/spec.ts';
import type { CarrierNode, Channel, Link, Magic, RelayNode, SpellNode } from '../../src/format/types.ts';
import { motion } from '../../lexicons/physical-carriers.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const W = (n: string): string => `demo.wand:${n}`;

/** How a projectile moves and what a contact does to it: asked of the world through the root's carrier modifiers. */
interface Physics {
  /** Gravity scale. */
  gravity?: number;
  thrust?: number;
  bounces?: number;
  restitution?: number;
  pierce?: number;
  /** Turn rates toward the nearest creature, and back to the caster. */
  homing?: number;
  recall?: number;
}

/** Accumulated modifiers for the next projectile (a Noita-style "shot state"). */
interface Shot {
  speed: number;
  duration: number;
  damage: number;
  /** Physics asked of the projectile: the root lexicon's carrier modifiers. */
  physics: Physics;
  modifiers: Channel[];
  extra: SpellNode[];
  /** A trigger added by a card (Add Trigger / Timer / Expiration Trigger). */
  addTrigger: 'contact' | 'timer' | 'expire' | null;
  mana: number;
}

type ProjectileCard = {
  kind: 'projectile';
  mana: number;
  base: Partial<CarrierNode>;
  physics?: Physics;
  /** Payload channels of the burst, and where it fires. */
  burst: Channel[];
  burstWhen?: When;
  radius?: number;
  trail?: Channel[];
  /** Trigger variants carry the next unit(s) as payload. */
  trigger?: 'contact' | 'timer' | 'expire';
  payloadDraws?: number;
};
type ModifierCard = { kind: 'modifier'; mana: number; apply: (s: Shot) => void };
type StaticCard = { kind: 'static'; mana: number; node: SpellNode };
type MulticastCard = { kind: 'multicast'; mana: number; draws: number; yaws?: number[]; spread?: number };
type DivideCard = { kind: 'divide'; mana: number; copies: number };
type AddTriggerCard = { kind: 'add-trigger'; mana: number; trigger: 'contact' | 'timer' | 'expire' };
type CopyCard = { kind: 'copy'; mana: number; which: 'first' | 'last' };
export type Card = ProjectileCard | ModifierCard | StaticCard | MulticastCard | DivideCard | AddTriggerCard | CopyCard;

const kin = (w = 1): Channel => ch(P('kinetic'), w);
const heat = (w = 1): Channel => ch(P('heat'), w);
const harm = (w = 1): Channel => ch(P('cohesion'), w, -1);

/** The card table. Values are illustrative, not taken from any game. */
export const CARDS: Record<string, Card> = {
  // projectiles
  spark: { kind: 'projectile', mana: 5, base: { speed: 40, duration: 1.2, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin(0.7), harm(0.3)], radius: 0.6 },
  bolt: { kind: 'projectile', mana: 15, base: { speed: 28, duration: 1.5, bodyRadius: 0.1 }, physics: { gravity: 0.1 }, burst: [kin(0.6), harm(0.4)], radius: 1 },
  fireball: { kind: 'projectile', mana: 40, base: { speed: 18, duration: 2, bodyRadius: 0.2 }, physics: { gravity: 0.3 }, burst: [heat(0.5), kin(0.3), harm(0.2)], radius: 3, trail: [heat()] },
  bomb: { kind: 'projectile', mana: 25, base: { speed: 8, duration: 3, bodyRadius: 0.25 }, burst: [harm(0.7), kin(0.3)], radius: 4 },
  orb: { kind: 'projectile', mana: 30, base: { speed: 6, duration: 4, bodyRadius: 0.4 }, physics: { gravity: 0 }, burst: [kin(0.5), ch(W('electricity'), 0.5)], radius: 2 },
  arrow: { kind: 'projectile', mana: 10, base: { speed: 30, duration: 2, bodyRadius: 0.05 }, burst: [kin(0.8), harm(0.2)], radius: 0.4 },
  bubble: { kind: 'projectile', mana: 6, base: { speed: 15, duration: 3, bodyRadius: 0.1 }, physics: { gravity: 0.2, bounces: 6, restitution: 0.85 }, burst: [kin()], burstWhen: 'contact', radius: 0.5 },
  lance: { kind: 'projectile', mana: 30, base: { speed: 60, duration: 1, bodyRadius: 0.05 }, physics: { gravity: 0, pierce: 3 }, burst: [harm(0.6), kin(0.4)], burstWhen: 'contact', radius: 0.5 },
  disc: { kind: 'projectile', mana: 12, base: { speed: 20, duration: 2.5, bodyRadius: 0.15 }, physics: { gravity: 0 }, burst: [harm(0.7), kin(0.3)], burstWhen: 'contact', radius: 0.5 },
  pollen: { kind: 'projectile', mana: 8, base: { speed: 6, duration: 5, bodyRadius: 0.05 }, physics: { gravity: 0, homing: 2 }, burst: [ch(W('poison'), 1)], radius: 0.5 },
  'black-hole': { kind: 'projectile', mana: 180, base: { speed: 3, duration: 4, bodyRadius: 0.5 }, physics: { gravity: 0 }, burst: [harm()], radius: 2, trail: [harm(0.6), ch(P('kinetic'), 0.4)] },
  'spark-trigger': { kind: 'projectile', mana: 10, base: { speed: 40, duration: 1.2, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin(0.7), harm(0.3)], radius: 0.6, trigger: 'contact' },
  'spark-double-trigger': { kind: 'projectile', mana: 15, base: { speed: 40, duration: 1.2, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin()], radius: 0.6, trigger: 'contact', payloadDraws: 2 },
  'spark-timer': { kind: 'projectile', mana: 10, base: { speed: 40, duration: 1.2, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin(0.7), harm(0.3)], radius: 0.6, trigger: 'timer' },
  'spark-expiry': { kind: 'projectile', mana: 10, base: { speed: 40, duration: 0.6, bodyRadius: 0.05 }, physics: { gravity: 0.05 }, burst: [kin(0.7), harm(0.3)], radius: 0.6, trigger: 'expire' },
  // modifiers
  bounce: { kind: 'modifier', mana: 0, apply: (s) => ((s.physics.bounces = (s.physics.bounces ?? 0) + 10), (s.physics.restitution = 0.9)) },
  'remove-bounce': { kind: 'modifier', mana: 0, apply: (s) => (s.physics.bounces = 0) },
  'explosive-bounce': { kind: 'modifier', mana: 25, apply: (s) => s.extra.push(emit({ when: 'contact', share: 0.3, radius: 2, channels: [harm(0.6), kin(0.4)] })) },
  pierce: { kind: 'modifier', mana: 75, apply: (s) => (s.physics.pierce = (s.physics.pierce ?? 0) + 5) },
  homing: { kind: 'modifier', mana: 70, apply: (s) => (s.physics.homing = 3) },
  boomerang: { kind: 'modifier', mana: 10, apply: (s) => (s.physics.recall = 5) },
  'speed-up': { kind: 'modifier', mana: 3, apply: (s) => (s.speed *= 1.75) },
  'heavy-shot': { kind: 'modifier', mana: 7, apply: (s) => ((s.speed *= 0.5), (s.damage *= 1.6)) },
  'light-shot': { kind: 'modifier', mana: 5, apply: (s) => ((s.speed *= 1.6), (s.damage *= 0.6)) },
  'increase-lifetime': { kind: 'modifier', mana: 40, apply: (s) => (s.duration *= 2) },
  'reduce-lifetime': { kind: 'modifier', mana: 10, apply: (s) => (s.duration *= 0.5) },
  accelerate: { kind: 'modifier', mana: 20, apply: (s) => (s.physics.thrust = (s.physics.thrust ?? 0) + 1.5) },
  decelerate: { kind: 'modifier', mana: 10, apply: (s) => (s.physics.thrust = (s.physics.thrust ?? 0) - 1.5) },
  'anti-gravity': { kind: 'modifier', mana: 15, apply: (s) => (s.physics.gravity = -0.6) },
  gravity: { kind: 'modifier', mana: 15, apply: (s) => (s.physics.gravity = 2) },
  'fire-trail': { kind: 'modifier', mana: 10, apply: (s) => s.extra.push(emit({ when: 'start', share: 0.1, duration: 1, radius: 0.5, channels: [heat()] })) },
  'water-trail': { kind: 'modifier', mana: 10, apply: (s) => s.extra.push(emit({ when: 'start', share: 0.1, duration: 1, radius: 0.5, channels: [ch(P('liquid'), 1)] })) },
  'poison-trail': { kind: 'modifier', mana: 10, apply: (s) => s.extra.push(emit({ when: 'start', share: 0.1, duration: 1, radius: 0.5, channels: [ch(W('poison'), 1)] })) },
  explosive: { kind: 'modifier', mana: 30, apply: (s) => s.extra.push(emit({ when: 'end', share: 0.3, radius: 3, falloff: 1.5, dir: [1, 0, 0], channels: [harm(0.6), kin(0.4)] })) },
  knockback: { kind: 'modifier', mana: 5, apply: (s) => s.extra.push(emit({ when: 'contact', share: 0.15, radius: 1.5, dir: [1, 0, 0], channels: [kin()] })) },
  // Crit on wet: at each contact, sense liquid on the struck body itself; if it is wet, strike again harder.
  'crit-on-wet': {
    kind: 'modifier', mana: 10,
    apply: (s) => s.extra.push(react({ when: 'contact', share: 0.3, trigger: 'sense', sensor: P('liquid'), threshold: 0.5, duration: 0, children: [emit({ radius: 1.25, channels: [harm()] })] })),
  },
  drag: { kind: 'modifier', mana: 5, apply: (s) => s.modifiers.push(ch(P('drag'), 0.05, 0.6)) },
  wave: { kind: 'modifier', mana: 0, apply: (s) => s.modifiers.push(ch(W('wave'), 0.05, 0.5)) },
  orbit: { kind: 'modifier', mana: 0, apply: (s) => s.modifiers.push(ch(W('orbit'), 0.05, 0.5)) },
  // static projectiles and materials (no flight)
  explosion: { kind: 'static', mana: 80, node: emit({ radius: 4, falloff: 1.5, dir: [1, 0, 0], channels: [harm(0.5), kin(0.3), heat(0.2)] }) },
  'circle-of-fire': { kind: 'static', mana: 20, node: emit({ duration: 6, radius: 3, falloff: 0, channels: [heat()] }) },
  'expanding-sphere': { kind: 'static', mana: 70, node: emit({ duration: 3, radius: 0.5, growth: 8, channels: [kin(0.5), harm(0.5)] }) },
  'low-gravity-field': { kind: 'static', mana: 30, node: { role: 'modify', share: 1, onset: 0, when: 'start', duration: 6, radius: 4, coneCos: -1, channels: [ch(P('gravity'), 1, -0.4)] } },
  water: { kind: 'static', mana: 10, node: emit({ duration: 1, radius: 1, channels: [ch(P('liquid'), 1)] }) },
  oil: { kind: 'static', mana: 10, node: emit({ duration: 1, radius: 1, channels: [ch(W('oil'), 1)] }) },
  acid: { kind: 'static', mana: 15, node: emit({ duration: 1, radius: 1, channels: [ch(W('acid'), 1)] }) },
  'healing-circle': { kind: 'static', mana: 30, node: emit({ duration: 5, radius: 3, falloff: 0, channels: [ch(W('healing'), 1)] }) },
  'summon-creature': { kind: 'static', mana: 60, node: emit({ radius: 1, channels: [ch(P('creature'), 1)] }) },
  // multicasts and formations
  double: { kind: 'multicast', mana: 0, draws: 2 },
  triple: { kind: 'multicast', mana: 2, draws: 3 },
  quadruple: { kind: 'multicast', mana: 5, draws: 4 },
  'scatter-triple': { kind: 'multicast', mana: 1, draws: 3, yaws: [-0.35, 0, 0.35] },
  'behind-your-back': { kind: 'multicast', mana: 0, draws: 1, yaws: [0, Math.PI] },
  pentagon: { kind: 'multicast', mana: 5, draws: 1, spread: Math.PI, yaws: [0, 0, 0, 0, 0] },
  'divide-2': { kind: 'divide', mana: 35, copies: 2 },
  'divide-3': { kind: 'divide', mana: 50, copies: 3 },
  'divide-4': { kind: 'divide', mana: 70, copies: 4 },
  'divide-10': { kind: 'divide', mana: 200, copies: 10 },
  'add-trigger': { kind: 'add-trigger', mana: 10, trigger: 'contact' },
  'add-timer': { kind: 'add-trigger', mana: 10, trigger: 'timer' },
  'add-expiry': { kind: 'add-trigger', mana: 10, trigger: 'expire' },
  // copy cards: resolved by the compiler (host level); OGMR only sees the result
  echo: { kind: 'copy', mana: 30, which: 'first' },
  mirror: { kind: 'copy', mana: 30, which: 'last' },
};

/** A compiled unit: one top-level node and the mana it represents. */
interface Unit {
  node: SpellNode;
  mana: number;
  /** Spells this unit's payloads need, already compiled, in order (relative indices). */
  payloads: Array<{ unit: Unit; relay: RelayNode }>;
}

export interface CompileResult {
  magic: Magic;
  /** Cards the compiler could not place: unknown cards, or children beyond a spell's 4 (a spell is bounded; the magic is not). */
  dropped: string[];
  /** Total mana of the cast, the budget hint. */
  mana: number;
}

/** Compile one cast of a wand (its first `spellsPerCast` draws) into an OGMR magic. */
let reg: ReturnType<typeof makeRegistry> | undefined;
const registry = (): ReturnType<typeof makeRegistry> => (reg ??= makeRegistry());

export function compileWand(cards: string[], spellsPerCast = 1): CompileResult {
  const deck = cards.filter((c) => CARDS[c]);
  const dropped = cards.filter((c) => !CARDS[c]);
  let pos = 0;
  const draw = (): string | null => (pos < deck.length ? deck[pos++]! : null);

  const freshShot = (): Shot => ({ speed: 1, duration: 1, damage: 1, physics: {}, modifiers: [], extra: [], addTrigger: null, mana: 0 });

  /** Draw one unit: modifiers accumulate until a projectile or static card resolves them. */
  const unit = (shot: Shot, depth = 0): Unit[] => {
    if (depth > 12) return [];
    const name = draw();
    if (!name) return [];
    let card = CARDS[name]!;
    if (card.kind === 'copy') {
      const target = card.which === 'first' ? deck[0] : deck[deck.length - 1];
      if (!target || CARDS[target]!.kind === 'copy') return [];
      shot.mana += card.mana;
      card = CARDS[target]!;
      return resolve(card, target, shot, depth);
    }
    return resolve(card, name, shot, depth);
  };

  const resolve = (card: Card, name: string, shot: Shot, depth: number): Unit[] => {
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
        for (let k = 0; k < draws; k++) out.push(...unit({ ...shot, physics: { ...shot.physics }, modifiers: [...shot.modifiers], extra: [...shot.extra] }, depth + 1));
        // Formations repeat what was drawn at fixed yaws; scatter casts aim each draw differently.
        if (card.yaws && card.draws === 1 && out[0]) {
          const first = out[0];
          const copies = yaws.map((yaw, k) => withYaw(first, card.spread ? (2 * Math.PI * k) / yaws.length : yaw));
          return copies.map((u) => ({ ...u, mana: (first.mana + card.mana) / copies.length }));
        }
        if (card.yaws) out.forEach((u, k) => (u.node = withYaw(u, yaws[k] ?? 0).node));
        out.forEach((u) => (u.mana += card.mana / Math.max(1, out.length)));
        return out;
      }
      case 'divide': {
        const out = unit(shot, depth + 1);
        for (const u of out) {
          if (u.node.role === 'carrier') u.node = { ...u.node, count: Math.min(64, u.node.count * card.copies), spread: Math.max(u.node.spread, 0.15) };
          u.mana += card.mana;
        }
        return out;
      }
      case 'static':
        return [{ node: structuredClone(card.node), mana: card.mana + shot.mana, payloads: [] }];
      case 'projectile':
        return [projectile(card, shot, depth)];
      case 'copy':
        return [];
    }
  };

  const projectile = (card: ProjectileCard, shot: Shot, depth: number): Unit => {
    const children: SpellNode[] = [];
    if (card.trail) children.push(emit({ when: 'start', share: 0.1, duration: (card.base.duration ?? 1) * shot.duration, radius: 0.6, channels: card.trail }));
    children.push(emit({ when: card.burstWhen ?? 'end', share: 0.5, radius: card.radius ?? 1, falloff: 1, dir: [1, 0, 0], channels: card.burst }));
    children.push(...shot.extra);
    const physics = { ...card.physics, ...shot.physics };
    const moves = { modifiers: [...physicsChannels(physics), ...shot.modifiers], perContact: 1 / (1 + (physics.bounces ?? 0) + (physics.pierce ?? 0)) };
    const node = carrier({
      ...card.base,
      ...moves,
      speed: Math.min(300, (card.base.speed ?? 10) * shot.speed),
      duration: Math.min(60, (card.base.duration ?? 1) * shot.duration),
      children: [],
    });
    const trigger = card.trigger ?? shot.addTrigger;
    const payloads: Unit['payloads'] = [];
    if (trigger) {
      const draws = card.payloadDraws ?? 1;
      const inner: Unit[] = [];
      for (let k = 0; k < draws; k++) inner.push(...unit(freshShot(), depth + 1));
      // A timer is a lifetime that ends early: the payload fires at contact or when the timer runs
      // out, and on a timeout a continuation carries the projectile on (when: expire).
      const when: When = trigger === 'contact' ? 'contact' : trigger === 'expire' ? 'expire' : 'end';
      if (trigger === 'timer') {
        const timer = Math.min(node.duration, 0.5);
        children.push(carrier({ ...card.base, ...moves, when: 'expire', share: 0.2, speed: node.speed, duration: Math.max(0.05, node.duration - timer), children: [emit({ when: 'end', radius: card.radius ?? 1, channels: card.burst })] }));
        node.duration = timer;
      }
      // One relay port feeds every payload spell of this trigger (the magic links it to each of them).
      if (inner.length) {
        const r = relay([], { when, share: 0, port: 0 });
        children.push(r);
        for (const u of inner) payloads.push({ unit: u, relay: r });
      }
    }
    if (children.length > 4) dropped.push(...children.slice(4).map(() => `child of ${card.burst.map((c) => c.concept).join('+')}`));
    node.children = children.slice(0, 4);
    return { node, mana: card.mana * shot.damage + shot.mana, payloads };
  };

  const roots: Unit[] = [];
  for (let k = 0; k < spellsPerCast; k++) roots.push(...unit(freshShot()));

  // Lay the units out as spells: roots first, then payloads breadth-first, so links point forward.
  // A magic has no limit on spells or links: every payload of every trigger gets its own spell.
  const order: Array<{ unit: Unit; entry: number }> = roots.map((u) => ({ unit: u, entry: u.mana }));
  for (let i = 0; i < order.length; i++) for (const p of order[i]!.unit.payloads) order.push({ unit: p.unit, entry: 0 });
  const kept = order;
  const index = new Map(kept.map((o, i) => [o.unit, i]));
  // Payload energy: the relay carries the payloads' share of the trigger's mana, split by their mana.
  const links: Link[] = [];
  kept.forEach((o, i) => {
    const relays = new Set(o.unit.payloads.map((p) => p.relay));
    for (const r of relays) {
      const ps = o.unit.payloads.filter((p) => p.relay === r);
      const sum = ps.reduce((a, p) => a + p.unit.mana, 0);
      for (const p of ps) links.push(link(i, r.port, index.get(p.unit)!, sum > 0 ? p.unit.mana / sum : 1 / ps.length));
      r.share = Math.min(0.9, sum / (o.unit.mana + sum));
    }
  });
  // Keep sibling shares within 1: scale the non-relay children down to make room for payloads.
  for (const o of kept) {
    const n = o.unit.node;
    if (n.role !== 'carrier') continue;
    const relayShare = n.children.filter((c) => c.role === 'relay').reduce((a, c) => a + c.share, 0);
    const rest = n.children.filter((c) => c.role !== 'relay');
    const restShare = rest.reduce((a, c) => a + c.share, 0);
    const room = Math.max(0, 1 - relayShare);
    if (restShare > room) for (const c of rest) c.share *= room / restShare;
  }
  const total = kept.filter((o) => o.entry > 0).reduce((a, o) => a + o.entry, 0) || 1;
  // A compiler emits strictly valid magic, so it pins the lexicons it compiled against.
  const m = pin(magic('demo.wand', kept.map((o) => spell(o.unit.node)), kept.map((o) => o.entry / total), links), registry());
  return { magic: m, dropped, mana: total };
}

/**
 * A shot's physics as carrier-modifier channels (at most a carrier's six, by projection), in a fixed
 * order. Defaults ask for nothing.
 */
function physicsChannels(p: Physics): Channel[] {
  const out: Channel[] = [];
  if (p.gravity !== undefined && p.gravity !== 1) out.push(motion.gravity(p.gravity));
  if (p.thrust) out.push(motion.thrust(p.thrust));
  if (p.bounces) out.push(motion.bounce(p.bounces));
  if (p.bounces && p.restitution !== undefined && p.restitution !== 1) out.push(motion.restitution(p.restitution));
  if (p.pierce) out.push(motion.pierce(p.pierce));
  if (p.homing) out.push(motion.homing(p.homing));
  if (p.recall) out.push(motion.recall(p.recall));
  return out;
}

function withYaw(u: Unit, yaw: number): Unit {
  const node = structuredClone(u.node);
  if (node.role === 'carrier') node.yaw = wrapAngle(node.yaw + yaw);
  return { ...u, node };
}

const wrapAngle = (a: number): number => Math.atan2(Math.sin(a), Math.cos(a));
