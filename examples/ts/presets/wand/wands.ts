/**
 * All 28 named Noita deck-wand examples (`examples/ts/presets/wand/wands.ts`), migrated
 * cleanly onto OGMR v1.0.0 (`compileWand` -> `ogmr-graph/1.0.0`).
 */
import type { PresetEntry } from "../types.ts";
import { compileWand } from "./compiler.ts";

export interface ExampleWand {
  id: string;
  /** Scene aim preset so the mechanic showcases clearly (default: straight at targets). */
  aim?: string;
  cards: string[];
  spellsPerCast?: number;
  noita: string[];
  shows: string;
}

export const WANDS: readonly ExampleWand[] = [
  {
    id: "spark",
    cards: ["spark"],
    noita: ["Spark Bolt"],
    shows: "one projectile card compiles to one carrier with a REST end burst",
  },
  {
    id: "trigger",
    cards: ["spark-trigger", "bomb"],
    noita: ["Spark Bolt With Trigger", "Bomb"],
    shows: "impact trigger relays payload via proj --REST--> contact(IMPACT) --MATCH--> payload",
  },
  {
    id: "double-trigger",
    cards: ["spark-double-trigger", "spark", "bolt"],
    noita: ["Spark Bolt With Double Trigger"],
    shows: "two payload patterns fed by exact dyadic contact(IMPACT) --MATCH--> relays",
  },
  {
    id: "timer",
    cards: ["spark-timer", "triple", "spark", "spark", "spark"],
    noita: ["Spark Bolt With Timer", "Triple Spell"],
    shows: "timer payload on REST expiry plus a continuation carrier flying onward",
  },
  {
    id: "expiry",
    aim: "open",
    cards: ["spark-expiry", "explosion"],
    noita: ["Add Expiration Trigger", "Explosion"],
    shows: "expiry-only payload via proj --REST--> contact(EXPIRE) --MATCH--> explosion",
  },
  {
    id: "add-trigger",
    cards: ["add-trigger", "fireball", "divide-3", "spark"],
    noita: ["Add Trigger", "Fireball", "Divide By 3"],
    shows: "a trigger added by a modifier card feeding a 3x subgraph-reused divided payload",
  },
  {
    id: "multicast",
    cards: ["double", "spark", "bolt"],
    noita: ["Double Spell"],
    shows: "a multicast splits root mana into sibling subgraph instances cast together",
  },
  {
    id: "divide",
    cards: ["divide-4", "bolt"],
    noita: ["Divide By 4"],
    shows: "four instances sharing ONE compiled subgraph with exact 1/4 dyadic fan-out",
  },
  {
    id: "scatter",
    cards: ["scatter-triple", "arrow", "arrow", "arrow"],
    noita: ["Triple Scatter Spell", "Arrow"],
    shows: "fixed deterministic spread angles across three parallel arrow instances",
  },
  {
    id: "formation",
    cards: ["behind-your-back", "fireball"],
    noita: ["Formation - Behind Your Back"],
    shows: "a formation replicates a spell at fixed opposing yaws (0 and pi)",
  },
  {
    id: "pentagon",
    cards: ["pentagon", "spark"],
    noita: ["Formation - Pentagon"],
    shows: "five symmetric copies fanned around the caster with exact 1/5 dyadic shares",
  },
  {
    id: "bounce",
    aim: "floor",
    cards: ["bounce", "explosive-bounce", "bolt"],
    noita: ["Bounce", "Explosive Bounce"],
    shows: "bounces repeatedly off terrain via proj --FLOW--> contact(BOUNCE) --MATCH--> blast",
  },
  {
    id: "bouncy",
    aim: "floor",
    cards: ["bubble"],
    noita: ["Bubble Spark", "Bouncing Burst"],
    shows: "a natively bouncy projectile triggering contact(BOUNCE) --MATCH--> impacts",
  },
  {
    id: "pierce",
    cards: ["lance"],
    noita: ["Holy Lance", "Piercing Shot"],
    shows: "passes through targets via REST piercing self-loop + FLOW contact(PIERCE) --MATCH--> hit",
  },
  {
    id: "homing",
    aim: "off-target",
    cards: ["homing", "spark"],
    noita: ["Homing", "Auto-Aim"],
    shows: "steers toward the nearest creature located by the world adapter",
  },
  {
    id: "boomerang",
    cards: ["boomerang", "disc"],
    noita: ["Boomerang", "Disc Projectile"],
    shows: "curves back toward the caster using PATH_MODE.BOOMERANG",
  },
  {
    id: "pollen",
    aim: "off-target",
    cards: ["pollen"],
    noita: ["Pollen"],
    shows: "a slow homing poison projectile",
  },
  {
    id: "accelerate",
    cards: ["accelerate", "anti-gravity", "arrow"],
    noita: ["Accelerating Shot", "Anti-Gravity"],
    shows: "speed boost combined with inverted negative gravity in flight",
  },
  {
    id: "trail",
    cards: ["fire-trail", "speed-up", "bubble"],
    noita: ["Fire Trail", "Speed Up"],
    shows: "a continuous FLOW trail attached in the carrier moving frame",
  },
  {
    id: "crit-on-wet",
    cards: ["crit-on-wet", "bolt"],
    noita: ["Critical On Wet (Water) Enemies"],
    shows: "contact(IMPACT) --MATCH--> sensor(WET) branch sensing whether the struck target is wet",
  },
  {
    id: "carrier-modifiers",
    cards: ["drag", "wave", "orb"],
    noita: ["Slithering Path", "Decelerating Shot"],
    shows: "carrier trajectory modifiers realized through bounded projectile params",
  },
  {
    id: "echo",
    cards: ["bolt", "echo"],
    spellsPerCast: 2,
    noita: ["Alpha"],
    shows: "Greek Alpha copy resolved by the compiler into two instances sharing one subgraph",
  },
  {
    id: "black-hole",
    cards: ["black-hole"],
    noita: ["Black Hole"],
    shows: "a slow piercing carrier whose continuous FLOW trail carves terrain ahead",
  },
  {
    id: "expanding",
    cards: ["expanding-sphere"],
    noita: ["Expanding Sphere", "Giga Black Hole"],
    shows: "a growing emission area driven by emit.growth",
  },
  {
    id: "field",
    cards: ["low-gravity-field"],
    noita: ["Circle of Buoyancy"],
    shows: "a reversible static modulate(GRAVITY) zone",
  },
  {
    id: "materials",
    cards: ["triple", "water", "oil", "acid"],
    noita: ["Water", "Oil", "Acid"],
    shows: "multi-measure material deliveries across liquid, oil, and acid",
  },
  {
    id: "healing",
    cards: ["healing-circle"],
    noita: ["Circle of Vigour"],
    shows: "a sustained healing aura that degrades to structural repair via APSP",
  },
  {
    id: "summon",
    cards: ["summon-creature"],
    noita: ["Summon Egg", "Summon Rock Spirit"],
    shows: "summoning delivers the creature measure through a clean single-node emission",
  },
];

/** All 28 named wand examples wrapped as executable OGMR v1.0.0 `PresetEntry` records. */
export const WAND_PRESETS: readonly PresetEntry[] = WANDS.map((w): PresetEntry => ({
  id: `wand:${w.id}`,
  kind: "wand",
  title: w.id,
  what: w.shows,
  domain: "spatial",
  group: "wand",
  cards: w.cards,
  noita: w.noita,
  ...(w.aim ? { preset: w.aim } : {}),
  graph: () => compileWand(w.cards, w.spellsPerCast).graph,
}));
