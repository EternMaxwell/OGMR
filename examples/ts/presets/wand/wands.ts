/**
 * Curated 30-Wand Noita Deck Library (`examples/ts/presets/wand/wands.ts`).
 *
 * Every wand compiles cleanly through `compileWand(...)` into canonical
 * `ogmr-graph/1.0.0` JSON over `ogmr.alchemy.v1`, showcasing triggers, timers,
 * oil+fire catalysis, wet+lightning synergies, teleport/swap combos, black-hole
 * excavation, boomerang orbiters, shield fortresses, Greek-letter echo barrages,
 * and alchemical transmutation.
 */
import { ALCHEMY_LEXICON_ID } from "../lexicon.ts";
import type { PresetEntry } from "../types.ts";
import { compileWand } from "./compiler.ts";

export interface ExampleWand {
  readonly id: string;
  readonly title: string;
  /** Scene aim preset so the wand showcases clearly (`ahead`, `off-target`, `floor`, `open`). */
  readonly aim: string;
  /** Recommended cast budget (150..300) tuned to the wand's LIF & multicast structure. */
  readonly budget: number;
  readonly cards: string[];
  readonly spellsPerCast?: number;
  readonly noita: string[];
  readonly shows: string;
}

/** Alias exported alongside `ExampleWand` for consumer ergonomics. */
export type WandSpec = ExampleWand;

export const WANDS: readonly ExampleWand[] = [
  {
    id: "spark-bolt",
    title: "Spark Bolt",
    aim: "ahead",
    budget: 150,
    cards: ["spark-bolt"],
    noita: ["Spark Bolt"],
    shows: "pulsed LIF(110, leak=6) arcane bolt discharging focused damage and kinetic impact",
  },
  {
    id: "trigger-fireball",
    title: "Trigger Fireball",
    aim: "ahead",
    budget: 180,
    cards: ["spark-bolt-trigger", "fireball"],
    noita: ["Spark Bolt With Trigger", "Fireball"],
    shows: "fast LIF-pulsed bolt relays a flying fireball warhead directly from its MATCH impact exit",
  },
  {
    id: "double-trigger-alchemy",
    title: "Double Trigger Alchemy",
    aim: "ahead",
    budget: 220,
    cards: ["spark-double-trigger", "acid-ball", "gunpowder-shell"],
    noita: ["Spark Bolt With Double Trigger", "Acid Ball", "Gunpowder Shell"],
    shows: "two alchemical payloads unleashed on MATCH impact with exact dyadic shares",
  },
  {
    id: "timer-ice-burst",
    title: "Timer Cryo Volley",
    aim: "ahead",
    budget: 200,
    cards: ["spark-bolt-timer", "triple-spell", "ice-shard", "ice-shard", "ice-shard"],
    noita: ["Spark Bolt With Timer", "Triple Spell", "Ice Shard"],
    shows: "spark bolt drives a hold(0.35s) impact fuse and REST expiry trigger launching a 3-way ice-shard burst",
  },
  {
    id: "add-trigger-divide",
    title: "Add Trigger Divide-3",
    aim: "ahead",
    budget: 200,
    cards: ["add-trigger", "magic-bolt", "divide-by-3", "spark-bolt"],
    noita: ["Add Trigger", "Magic Bolt", "Divide By 3", "Spark Bolt"],
    shows: "LIF-pulsed magic bolt with modifier-added MATCH trigger driving a 3-echo split_echo spark volley",
  },
  {
    id: "oil-fire-catalysis",
    title: "Oil & Fire Catalysis",
    aim: "ahead",
    budget: 200,
    cards: ["oil-trail", "catalyze-spark", "fireball"],
    noita: ["Oil Trail", "Fireball", "Catalyze"],
    shows: "pulsed fireball trailing a <=0.25 FLOW oil slick into thermal detonation and catalyzed ignition",
  },
  {
    id: "inferno-slick-trap",
    title: "Inferno Slick Trap",
    aim: "ahead",
    budget: 220,
    cards: ["spark-bolt-trigger", "double-spell", "circle-of-oil", "wall-of-fire"],
    noita: ["Spark Bolt With Trigger", "Double Spell", "Circle of Oil", "Wall of Fire"],
    shows: "impact trigger douses the target zone in oil and raises an igniting wall of fire",
  },
  {
    id: "alchemist-mortar",
    title: "Alchemist Mortar",
    aim: "ahead",
    budget: 200,
    cards: ["gravity-arc", "imbue-oil", "catalyze-spark", "gunpowder-shell"],
    noita: ["Gravity", "Oil", "Gunpowder"],
    shows: "pulsed high-arc mortar shell coating targets in oil and catalyzing gunpowder detonation",
  },
  {
    id: "wet-lightning-lance",
    title: "Wet Lightning Lance",
    aim: "ahead",
    budget: 200,
    cards: ["water-trail", "lightning-bolt"],
    noita: ["Water Trail", "Lightning Bolt"],
    shows: "pulsed piercing lightning lance trailing a <=0.25 FLOW water mist to prime high-voltage shock",
  },
  {
    id: "wet-sensor-storm",
    title: "Wet Sensor Storm",
    aim: "ahead",
    budget: 220,
    cards: ["wet-trigger", "chain-bolt"],
    noita: ["Critical On Wet", "Chain Bolt"],
    shows: "downrange raycast(10) sense_substance(water, timeout=2.5s) --MATCH--> gated 5-hop high-voltage shock chain (silent when dry, triggers on wet targets)",
  },
  {
    id: "wet-cryo-shatter",
    title: "Wet Cryo Shatter",
    aim: "ahead",
    budget: 180,
    cards: ["wet-trigger", "ice-shard"],
    noita: ["Critical On Wet", "Ice Shard"],
    shows: "water-gated sense_substance(water) --MATCH--> pulsed cryo ice-shard shatter",
  },
  {
    id: "deluge-arc-trigger",
    title: "Deluge Arc Trigger",
    aim: "ahead",
    budget: 240,
    cards: ["spark-bolt-trigger", "double-spell", "sea-of-water", "lightning-bolt"],
    noita: ["Spark Bolt With Trigger", "Sea of Water", "Lightning Bolt"],
    shows: "trigger floods the impact zone with water while simultaneously discharging lightning",
  },
  {
    id: "teleport-blink",
    title: "Teleport Blink",
    aim: "ahead",
    budget: 150,
    cards: ["speed-up", "teleport-bolt"],
    noita: ["Speed Up", "Teleport Bolt"],
    shows: "accelerated single-shot translocation bolt teleporting caster with an arrival ward on MATCH or REST",
  },
  {
    id: "swapper-ambush",
    title: "Swapper Ambush",
    aim: "ahead",
    budget: 200,
    cards: ["add-trigger", "swapper-bolt", "repulsion-field"],
    noita: ["Add Trigger", "Swapper", "Repulsion Field"],
    shows: "single-shot swapper bolt exchanging caster with target while triggering an outward kinetic push field",
  },
  {
    id: "caster-sanctuary",
    title: "Caster Sanctuary",
    aim: "ahead",
    budget: 200,
    cards: ["return-caster", "double-spell", "circle-of-vigour", "circle-of-shielding"],
    noita: ["Bind Caster", "Circle of Vigour", "Circle of Shielding"],
    shows: "bind_caster anchors simultaneous cohesion healing and protective barrier around the caster",
  },
  {
    id: "black-hole-auger",
    title: "Black Hole Auger",
    aim: "ahead",
    budget: 260,
    cards: ["speed-up", "black-hole"],
    noita: ["Speed Up", "Black Hole"],
    shows: "pulsed slow-moving piercing gravity singularity combining FLOW attract/excavate aura and REST collapse",
  },
  {
    id: "luminous-beam-cutter",
    title: "Luminous Beam Cutter",
    aim: "ahead",
    budget: 160,
    cards: ["luminous-drill"],
    noita: ["Luminous Drill"],
    shows: "short-range pure FlowKind.CONTINUOUS cutting laser (6.2m) with zero LIF gate carving dense terrain",
  },
  {
    id: "plasma-twin-drill",
    title: "Twin Plasma Cutter",
    aim: "ahead",
    budget: 220,
    cards: ["double-spell", "plasma-beam", "plasma-cutter"],
    noita: ["Double Spell", "Plasma Beam", "Plasma Cutter"],
    shows: "parallel short-range continuous thermal plasma lance (9m) and heavy excavation torch (6.2m)",
  },
  {
    id: "boomerang-orbiter",
    title: "Boomerang Orbiter",
    aim: "ahead",
    budget: 180,
    cards: ["orbit-arc", "fire-trail", "boomerang-disc"],
    noita: ["Orbit Larpa", "Fire Trail", "Boomerang Disc"],
    shows: "pulsed returning sawblade with <=0.25 FLOW orbit/fire trail, MATCH strikes, and REST catch resonance",
  },
  {
    id: "homing-orbit-sphere",
    title: "Homing Orbit Sphere",
    aim: "off-target",
    budget: 200,
    cards: ["homing", "piercing", "orbit-arc", "energy-sphere"],
    noita: ["Homing", "Piercing Shot", "Orbit Larpa", "Energy Sphere"],
    shows: "LIF-pulsed steered piercing plasma orb curving from off-target aim with an orbiting radiant ring",
  },
  {
    id: "bouncing-arc-ricochet",
    title: "Bouncing Arc Ricochet",
    aim: "ahead",
    budget: 180,
    cards: ["bouncing", "electric-arc", "bouncing-burst"],
    noita: ["Bounce", "Electric Arc", "Bouncing Burst"],
    shows: "LIF-pulsed high-ricochet projectile banking off surfaces and forking a 3-hop electric chain on contact",
  },
  {
    id: "fortress-shield-bastion",
    title: "Fortress Shield Bastion",
    aim: "ahead",
    budget: 300,
    cards: ["triple-spell", "energy-shield", "square-barrier", "wall-of-stone"],
    noita: ["Triple Spell", "Energy Shield", "Square Barrier", "Wall of Stone"],
    shows: "cone shield, 4-gon stone barrier, and forward scatter(1,0,3) stone rampart tempered via hold(0.08s) -> alloy",
  },
  {
    id: "recoil-cloak-warden",
    title: "Cloak & Recoil Warden",
    aim: "ahead",
    budget: 240,
    cards: ["return-caster", "triple-spell", "cloak-field", "circle-of-shielding", "repulsion-field"],
    noita: ["Cloak", "Circle of Shielding", "Repulsion Field"],
    shows: "caster-bound stealth cloak paired with barrier defense and outward kinetic repulsion",
  },
  {
    id: "alpha-firebolt-echo",
    title: "Alpha Firebolt Echo",
    aim: "ahead",
    budget: 200,
    cards: ["alpha-echo", "firebolt"],
    noita: ["Alpha", "Firebolt"],
    shows: "Greek Alpha duplicates the first spell via high-retention split_echo(2, 0.85) into single-shot firebolts",
  },
  {
    id: "gamma-lightning-salvo",
    title: "Gamma Lightning Salvo",
    aim: "ahead",
    budget: 220,
    cards: ["gamma-repeat", "lightning-bolt"],
    noita: ["Gamma", "Lightning Bolt"],
    shows: "Greek Gamma fires 3 timed pulsed lightning bolts through pulse_repeat(3, 0.22s)",
  },
  {
    id: "tau-elemental-twins",
    title: "Tau Elemental Twins",
    aim: "ahead",
    budget: 240,
    cards: ["tau-twin", "fireball", "frost-nova-wave"],
    noita: ["Tau", "Fireball", "Frost Nova"],
    shows: "Greek Tau casts parallel LIF-pulsed fireball and expanding cryogenic wavefront together",
  },
  {
    id: "omega-scatter-barrage",
    title: "Omega Scatter Barrage",
    aim: "ahead",
    budget: 280,
    cards: ["omega-burst", "magic-arrow"],
    noita: ["Omega", "Magic Arrow"],
    shows: "Greek Omega chains pulse_repeat(4) into scatter(4) for a 16-arrow timed ballistic storm",
  },
  {
    id: "pentagon-fire-ring",
    title: "Pentagon Fire Ring",
    aim: "ahead",
    budget: 250,
    cards: ["pentagon-formation", "fire-trail", "bouncing-burst"],
    noita: ["Formation - Pentagon", "Fire Trail", "Bouncing Burst"],
    shows: "area_polygon(sides=5) + scatter(5, 2*pi) radiating 5 LIF-pulsed bouncing fire bolts",
  },
  {
    id: "alchemist-transmuter",
    title: "Alchemist Transmuter",
    aim: "ahead",
    budget: 220,
    cards: ["double-spell", "transmute-oil", "raycast-sight", "circle-of-acid"],
    noita: ["Double Spell", "Touch of Oil", "Raycast", "Circle of Acid"],
    shows: "raycast oil transmutation and raycast-aimed circle of acid converging on the same downrange target zone",
  },
  {
    id: "gravity-vortex-snare",
    title: "Raycast Vortex Snare",
    aim: "ahead",
    budget: 260,
    cards: ["raycast-sight", "triple-spell", "gravity-well", "vortex-cyclone", "anchor-trap"],
    noita: ["Raycast", "Gravity Well", "Vortex", "Anchor Trap"],
    shows: "instant raycast aim deploys inward pull, annular cyclone swirl, and hexagonal anchor lock",
  },
];

/** All 30 curated named wands wrapped as executable OGMR v1.0.0 `PresetEntry` records. */
export const WAND_PRESETS: readonly PresetEntry[] = WANDS.map((w): PresetEntry => ({
  id: `wand:${w.id}`,
  kind: "wand",
  title: w.title,
  what: w.shows,
  domain: "spatial",
  group: "wand",
  lexicon: ALCHEMY_LEXICON_ID,
  cards: w.cards,
  noita: w.noita,
  budget: w.budget,
  preset: w.aim,
  graph: () =>
    compileWand(w.cards, {
      id: `wand:${w.id}`,
      title: w.title,
      lexicon: ALCHEMY_LEXICON_ID,
      spellsPerCast: w.spellsPerCast,
    }).graph,
}));
