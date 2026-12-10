/**
 * Reusable, design-decoupled Scenario & Verification Framework (`harness/types.ts`).
 *
 * Any domain (2D spatial, 3D physics, 0D social graph, 0D occult causality web, etc.) implements
 * `DomainScenario<L, W, Snap>`. Tests, benchmarks, exploratory fuzzers and the interactive viewer
 * all operate against this contract without hardcoding world internals.
 */
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Cast, Magic } from '../src/format/types.ts';
import type { ConformanceProbe } from '../src/performer/conformance.ts';
import type { Adapter } from '../src/performer/port.ts';

export type DomainKind = 'spatial-2d' | 'spatial-3d' | 'graph-0d';

export interface CastPreset {
  id: string;
  label: string;
  description?: string;
}

export interface InteractiveActionSpec {
  id: string;
  label: string;
  description?: string;
}

export interface DomainScenario<L = unknown, W = unknown, Snap = unknown> {
  readonly id: string;
  readonly name: string;
  readonly domain: DomainKind;
  /** Primary lexicon family grounded by this world (other families run via bridges). */
  readonly lexicon: string;
  readonly description: string;
  readonly world: W;
  readonly adapter: Adapter<L>;
  readonly probe: ConformanceProbe<L>;
  step(dt: number): void;
  /** Build a Cast for this world (with optional named preset and interactive overrides such as aim/actor). */
  cast(budget: number, preset?: string, override?: Record<string, unknown>): Cast<L>;
  presets(): readonly CastPreset[];
  actions?(): readonly InteractiveActionSpec[];
  /** Apply an interactive world edit (spawn entity, move target, toggle ward/silence, etc.). */
  act?(action: string, payload?: Record<string, unknown>): void;
  /** Serializable world snapshot for `viz/` replay and inspection. */
  snapshot(): Snap;
  /** Scalar domain metrics for before/after verification and exploratory novelty scoring. */
  metrics(): Record<string, number>;
  dispose?(): void;
}

export interface ScenarioFactory<L = unknown, W = unknown, Snap = unknown> {
  readonly id: string;
  readonly name: string;
  readonly domain: DomainKind;
  readonly lexicon: string;
  readonly description: string;
  create(opts?: { stage?: boolean; seed?: number }): DomainScenario<L, W, Snap>;
}

export interface SpellVariant {
  readonly id: string;
  readonly name: string;
  readonly group: string;
  readonly lexicon: string;
  readonly description: string;
  readonly tags: readonly string[];
  readonly defaultBudget?: number;
  readonly defaultPreset?: string;
  /** Preferred domain kinds (empty/omitted = runs everywhere). */
  readonly domains?: readonly DomainKind[];
  build(reg: LexiconRegistry): Magic;
}
