/**
 * Unified OGMR v1.0.0 Studio Preset Catalogue & World Registry (`viz/catalogue.ts`).
 *
 * Wraps the complete multi-lexicon preset library (`ALL_PRESETS`, `PRESET_BY_ID`,
 * `PRESET_COUNTS`, `SOCIAL_PRESETS`, `OCCULT_PRESETS`), the Noita deck-wand compiler
 * (`CARDS`, `CARD_GROUPS`, `CARD_NAMES`, `compileWand`), and the 8-world scene registry
 * (`WORLD_META`, `WORLD_NAMES`, `createScene`), precomputing recursive
 * `{ subgraphs, instances, nodes }` statistics and true lexicon identity per preset
 * for `GET /api/catalogue`.
 */
import {
  ALL_PRESETS,
  buildLexiconRegistry,
  CARD_GROUPS,
  CARD_NAMES,
  CARDS,
  compileWand,
  DEFAULT_SPATIAL_LEXICON_ID,
  OCCULT_PRESETS,
  PRESET_BY_ID,
  PRESET_COUNTS,
  SOCIAL_PRESETS,
  type Card,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
  type CompileWandResult,
  type LexiconId,
  type PresetEntry,
  type V1GraphDoc,
} from '../presets/index.ts';
import type {
  NoitaType,
  PresetDomain,
  PresetGroup,
  PresetKind,
  V1SubgraphDoc,
} from '../presets/types.ts';
import {
  createScene,
  WORLD_META,
  WORLD_NAMES,
  worldMeta,
  type CastPreset,
  type DomainKind,
  type InteractiveActionSpec,
  type Scene,
  type SceneOptions,
  type WorldMeta,
  type WorldName,
} from '../worlds/scenes.ts';

export {
  ALL_PRESETS,
  buildLexiconRegistry,
  CARD_GROUPS,
  CARD_NAMES,
  CARDS,
  compileWand,
  createScene,
  DEFAULT_SPATIAL_LEXICON_ID,
  OCCULT_PRESETS,
  PRESET_BY_ID,
  PRESET_COUNTS,
  SOCIAL_PRESETS,
  WORLD_META,
  WORLD_NAMES,
  worldMeta,
  type Card,
  type CastPreset,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
  type CompileWandResult,
  type DomainKind,
  type InteractiveActionSpec,
  type LexiconId,
  type PresetEntry,
  type Scene,
  type SceneOptions,
  type V1GraphDoc,
  type WorldMeta,
  type WorldName,
};

export interface PresetGraphStats {
  readonly subgraphs: number;
  readonly instances: number;
  readonly nodes: number;
}

export interface CatalogueMetadataEntry {
  readonly id: string;
  readonly kind: PresetKind;
  readonly title: string;
  readonly what: string;
  readonly domain: PresetDomain;
  readonly group: PresetGroup;
  readonly lexicon: string;
  readonly stats: PresetGraphStats;
  readonly noitaType?: NoitaType;
  readonly technique?: string;
  readonly featured?: boolean;
  readonly noita?: readonly string[];
  readonly cards?: readonly string[];
  readonly preset?: string;
  readonly budget?: number;
}

export interface CatalogueEntry extends CatalogueMetadataEntry {
  readonly graph: () => V1GraphDoc;
}

export interface CustomWandCatalogueEntry extends CatalogueEntry {
  readonly dropped: readonly string[];
  readonly mana: number;
  readonly summary: string;
}

const MAX_SUBGRAPH_DEPTH = 64;

interface LexicalScopeFrame {
  readonly path: string;
  readonly subgraphs: Readonly<Record<string, V1SubgraphDoc>>;
}

function countUniqueSubgraphs(
  scope: V1SubgraphDoc,
  seen: Set<V1SubgraphDoc>,
  depth: number,
): number {
  if (!scope || seen.has(scope) || depth > MAX_SUBGRAPH_DEPTH) return 0;
  seen.add(scope);
  let total = 0;
  for (const child of Object.values(scope.subgraphs ?? {})) {
    if (!child || typeof child !== 'object') continue;
    total += 1 + countUniqueSubgraphs(child, seen, depth + 1);
  }
  return total;
}

function countFlattenedScope(
  scope: V1SubgraphDoc,
  scopePath: string,
  enclosingScopes: readonly LexicalScopeFrame[],
  visiting: Set<string>,
  depth: number,
): { instances: number; nodes: number } {
  if (!scope || depth > MAX_SUBGRAPH_DEPTH) {
    return { instances: 0, nodes: 0 };
  }
  const curScopes: readonly LexicalScopeFrame[] = [
    { path: scopePath, subgraphs: scope.subgraphs ?? {} },
    ...enclosingScopes,
  ];
  let nodes = scope.nodes?.length ?? 0;
  let instances = scope.instances?.length ?? 0;

  for (const inst of scope.instances ?? []) {
    if (!inst || typeof inst.graph !== 'string' || !inst.graph) continue;
    let foundIdx = -1;
    let targetSub: V1SubgraphDoc | undefined;
    for (let i = 0; i < curScopes.length; i++) {
      const subs = curScopes[i]!.subgraphs;
      if (Object.prototype.hasOwnProperty.call(subs, inst.graph)) {
        foundIdx = i;
        targetSub = subs[inst.graph];
        break;
      }
    }
    if (foundIdx < 0 || !targetSub) continue;
    const ownerPath = curScopes[foundIdx]!.path;
    const visitKey = `${ownerPath}\0${inst.graph}`;
    if (visiting.has(visitKey)) continue;
    visiting.add(visitKey);
    const childPath = ownerPath ? `${ownerPath}/${inst.graph}` : inst.graph;
    const childCounts = countFlattenedScope(
      targetSub,
      childPath,
      curScopes.slice(foundIdx),
      visiting,
      depth + 1,
    );
    visiting.delete(visitKey);
    nodes += childCounts.nodes;
    instances += childCounts.instances;
  }

  return { instances, nodes };
}

/**
 * Recursively computes unique subgraph definitions, total instantiated child
 * instances, and total flattened nodes across direct `nodes` and lexically
 * scoped nested `subgraphs`/`instances` for any `ogmr-graph/1.0.0` document.
 */
export function computeGraphStats(doc: V1GraphDoc): PresetGraphStats {
  const subgraphs = countUniqueSubgraphs(doc, new Set(), 0);
  const { instances, nodes } = countFlattenedScope(doc, '', [], new Set(), 0);
  return { subgraphs, instances, nodes };
}

function buildCatalogueEntries(): readonly CatalogueEntry[] {
  return ALL_PRESETS.map((entry): CatalogueEntry => {
    const cachedDoc = entry.graph();
    const stats = computeGraphStats(cachedDoc);
    const lexicon = cachedDoc.lexicon || entry.lexicon || DEFAULT_SPATIAL_LEXICON_ID;
    return {
      id: entry.id,
      kind: entry.kind,
      title: entry.title,
      what: entry.what,
      domain: entry.domain,
      group: entry.group,
      lexicon,
      stats,
      ...(entry.noitaType !== undefined ? { noitaType: entry.noitaType } : {}),
      ...(entry.technique !== undefined ? { technique: entry.technique } : {}),
      ...(entry.featured ? { featured: true } : {}),
      ...(entry.noita !== undefined ? { noita: entry.noita } : {}),
      ...(entry.cards !== undefined ? { cards: entry.cards } : {}),
      ...(entry.preset !== undefined ? { preset: entry.preset } : {}),
      ...(entry.budget !== undefined ? { budget: entry.budget } : {}),
      graph: () => structuredClone(cachedDoc),
    };
  });
}

export const CATALOGUE_ENTRIES: readonly CatalogueEntry[] = buildCatalogueEntries();

export const CATALOGUE_BY_ID: ReadonlyMap<string, CatalogueEntry> = new Map(
  CATALOGUE_ENTRIES.map((entry) => [entry.id, entry] as const),
);

/** Compact JSON-ready preset metadata array without the `graph` factory function. */
export const CATALOGUE_METADATA: readonly CatalogueMetadataEntry[] = CATALOGUE_ENTRIES.map(
  ({ graph: _graph, ...meta }) => meta,
);

/**
 * Compiles a custom Noita wand card sequence into a catalogue entry backed by a
 * canonical `ogmr-graph/1.0.0` document.
 */
export function customWandEntry(cards: readonly string[]): CustomWandCatalogueEntry {
  const result = compileWand(cards);
  const stats = computeGraphStats(result.graph);
  return {
    id: `cards:${cards.join(',')}`,
    kind: 'wand',
    title: cards.join(' ') || 'Custom Wand',
    what: result.summary,
    domain: 'spatial',
    group: 'wand',
    lexicon: result.graph.lexicon || DEFAULT_SPATIAL_LEXICON_ID,
    stats,
    cards: [...cards],
    dropped: result.dropped,
    mana: result.mana,
    summary: result.summary,
    graph: () => structuredClone(result.graph),
  };
}

/**
 * Resolves either `?cards=...` (custom wand deck) or `?id=...` (preset library entry).
 */
export function resolveCatalogueEntry(
  searchParams: URLSearchParams,
): CatalogueEntry | CustomWandCatalogueEntry | null {
  const cardsRaw = searchParams.get('cards');
  if (cardsRaw && cardsRaw.trim()) {
    const cards = cardsRaw
      .split(/[\s,]+/)
      .map((s) => s.trim())
      .filter(Boolean);
    if (cards.length > 0) return customWandEntry(cards);
  }
  const id = searchParams.get('id');
  if (!id) return null;
  return CATALOGUE_BY_ID.get(id) ?? null;
}

export function isValidWorldName(name: string): name is WorldName {
  return (WORLD_NAMES as readonly string[]).includes(name);
}
