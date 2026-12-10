/**
 * Lexicon Schema & Live Magic Inspection API (`viz/lexicons-api.ts`)
 * Drives the Blender/Blueprint visual node editor purely from the real `LexiconRegistry`.
 */
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { pin } from '../src/format/compose.ts';
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import { LEXICON_RANGE_KEYS, RATIO_RANGES, SPELL_DRIVERS, SPELL_LEAVES, SPELL_NODES, type Range } from '../src/format/spec.ts';
import type { Magic, ModulationDecl, ScopeDecl, SignalDecl } from '../src/format/types.ts';
import { BindingPlan } from '../src/performer/binding.ts';
import type { WorldCapabilities } from '../src/performer/port.ts';
import { createWorld } from './catalogue.ts';

const worldCapsCache = new Map<string, { caps: WorldCapabilities; hasCarriers: boolean }>();

function getWorldCaps(worldId: string): { caps: WorldCapabilities; hasCarriers: boolean } {
  const hit = worldCapsCache.get(worldId);
  if (hit) return hit;
  const scene = createWorld(worldId);
  if (!scene) throw new Error(`unknown world '${worldId}'`);
  try {
    const entry = {
      caps: scene.adapter.capabilities(),
      hasCarriers: typeof scene.adapter.launchCarrier === 'function',
    };
    worldCapsCache.set(worldId, entry);
    return entry;
  } finally {
    scene.dispose?.();
  }
}

export interface LexiconSchemaDTO {
  id: string;
  version: string;
  extends: string[];
  doc: string;
  ranges: Record<string, Range>;
  signals: Array<{
    ref: string;
    name: string;
    cost: number;
    signed: boolean;
    senseRange: Range;
    doc: string;
  }>;
  modulations: Array<{
    ref: string;
    name: string;
    cost: number;
    algebra: ModulationDecl['algebra'];
    neutral: number;
    bounds: [number, number];
    doc: string;
  }>;
  scopes: Array<{
    ref: string;
    name: string;
    params: Array<{ key: string; min: number; max: number; default: number; log?: boolean; doc?: string }>;
    doc: string;
  }>;
}

export function serializeLexicons(reg: LexiconRegistry): {
  spellNodes: number;
  spellDrivers: number;
  spellLeaves: number;
  ratioRanges: typeof RATIO_RANGES;
  lexicons: LexiconSchemaDTO[];
} {
  const ids = ['ogmr.physical', 'demo.frostfire', 'demo.voxel', 'demo.wand', 'ogmr.social', 'ogmr.occult']
    .filter((id) => reg.has(id));
  const lexicons: LexiconSchemaDTO[] = ids.map((id) => {
    const lex = reg.get(id)!;
    const ranges = reg.rangesOf(id);
    const visible = reg.visible(id);
    const signals: LexiconSchemaDTO['signals'] = [];
    const modulations: LexiconSchemaDTO['modulations'] = [];
    const scopes: LexiconSchemaDTO['scopes'] = [];

    for (const ref of visible) {
      const resolved = reg.concept(ref);
      const decl = resolved?.decl;
      if (!decl) continue;
      if (decl.kind === 'signal') {
        const s = decl as SignalDecl;
        signals.push({
          ref,
          name: ref.slice(ref.indexOf(':') + 1),
          cost: s.cost,
          signed: !!s.signed,
          senseRange: reg.thresholdRange(id, ref),
          doc: s.doc ?? '',
        });
      } else if (decl.kind === 'modulation') {
        const m = decl as ModulationDecl;
        modulations.push({
          ref,
          name: ref.slice(ref.indexOf(':') + 1),
          cost: m.cost,
          algebra: m.algebra,
          neutral: m.neutral,
          bounds: m.bounds,
          doc: m.doc ?? '',
        });
      } else if (decl.kind === 'scope') {
        const sc = decl as ScopeDecl;
        const params = reg.scopeParams(ref).map(([key, r]) => ({
          key,
          min: r.min,
          max: r.max,
          default: r.default,
          ...(r.log ? { log: true } : {}),
          ...(r.doc ? { doc: r.doc } : {}),
        }));
        scopes.push({
          ref,
          name: ref.slice(ref.indexOf(':') + 1),
          params,
          doc: sc.doc ?? '',
        });
      }
    }

    return {
      id,
      version: lex.version,
      extends: lex.extends ?? [],
      doc: lex.doc ?? '',
      ranges: Object.fromEntries(LEXICON_RANGE_KEYS.map((k) => [k, ranges[k]])),
      signals,
      modulations,
      scopes,
    };
  });

  return { spellNodes: SPELL_NODES, spellDrivers: SPELL_DRIVERS, spellLeaves: SPELL_LEAVES, ratioRanges: RATIO_RANGES, lexicons };
}

export interface InspectResult {
  magic: Magic;
  canonical: Magic;
  valid: boolean;
  errors: string[];
  plan: {
    carriers: boolean;
    entries: ReturnType<BindingPlan['entries']>;
    scopes: Array<{ concept: string; mode: string; target: string | null }>;
    senses: Array<{ concept: string; sensible: boolean; terms: Array<{ target: string; factor: number }> }>;
    report: string[];
    /** Per-node summary status for Blueprint Editor node badges. */
    nodeStatus: Record<string, { status: 'native' | 'bridge' | 'degrade' | 'dissipate' | 'ok'; label: string }>;
  };
}

export function inspectMagicForWorld(reg: LexiconRegistry, worldId: string, rawMagic: unknown): InspectResult {
  const projected = projectMagic(rawMagic, reg);
  const pinned = pin(projected, reg);
  const errors = validateMagic(pinned, reg);
  const canonical = canonicalizeMagic(pinned, reg);

  const { caps, hasCarriers } = getWorldCaps(worldId);
  const bp = new BindingPlan(reg, caps, hasCarriers).prepare(pinned);

  const nodeStatus: InspectResult['plan']['nodeStatus'] = {};
  pinned.defs.forEach((def, defIdx) => {
    def.nodes.forEach((n, nodeIdx) => {
      const key = `${defIdx}:${nodeIdx}`;
      if (n.role === 'port') {
        nodeStatus[key] = { status: 'ok', label: `port ${n.port}` };
        return;
      }
      if (n.role === 'propagate') {
        if (!hasCarriers) {
          nodeStatus[key] = { status: 'dissipate', label: 'no carriers' };
          return;
        }
        const sc = n.scope ? bp.scopeRoute(n.scope.concept) : null;
        const st = sc?.mode === 'bridge' ? 'bridge' : sc?.mode === 'refines' ? 'degrade' : sc?.mode === 'default' ? 'dissipate' : 'native';
        nodeStatus[key] = { status: st, label: sc ? `${sc.mode}` : 'native' };
        return;
      }
      if (n.role === 'gate') {
        if (n.trigger === 'periodic') {
          nodeStatus[key] = { status: 'native', label: 'periodic' };
        } else {
          const sr = n.sensor ? bp.senseRoute(n.sensor) : null;
          nodeStatus[key] = sr
            ? { status: sr.terms[0]?.target === n.sensor ? 'native' : 'bridge', label: `sense ${sr.terms.map((t) => t.target.split(':')[1]).join('+')}` }
            : { status: 'dissipate', label: 'insensible' };
        }
        return;
      }
      // emit or modulate
      const routes = n.channels.map((c) => bp.route(c.concept));
      if (!routes.length) {
        nodeStatus[key] = { status: 'dissipate', label: 'empty' };
        return;
      }
      const modes = routes.map((r) => (r.routes.length === 0 ? 'dissipate' : r.routes[0]!.steps[0]!));
      if (modes.every((m) => m === 'dissipate')) {
        nodeStatus[key] = { status: 'dissipate', label: 'dissipate' };
      } else if (modes.every((m) => m === 'native' || m === 'descendant')) {
        nodeStatus[key] = { status: 'native', label: 'native' };
      } else if (modes.some((m) => m === 'bridge')) {
        const eff = routes.reduce((s, r) => s + r.efficiency, 0) / routes.length;
        nodeStatus[key] = { status: 'bridge', label: `bridge ${Math.round(eff * 100)}%` };
      } else {
        const eff = routes.reduce((s, r) => s + r.efficiency, 0) / routes.length;
        nodeStatus[key] = { status: 'degrade', label: `degrade ${Math.round(eff * 100)}%` };
      }
    });
  });

  return {
    magic: pinned,
    canonical,
    valid: errors.length === 0,
    errors,
    plan: {
      carriers: hasCarriers,
      entries: bp.entries(),
      scopes: [...bp.scopes.entries()].map(([concept, r]) => ({ concept, mode: r.mode, target: r.target })),
      senses: [...bp.sensing.entries()].map(([concept, r]) => ({ concept, sensible: r !== null, terms: r?.terms ?? [] })),
      report: bp.report(),
      nodeStatus,
    },
  };
}
