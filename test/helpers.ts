import type { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Ledger } from '../src/performer/ledger.ts';
import { Performer, type MagicRun, type PerformerEvent } from '../src/performer/performer.ts';
import type { Adapter, ModifierApplication } from '../src/performer/port.ts';
import type { Vec3 } from '../src/util/vec.ts';
import { PhysicalCarriers, type CarrierKitOptions, type CarrierWorld, type LocateQuery } from '../kits/physical-carriers.ts';
import { mergeSpatialLoci, type SpatialLocus } from '../kits/spatial.ts';
import type { Scene } from '../worlds/scenes.ts';

/** Compute flux-weighted spatial centroid from a Ledger's delivery trace (zero for non-spatial loci). */
export function spatialCentroid(ledger: Ledger<unknown>): Vec3 {
  let w = 0;
  let x = 0;
  let y = 0;
  let z = 0;
  for (const r of ledger.records) {
    const loc = r.locus as { pos?: Vec3 } | null | undefined;
    if (!loc || !Array.isArray(loc.pos) || loc.pos.length < 3) continue;
    w += r.flux;
    x += r.flux * loc.pos[0]!;
    y += r.flux * loc.pos[1]!;
    z += r.flux * loc.pos[2]!;
  }
  return w > 0 ? [x / w, y / w, z / w] : [0, 0, 0];
}

/**
 * Behavioural descriptor: delivered flux per grounded concept (fraction of budget), plus the
 * flux-weighted spatial delivery centroid and mean delivery time, scaled by the total delivered
 * fraction (so vanishing delivery moves continuously to zero).
 */
export function behaviour<L>(run: MagicRun<L>, scene: Scene<L, any>, metres = 10, seconds = 5): number[] {
  const caps = scene.adapter.capabilities();
  const b = run.ledger.budget || 1;
  const c = spatialCentroid(run.ledger);
  const f = run.ledger.totalDelivered / b;
  return [
    ...caps.groundings.map((g) => (run.ledger.delivered.get(g.concept) ?? 0) / b),
    (f * c[0]) / metres,
    (f * c[1]) / metres,
    (f * c[2]) / metres,
    (f * run.ledger.meanTime) / seconds,
  ];
}

export const l2 = (a: readonly number[], b: readonly number[]): number =>
  Math.sqrt(a.reduce((s, x, i) => s + (x - (b[i] ?? 0)) ** 2, 0));

export interface SafeRun<L = unknown> {
  run: MagicRun<L>;
  events: PerformerEvent<L>[];
  error: unknown;
}

/** Run a magic with tightened host limits (allowed by the spec) until it finishes. Never throws. */
export function runSafely<L>(
  scene: Scene<L, any>,
  reg: LexiconRegistry,
  magic: unknown,
  maxDuration = 10,
  dt = 1 / 20,
  opts: { budget?: number; preset?: string } = {},
): SafeRun<L> {
  const events: PerformerEvent<L>[] = [];
  let run: MagicRun<L> | undefined;
  try {
    const p = new Performer<L>({ registry: reg, adapter: scene.adapter, limits: { maxDuration }, onEvent: (e) => events.push(e) });
    run = p.perform(magic, scene.cast(opts.budget ?? 300, opts.preset));
    for (let t = 0; t < maxDuration + 2 && !run.done; t += dt) {
      p.tick(dt);
      scene.step(dt);
    }
    return { run, events, error: null };
  } catch (error) {
    return { run: run!, events, error };
  }
}

/**
 * Wrap a spatial Adapter with the `PhysicalCarriers` kit (stepped after each tick).
 */
export function withCarrierKit(
  ad: Adapter<SpatialLocus> & CarrierWorld,
  kit: CarrierKitOptions = {},
): { adapter: Adapter<SpatialLocus>; step: (dt: number) => void } {
  const carriers = new PhysicalCarriers(
    {
      dims: ad.dims,
      gravity: ad.gravity,
      ...(ad.up ? { up: ad.up } : {}),
      probe: (a, b, r, s, i) => ad.probe(a, b, r, s, i),
      ...(ad.locate ? { locate: (q: LocateQuery) => ad.locate!(q) } : {}),
    },
    kit,
  );
  const adapter: Adapter<SpatialLocus> = {
    capabilities: () => {
      const caps = ad.capabilities();
      return { ...caps, aspects: [...new Set([...(caps.aspects ?? []), ...carriers.concepts])] };
    },
    deliver: (d) => ad.deliver(d),
    sense: (q) => ad.sense(q),
    ...(ad.applyModifier
      ? {
          applyModifier: (m: ModifierApplication<SpatialLocus>) => ad.applyModifier!(m),
          revokeModifier: (h: number) => ad.revokeModifier?.(h),
        }
      : {}),
    launchCarrier: (l) => carriers.launch(l),
    trackCarrier: (h) => carriers.track(h),
    releaseCarrier: (h) => carriers.release(h),
    mergeLoci: (entries) => ad.mergeLoci?.(entries) ?? mergeSpatialLoci(entries),
  };
  return { adapter, step: (dt) => carriers.step(dt) };
}

/** Did any carrier bounce or pass through something (more contacts than terminal contact)? */
export function carriedOn<L>(events: readonly PerformerEvent<L>[]): boolean {
  const ids = new Set(events.filter((e) => e.type === 'carrier-contact').map((e) => e.id));
  return [...ids].some((id) => {
    const n = events.filter((e) => e.type === 'carrier-contact' && e.id === id).length;
    return n > (events.some((e) => e.type === 'carrier-end' && e.id === id && e.detail === 'contact') ? 1 : 0);
  });
}
