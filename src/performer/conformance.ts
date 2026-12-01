/**
 * Adapter conformance checks, shipped alongside the Performer. They exercise only the port
 * contract, so they run against any world. Run them on a scratch world: deliveries mutate it.
 */
import type { LexiconRegistry } from '../format/lexicon.ts';
import { isFiniteVec, len } from '../util/vec.ts';
import type { Adapter, Region } from './port.ts';

export interface ConformanceProbe {
  /** A region that contains something the world can act on. */
  region: Region;
}

export function checkAdapter(adapter: Adapter, reg: LexiconRegistry, probe: ConformanceProbe): string[] {
  const errs: string[] = [];
  const caps = adapter.capabilities();
  if (caps.dims !== 2 && caps.dims !== 3) errs.push('dims must be 2 or 3');
  if (!(caps.metersPerUnit > 0)) errs.push('metersPerUnit must be > 0');
  if (caps.up !== undefined && (!isFiniteVec(caps.up) || !(len(caps.up) > 1e-9))) errs.push('up, when declared, must be a finite non-zero vector');
  for (const g of caps.groundings) {
    const k = reg.kindOf(g.concept);
    if (!k) errs.push(`grounding '${g.concept}' is not a registered concept`);
    else if (k === 'predicate' || k === 'shape') errs.push(`grounding '${g.concept}' is a ${k} (${k}s are realised, not delivered)`);
    if (k === 'modifier' && (!adapter.applyModifier || !adapter.revokeModifier)) errs.push(`modifier '${g.concept}' grounded without applyModifier/revokeModifier`);
  }
  for (const s of caps.senses) if (reg.kindOf(s) !== 'quantity' && reg.kindOf(s) !== 'substance') errs.push(`sensed '${s}' must be a quantity or a substance`);

  for (const g of caps.groundings) {
    const k = reg.kindOf(g.concept);
    if (k === 'quantity' || k === 'substance') {
      for (const amount of [0, 1, -1, 1e3]) {
        const rc = adapter.deliver({ concept: g.concept, amount, region: probe.region, falloff: 1, dir: [1, 0, 0], normal: [0, 0, 1] });
        if (!rc || !Number.isFinite(rc.absorbed) || rc.absorbed < 0 || rc.absorbed > Math.abs(amount) + 1e-9)
          errs.push(`deliver(${g.concept}, ${amount}) returned absorbed=${String(rc?.absorbed)}; need 0 <= absorbed <= |amount|`);
      }
    } else if (k === 'modifier') {
      const h = adapter.applyModifier?.({ concept: g.concept, value: 0, strength: 0.5, region: probe.region });
      if (h === undefined) errs.push(`applyModifier(${g.concept}) returned undefined`);
      if (h !== null && h !== undefined) adapter.revokeModifier?.(h);
    }
  }
  for (const s of caps.senses) {
    const v = adapter.sense({ concept: s, region: probe.region });
    if (!Number.isFinite(v)) errs.push(`sense(${s}) returned non-finite ${v}`);
  }
  for (const m of caps.carrierModifiers ?? []) if (reg.kindOf(m) !== 'modifier') errs.push(`carrier modifier '${m}' must be a modifier concept`);
  for (const s of caps.shapes ?? []) if (reg.kindOf(s) !== 'shape') errs.push(`shape '${s}' must be a registered shape concept`);
  const carriers = [adapter.launchCarrier, adapter.trackCarrier, adapter.releaseCarrier].filter(Boolean).length;
  if (carriers !== 0 && carriers !== 3) errs.push('carriers need launchCarrier, trackCarrier and releaseCarrier together');
  if ((caps.carrierModifiers ?? []).length && carriers !== 3) errs.push('carrier modifiers are realised only by worlds that move carriers');
  if (carriers === 3) {
    // A carrier launched at the region: the world reports a finite state, or null, and takes it back.
    const { center, forward } = probe.region;
    const h = adapter.launchCarrier!({ pos: center, vel: forward, normal: [0, 0, 1], bodyRadius: 0.1, home: center, ignore: [], modifiers: [] });
    if (h !== null) {
      const s = adapter.trackCarrier!(h);
      if (s !== null && (!isFiniteVec(s.pos) || !isFiniteVec(s.vel) || !Array.isArray(s.contacts) || typeof s.stopped !== 'boolean')) errs.push('trackCarrier returned a malformed state');
      adapter.releaseCarrier!(h);
    }
  }
  return errs;
}
