/**
 * Adapter conformance checks, shipped alongside the Performer. They exercise only the port
 * contract, so they run against any world. Run them on a scratch world: deliveries mutate it.
 */
import type { LexiconRegistry } from '../format/lexicon.ts';
import { isFiniteVec, type Vec3 } from '../util/vec.ts';
import type { Adapter, Region } from './port.ts';

export interface ConformanceProbe {
  /** A region that contains something the world can act on. */
  region: Region;
  /** A probe segment that should hit something, and one that should not. */
  hitSegment: [Vec3, Vec3];
  missSegment: [Vec3, Vec3];
}

export function checkAdapter(adapter: Adapter, reg: LexiconRegistry, probe: ConformanceProbe): string[] {
  const errs: string[] = [];
  const caps = adapter.capabilities();
  if (caps.dims !== 2 && caps.dims !== 3) errs.push('dims must be 2 or 3');
  if (!(caps.metersPerUnit > 0)) errs.push('metersPerUnit must be > 0');
  if (!isFiniteVec(caps.gravity)) errs.push('gravity must be a finite vector');
  for (const g of caps.groundings) {
    const k = reg.kindOf(g.concept);
    if (!k) errs.push(`grounding '${g.concept}' is not a registered concept`);
    else if (k === 'predicate') errs.push(`grounding '${g.concept}' is a predicate (predicates are realised, not delivered)`);
    if (k === 'modifier' && (!adapter.applyModifier || !adapter.revokeModifier)) errs.push(`modifier '${g.concept}' grounded without applyModifier/revokeModifier`);
  }
  for (const s of caps.senses) if (reg.kindOf(s) !== 'quantity') errs.push(`sensed '${s}' must be a quantity`);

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
  const hit = adapter.probe(probe.hitSegment[0], probe.hitSegment[1], 0.1);
  if (!hit) errs.push('probe along hitSegment found nothing');
  else if (!isFiniteVec(hit.point) || !isFiniteVec(hit.normal) || !(hit.t >= 0 && hit.t <= 1)) errs.push('probe returned a malformed hit');
  if (adapter.probe(probe.missSegment[0], probe.missSegment[1], 0.1)) errs.push('probe along missSegment reported a hit');
  return errs;
}
