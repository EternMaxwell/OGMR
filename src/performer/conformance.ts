/**
 * Dimension-agnostic Adapter conformance checks (`0013`), shipped alongside the Performer.
 * Exercises only the `Adapter<L>` port contract against a caller-provided probe `Locus`.
 */
import type { LexiconRegistry } from '../format/lexicon.ts';
import type { ScopeUse } from '../format/types.ts';
import { modifierValue } from './performer.ts';
import type { Adapter, WorldCapabilities } from './port.ts';

export interface ConformanceProbe<L = unknown> {
  /** An opaque world locus where the world can accept deliveries, senses and optional carriers. */
  locus: L;
  /** Optional scope to pass during probing. */
  scope?: ScopeUse;
}

export function checkAdapter<L>(adapter: Adapter<L>, reg: LexiconRegistry, probe: ConformanceProbe<L>): string[] {
  const errs: string[] = [];
  let caps: WorldCapabilities;
  try {
    caps = adapter.capabilities();
  } catch (e) {
    return [`capabilities() threw: ${String(e)}`];
  }
  if (typeof caps.name !== 'string' || !caps.name.length) errs.push('capabilities.name must be a non-empty string');

  for (const g of caps.groundings) {
    const k = reg.kindOf(g.concept);
    if (!k) errs.push(`grounding '${g.concept}' is not a registered concept`);
    else if (k === 'scope') errs.push(`grounding '${g.concept}' is a scope (scopes belong in capabilities.scopes)`);
    if (g.fidelity !== 'native' && g.fidelity !== 'approx') {
      errs.push(`grounding '${g.concept}' has invalid fidelity '${String(g.fidelity)}' (expected native|approx)`);
    }
    if (k === 'modulation' && (!adapter.applyModifier || !adapter.revokeModifier)) {
      errs.push(`modulation '${g.concept}' grounded without applyModifier/revokeModifier`);
    }
  }
  for (const s of caps.senses) if (reg.kindOf(s) !== 'signal') errs.push(`sensed '${s}' must be a registered signal concept`);
  for (const a of caps.aspects ?? []) if (reg.kindOf(a) !== 'modulation') errs.push(`aspect '${a}' must be a registered modulation concept`);
  for (const sc of caps.scopes ?? []) if (reg.kindOf(sc) !== 'scope') errs.push(`scope '${sc}' must be a registered scope concept`);

  for (const g of caps.groundings) {
    const decl = reg.flux(g.concept);
    if (!decl) continue;
    if (decl.kind === 'signal') {
      for (const amount of [0, 1, -1, 1e3]) {
        try {
          const rc = adapter.deliver({
            concept: g.concept,
            amount,
            locus: probe.locus,
            ...(probe.scope ? { scope: probe.scope } : {}),
            aspects: [],
            progress: 0,
            elapsed: 0,
          });
          if (!rc || !Number.isFinite(rc.absorbed) || rc.absorbed < 0 || rc.absorbed > Math.abs(amount) + 1e-9) {
            errs.push(`deliver(${g.concept}, ${amount}) returned absorbed=${String(rc?.absorbed)}; need 0 <= absorbed <= |amount|`);
          }
        } catch (e) {
          errs.push(`deliver(${g.concept}, ${amount}) threw: ${String(e)}`);
        }
      }
    } else if (decl.kind === 'modulation') {
      try {
        const res = adapter.applyModifier?.({
          concept: g.concept,
          value: modifierValue(decl, 0.5),
          strength: 0.5,
          locus: probe.locus,
          ...(probe.scope ? { scope: probe.scope } : {}),
        });
        if (res === undefined) {
          errs.push(`applyModifier(${g.concept}) returned undefined`);
        } else if (res !== null) {
          const handle = typeof res === 'number' ? res : res.handle;
          if (typeof handle !== 'number' || !Number.isFinite(handle)) {
            errs.push(`applyModifier(${g.concept}) returned invalid handle=${String(handle)}`);
          } else {
            if (typeof res === 'object' && res.costScale !== undefined && (!Number.isFinite(res.costScale) || res.costScale <= 0)) {
              errs.push(`applyModifier(${g.concept}) returned invalid costScale=${String(res.costScale)}`);
            }
            if (adapter.moveModifier) {
              try {
                adapter.moveModifier(handle, probe.locus);
              } catch (e) {
                errs.push(`moveModifier(${g.concept}) threw: ${String(e)}`);
              }
            }
            adapter.revokeModifier?.(handle);
          }
        }
      } catch (e) {
        errs.push(`applyModifier/revokeModifier(${g.concept}) threw: ${String(e)}`);
      }
    }
  }

  for (const s of caps.senses) {
    try {
      const v = adapter.sense({
        concept: s,
        locus: probe.locus,
        ...(probe.scope ? { scope: probe.scope } : {}),
        aspects: [],
        elapsed: 0,
      });
      if (!Number.isFinite(v)) errs.push(`sense(${s}) returned non-finite ${v}`);
    } catch (e) {
      errs.push(`sense(${s}) threw: ${String(e)}`);
    }
  }

  const carriers = [adapter.launchCarrier, adapter.trackCarrier, adapter.releaseCarrier].filter(Boolean).length;
  if (carriers !== 0 && carriers !== 3) errs.push('carriers require launchCarrier, trackCarrier and releaseCarrier together');
  if (carriers === 3) {
    try {
      const h = adapter.launchCarrier!({
        locus: probe.locus,
        index: 0,
        count: 1,
        ...(probe.scope ? { scope: probe.scope } : {}),
        modifiers: [],
      });
      if (h !== null) {
        if (typeof h !== 'number' || !Number.isFinite(h)) {
          errs.push(`launchCarrier returned invalid handle=${String(h)}`);
        } else {
          const st = adapter.trackCarrier!(h);
          if (st !== null && (!Array.isArray(st.contacts) || typeof st.stopped !== 'boolean')) {
            errs.push('trackCarrier returned a malformed CarrierState');
          }
          adapter.releaseCarrier!(h);
        }
      }
    } catch (e) {
      errs.push(`carrier lifecycle threw: ${String(e)}`);
    }
  }

  if (adapter.evolveLocus) {
    try {
      const evolved = adapter.evolveLocus(probe.locus, [], 0.1);
      if (evolved === undefined) errs.push('evolveLocus returned undefined');
    } catch (e) {
      errs.push(`evolveLocus threw: ${String(e)}`);
    }
  }

  if (adapter.mergeLoci) {
    try {
      const merged = adapter.mergeLoci([{ locus: probe.locus, weight: 1 }]);
      if (merged === undefined) errs.push('mergeLoci returned undefined');
    } catch (e) {
      errs.push(`mergeLoci threw: ${String(e)}`);
    }
  }

  return errs;
}
