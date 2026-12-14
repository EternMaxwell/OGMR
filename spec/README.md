# OGMR Specification Suite Overview (v0.9.0)

> Open Graph Measure Runtime — 4-Tier Continuous-First Theory, Operational Runtime, Abstract Interface, and C11 ABI

OGMR separates its **pure continuous mathematical core**, **user-facing discrete operational runtime & world-adapter guide**, **language-agnostic abstract interface & extension rules**, and **concrete C11 binary ABI** into four clean specification tiers. Every document is generated directly from the compiled Lean 4 formalization by `ogmr_spec_gen`.

## Four-Tier Architecture and Stability Boundaries

```text
┌── Tier 0: theory.md ──────────────────────────────────── [Frozen at 1.0]
│   Pure Continuous Core Theory & Discretization Bridge
└─────────────────────────┬───────────────────────────────────────────────
                          │  continuous -> discrete bridge
                          ▼
┌── Tier 1: runtime.md ─────────────────────────────────── [Highly Stable]
│   Operational Runtime, Channel Roles & World-Adapter Guide
└─────────────────────────┬───────────────────────────────────────────────
                          │  language-agnostic interface contract
                          ▼
┌── Tier 2: interface.md ───────────────────────────────── [Core + Ext.]
│   Abstract Interface, Pattern/Composition & Extension Soundness
└─────────────────────────┬───────────────────────────────────────────────
                          │  mechanical C11 ABI projection
                          ▼
┌── Tier 3: c-api.md ───────────────────────────────────── [Binding ABI]
│   C11 Surface API (ogmr.h) & Verified 64-Bit Binary ABI
└─────────────────────────────────────────────────────────────────────────
```

## Reading Guide by Role

| Stability Tier | Document | Target Audience | Scope & Evolution Policy |
|---|---|---|---|
| Tier 0 (Frozen at 1.0) | [theory.md](theory.md) | Theorists, formal verifiers, core engine architects | Pure continuous mathematical core and discretization bridge; frozen once formalization reaches 1.0. |
| Tier 1 (Highly Stable) | [runtime.md](runtime.md) | World designers, adapter authors, runtime users | Discrete operational model, channel roles, and world collaboration guide; preserves all Tier 0 laws. |
| Tier 2 (Core + Ext.) | [interface.md](interface.md) | Language binding authors & extension designers | Language-agnostic minimal core interface + extensible authoring/sugar profiles with lowering proofs. |
| Tier 3 (Binding ABI) | [c-api.md](c-api.md) | C11 / FFI integrators | Mechanical C11 projection (`ogmr.h`, 64-bit ABI `_Static_assert`); extensible across minor versions. |

## Formal Verification Summary

| Verification Dimension | Kernel-Reflected Result |
|---|---|
| Normative Declarations (`@[ogmr_spec]`) | `66` (`50` theorems) |
| Tier Breakdown (Theory / Runtime / Interface) | `23` / `30` / `13` |
| Proved User Theorems (Public / Total) | `609` / `893` |
| Foundational Axioms Used | `propext`, `Classical.choice`, `Quot.sound` |
| C11 Binary ABI Conformance | 36 function signatures, 7 32-bit enums, and 16 64-bit struct layouts locked by `_Static_assert` |

## Deferred Non-Core Extensions

- **JSON Data Interchange (Schemas / Vectors / `ogmr_json.h`)** and **Read-Only Lexicon/Graph Inspection Queries** are explicitly outside the formal Core. Both are deferred until the Core stabilizes and will then be formalized and generated through Lean with equal rigor.
- Existing Draft 2020-12 JSON schemas (`spec/schemas/`) and 63 conformance vectors (`spec/vectors/`) remain validated for regression checking.

---

*Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`).*
