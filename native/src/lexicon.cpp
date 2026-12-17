#include "lexicon.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <utility>

namespace {

using namespace ogmr::detail;

struct ApspCandidate {
    bool exists = false;
    ExactPosRat rateProd;
    ExactPosRat retentionProd;
    uint32_t hops = 0;
    CoreVec<uint32_t> verts;
    CoreVec<CompiledConvEdge> edges;

    explicit ApspCandidate(AllocState a)
        : rateProd(ExactPosRat::one(a)),
          retentionProd(ExactPosRat::one(a)),
          verts(CoreAllocator<uint32_t>{a}),
          edges(CoreAllocator<CompiledConvEdge>{a}) {}
};

// Exact canonical 4-tuple lexicographic dominance (zero epsilon override, zero overflow/underflow):
// (1) max rateProd, (2) max retentionProd (= min loss), (3) min hops, (4) lex-smallest vertex ID sequence.
bool isBetterCandidate(const ApspCandidate& a, const ApspCandidate& b) {
    if (!a.exists) return false;
    if (!b.exists) return true;
    const int rCmp = ExactPosRat::cmp(a.rateProd, b.rateProd);
    if (rCmp != 0) {
        return rCmp > 0;
    }
    const int retCmp = ExactPosRat::cmp(a.retentionProd, b.retentionProd);
    if (retCmp != 0) {
        return retCmp > 0;
    }
    if (a.hops != b.hops) {
        return a.hops < b.hops;
    }
    const size_t n = (a.verts.size() < b.verts.size()) ? a.verts.size() : b.verts.size();
    for (size_t i = 0; i < n; ++i) {
        if (a.verts[i] != b.verts[i]) {
            return a.verts[i] < b.verts[i];
        }
    }
    return a.verts.size() < b.verts.size();
}

// Exact Theorem 2 global no-arbitrage validation via exact rational Bellman-Ford:
// Every directed cycle satisfies prod(rate / (1 - loss)) <= 1 iff there exists positive invV(m) = 1/V(m)
// satisfying invV(u) * (rate / (1 - loss)) <= invV(v) for every directed edge (u -> v).
// Zero log/exp overflow, zero floating-point tolerance loopholes.
bool validateNoArbitrage(uint32_t nM, const CoreVec<CompiledConvEdge>& edges,
                         AllocState a, CoreVec<ExactPosRat>& invV) {
    invV.clear();
    invV.reserve(nM);
    for (uint32_t m = 0; m < nM; ++m) {
        invV.push_back(ExactPosRat::one(a));
    }
    if (nM == 0 || edges.empty()) return true;

    struct ExactEdgeGain {
        uint32_t u;
        uint32_t v;
        ExactPosRat gain; // exact rate / (1 - loss)
    };
    CoreVec<ExactEdgeGain> gains{CoreAllocator<ExactEdgeGain>{a}};
    gains.reserve(edges.size());
    for (const auto& e : edges) {
        ExactPosRat r = ExactPosRat::fromPositiveDouble(a, e.rate);
        ExactPosRat ret = ExactPosRat::fromOneMinusLoss(a, e.loss);
        ExactPosRat g = ExactPosRat::div(r, ret);
        if (e.u == e.v && g.cmpOne() > 0) {
            return false;
        }
        gains.push_back(ExactEdgeGain{e.u, e.v, std::move(g)});
    }

    // Strict exact rational Bellman-Ford (nM - 1 rounds with early convergence):
    // Zero binary64 rounding slack -> exact parity with Lean validateLexicon_sound.
    for (uint32_t iter = 0; iter + 1 < nM; ++iter) {
        bool updated = false;
        for (const auto& eg : gains) {
            ExactPosRat cand = ExactPosRat::mul(invV[eg.u], eg.gain);
            if (ExactPosRat::cmp(cand, invV[eg.v]) > 0) {
                invV[eg.v] = std::move(cand);
                updated = true;
            }
        }
        if (!updated) return true;
    }

    // Final exact relaxation check: any strict increase implies a mathematical arbitrage cycle
    for (const auto& eg : gains) {
        ExactPosRat cand = ExactPosRat::mul(invV[eg.u], eg.gain);
        if (ExactPosRat::cmp(cand, invV[eg.v]) > 0) {
            return false;
        }
    }
    return true;
}

} // namespace

/* ========================================================================= */
/* OgmrLexiconImpl                                                           */
/* ========================================================================= */

std::optional<uint32_t> OgmrLexiconImpl::findMeasureIdx(OgmrMeasureId id) const noexcept {
    if (id == OGMR_MEASURE_ID_NONE) return std::nullopt;
    auto it = std::lower_bound(measures.begin(), measures.end(), id,
        [](const MeasureDef& m, OgmrMeasureId key) { return m.id < key; });
    if (it != measures.end() && it->id == id) {
        return static_cast<uint32_t>(it - measures.begin());
    }
    return std::nullopt;
}

std::optional<uint32_t> OgmrLexiconImpl::findConceptIdx(OgmrConceptId id) const noexcept {
    if (id == OGMR_CONCEPT_ID_NONE) return std::nullopt;
    auto it = std::lower_bound(concepts.begin(), concepts.end(), id,
        [](const ConceptDef& c, OgmrConceptId key) { return c.id < key; });
    if (it != concepts.end() && it->id == id) {
        return static_cast<uint32_t>(it - concepts.begin());
    }
    return std::nullopt;
}

/* ========================================================================= */
/* OgmrLexiconBuilderImpl                                                    */
/* ========================================================================= */

bool OgmrLexiconBuilderImpl::hasMeasureId(OgmrMeasureId id) const noexcept {
    for (const auto& m : measures) {
        if (m.id == id) return true;
    }
    return false;
}

bool OgmrLexiconBuilderImpl::hasMeasureName(std::string_view name) const noexcept {
    for (const auto& m : measures) {
        if (std::string_view{m.name} == name) return true;
    }
    return false;
}

bool OgmrLexiconBuilderImpl::hasConceptName(std::string_view name) const noexcept {
    for (const auto& c : concepts) {
        if (std::string_view{c.name} == name) return true;
    }
    return false;
}

OgmrStatus OgmrLexiconBuilderImpl::importFrom(const OgmrLexiconImpl& src) {
    if (src.context.get() != context.get()) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    // Check Measure and Concept namespace collisions BEFORE any mutation (atomic on error).
    for (const auto& sm : src.measures) {
        for (const auto& dm : measures) {
            if (dm.name == sm.name && dm.id != sm.id) {
                return OGMR_STATUS_ALREADY_EXISTS;
            }
        }
    }
    for (const auto& sc : src.concepts) {
        for (const auto& dc : concepts) {
            if (dc.name == sc.name && dc.id != sc.id) {
                return OGMR_STATUS_ALREADY_EXISTS;
            }
        }
    }

    // Build staged copies so OOM never leaves builder partially mutated.
    CoreVec<MeasureDef> nextMeasures = measures;
    CoreVec<ConceptDef> nextConcepts = concepts;
    CoreVec<RawConvEdge> nextConvs = conversions;

    for (const auto& sm : src.measures) {
        bool exists = false;
        for (const auto& dm : nextMeasures) {
            if (dm.id == sm.id) {
                exists = true;
                break;
            }
        }
        if (!exists) {
            nextMeasures.push_back(sm);
        }
    }

    for (const auto& sc : src.concepts) {
        bool exists = false;
        for (const auto& dc : nextConcepts) {
            if (dc.id == sc.id) {
                exists = true;
                break;
            }
        }
        if (!exists) {
            nextConcepts.push_back(sc);
        }
    }

    for (const auto& se : src.rawConversions) {
        bool dup = false;
        for (const auto& de : nextConvs) {
            if (de.fromId == se.fromId && de.toId == se.toId &&
                de.rate == se.rate && de.loss == se.loss) {
                dup = true;
                break;
            }
        }
        if (!dup) {
            nextConvs.push_back(se);
        }
    }

    // Commit atomically via noexcept swap.
    measures.swap(nextMeasures);
    concepts.swap(nextConcepts);
    conversions.swap(nextConvs);
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconBuilderImpl::addMeasure(std::string_view name, OgmrMeasureId& outId) {
    if (hasMeasureName(name)) {
        return OGMR_STATUS_ALREADY_EXISTS;
    }
    MeasureDef m(alloc);
    m.name.assign(name.data(), name.size());
    // Reserve vector space BEFORE consuming Context ID so OOM does not mutate builder.
    measures.reserve(measures.size() + 1);
    OgmrMeasureId id = OGMR_MEASURE_ID_NONE;
    if (!OgmrContextImpl::tryAllocateSymbolId(context->nextMeasureId, id)) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
    m.id = id;
    measures.push_back(std::move(m));
    outId = id;
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconBuilderImpl::addConversion(OgmrMeasureId fromId, OgmrMeasureId toId,
                                                 double rate, double loss) {
    // Sentinel 0 and scalar domain checks strictly precede existence lookups.
    if (fromId == OGMR_MEASURE_ID_NONE || toId == OGMR_MEASURE_ID_NONE ||
        !isValidConvEdgeParams(rate, loss)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (!hasMeasureId(fromId) || !hasMeasureId(toId)) {
        return OGMR_STATUS_NOT_FOUND;
    }
    conversions.push_back(RawConvEdge{fromId, toId, rate, loss});
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconBuilderImpl::addConcept(const OgmrConceptDesc& desc, OgmrConceptId& outId) {
    std::string_view name;
    if (!resolveNonEmptyStringView(desc.name, name)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (desc.paramRangeCount > 0 && desc.paramRanges == nullptr) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    for (uint32_t i = 0; i < desc.paramRangeCount; ++i) {
        if (!isValidRange(desc.paramRanges[i])) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
    }
    if (desc.measureId != OGMR_MEASURE_ID_NONE && !hasMeasureId(desc.measureId)) {
        return OGMR_STATUS_NOT_FOUND;
    }
    if (hasConceptName(name)) {
        return OGMR_STATUS_ALREADY_EXISTS;
    }

    ConceptDef c(alloc);
    c.name.assign(name.data(), name.size());
    c.boundMeasure = desc.measureId;
    c.paramRanges.reserve(desc.paramRangeCount);
    for (uint32_t i = 0; i < desc.paramRangeCount; ++i) {
        c.paramRanges.push_back(desc.paramRanges[i]);
    }
    concepts.reserve(concepts.size() + 1);
    OgmrConceptId id = OGMR_CONCEPT_ID_NONE;
    if (!OgmrContextImpl::tryAllocateSymbolId(context->nextConceptId, id)) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
    c.id = id;
    concepts.push_back(std::move(c));
    outId = id;
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconBuilderImpl::build(IntrusivePtr<OgmrLexiconImpl>& outLexicon) const {
    const auto ctxHold = context;
    const AllocState lexAlloc = alloc;
    IntrusivePtr<OgmrLexiconImpl> lex(lexAlloc.create<OgmrLexiconImpl>(lexAlloc, ctxHold));

    // Copy & sort measures strictly ascending by Context-unique OgmrMeasureId
    lex->measures = measures;
    std::sort(lex->measures.begin(), lex->measures.end(),
        [](const MeasureDef& a, const MeasureDef& b) { return a.id < b.id; });

    // Copy & sort concepts strictly ascending by Context-unique OgmrConceptId
    lex->concepts = concepts;
    std::sort(lex->concepts.begin(), lex->concepts.end(),
        [](const ConceptDef& a, const ConceptDef& b) { return a.id < b.id; });

    // Preserve raw conversions sorted deterministically for order-invariant re-import
    lex->rawConversions = conversions;
    std::sort(lex->rawConversions.begin(), lex->rawConversions.end(),
        [](const RawConvEdge& a, const RawConvEdge& b) {
            if (a.fromId != b.fromId) return a.fromId < b.fromId;
            if (a.toId != b.toId) return a.toId < b.toId;
            if (a.rate != b.rate) return a.rate < b.rate;
            return a.loss < b.loss;
        });

    const uint32_t nM = static_cast<uint32_t>(lex->measures.size());

    // Map conversions to dense indices 0..nM-1
    CoreVec<CompiledConvEdge> denseEdges{CoreAllocator<CompiledConvEdge>{alloc}};
    denseEdges.reserve(lex->rawConversions.size());
    for (const auto& re : lex->rawConversions) {
        auto uOpt = lex->findMeasureIdx(re.fromId);
        auto vOpt = lex->findMeasureIdx(re.toId);
        if (!uOpt || !vOpt || !isValidConvEdgeParams(re.rate, re.loss)) {
            return OGMR_STATUS_VALIDATION_FAILED;
        }
        denseEdges.push_back(CompiledConvEdge{*uOpt, *vOpt, re.rate, re.loss});
    }

    // Global Theorem 2 no-arbitrage check + exact Bellman-Ford Lyapunov inverse valuation
    if (!validateNoArbitrage(nM, denseEdges, alloc, lex->invVal)) {
        return OGMR_STATUS_VALIDATION_FAILED;
    }

    // Collapse parallel edges (u -> v) canonically (exact max rate, then exact min loss)
    struct BestDirectEdge {
        CompiledConvEdge edge;
        ExactPosRat exactRate;
        ExactPosRat exactRet;
    };
    CoreVec<BestDirectEdge> bestDirect{CoreAllocator<BestDirectEdge>{alloc}};
    if (nM > 0) {
        const size_t nM2 = checkedMulSize(static_cast<size_t>(nM), static_cast<size_t>(nM));
        CoreVec<std::optional<CompiledConvEdge>> directMat(
            nM2, std::nullopt,
            CoreAllocator<std::optional<CompiledConvEdge>>{alloc});
        for (const auto& e : denseEdges) {
            if (e.u == e.v) continue; // self-route is always 0-hop identity under no-arbitrage
            auto& slot = directMat[static_cast<size_t>(e.u) * nM + e.v];
            if (!slot) {
                slot = e;
            } else {
                // Exact comparison: higher rate strictly wins; exact equal rate breaks by lower loss (= higher 1 - loss)
                if (e.rate > slot->rate || (e.rate == slot->rate && e.loss < slot->loss)) {
                    slot = e;
                }
            }
        }
        for (const auto& slot : directMat) {
            if (slot) {
                bestDirect.push_back(BestDirectEdge{
                    *slot,
                    ExactPosRat::fromPositiveDouble(alloc, slot->rate),
                    ExactPosRat::fromOneMinusLoss(alloc, slot->loss)
                });
            }
        }
    }

    // Compute canonical 4-tuple lexicographic APSP for every source s in 0..nM-1
    const size_t nMRoutes = checkedMulSize(static_cast<size_t>(nM), static_cast<size_t>(nM));
    lex->routes.reserve(nMRoutes);
    for (size_t i = 0; i < nMRoutes; ++i) {
        lex->routes.emplace_back(alloc);
    }

    for (uint32_t s = 0; s < nM; ++s) {
        CoreVec<ApspCandidate> cur{CoreAllocator<ApspCandidate>{alloc}};
        cur.reserve(nM);
        for (uint32_t v = 0; v < nM; ++v) cur.emplace_back(alloc);

        cur[s].exists = true;
        cur[s].rateProd = ExactPosRat::one(alloc);
        cur[s].retentionProd = ExactPosRat::one(alloc);
        cur[s].hops = 0;
        cur[s].verts.push_back(s);

        // Synchronous DP over hop counts 1..(nM-1) -> 100% edge-order permutation invariant
        for (uint32_t step = 1; step < nM; ++step) {
            CoreVec<ApspCandidate> next = cur;
            bool changed = false;
            for (const auto& be : bestDirect) {
                const auto& e = be.edge;
                if (!cur[e.u].exists) continue;
                if (e.v == s) continue; // (s, s) is strictly 0-hop identity
                ApspCandidate cand(alloc);
                cand.exists = true;
                cand.rateProd = ExactPosRat::mul(cur[e.u].rateProd, be.exactRate);
                cand.retentionProd = ExactPosRat::mul(cur[e.u].retentionProd, be.exactRet);
                cand.hops = cur[e.u].hops + 1;
                cand.verts = cur[e.u].verts;
                cand.verts.push_back(e.v);
                cand.edges = cur[e.u].edges;
                cand.edges.push_back(e);
                if (isBetterCandidate(cand, next[e.v])) {
                    next[e.v] = std::move(cand);
                    changed = true;
                }
            }
            cur = std::move(next);
            if (!changed) break;
        }

        const ExactPosRat kOneRat = ExactPosRat::one(alloc);
        for (uint32_t t = 0; t < nM; ++t) {
            auto& dst = lex->routes[static_cast<size_t>(s) * nM + t];
            dst.exists = cur[t].exists;
            dst.exactRateProd = std::move(cur[t].rateProd);
            dst.exactRetentionProd = std::move(cur[t].retentionProd);
            dst.rateProdLtOne = dst.exists && (ExactPosRat::cmp(dst.exactRateProd, kOneRat) < 0);
            dst.rateProd = dst.exactRateProd.toDouble();
            dst.retentionProd = dst.exactRetentionProd.toDouble();
            dst.hops = cur[t].hops;
            dst.edges = std::move(cur[t].edges);
            // Cache the exact Rule 4 comparison here so edgeExitDist never
            // allocates. The exact retention is below one iff any hop loses.
            if (dst.exists && s != t) {
                dst.contractive = dst.exactRetentionProd.cmpOne() < 0 ||
                    ExactPosRat::cmp(ExactPosRat::mul(dst.exactRateProd, lex->invVal[s]),
                                     lex->invVal[t]) < 0;
            }
        }
    }

    outLexicon = std::move(lex);
    return OGMR_STATUS_OK;
}
