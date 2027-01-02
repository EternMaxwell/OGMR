#include "lexicon.hpp"
#include "compile_exact.hpp"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <optional>
#include <string_view>
#include <utility>

namespace {

using namespace ogmr::detail;

struct ApspCandidate {
    bool exists = false;
    double rateProd = 1.0;
    double retentionProd = 1.0;
    CompileRat rateExact;
    CompileRat retExact;
    uint32_t hops = 0;
    CoreVec<uint32_t> verts;
    CoreVec<CompiledConvEdge> edges;

    explicit ApspCandidate(AllocState a)
        : rateExact(CompileRat::one(a)),
          retExact(CompileRat::one(a)),
          verts(a),
          edges(a) {}
};

// Canonical 4-tuple lexicographic dominance (exact CompileRat arithmetic — zero tolerance):
// (1) max rateProd, (2) max retentionProd (= min loss), (3) min hops, (4) lex-smallest vertex sequence.
bool isBetterCandidate(const ApspCandidate& a, const ApspCandidate& b) {
    if (!a.exists) return false;
    if (!b.exists) return true;
    const int rCmp = CompileRat::cmpExact(a.rateExact, b.rateExact);
    if (rCmp != 0) return rCmp > 0;
    const int retCmp = CompileRat::cmpExact(a.retExact, b.retExact);
    if (retCmp != 0) return retCmp > 0;
    if (a.hops != b.hops) return a.hops < b.hops;
    const size_t n = std::min(a.verts.size(), b.verts.size());
    for (size_t i = 0; i < n; ++i) {
        if (a.verts[i] != b.verts[i]) return a.verts[i] < b.verts[i];
    }
    return a.verts.size() < b.verts.size();
}

// Theorem 2 global no-arbitrage check via per-SCC exact CompileRat Bellman-Ford (zero tolerance):
// Every directed cycle satisfies prod(rate / (1 - loss)) <= 1 iff there exist exact positive potentials
// invVal(m) such that invVal(u) * (rate / (1 - loss)) <= invVal(v) for every directed edge (u -> v).
bool validateNoArbitrage(uint32_t nM,
                         const CoreVec<MeasureDef>& measures,
                         const CoreVec<CompiledConvEdge>& edges,
                         AllocState a,
                         CoreVec<CompileRat>& invVal,
                         OgmrValidationError* outErr) {
    invVal.clear();
    invVal.reserve(nM);
    for (uint32_t i = 0; i < nM; ++i) invVal.push_back(CompileRat::one(a));
    if (nM == 0 || edges.empty()) return true;

    struct EdgeGain {
        uint32_t u;
        uint32_t v;
        CompileRat gain;
    };
    CoreVec<EdgeGain> gains{a};
    gains.reserve(edges.size());
    const CompileRat kOne = CompileRat::one(a);
    for (const auto& e : edges) {
        const CompileRat ret = CompileRat::oneMinusDouble(e.loss, a);
        if (!ret.isFinitePos()) return false;
        CompileRat g = CompileRat::fromDouble(e.rate, a) / ret;
        if (!g.isFinitePos()) return false;
        if (e.u == e.v && CompileRat::cmpExact(g, kOne) > 0) {
            if (outErr) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE;
                err.measureId = measures[e.u].id;
                err.toMeasureId = measures[e.v].id;
                err.value = g.toDoubleSaturated();
                *outErr = err;
            }
            return false;
        }
        gains.push_back(EdgeGain{e.u, e.v, std::move(g)});
    }

    // 1. Decompose into SCCs so isolated measures and unrelated components stay O(k * |E_scc|).
    const size_t nM2 = checkedMulSize(static_cast<size_t>(nM), static_cast<size_t>(nM));
    CoreVec<uint8_t> reach(nM2, 0u, a);
    for (const auto& eg : gains) {
        reach[static_cast<size_t>(eg.u) * nM + eg.v] = 1u;
    }
    for (uint32_t k = 0; k < nM; ++k) {
        const size_t rowK = static_cast<size_t>(k) * nM;
        for (uint32_t i = 0; i < nM; ++i) {
            const size_t rowI = static_cast<size_t>(i) * nM;
            if (!reach[rowI + k]) continue;
            for (uint32_t j = 0; j < nM; ++j) {
                reach[rowI + j] = static_cast<uint8_t>(reach[rowI + j] | reach[rowK + j]);
            }
        }
    }

    CoreVec<uint8_t> visited(nM, 0u, a);
    CoreVec<uint32_t> sccVerts{a};
    CoreVec<int32_t> inSccIdx(nM, -1, a);
    CoreVec<EdgeGain> sccEdges{a};

    for (uint32_t root = 0; root < nM; ++root) {
        if (visited[root]) continue;
        sccVerts.clear();
        for (uint32_t x = 0; x < nM; ++x) {
            const bool same = (x == root) ||
                (reach[static_cast<size_t>(root) * nM + x] && reach[static_cast<size_t>(x) * nM + root]);
            if (same) {
                visited[x] = 1u;
                inSccIdx[x] = static_cast<int32_t>(sccVerts.size());
                sccVerts.push_back(x);
            }
        }
        const uint32_t k = static_cast<uint32_t>(sccVerts.size());
        if (k <= 1u) {
            for (uint32_t x : sccVerts) inSccIdx[x] = -1;
            continue;
        }

        sccEdges.clear();
        for (const auto& eg : gains) {
            const int32_t lu = inSccIdx[eg.u];
            const int32_t lv = inSccIdx[eg.v];
            if (lu >= 0 && lv >= 0) {
                sccEdges.push_back(EdgeGain{static_cast<uint32_t>(lu), static_cast<uint32_t>(lv), eg.gain});
            }
        }

        CoreVec<CompileRat> pot{a};
        pot.reserve(k);
        for (uint32_t i = 0; i < k; ++i) pot.push_back(CompileRat::one(a));
        CoreVec<int32_t> predNode(k, -1, a);
        CoreVec<int32_t> predEdge(k, -1, a);

        for (uint32_t iter = 0; iter + 1u < k; ++iter) {
            bool updated = false;
            for (uint32_t ei = 0; ei < static_cast<uint32_t>(sccEdges.size()); ++ei) {
                const auto& eg = sccEdges[ei];
                CompileRat cand = pot[eg.u] * eg.gain;
                if (CompileRat::cmpExact(cand, pot[eg.v]) > 0) {
                    pot[eg.v] = std::move(cand);
                    predNode[eg.v] = static_cast<int32_t>(eg.u);
                    predEdge[eg.v] = static_cast<int32_t>(ei);
                    updated = true;
                }
            }
            if (!updated) break;
        }

        // Exact Bellman-Ford theorem: pass k strictly improves iff a directed cycle has product > 1.
        for (uint32_t ei = 0; ei < static_cast<uint32_t>(sccEdges.size()); ++ei) {
            const auto& eg = sccEdges[ei];
            const CompileRat cand = pot[eg.u] * eg.gain;
            if (CompileRat::cmpExact(cand, pot[eg.v]) > 0) {
                if (outErr) {
                    predNode[eg.v] = static_cast<int32_t>(eg.u);
                    predEdge[eg.v] = static_cast<int32_t>(ei);
                    uint32_t cur = eg.v;
                    bool walked = true;
                    for (uint32_t step = 0; step < k; ++step) {
                        if (predNode[cur] < 0) { walked = false; break; }
                        cur = static_cast<uint32_t>(predNode[cur]);
                    }
                    CompileRat cycleGain = CompileRat::one(a);
                    OgmrMeasureId mFrom = measures[sccVerts[eg.u]].id;
                    OgmrMeasureId mTo   = measures[sccVerts[eg.v]].id;
                    if (walked && predNode[cur] >= 0) {
                        const uint32_t start = cur;
                        mFrom = measures[sccVerts[static_cast<uint32_t>(predNode[start])]].id;
                        mTo   = measures[sccVerts[start]].id;
                        uint32_t v = start;
                        for (uint32_t step = 0; step <= k; ++step) {
                            const int32_t pe = predEdge[v];
                            const int32_t pn = predNode[v];
                            if (pe < 0 || pn < 0) break;
                            cycleGain = cycleGain * sccEdges[static_cast<uint32_t>(pe)].gain;
                            v = static_cast<uint32_t>(pn);
                            if (v == start) break;
                        }
                    } else {
                        cycleGain = cand / pot[eg.v];
                    }
                    OgmrValidationError err{};
                    err.code = OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE;
                    err.measureId = mFrom;
                    err.toMeasureId = mTo;
                    err.value = cycleGain.toDoubleSaturated();
                    *outErr = err;
                }
                return false;
            }
        }

        for (uint32_t x : sccVerts) inSccIdx[x] = -1;
    }

    // 2. Compute exact globally consistent potentials across all measures (at most nM - 1 passes).
    for (uint32_t iter = 0; iter + 1u < nM; ++iter) {
        bool updated = false;
        for (const auto& eg : gains) {
            CompileRat cand = invVal[eg.u] * eg.gain;
            if (CompileRat::cmpExact(cand, invVal[eg.v]) > 0) {
                invVal[eg.v] = std::move(cand);
                updated = true;
            }
        }
        if (!updated) break;
    }
    return true;
}

} // namespace

/* ========================================================================= */
/* OgmrLexiconImpl                                                           */
/* ========================================================================= */

OgmrLexiconImpl::~OgmrLexiconImpl() noexcept {
    if (exactData) {
        alloc.destroy(exactData);
        exactData = nullptr;
    }
}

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

OgmrStatus OgmrLexiconImpl::findMeasure(std::string_view name, OgmrMeasureId& outId) const noexcept {
    outId = OGMR_MEASURE_ID_NONE;
    if (name.empty()) return OGMR_STATUS_INVALID_ARGUMENT;
    for (const auto& m : measures) {
        if (std::string_view{m.name} == name) {
            outId = m.id;
            return OGMR_STATUS_OK;
        }
    }
    return OGMR_STATUS_NOT_FOUND;
}

OgmrStatus OgmrLexiconImpl::findConcept(std::string_view name, OgmrConceptId& outId) const noexcept {
    outId = OGMR_CONCEPT_ID_NONE;
    if (name.empty()) return OGMR_STATUS_INVALID_ARGUMENT;
    for (const auto& c : concepts) {
        if (std::string_view{c.name} == name) {
            outId = c.id;
            return OGMR_STATUS_OK;
        }
    }
    return OGMR_STATUS_NOT_FOUND;
}

OgmrStatus OgmrLexiconImpl::getMeasureAt(uint32_t index, OgmrMeasureInfo& outInfo) const noexcept {
    outInfo = OgmrMeasureInfo{};
    if (index >= measures.size()) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto& m = measures[index];
    outInfo.id   = m.id;
    outInfo.name = OgmrStringView{m.name.empty() ? nullptr : m.name.data(), m.name.size()};
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconImpl::getMeasureInfo(OgmrMeasureId id, OgmrMeasureInfo& outInfo) const noexcept {
    outInfo = OgmrMeasureInfo{};
    if (id == OGMR_MEASURE_ID_NONE) return OGMR_STATUS_INVALID_ARGUMENT;
    auto idx = findMeasureIdx(id);
    if (!idx) return OGMR_STATUS_NOT_FOUND;
    return getMeasureAt(*idx, outInfo);
}

OgmrStatus OgmrLexiconImpl::getConceptAt(uint32_t index, OgmrConceptInfo& outInfo) const noexcept {
    outInfo = OgmrConceptInfo{};
    if (index >= concepts.size()) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto& c  = concepts[index];
    const auto& pv = conceptParamViews[index];
    outInfo.id                  = c.id;
    outInfo.allowedMeasureCount = static_cast<uint32_t>(c.allowedMeasures.size());
    outInfo.name                = OgmrStringView{c.name.empty() ? nullptr : c.name.data(), c.name.size()};
    outInfo.allowedMeasures     = c.allowedMeasures.empty() ? nullptr : c.allowedMeasures.data();
    outInfo.paramCount          = static_cast<uint32_t>(c.params.size());
    outInfo.params              = pv.empty() ? nullptr : pv.data();
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconImpl::getConceptInfo(OgmrConceptId id, OgmrConceptInfo& outInfo) const noexcept {
    outInfo = OgmrConceptInfo{};
    if (id == OGMR_CONCEPT_ID_NONE) return OGMR_STATUS_INVALID_ARGUMENT;
    auto idx = findConceptIdx(id);
    if (!idx) return OGMR_STATUS_NOT_FOUND;
    return getConceptAt(*idx, outInfo);
}

OgmrStatus OgmrLexiconImpl::getConversionAt(uint32_t index, OgmrConversionInfo& outInfo) const noexcept {
    outInfo = OgmrConversionInfo{};
    if (index >= rawConversions.size()) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto& e = rawConversions[index];
    outInfo.fromMeasureId = e.fromId;
    outInfo.toMeasureId   = e.toId;
    outInfo.rate          = e.rate;
    outInfo.loss          = e.loss;
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconImpl::getConversionRoute(OgmrMeasureId fromId, OgmrMeasureId toId,
                                               OgmrConversionRoute& outRoute) const noexcept {
    outRoute = OgmrConversionRoute{};
    if (fromId == OGMR_MEASURE_ID_NONE || toId == OGMR_MEASURE_ID_NONE) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    auto uOpt = findMeasureIdx(fromId);
    auto vOpt = findMeasureIdx(toId);
    if (!uOpt || !vOpt) return OGMR_STATUS_NOT_FOUND;
    if (*uOpt == *vOpt) {
        outRoute = OgmrConversionRoute{OGMR_TRUE, 0u, 1.0, 1.0};
        return OGMR_STATUS_OK;
    }
    const auto* r = getRoute(*uOpt, *vOpt);
    if (!r) {
        outRoute = OgmrConversionRoute{OGMR_FALSE, 0u, 0.0, 0.0};
        return OGMR_STATUS_OK;
    }
    outRoute = OgmrConversionRoute{OGMR_TRUE, r->hops, r->rateProd, r->retentionProd};
    return OGMR_STATUS_OK;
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
    lastError = OgmrValidationError{};
    if (src.context.get() != context.get()) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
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

    CoreVec<MeasureDef> nextMeasures = measures;
    CoreVec<ConceptDef> nextConcepts = concepts;
    CoreVec<RawConvEdge> nextConvs = conversions;

    for (const auto& sm : src.measures) {
        bool exists = false;
        for (const auto& dm : nextMeasures) {
            if (dm.id == sm.id) { exists = true; break; }
        }
        if (!exists) nextMeasures.push_back(sm);
    }
    for (const auto& sc : src.concepts) {
        bool exists = false;
        for (const auto& dc : nextConcepts) {
            if (dc.id == sc.id) { exists = true; break; }
        }
        if (!exists) nextConcepts.push_back(sc);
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
        if (!dup) nextConvs.push_back(se);
    }

    measures.swap(nextMeasures);
    concepts.swap(nextConcepts);
    conversions.swap(nextConvs);
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconBuilderImpl::addMeasure(std::string_view name, OgmrMeasureId& outId) {
    lastError = OgmrValidationError{};
    if (name.empty()) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (hasMeasureName(name)) {
        return OGMR_STATUS_ALREADY_EXISTS;
    }
    MeasureDef m(alloc);
    m.name.assign(name.data(), name.size());
    measures.reserve(measures.size() + 1);
    OgmrMeasureId id = OGMR_MEASURE_ID_NONE;
    if (!context->tryAllocateMeasureId(id)) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
    m.id = id;
    measures.push_back(std::move(m));
    outId = id;
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconBuilderImpl::addConversion(OgmrMeasureId fromId, OgmrMeasureId toId,
                                                 double rate, double loss) {
    lastError = OgmrValidationError{};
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
    lastError = OgmrValidationError{};
    std::string_view name;
    if (!resolveNonEmptyStringView(desc.name, name)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if ((desc.allowedMeasureCount > 0u && desc.allowedMeasures == nullptr) ||
        (desc.paramCount > 0u && desc.params == nullptr)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    for (uint32_t i = 0u; i < desc.allowedMeasureCount; ++i) {
        const OgmrMeasureId mid = desc.allowedMeasures[i];
        if (mid == OGMR_MEASURE_ID_NONE) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        for (uint32_t j = 0u; j < i; ++j) {
            if (desc.allowedMeasures[j] == mid) {
                return OGMR_STATUS_INVALID_ARGUMENT;
            }
        }
    }
    auto viewOfValidated = [](OgmrStringView v) noexcept -> std::string_view {
        if (v.length == OGMR_STRLEN) return std::string_view{v.data, std::strlen(v.data)};
        return (v.length == 0u) ? std::string_view{} : std::string_view{v.data, v.length};
    };
    for (uint32_t i = 0u; i < desc.paramCount; ++i) {
        if (!isValidRange(desc.params[i].range)) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        std::string_view pname;
        if (!resolveOptionalStringView(desc.params[i].name, pname)) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (!pname.empty()) {
            for (uint32_t j = 0u; j < i; ++j) {
                if (viewOfValidated(desc.params[j].name) == pname) {
                    return OGMR_STATUS_INVALID_ARGUMENT;
                }
            }
        }
    }
    for (uint32_t i = 0u; i < desc.allowedMeasureCount; ++i) {
        if (!hasMeasureId(desc.allowedMeasures[i])) {
            return OGMR_STATUS_NOT_FOUND;
        }
    }
    if (hasConceptName(name)) {
        return OGMR_STATUS_ALREADY_EXISTS;
    }

    ConceptDef c(alloc);
    c.name.assign(name.data(), name.size());
    c.allowedMeasures.reserve(desc.allowedMeasureCount);
    for (uint32_t i = 0u; i < desc.allowedMeasureCount; ++i) {
        c.allowedMeasures.push_back(desc.allowedMeasures[i]);
    }
    c.params.reserve(desc.paramCount);
    for (uint32_t i = 0u; i < desc.paramCount; ++i) {
        ParamDef pd(alloc);
        const std::string_view pname = viewOfValidated(desc.params[i].name);
        if (!pname.empty()) {
            pd.name.assign(pname.data(), pname.size());
        }
        pd.range = desc.params[i].range;
        c.params.push_back(std::move(pd));
    }
    concepts.reserve(concepts.size() + 1u);
    OgmrConceptId id = OGMR_CONCEPT_ID_NONE;
    if (!context->tryAllocateConceptId(id)) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
    c.id = id;
    concepts.push_back(std::move(c));
    outId = id;
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrLexiconBuilderImpl::build(IntrusivePtr<OgmrLexiconImpl>& outLexicon) const {
    lastError = OgmrValidationError{};
    const auto ctxHold = context;
    const AllocState lexAlloc = alloc;
    IntrusivePtr<OgmrLexiconImpl> lex(lexAlloc.create<OgmrLexiconImpl>(lexAlloc, ctxHold));

    lex->measures = measures;
    std::sort(lex->measures.begin(), lex->measures.end(),
        [](const MeasureDef& a, const MeasureDef& b) { return a.id < b.id; });

    lex->concepts = concepts;
    std::sort(lex->concepts.begin(), lex->concepts.end(),
        [](const ConceptDef& a, const ConceptDef& b) { return a.id < b.id; });
    for (const auto& c : lex->concepts) {
        for (OgmrMeasureId mid : c.allowedMeasures) {
            if (!lex->findMeasureIdx(mid)) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
                err.measureId = mid;
                err.conceptId = c.id;
                lastError = err;
                return OGMR_STATUS_VALIDATION_FAILED;
            }
        }
    }

    lex->rawConversions = conversions;
    std::sort(lex->rawConversions.begin(), lex->rawConversions.end(),
        [](const RawConvEdge& a, const RawConvEdge& b) {
            if (a.fromId != b.fromId) return a.fromId < b.fromId;
            if (a.toId != b.toId) return a.toId < b.toId;
            if (a.rate != b.rate) return a.rate < b.rate;
            return a.loss < b.loss;
        });

    const uint32_t nM = static_cast<uint32_t>(lex->measures.size());

    CoreVec<CompiledConvEdge> denseEdges{alloc};
    denseEdges.reserve(lex->rawConversions.size());
    for (const auto& re : lex->rawConversions) {
        auto uOpt = lex->findMeasureIdx(re.fromId);
        auto vOpt = lex->findMeasureIdx(re.toId);
        if (!uOpt || !vOpt) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
            err.measureId = !uOpt ? re.fromId : re.toId;
            err.toMeasureId = re.toId;
            lastError = err;
            return OGMR_STATUS_VALIDATION_FAILED;
        }
        if (!isValidConvEdgeParams(re.rate, re.loss)) {
            return OGMR_STATUS_VALIDATION_FAILED;
        }
        denseEdges.push_back(CompiledConvEdge{*uOpt, *vOpt, re.rate, re.loss});
    }

    lex->exactData = lexAlloc.create<LexiconExactData>(lexAlloc);
    OgmrValidationError arbErr{};
    if (!validateNoArbitrage(nM, lex->measures, denseEdges, lexAlloc, lex->exactData->invVal, &arbErr)) {
        lastError = arbErr;
        return OGMR_STATUS_VALIDATION_FAILED;
    }

    struct DirectEdgeInfo {
        CompiledConvEdge edge;
        CompileRat rateExact;
        CompileRat retExact;
    };
    CoreVec<DirectEdgeInfo> bestDirect{alloc};
    if (nM > 0) {
        const size_t nM2 = checkedMulSize(static_cast<size_t>(nM), static_cast<size_t>(nM));
        CoreVec<std::optional<CompiledConvEdge>> directMat(nM2, std::nullopt, alloc);
        for (const auto& e : denseEdges) {
            if (e.u == e.v) continue;
            auto& slot = directMat[static_cast<size_t>(e.u) * nM + e.v];
            if (!slot || e.rate > slot->rate || (e.rate == slot->rate && e.loss < slot->loss)) {
                slot = e;
            }
        }
        for (const auto& slot : directMat) {
            if (slot) {
                bestDirect.push_back(DirectEdgeInfo{
                    *slot,
                    CompileRat::fromDouble(slot->rate, alloc),
                    CompileRat::oneMinusDouble(slot->loss, alloc)
                });
            }
        }
    }

    const size_t nMRoutes = checkedMulSize(static_cast<size_t>(nM), static_cast<size_t>(nM));
    lex->routes.reserve(nMRoutes);
    lex->exactData->routeRates.reserve(nMRoutes);
    for (size_t i = 0; i < nMRoutes; ++i) {
        lex->routes.emplace_back(alloc);
        lex->exactData->routeRates.push_back(CompileRat::zero(lexAlloc));
    }

    for (uint32_t s = 0; s < nM; ++s) {
        CoreVec<ApspCandidate> cur{alloc};
        cur.reserve(nM);
        for (uint32_t v = 0; v < nM; ++v) cur.emplace_back(alloc);

        cur[s].exists = true;
        cur[s].rateProd = 1.0;
        cur[s].retentionProd = 1.0;
        cur[s].rateExact = CompileRat::one(alloc);
        cur[s].retExact  = CompileRat::one(alloc);
        cur[s].hops = 0;
        cur[s].verts.push_back(s);

        for (uint32_t step = 1; step < nM; ++step) {
            CoreVec<ApspCandidate> next = cur;
            bool changed = false;
            for (const auto& de : bestDirect) {
                const auto& e = de.edge;
                if (!cur[e.u].exists || e.v == s) continue;
                ApspCandidate cand(alloc);
                cand.exists = true;
                cand.rateExact = cur[e.u].rateExact * de.rateExact;
                cand.retExact  = cur[e.u].retExact * de.retExact;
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

        for (uint32_t t = 0; t < nM; ++t) {
            const size_t flat = static_cast<size_t>(s) * nM + t;
            auto& dst = lex->routes[flat];
            dst.exists = cur[t].exists;
            if (cur[t].exists) {
                dst.rateScaled = cur[t].rateExact.toScaledPos();
                dst.retentionScaled = cur[t].retExact.toScaledPos();
                dst.rateProd = dst.rateScaled.toDoubleSaturated();
                dst.retentionProd = dst.retentionScaled.toDoubleSaturated();
                dst.hops = cur[t].hops;
                dst.edges = std::move(cur[t].edges);
                lex->exactData->routeRates[flat] = std::move(cur[t].rateExact);
            }
        }
    }

    lex->conceptParamViews.reserve(lex->concepts.size());
    for (const auto& c : lex->concepts) {
        CoreVec<OgmrParamDesc> pv{lexAlloc};
        pv.reserve(c.params.size());
        for (const auto& p : c.params) {
            pv.push_back(OgmrParamDesc{
                OgmrStringView{p.name.empty() ? nullptr : p.name.data(), p.name.size()},
                p.range
            });
        }
        lex->conceptParamViews.push_back(std::move(pv));
    }

    lastError = OgmrValidationError{};
    outLexicon = std::move(lex);
    return OGMR_STATUS_OK;
}
