#include "graph.hpp"
#include "compile_exact.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <tuple>
#include <utility>

namespace {

using namespace ogmr::detail;

constexpr double kInf = std::numeric_limits<double>::infinity();

inline OgmrInstanceId instanceOf(const CoreVec<NodeOrigin>* origins, uint32_t v) noexcept {
    return origins ? (*origins)[v].instanceId : OGMR_INSTANCE_ID_NONE;
}

inline OgmrExitKind exitKindFromSlot(size_t slot) noexcept {
    switch (slot) {
        case 1u: return OGMR_EXIT_KIND_FLOW;
        case 2u: return OGMR_EXIT_KIND_MATCH;
        case 3u: return OGMR_EXIT_KIND_REST;
        default: return OGMR_EXIT_KIND_NONE;
    }
}

int exitKindCode(OgmrExitKind ex) noexcept {
    switch (ex) {
        case OGMR_EXIT_KIND_NONE:  return 0;
        case OGMR_EXIT_KIND_FLOW:  return 1;
        case OGMR_EXIT_KIND_MATCH: return 2;
        case OGMR_EXIT_KIND_REST:  return 3;
        default:                   return 0;
    }
}

void warshallReach(uint32_t n, CoreVec<uint8_t>& reach) noexcept {
    for (uint32_t k = 0; k < n; ++k) {
        const size_t rowK = static_cast<size_t>(k) * n;
        bool anyK = false;
        for (uint32_t j = 0; j < n; ++j) {
            if (reach[rowK + j]) { anyK = true; break; }
        }
        if (!anyK) continue;
        for (uint32_t i = 0; i < n; ++i) {
            const size_t rowI = static_cast<size_t>(i) * n;
            if (!reach[rowI + k]) continue;
            for (uint32_t j = 0; j < n; ++j) {
                reach[rowI + j] = static_cast<uint8_t>(reach[rowI + j] | reach[rowK + j]);
            }
        }
    }
}

// Cold-path exact CompileRat helpers (zero tolerance; ABI saturation only at final materialization).
inline const CompileRat* getExactRouteRate(const OgmrLexiconImpl& lex, uint32_t fromIdx, uint32_t toIdx) noexcept {
    if (!lex.getRoute(fromIdx, toIdx) || !lex.exactData) return nullptr;
    const uint32_t nM = static_cast<uint32_t>(lex.measures.size());
    return &lex.exactData->routeRates[static_cast<size_t>(fromIdx) * nM + toIdx];
}

// Tier 2 authoring-to-Core 1-ULP downward weight projection for a single (node, exit) group:
// Given positive-weight edge indices `groupEdges` whose exact rational sum `curSum` satisfies
// 1 < curSum <= 1 + n * 2^-52 (n = groupEdges.size()), deterministically snap compiled edge
// weights downward by 1 ULP (largest current weight first, tie-breaking by smallest edge index,
// keeping every snapped weight strictly > 0.0) until sum(CompileRat::fromDouble(w'_i)) <= 1.
bool projectExitGroupWeights(const CoreVec<uint32_t>& groupEdges,
                             const CompileRat& curSum,
                             CoreVec<SurfaceEdge>& projectedEdges,
                             AllocState alloc) {
    const size_t n = groupEdges.size();
    if (n == 0u) return true;
    const CompileRat kOne = CompileRat::one(alloc);
    auto excessOpt = curSum.sub(kOne);
    if (!excessOpt) return true;
    CompileRat excess = std::move(*excessOpt);

    struct WeightItem {
        uint64_t bits;
        uint32_t edgeIdx;
    };
    CoreVec<WeightItem> items(alloc);
    items.reserve(n);
    for (uint32_t ei : groupEdges) {
        const double w = projectedEdges[ei].weight;
        if (!(w > 0.0) || !std::isfinite(w)) return false;
        items.push_back(WeightItem{std::bit_cast<uint64_t>(w), ei});
    }
    std::sort(items.begin(), items.end(), [](const WeightItem& a, const WeightItem& b) noexcept {
        if (a.bits != b.bits) return a.bits > b.bits;
        return a.edgeIdx < b.edgeIdx;
    });

    constexpr uint64_t kMantMask = (1ull << 52u) - 1ull;
    constexpr uint64_t kMinNormalBits = 1ull << 52u;
    auto binFloorOf = [](uint64_t curBits) noexcept -> uint64_t {
        if (curBits <= kMinNormalBits) return 1ull;
        if ((curBits & kMantMask) != 0ull) return curBits & ~kMantMask;
        return curBits - kMinNormalBits;
    };

    size_t m = 1u;
    uint64_t curBits = items[0].bits;
    while (m < n && items[m].bits == curBits) ++m;

    while (!excess.isZero()) {
        if (curBits <= 1ull) return false;
        const uint64_t nextBits = (m < n) ? items[m].bits : 1ull;
        const uint64_t targetBits = std::max(nextBits, binFloorOf(curBits));
        const uint64_t maxRounds = curBits - targetBits;
        if (maxRounds == 0ull) return false;

        const double hiD = std::bit_cast<double>(curBits);
        const double loD = std::bit_cast<double>(curBits - 1ull);
        const double stepVal = hiD - loD;
        if (!(stepVal > 0.0)) return false;
        const CompileRat stepRat = CompileRat::fromDouble(stepVal, alloc);

        const CompileUInt totalStepsCap = CompileUInt::mul(
            CompileUInt::fromU64(static_cast<uint64_t>(m), alloc),
            CompileUInt::fromU64(maxRounds, alloc));
        const CompileRat maxShed = CompileRat::normalize(
            totalStepsCap, CompileUInt::one(alloc), stepRat.exp2);

        if (CompileRat::cmpExact(excess, maxShed) > 0) {
            auto remOpt = excess.sub(maxShed);
            if (!remOpt) return false;
            excess = std::move(*remOpt);
            curBits = targetBits;
            while (m < n && items[m].bits == curBits) ++m;
            continue;
        }

        // Exact K = ceil(excess / stepRat), where stepRat = 2^(stepRat.exp2).
        const int64_t shift = excess.exp2 - stepRat.exp2;
        CompileUInt numA = (shift > 0)
            ? CompileUInt::shlBits(excess.num, static_cast<uint64_t>(shift))
            : excess.num;
        CompileUInt denB = (shift < 0)
            ? CompileUInt::shlBits(excess.den, static_cast<uint64_t>(-shift))
            : excess.den;
        auto [qSteps, rSteps] = CompileUInt::divMod(numA, denB);
        CompileUInt kSteps = rSteps.isZero()
            ? std::move(qSteps)
            : CompileUInt::add(qSteps, CompileUInt::one(alloc));

        const CompileUInt mU = CompileUInt::fromU64(static_cast<uint64_t>(m), alloc);
        auto [fullRoundsU, remStepsU] = CompileUInt::divMod(kSteps, mU);
        const uint64_t fullRounds = fullRoundsU.toU64();
        const size_t remSteps = static_cast<size_t>(remStepsU.toU64());
        if (fullRounds > maxRounds || remSteps >= m) return false;

        const uint64_t finalBits = curBits - fullRounds;
        if (finalBits < 1ull || (remSteps > 0u && finalBits <= 1ull)) return false;

        if (remSteps > 0u) {
            std::nth_element(
                items.begin(),
                items.begin() + static_cast<std::ptrdiff_t>(remSteps),
                items.begin() + static_cast<std::ptrdiff_t>(m),
                [](const WeightItem& a, const WeightItem& b) noexcept {
                    return a.edgeIdx < b.edgeIdx;
                });
        }
        for (size_t j = 0u; j < m; ++j) {
            const uint64_t newBits = (j < remSteps) ? (finalBits - 1ull) : finalBits;
            projectedEdges[items[j].edgeIdx].weight = std::bit_cast<double>(newBits);
        }
        return true;
    }
    return true;
}

// Perron-Frobenius Rule 4 check over all B = +INFINITY, w > 0 edges
// from pure internal nodes (.router / .lif) and FLOW exits of world-action nodes.
// Normalized edge gain is w * rate(u -> v) * invVal[u] / invVal[v] in exact CompileRat.
bool validateRule4ZeroLatencyCycles(const OgmrLexiconImpl& lex,
                                    const CoreVec<SurfaceNode>& nodes,
                                    const CoreVec<uint32_t>& nodeMeasureIdx,
                                    const CoreVec<SurfaceEdge>& edges,
                                    AllocState alloc,
                                    const CoreVec<NodeOrigin>* origins,
                                    OgmrValidationError* outErr) {
    const uint32_t nV = static_cast<uint32_t>(nodes.size());
    CoreVec<const SurfaceEdge*> zeroEdges(alloc);
    for (const auto& e : edges) {
        if (!isInfPositive(e.bandwidth) || !(e.weight > 0.0)) continue;
        const bool isAction = (nodes[e.fromNode].conceptId != OGMR_CONCEPT_ID_NONE);
        if (isAction && e.exitKind != OGMR_EXIT_KIND_FLOW) continue;
        zeroEdges.push_back(&e);
    }
    if (zeroEdges.empty()) return true;

    const size_t nV2 = checkedMulSize(static_cast<size_t>(nV), static_cast<size_t>(nV));
    CoreVec<uint8_t> reach(nV2, 0u, alloc);
    for (const auto* e : zeroEdges) {
        reach[static_cast<size_t>(e->fromNode) * nV + e->toNode] = 1u;
    }
    warshallReach(nV, reach);

    const CompileRat kOne = CompileRat::one(alloc);
    CoreVec<uint8_t> visited(nV, 0u, alloc);
    for (uint32_t u = 0; u < nV; ++u) {
        const auto inComponent = [&](uint32_t x) noexcept {
            return reach[static_cast<size_t>(u) * nV + x] && reach[static_cast<size_t>(x) * nV + u];
        };
        if (visited[u] || !inComponent(u)) continue;
        bool anyLtOne = false;
        for (uint32_t x = 0; x < nV; ++x) {
            if (!inComponent(x)) continue;
            visited[x] = 1u;
            const uint32_t mu = nodeMeasureIdx[x];
            CompileRat rowSum = CompileRat::zero(alloc);
            for (const auto* e : zeroEdges) {
                if (e->fromNode != x || !inComponent(e->toNode)) continue;
                const uint32_t mv = nodeMeasureIdx[e->toNode];
                const CompileRat wR = CompileRat::fromDouble(e->weight, alloc);
                if (mu == mv) {
                    rowSum = rowSum + wR;
                } else {
                    const CompileRat* rateR = getExactRouteRate(lex, mu, mv);
                    if (!rateR || !lex.exactData) {
                        if (outErr) {
                            OgmrValidationError err{};
                            err.code = OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION;
                            err.instanceId = instanceOf(origins, x);
                            err.nodeId = static_cast<OgmrNodeId>(x + 1u);
                            err.exitKind = e->exitKind;
                            err.measureId = nodes[x].measureId;
                            err.toMeasureId = nodes[e->toNode].measureId;
                            *outErr = err;
                        }
                        return false;
                    }
                    const CompileRat term = (wR * (*rateR) * lex.exactData->invVal[mu]) / lex.exactData->invVal[mv];
                    rowSum = rowSum + term;
                }
            }
            const int cmp = CompileRat::cmpExact(rowSum, kOne);
            if (cmp > 0) {
                if (outErr) {
                    OgmrValidationError err{};
                    err.code = OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE;
                    err.instanceId = instanceOf(origins, x);
                    err.nodeId = static_cast<OgmrNodeId>(x + 1u);
                    err.value = rowSum.toDoubleSaturated();
                    *outErr = err;
                }
                return false;
            }
            if (cmp < 0) anyLtOne = true;
        }
        if (!anyLtOne) {
            if (outErr) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE;
                err.instanceId = instanceOf(origins, u);
                err.nodeId = static_cast<OgmrNodeId>(u + 1u);
                err.value = 1.0;
                *outErr = err;
            }
            return false;
        }
    }
    return true;
}

bool validateFlowGraph(const OgmrLexiconImpl& lex,
                       const CoreVec<SurfaceNode>& nodes,
                       const CoreVec<SurfaceEdge>& edges,
                       AllocState alloc,
                       CoreVec<uint32_t>& outMeasureIdx,
                       CoreVec<std::optional<uint32_t>>& outConceptIdx,
                       CoreVec<uint32_t>& outInDeg,
                       CoreVec<SurfaceEdge>& outProjectedEdges,
                       bool& outHasAutoIn,
                       const CoreVec<NodeOrigin>* origins,
                       OgmrValidationError* outErr) {
    if (outErr) *outErr = OgmrValidationError{};
    outHasAutoIn = false;
    const uint32_t nV = static_cast<uint32_t>(nodes.size());
    if (nV == 0) {
        if (outErr) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_EMPTY_GRAPH;
            *outErr = err;
        }
        return false;
    }

    outMeasureIdx.assign(nV, 0u);
    outConceptIdx.assign(nV, std::nullopt);
    outInDeg.assign(nV, 0u);

    for (uint32_t v = 0; v < nV; ++v) {
        const auto& nd = nodes[v];
        const OgmrInstanceId instId = instanceOf(origins, v);
        const OgmrNodeId nodeId = static_cast<OgmrNodeId>(v + 1u);
        if (!isValidNodeBasic(nd.threshold, nd.leak)) return false;
        auto mOpt = lex.findMeasureIdx(nd.measureId);
        if (!mOpt) {
            if (outErr) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
                err.instanceId = instId;
                err.nodeId = nodeId;
                err.measureId = nd.measureId;
                err.conceptId = nd.conceptId;
                *outErr = err;
            }
            return false;
        }
        outMeasureIdx[v] = *mOpt;

        if (nd.conceptId != OGMR_CONCEPT_ID_NONE) {
            auto cOpt = lex.findConceptIdx(nd.conceptId);
            if (!cOpt) {
                if (outErr) {
                    OgmrValidationError err{};
                    err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT;
                    err.instanceId = instId;
                    err.nodeId = nodeId;
                    err.measureId = nd.measureId;
                    err.conceptId = nd.conceptId;
                    *outErr = err;
                }
                return false;
            }
            outConceptIdx[v] = *cOpt;
            const auto& cdef = lex.concepts[*cOpt];
            if (!cdef.acceptsMeasure(nd.measureId)) {
                if (outErr) {
                    OgmrValidationError err{};
                    err.code = OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE;
                    err.instanceId = instId;
                    err.nodeId = nodeId;
                    err.measureId = nd.measureId;
                    err.conceptId = nd.conceptId;
                    *outErr = err;
                }
                return false;
            }
            if (nd.params.size() != cdef.params.size()) {
                if (outErr) {
                    OgmrValidationError err{};
                    err.code = OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT;
                    err.instanceId = instId;
                    err.nodeId = nodeId;
                    err.conceptId = nd.conceptId;
                    err.value = static_cast<double>(nd.params.size());
                    *outErr = err;
                }
                return false;
            }
            for (double p : nd.params) {
                if (!std::isfinite(p)) return false;
            }
        } else {
            if (!nd.params.empty()) {
                if (outErr) {
                    OgmrValidationError err{};
                    err.code = OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT;
                    err.instanceId = instId;
                    err.nodeId = nodeId;
                    err.conceptId = OGMR_CONCEPT_ID_NONE;
                    err.value = static_cast<double>(nd.params.size());
                    *outErr = err;
                }
                return false;
            }
        }
    }

    CoreVec<CompileRat> outSum{alloc};
    const size_t nSumSlots = checkedMulSize(static_cast<size_t>(nV), 4u);
    outSum.reserve(nSumSlots);
    for (size_t i = 0; i < nSumSlots; ++i) outSum.push_back(CompileRat::zero(alloc));
    CoreVec<uint32_t> posCount(nSumSlots, 0u, alloc);

    for (const auto& e : edges) {
        if (e.fromNode >= nV || e.toNode >= nV) return false;
        if (!isValidInternalBandwidth(e.bandwidth)) return false;
        if (!isValidChannelWeight(e.weight)) return false;
        const OgmrInstanceId fromInstId = instanceOf(origins, e.fromNode);
        const OgmrNodeId fromNodeId = static_cast<OgmrNodeId>(e.fromNode + 1u);
        if (!isValidChannelExit(nodes[e.fromNode].conceptId, e.exitKind)) {
            if (outErr) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND;
                err.instanceId = fromInstId;
                err.nodeId = fromNodeId;
                err.exitKind = e.exitKind;
                *outErr = err;
            }
            return false;
        }
        if (!lex.getRoute(outMeasureIdx[e.fromNode], outMeasureIdx[e.toNode])) {
            if (outErr) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION;
                err.instanceId = fromInstId;
                err.nodeId = fromNodeId;
                err.exitKind = e.exitKind;
                err.measureId = nodes[e.fromNode].measureId;
                err.toMeasureId = nodes[e.toNode].measureId;
                *outErr = err;
            }
            return false;
        }

        if (outInDeg[e.toNode] == UINT32_MAX) return false;
        ++outInDeg[e.toNode];
        if (e.weight > 0.0) {
            const size_t slot = static_cast<size_t>(e.fromNode) * 4u + static_cast<size_t>(exitKindCode(e.exitKind));
            ++posCount[slot];
            outSum[slot] = outSum[slot] + CompileRat::fromDouble(e.weight, alloc);
        }
    }

    outProjectedEdges = edges;
    const CompileRat kOne = CompileRat::one(alloc);
    CoreVec<uint32_t> groupEdges{alloc};
    auto checkAndProjectSlot = [&](uint32_t v, size_t exSlot) -> bool {
        const size_t slot = static_cast<size_t>(v) * 4u + exSlot;
        if (CompileRat::cmpExact(outSum[slot], kOne) <= 0) return true;

        const uint32_t nPos = posCount[slot];
        const CompileRat tol = CompileRat::normalize(
            CompileUInt::fromU64(static_cast<uint64_t>(nPos), alloc),
            CompileUInt::one(alloc), -52);
        const CompileRat maxAllowed = kOne + tol;
        if (CompileRat::cmpExact(outSum[slot], maxAllowed) > 0) {
            if (outErr) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW;
                err.instanceId = instanceOf(origins, v);
                err.nodeId = static_cast<OgmrNodeId>(v + 1u);
                err.exitKind = exitKindFromSlot(exSlot);
                err.value = outSum[slot].toDoubleSaturated();
                *outErr = err;
            }
            return false;
        }

        groupEdges.clear();
        groupEdges.reserve(nPos);
        for (uint32_t ei = 0u; ei < static_cast<uint32_t>(edges.size()); ++ei) {
            const auto& e = edges[ei];
            if (e.fromNode == v &&
                static_cast<size_t>(exitKindCode(e.exitKind)) == exSlot &&
                e.weight > 0.0) {
                groupEdges.push_back(ei);
            }
        }
        if (!projectExitGroupWeights(groupEdges, outSum[slot], outProjectedEdges, alloc)) {
            if (outErr) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW;
                err.instanceId = instanceOf(origins, v);
                err.nodeId = static_cast<OgmrNodeId>(v + 1u);
                err.exitKind = exitKindFromSlot(exSlot);
                err.value = outSum[slot].toDoubleSaturated();
                *outErr = err;
            }
            return false;
        }
        return true;
    };

    for (uint32_t v = 0; v < nV; ++v) {
        if (nodes[v].conceptId != OGMR_CONCEPT_ID_NONE) {
            if (!checkAndProjectSlot(v, 1u) ||
                !checkAndProjectSlot(v, 2u) ||
                !checkAndProjectSlot(v, 3u)) {
                return false;
            }
        } else {
            if (!checkAndProjectSlot(v, 0u)) return false;
            if (outInDeg[v] == 0u) outHasAutoIn = true;
        }
    }

    return validateRule4ZeroLatencyCycles(
        lex, nodes, outMeasureIdx, outProjectedEdges, alloc, origins, outErr);
}

CoreVec<uint32_t> computeCanonicalAutoInNodes(const OgmrLexiconImpl& lex,
                                              const CoreVec<SurfaceNode>& nodes,
                                              const CoreVec<uint32_t>& nodeMeasureIdx,
                                              const CoreVec<std::optional<uint32_t>>& nodeConceptIdx,
                                              const CoreVec<SurfaceEdge>& edges,
                                              const CoreVec<uint32_t>& inDeg,
                                              AllocState alloc) {
    const uint32_t nV = static_cast<uint32_t>(nodes.size());

    CoreVec<CoreVec<double>> localEnc{alloc};
    localEnc.reserve(nV);
    for (uint32_t v = 0; v < nV; ++v) {
        CoreVec<double> enc{alloc};
        enc.push_back(static_cast<double>(nodeMeasureIdx[v]));
        enc.push_back(nodeConceptIdx[v] ? static_cast<double>(*nodeConceptIdx[v]) + 1.0 : 0.0);
        enc.push_back(nodes[v].threshold);
        enc.push_back(nodes[v].leak);
        if (nodeConceptIdx[v]) {
            const auto& cdef = lex.concepts[*nodeConceptIdx[v]];
            for (size_t i = 0; i < cdef.params.size(); ++i) {
                const double rawP = (i < nodes[v].params.size()) ? nodes[v].params[i] : 0.0;
                enc.push_back(clampToRange(cdef.params[i].range, rawP));
            }
        }
        localEnc.push_back(std::move(enc));
    }

    CoreVec<uint32_t> order(nV, 0u, alloc);
    CoreVec<uint32_t> rank(nV, 0u, alloc);
    auto localLess = [&](uint32_t a, uint32_t b) noexcept {
        return std::lexicographical_compare(
            localEnc[a].begin(), localEnc[a].end(),
            localEnc[b].begin(), localEnc[b].end());
    };
    for (uint32_t v = 0; v < nV; ++v) order[v] = v;
    std::sort(order.begin(), order.end(), localLess);
    uint32_t curRank = 0;
    for (uint32_t i = 0; i < nV; ++i) {
        if (i > 0 && localLess(order[i - 1], order[i])) ++curRank;
        rank[order[i]] = curRank;
    }

    CoreVec<CoreVec<uint32_t>> posOut{alloc};
    posOut.reserve(nV);
    for (uint32_t v = 0; v < nV; ++v) posOut.emplace_back(alloc);
    for (uint32_t ei = 0; ei < static_cast<uint32_t>(edges.size()); ++ei) {
        if (edges[ei].weight > 0.0) posOut[edges[ei].fromNode].push_back(ei);
    }

    const auto edgeCode = [&](uint32_t ei) noexcept {
        const auto& e = edges[ei];
        return std::tuple{exitKindCode(e.exitKind), e.weight, std::isfinite(e.bandwidth),
                          e.bandwidth, rank[e.toNode]};
    };
    const auto edgeLess = [&](uint32_t a, uint32_t b) noexcept { return edgeCode(a) < edgeCode(b); };
    const auto childrenLess = [&](uint32_t a, uint32_t b) noexcept {
        return std::lexicographical_compare(posOut[a].begin(), posOut[a].end(),
                                            posOut[b].begin(), posOut[b].end(), edgeLess);
    };

    CoreVec<uint32_t> nextRank(nV, 0u, alloc);
    for (uint32_t round = 0; round < nV; ++round) {
        uint32_t r = 0;
        for (uint32_t begin = 0; begin < nV;) {
            uint32_t end = begin + 1;
            while (end < nV && rank[order[end]] == rank[order[begin]]) ++end;
            auto first = order.begin() + begin;
            auto last = order.begin() + end;
            auto nonempty = std::partition(first, last, [&](uint32_t v) { return posOut[v].empty(); });
            if (last - nonempty > 1) {
                for (auto it = nonempty; it != last; ++it) {
                    auto& out = posOut[*it];
                    std::sort(out.begin(), out.end(), edgeLess);
                }
                std::sort(nonempty, last, childrenLess);
            }
            for (uint32_t i = begin; i < end; ++i) {
                if (i && (i == begin || childrenLess(order[i - 1], order[i]))) ++r;
                nextRank[order[i]] = r;
            }
            begin = end;
        }
        rank.swap(nextRank);
        if (r == curRank) break;
        curRank = r;
    }

    CoreVec<uint32_t> autoIn{alloc};
    for (uint32_t v = 0; v < nV; ++v) {
        if (nodes[v].conceptId == OGMR_CONCEPT_ID_NONE && inDeg[v] == 0u) {
            autoIn.push_back(v);
        }
    }
    std::sort(autoIn.begin(), autoIn.end(), [&](uint32_t a, uint32_t b) noexcept {
        if (rank[a] != rank[b]) return rank[a] < rank[b];
        return a < b;
    });
    return autoIn;
}

CompileRat sumIncomingSupplyCap(const OgmrLexiconImpl& lex,
                                const CoreVec<CoreEdge>& edges,
                                const CoreVec<CompileRat>& exactWeights,
                                const CoreVec<uint32_t>& incoming,
                                const CoreVec<uint32_t>& slotMeasure,
                                const CoreVec<CompileRat>& cur,
                                uint32_t dstSlot,
                                AllocState alloc,
                                bool* anyActiveOut = nullptr) {
    bool anyActive = false;
    CompileRat acc = CompileRat::zero(alloc);
    for (uint32_t ei : incoming) {
        const auto& ce = edges[ei];
        const CompileRat& wR = exactWeights[ei];
        if (wR.isZero()) continue;
        anyActive = true;
        const CompileRat bR = CompileRat::fromDouble(ce.bandwidth, alloc);
        const CompileRat srcShare = CompileRat::minVal(bR, wR * cur[ce.fromNode]);
        const CompileRat* rateR = getExactRouteRate(lex, slotMeasure[ce.fromNode], slotMeasure[dstSlot]);
        const CompileRat converted = rateR ? ((*rateR) * srcShare) : CompileRat::inf(alloc);
        acc = acc + converted;
    }
    if (anyActiveOut) *anyActiveOut = anyActive;
    return acc;
}

CoreVec<CompileRat> computeDrainCap(const OgmrLexiconImpl& lex,
                                    const OgmrGraphImpl& cg,
                                    const CoreVec<CompileRat>& exactWeights,
                                    const CoreVec<uint32_t>& slotMeasure,
                                    const CoreVec<uint8_t>& isRouterSlot,
                                    const CoreVec<uint8_t>& isWorldOutSlot,
                                    AllocState alloc) {
    const uint32_t nCV = cg.nCV;
    auto evalDrainStep = [&](const CoreVec<CompileRat>& cur, CoreVec<CompileRat>& out) -> bool {
        bool changed = false;
        for (uint32_t u = 0; u < nCV; ++u) {
            CompileRat acc = CompileRat::inf(alloc);
            for (uint32_t ei : cg.outEdgeIndices[u]) {
                const auto& ce = cg.edges[ei];
                const CompileRat& wR = exactWeights[ei];
                if (wR.isZero()) continue;
                if (isWorldOutSlot[u] && ce.exitKind != OGMR_EXIT_KIND_FLOW) continue;
                CompileRat downCap = CompileRat::inf(alloc);
                if (isRouterSlot[ce.toNode]) {
                    if (const CompileRat* rateR = getExactRouteRate(lex, slotMeasure[u], slotMeasure[ce.toNode])) {
                        downCap = cur[ce.toNode] / (*rateR);
                    }
                }
                const CompileRat effEdge = CompileRat::minVal(CompileRat::fromDouble(ce.bandwidth, alloc), downCap);
                const CompileRat edgeCap = effEdge / wR;
                acc = CompileRat::minVal(acc, edgeCap);
            }
            if (!changed && CompileRat::cmpExact(acc, cur[u]) != 0) changed = true;
            out[u] = std::move(acc);
        }
        return changed;
    };

    CoreVec<CompileRat> drainCur{alloc};
    CoreVec<CompileRat> drainNext{alloc};
    drainCur.reserve(nCV);
    drainNext.reserve(nCV);
    for (uint32_t u = 0; u < nCV; ++u) {
        drainCur.push_back(CompileRat::inf(alloc));
        drainNext.push_back(CompileRat::inf(alloc));
    }
    bool drainConverged = false;
    for (uint32_t step = 0; step < nCV; ++step) {
        const bool chg = evalDrainStep(drainCur, drainNext);
        drainCur.swap(drainNext);
        if (!chg) {
            drainConverged = true;
            break;
        }
    }
    if (!drainConverged && evalDrainStep(drainCur, drainNext)) {
        CoreVec<uint8_t> amp(nCV, 0u, alloc);
        for (uint32_t u = 0; u < nCV; ++u) {
            if (CompileRat::cmpExact(drainNext[u], drainCur[u]) != 0) amp[u] = 1u;
        }
        for (uint32_t step = 0; step < nCV; ++step) {
            bool ampChanged = false;
            for (uint32_t u = 0; u < nCV; ++u) {
                if (amp[u]) continue;
                for (uint32_t ei : cg.outEdgeIndices[u]) {
                    const auto& ce = cg.edges[ei];
                    if (exactWeights[ei].isZero()) continue;
                    if (isWorldOutSlot[u] && ce.exitKind != OGMR_EXIT_KIND_FLOW) continue;
                    if (isRouterSlot[ce.toNode] && amp[ce.toNode] &&
                        lex.getRoute(slotMeasure[u], slotMeasure[ce.toNode]) != nullptr) {
                        amp[u] = 1u;
                        ampChanged = true;
                        break;
                    }
                }
            }
            if (!ampChanged) break;
        }
        for (uint32_t u = 0; u < nCV; ++u) {
            if (amp[u]) drainCur[u] = CompileRat::zero(alloc);
        }
    }
    return drainCur;
}

// Exact positive-form M-matrix elimination for (I - A) x = b (A >= 0, b >= 0) in CompileRat:
// 100% node-order-invariant, zero rounding error, zero pivot cutoff, sparse zero-skip.
bool trySolveExactMMatrix(size_t k, CoreVec<CompileRat>& matA, CoreVec<CompileRat>& rhs, AllocState alloc) {
    const CompileRat kOne = CompileRat::one(alloc);
    CoreVec<CompileRat> pivs{alloc};
    pivs.reserve(k);
    for (size_t i = 0; i < k; ++i) pivs.push_back(CompileRat::zero(alloc));
    for (size_t i = 0; i < k; ++i) {
        auto pivOpt = kOne.sub(matA[i * k + i]);
        if (!pivOpt || !pivOpt->isFinitePos()) return false;
        const CompileRat piv = std::move(*pivOpt);
        pivs[i] = piv;
        for (size_t r = i + 1; r < k; ++r) {
            if (matA[r * k + i].isZero()) continue;
            const CompileRat factor = matA[r * k + i] / piv;
            matA[r * k + i] = CompileRat::zero(alloc);
            for (size_t c = i + 1; c < k; ++c) {
                if (!matA[i * k + c].isZero()) {
                    matA[r * k + c] = matA[r * k + c] + (factor * matA[i * k + c]);
                }
            }
            if (!rhs[i].isZero()) {
                rhs[r] = rhs[r] + (factor * rhs[i]);
            }
        }
    }
    for (size_t i = k; i-- > 0;) {
        CompileRat acc = rhs[i];
        for (size_t c = i + 1; c < k; ++c) {
            if (!matA[i * k + c].isZero() && !rhs[c].isZero()) {
                acc = acc + (matA[i * k + c] * rhs[c]);
            }
        }
        CompileRat x = acc / pivs[i];
        if (x.isInf) return false;
        rhs[i] = std::move(x);
    }
    return true;
}

CoreVec<CompileRat> computeSupplyCap(const OgmrLexiconImpl& lex,
                                     const OgmrGraphImpl& cg,
                                     const CoreVec<CompileRat>& exactWeights,
                                     const CoreVec<CoreVec<uint32_t>>& inEdgeIndices,
                                     const CoreVec<uint32_t>& slotMeasure,
                                     const CoreVec<uint8_t>& isRouterSlot,
                                     const CoreVec<uint8_t>& isEntrySlot,
                                     AllocState alloc) {
    const uint32_t nCV = cg.nCV;
    CoreVec<uint32_t> activeRouters{alloc};
    CoreVec<int32_t> routerToActiveIdx(nCV, -1, alloc);
    for (uint32_t u = 0; u < nCV; ++u) {
        if (!isRouterSlot[u] || isEntrySlot[u]) continue;
        bool hasActiveIn = false;
        for (uint32_t ei : inEdgeIndices[u]) {
            if (!exactWeights[ei].isZero()) { hasActiveIn = true; break; }
        }
        if (hasActiveIn) {
            routerToActiveIdx[u] = static_cast<int32_t>(activeRouters.size());
            activeRouters.push_back(u);
        }
    }

    CoreVec<CompileRat> supCur{alloc};
    supCur.reserve(nCV);
    for (uint32_t u = 0; u < nCV; ++u) supCur.push_back(CompileRat::inf(alloc));
    if (activeRouters.empty()) return supCur;

    auto evalSupplyStep = [&](const CoreVec<CompileRat>& cur, CoreVec<CompileRat>& out) -> bool {
        bool changed = false;
        for (uint32_t u : activeRouters) {
            CompileRat acc = sumIncomingSupplyCap(
                lex, cg.edges, exactWeights, inEdgeIndices[u], slotMeasure, cur, u, alloc);
            if (!changed && CompileRat::cmpExact(acc, cur[u]) != 0) changed = true;
            out[u] = std::move(acc);
        }
        return changed;
    };

    const size_t m = activeRouters.size();
    const bool acyclic = [&] {
        CoreVec<uint8_t> reach(checkedMulSize(m, m), 0u, alloc);
        for (uint32_t ei = 0; ei < static_cast<uint32_t>(cg.edges.size()); ++ei) {
            const auto& ce = cg.edges[ei];
            const int32_t i = routerToActiveIdx[ce.fromNode];
            const int32_t j = routerToActiveIdx[ce.toNode];
            if (!exactWeights[ei].isZero() && i >= 0 && j >= 0) {
                reach[static_cast<size_t>(i) * m + static_cast<size_t>(j)] = 1u;
            }
        }
        warshallReach(static_cast<uint32_t>(m), reach);
        for (size_t i = 0; i < m; ++i) {
            if (reach[i * m + i]) return false;
        }
        return true;
    }();

    CoreVec<CompileRat> supNext{alloc};
    supNext.reserve(nCV);
    for (uint32_t u = 0; u < nCV; ++u) supNext.push_back(CompileRat::inf(alloc));
    if (acyclic) {
        for (size_t step = 0; step <= m; ++step) {
            const bool chg = evalSupplyStep(supCur, supNext);
            supCur.swap(supNext);
            if (!chg) return supCur;
        }
        return supCur;
    }

    // Howard Policy Iteration with SCC-topological exact CompileRat M-matrix solve.
    struct PolicyRow {
        bool infInit = false;
        CompileRat bVal;
        CoreVec<std::pair<size_t, CompileRat>> aRow;
        explicit PolicyRow(AllocState a) : bVal(CompileRat::zero(a)), aRow(a) {}
    };

    const size_t maxPolicySteps = checkedAddSize(checkedMulSize(cg.edges.size(), 2u), 16u);
    CoreVec<CompileRat> supVerify{alloc};
    supVerify.reserve(nCV);
    for (uint32_t u = 0; u < nCV; ++u) supVerify.push_back(CompileRat::inf(alloc));

    for (size_t step = 0; step < maxPolicySteps; ++step) {
        CoreVec<PolicyRow> rows{alloc};
        rows.reserve(m);
        for (size_t i = 0; i < m; ++i) {
            const uint32_t u = activeRouters[i];
            PolicyRow pr(alloc);
            for (uint32_t ei : inEdgeIndices[u]) {
                const auto& ce = cg.edges[ei];
                const CompileRat& wR = exactWeights[ei];
                if (wR.isZero()) continue;
                const CompileRat* rateR = getExactRouteRate(lex, slotMeasure[ce.fromNode], slotMeasure[u]);
                if (!rateR) { pr.infInit = true; break; }
                const CompileRat aE = (*rateR) * wR;
                const CompileRat cE = (*rateR) * CompileRat::fromDouble(ce.bandwidth, alloc);
                bool useCap = false;
                if (!cE.isInf) {
                    const CompileRat flowCap = aE * supCur[ce.fromNode];
                    useCap = supCur[ce.fromNode].isInf || (CompileRat::cmpExact(cE, flowCap) <= 0);
                }
                if (useCap) {
                    pr.bVal = pr.bVal + cE;
                    if (pr.bVal.isInf) { pr.infInit = true; break; }
                } else {
                    const int32_t j = routerToActiveIdx[ce.fromNode];
                    if (j < 0) pr.infInit = true;
                    else pr.aRow.emplace_back(static_cast<size_t>(j), aE);
                }
            }
            rows.push_back(std::move(pr));
        }

        CoreVec<uint8_t> inf0(m, 0u, alloc);
        for (size_t i = 0; i < m; ++i) inf0[i] = rows[i].infInit ? 1u : 0u;
        for (size_t iter = 0; iter < m; ++iter) {
            bool chg = false;
            for (size_t i = 0; i < m; ++i) {
                if (inf0[i]) continue;
                for (const auto& [j, coef] : rows[i].aRow) {
                    if (!coef.isZero() && inf0[j]) { inf0[i] = 1u; chg = true; break; }
                }
            }
            if (!chg) break;
        }

        const size_t m2 = checkedMulSize(m, m);
        CoreVec<CompileRat> matA{alloc};
        matA.reserve(m2);
        for (size_t i = 0; i < m2; ++i) matA.push_back(CompileRat::zero(alloc));
        for (size_t i = 0; i < m; ++i) {
            for (const auto& [j, coef] : rows[i].aRow) {
                matA[i * m + j] = matA[i * m + j] + coef;
            }
        }
        CoreVec<uint8_t> reach(m2, 0u, alloc);
        for (size_t p = 0; p < m; ++p) {
            if (inf0[p]) continue;
            for (size_t i = 0; i < m; ++i) {
                if (!inf0[i] && !matA[i * m + p].isZero()) reach[p * m + i] = 1u;
            }
        }
        warshallReach(static_cast<uint32_t>(m), reach);

        struct SccGroup {
            size_t rank = 0;
            CoreVec<size_t> members;
            explicit SccGroup(AllocState a) : members(a) {}
        };
        CoreVec<SccGroup> sccs{alloc};
        for (size_t i = 0; i < m; ++i) {
            if (inf0[i]) continue;
            SccGroup g(alloc);
            bool isRep = true;
            for (size_t j = 0; j < m; ++j) {
                if (i == j || (reach[i * m + j] && reach[j * m + i])) {
                    if (j < i) { isRep = false; break; }
                    g.members.push_back(j);
                }
            }
            if (!isRep) continue;
            size_t strictAnc = 0;
            for (size_t p = 0; p < m; ++p) {
                if (reach[p * m + i] && !reach[i * m + p]) ++strictAnc;
            }
            g.rank = strictAnc;
            sccs.push_back(std::move(g));
        }
        std::sort(sccs.begin(), sccs.end(), [](const SccGroup& a, const SccGroup& b) noexcept {
            if (a.rank != b.rank) return a.rank < b.rank;
            return (a.members.empty() ? 0u : a.members[0]) < (b.members.empty() ? 0u : b.members[0]);
        });

        CoreVec<uint8_t> stInf = inf0;
        CoreVec<CompileRat> stVal{alloc};
        stVal.reserve(m);
        for (size_t i = 0; i < m; ++i) stVal.push_back(CompileRat::zero(alloc));

        for (const auto& scc : sccs) {
            const size_t kLen = scc.members.size();
            CoreVec<uint8_t> inScc(m, 0u, alloc);
            for (size_t idx : scc.members) inScc[idx] = 1u;

            bool anyInfUp = false;
            for (size_t idx : scc.members) {
                for (const auto& [p, coef] : rows[idx].aRow) {
                    if (!inScc[p] && !coef.isZero() && stInf[p]) { anyInfUp = true; break; }
                }
                if (anyInfUp) break;
            }
            if (anyInfUp) {
                for (size_t idx : scc.members) { stInf[idx] = 1u; stVal[idx] = CompileRat::zero(alloc); }
                continue;
            }

            const size_t k2 = checkedMulSize(kLen, kLen);
            CoreVec<CompileRat> subA{alloc};
            subA.reserve(k2);
            for (size_t i = 0; i < k2; ++i) subA.push_back(CompileRat::zero(alloc));
            CoreVec<CompileRat> rhs{alloc};
            rhs.reserve(kLen);
            for (size_t r = 0; r < kLen; ++r) {
                const size_t uIdx = scc.members[r];
                CompileRat b = rows[uIdx].bVal;
                for (const auto& [p, coef] : rows[uIdx].aRow) {
                    if (!inScc[p] && !coef.isZero() && !stVal[p].isZero()) {
                        b = b + (coef * stVal[p]);
                    }
                }
                rhs.push_back(std::move(b));
                for (size_t c = 0; c < kLen; ++c) {
                    subA[r * kLen + c] = matA[uIdx * m + scc.members[c]];
                }
            }

            if (trySolveExactMMatrix(kLen, subA, rhs, alloc)) {
                for (size_t r = 0; r < kLen; ++r) {
                    stInf[scc.members[r]] = 0u;
                    stVal[scc.members[r]] = std::move(rhs[r]);
                }
            } else {
                bool allPrevFin = true, allZeroRhs = true;
                for (size_t r = 0; r < kLen; ++r) {
                    if (supCur[activeRouters[scc.members[r]]].isInf) allPrevFin = false;
                    if (!rhs[r].isZero()) allZeroRhs = false;
                }
                for (size_t idx : scc.members) {
                    if (allPrevFin && allZeroRhs) {
                        stInf[idx] = 0u;
                        stVal[idx] = supCur[activeRouters[idx]];
                    } else {
                        stInf[idx] = 1u;
                        stVal[idx] = CompileRat::zero(alloc);
                    }
                }
            }
        }

        bool anyChanged = false;
        for (uint32_t u = 0; u < nCV; ++u) supNext[u] = CompileRat::inf(alloc);
        for (size_t i = 0; i < m; ++i) {
            const uint32_t u = activeRouters[i];
            supNext[u] = stInf[i] ? CompileRat::inf(alloc) : stVal[i];
            if (!anyChanged && CompileRat::cmpExact(supNext[u], supCur[u]) != 0) anyChanged = true;
        }
        supCur.swap(supNext);
        if (!anyChanged && !evalSupplyStep(supCur, supVerify)) break;
    }
    return supCur;
}

void populateWorldOutNode(CoreNode& cn, const SurfaceNode& nd, const ConceptDef& cdef, double topoB) {
    cn.kind      = CoreNodeKind::WorldOut;
    cn.conceptId = nd.conceptId;
    cn.topoB     = topoB;
    cn.clampedParams.reserve(cdef.params.size());
    for (size_t i = 0; i < cdef.params.size(); ++i) {
        const double rawP = (i < nd.params.size()) ? nd.params[i] : 0.0;
        cn.clampedParams.push_back(clampToRange(cdef.params[i].range, rawP));
    }
}

enum class ZeroLatencySource { QuantumCutoff, BlockedReentry };

// Both sources include MATCH and REST. Only rejection history can survive a
// LIF firing, including the synthetic LIF -> WorldOut step of a split concept.
CoreVec<uint8_t> zeroLatencyRequirements(const OgmrGraphImpl& graph, ZeroLatencySource source) {
    const bool rejection = source == ZeroLatencySource::BlockedReentry;
    const auto zeroStep = [&](const CoreEdge& e) noexcept {
        return isInfPositive(e.bandwidth) && e.weight > 0.0 &&
               (rejection || (graph.nodes[e.fromNode].kind != CoreNodeKind::Lif &&
                              graph.nodes[e.toNode].kind != CoreNodeKind::Lif));
    };

    // Iterative Tarjan keeps even a long chain on the Context allocator.
    struct Vertex {
        uint32_t index = 0;
        uint32_t low = 0;
        size_t nextEdge = 0;
        bool onStack = false;
        bool selfLoop = false;
    };
    const auto n = graph.nCV;
    CoreVec<Vertex> vertices(n, Vertex{}, graph.alloc);
    CoreVec<uint8_t> reached(n, 0u, graph.alloc);
    CoreVec<uint32_t> path(graph.alloc), active(graph.alloc);
    path.reserve(n);
    active.reserve(n);
    uint32_t counter = 0;
    const auto discover = [&](uint32_t u) {
        auto& state = vertices[u];
        state.index = state.low = ++counter;
        state.onStack = true;
        path.push_back(u);
        active.push_back(u);
    };
    for (uint32_t root = 0; root < n; ++root) {
        if (vertices[root].index) continue;
        discover(root);
        while (!path.empty()) {
            const uint32_t u = path.back();
            auto& state = vertices[u];
            const auto& outgoing = graph.outEdgeIndices[u];
            if (state.nextEdge < outgoing.size()) {
                const auto& edge = graph.edges[outgoing[state.nextEdge++]];
                if (!zeroStep(edge)) continue;
                const uint32_t w = edge.toNode;
                if (u == w) state.selfLoop = true;
                if (!vertices[w].index) {
                    discover(w);
                } else if (vertices[w].onStack) {
                    state.low = std::min(state.low, vertices[w].index);
                }
                continue;
            }

            if (state.low == state.index) {
                const bool cyclic = state.selfLoop || active.back() != u;
                for (;;) {
                    const uint32_t w = active.back();
                    active.pop_back();
                    vertices[w].onStack = false;
                    if (cyclic && (!rejection || graph.nodes[w].kind == CoreNodeKind::WorldOut)) {
                        reached[w] = 1u;
                    }
                    if (w == u) break;
                }
            }
            path.pop_back();
            if (!path.empty()) {
                auto& parent = vertices[path.back()];
                parent.low = std::min(parent.low, state.low);
            }
        }
    }

    // Source 4b requires the rejected concept itself to lie on a cycle.
    if (rejection) return reached;

    // Source 4a also covers downstream vertices up to, but excluding, LIFs.
    for (uint32_t u = 0; u < n; ++u) {
        if (reached[u]) path.push_back(u);
    }
    while (!path.empty()) {
        const uint32_t u = path.back();
        path.pop_back();
        for (uint32_t ei : graph.outEdgeIndices[u]) {
            const auto& edge = graph.edges[ei];
            if (!zeroStep(edge) || reached[edge.toNode]) continue;
            reached[edge.toNode] = 1u;
            path.push_back(edge.toNode);
        }
    }
    return reached;
}

void compileOutNoneRequirements(OgmrGraphImpl& graph) {
    const auto& lex = *graph.lexicon;
    const uint32_t n = graph.getNodeCount();
    const auto reached = zeroLatencyRequirements(graph, ZeroLatencySource::QuantumCutoff);
    const auto conceptInRejectionCycle = zeroLatencyRequirements(graph, ZeroLatencySource::BlockedReentry);

    // Group authored channels by source without reordering them. Core merging
    // can otherwise put a later positive channel at an earlier zero-weight slot.
    CoreVec<uint32_t> first(n, UINT32_MAX, graph.alloc);
    CoreVec<uint32_t> next(graph.getChannelCount(), UINT32_MAX, graph.alloc);
    for (uint32_t i = graph.getChannelCount(); i-- > 0u;) {
        const auto& edge = graph.authoredEdges[i];
        if (edge.weight > 0.0) next[i] = std::exchange(first[edge.fromNode], i);
    }

    CoreVec<uint32_t> lastOwner(lex.measures.size(), UINT32_MAX, graph.alloc);
    CoreVec<OgmrMeasureId> intermediate(graph.alloc);
    for (uint32_t v = 0; v < n; ++v) {
        const auto& node = graph.authoredNodes[v];
        const uint32_t worldOutSlot = node.threshold > 0.0 ? n + v : v;
        const auto& full = graph.exitFullSplit[worldOutSlot];
        const bool incomplete = node.conceptId ? (!full[1] || !full[2]) : !graph.outFullSplit[v];
        // Both Core slots belong to v and carry its measure, including the
        // separate WorldOut slot of a thresholded concept.
        bool own = incomplete || node.threshold > 0.0 || node.leak > 0.0 ||
                   reached[v] || reached[n + v] || conceptInRejectionCycle[worldOutSlot];
        const uint32_t from = graph.nodes[v].measureIdx;
        intermediate.clear();
        for (uint32_t i = first[v]; i != UINT32_MAX; i = next[i]) {
            const uint32_t to = graph.nodes[graph.authoredEdges[i].toNode].measureIdx;
            if (from == to) continue;
            // validateFlowGraph already checked the route for every channel.
            const auto& route = *lex.getRoute(from, to);
            for (const auto& hop : route.edges) {
                if (!(hop.loss > 0.0)) continue;
                if (hop.u == from) {
                    own = true;
                } else if (lastOwner[hop.u] != v) {
                    lastOwner[hop.u] = v;
                    intermediate.push_back(lex.measures[hop.u].id);
                }
            }
        }
        const auto record = [&](OgmrMeasureId measure) {
            graph.outNoneRequirements.push_back(
                OutNoneRequirement{v, graph.authoredNodeOrigins[v].instanceId, v + 1u, measure});
        };
        if (own) record(node.measureId);
        for (OgmrMeasureId m : intermediate) record(m);
    }
}

OgmrStatus validateAndBuildGraph(const IntrusivePtr<OgmrLexiconImpl>& lexPtr,
                                 const CoreVec<SurfaceNode>& authoredNodes,
                                 const CoreVec<NodeOrigin>& authoredNodeOrigins,
                                 const CoreVec<SurfaceEdge>& authoredEdges,
                                 const CoreVec<OgmrInstanceId>& authoredEdgeOrigins,
                                 const CoreVec<CoreString>& localNodeNames,
                                 const CoreVec<GraphInstanceRecord>& instances,
                                 AllocState alloc,
                                 IntrusivePtr<OgmrGraphImpl>& outGraph,
                                 OgmrValidationError* outErr) {
    const auto& lex = *lexPtr;
    CoreVec<uint32_t> nodeMeasureIdx{alloc};
    CoreVec<std::optional<uint32_t>> nodeConceptIdx{alloc};
    CoreVec<uint32_t> inDeg{alloc};
    CoreVec<SurfaceEdge> projectedEdges{alloc};

    if (authoredNodes.empty()) {
        if (outErr) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_EMPTY_GRAPH;
            *outErr = err;
        }
        return OGMR_STATUS_VALIDATION_FAILED;
    }
    if (authoredNodes.size() > UINT32_MAX / 2u ||
        authoredEdges.size() > static_cast<size_t>(UINT32_MAX) - authoredNodes.size()) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }

    bool hasAutoIn = false;
    if (!validateFlowGraph(lex, authoredNodes, authoredEdges, alloc,
                           nodeMeasureIdx, nodeConceptIdx, inDeg, projectedEdges,
                           hasAutoIn, &authoredNodeOrigins, outErr)) {
        return OGMR_STATUS_VALIDATION_FAILED;
    }

    const auto lexHold = lexPtr;
    const AllocState graphAlloc = alloc;
    IntrusivePtr<OgmrGraphImpl> cg(graphAlloc.create<OgmrGraphImpl>(graphAlloc, lexHold));

    // Retain lossless authored surface, provenance, JSON local names, and child instance DAG.
    cg->authoredNodes = authoredNodes;
    cg->authoredNodeOrigins = authoredNodeOrigins;
    cg->authoredEdges = authoredEdges;
    cg->authoredEdgeOrigins = authoredEdgeOrigins;
    cg->localNodeNames = localNodeNames;
    cg->instances = instances;

    if (!hasAutoIn) {
        // Non-empty 0-entry reusable subgraph: valid Graph asset with compiled Core IR omitted.
        outGraph = std::move(cg);
        return OGMR_STATUS_OK;
    }

    const uint32_t nV = static_cast<uint32_t>(authoredNodes.size());
    const uint32_t nCV = 2u * nV;
    const auto& nodes = authoredNodes;

    auto isSplit = [&](uint32_t v) noexcept {
        return nodes[v].conceptId != OGMR_CONCEPT_ID_NONE && nodes[v].threshold > 0.0;
    };
    auto entrySlot = [&](uint32_t v) noexcept { return v; };
    auto outSlot = [&](uint32_t v) noexcept { return isSplit(v) ? (nV + v) : v; };

    CoreVec<uint32_t> canonIn = computeCanonicalAutoInNodes(
        lex, nodes, nodeMeasureIdx, nodeConceptIdx, projectedEdges, inDeg, alloc);

    CoreVec<uint32_t> slotMeasure(nCV, 0u, alloc);
    CoreVec<uint8_t> isRouterSlot(nCV, 0u, alloc);
    CoreVec<uint8_t> isWorldOutSlot(nCV, 0u, alloc);
    CoreVec<uint8_t> isEntrySlot(nCV, 0u, alloc);

    for (uint32_t v = 0; v < nV; ++v) {
        const bool hasConcept = (nodes[v].conceptId != OGMR_CONCEPT_ID_NONE);
        const bool hasThresh  = (nodes[v].threshold > 0.0);
        slotMeasure[v]      = nodeMeasureIdx[v];
        slotMeasure[nV + v] = nodeMeasureIdx[v];
        isRouterSlot[v]     = (!hasConcept && !hasThresh) ? 1u : 0u;
        isWorldOutSlot[v]   = (hasConcept && !hasThresh) ? 1u : 0u;
        const bool sp       = hasConcept && hasThresh;
        isRouterSlot[nV + v]   = sp ? 0u : 1u;
        isWorldOutSlot[nV + v] = sp ? 1u : 0u;
    }
    for (uint32_t v : canonIn) isEntrySlot[v] = 1u;

    cg->nCV = nCV;

    cg->outEdgeIndices.reserve(nCV);
    cg->exitEdgeIndices.reserve(nCV);
    CoreVec<CoreVec<uint32_t>> inEdgeIndices{alloc};
    inEdgeIndices.reserve(nCV);
    for (uint32_t u = 0; u < nCV; ++u) {
        cg->outEdgeIndices.emplace_back(alloc);
        cg->exitEdgeIndices.push_back(std::array<CoreVec<uint32_t>, 3>{
            CoreVec<uint32_t>{alloc}, CoreVec<uint32_t>{alloc}, CoreVec<uint32_t>{alloc}
        });
        inEdgeIndices.emplace_back(alloc);
    }

    cg->edges.reserve(projectedEdges.size() + nV);
    CoreVec<CompileRat> exactEdgeWeights{alloc};
    exactEdgeWeights.reserve(projectedEdges.size() + nV);
    uint32_t nextEid = 0;
    auto appendCoreEdge = [&](uint32_t fromSlot, uint32_t toSlot, OgmrExitKind ex,
                              double weight, double bandwidth) {
        const uint32_t id = nextEid++;
        CompileRat ew = CompileRat::fromDouble(weight, alloc);
        const ScaledPos sw = ScaledPos::fromDouble(weight);
        cg->edges.push_back(CoreEdge{id, fromSlot, toSlot, ex, weight, sw, bandwidth});
        exactEdgeWeights.push_back(std::move(ew));
        cg->outEdgeIndices[fromSlot].push_back(id);
        if (ex == OGMR_EXIT_KIND_FLOW) cg->exitEdgeIndices[fromSlot][0].push_back(id);
        else if (ex == OGMR_EXIT_KIND_MATCH) cg->exitEdgeIndices[fromSlot][1].push_back(id);
        else if (ex == OGMR_EXIT_KIND_REST) cg->exitEdgeIndices[fromSlot][2].push_back(id);
        inEdgeIndices[toSlot].push_back(id);
    };
    auto addOrMergeInfEdge = [&](uint32_t fromSlot, uint32_t toSlot, OgmrExitKind ex,
                                 double weight, double bandwidth) {
        if (isInfPositive(bandwidth)) {
            for (uint32_t ei : cg->outEdgeIndices[fromSlot]) {
                auto& ce = cg->edges[ei];
                if (ce.toNode == toSlot && ce.exitKind == ex && isInfPositive(ce.bandwidth)) {
                    exactEdgeWeights[ei] = exactEdgeWeights[ei] + CompileRat::fromDouble(weight, alloc);
                    ce.weight = exactEdgeWeights[ei].toDoubleSaturated();
                    ce.exactWeight = exactEdgeWeights[ei].toScaledPos();
                    return;
                }
            }
        }
        appendCoreEdge(fromSlot, toSlot, ex, weight, bandwidth);
    };
    for (const auto& e : projectedEdges) {
        addOrMergeInfEdge(outSlot(e.fromNode), entrySlot(e.toNode), e.exitKind, e.weight, e.bandwidth);
    }
    for (uint32_t v = 0; v < nV; ++v) {
        if (isSplit(v)) {
            appendCoreEdge(entrySlot(v), outSlot(v), OGMR_EXIT_KIND_NONE, 1.0, kInf);
        }
    }

    // Precompute exact compile-time full-split flags (exact weight sum == 1)
    // and complement weights (1 - sum exactWeight) for zero-alloc O(1) runtime lookup.
    const CompileRat kOneExact = CompileRat::one(alloc);
    cg->outFullSplit.assign(nCV, 0u);
    cg->exitFullSplit.assign(nCV, std::array<uint8_t, 3>{0u, 0u, 0u});
    cg->outRemWeight.assign(nCV, ScaledPos::one());
    cg->exitRemWeight.assign(nCV, std::array<ScaledPos, 3>{ScaledPos::one(), ScaledPos::one(), ScaledPos::one()});
    size_t maxDeg = 0u;
    for (uint32_t u = 0; u < nCV; ++u) {
        if (cg->outEdgeIndices[u].size() > maxDeg) maxDeg = cg->outEdgeIndices[u].size();
        for (size_t ex = 0; ex < 3u; ++ex) {
            if (cg->exitEdgeIndices[u][ex].size() > maxDeg) maxDeg = cg->exitEdgeIndices[u][ex].size();
        }
    }
    cg->maxOutDegree = static_cast<uint32_t>(maxDeg);
    CoreVec<ScaledPos> sumScratch(alloc);
    if (maxDeg > 64u) {
        sumScratch.resize(maxDeg, ScaledPos::zero());
    }
    ScaledPos* scratchPtr = sumScratch.empty() ? nullptr : sumScratch.data();
    const size_t scratchCap = sumScratch.size();

    for (uint32_t u = 0; u < nCV; ++u) {
        CompileRat sumOut = CompileRat::zero(alloc);
        for (uint32_t ei : cg->outEdgeIndices[u]) sumOut = sumOut + exactEdgeWeights[ei];
        cg->outFullSplit[u] = (CompileRat::cmpExact(sumOut, kOneExact) >= 0) ? 1u : 0u;
        if (cg->outFullSplit[u] != 0u) {
            cg->outRemWeight[u] = ScaledPos::zero();
        } else {
            const auto& outE = cg->outEdgeIndices[u];
            cg->outRemWeight[u] = ScaledPos::subSumExactOrderedDown(
                ScaledPos::one(), outE.size(),
                [&](size_t i) noexcept { return cg->edges[outE[i]].exactWeight; },
                scratchPtr, scratchCap);
        }
        for (size_t ex = 0; ex < 3u; ++ex) {
            const auto& exE = cg->exitEdgeIndices[u][ex];
            CompileRat sumEx = CompileRat::zero(alloc);
            for (uint32_t ei : exE) sumEx = sumEx + exactEdgeWeights[ei];
            cg->exitFullSplit[u][ex] = (CompileRat::cmpExact(sumEx, kOneExact) >= 0) ? 1u : 0u;
            if (cg->exitFullSplit[u][ex] != 0u) {
                cg->exitRemWeight[u][ex] = ScaledPos::zero();
            } else {
                cg->exitRemWeight[u][ex] = ScaledPos::subSumExactOrderedDown(
                    ScaledPos::one(), exE.size(),
                    [&](size_t i) noexcept { return cg->edges[exE[i]].exactWeight; },
                    scratchPtr, scratchCap);
            }
        }
    }

    const CoreVec<CompileRat> drainCur = computeDrainCap(
        lex, *cg, exactEdgeWeights, slotMeasure, isRouterSlot, isWorldOutSlot, alloc);
    const CoreVec<CompileRat> supCur = computeSupplyCap(
        lex, *cg, exactEdgeWeights, inEdgeIndices, slotMeasure, isRouterSlot, isEntrySlot, alloc);

    auto calcWorldOutTopoB = [&](uint32_t w) -> double {
        bool anyActive = false;
        const CompileRat inAcc = sumIncomingSupplyCap(
            lex, cg->edges, exactEdgeWeights, inEdgeIndices[w], slotMeasure, supCur, w, alloc, &anyActive);
        const CompileRat inCap = anyActive ? std::move(inAcc) : CompileRat::inf(alloc);
        return CompileRat::minVal(inCap, drainCur[w]).toDoubleSaturated();
    };

    cg->nodes.reserve(nCV);
    for (uint32_t idx = 0; idx < nCV; ++idx) {
        CoreNode cn(alloc);
        const uint32_t v = (idx < nV) ? idx : (idx - nV);
        const auto& nd = nodes[v];
        cn.measureIdx = nodeMeasureIdx[v];
        cn.measureId  = nd.measureId;

        if (idx < nV) {
            if (nd.threshold > 0.0) {
                cn.kind      = CoreNodeKind::Lif;
                cn.threshold = nd.threshold;
                cn.leak      = nd.leak;
            } else if (nd.conceptId != OGMR_CONCEPT_ID_NONE) {
                populateWorldOutNode(cn, nd, lex.concepts[*nodeConceptIdx[v]], calcWorldOutTopoB(idx));
            } else {
                cn.kind = CoreNodeKind::Router;
            }
        } else if (nd.conceptId != OGMR_CONCEPT_ID_NONE && nd.threshold > 0.0) {
            populateWorldOutNode(cn, nd, lex.concepts[*nodeConceptIdx[v]], calcWorldOutTopoB(idx));
        } else {
            cn.kind = CoreNodeKind::Router;
        }
        cg->nodes.push_back(std::move(cn));
    }

    compileOutNoneRequirements(*cg);

    cg->inEntries.reserve(canonIn.size());
    for (uint32_t v : canonIn) {
        cg->inEntries.push_back(InEntryDef{
            entrySlot(v), nodeMeasureIdx[v], nodes[v].measureId, drainCur[entrySlot(v)].toDoubleSaturated()
        });
    }

    const size_t nCV2 = checkedMulSize(static_cast<size_t>(nCV), static_cast<size_t>(nCV));
    cg->reachArr.assign(nCV2, 0u);
    for (const auto& ce : cg->edges) {
        if (ce.weight > 0.0) {
            cg->reachArr[static_cast<size_t>(ce.fromNode) * nCV + ce.toNode] = 1u;
        }
    }
    warshallReach(nCV, cg->reachArr);

    cg->topoRankArr.assign(nCV, 0u);
    for (uint32_t v = 0; v < nCV; ++v) {
        uint32_t r = 0;
        for (uint32_t u = 0; u < nCV; ++u) {
            const bool rUV = (u == v) || (cg->reachArr[static_cast<size_t>(u) * nCV + v] != 0u);
            const bool rVU = (v == u) || (cg->reachArr[static_cast<size_t>(v) * nCV + u] != 0u);
            if (rUV && !rVU) ++r;
        }
        cg->topoRankArr[v] = r;
    }

    outGraph = std::move(cg);
    return OGMR_STATUS_OK;
}

} // namespace

/* ========================================================================= */
/* OgmrGraphImpl Lifecycle & Read-Only Queries                               */
/* ========================================================================= */

OgmrGraphImpl::OgmrGraphImpl(AllocState a, IntrusivePtr<OgmrLexiconImpl> lex) noexcept
    : RefCounted(a),
      lexicon(std::move(lex)),
      authoredNodes(a),
      authoredNodeOrigins(a),
      authoredEdges(a),
      authoredEdgeOrigins(a),
      localNodeNames(a),
      instances(a),
      nodes(a),
      inEntries(a),
      edges(a),
      reachArr(a),
      topoRankArr(a),
      outEdgeIndices(a),
      exitEdgeIndices(a),
      outFullSplit(a),
      exitFullSplit(a),
      outRemWeight(a),
      exitRemWeight(a),
      outNoneRequirements(a) {}

OgmrGraphImpl::~OgmrGraphImpl() noexcept {
    // Iterative teardown guarantees O(1) call-stack depth on arbitrarily deep child DAG chains
    // with zero heap allocation and full reentrancy safety for custom allocator deallocate hooks.
    OgmrGraphImpl* head = nullptr;
    auto enqueueChildren = [&](OgmrGraphImpl& g) noexcept {
        for (size_t i = g.instances.size(); i-- > 0u;) {
            OgmrGraphImpl* child = g.instances[i].graph.detach();
            if (!child) continue;
            if (child->refCount.fetch_sub(1, std::memory_order_acq_rel) == 1u) {
                child->destroyNext = head;
                head = child;
            }
        }
        g.instances.clear();
    };

    enqueueChildren(*this);
    while (head) {
        OgmrGraphImpl* cur = head;
        head = cur->destroyNext;
        cur->destroyNext = nullptr;
        enqueueChildren(*cur);
        AllocState a = cur->alloc;
        a.destroy(cur);
    }
}

OgmrStatus OgmrGraphImpl::getNodeAt(uint32_t index, OgmrNodeInfo& outInfo) const noexcept {
    outInfo = OgmrNodeInfo{};
    if (index >= authoredNodes.size()) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto& nd = authoredNodes[index];
    const auto& orig = authoredNodeOrigins[index];
    outInfo.id           = index + 1u;
    outInfo.instanceId   = orig.instanceId;
    outInfo.sourceNodeId = orig.sourceNodeId;
    outInfo.measureId    = nd.measureId;
    outInfo.conceptId    = nd.conceptId;
    outInfo.paramCount   = static_cast<uint32_t>(nd.params.size());
    outInfo.threshold    = nd.threshold;
    outInfo.leak         = nd.leak;
    outInfo.params       = nd.params.empty() ? nullptr : nd.params.data();
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrGraphImpl::getNodeInfo(OgmrNodeId nodeId, OgmrNodeInfo& outInfo) const noexcept {
    outInfo = OgmrNodeInfo{};
    if (nodeId == OGMR_NODE_ID_NONE) return OGMR_STATUS_INVALID_ARGUMENT;
    if (nodeId > authoredNodes.size()) return OGMR_STATUS_NOT_FOUND;
    return getNodeAt(nodeId - 1u, outInfo);
}

OgmrStatus OgmrGraphImpl::getChannelAt(uint32_t index, OgmrChannelInfo& outInfo) const noexcept {
    outInfo = OgmrChannelInfo{};
    if (index >= authoredEdges.size()) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto& e = authoredEdges[index];
    outInfo.fromNodeId = e.fromNode + 1u;
    outInfo.toNodeId   = e.toNode + 1u;
    outInfo.exitKind   = e.exitKind;
    outInfo.instanceId = authoredEdgeOrigins[index];
    outInfo.weight     = e.weight;
    outInfo.bandwidth  = e.bandwidth;
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrGraphImpl::getInstanceAt(uint32_t index, OgmrInstanceInfo& outInfo) const noexcept {
    outInfo = OgmrInstanceInfo{};
    if (index >= instances.size()) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto& rec = instances[index];
    outInfo.id          = rec.id;
    outInfo.firstNodeId = rec.firstNodeId;
    outInfo.nodeCount   = rec.nodeCount;
    outInfo.graph       = rec.graph.get();
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrGraphImpl::getInstanceInfo(OgmrInstanceId instanceId, OgmrInstanceInfo& outInfo) const noexcept {
    outInfo = OgmrInstanceInfo{};
    if (instanceId == OGMR_INSTANCE_ID_NONE) return OGMR_STATUS_INVALID_ARGUMENT;
    if (instanceId > instances.size()) return OGMR_STATUS_NOT_FOUND;
    return getInstanceAt(instanceId - 1u, outInfo);
}

OgmrStatus OgmrGraphImpl::getEntryAt(uint32_t index, OgmrGraphEntryInfo& outInfo) const noexcept {
    outInfo = OgmrGraphEntryInfo{};
    if (index >= inEntries.size()) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto& e = inEntries[index];
    outInfo.measureId         = e.measureId;
    outInfo.topologyBandwidth = e.topoB;
    return OGMR_STATUS_OK;
}

/* ========================================================================= */
/* Unified OgmrGraphBuilderImpl                                              */
/* ========================================================================= */

OgmrStatus OgmrGraphBuilderImpl::addNode(const OgmrNodeDesc& desc, OgmrNodeId& outNodeId) {
    lastError = OgmrValidationError{};
    if (!isValidNodeBasic(desc.threshold, desc.leak)) return OGMR_STATUS_INVALID_ARGUMENT;
    if (desc.paramCount > 0u && desc.params == nullptr) return OGMR_STATUS_INVALID_ARGUMENT;
    for (uint32_t i = 0u; i < desc.paramCount; ++i) {
        if (!std::isfinite(desc.params[i])) return OGMR_STATUS_INVALID_ARGUMENT;
    }

    const OgmrNodeId candidateNodeId = (nodes.size() < UINT32_MAX)
        ? static_cast<OgmrNodeId>(nodes.size() + 1u)
        : OGMR_NODE_ID_NONE;
    OgmrMeasureId resolvedMeasure = OGMR_MEASURE_ID_NONE;
    if (desc.conceptId == OGMR_CONCEPT_ID_NONE) {
        if (desc.paramCount != 0u) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT;
            err.nodeId = candidateNodeId;
            err.conceptId = OGMR_CONCEPT_ID_NONE;
            err.value = static_cast<double>(desc.paramCount);
            lastError = err;
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (desc.measureId == OGMR_MEASURE_ID_NONE) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
            err.nodeId = candidateNodeId;
            lastError = err;
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (!lexicon->findMeasureIdx(desc.measureId)) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
            err.nodeId = candidateNodeId;
            err.measureId = desc.measureId;
            lastError = err;
            return OGMR_STATUS_NOT_FOUND;
        }
        resolvedMeasure = desc.measureId;
    } else {
        auto cIdx = lexicon->findConceptIdx(desc.conceptId);
        if (!cIdx) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT;
            err.instanceId = OGMR_INSTANCE_ID_NONE;
            err.nodeId = candidateNodeId;
            err.conceptId = desc.conceptId;
            lastError = err;
            return OGMR_STATUS_NOT_FOUND;
        }
        const auto& cdef = lexicon->concepts[*cIdx];
        if (desc.paramCount != static_cast<uint32_t>(cdef.params.size())) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT;
            err.nodeId = candidateNodeId;
            err.conceptId = desc.conceptId;
            err.value = static_cast<double>(desc.paramCount);
            lastError = err;
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (desc.measureId == OGMR_MEASURE_ID_NONE) {
            const OgmrMeasureId uniq = cdef.uniqueMeasure();
            if (uniq == OGMR_MEASURE_ID_NONE) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
                err.nodeId = candidateNodeId;
                err.conceptId = desc.conceptId;
                lastError = err;
                return OGMR_STATUS_INVALID_ARGUMENT;
            }
            resolvedMeasure = uniq;
        } else {
            if (!lexicon->findMeasureIdx(desc.measureId)) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
                err.nodeId = candidateNodeId;
                err.measureId = desc.measureId;
                err.conceptId = desc.conceptId;
                lastError = err;
                return OGMR_STATUS_NOT_FOUND;
            }
            if (!cdef.acceptsMeasure(desc.measureId)) {
                OgmrValidationError err{};
                err.code = OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE;
                err.nodeId = candidateNodeId;
                err.measureId = desc.measureId;
                err.conceptId = desc.conceptId;
                lastError = err;
                return OGMR_STATUS_INVALID_ARGUMENT;
            }
            resolvedMeasure = desc.measureId;
        }
    }
    if (nodes.size() >= UINT32_MAX) return OGMR_STATUS_OUT_OF_MEMORY;

    SurfaceNode nd(alloc);
    nd.measureId = resolvedMeasure;
    nd.conceptId = desc.conceptId;
    nd.threshold = desc.threshold;
    nd.leak      = desc.leak;
    nd.params.reserve(desc.paramCount);
    for (uint32_t i = 0u; i < desc.paramCount; ++i) nd.params.push_back(desc.params[i]);

    growReserve(nodes, nodes.size() + 1u);
    growReserve(nodeOrigins, nodeOrigins.size() + 1u);
    growReserve(localNodeNames, localNodeNames.size() + 1u);

    nodes.push_back(std::move(nd));
    nodeOrigins.push_back(NodeOrigin{OGMR_INSTANCE_ID_NONE, OGMR_NODE_ID_NONE});
    localNodeNames.emplace_back(alloc);
    outNodeId = static_cast<OgmrNodeId>(nodes.size());
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrGraphBuilderImpl::addInstance(const IntrusivePtr<OgmrGraphImpl>& child,
                                             OgmrInstanceId& outInstanceId) {
    lastError = OgmrValidationError{};
    if (child->lexicon->context.get() != lexicon->context.get()) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }

    const OgmrInstanceId candidateInstId = (instances.size() < UINT32_MAX)
        ? static_cast<OgmrInstanceId>(instances.size() + 1u)
        : OGMR_INSTANCE_ID_NONE;
    const size_t base = nodes.size();
    for (size_t ni = 0u; ni < child->authoredNodes.size(); ++ni) {
        const auto& nd = child->authoredNodes[ni];
        const OgmrNodeId candNode = (ni < static_cast<size_t>(UINT32_MAX) - base)
            ? static_cast<OgmrNodeId>(base + ni + 1u)
            : OGMR_NODE_ID_NONE;
        if (!lexicon->findMeasureIdx(nd.measureId)) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
            err.instanceId = candidateInstId;
            err.nodeId = candNode;
            err.measureId = nd.measureId;
            err.conceptId = nd.conceptId;
            lastError = err;
            return OGMR_STATUS_NOT_FOUND;
        }
        if (nd.conceptId != OGMR_CONCEPT_ID_NONE && !lexicon->findConceptIdx(nd.conceptId)) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT;
            err.instanceId = candidateInstId;
            err.nodeId = candNode;
            err.measureId = nd.measureId;
            err.conceptId = nd.conceptId;
            lastError = err;
            return OGMR_STATUS_NOT_FOUND;
        }
    }

    if (instances.size() >= UINT32_MAX) return OGMR_STATUS_OUT_OF_MEMORY;
    const size_t childNodeCount = child->authoredNodes.size();
    const size_t childEdgeCount = child->authoredEdges.size();
    if (childNodeCount > static_cast<size_t>(UINT32_MAX) - base) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
    const size_t newNodeCount = base + childNodeCount;
    if (childEdgeCount > edgeLimit || edges.size() > edgeLimit - childEdgeCount) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
    const size_t newEdgeCount = edges.size() + childEdgeCount;

    // Stage copied child nodes first (copying SurfaceNode::params may allocate/throw)
    // and pre-reserve all destination vectors so OOM leaves builder 100% untouched.
    CoreVec<SurfaceNode> stagedNodes(alloc);
    stagedNodes.reserve(childNodeCount);
    for (const auto& nd : child->authoredNodes) {
        stagedNodes.push_back(nd);
    }

    growReserve(nodes, newNodeCount);
    growReserve(nodeOrigins, newNodeCount);
    growReserve(localNodeNames, newNodeCount);
    growReserve(edges, newEdgeCount);
    growReserve(edgeOrigins, newEdgeCount);
    growReserve(instances, instances.size() + 1u);

    // Commit phase is strictly noexcept.
    const OgmrInstanceId instId = static_cast<OgmrInstanceId>(instances.size() + 1u);
    const OgmrNodeId firstNodeId = static_cast<OgmrNodeId>(base + 1u);
    instances.push_back(GraphInstanceRecord{
        instId,
        firstNodeId,
        static_cast<uint32_t>(childNodeCount),
        child
    });
    for (size_t j = 0u; j < childNodeCount; ++j) {
        nodes.push_back(std::move(stagedNodes[j]));
        nodeOrigins.push_back(NodeOrigin{instId, static_cast<OgmrNodeId>(j + 1u)});
        localNodeNames.emplace_back(alloc);
    }
    const uint32_t baseU32 = static_cast<uint32_t>(base);
    for (const auto& e : child->authoredEdges) {
        edges.push_back(SurfaceEdge{
            baseU32 + e.fromNode,
            baseU32 + e.toNode,
            e.exitKind,
            e.weight,
            e.bandwidth
        });
        edgeOrigins.push_back(instId);
    }
    outInstanceId = instId;
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrGraphBuilderImpl::getInstanceNode(OgmrInstanceId instId,
                                                 OgmrNodeId graphNodeId,
                                                 OgmrNodeId& outNodeId) const noexcept {
    outNodeId = OGMR_NODE_ID_NONE;
    if (instId == OGMR_INSTANCE_ID_NONE || graphNodeId == OGMR_NODE_ID_NONE) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (instId > instances.size()) {
        return OGMR_STATUS_NOT_FOUND;
    }
    const auto& rec = instances[instId - 1u];
    if (graphNodeId > rec.nodeCount) {
        return OGMR_STATUS_NOT_FOUND;
    }
    outNodeId = rec.firstNodeId + (graphNodeId - 1u);
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrGraphBuilderImpl::addChannel(const OgmrChannelDesc& desc) {
    lastError = OgmrValidationError{};
    const uint32_t rawExit = loadRawEnumU32(&desc.exitKind);
    if (rawExit > static_cast<uint32_t>(OGMR_EXIT_KIND_REST)) {
        OgmrValidationError err{};
        err.code = OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND;
        err.nodeId = desc.fromNodeId;
        if (desc.fromNodeId != OGMR_NODE_ID_NONE && desc.fromNodeId <= nodeOrigins.size()) {
            err.instanceId = nodeOrigins[desc.fromNodeId - 1u].instanceId;
        }
        err.exitKind = OGMR_EXIT_KIND_NONE;
        lastError = err;
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (desc.fromNodeId == OGMR_NODE_ID_NONE ||
        desc.toNodeId == OGMR_NODE_ID_NONE ||
        !isValidChannelWeight(desc.weight) ||
        !isValidAuthoringBandwidth(desc.bandwidth)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (desc.fromNodeId > nodes.size() || desc.toNodeId > nodes.size()) {
        return OGMR_STATUS_NOT_FOUND;
    }
    const auto& srcNd = nodes[desc.fromNodeId - 1u];
    if (!isValidChannelExitRaw(srcNd.conceptId, rawExit)) {
        OgmrValidationError err{};
        err.code = OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND;
        err.instanceId = nodeOrigins[desc.fromNodeId - 1u].instanceId;
        err.nodeId = desc.fromNodeId;
        err.exitKind = static_cast<OgmrExitKind>(rawExit);
        lastError = err;
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (!canAppendEdge(edges.size(), edgeLimit)) return OGMR_STATUS_OUT_OF_MEMORY;
    growReserve(edges, edges.size() + 1u);
    growReserve(edgeOrigins, edgeOrigins.size() + 1u);
    const double normBandwidth = normalizeAuthoringBandwidth(desc.bandwidth);
    edges.push_back(SurfaceEdge{
        desc.fromNodeId - 1u, desc.toNodeId - 1u,
        static_cast<OgmrExitKind>(rawExit), desc.weight, normBandwidth
    });
    edgeOrigins.push_back(OGMR_INSTANCE_ID_NONE);
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrGraphBuilderImpl::build(IntrusivePtr<OgmrGraphImpl>& outGraph) const {
    lastError = OgmrValidationError{};
    OgmrValidationError err{};
    const OgmrStatus st = validateAndBuildGraph(
        lexicon, nodes, nodeOrigins, edges, edgeOrigins, localNodeNames, instances,
        alloc, outGraph, &err);
    if (st == OGMR_STATUS_OK) {
        lastError = OgmrValidationError{};
    } else if (st == OGMR_STATUS_VALIDATION_FAILED) {
        lastError = err;
    }
    return st;
}
