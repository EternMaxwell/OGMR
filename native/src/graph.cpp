#include "graph.hpp"
#include "compile_exact.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <tuple>
#include <utility>

namespace {

using namespace ogmr::detail;

constexpr double kInf = std::numeric_limits<double>::infinity();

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

// Perron-Frobenius Rule 4 check over all B = +INFINITY, w > 0 edges
// from pure internal nodes (.router / .lif) and FLOW exits of world-action nodes.
// Normalized edge gain is w * rate(u -> v) * invVal[u] / invVal[v] in exact CompileRat.
bool validateRule4ZeroLatencyCycles(const OgmrLexiconImpl& lex,
                                    const CoreVec<SurfaceNode>& nodes,
                                    const CoreVec<uint32_t>& nodeMeasureIdx,
                                    const CoreVec<SurfaceEdge>& edges,
                                    AllocState alloc) {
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
                    if (!rateR || !lex.exactData) return false;
                    const CompileRat term = (wR * (*rateR) * lex.exactData->invVal[mu]) / lex.exactData->invVal[mv];
                    rowSum = rowSum + term;
                }
            }
            const int cmp = CompileRat::cmpExact(rowSum, kOne);
            if (cmp > 0) return false;
            if (cmp < 0) anyLtOne = true;
        }
        if (!anyLtOne) return false;
    }
    return true;
}

bool validateFlowGraph(const OgmrLexiconImpl& lex,
                       const CoreVec<SurfaceNode>& nodes,
                       const CoreVec<SurfaceEdge>& edges,
                       bool requireAutoIn,
                       AllocState alloc,
                       CoreVec<uint32_t>& outMeasureIdx,
                       CoreVec<std::optional<uint32_t>>& outConceptIdx,
                       CoreVec<uint32_t>& outInDeg) {
    const uint32_t nV = static_cast<uint32_t>(nodes.size());
    if (nV == 0) return false;

    outMeasureIdx.assign(nV, 0u);
    outConceptIdx.assign(nV, std::nullopt);
    outInDeg.assign(nV, 0u);

    for (uint32_t v = 0; v < nV; ++v) {
        const auto& nd = nodes[v];
        if (!isValidNodeBasic(nd.threshold, nd.leak)) return false;
        auto mOpt = lex.findMeasureIdx(nd.measureId);
        if (!mOpt) return false;
        outMeasureIdx[v] = *mOpt;

        if (nd.conceptId != OGMR_CONCEPT_ID_NONE) {
            auto cOpt = lex.findConceptIdx(nd.conceptId);
            if (!cOpt) return false;
            outConceptIdx[v] = *cOpt;
            const auto& cdef = lex.concepts[*cOpt];
            if (!cdef.acceptsMeasure(nd.measureId)) {
                return false;
            }
            if (nd.params.size() != cdef.params.size()) return false;
            for (double p : nd.params) {
                if (!std::isfinite(p)) return false;
            }
        } else {
            if (!nd.params.empty()) return false;
        }
    }

    CoreVec<CompileRat> outSum{alloc};
    const size_t nSumSlots = checkedMulSize(static_cast<size_t>(nV), 4u);
    outSum.reserve(nSumSlots);
    for (size_t i = 0; i < nSumSlots; ++i) outSum.push_back(CompileRat::zero(alloc));
    for (const auto& e : edges) {
        if (e.fromNode >= nV || e.toNode >= nV) return false;
        if (!isValidInternalBandwidth(e.bandwidth)) return false;
        if (!isValidChannelWeight(e.weight)) return false;
        if (!isValidChannelExit(nodes[e.fromNode].conceptId, e.exitKind)) return false;
        if (!lex.getRoute(outMeasureIdx[e.fromNode], outMeasureIdx[e.toNode])) return false;

        if (outInDeg[e.toNode] == UINT32_MAX) return false;
        ++outInDeg[e.toNode];
        const size_t slot = static_cast<size_t>(e.fromNode) * 4u + static_cast<size_t>(exitKindCode(e.exitKind));
        outSum[slot] = outSum[slot] + CompileRat::fromDouble(e.weight, alloc);
    }

    const CompileRat kOne = CompileRat::one(alloc);
    bool hasAutoIn = false;
    for (uint32_t v = 0; v < nV; ++v) {
        const size_t base = static_cast<size_t>(v) * 4u;
        if (nodes[v].conceptId != OGMR_CONCEPT_ID_NONE) {
            if (CompileRat::cmpExact(outSum[base + 1u], kOne) > 0 ||
                CompileRat::cmpExact(outSum[base + 2u], kOne) > 0 ||
                CompileRat::cmpExact(outSum[base + 3u], kOne) > 0) {
                return false;
            }
        } else {
            if (CompileRat::cmpExact(outSum[base + 0u], kOne) > 0) return false;
            if (outInDeg[v] == 0u) hasAutoIn = true;
        }
    }
    if (requireAutoIn && !hasAutoIn) return false;

    return validateRule4ZeroLatencyCycles(lex, nodes, outMeasureIdx, edges, alloc);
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

OgmrStatus validateAndLowerFlowGraph(const IntrusivePtr<OgmrLexiconImpl>& lexPtr,
                                     const CoreVec<SurfaceNode>& nodes,
                                     const CoreVec<SurfaceEdge>& edges,
                                     AllocState alloc,
                                     IntrusivePtr<OgmrGraphImpl>& outGraph) {
    const auto& lex = *lexPtr;
    CoreVec<uint32_t> nodeMeasureIdx{alloc};
    CoreVec<std::optional<uint32_t>> nodeConceptIdx{alloc};
    CoreVec<uint32_t> inDeg{alloc};

    if (nodes.size() > UINT32_MAX / 2u ||
        edges.size() > static_cast<size_t>(UINT32_MAX) - nodes.size()) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
    const uint32_t nV = static_cast<uint32_t>(nodes.size());
    const uint32_t nCV = 2u * nV;
    if (!validateFlowGraph(lex, nodes, edges, /*requireAutoIn=*/true, alloc,
                           nodeMeasureIdx, nodeConceptIdx, inDeg)) {
        return OGMR_STATUS_VALIDATION_FAILED;
    }

    auto isSplit = [&](uint32_t v) noexcept {
        return nodes[v].conceptId != OGMR_CONCEPT_ID_NONE && nodes[v].threshold > 0.0;
    };
    auto entrySlot = [&](uint32_t v) noexcept { return v; };
    auto outSlot = [&](uint32_t v) noexcept { return isSplit(v) ? (nV + v) : v; };

    CoreVec<uint32_t> canonIn = computeCanonicalAutoInNodes(
        lex, nodes, nodeMeasureIdx, nodeConceptIdx, edges, inDeg, alloc);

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

    const auto lexHold = lexPtr;
    const AllocState graphAlloc = alloc;
    IntrusivePtr<OgmrGraphImpl> cg(graphAlloc.create<OgmrGraphImpl>(graphAlloc, lexHold));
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

    cg->edges.reserve(edges.size() + nV);
    CoreVec<CompileRat> exactEdgeWeights{alloc};
    exactEdgeWeights.reserve(edges.size() + nV);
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
    for (const auto& e : edges) {
        addOrMergeInfEdge(outSlot(e.fromNode), entrySlot(e.toNode), e.exitKind, e.weight, e.bandwidth);
    }
    for (uint32_t v = 0; v < nV; ++v) {
        if (isSplit(v)) {
            appendCoreEdge(entrySlot(v), outSlot(v), OGMR_EXIT_KIND_NONE, 1.0, kInf);
        }
    }

    // Precompute exact compile-time full-split flags (exact weight sum == 1), FLOW weights,
    // and complement weights (1 - sum exactWeight) for zero-alloc O(1) runtime lookup.
    const CompileRat kOneExact = CompileRat::one(alloc);
    cg->outFullSplit.assign(nCV, 0u);
    cg->exitFullSplit.assign(nCV, std::array<uint8_t, 3>{0u, 0u, 0u});
    cg->exitFlowWeight.assign(nCV, 0.0);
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
        if (cg->exitFullSplit[u][0] != 0u) {
            cg->exitFlowWeight[u] = 1.0;
        } else if (!cg->exitEdgeIndices[u][0].empty()) {
            const auto& flowE = cg->exitEdgeIndices[u][0];
            const ScaledPos wFlowSum = ScaledPos::minVal(
                ScaledPos::sumExactOrderedUp(flowE.size(),
                    [&](size_t i) noexcept { return cg->edges[flowE[i]].exactWeight; },
                    scratchPtr, scratchCap),
                ScaledPos::one());
            double wFlowD = clampFinite(wFlowSum.toDoubleUp(), 0.0, 1.0);
            if (wFlowD >= 1.0) wFlowD = std::nextafter(1.0, 0.0);
            cg->exitFlowWeight[u] = wFlowD;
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
/* OgmrPatternImpl & OgmrGraphImpl Read-Only Queries                         */
/* ========================================================================= */

OgmrStatus OgmrPatternImpl::getNodeAt(uint32_t index, OgmrNodeInfo& outInfo) const noexcept {
    outInfo = OgmrNodeInfo{};
    if (index >= nodes.size()) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto& nd = nodes[index];
    outInfo.id         = index + 1u;
    outInfo.measureId  = nd.measureId;
    outInfo.conceptId  = nd.conceptId;
    outInfo.paramCount = static_cast<uint32_t>(nd.params.size());
    outInfo.threshold  = nd.threshold;
    outInfo.leak       = nd.leak;
    outInfo.params     = nd.params.empty() ? nullptr : nd.params.data();
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrPatternImpl::getNodeInfo(OgmrNodeId nodeId, OgmrNodeInfo& outInfo) const noexcept {
    outInfo = OgmrNodeInfo{};
    if (nodeId == OGMR_NODE_ID_NONE) return OGMR_STATUS_INVALID_ARGUMENT;
    if (nodeId > nodes.size()) return OGMR_STATUS_NOT_FOUND;
    return getNodeAt(nodeId - 1u, outInfo);
}

OgmrStatus OgmrPatternImpl::getChannelAt(uint32_t index, OgmrChannelInfo& outInfo) const noexcept {
    outInfo = OgmrChannelInfo{};
    if (index >= edges.size()) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto& e = edges[index];
    outInfo.fromNodeId = e.fromNode + 1u;
    outInfo.toNodeId   = e.toNode + 1u;
    outInfo.exitKind   = e.exitKind;
    outInfo.weight     = e.weight;
    outInfo.bandwidth  = e.bandwidth;
    return OGMR_STATUS_OK;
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
/* OgmrPatternBuilderImpl                                                    */
/* ========================================================================= */

OgmrStatus OgmrPatternBuilderImpl::addNode(const OgmrNodeDesc& desc, OgmrNodeId& outNodeId) {
    if (!isValidNodeBasic(desc.threshold, desc.leak)) return OGMR_STATUS_INVALID_ARGUMENT;
    if (desc.paramCount > 0u && desc.params == nullptr) return OGMR_STATUS_INVALID_ARGUMENT;
    for (uint32_t i = 0u; i < desc.paramCount; ++i) {
        if (!std::isfinite(desc.params[i])) return OGMR_STATUS_INVALID_ARGUMENT;
    }

    OgmrMeasureId resolvedMeasure = OGMR_MEASURE_ID_NONE;
    if (desc.conceptId == OGMR_CONCEPT_ID_NONE) {
        if (desc.paramCount != 0u || desc.measureId == OGMR_MEASURE_ID_NONE) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (!lexicon->findMeasureIdx(desc.measureId)) return OGMR_STATUS_NOT_FOUND;
        resolvedMeasure = desc.measureId;
    } else {
        auto cIdx = lexicon->findConceptIdx(desc.conceptId);
        if (!cIdx) return OGMR_STATUS_NOT_FOUND;
        const auto& cdef = lexicon->concepts[*cIdx];
        if (desc.paramCount != static_cast<uint32_t>(cdef.params.size())) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (desc.measureId == OGMR_MEASURE_ID_NONE) {
            const OgmrMeasureId uniq = cdef.uniqueMeasure();
            if (uniq == OGMR_MEASURE_ID_NONE) return OGMR_STATUS_INVALID_ARGUMENT;
            resolvedMeasure = uniq;
        } else {
            if (!cdef.acceptsMeasure(desc.measureId)) {
                return OGMR_STATUS_INVALID_ARGUMENT;
            }
            if (!lexicon->findMeasureIdx(desc.measureId)) return OGMR_STATUS_NOT_FOUND;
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
    growReserve(localNodeNames, localNodeNames.size() + 1u);
    nodes.push_back(std::move(nd));
    localNodeNames.emplace_back(alloc);
    outNodeId = static_cast<OgmrNodeId>(nodes.size());
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrPatternBuilderImpl::addChannel(const OgmrChannelDesc& desc) {
    const uint32_t rawExit = loadRawEnumU32(&desc.exitKind);
    if (desc.fromNodeId == OGMR_NODE_ID_NONE ||
        desc.toNodeId == OGMR_NODE_ID_NONE ||
        rawExit > static_cast<uint32_t>(OGMR_EXIT_KIND_REST) ||
        !isValidChannelWeight(desc.weight) ||
        !isValidAuthoringBandwidth(desc.bandwidth)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (desc.fromNodeId > nodes.size() || desc.toNodeId > nodes.size()) {
        return OGMR_STATUS_NOT_FOUND;
    }
    const auto& srcNd = nodes[desc.fromNodeId - 1u];
    if (!isValidChannelExitRaw(srcNd.conceptId, rawExit)) return OGMR_STATUS_INVALID_ARGUMENT;
    if (!canAppendEdge(edges.size(), edgeLimit)) return OGMR_STATUS_OUT_OF_MEMORY;
    const double normBandwidth = normalizeAuthoringBandwidth(desc.bandwidth);
    edges.push_back(SurfaceEdge{
        desc.fromNodeId - 1u, desc.toNodeId - 1u,
        static_cast<OgmrExitKind>(rawExit), desc.weight, normBandwidth
    });
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrPatternBuilderImpl::buildPattern(IntrusivePtr<OgmrPatternImpl>& outPattern) const {
    CoreVec<uint32_t> mIdx{alloc};
    CoreVec<std::optional<uint32_t>> cIdx{alloc};
    CoreVec<uint32_t> inDeg{alloc};
    if (!validateFlowGraph(*lexicon, nodes, edges, /*requireAutoIn=*/false, alloc, mIdx, cIdx, inDeg)) {
        return OGMR_STATUS_VALIDATION_FAILED;
    }
    const auto lexHold = lexicon;
    const AllocState patternAlloc = alloc;
    IntrusivePtr<OgmrPatternImpl> pat(patternAlloc.create<OgmrPatternImpl>(patternAlloc, lexHold));
    pat->nodes = nodes;
    pat->edges = edges;
    pat->localNodeNames = localNodeNames;
    outPattern = std::move(pat);
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrPatternBuilderImpl::buildGraph(IntrusivePtr<OgmrGraphImpl>& outGraph) const {
    return validateAndLowerFlowGraph(lexicon, nodes, edges, alloc, outGraph);
}

/* ========================================================================= */
/* OgmrGraphBuilderImpl                                                      */
/* ========================================================================= */

OgmrStatus OgmrGraphBuilderImpl::addInstance(const IntrusivePtr<OgmrPatternImpl>& pattern,
                                             OgmrInstanceId& outInstanceId) {
    if (pattern->lexicon->context.get() != lexicon->context.get()) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    for (const auto& nd : pattern->nodes) {
        if (!lexicon->findMeasureIdx(nd.measureId)) return OGMR_STATUS_NOT_FOUND;
        if (nd.conceptId != OGMR_CONCEPT_ID_NONE && !lexicon->findConceptIdx(nd.conceptId)) {
            return OGMR_STATUS_NOT_FOUND;
        }
    }
    if (instances.size() >= UINT32_MAX) return OGMR_STATUS_OUT_OF_MEMORY;
    instances.push_back(pattern);
    outInstanceId = static_cast<OgmrInstanceId>(instances.size());
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrGraphBuilderImpl::addChannel(const OgmrGraphChannelDesc& desc) {
    const uint32_t rawExit = loadRawEnumU32(&desc.exitKind);
    if (desc.fromInstanceId == OGMR_INSTANCE_ID_NONE ||
        desc.fromNodeId == OGMR_NODE_ID_NONE ||
        desc.toInstanceId == OGMR_INSTANCE_ID_NONE ||
        desc.toNodeId == OGMR_NODE_ID_NONE ||
        rawExit > static_cast<uint32_t>(OGMR_EXIT_KIND_REST) ||
        !isValidChannelWeight(desc.weight) ||
        !isValidAuthoringBandwidth(desc.bandwidth)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (desc.fromInstanceId > instances.size() || desc.toInstanceId > instances.size()) {
        return OGMR_STATUS_NOT_FOUND;
    }
    const auto& fromPat = *instances[desc.fromInstanceId - 1u];
    const auto& toPat   = *instances[desc.toInstanceId - 1u];
    if (desc.fromNodeId > fromPat.nodes.size() || desc.toNodeId > toPat.nodes.size()) {
        return OGMR_STATUS_NOT_FOUND;
    }
    const auto& srcNd = fromPat.nodes[desc.fromNodeId - 1u];
    if (!isValidChannelExitRaw(srcNd.conceptId, rawExit)) return OGMR_STATUS_INVALID_ARGUMENT;
    OgmrGraphChannelDesc sanitized = desc;
    sanitized.exitKind = static_cast<OgmrExitKind>(rawExit);
    sanitized.bandwidth = normalizeAuthoringBandwidth(desc.bandwidth);
    if (!canAppendEdge(channels.size(), edgeLimit)) return OGMR_STATUS_OUT_OF_MEMORY;
    channels.push_back(sanitized);
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrGraphBuilderImpl::buildGraph(IntrusivePtr<OgmrGraphImpl>& outGraph) const {
    CoreVec<uint32_t> offsets(alloc);
    offsets.reserve(instances.size());
    size_t totalNodes = 0;
    size_t totalEdges = channels.size();
    for (const auto& inst : instances) {
        offsets.push_back(static_cast<uint32_t>(totalNodes));
        totalNodes = checkedAddSize(totalNodes, inst->nodes.size());
        totalEdges = checkedAddSize(totalEdges, inst->edges.size());
        if (totalNodes > UINT32_MAX / 2u || totalEdges > UINT32_MAX - totalNodes) {
            return OGMR_STATUS_OUT_OF_MEMORY;
        }
    }

    CoreVec<SurfaceNode> flatNodes{alloc};
    flatNodes.reserve(totalNodes);
    CoreVec<SurfaceEdge> flatEdges{alloc};
    flatEdges.reserve(totalEdges);

    for (size_t i = 0; i < instances.size(); ++i) {
        const auto& pat = *instances[i];
        const uint32_t base = offsets[i];
        for (const auto& nd : pat.nodes) flatNodes.push_back(nd);
        for (const auto& e : pat.edges) {
            flatEdges.push_back(SurfaceEdge{
                base + e.fromNode, base + e.toNode, e.exitKind, e.weight, e.bandwidth
            });
        }
    }
    for (const auto& ch : channels) {
        const uint32_t u = offsets[ch.fromInstanceId - 1u] + (ch.fromNodeId - 1u);
        const uint32_t v = offsets[ch.toInstanceId - 1u] + (ch.toNodeId - 1u);
        flatEdges.push_back(SurfaceEdge{u, v, ch.exitKind, ch.weight, ch.bandwidth});
    }

    return validateAndLowerFlowGraph(lexicon, flatNodes, flatEdges, alloc, outGraph);
}
