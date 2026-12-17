#include "graph.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <tuple>
#include <utility>

namespace {

using namespace ogmr::detail;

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
            if (reach[rowK + j]) {
                anyK = true;
                break;
            }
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

// Exact Perron-Frobenius Rule 4 check over all B = +INFINITY, w > 0 edges
// from pure internal nodes (.router / .lif) and FLOW exits of world-action nodes.
// The normalized gain of u -> v is rate * invVal[u] / invVal[v].
bool validateRule4ZeroLatencyCycles(const OgmrLexiconImpl& lex,
                                    const CoreVec<SurfaceNode>& nodes,
                                    const CoreVec<uint32_t>& nodeMeasureIdx,
                                    const CoreVec<SurfaceEdge>& edges,
                                    AllocState alloc) {
    const uint32_t nV = static_cast<uint32_t>(nodes.size());
    CoreVec<const SurfaceEdge*> zeroEdges(alloc);
    for (const auto& e : edges) {
        if (!(std::isinf(e.bandwidth) && e.bandwidth > 0.0)) continue;
        if (!(e.weight > 0.0)) continue;
        const bool isAction = (nodes[e.fromNode].conceptId != OGMR_CONCEPT_ID_NONE);
        if (isAction && e.exitKind != OGMR_EXIT_KIND_FLOW) continue;
        zeroEdges.push_back(&e);
    }
    if (zeroEdges.empty()) return true;

    const size_t nV2 = checkedMulSize(static_cast<size_t>(nV), static_cast<size_t>(nV));
    CoreVec<uint8_t> reach(nV2, 0u, CoreAllocator<uint8_t>{alloc});
    for (const auto* e : zeroEdges) {
        reach[static_cast<size_t>(e->fromNode) * nV + e->toNode] = 1u;
    }
    warshallReach(nV, reach);

    CoreVec<uint8_t> visited(nV, 0u, alloc);
    for (uint32_t u = 0; u < nV; ++u) {
        const auto inComponent = [&](uint32_t x) {
            return reach[static_cast<size_t>(u) * nV + x] && reach[static_cast<size_t>(x) * nV + u];
        };
        if (visited[u] || !inComponent(u)) continue;
        bool anyLtOne = false;
        for (uint32_t x = 0; x < nV; ++x) {
            if (!inComponent(x)) continue;
            visited[x] = 1u;
            const auto mu = nodeMeasureIdx[x];
            ExactScalar local(alloc);
            std::optional<ExactPosRat> converted;
            for (const auto* e : zeroEdges) {
                if (e->fromNode != x || !inComponent(e->toNode)) continue;
                const auto mv = nodeMeasureIdx[e->toNode];
                // Identity conversion has valuation ratio one. Accumulate
                // these dyadic weights directly, even for many parallel edges.
                if (mu == mv) {
                    local.add(e->weight);
                    continue;
                }
                const auto* rt = lex.getRoute(mu, mv);
                if (!rt) return false;
                const auto ratio = ExactPosRat::div(lex.invVal[mu], lex.invVal[mv]);
                auto gain = ExactPosRat::mul(ExactPosRat::fromPositiveDouble(alloc, e->weight),
                                             ExactPosRat::mul(rt->exactRateProd, ratio));
                gain.reduce();
                if (!converted) converted = std::move(gain);
                else {
                    // Equal denominators are shared by add(). Reduce cross
                    // products before another edge can multiply them again.
                    const bool cross = converted->den != gain.den;
                    *converted = ExactPosRat::add(*converted, gain);
                    if (cross) converted->reduce();
                }
            }
            const int cmp = converted ? ExactPosRat::add(*converted, local.toExactPosRat(alloc)).cmpOne()
                                      : local.cmp(1.0);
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
            if (cdef.boundMeasure != OGMR_MEASURE_ID_NONE && nd.measureId != cdef.boundMeasure) {
                return false;
            }
            if (nd.params.size() != cdef.paramRanges.size()) {
                return false;
            }
            for (double p : nd.params) {
                if (!std::isfinite(p)) return false;
            }
        } else {
            if (!nd.params.empty()) return false;
        }
    }

    // Track per-node outgoing weight sums EXACTLY (zero epsilon free-energy loophole):
    // [0]=NONE, [1]=FLOW, [2]=MATCH, [3]=REST
    CoreVec<std::array<ExactScalar, 4>> outSum(nV, std::array<ExactScalar, 4>{},
                                               CoreAllocator<std::array<ExactScalar, 4>>{alloc});

    for (const auto& e : edges) {
        if (e.fromNode >= nV || e.toNode >= nV) return false;
        if (!isValidInternalBandwidth(e.bandwidth)) return false;
        if (!isValidChannelWeight(e.weight)) return false;
        if (!isValidChannelExit(nodes[e.fromNode].conceptId, e.exitKind)) return false;
        if (!lex.getRoute(outMeasureIdx[e.fromNode], outMeasureIdx[e.toNode])) return false;

        if (outInDeg[e.toNode] == UINT32_MAX) return false;
        ++outInDeg[e.toNode];
        outSum[e.fromNode][static_cast<size_t>(exitKindCode(e.exitKind))].add(e.weight);
    }

    bool hasAutoIn = false;
    for (uint32_t v = 0; v < nV; ++v) {
        if (nodes[v].conceptId != OGMR_CONCEPT_ID_NONE) {
            if (outSum[v][1].cmp(1.0) > 0 ||
                outSum[v][2].cmp(1.0) > 0 ||
                outSum[v][3].cmp(1.0) > 0) {
                return false;
            }
        } else {
            if (outSum[v][0].cmp(1.0) > 0) {
                return false;
            }
            if (outInDeg[v] == 0u) {
                hasAutoIn = true;
            }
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

    // Round zero uses encodeNodeLocal in measure, concept, threshold, leak, parameter order.
    CoreVec<CoreVec<double>> localEnc{CoreAllocator<CoreVec<double>>{alloc}};
    localEnc.reserve(nV);
    for (uint32_t v = 0; v < nV; ++v) {
        CoreVec<double> enc{CoreAllocator<double>{alloc}};
        enc.push_back(static_cast<double>(nodeMeasureIdx[v]));
        enc.push_back(nodeConceptIdx[v] ? static_cast<double>(*nodeConceptIdx[v]) + 1.0 : 0.0);
        enc.push_back(nodes[v].threshold);
        enc.push_back(nodes[v].leak);
        if (nodeConceptIdx[v]) {
            const auto& cdef = lex.concepts[*nodeConceptIdx[v]];
            for (size_t i = 0; i < cdef.paramRanges.size(); ++i) {
                const double rawP = (i < nodes[v].params.size()) ? nodes[v].params[i] : 0.0;
                enc.push_back(clampToRange(cdef.paramRanges[i], rawP));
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
        if (i > 0 && localLess(order[i - 1], order[i])) {
            ++curRank;
        }
        rank[order[i]] = curRank;
    }

    // Pre-index positive-weight outgoing edges per node
    CoreVec<CoreVec<uint32_t>> posOut{CoreAllocator<CoreVec<uint32_t>>{alloc}};
    posOut.reserve(nV);
    for (uint32_t v = 0; v < nV; ++v) {
        posOut.emplace_back(CoreAllocator<uint32_t>{alloc});
    }
    for (uint32_t ei = 0; ei < static_cast<uint32_t>(edges.size()); ++ei) {
        if (edges[ei].weight > 0.0) {
            posOut[edges[ei].fromNode].push_back(ei);
        }
    }

    // Graph.lean encodes infinity as [0] and finite bandwidth as [1, b].
    // The tag determines the code length, so comparing tuples agrees with
    // comparing the flattened codes. Only the destination rank changes.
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

    // Each Weisfeiler-Leman key starts with its old color. Only vertices
    // tied in that color can change relative order in the next round.
    CoreVec<uint32_t> nextRank(nV, 0u, alloc);
    for (uint32_t round = 0; round < nV; ++round) {
        uint32_t r = 0;
        for (uint32_t begin = 0; begin < nV;) {
            uint32_t end = begin + 1;
            while (end < nV && rank[order[end]] == rank[order[begin]]) ++end;
            // An empty suffix sorts first. This keeps the per-round cost
            // linear in V plus sorting work on at most E nonempty keys.
            auto first = order.begin() + begin;
            auto last = order.begin() + end;
            auto nonempty = std::partition(first, last, [&](uint32_t v) {
                return posOut[v].empty();
            });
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
        // No split means the dense ranks are identical for all remaining rounds.
        if (r == curRank) break;
        curRank = r;
    }

    CoreVec<uint32_t> autoIn{CoreAllocator<uint32_t>{alloc}};
    for (uint32_t v = 0; v < nV; ++v) {
        if (nodes[v].conceptId == OGMR_CONCEPT_ID_NONE && inDeg[v] == 0u) {
            autoIn.push_back(v);
        }
    }
    // In-place sort with explicit (rank[a], a) key preserves exact tie order with zero global heap allocation.
    std::sort(autoIn.begin(), autoIn.end(),
        [&](uint32_t a, uint32_t b) noexcept {
            if (rank[a] != rank[b]) return rank[a] < rank[b];
            return a < b;
        });
    return autoIn;
}

OgmrStatus validateAndLowerFlowGraph(const IntrusivePtr<OgmrLexiconImpl>& lexPtr,
                                     const CoreVec<SurfaceNode>& nodes,
                                     const CoreVec<SurfaceEdge>& edges,
                                     AllocState alloc,
                                     IntrusivePtr<OgmrGraphImpl>& outGraph) {
    const auto& lex = *lexPtr;
    CoreVec<uint32_t> nodeMeasureIdx{CoreAllocator<uint32_t>{alloc}};
    CoreVec<std::optional<uint32_t>> nodeConceptIdx{CoreAllocator<std::optional<uint32_t>>{alloc}};
    CoreVec<uint32_t> inDeg{CoreAllocator<uint32_t>{alloc}};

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

    CoreVec<uint32_t> slotMeasure(nCV, 0u, CoreAllocator<uint32_t>{alloc});
    CoreVec<uint8_t> isRouterSlot(nCV, 0u, CoreAllocator<uint8_t>{alloc});
    CoreVec<uint8_t> isWorldOutSlot(nCV, 0u, CoreAllocator<uint8_t>{alloc});
    CoreVec<uint8_t> isEntrySlot(nCV, 0u, CoreAllocator<uint8_t>{alloc});

    for (uint32_t v = 0; v < nV; ++v) {
        const bool hasConcept = (nodes[v].conceptId != OGMR_CONCEPT_ID_NONE);
        const bool hasThresh  = (nodes[v].threshold > 0.0);
        slotMeasure[v]      = nodeMeasureIdx[v];
        slotMeasure[nV + v] = nodeMeasureIdx[v];

        isRouterSlot[v]      = (!hasConcept && !hasThresh) ? 1u : 0u;
        isWorldOutSlot[v]    = (hasConcept && !hasThresh) ? 1u : 0u;

        const bool sp = hasConcept && hasThresh;
        isRouterSlot[nV + v]   = sp ? 0u : 1u;
        isWorldOutSlot[nV + v] = sp ? 1u : 0u;
    }
    for (uint32_t v : canonIn) {
        isEntrySlot[v] = 1u;
    }

    const auto lexHold = lexPtr;
    const AllocState graphAlloc = alloc;
    IntrusivePtr<OgmrGraphImpl> cg(graphAlloc.create<OgmrGraphImpl>(graphAlloc, lexHold));
    cg->nCV = nCV;

    // Build adjacency lists once for both lowering deduplication and runtime traversal
    cg->outEdgeIndices.reserve(nCV);
    cg->exitEdgeIndices.reserve(nCV);
    CoreVec<CoreVec<uint32_t>> inEdgeIndices{CoreAllocator<CoreVec<uint32_t>>{alloc}};
    inEdgeIndices.reserve(nCV);
    for (uint32_t u = 0; u < nCV; ++u) {
        cg->outEdgeIndices.emplace_back(CoreAllocator<uint32_t>{alloc});
        cg->exitEdgeIndices.push_back(std::array<CoreVec<uint32_t>, 3>{
            CoreVec<uint32_t>{CoreAllocator<uint32_t>{alloc}},
            CoreVec<uint32_t>{CoreAllocator<uint32_t>{alloc}},
            CoreVec<uint32_t>{CoreAllocator<uint32_t>{alloc}}
        });
        inEdgeIndices.emplace_back(CoreAllocator<uint32_t>{alloc});
    }

    // Construct lowered CoreEdges (surface edges first, then .lif -> .worldOut split bridges)
    cg->edges.reserve(edges.size() + nV);
    uint32_t nextEid = 0;
    auto appendCoreEdge = [&](uint32_t fromSlot, uint32_t toSlot, OgmrExitKind ex,
                              ExactScalar&& weight, double bandwidth) {
        const uint32_t id = nextEid++;
        cg->edges.push_back(CoreEdge{id, fromSlot, toSlot, ex, std::move(weight), bandwidth});
        cg->outEdgeIndices[fromSlot].push_back(id);
        if (ex == OGMR_EXIT_KIND_FLOW) {
            cg->exitEdgeIndices[fromSlot][0].push_back(id);
        } else if (ex == OGMR_EXIT_KIND_MATCH) {
            cg->exitEdgeIndices[fromSlot][1].push_back(id);
        } else if (ex == OGMR_EXIT_KIND_REST) {
            cg->exitEdgeIndices[fromSlot][2].push_back(id);
        }
        inEdgeIndices[toSlot].push_back(id);
    };
    for (const auto& e : edges) {
        const auto fromSlot = outSlot(e.fromNode), toSlot = entrySlot(e.toNode);
        if (std::isinf(e.bandwidth)) {
            // Parallel instantaneous edges share the first edge's position and ID.
            bool merged = false;
            for (uint32_t ei : cg->outEdgeIndices[fromSlot]) {
                auto& ce = cg->edges[ei];
                if (ce.toNode == toSlot && ce.exitKind == e.exitKind && std::isinf(ce.bandwidth)) {
                    ce.weight.add(e.weight);
                    merged = true;
                    break;
                }
            }
            if (merged) continue;
        }
        appendCoreEdge(fromSlot, toSlot, e.exitKind, ExactScalar(e.weight), e.bandwidth);
    }
    for (uint32_t v = 0; v < nV; ++v) {
        if (isSplit(v)) {
            appendCoreEdge(entrySlot(v), outSlot(v), OGMR_EXIT_KIND_NONE,
                           ExactScalar(1.0), std::numeric_limits<double>::infinity());
        }
    }

    // Exact fixed-point `coreDrainCapExact` matching Lean Graph.lean:
    // Run nCV Bellman-Ford rounds, then check round nCV + 1 for amplifying finite-cap router cycles.
    auto exactBwEq = [](const ExactBw& a, const ExactBw& b) -> bool {
        if (a.isInf != b.isInf) return false;
        if (a.isInf) return true;
        return ExactPosRat::cmp(a.val, b.val) == 0;
    };

    auto evalDrainStep = [&](const CoreVec<ExactBw>& cur, CoreVec<ExactBw>& out) -> bool {
        bool changed = false;
        for (uint32_t u = 0; u < nCV; ++u) {
            ExactBw acc = ExactBw::infinity(alloc);
            for (uint32_t ei : cg->outEdgeIndices[u]) {
                const auto& ce = cg->edges[ei];
                if (!ce.weight.isPositive()) continue;
                if (isWorldOutSlot[u] && ce.exitKind != OGMR_EXIT_KIND_FLOW) continue;
                ExactBw downCap = ExactBw::infinity(alloc);
                if (isRouterSlot[ce.toNode]) {
                    const CompiledConvRoute* rt = lex.getRoute(slotMeasure[u], slotMeasure[ce.toNode]);
                    if (rt) {
                        downCap = ExactBw::divPos(cur[ce.toNode], ExactBw::fromExactPosRat(rt->exactRateProd));
                    }
                }
                const ExactBw bwEdge = ExactBw::fromDouble(alloc, ce.bandwidth);
                const ExactBw effEdge = ExactBw::min(bwEdge, downCap);
                ExactBw edgeCap = ExactBw::divPos(effEdge, ExactBw::fromExactPosRat(ce.weight.toExactPosRat(alloc)));
                if (!edgeCap.isInf) edgeCap.val.reduce();
                acc = ExactBw::min(acc, edgeCap);
            }
            if (!changed && !exactBwEq(acc, cur[u])) changed = true;
            out[u] = std::move(acc);
        }
        return changed;
    };

    const ExactBw kInfBw = ExactBw::infinity(alloc);
    CoreVec<ExactBw> drainCur(nCV, kInfBw, CoreAllocator<ExactBw>{alloc});
    CoreVec<ExactBw> drainNext(nCV, kInfBw, CoreAllocator<ExactBw>{alloc});
    bool drainConverged = false;
    for (uint32_t step = 0; step < nCV; ++step) {
        if (!evalDrainStep(drainCur, drainNext)) {
            drainConverged = true;
            break;
        }
        drainCur.swap(drainNext);
    }
    if (!drainConverged) {
        if (evalDrainStep(drainCur, drainNext)) {
            CoreVec<uint8_t> amp(nCV, 0u, CoreAllocator<uint8_t>{alloc});
            for (uint32_t u = 0; u < nCV; ++u) {
                if (!exactBwEq(drainNext[u], drainCur[u])) amp[u] = 1u;
            }
            for (uint32_t step = 0; step < nCV; ++step) {
                bool ampChanged = false;
                for (uint32_t u = 0; u < nCV; ++u) {
                    if (amp[u]) continue;
                    for (uint32_t ei : cg->outEdgeIndices[u]) {
                        const auto& ce = cg->edges[ei];
                        if (!ce.weight.isPositive()) continue;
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
                if (amp[u]) drainCur[u] = ExactBw::zero(alloc);
            }
        }
    }

    // Exact fixed-point `coreSupplyCapExact` matching Lean Graph.lean:
    // Fast-path convergence check on `activeRouters` first, falling into sparse exact rational
    // Howard Policy Iteration with SCC-topological M-matrix Gaussian elimination on cyclic router graphs.
    CoreVec<uint32_t> activeRouters{CoreAllocator<uint32_t>{alloc}};
    CoreVec<int32_t> routerToActiveIdx(nCV, -1, CoreAllocator<int32_t>{alloc});
    for (uint32_t u = 0; u < nCV; ++u) {
        if (!isRouterSlot[u] || isEntrySlot[u]) continue;
        bool hasActiveIn = false;
        for (uint32_t ei : inEdgeIndices[u]) {
            if (cg->edges[ei].weight.isPositive()) { hasActiveIn = true; break; }
        }
        if (hasActiveIn) {
            routerToActiveIdx[u] = static_cast<int32_t>(activeRouters.size());
            activeRouters.push_back(u);
        }
    }

    CoreVec<ExactBw> supCur(nCV, kInfBw, CoreAllocator<ExactBw>{alloc});
    if (!activeRouters.empty()) {
        auto evalSupplyStep = [&](const CoreVec<ExactBw>& cur, CoreVec<ExactBw>& out) -> bool {
            bool changed = false;
            for (uint32_t u : activeRouters) {
                ExactBw acc = ExactBw::zero(alloc);
                for (uint32_t ei : inEdgeIndices[u]) {
                    const auto& ce = cg->edges[ei];
                    if (!ce.weight.isPositive()) continue;
                    const ExactBw bwEdge = ExactBw::fromDouble(alloc, ce.bandwidth);
                    const ExactBw srcShare = ExactBw::min(
                        bwEdge, ExactBw::mul(ExactBw::fromExactPosRat(ce.weight.toExactPosRat(alloc)), cur[ce.fromNode]));
                    const CompiledConvRoute* rt = lex.getRoute(slotMeasure[ce.fromNode], slotMeasure[u]);
                    const ExactBw converted = rt
                        ? ExactBw::mul(ExactBw::fromExactPosRat(rt->exactRateProd), srcShare)
                        : kInfBw;
                    acc = ExactBw::add(acc, converted);
                    if (!acc.isInf) acc.val.reduce();
                }
                if (!changed && !exactBwEq(acc, cur[u])) changed = true;
                out[u] = std::move(acc);
            }
            return changed;
        };

        const size_t m = activeRouters.size();
        // An infinite initial estimate may be a spurious fixed point on a
        // contractive cycle. Only the induced active-router DAG may use it.
        const bool activeRoutersAcyclic = [&] {
            CoreVec<uint8_t> reach(checkedMulSize(m, m), 0u, alloc);
            for (const auto& ce : cg->edges) {
                const int32_t i = routerToActiveIdx[ce.fromNode];
                const int32_t j = routerToActiveIdx[ce.toNode];
                if (ce.weight.isPositive() && i >= 0 && j >= 0) {
                    reach[static_cast<size_t>(i) * m + static_cast<size_t>(j)] = 1u;
                }
            }
            warshallReach(static_cast<uint32_t>(m), reach);
            for (size_t i = 0; i < m; ++i) {
                if (reach[i * m + i]) return false;
            }
            return true;
        }();

        CoreVec<ExactBw> supNext(nCV, kInfBw, alloc);
        bool supConverged = false;
        if (activeRoutersAcyclic) {
            for (size_t step = 0; step <= m; ++step) {
                if (!evalSupplyStep(supCur, supNext)) {
                    supConverged = true;
                    break;
                }
                supCur.swap(supNext);
            }
        }
        if (!supConverged) {
            supCur.assign(nCV, kInfBw);
            const size_t maxPolicySteps = checkedAddSize(cg->edges.size(), 1u);

            struct PolicyRow {
                bool infInit = false;
                ExactPosRat bVal;
                CoreVec<std::pair<size_t, ExactPosRat>> aRow;

                explicit PolicyRow(AllocState a)
                    : infInit(false), bVal(ExactPosRat::zero(a)),
                      aRow(CoreAllocator<std::pair<size_t, ExactPosRat>>{a}) {}
            };

            auto runPolicyStep = [&](const CoreVec<ExactBw>& prevS, CoreVec<ExactBw>& outS) -> bool {
                CoreVec<PolicyRow> rows{CoreAllocator<PolicyRow>{alloc}};
                rows.reserve(m);
                for (size_t i = 0; i < m; ++i) {
                    const uint32_t u = activeRouters[i];
                    PolicyRow pr(alloc);
                    for (uint32_t ei : inEdgeIndices[u]) {
                        const auto& ce = cg->edges[ei];
                        if (!ce.weight.isPositive()) continue;
                        const CompiledConvRoute* rt = lex.getRoute(slotMeasure[ce.fromNode], slotMeasure[u]);
                        if (!rt) {
                            pr.infInit = true;
                            break;
                        }
                        ExactPosRat aE = ExactPosRat::mul(rt->exactRateProd, ce.weight.toExactPosRat(alloc));
                        aE.reduce();
                        const ExactBw cE = ExactBw::mul(ExactBw::fromExactPosRat(rt->exactRateProd),
                                                        ExactBw::fromDouble(alloc, ce.bandwidth));
                        bool useCap = false;
                        if (!cE.isInf) {
                            if (prevS[ce.fromNode].isInf) {
                                useCap = true;
                            } else {
                                const ExactPosRat rhs = ExactPosRat::mul(aE, prevS[ce.fromNode].val);
                                useCap = (ExactPosRat::cmp(cE.val, rhs) <= 0);
                            }
                        }
                        if (useCap) {
                            pr.bVal = ExactPosRat::add(pr.bVal, cE.val);
                            pr.bVal.reduce();
                        } else {
                            const int32_t j = routerToActiveIdx[ce.fromNode];
                            if (j < 0) {
                                pr.infInit = true;
                            } else {
                                pr.aRow.emplace_back(static_cast<size_t>(j), std::move(aE));
                            }
                        }
                    }
                    rows.push_back(std::move(pr));
                }

                // Propagate `.infinite` over the m active routers
                CoreVec<uint8_t> inf0(m, 0u, CoreAllocator<uint8_t>{alloc});
                for (size_t i = 0; i < m; ++i) inf0[i] = rows[i].infInit ? 1u : 0u;
                for (size_t step = 0; step < m; ++step) {
                    bool chg = false;
                    for (size_t i = 0; i < m; ++i) {
                        if (inf0[i]) continue;
                        for (const auto& [j, coef] : rows[i].aRow) {
                            if (!coef.isZero() && inf0[j]) {
                                inf0[i] = 1u;
                                chg = true;
                                break;
                            }
                        }
                    }
                    if (!chg) break;
                }

                // Condensed matA on finite subgraph + Warshall reachability (p -> i when matA[i][p] > 0)
                const size_t m2 = checkedMulSize(m, m);
                CoreVec<ExactPosRat> matA(m2, ExactPosRat::zero(alloc), CoreAllocator<ExactPosRat>{alloc});
                for (size_t i = 0; i < m; ++i) {
                    for (const auto& [j, coef] : rows[i].aRow) {
                        matA[i * m + j] = ExactPosRat::add(matA[i * m + j], coef);
                        matA[i * m + j].reduce();
                    }
                }
                CoreVec<uint8_t> reach(m2, 0u, CoreAllocator<uint8_t>{alloc});
                for (size_t p = 0; p < m; ++p) {
                    if (inf0[p]) continue;
                    for (size_t i = 0; i < m; ++i) {
                        if (!inf0[i] && !matA[i * m + p].isZero()) {
                            reach[p * m + i] = 1u;
                        }
                    }
                }
                warshallReach(static_cast<uint32_t>(m), reach);

                auto sameScc = [&](size_t i, size_t j) noexcept -> bool {
                    return (i == j) || (reach[i * m + j] != 0u && reach[j * m + i] != 0u);
                };

                struct SccGroup {
                    size_t rank = 0;
                    CoreVec<size_t> members;
                    explicit SccGroup(AllocState a) : rank(0), members(CoreAllocator<size_t>{a}) {}
                };
                CoreVec<SccGroup> sccs{CoreAllocator<SccGroup>{alloc}};
                for (size_t i = 0; i < m; ++i) {
                    if (inf0[i]) continue;
                    SccGroup g(alloc);
                    bool isRep = true;
                    for (size_t j = 0; j < m; ++j) {
                        if (sameScc(i, j)) {
                            if (j < i) { isRep = false; break; }
                            g.members.push_back(j);
                        }
                    }
                    if (!isRep) continue;
                    size_t strictAnc = 0;
                    for (size_t p = 0; p < m; ++p) {
                        if (reach[p * m + i] != 0u && reach[i * m + p] == 0u) ++strictAnc;
                    }
                    g.rank = strictAnc;
                    sccs.push_back(std::move(g));
                }
                std::sort(sccs.begin(), sccs.end(),
                    [](const SccGroup& a, const SccGroup& b) noexcept {
                        if (a.rank != b.rank) return a.rank < b.rank;
                        const size_t repA = a.members.empty() ? 0u : a.members[0];
                        const size_t repB = b.members.empty() ? 0u : b.members[0];
                        return repA < repB;
                    });

                CoreVec<uint8_t> stInf(m, 0u, CoreAllocator<uint8_t>{alloc});
                CoreVec<ExactPosRat> stVal(m, ExactPosRat::zero(alloc), CoreAllocator<ExactPosRat>{alloc});
                for (size_t i = 0; i < m; ++i) stInf[i] = inf0[i];

                for (const auto& scc : sccs) {
                    const size_t kLen = scc.members.size();
                    CoreVec<uint8_t> inScc(m, 0u, CoreAllocator<uint8_t>{alloc});
                    for (size_t idx : scc.members) inScc[idx] = 1u;

                    bool anyInfUp = false;
                    for (size_t idx : scc.members) {
                        for (const auto& [p, coef] : rows[idx].aRow) {
                            if (!inScc[p] && !coef.isZero() && stInf[p]) {
                                anyInfUp = true;
                                break;
                            }
                        }
                        if (anyInfUp) break;
                    }
                    if (anyInfUp) {
                        for (size_t idx : scc.members) { stInf[idx] = 1u; stVal[idx] = ExactPosRat::zero(alloc); }
                        continue;
                    }

                    CoreVec<ExactPosRat> rhsVec{CoreAllocator<ExactPosRat>{alloc}};
                    rhsVec.reserve(kLen);
                    for (size_t idx : scc.members) {
                        ExactPosRat rhs = rows[idx].bVal;
                        for (const auto& [p, coef] : rows[idx].aRow) {
                            if (!inScc[p] && !coef.isZero() && !stVal[p].isZero()) {
                                rhs = ExactPosRat::add(rhs, ExactPosRat::mul(coef, stVal[p]));
                                rhs.reduce();
                            }
                        }
                        rhsVec.push_back(std::move(rhs));
                    }

                    // Exact M-matrix Gaussian elimination (I - A_scc) x = rhsVec without pivoting
                    // (succeeds iff every diagonal pivot > 0 -> nonsingular M-matrix!)
                    const size_t augSize = checkedMulSize(kLen, checkedAddSize(kLen, 1u));
                    CoreVec<ExactSignedRat> aug(augSize, ExactSignedRat::zero(alloc),
                                                CoreAllocator<ExactSignedRat>{alloc});
                    for (size_t r = 0; r < kLen; ++r) {
                        const size_t uIdx = scc.members[r];
                        for (size_t c = 0; c < kLen; ++c) {
                            const size_t pIdx = scc.members[c];
                            const ExactSignedRat aUp = ExactSignedRat::fromPos(matA[uIdx * m + pIdx]);
                            aug[r * (kLen + 1u) + c] = (r == c)
                                ? ExactSignedRat::sub(ExactSignedRat::one(alloc), aUp)
                                : ExactSignedRat::negate(aUp);
                        }
                        aug[r * (kLen + 1u) + kLen] = ExactSignedRat::fromPos(rhsVec[r]);
                    }

                    bool mMatrixOk = true;
                    for (size_t k = 0; k < kLen; ++k) {
                        const ExactSignedRat piv = aug[k * (kLen + 1u) + k];
                        if (!piv.isPos()) {
                            mMatrixOk = false;
                            break;
                        }
                        for (size_t r = k + 1u; r < kLen; ++r) {
                            const ExactSignedRat aRk = aug[r * (kLen + 1u) + k];
                            if (aRk.isZero()) continue;
                            const ExactSignedRat fac = ExactSignedRat::div(aRk, piv);
                            aug[r * (kLen + 1u) + k] = ExactSignedRat::zero(alloc);
                            for (size_t c = k + 1u; c <= kLen; ++c) {
                                aug[r * (kLen + 1u) + c] = ExactSignedRat::sub(
                                    aug[r * (kLen + 1u) + c],
                                    ExactSignedRat::mul(fac, aug[k * (kLen + 1u) + c]));
                            }
                        }
                    }

                    if (mMatrixOk) {
                        CoreVec<ExactSignedRat> sol(kLen, ExactSignedRat::zero(alloc),
                                                    CoreAllocator<ExactSignedRat>{alloc});
                        for (size_t kRev = kLen; kRev > 0u; --kRev) {
                            const size_t k = kRev - 1u;
                            ExactSignedRat acc = aug[k * (kLen + 1u) + kLen];
                            for (size_t c = k + 1u; c < kLen; ++c) {
                                acc = ExactSignedRat::sub(
                                    acc, ExactSignedRat::mul(aug[k * (kLen + 1u) + c], sol[c]));
                            }
                            sol[k] = ExactSignedRat::div(acc, aug[k * (kLen + 1u) + k]);
                        }
                        for (size_t r = 0; r < kLen; ++r) {
                            const size_t idx = scc.members[r];
                            stInf[idx] = 0u;
                            stVal[idx] = sol[r].isPos() ? sol[r].mag : ExactPosRat::zero(alloc);
                        }
                    } else {
                        bool allPrevFin = true;
                        bool allZeroRhs = true;
                        for (size_t r = 0; r < kLen; ++r) {
                            const uint32_t u = activeRouters[scc.members[r]];
                            if (prevS[u].isInf) allPrevFin = false;
                            if (!rhsVec[r].isZero()) allZeroRhs = false;
                        }
                        if (allPrevFin && allZeroRhs) {
                            for (size_t idx : scc.members) {
                                const uint32_t u = activeRouters[idx];
                                stInf[idx] = 0u;
                                stVal[idx] = prevS[u].val;
                            }
                        } else {
                            for (size_t idx : scc.members) {
                                stInf[idx] = 1u;
                                stVal[idx] = ExactPosRat::zero(alloc);
                            }
                        }
                    }
                }

                bool anyChanged = false;
                for (uint32_t u = 0; u < nCV; ++u) outS[u] = kInfBw;
                for (size_t i = 0; i < m; ++i) {
                    const uint32_t u = activeRouters[i];
                    outS[u] = stInf[i] ? kInfBw : ExactBw(false, stVal[i]);
                    if (!anyChanged && !exactBwEq(outS[u], prevS[u])) anyChanged = true;
                }
                return anyChanged;
            };

            CoreVec<ExactBw> supVerify(nCV, kInfBw, CoreAllocator<ExactBw>{alloc});
            for (size_t step = 0; step < maxPolicySteps; ++step) {
                const bool chg = runPolicyStep(supCur, supNext);
                supCur.swap(supNext);
                if (!chg && !evalSupplyStep(supCur, supVerify)) break;
            }
        }
    }

    auto calcWorldOutTopoB = [&](uint32_t w) -> double {
        bool anyActive = false;
        ExactBw inAcc = ExactBw::zero(alloc);
        for (uint32_t ei : inEdgeIndices[w]) {
            const auto& ce = cg->edges[ei];
            if (!ce.weight.isPositive()) continue;
            anyActive = true;
            const ExactBw bwEdge = ExactBw::fromDouble(alloc, ce.bandwidth);
            const ExactBw srcShare = ExactBw::min(
                bwEdge, ExactBw::mul(ExactBw::fromExactPosRat(ce.weight.toExactPosRat(alloc)), supCur[ce.fromNode]));
            const CompiledConvRoute* rt = lex.getRoute(slotMeasure[ce.fromNode], slotMeasure[w]);
            const ExactBw converted = rt
                ? ExactBw::mul(ExactBw::fromExactPosRat(rt->exactRateProd), srcShare)
                : kInfBw;
            inAcc = ExactBw::add(inAcc, converted);
        }
        const ExactBw inCap = anyActive ? std::move(inAcc) : kInfBw;
        return ExactBw::min(inCap, drainCur[w]).projectTopoB();
    };

    // Populate lowered CoreNodes (2 * nV slots)
    cg->nodes.reserve(nCV);
    for (uint32_t idx = 0; idx < nCV; ++idx) {
        CoreNode cn(alloc);
        const uint32_t v = (idx < nV) ? idx : (idx - nV);
        const auto& nd = nodes[v];
        cn.measureIdx = nodeMeasureIdx[v];
        cn.measureId  = nd.measureId;

        if (idx < nV) {
            if (nd.conceptId != OGMR_CONCEPT_ID_NONE) {
                if (nd.threshold > 0.0) {
                    cn.kind      = CoreNodeKind::Lif;
                    cn.threshold = nd.threshold;
                    cn.leak      = nd.leak;
                } else {
                    cn.kind      = CoreNodeKind::WorldOut;
                    cn.conceptId = nd.conceptId;
                    cn.topoB     = calcWorldOutTopoB(idx);
                    const auto& cdef = lex.concepts[*nodeConceptIdx[v]];
                    cn.clampedParams.reserve(cdef.paramRanges.size());
                    for (size_t i = 0; i < cdef.paramRanges.size(); ++i) {
                        const double rawP = (i < nd.params.size()) ? nd.params[i] : 0.0;
                        cn.clampedParams.push_back(clampToRange(cdef.paramRanges[i], rawP));
                    }
                }
            } else {
                if (nd.threshold > 0.0) {
                    cn.kind      = CoreNodeKind::Lif;
                    cn.threshold = nd.threshold;
                    cn.leak      = nd.leak;
                } else {
                    cn.kind = CoreNodeKind::Router;
                }
            }
        } else {
            if (nd.conceptId != OGMR_CONCEPT_ID_NONE && nd.threshold > 0.0) {
                cn.kind      = CoreNodeKind::WorldOut;
                cn.conceptId = nd.conceptId;
                cn.topoB     = calcWorldOutTopoB(idx);
                const auto& cdef = lex.concepts[*nodeConceptIdx[v]];
                cn.clampedParams.reserve(cdef.paramRanges.size());
                for (size_t i = 0; i < cdef.paramRanges.size(); ++i) {
                    const double rawP = (i < nd.params.size()) ? nd.params[i] : 0.0;
                    cn.clampedParams.push_back(clampToRange(cdef.paramRanges[i], rawP));
                }
            } else {
                cn.kind = CoreNodeKind::Router;
            }
        }
        cg->nodes.push_back(std::move(cn));
    }

    // Populate Order-B canonical auto-IN entries
    cg->inEntries.reserve(canonIn.size());
    for (uint32_t v : canonIn) {
        InEntryDef entry;
        entry.targetNode = entrySlot(v);
        entry.measureIdx = nodeMeasureIdx[v];
        entry.measureId  = nodes[v].measureId;
        entry.topoB      = drainCur[entrySlot(v)].projectTopoB();
        cg->inEntries.push_back(entry);
    }

    // Compute Warshall reachability over positive-weight CoreEdges and condensation-DAG topoRankArr
    const size_t nCV2 = checkedMulSize(static_cast<size_t>(nCV), static_cast<size_t>(nCV));
    cg->reachArr.assign(nCV2, 0u);
    cg->zeroReachArr.assign(nCV2, 0u);
    cg->zeroActiveReachArr.assign(nCV2, 0u);
    for (const auto& ce : cg->edges) {
        if (ce.weight.isPositive()) {
            const size_t index = static_cast<size_t>(ce.fromNode) * nCV + ce.toNode;
            cg->reachArr[index] = 1u;
            if (std::isinf(ce.bandwidth)) {
                cg->zeroReachArr[index] = 1u;
                if (ce.exitKind != OGMR_EXIT_KIND_REST && ce.exitKind != OGMR_EXIT_KIND_MATCH)
                    cg->zeroActiveReachArr[index] = 1u;
            }
        }
    }
    warshallReach(nCV, cg->reachArr);
    warshallReach(nCV, cg->zeroReachArr);
    warshallReach(nCV, cg->zeroActiveReachArr);

    // Only reachable, amplifying conversions can expose sub-grid shares.
    cg->nodeExitConvShift.assign(nCV, 0);
    for (uint32_t v = 0; v < nCV; ++v) {
        auto& shift = cg->nodeExitConvShift[v];
        const auto from = cg->nodes[v].measureIdx;
        for (uint32_t u = 0; u < nCV; ++u) {
            const auto to = cg->nodes[u].measureIdx;
            if (from == to || !cg->reaches(v, u)) continue;
            const auto* route = lex.getRoute(from, to);
            if (route && route->exactRateProd.cmpOne() > 0)
                shift = std::max(shift, checkedExponent(route->exactRateProd.leadingExponent(), 1));
        }
    }

    cg->computeRoutingDistances(std::move(inEdgeIndices));

    cg->topoRankArr.assign(nCV, 0u);
    for (uint32_t v = 0; v < nCV; ++v) {
        uint32_t r = 0;
        for (uint32_t u = 0; u < nCV; ++u) {
            const bool rUV = (u == v) || (cg->reachArr[static_cast<size_t>(u) * nCV + v] != 0u);
            const bool rVU = (v == u) || (cg->reachArr[static_cast<size_t>(v) * nCV + u] != 0u);
            if (rUV && !rVU) {
                ++r;
            }
        }
        cg->topoRankArr[v] = r;
    }

    outGraph = std::move(cg);
    return OGMR_STATUS_OK;
}

} // namespace

/* ========================================================================= */
/* OgmrPatternBuilderImpl                                                    */
/* ========================================================================= */

OgmrStatus OgmrPatternBuilderImpl::addNode(const OgmrNodeDesc& desc, OgmrNodeId& outNodeId) {
    if (!isValidNodeBasic(desc.threshold, desc.leak)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (desc.paramCount > 0 && desc.params == nullptr) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    for (uint32_t i = 0; i < desc.paramCount; ++i) {
        if (!std::isfinite(desc.params[i])) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
    }

    OgmrMeasureId resolvedMeasure = OGMR_MEASURE_ID_NONE;
    if (desc.conceptId == OGMR_CONCEPT_ID_NONE) {
        if (desc.paramCount != 0) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (desc.measureId == OGMR_MEASURE_ID_NONE) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (!lexicon->findMeasureIdx(desc.measureId)) {
            return OGMR_STATUS_NOT_FOUND;
        }
        resolvedMeasure = desc.measureId;
    } else {
        auto cIdx = lexicon->findConceptIdx(desc.conceptId);
        if (!cIdx) {
            return OGMR_STATUS_NOT_FOUND;
        }
        const auto& cdef = lexicon->concepts[*cIdx];
        if (desc.paramCount != static_cast<uint32_t>(cdef.paramRanges.size())) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (desc.measureId != OGMR_MEASURE_ID_NONE) {
            if (cdef.boundMeasure != OGMR_MEASURE_ID_NONE && desc.measureId != cdef.boundMeasure) {
                return OGMR_STATUS_INVALID_ARGUMENT;
            }
            if (!lexicon->findMeasureIdx(desc.measureId)) {
                return OGMR_STATUS_NOT_FOUND;
            }
            resolvedMeasure = desc.measureId;
        } else {
            if (cdef.boundMeasure == OGMR_MEASURE_ID_NONE) {
                return OGMR_STATUS_INVALID_ARGUMENT;
            }
            resolvedMeasure = cdef.boundMeasure;
        }
    }
    if (nodes.size() >= UINT32_MAX) return OGMR_STATUS_OUT_OF_MEMORY;

    SurfaceNode nd(alloc);
    nd.measureId = resolvedMeasure;
    nd.conceptId = desc.conceptId;
    nd.threshold = desc.threshold;
    nd.leak      = desc.leak;
    nd.params.reserve(desc.paramCount);
    for (uint32_t i = 0; i < desc.paramCount; ++i) {
        nd.params.push_back(desc.params[i]);
    }
    nodes.push_back(std::move(nd));
    outNodeId = static_cast<OgmrNodeId>(nodes.size());
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrPatternBuilderImpl::addChannel(const OgmrChannelDesc& desc) {
    const uint32_t rawExit = loadRawEnumU32(&desc.exitKind);
    if (desc.fromNodeId == OGMR_NODE_ID_NONE ||
        desc.toNodeId == OGMR_NODE_ID_NONE ||
        rawExit > static_cast<uint32_t>(OGMR_EXIT_KIND_REST) ||
        !isValidChannelWeight(desc.weight) ||
        !isValidInternalBandwidth(desc.bandwidth)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (desc.fromNodeId > nodes.size() || desc.toNodeId > nodes.size()) {
        return OGMR_STATUS_NOT_FOUND;
    }
    const auto& srcNd = nodes[desc.fromNodeId - 1u];
    if (!isValidChannelExitRaw(srcNd.conceptId, rawExit)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (!canAppendEdge(edges.size(), edgeLimit)) return OGMR_STATUS_OUT_OF_MEMORY;
    edges.push_back(SurfaceEdge{
        desc.fromNodeId - 1u,
        desc.toNodeId - 1u,
        static_cast<OgmrExitKind>(rawExit),
        desc.weight,
        desc.bandwidth
    });
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrPatternBuilderImpl::buildPattern(IntrusivePtr<OgmrPatternImpl>& outPattern) const {
    CoreVec<uint32_t> mIdx{CoreAllocator<uint32_t>{alloc}};
    CoreVec<std::optional<uint32_t>> cIdx{CoreAllocator<std::optional<uint32_t>>{alloc}};
    CoreVec<uint32_t> inDeg{CoreAllocator<uint32_t>{alloc}};

    if (!validateFlowGraph(*lexicon, nodes, edges, /*requireAutoIn=*/false, alloc, mIdx, cIdx, inDeg)) {
        return OGMR_STATUS_VALIDATION_FAILED;
    }
    const auto lexHold = lexicon;
    const AllocState patternAlloc = alloc;
    IntrusivePtr<OgmrPatternImpl> pat(patternAlloc.create<OgmrPatternImpl>(patternAlloc, lexHold));
    pat->nodes = nodes;
    pat->edges = edges;
    outPattern = std::move(pat);
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrPatternBuilderImpl::buildGraph(IntrusivePtr<OgmrGraphImpl>& outGraph) const {
    return validateAndLowerFlowGraph(lexicon, nodes, edges, alloc, outGraph);
}

/* ========================================================================= */
/* OgmrCompositionBuilderImpl                                                */
/* ========================================================================= */

OgmrStatus OgmrCompositionBuilderImpl::addInstance(const IntrusivePtr<OgmrPatternImpl>& pattern,
                                                   OgmrInstanceId& outInstanceId) {
    if (pattern->lexicon->context.get() != lexicon->context.get()) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    for (const auto& nd : pattern->nodes) {
        if (!lexicon->findMeasureIdx(nd.measureId)) {
            return OGMR_STATUS_NOT_FOUND;
        }
        if (nd.conceptId != OGMR_CONCEPT_ID_NONE && !lexicon->findConceptIdx(nd.conceptId)) {
            return OGMR_STATUS_NOT_FOUND;
        }
    }
    if (instances.size() >= UINT32_MAX) return OGMR_STATUS_OUT_OF_MEMORY;
    instances.push_back(pattern);
    outInstanceId = static_cast<OgmrInstanceId>(instances.size());
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrCompositionBuilderImpl::addWire(const OgmrWireDesc& desc) {
    const uint32_t rawExit = loadRawEnumU32(&desc.exitKind);
    if (desc.fromInstanceId == OGMR_INSTANCE_ID_NONE ||
        desc.fromNodeId == OGMR_NODE_ID_NONE ||
        desc.toInstanceId == OGMR_INSTANCE_ID_NONE ||
        desc.toNodeId == OGMR_NODE_ID_NONE ||
        rawExit > static_cast<uint32_t>(OGMR_EXIT_KIND_REST) ||
        !isValidChannelWeight(desc.weight) ||
        !isValidInternalBandwidth(desc.bandwidth)) {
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
    if (!isValidChannelExitRaw(srcNd.conceptId, rawExit)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    OgmrWireDesc sanitized = desc;
    sanitized.exitKind = static_cast<OgmrExitKind>(rawExit);
    if (!canAppendEdge(wires.size(), edgeLimit)) return OGMR_STATUS_OUT_OF_MEMORY;
    wires.push_back(sanitized);
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrCompositionBuilderImpl::buildGraph(IntrusivePtr<OgmrGraphImpl>& outGraph) const {
    CoreVec<uint32_t> offsets(alloc);
    offsets.reserve(instances.size());
    size_t totalNodes = 0;
    size_t totalEdges = wires.size();
    for (const auto& inst : instances) {
        offsets.push_back(static_cast<uint32_t>(totalNodes));
        totalNodes = checkedAddSize(totalNodes, inst->nodes.size());
        totalEdges = checkedAddSize(totalEdges, inst->edges.size());
        if (totalNodes > UINT32_MAX / 2u || totalEdges > UINT32_MAX - totalNodes) {
            return OGMR_STATUS_OUT_OF_MEMORY;
        }
    }

    CoreVec<SurfaceNode> flatNodes{CoreAllocator<SurfaceNode>{alloc}};
    flatNodes.reserve(totalNodes);
    CoreVec<SurfaceEdge> flatEdges{CoreAllocator<SurfaceEdge>{alloc}};
    flatEdges.reserve(totalEdges);

    for (size_t i = 0; i < instances.size(); ++i) {
        const auto& pat = *instances[i];
        const uint32_t base = offsets[i];
        for (const auto& nd : pat.nodes) {
            flatNodes.push_back(nd);
        }
        for (const auto& e : pat.edges) {
            flatEdges.push_back(SurfaceEdge{
                base + e.fromNode,
                base + e.toNode,
                e.exitKind,
                e.weight,
                e.bandwidth
            });
        }
    }
    for (const auto& w : wires) {
        const uint32_t u = offsets[w.fromInstanceId - 1u] + (w.fromNodeId - 1u);
        const uint32_t v = offsets[w.toInstanceId - 1u] + (w.toNodeId - 1u);
        flatEdges.push_back(SurfaceEdge{u, v, w.exitKind, w.weight, w.bandwidth});
    }

    return validateAndLowerFlowGraph(lexicon, flatNodes, flatEdges, alloc, outGraph);
}
