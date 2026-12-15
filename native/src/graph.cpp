#include "graph.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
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

struct ZeroEdge {
    uint32_t u = 0;
    uint32_t v = 0;
    ExactPosRat weightedGain;

    ZeroEdge(uint32_t u_, uint32_t v_, ExactPosRat g) noexcept
        : u(u_), v(v_), weightedGain(std::move(g)) {}
};

// Exact Perron-Frobenius Rule 4 check over all B = +INFINITY, w > 0 edges
// from pure internal nodes (.router / .lif) and FLOW exits of world-action nodes.
// Uses exact rational arithmetic via lex.invValuation (zero exp() overflow/underflow, zero epsilon).
bool validateRule4ZeroLatencyCycles(const OgmrLexiconImpl& lex,
                                    const CoreVec<SurfaceNode>& nodes,
                                    const CoreVec<uint32_t>& nodeMeasureIdx,
                                    const CoreVec<SurfaceEdge>& edges,
                                    AllocState alloc) {
    const uint32_t nV = static_cast<uint32_t>(nodes.size());
    CoreVec<ZeroEdge> zeroEdges{CoreAllocator<ZeroEdge>{alloc}};
    for (const auto& e : edges) {
        if (!(std::isinf(e.bandwidth) && e.bandwidth > 0.0)) continue;
        if (!(e.weight > 0.0)) continue;
        const bool isAction = (nodes[e.fromNode].conceptId != OGMR_CONCEPT_ID_NONE);
        if (isAction && e.exitKind != OGMR_EXIT_KIND_FLOW) continue;
        const uint32_t mu = nodeMeasureIdx[e.fromNode];
        const uint32_t mv = nodeMeasureIdx[e.toNode];
        const CompiledConvRoute* rt = lex.getRoute(mu, mv);
        if (!rt) return false;
        // V(mv) / V(mu) == invV(mu) / invV(mv)
        ExactPosRat wRat = ExactPosRat::fromPositiveDouble(alloc, e.weight);
        ExactPosRat wr = ExactPosRat::mul(wRat, rt->exactRateProd);
        ExactPosRat ratioV = ExactPosRat::div(lex.invValuation[mu], lex.invValuation[mv]);
        ExactPosRat wg = ExactPosRat::mul(wr, ratioV);
        zeroEdges.emplace_back(e.fromNode, e.toNode, std::move(wg));
    }
    if (zeroEdges.empty()) return true;

    CoreVec<uint8_t> reach(static_cast<size_t>(nV) * nV, 0u, CoreAllocator<uint8_t>{alloc});
    for (const auto& ze : zeroEdges) {
        reach[static_cast<size_t>(ze.u) * nV + ze.v] = 1u;
    }
    warshallReach(nV, reach);

    for (uint32_t u = 0; u < nV; ++u) {
        if (!reach[static_cast<size_t>(u) * nV + u]) continue;
        bool allLeOne = true;
        bool anyLtOne = false;
        for (uint32_t x = 0; x < nV; ++x) {
            if (!reach[static_cast<size_t>(u) * nV + x] ||
                !reach[static_cast<size_t>(x) * nV + u]) {
                continue;
            }
            bool hasTerm = false;
            ExactPosRat s(alloc);
            for (const auto& ze : zeroEdges) {
                if (ze.u == x &&
                    reach[static_cast<size_t>(u) * nV + ze.v] &&
                    reach[static_cast<size_t>(ze.v) * nV + u]) {
                    if (!hasTerm) {
                        s = ze.weightedGain;
                        hasTerm = true;
                    } else {
                        s = ExactPosRat::add(s, ze.weightedGain);
                    }
                }
            }
            if (!hasTerm) {
                anyLtOne = true;
            } else {
                const int c = s.cmpOne();
                if (c > 0) {
                    allLeOne = false;
                    break;
                }
                if (c < 0) {
                    anyLtOne = true;
                }
            }
        }
        if (!allLeOne || !anyLtOne) {
            return false;
        }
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

        outInDeg[e.toNode] += 1u;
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

// Compute Order-B canonical auto-IN node order matching Graph.lean's nV-round `topoSig`
// in polynomial time using prefix-free rank compression with EXACT BigUint unfolded signature lengths
// (zero binary64 rounding collisions even for high-branching graphs exceeding 2^53 unfolded length).
struct ChildSigTuple {
    int exitCode = 0;
    double weight = 0.0;
    uint8_t bwIsFinite = 0; // 0 = infinite (< finite), 1 = finite
    double bwVal = 0.0;
    uint32_t subLenRank = 0; // exact rank of BigUint unfolded signature length
    uint32_t subRank = 0;

    bool operator<(const ChildSigTuple& o) const noexcept {
        if (exitCode != o.exitCode) return exitCode < o.exitCode;
        if (weight != o.weight) return weight < o.weight;
        if (bwIsFinite != o.bwIsFinite) return bwIsFinite < o.bwIsFinite;
        if (bwIsFinite != 0 && bwVal != o.bwVal) return bwVal < o.bwVal;
        if (subLenRank != o.subLenRank) return subLenRank < o.subLenRank;
        return subRank < o.subRank;
    }

    bool operator==(const ChildSigTuple& o) const noexcept {
        return exitCode == o.exitCode &&
               weight == o.weight &&
               bwIsFinite == o.bwIsFinite &&
               (bwIsFinite == 0 || bwVal == o.bwVal) &&
               subLenRank == o.subLenRank &&
               subRank == o.subRank;
    }
};

CoreVec<uint32_t> computeCanonicalAutoInNodes(const OgmrLexiconImpl& lex,
                                              const CoreVec<SurfaceNode>& nodes,
                                              const CoreVec<uint32_t>& nodeMeasureIdx,
                                              const CoreVec<std::optional<uint32_t>>& nodeConceptIdx,
                                              const CoreVec<SurfaceEdge>& edges,
                                              const CoreVec<uint32_t>& inDeg,
                                              AllocState alloc) {
    const uint32_t nV = static_cast<uint32_t>(nodes.size());

    // Build prefix-free local encoding matching `encodeNodeLocal` in Graph.lean
    CoreVec<CoreVec<double>> localEnc{CoreAllocator<CoreVec<double>>{alloc}};
    localEnc.reserve(nV);
    for (uint32_t v = 0; v < nV; ++v) {
        CoreVec<double> enc{CoreAllocator<double>{alloc}};
        enc.push_back(static_cast<double>(nodeMeasureIdx[v]));
        enc.push_back(nodes[v].threshold);
        enc.push_back(nodes[v].leak);
        if (!nodeConceptIdx[v]) {
            enc.push_back(0.0);
        } else {
            const uint32_t cIdx = *nodeConceptIdx[v];
            const auto& cdef = lex.concepts[cIdx];
            enc.push_back(1.0);
            enc.push_back(static_cast<double>(cIdx));
            enc.push_back(static_cast<double>(cdef.paramRanges.size()));
            for (size_t i = 0; i < cdef.paramRanges.size(); ++i) {
                const double rawP = (i < nodes[v].params.size()) ? nodes[v].params[i] : 0.0;
                enc.push_back(clampToRange(cdef.paramRanges[i], rawP));
            }
        }
        localEnc.push_back(std::move(enc));
    }

    // Round 0 ranks & exact BigUint unfolded signature lengths
    CoreVec<uint32_t> order(nV, 0u, CoreAllocator<uint32_t>{alloc});
    CoreVec<uint32_t> rank(nV, 0u, CoreAllocator<uint32_t>{alloc});
    CoreVec<uint32_t> lenRank(nV, 0u, CoreAllocator<uint32_t>{alloc});
    CoreVec<BigUint> sigLen{CoreAllocator<BigUint>{alloc}};
    sigLen.reserve(nV);
    for (uint32_t v = 0; v < nV; ++v) {
        order[v] = v;
        sigLen.push_back(BigUint::fromU64(alloc, static_cast<uint64_t>(localEnc[v].size())));
    }

    auto computeLenRanks = [&](const CoreVec<BigUint>& lens, CoreVec<uint32_t>& outRanks) {
        for (uint32_t v = 0; v < nV; ++v) order[v] = v;
        std::sort(order.begin(), order.end(),
            [&](uint32_t a, uint32_t b) noexcept { return lens[a] < lens[b]; });
        uint32_t lr = 0;
        for (uint32_t i = 0; i < nV; ++i) {
            if (i > 0 && lens[order[i - 1]] < lens[order[i]]) {
                ++lr;
            }
            outRanks[order[i]] = lr;
        }
    };
    computeLenRanks(sigLen, lenRank);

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

    // nV forward Weisfeiler-Lehman rounds matching `topoSig clex g nV`
    CoreVec<CoreVec<ChildSigTuple>> roundChildren{CoreAllocator<CoreVec<ChildSigTuple>>{alloc}};
    roundChildren.reserve(nV);
    for (uint32_t v = 0; v < nV; ++v) {
        roundChildren.emplace_back(CoreAllocator<ChildSigTuple>{alloc});
    }
    CoreVec<BigUint> nextSigLen{CoreAllocator<BigUint>{alloc}};
    nextSigLen.reserve(nV);
    for (uint32_t v = 0; v < nV; ++v) nextSigLen.emplace_back(alloc);
    CoreVec<uint32_t> nextRank(nV, 0u, CoreAllocator<uint32_t>{alloc});

    // Exact nV-round bottom-up signature refinement (skipped cleanly when graph has no internal edges).
    if (!edges.empty()) {
    for (uint32_t round = 0; round < nV; ++round) {
        for (uint32_t v = 0; v < nV; ++v) {
            auto& chs = roundChildren[v];
            chs.clear();
            chs.reserve(posOut[v].size());
            BigUint lenSum = BigUint::fromU64(alloc, static_cast<uint64_t>(localEnc[v].size()) + 1ull);
            for (uint32_t ei : posOut[v]) {
                const auto& e = edges[ei];
                const bool isInf = std::isinf(e.bandwidth) && e.bandwidth > 0.0;
                ChildSigTuple tup;
                tup.exitCode = exitKindCode(e.exitKind);
                tup.weight = e.weight;
                tup.bwIsFinite = isInf ? 0u : 1u;
                tup.bwVal = isInf ? 0.0 : e.bandwidth;
                tup.subLenRank = lenRank[e.toNode];
                tup.subRank = rank[e.toNode];
                chs.push_back(tup);
                lenSum.addU64(2ull + (isInf ? 1ull : 2ull) + 1ull);
                lenSum.addInPlace(sigLen[e.toNode]);
            }
            std::sort(chs.begin(), chs.end());
            nextSigLen[v] = std::move(lenSum);
        }

        auto roundLess = [&](uint32_t a, uint32_t b) noexcept {
            if (localLess(a, b)) return true;
            if (localLess(b, a)) return false;
            const auto& ca = roundChildren[a];
            const auto& cb = roundChildren[b];
            if (ca.size() != cb.size()) return ca.size() < cb.size();
            return std::lexicographical_compare(ca.begin(), ca.end(), cb.begin(), cb.end());
        };

        for (uint32_t v = 0; v < nV; ++v) order[v] = v;
        std::sort(order.begin(), order.end(), roundLess);
        uint32_t r = 0;
        for (uint32_t i = 0; i < nV; ++i) {
            if (i > 0 && roundLess(order[i - 1], order[i])) {
                ++r;
            }
            nextRank[order[i]] = r;
        }
        rank.swap(nextRank);
        sigLen.swap(nextSigLen);
        computeLenRanks(sigLen, lenRank);
    }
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

    if (!validateFlowGraph(lex, nodes, edges, /*requireAutoIn=*/true, alloc,
                           nodeMeasureIdx, nodeConceptIdx, inDeg)) {
        return OGMR_STATUS_VALIDATION_FAILED;
    }

    const uint32_t nV = static_cast<uint32_t>(nodes.size());
    const uint32_t nCV = 2u * nV;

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

    IntrusivePtr<OgmrGraphImpl> cg(alloc.create<OgmrGraphImpl>(alloc, lexPtr));
    cg->nCV = nCV;

    // Construct lowered CoreEdges (surface edges first, then .lif -> .worldOut split bridges)
    cg->edges.reserve(edges.size() + nV);
    uint32_t nextEid = 0;
    for (const auto& e : edges) {
        CoreEdge ce;
        ce.edgeId    = nextEid++;
        ce.fromNode  = outSlot(e.fromNode);
        ce.toNode    = entrySlot(e.toNode);
        ce.exitKind  = e.exitKind;
        ce.weight    = e.weight;
        ce.bandwidth = e.bandwidth;
        cg->edges.push_back(ce);
    }
    for (uint32_t v = 0; v < nV; ++v) {
        if (isSplit(v)) {
            CoreEdge bridge;
            bridge.edgeId    = nextEid++;
            bridge.fromNode  = entrySlot(v);
            bridge.toNode    = outSlot(v);
            bridge.exitKind  = OGMR_EXIT_KIND_NONE;
            bridge.weight    = 1.0;
            bridge.bandwidth = std::numeric_limits<double>::infinity();
            cg->edges.push_back(bridge);
        }
    }

    // Build adjacency lists once for both topoB DP and runtime execution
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
    for (uint32_t i = 0; i < static_cast<uint32_t>(cg->edges.size()); ++i) {
        const auto& ce = cg->edges[i];
        cg->outEdgeIndices[ce.fromNode].push_back(i);
        if (ce.exitKind == OGMR_EXIT_KIND_FLOW) {
            cg->exitEdgeIndices[ce.fromNode][0].push_back(i);
        } else if (ce.exitKind == OGMR_EXIT_KIND_MATCH) {
            cg->exitEdgeIndices[ce.fromNode][1].push_back(i);
        } else if (ce.exitKind == OGMR_EXIT_KIND_REST) {
            cg->exitEdgeIndices[ce.fromNode][2].push_back(i);
        }
        inEdgeIndices[ce.toNode].push_back(i);
    }

    // Bottom-up DP for `coreDrainCap` (nCV iterations with fixed-point early exit) using exact rational ExactBw
    // (100% edge-order invariant, zero intermediate overflow/underflow, finite capacities stay finite).
    auto exactBwEq = [](const ExactBw& a, const ExactBw& b) -> bool {
        if (a.isInf != b.isInf) return false;
        if (a.isInf) return true;
        return ExactPosRat::cmp(a.val, b.val) == 0;
    };

    const ExactBw kInfBw = ExactBw::infinity(alloc);
    CoreVec<ExactBw> drainCur(nCV, kInfBw, CoreAllocator<ExactBw>{alloc});
    CoreVec<ExactBw> drainNext(nCV, kInfBw, CoreAllocator<ExactBw>{alloc});
    for (uint32_t step = 0; step < nCV; ++step) {
        bool changed = false;
        for (uint32_t u = 0; u < nCV; ++u) {
            ExactBw acc = kInfBw;
            for (uint32_t ei : cg->outEdgeIndices[u]) {
                const auto& ce = cg->edges[ei];
                if (!(ce.weight > 0.0)) continue;
                if (isWorldOutSlot[u] && ce.exitKind != OGMR_EXIT_KIND_FLOW) continue;
                ExactBw downCap = kInfBw;
                if (isRouterSlot[ce.toNode]) {
                    const CompiledConvRoute* rt = lex.getRoute(slotMeasure[u], slotMeasure[ce.toNode]);
                    if (rt) {
                        downCap = ExactBw::divPos(drainCur[ce.toNode], ExactBw::fromExactPosRat(rt->exactRateProd));
                    }
                }
                const ExactBw bwEdge = ExactBw::fromDouble(alloc, ce.bandwidth);
                const ExactBw effEdge = ExactBw::min(bwEdge, downCap);
                acc = ExactBw::min(acc, ExactBw::divPos(effEdge, ExactBw::fromDouble(alloc, ce.weight)));
            }
            if (!changed && !exactBwEq(acc, drainCur[u])) changed = true;
            drainNext[u] = std::move(acc);
        }
        drainCur.swap(drainNext);
        if (!changed) break;
    }

    // Bottom-up DP for `coreSupplyCap` (nCV iterations with fixed-point early exit) using exact rational ExactBw
    CoreVec<ExactBw> supCur(nCV, kInfBw, CoreAllocator<ExactBw>{alloc});
    CoreVec<ExactBw> supNext(nCV, kInfBw, CoreAllocator<ExactBw>{alloc});
    for (uint32_t step = 0; step < nCV; ++step) {
        bool changed = false;
        for (uint32_t u = 0; u < nCV; ++u) {
            if (!isRouterSlot[u] || isEntrySlot[u]) {
                supNext[u] = kInfBw;
                if (!changed && !supCur[u].isInf) changed = true;
                continue;
            }
            bool anyActive = false;
            ExactBw acc = ExactBw::zero(alloc);
            for (uint32_t ei : inEdgeIndices[u]) {
                const auto& ce = cg->edges[ei];
                if (!(ce.weight > 0.0)) continue;
                anyActive = true;
                const ExactBw bwEdge = ExactBw::fromDouble(alloc, ce.bandwidth);
                const ExactBw srcShare = ExactBw::min(
                    bwEdge, ExactBw::mul(ExactBw::fromDouble(alloc, ce.weight), supCur[ce.fromNode]));
                const CompiledConvRoute* rt = lex.getRoute(slotMeasure[ce.fromNode], slotMeasure[u]);
                const ExactBw converted = rt
                    ? ExactBw::mul(ExactBw::fromExactPosRat(rt->exactRateProd), srcShare)
                    : kInfBw;
                acc = ExactBw::add(acc, converted);
            }
            ExactBw nxt = anyActive ? std::move(acc) : kInfBw;
            if (!changed && !exactBwEq(nxt, supCur[u])) changed = true;
            supNext[u] = std::move(nxt);
        }
        supCur.swap(supNext);
        if (!changed) break;
    }

    auto calcWorldOutTopoB = [&](uint32_t w) -> double {
        bool anyActive = false;
        ExactBw inAcc = ExactBw::zero(alloc);
        for (uint32_t ei : inEdgeIndices[w]) {
            const auto& ce = cg->edges[ei];
            if (!(ce.weight > 0.0)) continue;
            anyActive = true;
            const ExactBw bwEdge = ExactBw::fromDouble(alloc, ce.bandwidth);
            const ExactBw srcShare = ExactBw::min(
                bwEdge, ExactBw::mul(ExactBw::fromDouble(alloc, ce.weight), supCur[ce.fromNode]));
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
    cg->reachArr.assign(static_cast<size_t>(nCV) * nCV, 0u);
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
            if (!lexicon->findMeasureIdx(desc.measureId)) {
                return OGMR_STATUS_NOT_FOUND;
            }
            if (cdef.boundMeasure != OGMR_MEASURE_ID_NONE && desc.measureId != cdef.boundMeasure) {
                return OGMR_STATUS_INVALID_ARGUMENT;
            }
            resolvedMeasure = desc.measureId;
        } else {
            if (cdef.boundMeasure == OGMR_MEASURE_ID_NONE) {
                return OGMR_STATUS_INVALID_ARGUMENT;
            }
            resolvedMeasure = cdef.boundMeasure;
        }
    }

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
    IntrusivePtr<OgmrPatternImpl> pat(alloc.create<OgmrPatternImpl>(alloc, lexicon));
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
    wires.push_back(sanitized);
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrCompositionBuilderImpl::buildGraph(IntrusivePtr<OgmrGraphImpl>& outGraph) const {
    CoreVec<uint32_t> offsets{CoreAllocator<uint32_t>{alloc}};
    offsets.reserve(instances.size());
    uint32_t totalNodes = 0;
    size_t totalEdges = wires.size();
    for (const auto& inst : instances) {
        offsets.push_back(totalNodes);
        totalNodes += static_cast<uint32_t>(inst->nodes.size());
        totalEdges += inst->edges.size();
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
