#pragma once

#include "lexicon.hpp"

#include <array>
#include <cmath>
#include <utility>

namespace ogmr::detail {
inline constexpr bool canAppendEdge(size_t count, size_t limit = UINT32_MAX) noexcept {
    return count < limit;
}
} // namespace ogmr::detail

struct OgmrPatternImpl : public ogmr::detail::RefCounted<OgmrPatternImpl> {
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceNode> nodes;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceEdge> edges;

    OgmrPatternImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          nodes(ogmr::detail::CoreAllocator<ogmr::detail::SurfaceNode>{a}),
          edges(ogmr::detail::CoreAllocator<ogmr::detail::SurfaceEdge>{a}) {}
};

struct OgmrGraphImpl : public ogmr::detail::RefCounted<OgmrGraphImpl> {
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    uint32_t nCV = 0; // = 2 * nV
    ogmr::detail::CoreVec<ogmr::detail::CoreNode> nodes;
    ogmr::detail::CoreVec<ogmr::detail::InEntryDef> inEntries;
    ogmr::detail::CoreVec<ogmr::detail::CoreEdge> edges;
    ogmr::detail::CoreVec<uint8_t> reachArr;     // flat nCV * nCV Warshall matrix over positive-weight edges
    ogmr::detail::CoreVec<uint8_t> zeroReachArr; // positive, infinite-bandwidth edges only
    ogmr::detail::CoreVec<uint8_t> zeroActiveReachArr; // excludes contingent MATCH and REST exits
    ogmr::detail::CoreVec<uint32_t> topoRankArr; // size nCV condensation-DAG rank
    ogmr::detail::CoreVec<uint32_t> exitDist;
    ogmr::detail::CoreVec<uint32_t> contractDist;
    ogmr::detail::CoreVec<uint32_t> delayDist;
    ogmr::detail::CoreVec<uint32_t> fallbackDist;
    ogmr::detail::CoreVec<int64_t> nodeExitConvShift;
    ogmr::detail::CoreVec<uint32_t> dissipDist;

    // Pre-indexed adjacency lists preserving exact edge order for O(outdeg) runtime traversal
    ogmr::detail::CoreVec<ogmr::detail::CoreVec<uint32_t>> outEdgeIndices;
    ogmr::detail::CoreVec<ogmr::detail::CoreVec<uint32_t>> inEdgeIndices;
    // exitEdgeIndices[v][0] = FLOW, [1] = MATCH, [2] = REST
    ogmr::detail::CoreVec<std::array<ogmr::detail::CoreVec<uint32_t>, 3>> exitEdgeIndices;

    OgmrGraphImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          nodes(ogmr::detail::CoreAllocator<ogmr::detail::CoreNode>{a}),
          inEntries(ogmr::detail::CoreAllocator<ogmr::detail::InEntryDef>{a}),
          edges(ogmr::detail::CoreAllocator<ogmr::detail::CoreEdge>{a}),
          reachArr(ogmr::detail::CoreAllocator<uint8_t>{a}),
          zeroReachArr(a),
          zeroActiveReachArr(a),
          topoRankArr(ogmr::detail::CoreAllocator<uint32_t>{a}),
          exitDist(a),
          contractDist(a),
          delayDist(a),
          fallbackDist(a),
          nodeExitConvShift(a),
          dissipDist(a),
          outEdgeIndices(ogmr::detail::CoreAllocator<ogmr::detail::CoreVec<uint32_t>>{a}),
          inEdgeIndices(a),
          exitEdgeIndices(ogmr::detail::CoreAllocator<std::array<ogmr::detail::CoreVec<uint32_t>, 3>>{a}) {}

    inline bool reaches(uint32_t u, uint32_t v) const noexcept {
        if (u >= nCV || v >= nCV) return false;
        return reachArr[static_cast<size_t>(u) * nCV + v] != 0;
    }

    inline bool zeroReaches(uint32_t u, uint32_t v) const noexcept {
        return u < nCV && v < nCV && zeroReachArr[static_cast<size_t>(u) * nCV + v] != 0;
    }

    inline bool zeroActiveReaches(uint32_t u, uint32_t v) const noexcept {
        return u < nCV && v < nCV && zeroActiveReachArr[static_cast<size_t>(u) * nCV + v] != 0;
    }

    // Reverse BFS from all zero-distance seeds. An incoming positive
    // edge p -> u belongs to the same SCC exactly when u reaches p.
    void propagateDistances(ogmr::detail::CoreVec<uint32_t>& distance,
                            ogmr::detail::CoreVec<uint32_t>& queue,
                            const ogmr::detail::CoreVec<uint8_t>* excluded = nullptr) const {
        queue.clear();
        for (uint32_t u = 0; u < nCV; ++u) {
            if (distance[u] == 0u) queue.push_back(u);
        }
        for (size_t i = 0; i < queue.size(); ++i) {
            const uint32_t u = queue[i];
            for (uint32_t ei : inEdgeIndices[u]) {
                const auto& ce = edges[ei];
                const uint32_t p = ce.fromNode;
                if (excluded && (*excluded)[p]) continue;
                if (distance[p] == UINT32_MAX && ce.weight.isPositive() && reaches(u, p)) {
                    distance[p] = distance[u] + 1u;
                    queue.push_back(p);
                }
            }
        }
    }

    void computeRoutingDistances(ogmr::detail::CoreVec<ogmr::detail::CoreVec<uint32_t>> incoming) {
        inEdgeIndices = std::move(incoming);
        exitDist.assign(nCV, UINT32_MAX);
        contractDist.assign(nCV, UINT32_MAX);
        delayDist.assign(nCV, UINT32_MAX);
        fallbackDist.assign(nCV, UINT32_MAX);
        dissipDist.assign(nCV, UINT32_MAX);
        for (uint32_t u = 0; u < nCV; ++u) {
            const auto& node = nodes[u];
            if (node.kind == ogmr::detail::CoreNodeKind::WorldOut) exitDist[u] = 0u;
            if (node.kind == ogmr::detail::CoreNodeKind::Lif) {
                fallbackDist[u] = 0u;
                if (node.leak > 0.0) dissipDist[u] = 0u;
            }
            ogmr::detail::ExactScalar sum(alloc);
            for (uint32_t ei : outEdgeIndices[u]) {
                const auto& ce = edges[ei];
                if (!ce.weight.isPositive()) continue;
                sum.add(ce.weight);
                if (!reaches(ce.toNode, u)) {
                    exitDist[u] = 0u;
                } else {
                    if (lexicon->isContractiveRoute(node.measureIdx, nodes[ce.toNode].measureIdx))
                        contractDist[u] = 0u;
                    if (!std::isinf(ce.bandwidth)) delayDist[u] = 0u;
                }
            }
            if (sum.cmp(1.0) < 0) exitDist[u] = 0u;
        }
        ogmr::detail::CoreVec<uint32_t> queue(alloc);
        queue.reserve(nCV);
        propagateDistances(exitDist, queue);
        propagateDistances(contractDist, queue);
        propagateDistances(delayDist, queue);
        propagateDistances(fallbackDist, queue);
        propagateDistances(dissipDist, queue);
    }

    inline std::array<uint32_t, 4> edgeExitDist(
        uint32_t srcNode, const ogmr::detail::CoreEdge& ce) const noexcept {
        const auto dst = ce.toNode;
        if (!reaches(dst, srcNode)) return {0u, 0u, 0u, 0u};
        const auto satAdd1 = [](uint32_t d) noexcept { return d == UINT32_MAX ? d : d + 1u; };
        const bool contracts = lexicon->isContractiveRoute(nodes[srcNode].measureIdx, nodes[dst].measureIdx);
        const uint32_t d0 = satAdd1(exitDist[dst]);
        const uint32_t d1 = contracts ? 0u : satAdd1(contractDist[dst]);
        const uint32_t d2 = std::isinf(ce.bandwidth) ? satAdd1(delayDist[dst]) : 0u;
        const uint32_t d3 = dst == srcNode ? UINT32_MAX : satAdd1(fallbackDist[dst]);
        return {d0, d1, d2, d3};
    }

    uint32_t topoRank(uint32_t v) const noexcept {
        return (v < nCV) ? topoRankArr[v] : 0u;
    }

    const ogmr::detail::CoreVec<uint32_t>& exitEdgesOf(uint32_t v, OgmrExitKind ex) const noexcept {
        const size_t idx = (ex == OGMR_EXIT_KIND_FLOW) ? 0u :
                           (ex == OGMR_EXIT_KIND_MATCH) ? 1u : 2u;
        return exitEdgeIndices[v][idx];
    }
};

struct OgmrPatternBuilderImpl : public ogmr::detail::RefCounted<OgmrPatternBuilderImpl> {
    uint32_t activeOpDepth = 0;
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceNode> nodes;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceEdge> edges;
    size_t edgeLimit = UINT32_MAX;

    OgmrPatternBuilderImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          nodes(ogmr::detail::CoreAllocator<ogmr::detail::SurfaceNode>{a}),
          edges(ogmr::detail::CoreAllocator<ogmr::detail::SurfaceEdge>{a}) {}

    OgmrStatus addNode(const OgmrNodeDesc& desc, OgmrNodeId& outNodeId);
    OgmrStatus addChannel(const OgmrChannelDesc& desc);
    OgmrStatus buildPattern(ogmr::detail::IntrusivePtr<OgmrPatternImpl>& outPattern) const;
    OgmrStatus buildGraph(ogmr::detail::IntrusivePtr<OgmrGraphImpl>& outGraph) const;
};

struct OgmrCompositionBuilderImpl : public ogmr::detail::RefCounted<OgmrCompositionBuilderImpl> {
    uint32_t activeOpDepth = 0;
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    ogmr::detail::CoreVec<ogmr::detail::IntrusivePtr<OgmrPatternImpl>> instances;
    ogmr::detail::CoreVec<OgmrWireDesc> wires;
    size_t edgeLimit = UINT32_MAX;

    OgmrCompositionBuilderImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          instances(ogmr::detail::CoreAllocator<ogmr::detail::IntrusivePtr<OgmrPatternImpl>>{a}),
          wires(ogmr::detail::CoreAllocator<OgmrWireDesc>{a}) {}

    OgmrStatus addInstance(const ogmr::detail::IntrusivePtr<OgmrPatternImpl>& pattern, OgmrInstanceId& outInstanceId);
    OgmrStatus addWire(const OgmrWireDesc& desc);
    OgmrStatus buildGraph(ogmr::detail::IntrusivePtr<OgmrGraphImpl>& outGraph) const;
};
