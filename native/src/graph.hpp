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
    ogmr::detail::CoreVec<ogmr::detail::CoreString> localNodeNames;

    OgmrPatternImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          nodes(a),
          edges(a),
          localNodeNames(a) {}

    uint32_t getNodeCount() const noexcept { return static_cast<uint32_t>(nodes.size()); }
    OgmrStatus getNodeAt(uint32_t index, OgmrNodeInfo& outInfo) const noexcept;
    OgmrStatus getNodeInfo(OgmrNodeId nodeId, OgmrNodeInfo& outInfo) const noexcept;
    uint32_t getChannelCount() const noexcept { return static_cast<uint32_t>(edges.size()); }
    OgmrStatus getChannelAt(uint32_t index, OgmrChannelInfo& outInfo) const noexcept;
};

struct OgmrGraphImpl : public ogmr::detail::RefCounted<OgmrGraphImpl> {
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    uint32_t nCV = 0; // = 2 * nV
    ogmr::detail::CoreVec<ogmr::detail::CoreNode> nodes;
    ogmr::detail::CoreVec<ogmr::detail::InEntryDef> inEntries;
    ogmr::detail::CoreVec<ogmr::detail::CoreEdge> edges;
    ogmr::detail::CoreVec<uint8_t> reachArr;     // flat nCV * nCV Warshall matrix over positive-weight edges
    ogmr::detail::CoreVec<uint32_t> topoRankArr; // size nCV condensation-DAG rank

    // Pre-indexed adjacency lists preserving exact edge order for O(outdeg) runtime traversal
    ogmr::detail::CoreVec<ogmr::detail::CoreVec<uint32_t>> outEdgeIndices;
    // exitEdgeIndices[v][0] = FLOW, [1] = MATCH, [2] = REST
    ogmr::detail::CoreVec<std::array<ogmr::detail::CoreVec<uint32_t>, 3>> exitEdgeIndices;
    // Exact compile-time full-split flags (sum(exactWeight) == 1) per node / action exit kind
    ogmr::detail::CoreVec<uint8_t> outFullSplit;
    ogmr::detail::CoreVec<std::array<uint8_t, 3>> exitFullSplit;
    // Precomputed O(1) runtime weights: FLOW weight in [0, 1] and complement weights (1 - sum w_i)
    ogmr::detail::CoreVec<double> exitFlowWeight;
    ogmr::detail::CoreVec<ogmr::detail::ScaledPos> outRemWeight;
    ogmr::detail::CoreVec<std::array<ogmr::detail::ScaledPos, 3>> exitRemWeight;
    uint32_t maxOutDegree = 0;

    OgmrGraphImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          nodes(a),
          inEntries(a),
          edges(a),
          reachArr(a),
          topoRankArr(a),
          outEdgeIndices(a),
          exitEdgeIndices(a),
          outFullSplit(a),
          exitFullSplit(a),
          exitFlowWeight(a),
          outRemWeight(a),
          exitRemWeight(a) {}

    inline bool reaches(uint32_t u, uint32_t v) const noexcept {
        if (u >= nCV || v >= nCV) return false;
        return reachArr[static_cast<size_t>(u) * nCV + v] != 0;
    }

    uint32_t topoRank(uint32_t v) const noexcept {
        return (v < nCV) ? topoRankArr[v] : 0u;
    }

    const ogmr::detail::CoreVec<uint32_t>& exitEdgesOf(uint32_t v, OgmrExitKind ex) const noexcept {
        const size_t idx = (ex == OGMR_EXIT_KIND_FLOW) ? 0u :
                           (ex == OGMR_EXIT_KIND_MATCH) ? 1u : 2u;
        return exitEdgeIndices[v][idx];
    }

    uint32_t getEntryCount() const noexcept { return static_cast<uint32_t>(inEntries.size()); }
    OgmrStatus getEntryAt(uint32_t index, OgmrGraphEntryInfo& outInfo) const noexcept;
};

struct OgmrPatternBuilderImpl : public ogmr::detail::RefCounted<OgmrPatternBuilderImpl> {
    uint32_t activeOpDepth = 0;
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceNode> nodes;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceEdge> edges;
    ogmr::detail::CoreVec<ogmr::detail::CoreString> localNodeNames;
    size_t edgeLimit = UINT32_MAX;

    OgmrPatternBuilderImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          nodes(a),
          edges(a),
          localNodeNames(a) {}

    void clear() noexcept {
        nodes.clear();
        edges.clear();
        localNodeNames.clear();
    }

    void swapStaging(ogmr::detail::CoreVec<ogmr::detail::SurfaceNode>& n,
                     ogmr::detail::CoreVec<ogmr::detail::SurfaceEdge>& e,
                     ogmr::detail::CoreVec<ogmr::detail::CoreString>& names) noexcept {
        nodes.swap(n);
        edges.swap(e);
        localNodeNames.swap(names);
    }

    OgmrStatus addNode(const OgmrNodeDesc& desc, OgmrNodeId& outNodeId);
    OgmrStatus addChannel(const OgmrChannelDesc& desc);
    OgmrStatus buildPattern(ogmr::detail::IntrusivePtr<OgmrPatternImpl>& outPattern) const;
    OgmrStatus buildGraph(ogmr::detail::IntrusivePtr<OgmrGraphImpl>& outGraph) const;
};

struct OgmrGraphBuilderImpl : public ogmr::detail::RefCounted<OgmrGraphBuilderImpl> {
    uint32_t activeOpDepth = 0;
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    ogmr::detail::CoreVec<ogmr::detail::IntrusivePtr<OgmrPatternImpl>> instances;
    ogmr::detail::CoreVec<OgmrGraphChannelDesc> channels;
    size_t edgeLimit = UINT32_MAX;

    OgmrGraphBuilderImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          instances(a),
          channels(a) {}

    void clear() noexcept {
        instances.clear();
        channels.clear();
    }

    void swapStaging(ogmr::detail::CoreVec<ogmr::detail::IntrusivePtr<OgmrPatternImpl>>& insts,
                     ogmr::detail::CoreVec<OgmrGraphChannelDesc>& chs) noexcept {
        instances.swap(insts);
        channels.swap(chs);
    }

    OgmrStatus addInstance(const ogmr::detail::IntrusivePtr<OgmrPatternImpl>& pattern, OgmrInstanceId& outInstanceId);
    OgmrStatus addChannel(const OgmrGraphChannelDesc& desc);
    OgmrStatus buildGraph(ogmr::detail::IntrusivePtr<OgmrGraphImpl>& outGraph) const;
};
