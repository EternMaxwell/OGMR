#pragma once

#include "lexicon.hpp"

#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <utility>

struct OgmrGraphImpl;

namespace ogmr::detail {

inline constexpr bool canAppendEdge(size_t count, size_t limit = UINT32_MAX) noexcept {
    return count < limit;
}

struct NodeOrigin {
    OgmrInstanceId instanceId = OGMR_INSTANCE_ID_NONE;
    OgmrNodeId sourceNodeId = OGMR_NODE_ID_NONE;
};

struct OutNoneRequirement {
    uint32_t authoredNodeIdx;
    OgmrInstanceId instanceId;
    OgmrNodeId nodeId;
    OgmrMeasureId measureId;
};

struct GraphInstanceRecord {
    OgmrInstanceId id = OGMR_INSTANCE_ID_NONE;
    OgmrNodeId firstNodeId = OGMR_NODE_ID_NONE;
    uint32_t nodeCount = 0u;
    IntrusivePtr<OgmrGraphImpl> graph;

    GraphInstanceRecord() noexcept = default;
    GraphInstanceRecord(OgmrInstanceId instId,
                        OgmrNodeId firstNode,
                        uint32_t count,
                        IntrusivePtr<OgmrGraphImpl> childGraph) noexcept;
    GraphInstanceRecord(const GraphInstanceRecord& o) noexcept;
    GraphInstanceRecord& operator=(const GraphInstanceRecord& o) noexcept;
    GraphInstanceRecord(GraphInstanceRecord&& o) noexcept;
    GraphInstanceRecord& operator=(GraphInstanceRecord&& o) noexcept;
    ~GraphInstanceRecord() noexcept;
};

} // namespace ogmr::detail

struct OgmrGraphImpl : public ogmr::detail::RefCounted<OgmrGraphImpl> {
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;

    // Lossless authored surface, bidirectional provenance, JSON local names, and child instance DAG
    ogmr::detail::CoreVec<ogmr::detail::SurfaceNode> authoredNodes;
    ogmr::detail::CoreVec<ogmr::detail::NodeOrigin> authoredNodeOrigins;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceEdge> authoredEdges;
    ogmr::detail::CoreVec<OgmrInstanceId> authoredEdgeOrigins;
    ogmr::detail::CoreVec<ogmr::detail::CoreString> localNodeNames;
    ogmr::detail::CoreVec<ogmr::detail::GraphInstanceRecord> instances;

    // Compiled Core IR (populated iff entryCount >= 1; empty for 0-entry reusable subgraphs)
    uint32_t nCV = 0; // = 2 * nV when executable, 0 when non-executable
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
    // Precomputed O(1) runtime complement weights (1 - sum w_i)
    ogmr::detail::CoreVec<ogmr::detail::ScaledPos> outRemWeight;
    ogmr::detail::CoreVec<std::array<ogmr::detail::ScaledPos, 3>> exitRemWeight;
    // Unique (authored node, measure) pairs in validation order, independent of the adapter.
    ogmr::detail::CoreVec<ogmr::detail::OutNoneRequirement> outNoneRequirements;
    uint32_t maxOutDegree = 0;

    // Intrusive teardown link for O(1)-stack iterative destruction of deep child graph chains
    OgmrGraphImpl* destroyNext = nullptr;

    OgmrGraphImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept;
    ~OgmrGraphImpl() noexcept;

    inline bool isExecutable() const noexcept {
        return !inEntries.empty();
    }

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

    uint32_t getNodeCount() const noexcept { return static_cast<uint32_t>(authoredNodes.size()); }
    OgmrStatus getNodeAt(uint32_t index, OgmrNodeInfo& outInfo) const noexcept;
    OgmrStatus getNodeInfo(OgmrNodeId nodeId, OgmrNodeInfo& outInfo) const noexcept;

    uint32_t getChannelCount() const noexcept { return static_cast<uint32_t>(authoredEdges.size()); }
    OgmrStatus getChannelAt(uint32_t index, OgmrChannelInfo& outInfo) const noexcept;

    uint32_t getInstanceCount() const noexcept { return static_cast<uint32_t>(instances.size()); }
    OgmrStatus getInstanceAt(uint32_t index, OgmrInstanceInfo& outInfo) const noexcept;
    OgmrStatus getInstanceInfo(OgmrInstanceId instanceId, OgmrInstanceInfo& outInfo) const noexcept;

    uint32_t getEntryCount() const noexcept { return static_cast<uint32_t>(inEntries.size()); }
    OgmrStatus getEntryAt(uint32_t index, OgmrGraphEntryInfo& outInfo) const noexcept;
};

namespace ogmr::detail {

inline GraphInstanceRecord::GraphInstanceRecord(OgmrInstanceId instId,
                                                OgmrNodeId firstNode,
                                                uint32_t count,
                                                IntrusivePtr<OgmrGraphImpl> childGraph) noexcept
    : id(instId),
      firstNodeId(firstNode),
      nodeCount(count),
      graph(std::move(childGraph)) {}

inline GraphInstanceRecord::GraphInstanceRecord(const GraphInstanceRecord& o) noexcept = default;
inline GraphInstanceRecord& GraphInstanceRecord::operator=(const GraphInstanceRecord& o) noexcept = default;
inline GraphInstanceRecord::GraphInstanceRecord(GraphInstanceRecord&& o) noexcept = default;
inline GraphInstanceRecord& GraphInstanceRecord::operator=(GraphInstanceRecord&& o) noexcept = default;
inline GraphInstanceRecord::~GraphInstanceRecord() noexcept = default;

} // namespace ogmr::detail

struct OgmrGraphBuilderImpl : public ogmr::detail::RefCounted<OgmrGraphBuilderImpl> {
    uint32_t activeOpDepth = 0;
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceNode> nodes;
    ogmr::detail::CoreVec<ogmr::detail::NodeOrigin> nodeOrigins;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceEdge> edges;
    ogmr::detail::CoreVec<OgmrInstanceId> edgeOrigins;
    ogmr::detail::CoreVec<ogmr::detail::CoreString> localNodeNames;
    ogmr::detail::CoreVec<ogmr::detail::GraphInstanceRecord> instances;
    size_t edgeLimit = UINT32_MAX;
    mutable OgmrValidationError lastError{};

    OgmrGraphBuilderImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          nodes(a),
          nodeOrigins(a),
          edges(a),
          edgeOrigins(a),
          localNodeNames(a),
          instances(a) {}

    void clear() noexcept {
        nodes.clear();
        nodeOrigins.clear();
        edges.clear();
        edgeOrigins.clear();
        localNodeNames.clear();
        instances.clear();
        lastError = OgmrValidationError{};
    }

    void swapStaging(OgmrGraphBuilderImpl& other) noexcept {
        nodes.swap(other.nodes);
        nodeOrigins.swap(other.nodeOrigins);
        edges.swap(other.edges);
        edgeOrigins.swap(other.edgeOrigins);
        localNodeNames.swap(other.localNodeNames);
        instances.swap(other.instances);
    }

    OgmrStatus addNode(const OgmrNodeDesc& desc, OgmrNodeId& outNodeId);
    OgmrStatus addInstance(const ogmr::detail::IntrusivePtr<OgmrGraphImpl>& child, OgmrInstanceId& outInstanceId);
    OgmrStatus getInstanceNode(OgmrInstanceId instId, OgmrNodeId graphNodeId, OgmrNodeId& outNodeId) const noexcept;
    OgmrStatus addChannel(const OgmrChannelDesc& desc);
    OgmrStatus build(ogmr::detail::IntrusivePtr<OgmrGraphImpl>& outGraph) const;
};
