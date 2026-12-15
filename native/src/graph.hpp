#pragma once

#include "lexicon.hpp"

#include <array>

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
    ogmr::detail::CoreVec<uint32_t> topoRankArr; // size nCV condensation-DAG rank

    // Pre-indexed adjacency lists preserving exact edge order for O(outdeg) runtime traversal
    ogmr::detail::CoreVec<ogmr::detail::CoreVec<uint32_t>> outEdgeIndices;
    // exitEdgeIndices[v][0] = FLOW, [1] = MATCH, [2] = REST
    ogmr::detail::CoreVec<std::array<ogmr::detail::CoreVec<uint32_t>, 3>> exitEdgeIndices;

    OgmrGraphImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          nodes(ogmr::detail::CoreAllocator<ogmr::detail::CoreNode>{a}),
          inEntries(ogmr::detail::CoreAllocator<ogmr::detail::InEntryDef>{a}),
          edges(ogmr::detail::CoreAllocator<ogmr::detail::CoreEdge>{a}),
          reachArr(ogmr::detail::CoreAllocator<uint8_t>{a}),
          topoRankArr(ogmr::detail::CoreAllocator<uint32_t>{a}),
          outEdgeIndices(ogmr::detail::CoreAllocator<ogmr::detail::CoreVec<uint32_t>>{a}),
          exitEdgeIndices(ogmr::detail::CoreAllocator<std::array<ogmr::detail::CoreVec<uint32_t>, 3>>{a}) {}

    bool reaches(uint32_t u, uint32_t v) const noexcept {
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
};

struct OgmrPatternBuilderImpl : public ogmr::detail::RefCounted<OgmrPatternBuilderImpl> {
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceNode> nodes;
    ogmr::detail::CoreVec<ogmr::detail::SurfaceEdge> edges;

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
    ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lexicon;
    ogmr::detail::CoreVec<ogmr::detail::IntrusivePtr<OgmrPatternImpl>> instances;
    ogmr::detail::CoreVec<OgmrWireDesc> wires;

    OgmrCompositionBuilderImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrLexiconImpl> lex) noexcept
        : RefCounted(a),
          lexicon(std::move(lex)),
          instances(ogmr::detail::CoreAllocator<ogmr::detail::IntrusivePtr<OgmrPatternImpl>>{a}),
          wires(ogmr::detail::CoreAllocator<OgmrWireDesc>{a}) {}

    OgmrStatus addInstance(const ogmr::detail::IntrusivePtr<OgmrPatternImpl>& pattern, OgmrInstanceId& outInstanceId);
    OgmrStatus addWire(const OgmrWireDesc& desc);
    OgmrStatus buildGraph(ogmr::detail::IntrusivePtr<OgmrGraphImpl>& outGraph) const;
};
