#include "ogmr/ogmr.h"

#include "alloc.hpp"
#include "core_types.hpp"
#include "graph.hpp"
#include "json.hpp"
#include "lexicon.hpp"
#include "runtime.hpp"

#include <cmath>
#include <cstdint>
#include <new>
#include <string_view>

namespace {

using namespace ogmr::detail;

struct BuilderOpGuard {
    uint32_t& depth;
    template<class Builder>
    explicit BuilderOpGuard(Builder& b) noexcept : depth(b.activeOpDepth) { ++depth; }
    BuilderOpGuard(const BuilderOpGuard&) = delete;
    BuilderOpGuard& operator=(const BuilderOpGuard&) = delete;
    ~BuilderOpGuard() noexcept { --depth; }
};

// An allocator can reenter after the builder's lifetime has ended, including
// from its final deallocation. Check the address before reading any member.
struct ActiveBuilderReleaseFrame {
    static inline thread_local ActiveBuilderReleaseFrame* top = nullptr;
    const void* builder;
    ActiveBuilderReleaseFrame* prev = top;

    explicit ActiveBuilderReleaseFrame(const void* b) noexcept : builder(b) { top = this; }
    ActiveBuilderReleaseFrame(const ActiveBuilderReleaseFrame&) = delete;
    ActiveBuilderReleaseFrame& operator=(const ActiveBuilderReleaseFrame&) = delete;
    ~ActiveBuilderReleaseFrame() noexcept { top = prev; }
};

void clearBuilderReleaseFrames(const void* b) noexcept {
    // A deallocation hook can already have constructed a new builder here.
    for (auto* f = ActiveBuilderReleaseFrame::top; f; f = f->prev) {
        if (f->builder == b) f->builder = nullptr;
    }
}

bool isBuilderInRelease(const void* b) noexcept {
    for (auto* f = ActiveBuilderReleaseFrame::top; f; f = f->prev) {
        if (f->builder == b) return true;
    }
    return false;
}

template<class Builder>
void releaseBuilderGuarded(Builder* builder) noexcept {
    if (!builder || isBuilderInRelease(builder) || builder->activeOpDepth > 0u) return;
    ActiveBuilderReleaseFrame frame(builder);
    builder->release();
}

template <typename Fn>
OgmrStatus runSafe(Fn&& fn) noexcept {
    try {
        return fn();
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

// The caller clears any output first. Keep the guard alive through
// validation, allocation, temporary destruction and exception translation.
template<class Builder, class Fn>
OgmrStatus runBuilderOp(Builder* builder, Fn&& fn) noexcept {
    if (!builder) return OGMR_STATUS_INVALID_ARGUMENT;
    if (isBuilderInRelease(builder) || builder->activeOpDepth > 0u) return OGMR_STATUS_REENTRANT_CALL;
    IntrusivePtr<Builder> hold(builder, /*addRef=*/true);
    BuilderOpGuard guard(*hold);
    if constexpr (requires(Builder& b) { b.lastError = OgmrValidationError{}; }) {
        hold->lastError = OgmrValidationError{};
    }
    return runSafe(fn);
}

template <class BuilderImpl, class OwnerImpl>
OgmrStatus createBuilder(OwnerImpl* owner, BuilderImpl** outBuilder) noexcept {
    if (outBuilder) *outBuilder = nullptr;
    if (!owner || !outBuilder) return OGMR_STATUS_INVALID_ARGUMENT;
    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OwnerImpl> ownerPtr(owner, /*addRef=*/true);
        const AllocState alloc = ownerPtr->alloc;
        auto* b = alloc.create<BuilderImpl>(alloc, ownerPtr);
        clearBuilderReleaseFrames(b);
        *outBuilder = b;
        return OGMR_STATUS_OK;
    });
}

template <class ProductImpl, class BuilderImpl, class BuildFn>
OgmrStatus buildFromBuilder(BuilderImpl* builder, ProductImpl** outProduct, BuildFn&& fn) noexcept {
    if (outProduct) *outProduct = nullptr;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!outProduct) return OGMR_STATUS_INVALID_ARGUMENT;
        IntrusivePtr<ProductImpl> product;
        const OgmrStatus st = fn(*builder, product);
        if (st == OGMR_STATUS_OK) {
            *outProduct = product.detach();
        }
        return st;
    });
}

template <class BuilderImpl>
OgmrStatus getBuilderLastError(BuilderImpl* builder, OgmrValidationError* outError) noexcept {
    if (outError) *outError = OgmrValidationError{};
    if (!builder || !outError) return OGMR_STATUS_INVALID_ARGUMENT;
    if (isBuilderInRelease(builder) || builder->activeOpDepth > 0u) {
        return OGMR_STATUS_REENTRANT_CALL;
    }
    *outError = builder->lastError;
    return OGMR_STATUS_OK;
}

} // namespace

extern "C" {

/* ========================================================================= */
/* 1. Context Management (3)                                                 */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrContextCreate(
    const OgmrContextDesc* desc,
    OgmrContext*           outContext) {
    if (outContext) *outContext = nullptr;
    if (!outContext) return OGMR_STATUS_INVALID_ARGUMENT;

    AllocState alloc;
    uint32_t maxAct = kDefaultMaxActivationsPerStep;
    double qEps = kDefaultQuantumEpsilon;

    if (desc) {
        if (desc->allocator) {
            if (!desc->allocator->allocate ||
                !desc->allocator->reallocate ||
                !desc->allocator->deallocate) {
                return OGMR_STATUS_INVALID_ARGUMENT;
            }
            alloc = AllocState(desc->allocator);
        }
        if (!std::isfinite(desc->quantumEpsilon) || desc->quantumEpsilon < 0.0) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        if (desc->maxActivationsPerStep != 0u) {
            maxAct = desc->maxActivationsPerStep;
        }
        if (desc->quantumEpsilon > 0.0) {
            qEps = desc->quantumEpsilon;
        }
    }

    return runSafe([&]() -> OgmrStatus {
        OgmrContextImpl* ctx = alloc.create<OgmrContextImpl>(alloc, maxAct, qEps);
        *outContext = ctx;
        return OGMR_STATUS_OK;
    });
}

OGMR_API void OGMR_CALL ogmrContextAddRef(OgmrContext context) {
    if (context) {
        context->addRef();
    }
}

OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context) {
    if (context) {
        context->release();
    }
}

/* ========================================================================= */
/* 2. Lexicon Authoring, Inspection & Lifecycle (24)                         */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(
    OgmrContext         context,
    OgmrLexiconBuilder* outBuilder) {
    return createBuilder<OgmrLexiconBuilderImpl>(context, outBuilder);
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(
    OgmrLexiconBuilder builder,
    OgmrLexicon        sourceLexicon) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!sourceLexicon) return OGMR_STATUS_INVALID_ARGUMENT;
        IntrusivePtr<OgmrLexiconImpl> srcHold(sourceLexicon, /*addRef=*/true);
        return builder->importFrom(*srcHold);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(
    OgmrLexiconBuilder builder,
    OgmrStringView     name,
    OgmrMeasureId*     outMeasureId) {
    if (outMeasureId) *outMeasureId = OGMR_MEASURE_ID_NONE;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!outMeasureId) return OGMR_STATUS_INVALID_ARGUMENT;
        std::string_view sv;
        if (!resolveNonEmptyStringView(name, sv)) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        return builder->addMeasure(sv, *outMeasureId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(
    OgmrLexiconBuilder builder,
    OgmrMeasureId      fromId,
    OgmrMeasureId      toId,
    double             rate,
    double             loss) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        return builder->addConversion(fromId, toId, rate, loss);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(
    OgmrLexiconBuilder     builder,
    const OgmrConceptDesc* desc,
    OgmrConceptId*         outConceptId) {
    if (outConceptId) *outConceptId = OGMR_CONCEPT_ID_NONE;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!desc || !outConceptId) return OGMR_STATUS_INVALID_ARGUMENT;
        return builder->addConcept(*desc, *outConceptId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderLoadJson(
    OgmrLexiconBuilder builder,
    uint32_t           importCount,
    const OgmrLexicon* imports,
    OgmrStringView     json,
    OgmrJsonError*     outError) {
    if (outError) *outError = OgmrJsonError{};
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        return lexiconBuilderLoadJson(*builder, importCount, imports, json, outError);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderClear(OgmrLexiconBuilder builder) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->clear();
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(
    OgmrLexiconBuilder builder,
    OgmrLexicon*       outLexicon) {
    return buildFromBuilder<OgmrLexiconImpl>(
        builder, outLexicon, [](auto& b, auto& out) { return b.build(out); });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderGetLastError(
    OgmrLexiconBuilder   builder,
    OgmrValidationError* outError) {
    return getBuilderLastError(builder, outError);
}

OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder) {
    releaseBuilderGuarded(builder);
}

OGMR_API void OGMR_CALL ogmrLexiconAddRef(OgmrLexicon lexicon) {
    if (lexicon) {
        lexicon->addRef();
    }
}

OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon) {
    if (lexicon) {
        lexicon->release();
    }
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindMeasure(
    OgmrLexicon    lexicon,
    OgmrStringView name,
    OgmrMeasureId* outId) {
    if (outId) *outId = OGMR_MEASURE_ID_NONE;
    if (!lexicon || !outId) return OGMR_STATUS_INVALID_ARGUMENT;
    std::string_view sv;
    if (!resolveNonEmptyStringView(name, sv)) return OGMR_STATUS_INVALID_ARGUMENT;
    return lexicon->findMeasure(sv, *outId);
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindConcept(
    OgmrLexicon    lexicon,
    OgmrStringView name,
    OgmrConceptId* outId) {
    if (outId) *outId = OGMR_CONCEPT_ID_NONE;
    if (!lexicon || !outId) return OGMR_STATUS_INVALID_ARGUMENT;
    std::string_view sv;
    if (!resolveNonEmptyStringView(name, sv)) return OGMR_STATUS_INVALID_ARGUMENT;
    return lexicon->findConcept(sv, *outId);
}

OGMR_API uint32_t OGMR_CALL ogmrLexiconGetMeasureCount(OgmrLexicon lexicon) {
    return lexicon ? lexicon->getMeasureCount() : 0u;
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetMeasureAt(
    OgmrLexicon      lexicon,
    uint32_t         index,
    OgmrMeasureInfo* outInfo) {
    if (outInfo) *outInfo = OgmrMeasureInfo{};
    if (!lexicon || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return lexicon->getMeasureAt(index, *outInfo);
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetMeasureInfo(
    OgmrLexicon      lexicon,
    OgmrMeasureId    id,
    OgmrMeasureInfo* outInfo) {
    if (outInfo) *outInfo = OgmrMeasureInfo{};
    if (!lexicon || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return lexicon->getMeasureInfo(id, *outInfo);
}

OGMR_API uint32_t OGMR_CALL ogmrLexiconGetConceptCount(OgmrLexicon lexicon) {
    return lexicon ? lexicon->getConceptCount() : 0u;
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConceptAt(
    OgmrLexicon      lexicon,
    uint32_t         index,
    OgmrConceptInfo* outInfo) {
    if (outInfo) *outInfo = OgmrConceptInfo{};
    if (!lexicon || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return lexicon->getConceptAt(index, *outInfo);
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConceptInfo(
    OgmrLexicon      lexicon,
    OgmrConceptId    id,
    OgmrConceptInfo* outInfo) {
    if (outInfo) *outInfo = OgmrConceptInfo{};
    if (!lexicon || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return lexicon->getConceptInfo(id, *outInfo);
}

OGMR_API uint32_t OGMR_CALL ogmrLexiconGetConversionCount(OgmrLexicon lexicon) {
    return lexicon ? lexicon->getConversionCount() : 0u;
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConversionAt(
    OgmrLexicon         lexicon,
    uint32_t            index,
    OgmrConversionInfo* outInfo) {
    if (outInfo) *outInfo = OgmrConversionInfo{};
    if (!lexicon || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return lexicon->getConversionAt(index, *outInfo);
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConversionRoute(
    OgmrLexicon          lexicon,
    OgmrMeasureId        fromId,
    OgmrMeasureId        toId,
    OgmrConversionRoute* outRoute) {
    if (outRoute) *outRoute = OgmrConversionRoute{};
    if (!lexicon || !outRoute) return OGMR_STATUS_INVALID_ARGUMENT;
    return lexicon->getConversionRoute(fromId, toId, *outRoute);
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconDumpJson(
    OgmrLexicon      lexicon,
    OgmrStringSinkFn sink,
    void*            userdata) {
    if (!lexicon || !sink) return OGMR_STATUS_INVALID_ARGUMENT;
    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrLexiconImpl> hold(lexicon, /*addRef=*/true);
        ActiveCallbackContextGuard ctxGuard(hold->context.get());
        return lexiconDumpJson(*hold, sink, userdata);
    });
}

/* ========================================================================= */
/* 3. Graph Authoring, Composition, Inspection & Lifecycle (23)              */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderCreate(
    OgmrLexicon       lexicon,
    OgmrGraphBuilder* outBuilder) {
    return createBuilder<OgmrGraphBuilderImpl>(lexicon, outBuilder);
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddNode(
    OgmrGraphBuilder    builder,
    const OgmrNodeDesc* desc,
    OgmrNodeId*         outNodeId) {
    if (outNodeId) *outNodeId = OGMR_NODE_ID_NONE;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!desc || !outNodeId) return OGMR_STATUS_INVALID_ARGUMENT;
        return builder->addNode(*desc, *outNodeId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddInstance(
    OgmrGraphBuilder builder,
    OgmrGraph        graph,
    OgmrInstanceId*  outInstanceId) {
    if (outInstanceId) *outInstanceId = OGMR_INSTANCE_ID_NONE;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!graph || !outInstanceId) return OGMR_STATUS_INVALID_ARGUMENT;
        IntrusivePtr<OgmrGraphImpl> graphPtr(graph, /*addRef=*/true);
        return builder->addInstance(graphPtr, *outInstanceId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderGetInstanceNode(
    OgmrGraphBuilder builder,
    OgmrInstanceId   instanceId,
    OgmrNodeId       graphNodeId,
    OgmrNodeId*      outNodeId) {
    if (outNodeId) *outNodeId = OGMR_NODE_ID_NONE;
    if (!builder || !outNodeId) return OGMR_STATUS_INVALID_ARGUMENT;
    if (isBuilderInRelease(builder) || builder->activeOpDepth > 0u) {
        return OGMR_STATUS_REENTRANT_CALL;
    }
    return builder->getInstanceNode(instanceId, graphNodeId, *outNodeId);
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddChannel(
    OgmrGraphBuilder       builder,
    const OgmrChannelDesc* desc) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!desc) return OGMR_STATUS_INVALID_ARGUMENT;
        return builder->addChannel(*desc);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderLoadJson(
    OgmrGraphBuilder      builder,
    uint32_t              graphCount,
    const OgmrNamedGraph* graphs,
    OgmrStringView        json,
    OgmrJsonError*        outError) {
    if (outError) *outError = OgmrJsonError{};
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        return graphBuilderLoadJson(*builder, graphCount, graphs, json, outError);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderClear(OgmrGraphBuilder builder) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->clear();
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderBuild(
    OgmrGraphBuilder builder,
    OgmrGraph*       outGraph) {
    return buildFromBuilder<OgmrGraphImpl>(
        builder, outGraph, [](auto& b, auto& out) { return b.build(out); });
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderGetLastError(
    OgmrGraphBuilder     builder,
    OgmrValidationError* outError) {
    return getBuilderLastError(builder, outError);
}

OGMR_API void OGMR_CALL ogmrGraphBuilderRelease(OgmrGraphBuilder builder) {
    releaseBuilderGuarded(builder);
}

OGMR_API void OGMR_CALL ogmrGraphAddRef(OgmrGraph graph) {
    if (graph) {
        graph->addRef();
    }
}

OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph) {
    if (graph) {
        graph->release();
    }
}

OGMR_API uint32_t OGMR_CALL ogmrGraphGetNodeCount(OgmrGraph graph) {
    return graph ? graph->getNodeCount() : 0u;
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetNodeAt(
    OgmrGraph     graph,
    uint32_t      index,
    OgmrNodeInfo* outInfo) {
    if (outInfo) *outInfo = OgmrNodeInfo{};
    if (!graph || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return graph->getNodeAt(index, *outInfo);
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetNodeInfo(
    OgmrGraph     graph,
    OgmrNodeId    nodeId,
    OgmrNodeInfo* outInfo) {
    if (outInfo) *outInfo = OgmrNodeInfo{};
    if (!graph || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return graph->getNodeInfo(nodeId, *outInfo);
}

OGMR_API uint32_t OGMR_CALL ogmrGraphGetChannelCount(OgmrGraph graph) {
    return graph ? graph->getChannelCount() : 0u;
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetChannelAt(
    OgmrGraph        graph,
    uint32_t         index,
    OgmrChannelInfo* outInfo) {
    if (outInfo) *outInfo = OgmrChannelInfo{};
    if (!graph || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return graph->getChannelAt(index, *outInfo);
}

OGMR_API uint32_t OGMR_CALL ogmrGraphGetInstanceCount(OgmrGraph graph) {
    return graph ? graph->getInstanceCount() : 0u;
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetInstanceAt(
    OgmrGraph         graph,
    uint32_t          index,
    OgmrInstanceInfo* outInfo) {
    if (outInfo) *outInfo = OgmrInstanceInfo{};
    if (!graph || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return graph->getInstanceAt(index, *outInfo);
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetInstanceInfo(
    OgmrGraph         graph,
    OgmrInstanceId    instanceId,
    OgmrInstanceInfo* outInfo) {
    if (outInfo) *outInfo = OgmrInstanceInfo{};
    if (!graph || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return graph->getInstanceInfo(instanceId, *outInfo);
}

OGMR_API uint32_t OGMR_CALL ogmrGraphGetEntryCount(OgmrGraph graph) {
    return graph ? graph->getEntryCount() : 0u;
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetEntryAt(
    OgmrGraph           graph,
    uint32_t            index,
    OgmrGraphEntryInfo* outInfo) {
    if (outInfo) *outInfo = OgmrGraphEntryInfo{};
    if (!graph || !outInfo) return OGMR_STATUS_INVALID_ARGUMENT;
    return graph->getEntryAt(index, *outInfo);
}

OGMR_API OgmrStatus OGMR_CALL ogmrGraphDumpJson(
    OgmrGraph        graph,
    OgmrStringSinkFn sink,
    void*            userdata) {
    if (!graph || !sink) return OGMR_STATUS_INVALID_ARGUMENT;
    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrGraphImpl> hold(graph, /*addRef=*/true);
        ActiveCallbackContextGuard ctxGuard(hold->lexicon->context.get());
        return graphDumpJson(*hold, sink, userdata);
    });
}

/* ========================================================================= */
/* 4. Stateless Adapter Building & Lifecycle (23)                            */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderCreate(
    OgmrContext         context,
    OgmrAdapterBuilder* outBuilder) {
    return createBuilder<OgmrAdapterBuilderImpl>(context, outBuilder);
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelOpen(
    OgmrAdapterBuilder  builder,
    OgmrInChannelOpenFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.globalIn.open = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelStep(
    OgmrAdapterBuilder  builder,
    OgmrInChannelStepFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.globalIn.step = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelClose(
    OgmrAdapterBuilder   builder,
    OgmrInChannelCloseFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.globalIn.close = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelOpen(
    OgmrAdapterBuilder   builder,
    OgmrOutChannelOpenFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.globalOut.open = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelPulse(
    OgmrAdapterBuilder    builder,
    OgmrOutChannelPulseFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.globalOut.pulse = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelStream(
    OgmrAdapterBuilder     builder,
    OgmrOutChannelStreamFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.globalOut.stream = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelClose(
    OgmrAdapterBuilder    builder,
    OgmrOutChannelCloseFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.globalOut.close = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetMergeLoci(
    OgmrAdapterBuilder builder,
    OgmrMergeLociFn    fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.mergeLoci = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetDiagnostic(
    OgmrAdapterBuilder builder,
    OgmrDiagnosticFn   fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.onDiagnostic = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetCancelResidual(
    OgmrAdapterBuilder   builder,
    OgmrCancelResidualFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.cancelResidual = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetStrictFlags(
    OgmrAdapterBuilder builder, uint32_t strictFlags) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (strictFlags > OGMR_ADAPTER_STRICT_ALL) return OGMR_STATUS_INVALID_ARGUMENT;
        builder->dispatch.strictFlags = strictFlags;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetUnhandledLocusPolicy(
    OgmrAdapterBuilder builder, OgmrUnhandledLocusPolicy policy) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        const auto raw = loadRawEnumU32(&policy);
        if (raw != OGMR_UNHANDLED_LOCUS_POLICY_REST && raw != OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        builder->dispatch.policy = static_cast<OgmrUnhandledLocusPolicy>(raw);
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetClassifyLocus(
    OgmrAdapterBuilder builder, OgmrClassifyLocusFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->dispatch.classifyLocus = fn;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInHandler(
    OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId, const OgmrInHandler* handler) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!measureId || (handler && !handler->step)) return OGMR_STATUS_INVALID_ARGUMENT;
        builder->dispatch.in.set({measureId, 0, locusTag}, handler);
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutHandler(
    OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId,
    OgmrConceptId conceptId, const OgmrOutHandler* handler) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!conceptId && !measureId && locusTag) return OGMR_STATUS_INVALID_ARGUMENT;
        if (handler && (!handler->pulse || !handler->stream ||
                        (handler->open != nullptr) != (conceptId != 0) ||
                        (handler->close != nullptr) != (conceptId != 0))) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        builder->dispatch.out.set({measureId, conceptId, locusTag}, handler);
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetMergeLociForLocus(
    OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMergeLociFn fn) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!locusTag) return OGMR_STATUS_INVALID_ARGUMENT;
        builder->dispatch.merges.set({0, 0, locusTag}, fn ? &fn : nullptr);
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderClear(OgmrAdapterBuilder builder) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        builder->clear();
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderBuild(
    OgmrAdapterBuilder builder,
    OgmrAdapter*       outAdapter) {
    return buildFromBuilder<OgmrAdapterImpl>(
        builder, outAdapter, [](auto& b, auto& out) { return b.build(out); });
}

OGMR_API void OGMR_CALL ogmrAdapterBuilderRelease(OgmrAdapterBuilder builder) {
    releaseBuilderGuarded(builder);
}

OGMR_API void OGMR_CALL ogmrAdapterAddRef(OgmrAdapter adapter) {
    if (adapter) {
        adapter->addRef();
    }
}

OGMR_API OgmrStatus OGMR_CALL ogmrAdapterValidateGraph(
    OgmrAdapter adapter, OgmrGraph graph, OgmrValidationError* outError) {
    if (outError) *outError = OgmrValidationError{};
    if (!adapter || !graph || adapter->context.get() != graph->lexicon->context.get()) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    return adapter->dispatch.validate(*graph, outError);
}

OGMR_API void OGMR_CALL ogmrAdapterRelease(OgmrAdapter adapter) {
    if (adapter) {
        adapter->release();
    }
}

/* ========================================================================= */
/* 5. Scoped Callback Context Actions (11)                                   */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextSetBandwidth(
    OgmrChannelOpenContext context,
    double                 bandwidth) {
    return scopedChannelOpenSetBandwidth(context, bandwidth);
}

OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextSetOutLocus(
    OgmrChannelOpenContext context,
    OgmrBytesView          outLocus) {
    return scopedChannelOpenSetOutLocus(context, outLocus);
}

OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextClose(OgmrChannelOpenContext context) {
    return scopedChannelOpenClose(context);
}

OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextSupply(
    OgmrInChannelContext context,
    double               amount) {
    return scopedInChannelSupply(context, amount);
}

OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextSetOutLocus(
    OgmrInChannelContext context,
    OgmrBytesView        outLocus) {
    return scopedInChannelSetOutLocus(context, outLocus);
}

OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextClose(OgmrInChannelContext context) {
    return scopedInChannelClose(context);
}

OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextConsume(
    OgmrOutChannelContext context,
    double                amount) {
    return scopedOutChannelConsume(context, amount);
}

OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextAddMatch(
    OgmrOutChannelContext context,
    OgmrBytesView         hitLocus,
    double                gain) {
    return scopedOutChannelAddMatch(context, hitLocus, gain);
}

OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextSetOutLocus(
    OgmrOutChannelContext context,
    OgmrBytesView         outLocus) {
    return scopedOutChannelSetOutLocus(context, outLocus);
}

OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextClose(OgmrOutChannelContext context) {
    return scopedOutChannelClose(context);
}

OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(
    OgmrLocusSink sink,
    OgmrBytesView locus) {
    return scopedLocusSinkWrite(sink, locus);
}

/* ========================================================================= */
/* 6. Execution Lifecycle (5)                                                */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCreate(
    OgmrGraph                graph,
    OgmrAdapter              adapter,
    const OgmrExecutionDesc* desc,
    OgmrExecution*           outExecution) {
    if (outExecution) *outExecution = nullptr;
    if (!graph || !adapter || !outExecution) return OGMR_STATUS_INVALID_ARGUMENT;

    OgmrStepMode validatedStepMode = OGMR_STEP_MODE_FIXED;
    if (desc) {
        const uint32_t rawMode = loadRawEnumU32(&desc->stepMode);
        if (!isValidBytesView(desc->initialLocus) || !isValidStepModeRaw(rawMode)) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        validatedStepMode = static_cast<OgmrStepMode>(rawMode);
    }

    const OgmrStatus coverage = ogmrAdapterValidateGraph(adapter, graph, nullptr);
    if (coverage != OGMR_STATUS_OK) return coverage;

    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrGraphImpl> gHold(graph, /*addRef=*/true);
        IntrusivePtr<OgmrAdapterImpl> aHold(adapter, /*addRef=*/true);
        // Keep the allocator and its owners alive through constructor unwinding.
        const AllocState execAlloc = gHold->alloc;
        auto* exec = execAlloc.create<OgmrExecutionImpl>(
            execAlloc, gHold, aHold, desc, validatedStepMode);
        clearExecutionReleaseFrames(exec);
        *outExecution = exec;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrExecutionStep(
    OgmrExecution execution,
    double        dTau,
    void*         userdata) {
    if (!execution) return OGMR_STATUS_INVALID_ARGUMENT;
    if (isExecutionInRelease(execution) || execution->activeCallbackDepth > 0u) {
        return OGMR_STATUS_REENTRANT_CALL;
    }
    return runSafe([&]() -> OgmrStatus {
        return execution->step(dTau, userdata);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCancel(
    OgmrExecution execution,
    void*         userdata) {
    if (!execution) return OGMR_STATUS_INVALID_ARGUMENT;
    if (isExecutionInRelease(execution) || execution->activeCallbackDepth > 0u) {
        return OGMR_STATUS_REENTRANT_CALL;
    }
    return runSafe([&]() -> OgmrStatus {
        return execution->cancel(userdata);
    });
}

OGMR_API OgmrExecutionState OGMR_CALL ogmrExecutionGetState(OgmrExecution execution) {
    if (!execution || isExecutionInRelease(execution)) return OGMR_EXECUTION_STATE_FINISHED;
    return execution->status;
}

OGMR_API void OGMR_CALL ogmrExecutionRelease(OgmrExecution execution) {
    releaseExecutionGuarded(execution);
}

} // extern "C"
