#include "ogmr/ogmr.h"

#include "alloc.hpp"
#include "core_types.hpp"
#include "graph.hpp"
#include "lexicon.hpp"
#include "runtime.hpp"

#include <cmath>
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
    for (auto* f = ActiveBuilderReleaseFrame::top; f; f = f->prev)
        if (f->builder == b) f->builder = nullptr;
}

bool isBuilderInRelease(const void* b) noexcept {
    for (auto* f = ActiveBuilderReleaseFrame::top; f; f = f->prev)
        if (f->builder == b) return true;
    return false;
}

template<class Builder>
void releaseBuilderGuarded(Builder* builder) noexcept {
    if (!builder || isBuilderInRelease(builder) || builder->activeOpDepth) return;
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
    return runSafe(fn);
}

} // namespace

extern "C" {

/* ========================================================================= */
/* 1. Context & Custom Allocator (2 Functions)                               */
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

OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context) {
    if (context) {
        context->release();
    }
}

/* ========================================================================= */
/* 2. Lexicon: Multi-Source Import + Unique Names + APSP (8 Functions)       */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(
    OgmrContext         context,
    OgmrLexiconBuilder* outBuilder) {
    if (outBuilder) *outBuilder = nullptr;
    if (!context || !outBuilder) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrContextImpl> ctxPtr(context, /*addRef=*/true);
        const AllocState alloc = ctxPtr->alloc;
        auto* b = alloc.create<OgmrLexiconBuilderImpl>(alloc, ctxPtr);
        clearBuilderReleaseFrames(b);
        *outBuilder = b;
        return OGMR_STATUS_OK;
    });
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
    OgmrMeasureId      fromMeasureId,
    OgmrMeasureId      toMeasureId,
    double             rate,
    double             loss) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        return builder->addConversion(fromMeasureId, toMeasureId, rate, loss);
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

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(
    OgmrLexiconBuilder builder,
    OgmrLexicon*       outLexicon) {
    if (outLexicon) *outLexicon = nullptr;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!outLexicon) return OGMR_STATUS_INVALID_ARGUMENT;
        IntrusivePtr<OgmrLexiconImpl> lex;
        const OgmrStatus st = builder->build(lex);
        if (st == OGMR_STATUS_OK) {
            *outLexicon = lex.detach();
        }
        return st;
    });
}

OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder) {
    releaseBuilderGuarded(builder);
}

OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon) {
    if (lexicon) {
        lexicon->release();
    }
}

/* ========================================================================= */
/* 3. Pure G = (V, E) Pattern Authoring (7 Functions)                        */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderCreate(
    OgmrLexicon         lexicon,
    OgmrPatternBuilder* outBuilder) {
    if (outBuilder) *outBuilder = nullptr;
    if (!lexicon || !outBuilder) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrLexiconImpl> lexPtr(lexicon, /*addRef=*/true);
        const AllocState alloc = lexPtr->alloc;
        auto* b = alloc.create<OgmrPatternBuilderImpl>(alloc, lexPtr);
        clearBuilderReleaseFrames(b);
        *outBuilder = b;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(
    OgmrPatternBuilder  builder,
    const OgmrNodeDesc* desc,
    OgmrNodeId*         outNodeId) {
    if (outNodeId) *outNodeId = OGMR_NODE_ID_NONE;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!desc || !outNodeId) return OGMR_STATUS_INVALID_ARGUMENT;
        return builder->addNode(*desc, *outNodeId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddChannel(
    OgmrPatternBuilder     builder,
    const OgmrChannelDesc* desc) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!desc) return OGMR_STATUS_INVALID_ARGUMENT;
        return builder->addChannel(*desc);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuild(
    OgmrPatternBuilder builder,
    OgmrPattern*       outPattern) {
    if (outPattern) *outPattern = nullptr;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!outPattern) return OGMR_STATUS_INVALID_ARGUMENT;
        IntrusivePtr<OgmrPatternImpl> pat;
        const OgmrStatus st = builder->buildPattern(pat);
        if (st == OGMR_STATUS_OK) {
            *outPattern = pat.detach();
        }
        return st;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuildGraph(
    OgmrPatternBuilder builder,
    OgmrGraph*         outGraph) {
    if (outGraph) *outGraph = nullptr;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!outGraph) return OGMR_STATUS_INVALID_ARGUMENT;
        IntrusivePtr<OgmrGraphImpl> graph;
        const OgmrStatus st = builder->buildGraph(graph);
        if (st == OGMR_STATUS_OK) {
            *outGraph = graph.detach();
        }
        return st;
    });
}

OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder) {
    releaseBuilderGuarded(builder);
}

OGMR_API void OGMR_CALL ogmrPatternRelease(OgmrPattern pattern) {
    if (pattern) {
        pattern->release();
    }
}

/* ========================================================================= */
/* 4. Composition & Graph Authoring (6 Functions)                            */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderCreate(
    OgmrLexicon             lexicon,
    OgmrCompositionBuilder* outBuilder) {
    if (outBuilder) *outBuilder = nullptr;
    if (!lexicon || !outBuilder) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrLexiconImpl> lexPtr(lexicon, /*addRef=*/true);
        const AllocState alloc = lexPtr->alloc;
        auto* b = alloc.create<OgmrCompositionBuilderImpl>(alloc, lexPtr);
        clearBuilderReleaseFrames(b);
        *outBuilder = b;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddInstance(
    OgmrCompositionBuilder builder,
    OgmrPattern            pattern,
    OgmrInstanceId*        outInstanceId) {
    if (outInstanceId) *outInstanceId = OGMR_INSTANCE_ID_NONE;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!pattern) return OGMR_STATUS_INVALID_ARGUMENT;
        if (!outInstanceId) return OGMR_STATUS_INVALID_ARGUMENT;
        IntrusivePtr<OgmrPatternImpl> patPtr(pattern, /*addRef=*/true);
        return builder->addInstance(patPtr, *outInstanceId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddWire(
    OgmrCompositionBuilder builder,
    const OgmrWireDesc*    desc) {
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!desc) return OGMR_STATUS_INVALID_ARGUMENT;
        return builder->addWire(*desc);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderBuildGraph(
    OgmrCompositionBuilder builder,
    OgmrGraph*             outGraph) {
    if (outGraph) *outGraph = nullptr;
    return runBuilderOp(builder, [&]() -> OgmrStatus {
        if (!outGraph) return OGMR_STATUS_INVALID_ARGUMENT;
        IntrusivePtr<OgmrGraphImpl> graph;
        const OgmrStatus st = builder->buildGraph(graph);
        if (st == OGMR_STATUS_OK) {
            *outGraph = graph.detach();
        }
        return st;
    });
}

OGMR_API void OGMR_CALL ogmrCompositionBuilderRelease(OgmrCompositionBuilder builder) {
    releaseBuilderGuarded(builder);
}

OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph) {
    if (graph) {
        graph->release();
    }
}

/* ========================================================================= */
/* 5. Scoped Callback Context Actions (6 Functions)                          */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextSetLocus(OgmrOpenContext context, OgmrBytesView locus) {
    return scopedOpenSetLocus(context, locus);
}

OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextClose(OgmrOpenContext context) {
    return scopedOpenClose(context);
}

OGMR_API OgmrStatus OGMR_CALL ogmrStepContextSetLocus(OgmrStepContext context, OgmrBytesView locus) {
    return scopedStepSetLocus(context, locus);
}

OGMR_API OgmrStatus OGMR_CALL ogmrStepContextAddMatch(
    OgmrStepContext context,
    OgmrBytesView   hitLocus,
    double          gain) {
    return scopedStepAddMatch(context, hitLocus, gain);
}

OGMR_API OgmrStatus OGMR_CALL ogmrStepContextClose(OgmrStepContext context) {
    return scopedStepClose(context);
}

OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus) {
    return scopedLocusSinkWrite(sink, locus);
}

/* ========================================================================= */
/* 6. Run & First-Class Channel Lifecycle (7 Functions)                      */
/* ========================================================================= */

OGMR_API OgmrStatus OGMR_CALL ogmrRunCreate(
    OgmrGraph          graph,
    const OgmrAdapter* adapter,
    const OgmrRunDesc* desc,
    OgmrRun*           outRun) {
    if (outRun) *outRun = nullptr;
    if (!graph || !adapter || !outRun) return OGMR_STATUS_INVALID_ARGUMENT;
    if (!adapter->openChannel || !adapter->stepChannel || !adapter->closeChannel) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    OgmrStepMode validatedStepMode = OGMR_STEP_MODE_FIXED;
    if (desc) {
        const uint32_t rawMode = loadRawEnumU32(&desc->stepMode);
        if (!isValidBytesView(desc->initialLocus) || !isValidStepModeRaw(rawMode)) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        validatedStepMode = static_cast<OgmrStepMode>(rawMode);
    }

    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrGraphImpl> gHold(graph, /*addRef=*/true);
        // Keep the allocator and its owner alive through constructor unwinding.
        const AllocState runAlloc = gHold->alloc;
        auto* run = runAlloc.create<OgmrRunImpl>(runAlloc, gHold, *adapter, desc, validatedStepMode);
        clearRunReleaseFrames(run);
        *outRun = run;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrRunStep(OgmrRun run, double dTau) {
    if (!run) return OGMR_STATUS_INVALID_ARGUMENT;
    if (isRunInRelease(run)) return OGMR_STATUS_REENTRANT_CALL;
    return runSafe([&]() -> OgmrStatus {
        return run->step(dTau);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrRunCancel(OgmrRun run) {
    if (!run) return OGMR_STATUS_INVALID_ARGUMENT;
    if (isRunInRelease(run)) return OGMR_STATUS_REENTRANT_CALL;
    return runSafe([&]() -> OgmrStatus {
        return run->cancel();
    });
}

OGMR_API void OGMR_CALL ogmrRunRelease(OgmrRun run) {
    releaseRunGuarded(run);
}

OGMR_API OgmrRunState OGMR_CALL ogmrRunGetState(OgmrRun run) {
    if (!run || isRunInRelease(run)) return OGMR_RUN_STATE_FINISHED;
    return run->status;
}

OGMR_API OgmrRun OGMR_CALL ogmrChannelGetRun(OgmrChannel channel) {
    return channel ? channel->ownerRun : nullptr;
}

OGMR_API OgmrStatus OGMR_CALL ogmrChannelWake(OgmrChannel channel) {
    if (!channel) return OGMR_STATUS_INVALID_ARGUMENT;
    if (!channel->ownerRun || isRunInRelease(channel->ownerRun)) return OGMR_STATUS_REENTRANT_CALL;
    return channel->ownerRun->wakeChannel(channel);
}

} // extern "C"
