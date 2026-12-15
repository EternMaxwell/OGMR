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
        OgmrLexiconBuilderImpl* b =
            context->alloc.create<OgmrLexiconBuilderImpl>(context->alloc, std::move(ctxPtr));
        *outBuilder = b;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(
    OgmrLexiconBuilder builder,
    OgmrLexicon        sourceLexicon) {
    if (!builder || !sourceLexicon) return OGMR_STATUS_INVALID_ARGUMENT;
    return runSafe([&]() -> OgmrStatus {
        return builder->importFrom(*sourceLexicon);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(
    OgmrLexiconBuilder builder,
    OgmrStringView     name,
    OgmrMeasureId*     outMeasureId) {
    if (outMeasureId) *outMeasureId = OGMR_MEASURE_ID_NONE;
    if (!builder || !outMeasureId) return OGMR_STATUS_INVALID_ARGUMENT;

    std::string_view sv;
    if (!resolveNonEmptyStringView(name, sv)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }

    return runSafe([&]() -> OgmrStatus {
        return builder->addMeasure(sv, *outMeasureId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(
    OgmrLexiconBuilder builder,
    OgmrMeasureId      fromMeasureId,
    OgmrMeasureId      toMeasureId,
    double             rate,
    double             loss) {
    if (!builder) return OGMR_STATUS_INVALID_ARGUMENT;
    return runSafe([&]() -> OgmrStatus {
        return builder->addConversion(fromMeasureId, toMeasureId, rate, loss);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(
    OgmrLexiconBuilder     builder,
    const OgmrConceptDesc* desc,
    OgmrConceptId*         outConceptId) {
    if (outConceptId) *outConceptId = OGMR_CONCEPT_ID_NONE;
    if (!builder || !desc || !outConceptId) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
        return builder->addConcept(*desc, *outConceptId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(
    OgmrLexiconBuilder builder,
    OgmrLexicon*       outLexicon) {
    if (outLexicon) *outLexicon = nullptr;
    if (!builder || !outLexicon) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrLexiconImpl> lex;
        const OgmrStatus st = builder->build(lex);
        if (st == OGMR_STATUS_OK) {
            *outLexicon = lex.detach();
        }
        return st;
    });
}

OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder) {
    if (builder) {
        builder->release();
    }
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
        OgmrPatternBuilderImpl* b =
            lexicon->alloc.create<OgmrPatternBuilderImpl>(lexicon->alloc, std::move(lexPtr));
        *outBuilder = b;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(
    OgmrPatternBuilder  builder,
    const OgmrNodeDesc* desc,
    OgmrNodeId*         outNodeId) {
    if (outNodeId) *outNodeId = OGMR_NODE_ID_NONE;
    if (!builder || !desc || !outNodeId) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
        return builder->addNode(*desc, *outNodeId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddChannel(
    OgmrPatternBuilder     builder,
    const OgmrChannelDesc* desc) {
    if (!builder || !desc) return OGMR_STATUS_INVALID_ARGUMENT;
    return runSafe([&]() -> OgmrStatus {
        return builder->addChannel(*desc);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuild(
    OgmrPatternBuilder builder,
    OgmrPattern*       outPattern) {
    if (outPattern) *outPattern = nullptr;
    if (!builder || !outPattern) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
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
    if (!builder || !outGraph) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrGraphImpl> graph;
        const OgmrStatus st = builder->buildGraph(graph);
        if (st == OGMR_STATUS_OK) {
            *outGraph = graph.detach();
        }
        return st;
    });
}

OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder) {
    if (builder) {
        builder->release();
    }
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
        OgmrCompositionBuilderImpl* b =
            lexicon->alloc.create<OgmrCompositionBuilderImpl>(lexicon->alloc, std::move(lexPtr));
        *outBuilder = b;
        return OGMR_STATUS_OK;
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddInstance(
    OgmrCompositionBuilder builder,
    OgmrPattern            pattern,
    OgmrInstanceId*        outInstanceId) {
    if (outInstanceId) *outInstanceId = OGMR_INSTANCE_ID_NONE;
    if (!builder || !pattern || !outInstanceId) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrPatternImpl> patPtr(pattern, /*addRef=*/true);
        return builder->addInstance(patPtr, *outInstanceId);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddWire(
    OgmrCompositionBuilder builder,
    const OgmrWireDesc*    desc) {
    if (!builder || !desc) return OGMR_STATUS_INVALID_ARGUMENT;
    return runSafe([&]() -> OgmrStatus {
        return builder->addWire(*desc);
    });
}

OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderBuildGraph(
    OgmrCompositionBuilder builder,
    OgmrGraph*             outGraph) {
    if (outGraph) *outGraph = nullptr;
    if (!builder || !outGraph) return OGMR_STATUS_INVALID_ARGUMENT;

    return runSafe([&]() -> OgmrStatus {
        IntrusivePtr<OgmrGraphImpl> graph;
        const OgmrStatus st = builder->buildGraph(graph);
        if (st == OGMR_STATUS_OK) {
            *outGraph = graph.detach();
        }
        return st;
    });
}

OGMR_API void OGMR_CALL ogmrCompositionBuilderRelease(OgmrCompositionBuilder builder) {
    if (builder) {
        builder->release();
    }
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
        IntrusivePtr<OgmrGraphImpl> graphPtr(graph, /*addRef=*/true);
        OgmrRunImpl* run = graph->alloc.create<OgmrRunImpl>(
            graph->alloc, std::move(graphPtr), *adapter, desc, validatedStepMode);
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
