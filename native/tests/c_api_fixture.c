#include "ogmr/ogmr.h"

#include <math.h>
#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* ========================================================================= */
/* Independent Frozen v0.9.0 C11 ABI Baseline & CMake Version Lock           */
/* (Hand-maintained independently of Lean-generated ogmr_abi_check.c so a    */
/*  coordinated edit in AbiSpec.lean cannot silently break the frozen ABI!)  */
/* ========================================================================= */

_Static_assert(OGMR_VERSION_MAJOR == 0u, "OGMR_VERSION_MAJOR mismatch");
_Static_assert(OGMR_VERSION_MINOR == 9u, "OGMR_VERSION_MINOR mismatch");
#ifdef OGMR_CMAKE_VERSION_MAJOR
_Static_assert(OGMR_VERSION_MAJOR == OGMR_CMAKE_VERSION_MAJOR, "CMake PROJECT_VERSION_MAJOR != OGMR_VERSION_MAJOR");
_Static_assert(OGMR_VERSION_MINOR == OGMR_CMAKE_VERSION_MINOR, "CMake PROJECT_VERSION_MINOR != OGMR_VERSION_MINOR");
_Static_assert(OGMR_VERSION_PATCH == OGMR_CMAKE_VERSION_PATCH, "CMake PROJECT_VERSION_PATCH != OGMR_VERSION_PATCH");
#endif
_Static_assert(sizeof(OgmrStatus) == 4u, "OgmrStatus must be 32-bit");
_Static_assert(sizeof(OgmrExitKind) == 4u, "OgmrExitKind must be 32-bit");
_Static_assert(sizeof(OgmrStepMode) == 4u, "OgmrStepMode must be 32-bit");
_Static_assert(sizeof(OgmrRunState) == 4u, "OgmrRunState must be 32-bit");
_Static_assert(sizeof(OgmrChannelDirection) == 4u, "OgmrChannelDirection must be 32-bit");
_Static_assert(sizeof(OgmrCloseReason) == 4u, "OgmrCloseReason must be 32-bit");
_Static_assert(sizeof(OgmrDiagnosticCode) == 4u, "OgmrDiagnosticCode must be 32-bit");
_Static_assert(OGMR_STATUS_OK == 0 && OGMR_STATUS_OUT_OF_MEMORY == 7 && OGMR_STATUS_FORCE32 == 0x7FFFFFFF, "OgmrStatus baseline");
_Static_assert(OGMR_RUN_STATE_FINISHED == 0 && OGMR_RUN_STATE_ACTIVE == 1 && OGMR_RUN_STATE_CANCELLED == 2, "OgmrRunState baseline");
_Static_assert(OGMR_STEP_MODE_FIXED == 0 && OGMR_STEP_MODE_EXACT_SUBSTEP == 1, "OgmrStepMode baseline");

#if defined(__x86_64__) || defined(_M_X64) || defined(__aarch64__) || defined(_M_ARM64)
_Static_assert(sizeof(OgmrBytesView) == 16u && offsetof(OgmrBytesView, size) == 8u, "OgmrBytesView baseline");
_Static_assert(sizeof(OgmrStringView) == 16u && offsetof(OgmrStringView, length) == 8u, "OgmrStringView baseline");
_Static_assert(sizeof(OgmrRange) == 16u && offsetof(OgmrRange, max) == 8u, "OgmrRange baseline");
_Static_assert(sizeof(OgmrAllocator) == 32u && offsetof(OgmrAllocator, deallocate) == 24u, "OgmrAllocator baseline");
_Static_assert(sizeof(OgmrContextDesc) == 24u && offsetof(OgmrContextDesc, quantumEpsilon) == 16u, "OgmrContextDesc baseline");
_Static_assert(sizeof(OgmrConceptDesc) == 32u && offsetof(OgmrConceptDesc, paramRanges) == 24u, "OgmrConceptDesc baseline");
_Static_assert(sizeof(OgmrNodeDesc) == 40u && offsetof(OgmrNodeDesc, params) == 32u, "OgmrNodeDesc baseline");
_Static_assert(sizeof(OgmrChannelDesc) == 32u && offsetof(OgmrChannelDesc, bandwidth) == 24u, "OgmrChannelDesc baseline");
_Static_assert(sizeof(OgmrWireDesc) == 40u && offsetof(OgmrWireDesc, bandwidth) == 32u, "OgmrWireDesc baseline");
_Static_assert(sizeof(OgmrRunDesc) == 32u && offsetof(OgmrRunDesc, stepMode) == 24u, "OgmrRunDesc baseline");
_Static_assert(sizeof(OgmrChannelOpen) == 64u && offsetof(OgmrChannelOpen, topologyBandwidth) == 32u && offsetof(OgmrChannelOpen, sourceTag) == 56u, "OgmrChannelOpen baseline");
_Static_assert(sizeof(OgmrChannelStep) == 72u && offsetof(OgmrChannelStep, budget) == 40u && offsetof(OgmrChannelStep, sourceTag) == 64u, "OgmrChannelStep baseline");
_Static_assert(sizeof(OgmrChannelClose) == 64u && offsetof(OgmrChannelClose, reason) == 20u && offsetof(OgmrChannelClose, sourceTag) == 56u, "OgmrChannelClose baseline");
_Static_assert(sizeof(OgmrLocusMergeEntry) == 24u && offsetof(OgmrLocusMergeEntry, weight) == 16u, "OgmrLocusMergeEntry baseline");
_Static_assert(sizeof(OgmrDiagnostic) == 32u && offsetof(OgmrDiagnostic, clamped) == 24u, "OgmrDiagnostic baseline");
_Static_assert(sizeof(OgmrAdapter) == 48u && offsetof(OgmrAdapter, onDiagnostic) == 40u, "OgmrAdapter baseline");
#endif

/* ========================================================================= */
/* Pure C11 End-to-End Smoke Test + Lean-Generated 36-Symbol ABI Link Check  */
/* ========================================================================= */

extern size_t ogmr_abi_verify_signatures_and_link(void);

typedef struct C11SmokeState {
    OgmrConceptId actConcept;
    double        absorbed;
    uint32_t      inOpens;
    uint32_t      outOpens;
    uint32_t      closes;
    uint32_t      openAlignedOk;
    uint32_t      stepAlignedOk;
    uint32_t      closeAlignedOk;
    OgmrRun       expectedRun;
    uint32_t      getRunOk;
} C11SmokeState;

static double OGMR_CALL c11_open(void* ud, const OgmrChannelOpen* info, OgmrOpenContext ctx) {
    C11SmokeState* st = (C11SmokeState*)ud;
    (void)ctx;
    if (info->locus.data != NULL && info->locus.size > 0 && ((uintptr_t)info->locus.data % 16u) == 0) {
        st->openAlignedOk++;
    }
    if (ogmrChannelGetRun(info->channel) == st->expectedRun) {
        st->getRunOk++;
    }
    if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
        st->inOpens++;
        return INFINITY;
    }
    st->outOpens++;
    return INFINITY;
}

static double OGMR_CALL c11_step(void* ud, const OgmrChannelStep* info, OgmrStepContext ctx) {
    C11SmokeState* st = (C11SmokeState*)ud;
    if (info->locus.data != NULL && info->locus.size > 0 && ((uintptr_t)info->locus.data % 16u) == 0) {
        st->stepAlignedOk++;
    }
    if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
        (void)ogmrStepContextClose(ctx);
        return 42.0;
    }
    if (info->conceptId == st->actConcept) {
        st->absorbed += info->budget;
        return info->budget;
    }
    return 0.0;
}

static void OGMR_CALL c11_close(void* ud, const OgmrChannelClose* info) {
    C11SmokeState* st = (C11SmokeState*)ud;
    if (info->locus.data != NULL && info->locus.size > 0 && ((uintptr_t)info->locus.data % 16u) == 0) {
        st->closeAlignedOk++;
    }
    st->closes++;
}

int ogmr_c11_smoke_test(void) {
    /* Force linkage and signature verification of all 36 public C11 exports */
    if (ogmr_abi_verify_signatures_and_link() != 36u) return 23;

    OgmrContext ctx = NULL;
    if (ogmrContextCreate(NULL, &ctx) != OGMR_STATUS_OK || !ctx) return 1;

    OgmrLexiconBuilder lb = NULL;
    if (ogmrLexiconBuilderCreate(ctx, &lb) != OGMR_STATUS_OK || !lb) return 2;

    OgmrMeasureId mMana = OGMR_MEASURE_ID_NONE;
    OgmrStringView manaName = { "mana", OGMR_STRLEN };
    if (ogmrLexiconBuilderAddMeasure(lb, manaName, &mMana) != OGMR_STATUS_OK || mMana == 0u) return 3;

    OgmrRange range = { 0.0, 100.0 };
    OgmrConceptDesc cdesc = { { "zap", OGMR_STRLEN }, mMana, 1u, &range };
    OgmrConceptId cZap = OGMR_CONCEPT_ID_NONE;
    if (ogmrLexiconBuilderAddConcept(lb, &cdesc, &cZap) != OGMR_STATUS_OK || cZap == 0u) return 4;

    OgmrLexicon lex = NULL;
    if (ogmrLexiconBuilderBuild(lb, &lex) != OGMR_STATUS_OK || !lex) return 5;
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = NULL;
    if (ogmrPatternBuilderCreate(lex, &pb) != OGMR_STATUS_OK || !pb) return 6;

    OgmrNodeDesc nIn = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, NULL };
    OgmrNodeId idIn = OGMR_NODE_ID_NONE;
    if (ogmrPatternBuilderAddNode(pb, &nIn, &idIn) != OGMR_STATUS_OK || idIn != 1u) return 7;

    double pVal = 150.0; /* clamped to 100.0 */
    OgmrNodeDesc nOut = { OGMR_MEASURE_ID_NONE, cZap, 0.0, 0.0, 1u, &pVal };
    OgmrNodeId idOut = OGMR_NODE_ID_NONE;
    if (ogmrPatternBuilderAddNode(pb, &nOut, &idOut) != OGMR_STATUS_OK || idOut != 2u) return 8;

    OgmrChannelDesc chDesc = { idIn, idOut, OGMR_EXIT_KIND_NONE, 1.0, INFINITY };
    if (ogmrPatternBuilderAddChannel(pb, &chDesc) != OGMR_STATUS_OK) return 9;

    OgmrPattern pat = NULL;
    if (ogmrPatternBuilderBuild(pb, &pat) != OGMR_STATUS_OK || !pat) return 10;
    ogmrPatternBuilderRelease(pb);

    OgmrCompositionBuilder cb = NULL;
    if (ogmrCompositionBuilderCreate(lex, &cb) != OGMR_STATUS_OK || !cb) return 11;

    OgmrInstanceId inst = OGMR_INSTANCE_ID_NONE;
    if (ogmrCompositionBuilderAddInstance(cb, pat, &inst) != OGMR_STATUS_OK || inst != 1u) return 12;

    OgmrGraph graph = NULL;
    if (ogmrCompositionBuilderBuildGraph(cb, &graph) != OGMR_STATUS_OK || !graph) return 13;
    ogmrCompositionBuilderRelease(cb);

    /* Release upstream assets BEFORE creating/running Run (order-independent lifetime!) */
    ogmrPatternRelease(pat);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);

    C11SmokeState st;
    memset(&st, 0, sizeof(st));
    st.actConcept = cZap;

    OgmrAdapter adp;
    memset(&adp, 0, sizeof(adp));
    adp.userdata     = &st;
    adp.openChannel  = c11_open;
    adp.stepChannel  = c11_step;
    adp.closeChannel = c11_close;

    uint32_t initPayload = 0x12345678u;
    OgmrRunDesc rdesc = { { &initPayload, sizeof(initPayload) }, 999u, OGMR_STEP_MODE_FIXED };
    OgmrRun run = NULL;
    if (ogmrRunCreate(graph, &adp, &rdesc, &run) != OGMR_STATUS_OK || !run) return 14;
    st.expectedRun = run;

    /* Release graph BEFORE stepping Run */
    ogmrGraphRelease(graph);

    if (ogmrRunGetState(run) != OGMR_RUN_STATE_ACTIVE) return 15;
    if (ogmrRunStep(run, 1.0) != OGMR_STATUS_OK) return 16;
    if (ogmrRunGetState(run) != OGMR_RUN_STATE_FINISHED) return 17;
    if (fabs(st.absorbed - 42.0) > 1e-12) return 18;
    if (st.inOpens != 1u || st.outOpens != 1u || st.closes != 2u) return 19;
    if (st.openAlignedOk != 2u || st.stepAlignedOk != 2u || st.closeAlignedOk != 2u || st.getRunOk != 2u) return 20;

    /* Terminal run rejects further Step/Cancel with INVALID_STATE */
    if (ogmrRunStep(run, 1.0) != OGMR_STATUS_INVALID_STATE) return 21;
    if (ogmrRunCancel(run) != OGMR_STATUS_INVALID_STATE) return 22;

    ogmrRunRelease(run);
    ogmrRunRelease(NULL);
    return 0;
}
