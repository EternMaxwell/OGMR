#include "ogmr/ogmr.h"

#include <math.h>
#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* ========================================================================= */
/* Independent Frozen v1.0.0 C11 ABI Baseline & CMake Version Lock           */
/* (Hand-maintained independently of Lean-generated ogmr_abi_check.c so a    */
/*  coordinated edit in AbiSpec.lean cannot silently break the frozen ABI!)  */
/* ========================================================================= */

_Static_assert(OGMR_VERSION_MAJOR == 1u, "OGMR_VERSION_MAJOR mismatch");
_Static_assert(OGMR_VERSION_MINOR == 0u, "OGMR_VERSION_MINOR mismatch");
#ifdef OGMR_CMAKE_VERSION_MAJOR
_Static_assert(OGMR_VERSION_MAJOR == OGMR_CMAKE_VERSION_MAJOR, "CMake PROJECT_VERSION_MAJOR != OGMR_VERSION_MAJOR");
_Static_assert(OGMR_VERSION_MINOR == OGMR_CMAKE_VERSION_MINOR, "CMake PROJECT_VERSION_MINOR != OGMR_VERSION_MINOR");
_Static_assert(OGMR_VERSION_PATCH == OGMR_CMAKE_VERSION_PATCH, "CMake PROJECT_VERSION_PATCH != OGMR_VERSION_PATCH");
#endif

/* Fundamental scalars, all 14 opaque handles, and all 5 value IDs */
_Static_assert(sizeof(OgmrBool) == 4u && OGMR_FALSE == 0u && OGMR_TRUE == 1u, "OgmrBool baseline");
_Static_assert(OGMR_STRLEN == SIZE_MAX, "OGMR_STRLEN baseline");
_Static_assert(sizeof(OgmrMeasureId) == 4u && OGMR_MEASURE_ID_NONE == 0u, "OgmrMeasureId baseline");
_Static_assert(sizeof(OgmrConceptId) == 4u && OGMR_CONCEPT_ID_NONE == 0u, "OgmrConceptId baseline");
_Static_assert(sizeof(OgmrNodeId) == 4u && OGMR_NODE_ID_NONE == 0u, "OgmrNodeId baseline");
_Static_assert(sizeof(OgmrInstanceId) == 4u && OGMR_INSTANCE_ID_NONE == 0u, "OgmrInstanceId baseline");
_Static_assert(sizeof(OgmrChannelId) == 8u && OGMR_CHANNEL_ID_NONE == 0ull, "OgmrChannelId baseline");

_Static_assert(sizeof(OgmrContext) == sizeof(void*), "OgmrContext handle baseline");
_Static_assert(sizeof(OgmrLexicon) == sizeof(void*), "OgmrLexicon handle baseline");
_Static_assert(sizeof(OgmrPattern) == sizeof(void*), "OgmrPattern handle baseline");
_Static_assert(sizeof(OgmrGraph) == sizeof(void*), "OgmrGraph handle baseline");
_Static_assert(sizeof(OgmrAdapter) == sizeof(void*), "OgmrAdapter handle baseline");
_Static_assert(sizeof(OgmrLexiconBuilder) == sizeof(void*), "OgmrLexiconBuilder handle baseline");
_Static_assert(sizeof(OgmrPatternBuilder) == sizeof(void*), "OgmrPatternBuilder handle baseline");
_Static_assert(sizeof(OgmrGraphBuilder) == sizeof(void*), "OgmrGraphBuilder handle baseline");
_Static_assert(sizeof(OgmrAdapterBuilder) == sizeof(void*), "OgmrAdapterBuilder handle baseline");
_Static_assert(sizeof(OgmrExecution) == sizeof(void*), "OgmrExecution handle baseline");
_Static_assert(sizeof(OgmrChannelOpenContext) == sizeof(void*), "OgmrChannelOpenContext handle baseline");
_Static_assert(sizeof(OgmrInChannelContext) == sizeof(void*), "OgmrInChannelContext handle baseline");
_Static_assert(sizeof(OgmrOutChannelContext) == sizeof(void*), "OgmrOutChannelContext handle baseline");
_Static_assert(sizeof(OgmrLocusSink) == sizeof(void*), "OgmrLocusSink handle baseline");

/* All 8 enumerations: 32-bit width + every enumerator value + *_FORCE32 */
_Static_assert(sizeof(OgmrStatus) == 4u, "OgmrStatus must be 32-bit");
_Static_assert(OGMR_STATUS_OK == 0
            && OGMR_STATUS_INVALID_ARGUMENT == 1
            && OGMR_STATUS_INVALID_STATE == 2
            && OGMR_STATUS_VALIDATION_FAILED == 3
            && OGMR_STATUS_ALREADY_EXISTS == 4
            && OGMR_STATUS_REENTRANT_CALL == 5
            && OGMR_STATUS_NOT_FOUND == 6
            && OGMR_STATUS_OUT_OF_MEMORY == 7
            && OGMR_STATUS_FORCE32 == 0x7FFFFFFF, "OgmrStatus baseline");

_Static_assert(sizeof(OgmrExitKind) == 4u, "OgmrExitKind must be 32-bit");
_Static_assert(OGMR_EXIT_KIND_NONE == 0
            && OGMR_EXIT_KIND_FLOW == 1
            && OGMR_EXIT_KIND_MATCH == 2
            && OGMR_EXIT_KIND_REST == 3
            && OGMR_EXIT_KIND_FORCE32 == 0x7FFFFFFF, "OgmrExitKind baseline");

_Static_assert(sizeof(OgmrStepMode) == 4u, "OgmrStepMode must be 32-bit");
_Static_assert(OGMR_STEP_MODE_FIXED == 0
            && OGMR_STEP_MODE_EXACT_SUBSTEP == 1
            && OGMR_STEP_MODE_FORCE32 == 0x7FFFFFFF, "OgmrStepMode baseline");

_Static_assert(sizeof(OgmrExecutionState) == 4u, "OgmrExecutionState must be 32-bit");
_Static_assert(OGMR_EXECUTION_STATE_FINISHED == 0
            && OGMR_EXECUTION_STATE_ACTIVE == 1
            && OGMR_EXECUTION_STATE_CANCELLED == 2
            && OGMR_EXECUTION_STATE_FORCE32 == 0x7FFFFFFF, "OgmrExecutionState baseline");

_Static_assert(sizeof(OgmrFlowKind) == 4u, "OgmrFlowKind must be 32-bit");
_Static_assert(OGMR_FLOW_KIND_CONTINUOUS == 0
            && OGMR_FLOW_KIND_PULSE == 1
            && OGMR_FLOW_KIND_FORCE32 == 0x7FFFFFFF, "OgmrFlowKind baseline");

_Static_assert(sizeof(OgmrCloseReason) == 4u, "OgmrCloseReason must be 32-bit");
_Static_assert(OGMR_CLOSE_REASON_DEPLETED == 0
            && OGMR_CLOSE_REASON_BY_WORLD == 1
            && OGMR_CLOSE_REASON_CANCELLED == 2
            && OGMR_CLOSE_REASON_FORCE32 == 0x7FFFFFFF, "OgmrCloseReason baseline");

_Static_assert(sizeof(OgmrDiagnosticCode) == 4u, "OgmrDiagnosticCode must be 32-bit");
_Static_assert(OGMR_DIAGNOSTIC_CODE_NONE == 0
            && OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED == 1
            && OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED == 2
            && OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED == 3
            && OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED == 4
            && OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT == 5
            && OGMR_DIAGNOSTIC_CODE_FORCE32 == 0x7FFFFFFF, "OgmrDiagnosticCode baseline");

_Static_assert(sizeof(OgmrJsonErrorCode) == 4u, "OgmrJsonErrorCode must be 32-bit");
_Static_assert(OGMR_JSON_ERROR_NONE == 0
            && OGMR_JSON_ERROR_SYNTAX == 1
            && OGMR_JSON_ERROR_SCHEMA_TYPE == 2
            && OGMR_JSON_ERROR_MISSING_FIELD == 3
            && OGMR_JSON_ERROR_UNKNOWN_FIELD == 4
            && OGMR_JSON_ERROR_UNRESOLVED_REF == 5
            && OGMR_JSON_ERROR_DUPLICATE_NAME == 6
            && OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE == 7
            && OGMR_JSON_ERROR_VALIDATION_FAILED == 8
            && OGMR_JSON_ERROR_FORCE32 == 0x7FFFFFFF, "OgmrJsonErrorCode baseline");

/* All 29 standard-layout structs on 64-bit targets */
#if defined(__x86_64__) || defined(_M_X64) || defined(__aarch64__) || defined(_M_ARM64)
_Static_assert(sizeof(OgmrBytesView) == 16u && offsetof(OgmrBytesView, size) == 8u, "OgmrBytesView baseline");
_Static_assert(sizeof(OgmrStringView) == 16u && offsetof(OgmrStringView, length) == 8u, "OgmrStringView baseline");
_Static_assert(sizeof(OgmrRange) == 16u && offsetof(OgmrRange, max) == 8u, "OgmrRange baseline");
_Static_assert(sizeof(OgmrAllocator) == 32u && offsetof(OgmrAllocator, allocate) == 8u && offsetof(OgmrAllocator, deallocate) == 24u, "OgmrAllocator baseline");
_Static_assert(sizeof(OgmrContextDesc) == 24u && offsetof(OgmrContextDesc, maxActivationsPerStep) == 8u && offsetof(OgmrContextDesc, quantumEpsilon) == 16u, "OgmrContextDesc baseline");
_Static_assert(sizeof(OgmrParamDesc) == 32u && offsetof(OgmrParamDesc, range) == 16u, "OgmrParamDesc baseline");
_Static_assert(sizeof(OgmrConceptDesc) == 40u && offsetof(OgmrConceptDesc, allowedMeasureCount) == 16u && offsetof(OgmrConceptDesc, paramCount) == 20u && offsetof(OgmrConceptDesc, allowedMeasures) == 24u && offsetof(OgmrConceptDesc, params) == 32u, "OgmrConceptDesc baseline");
_Static_assert(sizeof(OgmrNodeDesc) == 40u && offsetof(OgmrNodeDesc, threshold) == 8u && offsetof(OgmrNodeDesc, paramCount) == 24u && offsetof(OgmrNodeDesc, params) == 32u, "OgmrNodeDesc baseline");
_Static_assert(sizeof(OgmrChannelDesc) == 32u && offsetof(OgmrChannelDesc, exitKind) == 8u && offsetof(OgmrChannelDesc, bandwidth) == 24u, "OgmrChannelDesc baseline");
_Static_assert(sizeof(OgmrGraphChannelDesc) == 40u && offsetof(OgmrGraphChannelDesc, exitKind) == 8u && offsetof(OgmrGraphChannelDesc, toInstanceId) == 12u && offsetof(OgmrGraphChannelDesc, toNodeId) == 16u && offsetof(OgmrGraphChannelDesc, bandwidth) == 32u, "OgmrGraphChannelDesc baseline");
_Static_assert(sizeof(OgmrNamedPattern) == 24u && offsetof(OgmrNamedPattern, pattern) == 16u, "OgmrNamedPattern baseline");
_Static_assert(sizeof(OgmrJsonError) == 24u && offsetof(OgmrJsonError, line) == 8u && offsetof(OgmrJsonError, column) == 12u && offsetof(OgmrJsonError, code) == 16u, "OgmrJsonError baseline");
_Static_assert(sizeof(OgmrExecutionDesc) == 32u && offsetof(OgmrExecutionDesc, sourceTag) == 16u && offsetof(OgmrExecutionDesc, stepMode) == 24u, "OgmrExecutionDesc baseline");
_Static_assert(sizeof(OgmrMeasureInfo) == 24u && offsetof(OgmrMeasureInfo, name) == 8u, "OgmrMeasureInfo baseline");
_Static_assert(sizeof(OgmrConceptInfo) == 48u && offsetof(OgmrConceptInfo, allowedMeasureCount) == 4u && offsetof(OgmrConceptInfo, name) == 8u && offsetof(OgmrConceptInfo, allowedMeasures) == 24u && offsetof(OgmrConceptInfo, paramCount) == 32u && offsetof(OgmrConceptInfo, params) == 40u, "OgmrConceptInfo baseline");
_Static_assert(sizeof(OgmrConversionInfo) == 24u && offsetof(OgmrConversionInfo, rate) == 8u && offsetof(OgmrConversionInfo, loss) == 16u, "OgmrConversionInfo baseline");
_Static_assert(sizeof(OgmrConversionRoute) == 24u && offsetof(OgmrConversionRoute, hops) == 4u && offsetof(OgmrConversionRoute, rate) == 8u && offsetof(OgmrConversionRoute, retention) == 16u, "OgmrConversionRoute baseline");
_Static_assert(sizeof(OgmrNodeInfo) == 40u && offsetof(OgmrNodeInfo, conceptId) == 8u && offsetof(OgmrNodeInfo, threshold) == 16u && offsetof(OgmrNodeInfo, params) == 32u, "OgmrNodeInfo baseline");
_Static_assert(sizeof(OgmrChannelInfo) == 32u && offsetof(OgmrChannelInfo, exitKind) == 8u && offsetof(OgmrChannelInfo, bandwidth) == 24u, "OgmrChannelInfo baseline");
_Static_assert(sizeof(OgmrGraphEntryInfo) == 16u && offsetof(OgmrGraphEntryInfo, topologyBandwidth) == 8u, "OgmrGraphEntryInfo baseline");
_Static_assert(sizeof(OgmrInChannelOpenInfo) == 48u && offsetof(OgmrInChannelOpenInfo, measureId) == 8u && offsetof(OgmrInChannelOpenInfo, topologyBandwidth) == 16u && offsetof(OgmrInChannelOpenInfo, inLocus) == 24u && offsetof(OgmrInChannelOpenInfo, sourceTag) == 40u, "OgmrInChannelOpenInfo baseline");
_Static_assert(sizeof(OgmrInChannelStepInfo) == 72u && offsetof(OgmrInChannelStepInfo, dTau) == 16u && offsetof(OgmrInChannelStepInfo, budget) == 24u && offsetof(OgmrInChannelStepInfo, inLocus) == 32u && offsetof(OgmrInChannelStepInfo, outLocus) == 48u && offsetof(OgmrInChannelStepInfo, sourceTag) == 64u, "OgmrInChannelStepInfo baseline");
_Static_assert(sizeof(OgmrInChannelCloseInfo) == 56u && offsetof(OgmrInChannelCloseInfo, reason) == 12u && offsetof(OgmrInChannelCloseInfo, inLocus) == 16u && offsetof(OgmrInChannelCloseInfo, outLocus) == 32u && offsetof(OgmrInChannelCloseInfo, sourceTag) == 48u, "OgmrInChannelCloseInfo baseline");
_Static_assert(sizeof(OgmrOutChannelOpenInfo) == 64u && offsetof(OgmrOutChannelOpenInfo, flowKind) == 8u && offsetof(OgmrOutChannelOpenInfo, conceptId) == 16u && offsetof(OgmrOutChannelOpenInfo, params) == 24u && offsetof(OgmrOutChannelOpenInfo, topologyBandwidth) == 32u && offsetof(OgmrOutChannelOpenInfo, inLocus) == 40u && offsetof(OgmrOutChannelOpenInfo, sourceTag) == 56u, "OgmrOutChannelOpenInfo baseline");
_Static_assert(sizeof(OgmrOutChannelPulseInfo) == 88u && offsetof(OgmrOutChannelPulseInfo, conceptId) == 12u && offsetof(OgmrOutChannelPulseInfo, budget) == 32u && offsetof(OgmrOutChannelPulseInfo, flowWeight) == 40u && offsetof(OgmrOutChannelPulseInfo, inLocus) == 48u && offsetof(OgmrOutChannelPulseInfo, outLocus) == 64u && offsetof(OgmrOutChannelPulseInfo, sourceTag) == 80u, "OgmrOutChannelPulseInfo baseline");
_Static_assert(sizeof(OgmrOutChannelStreamInfo) == 96u && offsetof(OgmrOutChannelStreamInfo, conceptId) == 12u && offsetof(OgmrOutChannelStreamInfo, dTau) == 32u && offsetof(OgmrOutChannelStreamInfo, budget) == 40u && offsetof(OgmrOutChannelStreamInfo, flowWeight) == 48u && offsetof(OgmrOutChannelStreamInfo, inLocus) == 56u && offsetof(OgmrOutChannelStreamInfo, outLocus) == 72u && offsetof(OgmrOutChannelStreamInfo, sourceTag) == 88u, "OgmrOutChannelStreamInfo baseline");
_Static_assert(sizeof(OgmrOutChannelCloseInfo) == 72u && offsetof(OgmrOutChannelCloseInfo, conceptId) == 12u && offsetof(OgmrOutChannelCloseInfo, reason) == 16u && offsetof(OgmrOutChannelCloseInfo, params) == 24u && offsetof(OgmrOutChannelCloseInfo, inLocus) == 32u && offsetof(OgmrOutChannelCloseInfo, outLocus) == 48u && offsetof(OgmrOutChannelCloseInfo, sourceTag) == 64u, "OgmrOutChannelCloseInfo baseline");
_Static_assert(sizeof(OgmrLocusMergeEntry) == 24u && offsetof(OgmrLocusMergeEntry, weight) == 16u, "OgmrLocusMergeEntry baseline");
_Static_assert(sizeof(OgmrDiagnostic) == 32u && offsetof(OgmrDiagnostic, channelId) == 8u && offsetof(OgmrDiagnostic, reported) == 16u && offsetof(OgmrDiagnostic, clamped) == 24u, "OgmrDiagnostic baseline");
#endif

/* ========================================================================= */
/* Pure C11 End-to-End Smoke Test + Lean-Generated 84-Symbol ABI Link Check  */
/* ========================================================================= */

extern size_t ogmr_abi_verify_signatures_and_link(void);

typedef struct C11JsonBuf {
    char   data[4096];
    size_t len;
    int    overflow;
} C11JsonBuf;

static void OGMR_CALL c11_json_sink(void* ud, OgmrStringView text) {
    C11JsonBuf* buf = (C11JsonBuf*)ud;
    if (text.length + 1u > sizeof(buf->data)) {
        buf->overflow = 1;
        return;
    }
    if (text.length > 0u && text.data != NULL) {
        memcpy(buf->data, text.data, text.length);
    }
    buf->data[text.length] = '\0';
    buf->len = text.length;
}

static int c11_read_u32_locus(OgmrBytesView v, uint32_t* outVal) {
    if (v.data == NULL || v.size != sizeof(uint32_t)) return 0;
    if (((uintptr_t)v.data % 16u) != 0u) return 0;
    memcpy(outVal, v.data, sizeof(uint32_t));
    return 1;
}

#define C11_TAG_INIT       0x12345678u
#define C11_TAG_IN_OPEN    0xAABBCCDDu
#define C11_TAG_IN_STEP    0xDEADBEEFu
#define C11_TAG_OUT_OPEN   0x55667788u
#define C11_TAG_OUT_STEP   0xCAFEBABEu

typedef struct C11SmokeState {
    OgmrConceptId actConcept;
    double        absorbed;
    double        unhandled;
    double        seenParam;
    uint32_t      inOpens;
    uint32_t      inCloses;
    uint32_t      outOpens;
    uint32_t      outCloses;
    uint32_t      outNonePulseSteps;
    uint32_t      outNoneStreamSteps;
    uint32_t      isolationOk;
    uint32_t      ctxOk;
    uint32_t      flowKindOk;
} C11SmokeState;

static void OGMR_CALL c11_open_in(void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
    C11SmokeState* st = (C11SmokeState*)ud;
    uint32_t inVal = 0u;
    st->inOpens++;
    if (c11_read_u32_locus(info->inLocus, &inVal) && inVal == C11_TAG_INIT) {
        st->isolationOk++;
    }
    uint32_t tag = C11_TAG_IN_OPEN;
    OgmrBytesView v = { &tag, sizeof(tag) };
    if (ctx != NULL &&
        ogmrChannelOpenContextSetBandwidth(ctx, INFINITY) == OGMR_STATUS_OK &&
        ogmrChannelOpenContextSetOutLocus(ctx, v) == OGMR_STATUS_OK) {
        st->ctxOk++;
    }
}

static void OGMR_CALL c11_step_in(void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ctx) {
    C11SmokeState* st = (C11SmokeState*)ud;
    uint32_t inVal = 0u;
    uint32_t outVal = 0u;
    if (c11_read_u32_locus(info->inLocus, &inVal) && inVal == C11_TAG_INIT &&
        c11_read_u32_locus(info->outLocus, &outVal) && outVal == C11_TAG_IN_OPEN &&
        isinf(info->budget) && info->budget > 0.0) {
        st->isolationOk++;
    }
    uint32_t nextOut = C11_TAG_IN_STEP;
    OgmrBytesView v = { &nextOut, sizeof(nextOut) };
    (void)ogmrInChannelContextSetOutLocus(ctx, v);
    (void)ogmrInChannelContextSupply(ctx, 50.0);
    (void)ogmrInChannelContextClose(ctx);
}

static void OGMR_CALL c11_close_in(void* ud, const OgmrInChannelCloseInfo* info) {
    C11SmokeState* st = (C11SmokeState*)ud;
    uint32_t inVal = 0u;
    uint32_t outVal = 0u;
    if (info->reason == OGMR_CLOSE_REASON_BY_WORLD &&
        c11_read_u32_locus(info->inLocus, &inVal) && inVal == C11_TAG_INIT &&
        c11_read_u32_locus(info->outLocus, &outVal) && outVal == C11_TAG_IN_STEP) {
        st->isolationOk++;
    }
    st->inCloses++;
}

static void OGMR_CALL c11_open_out(void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
    C11SmokeState* st = (C11SmokeState*)ud;
    uint32_t inVal = 0u;
    if (info->conceptId == st->actConcept) {
        st->outOpens++;
        if (info->flowKind == OGMR_FLOW_KIND_CONTINUOUS) {
            st->flowKindOk++;
        }
        if (info->paramCount == 1u && info->params != NULL) {
            st->seenParam = info->params[0];
        }
        if (c11_read_u32_locus(info->inLocus, &inVal) && inVal == C11_TAG_IN_STEP) {
            st->isolationOk++;
        }
        uint32_t tag = C11_TAG_OUT_OPEN;
        OgmrBytesView v = { &tag, sizeof(tag) };
        if (ctx != NULL &&
            ogmrChannelOpenContextSetBandwidth(ctx, INFINITY) == OGMR_STATUS_OK &&
            ogmrChannelOpenContextSetOutLocus(ctx, v) == OGMR_STATUS_OK) {
            st->ctxOk++;
        }
    }
}

static void OGMR_CALL c11_step_pulse(void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext ctx) {
    C11SmokeState* st = (C11SmokeState*)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
        st->outNonePulseSteps++;
        st->unhandled += info->budget;
        if (ctx == NULL && ogmrOutChannelContextConsume(ctx, 1.0) == OGMR_STATUS_INVALID_ARGUMENT) {
            st->ctxOk++;
        }
        return;
    }
    if (info->conceptId == st->actConcept && ctx != NULL) {
        st->absorbed += info->budget;
        (void)ogmrOutChannelContextConsume(ctx, info->budget);
    }
}

static void OGMR_CALL c11_step_stream(void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext ctx) {
    C11SmokeState* st = (C11SmokeState*)ud;
    uint32_t inVal = 0u;
    uint32_t outVal = 0u;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
        st->outNoneStreamSteps++;
        st->unhandled += info->budget;
        if (ctx == NULL && ogmrOutChannelContextConsume(ctx, 1.0) == OGMR_STATUS_INVALID_ARGUMENT) {
            st->ctxOk++;
        }
        return;
    }
    if (info->conceptId == st->actConcept && ctx != NULL) {
        if (c11_read_u32_locus(info->inLocus, &inVal) && inVal == C11_TAG_IN_STEP &&
            c11_read_u32_locus(info->outLocus, &outVal) && outVal == C11_TAG_OUT_OPEN) {
            st->isolationOk++;
        }
        uint32_t nextOut = C11_TAG_OUT_STEP;
        OgmrBytesView v = { &nextOut, sizeof(nextOut) };
        (void)ogmrOutChannelContextSetOutLocus(ctx, v);
        st->absorbed += info->budget;
        (void)ogmrOutChannelContextConsume(ctx, info->budget);
    }
}

static void OGMR_CALL c11_close_out(void* ud, const OgmrOutChannelCloseInfo* info) {
    C11SmokeState* st = (C11SmokeState*)ud;
    uint32_t inVal = 0u;
    uint32_t outVal = 0u;
    if (info->conceptId == st->actConcept &&
        info->reason == OGMR_CLOSE_REASON_DEPLETED &&
        c11_read_u32_locus(info->inLocus, &inVal) && inVal == C11_TAG_IN_STEP &&
        c11_read_u32_locus(info->outLocus, &outVal) && outVal == C11_TAG_OUT_STEP) {
        st->isolationOk++;
    }
    st->outCloses++;
}

int ogmr_c11_smoke_test(void) {
    /* Force linkage and signature verification of all 84 public C11 exports */
    if (ogmr_abi_verify_signatures_and_link() != 84u) return 100;

    OgmrContext ctx = NULL;
    if (ogmrContextCreate(NULL, &ctx) != OGMR_STATUS_OK || !ctx) return 1;
    ogmrContextAddRef(ctx);
    ogmrContextRelease(ctx);

    /* LexiconBuilder: Clear + rebuild + allowedMeasures + named OgmrParamDesc + queries + JSON round-trip */
    OgmrLexiconBuilder lb = NULL;
    if (ogmrLexiconBuilderCreate(ctx, &lb) != OGMR_STATUS_OK || !lb) return 2;

    OgmrMeasureId mScratch = OGMR_MEASURE_ID_NONE;
    if (ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ "scratch", OGMR_STRLEN }, &mScratch) != OGMR_STATUS_OK || mScratch == 0u) return 3;
    if (ogmrLexiconBuilderClear(lb) != OGMR_STATUS_OK) return 4;

    OgmrMeasureId mMana = OGMR_MEASURE_ID_NONE;
    OgmrMeasureId mFire = OGMR_MEASURE_ID_NONE;
    if (ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ "mana", OGMR_STRLEN }, &mMana) != OGMR_STATUS_OK || mMana <= mScratch) return 5;
    if (ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ "fire", OGMR_STRLEN }, &mFire) != OGMR_STATUS_OK || mFire <= mMana) return 6;
    if (ogmrLexiconBuilderAddConversion(lb, mMana, mFire, 0.8, 0.1) != OGMR_STATUS_OK) return 7;

    OgmrMeasureId allowed[2] = { mMana, mFire };
    OgmrParamDesc pDesc = { { "power", OGMR_STRLEN }, { 0.0, 100.0 } };
    OgmrConceptDesc cdesc = { { "zap", OGMR_STRLEN }, 2u, 1u, allowed, &pDesc };
    OgmrConceptId cZap = OGMR_CONCEPT_ID_NONE;
    if (ogmrLexiconBuilderAddConcept(lb, &cdesc, &cZap) != OGMR_STATUS_OK || cZap == 0u) return 8;

    OgmrLexicon lex = NULL;
    if (ogmrLexiconBuilderBuild(lb, &lex) != OGMR_STATUS_OK || !lex) return 9;

    /* Read-only Lexicon queries */
    OgmrMeasureId foundM = OGMR_MEASURE_ID_NONE;
    OgmrConceptId foundC = OGMR_CONCEPT_ID_NONE;
    if (ogmrLexiconFindMeasure(lex, (OgmrStringView){ "fire", OGMR_STRLEN }, &foundM) != OGMR_STATUS_OK || foundM != mFire) return 10;
    if (ogmrLexiconFindConcept(lex, (OgmrStringView){ "zap", OGMR_STRLEN }, &foundC) != OGMR_STATUS_OK || foundC != cZap) return 11;
    if (ogmrLexiconGetMeasureCount(lex) != 2u || ogmrLexiconGetConceptCount(lex) != 1u || ogmrLexiconGetConversionCount(lex) != 1u) return 12;

    OgmrMeasureInfo mInfo;
    OgmrConceptInfo cInfo;
    OgmrConversionInfo convInfo;
    OgmrConversionRoute route;
    if (ogmrLexiconGetMeasureAt(lex, 0u, &mInfo) != OGMR_STATUS_OK || mInfo.id != mMana) return 13;
    if (ogmrLexiconGetMeasureInfo(lex, mFire, &mInfo) != OGMR_STATUS_OK || mInfo.name.length != 4u) return 14;
    if (ogmrLexiconGetConceptAt(lex, 0u, &cInfo) != OGMR_STATUS_OK || cInfo.allowedMeasureCount != 2u || cInfo.paramCount != 1u) return 15;
    if (ogmrLexiconGetConceptInfo(lex, cZap, &cInfo) != OGMR_STATUS_OK || cInfo.params[0].name.length != 5u) return 16;
    if (ogmrLexiconGetConversionAt(lex, 0u, &convInfo) != OGMR_STATUS_OK || fabs(convInfo.rate - 0.8) > 1e-12) return 17;
    if (ogmrLexiconGetConversionRoute(lex, mMana, mFire, &route) != OGMR_STATUS_OK ||
        route.reachable != OGMR_TRUE || route.hops != 1u || fabs(route.rate - 0.8) > 1e-12 || fabs(route.retention - 0.9) > 1e-12) return 18;

    /* Lexicon DumpJson -> LoadJson round-trip */
    C11JsonBuf lexJson;
    memset(&lexJson, 0, sizeof(lexJson));
    if (ogmrLexiconDumpJson(lex, c11_json_sink, &lexJson) != OGMR_STATUS_OK || lexJson.overflow || lexJson.len == 0u) return 19;
    OgmrJsonError jErr;
    if (ogmrLexiconBuilderLoadJson(lb, 0u, NULL, (OgmrStringView){ lexJson.data, lexJson.len }, &jErr) != OGMR_STATUS_OK ||
        jErr.code != OGMR_JSON_ERROR_NONE) return 20;
    OgmrLexicon lexRt = NULL;
    if (ogmrLexiconBuilderBuild(lb, &lexRt) != OGMR_STATUS_OK || !lexRt) return 21;
    if (ogmrLexiconGetMeasureCount(lexRt) != 2u || ogmrLexiconGetConceptCount(lexRt) != 1u || ogmrLexiconGetConversionCount(lexRt) != 1u) return 22;
    ogmrLexiconRelease(lexRt);
    ogmrLexiconBuilderRelease(lb);

    /* PatternBuilder: Clear + rebuild + bandwidth 0.0 -> +INFINITY + queries + DumpJson -> LoadJson round-trip */
    OgmrPatternBuilder pb = NULL;
    if (ogmrPatternBuilderCreate(lex, &pb) != OGMR_STATUS_OK || !pb) return 23;

    OgmrNodeDesc nIn = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, NULL };
    OgmrNodeId idScratch = OGMR_NODE_ID_NONE;
    if (ogmrPatternBuilderAddNode(pb, &nIn, &idScratch) != OGMR_STATUS_OK || idScratch != 1u) return 24;
    if (ogmrPatternBuilderClear(pb) != OGMR_STATUS_OK) return 25;

    OgmrNodeId idIn = OGMR_NODE_ID_NONE;
    if (ogmrPatternBuilderAddNode(pb, &nIn, &idIn) != OGMR_STATUS_OK || idIn != 1u) return 26;
    double pVal = 150.0; /* clamped to 100.0 on graph lowering */
    OgmrNodeDesc nOut = { mFire, cZap, 0.0, 0.0, 1u, &pVal };
    OgmrNodeId idOut = OGMR_NODE_ID_NONE;
    if (ogmrPatternBuilderAddNode(pb, &nOut, &idOut) != OGMR_STATUS_OK || idOut != 2u) return 27;
    /* Authoring internal channel bandwidth 0.0 lowers to +INFINITY */
    OgmrChannelDesc chDesc = { idIn, idOut, OGMR_EXIT_KIND_NONE, 1.0, 0.0 };
    if (ogmrPatternBuilderAddChannel(pb, &chDesc) != OGMR_STATUS_OK) return 28;

    OgmrPattern pat = NULL;
    if (ogmrPatternBuilderBuild(pb, &pat) != OGMR_STATUS_OK || !pat) return 29;
    if (ogmrPatternGetNodeCount(pat) != 2u || ogmrPatternGetChannelCount(pat) != 1u) return 30;
    OgmrNodeInfo nInfo;
    OgmrChannelInfo chInfo;
    if (ogmrPatternGetNodeAt(pat, 0u, &nInfo) != OGMR_STATUS_OK || nInfo.id != 1u || nInfo.measureId != mMana) return 31;
    if (ogmrPatternGetNodeInfo(pat, idOut, &nInfo) != OGMR_STATUS_OK || nInfo.conceptId != cZap || nInfo.paramCount != 1u) return 32;
    if (ogmrPatternGetChannelAt(pat, 0u, &chInfo) != OGMR_STATUS_OK ||
        chInfo.fromNodeId != 1u || chInfo.toNodeId != 2u ||
        !isinf(chInfo.bandwidth) || !(chInfo.bandwidth > 0.0)) return 33;

    C11JsonBuf patJson;
    memset(&patJson, 0, sizeof(patJson));
    if (ogmrPatternDumpJson(pat, c11_json_sink, &patJson) != OGMR_STATUS_OK || patJson.overflow || patJson.len == 0u) return 34;
    if (ogmrPatternBuilderLoadJson(pb, (OgmrStringView){ patJson.data, patJson.len }, &jErr) != OGMR_STATUS_OK ||
        jErr.code != OGMR_JSON_ERROR_NONE) return 35;
    OgmrPattern patRt = NULL;
    if (ogmrPatternBuilderBuild(pb, &patRt) != OGMR_STATUS_OK || !patRt) return 36;
    if (ogmrPatternGetNodeCount(patRt) != 2u || ogmrPatternGetChannelCount(patRt) != 1u) return 37;
    ogmrPatternRelease(patRt);
    ogmrPatternBuilderRelease(pb);

    /* GraphBuilder: Clear + AddInstance + Build + entry queries */
    OgmrGraphBuilder gb = NULL;
    if (ogmrGraphBuilderCreate(lex, &gb) != OGMR_STATUS_OK || !gb) return 38;
    OgmrInstanceId inst = OGMR_INSTANCE_ID_NONE;
    if (ogmrGraphBuilderAddInstance(gb, pat, &inst) != OGMR_STATUS_OK || inst != 1u) return 39;
    if (ogmrGraphBuilderClear(gb) != OGMR_STATUS_OK) return 40;
    if (ogmrGraphBuilderAddInstance(gb, pat, &inst) != OGMR_STATUS_OK || inst != 1u) return 41;
    OgmrGraph graph = NULL;
    if (ogmrGraphBuilderBuild(gb, &graph) != OGMR_STATUS_OK || !graph) return 42;
    ogmrGraphBuilderRelease(gb);

    if (ogmrGraphGetEntryCount(graph) != 1u) return 43;
    OgmrGraphEntryInfo entryInfo;
    if (ogmrGraphGetEntryAt(graph, 0u, &entryInfo) != OGMR_STATUS_OK ||
        entryInfo.measureId != mMana || !isinf(entryInfo.topologyBandwidth) || !(entryInfo.topologyBandwidth > 0.0)) return 44;

    /* AdapterBuilder: 5 required + optional openIn/closeIn + Clear + Build */
    OgmrAdapterBuilder ab = NULL;
    if (ogmrAdapterBuilderCreate(ctx, &ab) != OGMR_STATUS_OK || !ab) return 45;
    if (ogmrAdapterBuilderSetInChannelStep(ab, c11_step_in) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetOutChannelOpen(ab, c11_open_out) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetOutChannelPulse(ab, c11_step_pulse) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetOutChannelStream(ab, c11_step_stream) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetOutChannelClose(ab, c11_close_out) != OGMR_STATUS_OK) return 46;
    /* Optional openIn/closeIn may be omitted and Build still succeeds */
    OgmrAdapter adpMin = NULL;
    if (ogmrAdapterBuilderBuild(ab, &adpMin) != OGMR_STATUS_OK || !adpMin) return 47;
    ogmrAdapterRelease(adpMin);

    if (ogmrAdapterBuilderClear(ab) != OGMR_STATUS_OK) return 48;
    OgmrAdapter adp = NULL;
    if (ogmrAdapterBuilderBuild(ab, &adp) != OGMR_STATUS_VALIDATION_FAILED || adp != NULL) return 49;
    if (ogmrAdapterBuilderSetInChannelOpen(ab, c11_open_in) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetInChannelStep(ab, c11_step_in) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetInChannelClose(ab, c11_close_in) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetOutChannelOpen(ab, c11_open_out) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetOutChannelPulse(ab, c11_step_pulse) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetOutChannelStream(ab, c11_step_stream) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetOutChannelClose(ab, c11_close_out) != OGMR_STATUS_OK) return 50;
    if (ogmrAdapterBuilderBuild(ab, &adp) != OGMR_STATUS_OK || !adp) return 51;
    ogmrAdapterBuilderRelease(ab);

    /* Exercise AddRef on remaining shared handles, then release upstream assets BEFORE Execution */
    ogmrLexiconAddRef(lex);
    ogmrLexiconRelease(lex);
    ogmrPatternAddRef(pat);
    ogmrPatternRelease(pat);
    ogmrGraphAddRef(graph);
    ogmrGraphRelease(graph);
    ogmrAdapterAddRef(adp);
    ogmrAdapterRelease(adp);

    ogmrPatternRelease(pat);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);

    C11SmokeState st;
    memset(&st, 0, sizeof(st));
    st.actConcept = cZap;

    uint32_t initPayload = C11_TAG_INIT;
    OgmrExecutionDesc edesc = { { &initPayload, sizeof(initPayload) }, 999u, OGMR_STEP_MODE_FIXED };
    OgmrExecution exec = NULL;
    if (ogmrExecutionCreate(graph, adp, &edesc, &exec) != OGMR_STATUS_OK || !exec) return 52;

    /* Release Graph and Adapter BEFORE stepping Execution (order-independent lifetime) */
    ogmrGraphRelease(graph);
    ogmrAdapterRelease(adp);

    if (ogmrExecutionGetState(exec) != OGMR_EXECUTION_STATE_ACTIVE) return 53;
    if (ogmrExecutionStep(exec, 1.0, &st) != OGMR_STATUS_OK) return 54;
    if (ogmrExecutionGetState(exec) != OGMR_EXECUTION_STATE_FINISHED) return 55;
    if (fabs(st.absorbed - 40.0) > 1e-12 || fabs(st.unhandled - 5.0) > 1e-12 || fabs(st.seenParam - 100.0) > 1e-12) return 56;
    if (st.inOpens != 1u || st.inCloses != 1u || st.outOpens != 1u || st.outCloses != 1u) return 57;
    if (st.outNonePulseSteps != 0u || st.outNoneStreamSteps != 1u || st.flowKindOk != 1u) return 58;
    if (st.ctxOk != 3u || st.isolationOk != 6u) return 59;

    /* Terminal Execution rejects further Step/Cancel with INVALID_STATE */
    if (ogmrExecutionStep(exec, 1.0, &st) != OGMR_STATUS_INVALID_STATE) return 60;
    if (ogmrExecutionCancel(exec, &st) != OGMR_STATUS_INVALID_STATE) return 61;

    ogmrExecutionRelease(exec);

    /* NULL-safe AddRef (all 5) & Release (all 10) */
    ogmrContextAddRef(NULL);
    ogmrLexiconAddRef(NULL);
    ogmrPatternAddRef(NULL);
    ogmrGraphAddRef(NULL);
    ogmrAdapterAddRef(NULL);
    ogmrContextRelease(NULL);
    ogmrLexiconBuilderRelease(NULL);
    ogmrLexiconRelease(NULL);
    ogmrPatternBuilderRelease(NULL);
    ogmrPatternRelease(NULL);
    ogmrGraphBuilderRelease(NULL);
    ogmrGraphRelease(NULL);
    ogmrAdapterBuilderRelease(NULL);
    ogmrAdapterRelease(NULL);
    ogmrExecutionRelease(NULL);
    return 0;
}
