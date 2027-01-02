#include "ogmr/ogmr.h"

#include <math.h>
#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* ========================================================================= */
/* Independent Frozen v1.1.0 C11 ABI Baseline & CMake Version Lock           */
/* (Hand-maintained independently of Lean-generated ogmr_abi_check.c so a    */
/*  coordinated edit in AbiSpec.lean cannot silently break the frozen ABI!)  */
/* ========================================================================= */

_Static_assert(OGMR_VERSION_MAJOR == 1u, "OGMR_VERSION_MAJOR mismatch");
_Static_assert(OGMR_VERSION_MINOR == 1u, "OGMR_VERSION_MINOR mismatch");
#ifdef OGMR_CMAKE_VERSION_MAJOR
_Static_assert(OGMR_VERSION_MAJOR == OGMR_CMAKE_VERSION_MAJOR, "CMake PROJECT_VERSION_MAJOR != OGMR_VERSION_MAJOR");
_Static_assert(OGMR_VERSION_MINOR == OGMR_CMAKE_VERSION_MINOR, "CMake PROJECT_VERSION_MINOR != OGMR_VERSION_MINOR");
_Static_assert(OGMR_VERSION_PATCH == OGMR_CMAKE_VERSION_PATCH, "CMake PROJECT_VERSION_PATCH != OGMR_VERSION_PATCH");
#endif

/* Fundamental scalars, all 12 opaque handles, and all 5 value IDs */
_Static_assert(sizeof(OgmrBool) == 4u && OGMR_FALSE == 0u && OGMR_TRUE == 1u, "OgmrBool baseline");
_Static_assert(OGMR_STRLEN == SIZE_MAX, "OGMR_STRLEN baseline");
_Static_assert(sizeof(OgmrMeasureId) == 4u && OGMR_MEASURE_ID_NONE == 0u, "OgmrMeasureId baseline");
_Static_assert(sizeof(OgmrConceptId) == 4u && OGMR_CONCEPT_ID_NONE == 0u, "OgmrConceptId baseline");
_Static_assert(sizeof(OgmrNodeId) == 4u && OGMR_NODE_ID_NONE == 0u, "OgmrNodeId baseline");
_Static_assert(sizeof(OgmrInstanceId) == 4u && OGMR_INSTANCE_ID_NONE == 0u, "OgmrInstanceId baseline");
_Static_assert(sizeof(OgmrChannelId) == 8u && OGMR_CHANNEL_ID_NONE == 0ull, "OgmrChannelId baseline");

_Static_assert(sizeof(OgmrContext) == sizeof(void*), "OgmrContext handle baseline");
_Static_assert(sizeof(OgmrLexicon) == sizeof(void*), "OgmrLexicon handle baseline");
_Static_assert(sizeof(OgmrGraph) == sizeof(void*), "OgmrGraph handle baseline");
_Static_assert(sizeof(OgmrAdapter) == sizeof(void*), "OgmrAdapter handle baseline");
_Static_assert(sizeof(OgmrLexiconBuilder) == sizeof(void*), "OgmrLexiconBuilder handle baseline");
_Static_assert(sizeof(OgmrGraphBuilder) == sizeof(void*), "OgmrGraphBuilder handle baseline");
_Static_assert(sizeof(OgmrAdapterBuilder) == sizeof(void*), "OgmrAdapterBuilder handle baseline");
_Static_assert(sizeof(OgmrExecution) == sizeof(void*), "OgmrExecution handle baseline");
_Static_assert(sizeof(OgmrChannelOpenContext) == sizeof(void*), "OgmrChannelOpenContext handle baseline");
_Static_assert(sizeof(OgmrInChannelContext) == sizeof(void*), "OgmrInChannelContext handle baseline");
_Static_assert(sizeof(OgmrOutChannelContext) == sizeof(void*), "OgmrOutChannelContext handle baseline");
_Static_assert(sizeof(OgmrLocusSink) == sizeof(void*), "OgmrLocusSink handle baseline");

/* All 11 enumerations: 32-bit width + every enumerator value + *_FORCE32 */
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
            && OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS == 6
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

_Static_assert(sizeof(OgmrValidationErrorCode) == 4u, "OgmrValidationErrorCode must be 32-bit");
_Static_assert(OGMR_VALIDATION_ERROR_NONE == 0
            && OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE == 1
            && OGMR_VALIDATION_ERROR_EMPTY_GRAPH == 2
            && OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW == 3
            && OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE == 4
            && OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION == 5
            && OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE == 6
            && OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE == 7
            && OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT == 8
            && OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND == 9
            && OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT == 10
            && OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE == 11
            && OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT == 12
            && OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE == 13
            && OGMR_VALIDATION_ERROR_FORCE32 == 0x7FFFFFFF, "OgmrValidationErrorCode baseline");
_Static_assert(sizeof(OgmrAdapterStrictFlags) == 4u
            && OGMR_ADAPTER_STRICT_NONE == 0 && OGMR_ADAPTER_STRICT_IN == 1
            && OGMR_ADAPTER_STRICT_OUT_CONCEPT == 2 && OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT == 4
            && OGMR_ADAPTER_STRICT_OUT_NONE == 8 && OGMR_ADAPTER_STRICT_LOCUS_TOTAL == 16
            && OGMR_ADAPTER_STRICT_DEFAULT == 3 && OGMR_ADAPTER_STRICT_ALL == 31
            && OGMR_ADAPTER_STRICT_FORCE32 == 0x7FFFFFFF, "OgmrAdapterStrictFlags baseline");
_Static_assert(sizeof(OgmrUnhandledLocusPolicy) == 4u
            && OGMR_UNHANDLED_LOCUS_POLICY_REST == 0 && OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE == 1
            && OGMR_UNHANDLED_LOCUS_POLICY_FORCE32 == 0x7FFFFFFF, "OgmrUnhandledLocusPolicy baseline");

/* All 33 standard-layout structs on 64-bit targets */
_Static_assert(sizeof(OgmrInHandler) == 24u && offsetof(OgmrInHandler, open) == 0u
            && offsetof(OgmrInHandler, step) == 8u && offsetof(OgmrInHandler, close) == 16u,
               "OgmrInHandler baseline");
_Static_assert(sizeof(OgmrOutHandler) == 32u && offsetof(OgmrOutHandler, open) == 0u
            && offsetof(OgmrOutHandler, pulse) == 8u && offsetof(OgmrOutHandler, stream) == 16u
            && offsetof(OgmrOutHandler, close) == 24u, "OgmrOutHandler baseline");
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
_Static_assert(sizeof(OgmrNamedGraph) == 24u && offsetof(OgmrNamedGraph, graph) == 16u, "OgmrNamedGraph baseline");
_Static_assert(sizeof(OgmrJsonError) == 24u && offsetof(OgmrJsonError, line) == 8u && offsetof(OgmrJsonError, column) == 12u && offsetof(OgmrJsonError, code) == 16u, "OgmrJsonError baseline");
_Static_assert(sizeof(OgmrExecutionDesc) == 32u && offsetof(OgmrExecutionDesc, sourceTag) == 16u && offsetof(OgmrExecutionDesc, stepMode) == 24u, "OgmrExecutionDesc baseline");
_Static_assert(sizeof(OgmrMeasureInfo) == 24u && offsetof(OgmrMeasureInfo, name) == 8u, "OgmrMeasureInfo baseline");
_Static_assert(sizeof(OgmrConceptInfo) == 48u && offsetof(OgmrConceptInfo, allowedMeasureCount) == 4u && offsetof(OgmrConceptInfo, name) == 8u && offsetof(OgmrConceptInfo, allowedMeasures) == 24u && offsetof(OgmrConceptInfo, paramCount) == 32u && offsetof(OgmrConceptInfo, params) == 40u, "OgmrConceptInfo baseline");
_Static_assert(sizeof(OgmrConversionInfo) == 24u && offsetof(OgmrConversionInfo, rate) == 8u && offsetof(OgmrConversionInfo, loss) == 16u, "OgmrConversionInfo baseline");
_Static_assert(sizeof(OgmrConversionRoute) == 24u && offsetof(OgmrConversionRoute, hops) == 4u && offsetof(OgmrConversionRoute, rate) == 8u && offsetof(OgmrConversionRoute, retention) == 16u, "OgmrConversionRoute baseline");
_Static_assert(sizeof(OgmrNodeInfo) == 48u && offsetof(OgmrNodeInfo, instanceId) == 4u && offsetof(OgmrNodeInfo, sourceNodeId) == 8u && offsetof(OgmrNodeInfo, measureId) == 12u && offsetof(OgmrNodeInfo, conceptId) == 16u && offsetof(OgmrNodeInfo, paramCount) == 20u && offsetof(OgmrNodeInfo, threshold) == 24u && offsetof(OgmrNodeInfo, leak) == 32u && offsetof(OgmrNodeInfo, params) == 40u, "OgmrNodeInfo baseline");
_Static_assert(sizeof(OgmrChannelInfo) == 32u && offsetof(OgmrChannelInfo, exitKind) == 8u && offsetof(OgmrChannelInfo, instanceId) == 12u && offsetof(OgmrChannelInfo, weight) == 16u && offsetof(OgmrChannelInfo, bandwidth) == 24u, "OgmrChannelInfo baseline");
_Static_assert(sizeof(OgmrInstanceInfo) == 24u && offsetof(OgmrInstanceInfo, id) == 0u && offsetof(OgmrInstanceInfo, firstNodeId) == 4u && offsetof(OgmrInstanceInfo, nodeCount) == 8u && offsetof(OgmrInstanceInfo, graph) == 16u, "OgmrInstanceInfo baseline");
_Static_assert(sizeof(OgmrGraphEntryInfo) == 16u && offsetof(OgmrGraphEntryInfo, topologyBandwidth) == 8u, "OgmrGraphEntryInfo baseline");
_Static_assert(sizeof(OgmrInChannelOpenInfo) == 56u && offsetof(OgmrInChannelOpenInfo, measureId) == 8u && offsetof(OgmrInChannelOpenInfo, entryIndex) == 12u && offsetof(OgmrInChannelOpenInfo, entryCount) == 16u && offsetof(OgmrInChannelOpenInfo, topologyBandwidth) == 24u && offsetof(OgmrInChannelOpenInfo, inLocus) == 32u && offsetof(OgmrInChannelOpenInfo, sourceTag) == 48u, "OgmrInChannelOpenInfo baseline");
_Static_assert(sizeof(OgmrInChannelStepInfo) == 72u && offsetof(OgmrInChannelStepInfo, dTau) == 16u && offsetof(OgmrInChannelStepInfo, budget) == 24u && offsetof(OgmrInChannelStepInfo, inLocus) == 32u && offsetof(OgmrInChannelStepInfo, outLocus) == 48u && offsetof(OgmrInChannelStepInfo, sourceTag) == 64u, "OgmrInChannelStepInfo baseline");
_Static_assert(sizeof(OgmrInChannelCloseInfo) == 56u && offsetof(OgmrInChannelCloseInfo, reason) == 12u && offsetof(OgmrInChannelCloseInfo, inLocus) == 16u && offsetof(OgmrInChannelCloseInfo, outLocus) == 32u && offsetof(OgmrInChannelCloseInfo, sourceTag) == 48u, "OgmrInChannelCloseInfo baseline");
_Static_assert(sizeof(OgmrOutChannelOpenInfo) == 64u && offsetof(OgmrOutChannelOpenInfo, flowKind) == 8u && offsetof(OgmrOutChannelOpenInfo, conceptId) == 16u && offsetof(OgmrOutChannelOpenInfo, params) == 24u && offsetof(OgmrOutChannelOpenInfo, topologyBandwidth) == 32u && offsetof(OgmrOutChannelOpenInfo, inLocus) == 40u && offsetof(OgmrOutChannelOpenInfo, sourceTag) == 56u, "OgmrOutChannelOpenInfo baseline");
_Static_assert(sizeof(OgmrOutChannelPulseInfo) == 80u && offsetof(OgmrOutChannelPulseInfo, conceptId) == 12u && offsetof(OgmrOutChannelPulseInfo, budget) == 32u && offsetof(OgmrOutChannelPulseInfo, inLocus) == 40u && offsetof(OgmrOutChannelPulseInfo, outLocus) == 56u && offsetof(OgmrOutChannelPulseInfo, sourceTag) == 72u, "OgmrOutChannelPulseInfo baseline");
_Static_assert(sizeof(OgmrOutChannelStreamInfo) == 88u && offsetof(OgmrOutChannelStreamInfo, conceptId) == 12u && offsetof(OgmrOutChannelStreamInfo, dTau) == 32u && offsetof(OgmrOutChannelStreamInfo, budget) == 40u && offsetof(OgmrOutChannelStreamInfo, inLocus) == 48u && offsetof(OgmrOutChannelStreamInfo, outLocus) == 64u && offsetof(OgmrOutChannelStreamInfo, sourceTag) == 80u, "OgmrOutChannelStreamInfo baseline");
_Static_assert(sizeof(OgmrOutChannelCloseInfo) == 72u && offsetof(OgmrOutChannelCloseInfo, conceptId) == 12u && offsetof(OgmrOutChannelCloseInfo, reason) == 16u && offsetof(OgmrOutChannelCloseInfo, params) == 24u && offsetof(OgmrOutChannelCloseInfo, inLocus) == 32u && offsetof(OgmrOutChannelCloseInfo, outLocus) == 48u && offsetof(OgmrOutChannelCloseInfo, sourceTag) == 64u, "OgmrOutChannelCloseInfo baseline");
_Static_assert(sizeof(OgmrLocusMergeEntry) == 24u && offsetof(OgmrLocusMergeEntry, weight) == 16u, "OgmrLocusMergeEntry baseline");
_Static_assert(sizeof(OgmrDiagnostic) == 40u && offsetof(OgmrDiagnostic, channelId) == 8u && offsetof(OgmrDiagnostic, reported) == 16u && offsetof(OgmrDiagnostic, clamped) == 24u && offsetof(OgmrDiagnostic, sourceTag) == 32u, "OgmrDiagnostic baseline");
_Static_assert(sizeof(OgmrValidationError) == 40u && offsetof(OgmrValidationError, instanceId) == 4u && offsetof(OgmrValidationError, nodeId) == 8u && offsetof(OgmrValidationError, exitKind) == 12u && offsetof(OgmrValidationError, measureId) == 16u && offsetof(OgmrValidationError, toMeasureId) == 20u && offsetof(OgmrValidationError, conceptId) == 24u && offsetof(OgmrValidationError, value) == 32u, "OgmrValidationError baseline");
_Static_assert(sizeof(OgmrCancelResidualInfo) == 40u && offsetof(OgmrCancelResidualInfo, measureId) == 0u && offsetof(OgmrCancelResidualInfo, amount) == 8u && offsetof(OgmrCancelResidualInfo, locus) == 16u && offsetof(OgmrCancelResidualInfo, sourceTag) == 32u, "OgmrCancelResidualInfo baseline");
#endif

/* ========================================================================= */
/* Pure C11 End-to-End Smoke Test + Lean-Generated 89-Symbol ABI Link Check  */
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
    uint32_t      entryIndexOk;
    uint32_t      triggerBadBw;
    uint32_t      triggerHold;
    uint32_t      diagCount;
    OgmrDiagnosticCode lastDiagCode;
    uint64_t      lastDiagSourceTag;
    uint32_t      cancelResidualCount;
    double        cancelResidualTotal;
    OgmrMeasureId cancelResidualMeasure;
    uint32_t      cancelResidualLocus;
    uint32_t      cancelResidualLocusOk;
    uint64_t      cancelResidualSourceTag;
} C11SmokeState;

static void OGMR_CALL c11_open_in(void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
    C11SmokeState* st = (C11SmokeState*)ud;
    uint32_t inVal = 0u;
    st->inOpens++;
    if (info->entryIndex == 0u && info->entryCount == 1u) {
        st->entryIndexOk++;
    }
    if (c11_read_u32_locus(info->inLocus, &inVal) && inVal == C11_TAG_INIT) {
        st->isolationOk++;
    }
    uint32_t tag = C11_TAG_IN_OPEN;
    OgmrBytesView v = { &tag, sizeof(tag) };
    if (ctx != NULL &&
        ogmrChannelOpenContextSetBandwidth(ctx, st->triggerBadBw ? -1.0 : INFINITY) == OGMR_STATUS_OK &&
        ogmrChannelOpenContextSetOutLocus(ctx, v) == OGMR_STATUS_OK) {
        st->ctxOk++;
    }
}

static void OGMR_CALL c11_on_diagnostic(void* ud, const OgmrDiagnostic* diag) {
    C11SmokeState* st = (C11SmokeState*)ud;
    st->diagCount++;
    st->lastDiagCode = diag->code;
    st->lastDiagSourceTag = diag->sourceTag;
}

static void OGMR_CALL c11_cancel_residual(void* ud, const OgmrCancelResidualInfo* info) {
    C11SmokeState* st = (C11SmokeState*)ud;
    uint32_t locVal = 0u;
    st->cancelResidualCount++;
    st->cancelResidualTotal += info->amount;
    st->cancelResidualMeasure = info->measureId;
    st->cancelResidualSourceTag = info->sourceTag;
    if (c11_read_u32_locus(info->locus, &locVal)) {
        st->cancelResidualLocus = locVal;
        st->cancelResidualLocusOk++;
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
            ogmrChannelOpenContextSetBandwidth(ctx, st->triggerHold ? 10.0 : INFINITY) == OGMR_STATUS_OK &&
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
    /* Force linkage and signature verification of all 89 public C11 exports */
    if (ogmr_abi_verify_signatures_and_link() != 89u) return 100;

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
    OgmrValidationError vErr;
    if (ogmrLexiconBuilderGetLastError(lb, &vErr) != OGMR_STATUS_OK ||
        vErr.code != OGMR_VALIDATION_ERROR_NONE) return 62;
    if (ogmrLexiconBuilderGetLastError(NULL, &vErr) != OGMR_STATUS_INVALID_ARGUMENT ||
        ogmrLexiconBuilderGetLastError(lb, NULL) != OGMR_STATUS_INVALID_ARGUMENT) return 63;

    /* Smoke-check LexiconBuilderGetLastError on arbitrage cycle */
    {
        OgmrLexiconBuilder lbErr = NULL;
        if (ogmrLexiconBuilderCreate(ctx, &lbErr) != OGMR_STATUS_OK || !lbErr) return 64;
        OgmrMeasureId eA = 0u, eB = 0u;
        if (ogmrLexiconBuilderAddMeasure(lbErr, (OgmrStringView){ "a", OGMR_STRLEN }, &eA) != OGMR_STATUS_OK ||
            ogmrLexiconBuilderAddMeasure(lbErr, (OgmrStringView){ "b", OGMR_STRLEN }, &eB) != OGMR_STATUS_OK ||
            ogmrLexiconBuilderAddConversion(lbErr, eA, eB, 2.0, 0.0) != OGMR_STATUS_OK ||
            ogmrLexiconBuilderAddConversion(lbErr, eB, eA, 1.0, 0.0) != OGMR_STATUS_OK) return 65;
        OgmrLexicon badLex = NULL;
        if (ogmrLexiconBuilderBuild(lbErr, &badLex) != OGMR_STATUS_VALIDATION_FAILED || badLex != NULL) return 66;
        if (ogmrLexiconBuilderGetLastError(lbErr, &vErr) != OGMR_STATUS_OK ||
            vErr.code != OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE) return 67;
        ogmrLexiconBuilderRelease(lbErr);
    }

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

    /* Unified GraphBuilder: empty check, 0-entry reusable subgraph, mixed direct node + AddInstance + GetInstanceNode + provenance + DumpJson/LoadJson */
    OgmrGraphBuilder gb = NULL;
    if (ogmrGraphBuilderCreate(lex, &gb) != OGMR_STATUS_OK || !gb) return 23;
    /* Smoke-check GraphBuilderGetLastError on empty build + Clear reset */
    {
        OgmrGraph emptyGraph = NULL;
        if (ogmrGraphBuilderBuild(gb, &emptyGraph) != OGMR_STATUS_VALIDATION_FAILED || emptyGraph != NULL) return 68;
        if (ogmrGraphBuilderGetLastError(gb, &vErr) != OGMR_STATUS_OK ||
            vErr.code != OGMR_VALIDATION_ERROR_EMPTY_GRAPH) return 69;
        if (ogmrGraphBuilderClear(gb) != OGMR_STATUS_OK) return 70;
        if (ogmrGraphBuilderGetLastError(gb, &vErr) != OGMR_STATUS_OK ||
            vErr.code != OGMR_VALIDATION_ERROR_NONE) return 71;
    }

    /* Stage scratch node, Clear, then compile a 0-entry reusable subgraph */
    OgmrNodeDesc nIn = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, NULL };
    OgmrNodeId idScratch = OGMR_NODE_ID_NONE;
    if (ogmrGraphBuilderAddNode(gb, &nIn, &idScratch) != OGMR_STATUS_OK || idScratch != 1u) return 24;
    if (ogmrGraphBuilderClear(gb) != OGMR_STATUS_OK) return 25;

    double pVal = 150.0; /* clamped to 100.0 on graph lowering */
    OgmrNodeDesc nOut = { mFire, cZap, 0.0, 0.0, 1u, &pVal };
    OgmrNodeId sinkOutId = OGMR_NODE_ID_NONE;
    if (ogmrGraphBuilderAddNode(gb, &nOut, &sinkOutId) != OGMR_STATUS_OK || sinkOutId != 1u) return 26;

    OgmrGraph sinkGraph = NULL;
    if (ogmrGraphBuilderBuild(gb, &sinkGraph) != OGMR_STATUS_OK || !sinkGraph) return 27;
    if (ogmrGraphGetNodeCount(sinkGraph) != 1u || ogmrGraphGetChannelCount(sinkGraph) != 0u ||
        ogmrGraphGetInstanceCount(sinkGraph) != 0u || ogmrGraphGetEntryCount(sinkGraph) != 0u) return 28;

    OgmrNodeInfo nInfo;
    OgmrChannelInfo chInfo;
    OgmrInstanceInfo instInfo;
    if (ogmrGraphGetNodeAt(sinkGraph, 0u, &nInfo) != OGMR_STATUS_OK ||
        nInfo.id != 1u || nInfo.instanceId != OGMR_INSTANCE_ID_NONE || nInfo.sourceNodeId != OGMR_NODE_ID_NONE ||
        nInfo.measureId != mFire || nInfo.conceptId != cZap || nInfo.paramCount != 1u) return 29;
    if (ogmrGraphGetNodeInfo(sinkGraph, sinkOutId, &nInfo) != OGMR_STATUS_OK || nInfo.conceptId != cZap) return 30;

    /* 0-entry reusable subgraph DumpJson -> LoadJson round-trip */
    C11JsonBuf graphJson;
    memset(&graphJson, 0, sizeof(graphJson));
    if (ogmrGraphDumpJson(sinkGraph, c11_json_sink, &graphJson) != OGMR_STATUS_OK ||
        graphJson.overflow || graphJson.len == 0u) return 31;
    if (ogmrGraphBuilderLoadJson(gb, 0u, NULL, (OgmrStringView){ graphJson.data, graphJson.len }, &jErr) != OGMR_STATUS_OK ||
        jErr.code != OGMR_JSON_ERROR_NONE) return 32;
    OgmrGraph sinkGraphRt = NULL;
    if (ogmrGraphBuilderBuild(gb, &sinkGraphRt) != OGMR_STATUS_OK || !sinkGraphRt) return 33;
    if (ogmrGraphGetNodeCount(sinkGraphRt) != 1u || ogmrGraphGetEntryCount(sinkGraphRt) != 0u) return 34;
    ogmrGraphRelease(sinkGraphRt);

    /* Clear and build composed executable graph: direct local IN node + AddInstance(sinkGraph) */
    if (ogmrGraphBuilderClear(gb) != OGMR_STATUS_OK) return 35;
    OgmrNodeId idIn = OGMR_NODE_ID_NONE;
    if (ogmrGraphBuilderAddNode(gb, &nIn, &idIn) != OGMR_STATUS_OK || idIn != 1u) return 36;
    OgmrInstanceId inst = OGMR_INSTANCE_ID_NONE;
    if (ogmrGraphBuilderAddInstance(gb, sinkGraph, &inst) != OGMR_STATUS_OK || inst != 1u) return 37;
    OgmrNodeId mappedOutId = OGMR_NODE_ID_NONE;
    if (ogmrGraphBuilderGetInstanceNode(gb, inst, sinkOutId, &mappedOutId) != OGMR_STATUS_OK || mappedOutId != 2u) return 38;
    /* Authoring internal channel bandwidth 0.0 lowers to +INFINITY */
    OgmrChannelDesc chDesc = { idIn, mappedOutId, OGMR_EXIT_KIND_NONE, 1.0, 0.0 };
    if (ogmrGraphBuilderAddChannel(gb, &chDesc) != OGMR_STATUS_OK) return 39;

    OgmrGraph graph = NULL;
    if (ogmrGraphBuilderBuild(gb, &graph) != OGMR_STATUS_OK || !graph) return 40;
    if (ogmrGraphBuilderGetLastError(gb, &vErr) != OGMR_STATUS_OK ||
        vErr.code != OGMR_VALIDATION_ERROR_NONE) return 72;

    /* Bidirectional provenance and read-only queries on composed OgmrGraph */
    if (ogmrGraphGetNodeCount(graph) != 2u || ogmrGraphGetChannelCount(graph) != 1u ||
        ogmrGraphGetInstanceCount(graph) != 1u || ogmrGraphGetEntryCount(graph) != 1u) return 41;
    if (ogmrGraphGetNodeAt(graph, 0u, &nInfo) != OGMR_STATUS_OK ||
        nInfo.id != 1u || nInfo.instanceId != OGMR_INSTANCE_ID_NONE || nInfo.sourceNodeId != OGMR_NODE_ID_NONE ||
        nInfo.measureId != mMana) return 42;
    if (ogmrGraphGetNodeInfo(graph, mappedOutId, &nInfo) != OGMR_STATUS_OK ||
        nInfo.id != 2u || nInfo.instanceId != inst || nInfo.sourceNodeId != sinkOutId ||
        nInfo.conceptId != cZap || nInfo.paramCount != 1u) return 43;
    if (ogmrGraphGetChannelAt(graph, 0u, &chInfo) != OGMR_STATUS_OK ||
        chInfo.fromNodeId != 1u || chInfo.toNodeId != 2u || chInfo.instanceId != OGMR_INSTANCE_ID_NONE ||
        !isinf(chInfo.bandwidth) || !(chInfo.bandwidth > 0.0)) return 73;
    if (ogmrGraphGetInstanceAt(graph, 0u, &instInfo) != OGMR_STATUS_OK ||
        instInfo.id != 1u || instInfo.firstNodeId != 2u || instInfo.nodeCount != 1u ||
        instInfo.graph != sinkGraph) return 74;
    if (ogmrGraphGetInstanceInfo(graph, inst, &instInfo) != OGMR_STATUS_OK ||
        instInfo.graph != sinkGraph) return 84;
    OgmrGraphEntryInfo entryInfo;
    if (ogmrGraphGetEntryAt(graph, 0u, &entryInfo) != OGMR_STATUS_OK ||
        entryInfo.measureId != mMana || !isinf(entryInfo.topologyBandwidth) || !(entryInfo.topologyBandwidth > 0.0)) return 44;

    /* Executable graph DumpJson -> LoadJson round-trip (Choice 2A flat JSON) */
    memset(&graphJson, 0, sizeof(graphJson));
    if (ogmrGraphDumpJson(graph, c11_json_sink, &graphJson) != OGMR_STATUS_OK ||
        graphJson.overflow || graphJson.len == 0u) return 85;
    if (ogmrGraphBuilderLoadJson(gb, 0u, NULL, (OgmrStringView){ graphJson.data, graphJson.len }, &jErr) != OGMR_STATUS_OK ||
        jErr.code != OGMR_JSON_ERROR_NONE) return 86;
    OgmrGraph graphRt = NULL;
    if (ogmrGraphBuilderBuild(gb, &graphRt) != OGMR_STATUS_OK || !graphRt) return 87;
    if (ogmrGraphGetNodeCount(graphRt) != 2u || ogmrGraphGetChannelCount(graphRt) != 1u ||
        ogmrGraphGetEntryCount(graphRt) != 1u) return 88;
    ogmrGraphRelease(graphRt);
    ogmrGraphBuilderRelease(gb);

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
        ogmrAdapterBuilderSetOutChannelClose(ab, c11_close_out) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetDiagnostic(ab, c11_on_diagnostic) != OGMR_STATUS_OK ||
        ogmrAdapterBuilderSetCancelResidual(ab, c11_cancel_residual) != OGMR_STATUS_OK) return 50;
    if (ogmrAdapterBuilderBuild(ab, &adp) != OGMR_STATUS_OK || !adp) return 51;
    ogmrAdapterBuilderRelease(ab);

    /* 0-entry reusable graph rejected by ogmrExecutionCreate with VALIDATION_FAILED */
    {
        OgmrExecution zeroExec = (OgmrExecution)(uintptr_t)0x1;
        if (ogmrExecutionCreate(sinkGraph, adp, NULL, &zeroExec) != OGMR_STATUS_VALIDATION_FAILED ||
            zeroExec != NULL) return 89;
    }

    /* Exercise AddRef on remaining shared handles, then release upstream assets BEFORE Execution */
    ogmrLexiconAddRef(lex);
    ogmrLexiconRelease(lex);
    ogmrGraphAddRef(sinkGraph);
    ogmrGraphRelease(sinkGraph);
    ogmrGraphAddRef(graph);
    ogmrGraphRelease(graph);
    ogmrAdapterAddRef(adp);
    ogmrAdapterRelease(adp);

    ogmrGraphRelease(sinkGraph);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);

    C11SmokeState st;
    memset(&st, 0, sizeof(st));
    st.actConcept = cZap;

    uint32_t initPayload = C11_TAG_INIT;
    OgmrExecutionDesc edesc = { { &initPayload, sizeof(initPayload) }, 999u, OGMR_STEP_MODE_FIXED };
    OgmrExecution exec = NULL;
    if (ogmrExecutionCreate(graph, adp, &edesc, &exec) != OGMR_STATUS_OK || !exec) return 52;

    /* Secondary Execution to smoke-check OgmrDiagnostic.sourceTag on BANDWIDTH_CLAMPED */
    {
        C11SmokeState diagSt;
        memset(&diagSt, 0, sizeof(diagSt));
        diagSt.actConcept = cZap;
        diagSt.triggerBadBw = 1u;
        OgmrExecutionDesc diagDesc = { { &initPayload, sizeof(initPayload) }, 0x123456789ABCDEF0ull, OGMR_STEP_MODE_FIXED };
        OgmrExecution diagExec = NULL;
        if (ogmrExecutionCreate(graph, adp, &diagDesc, &diagExec) != OGMR_STATUS_OK || !diagExec) return 75;
        if (ogmrExecutionStep(diagExec, 1.0, &diagSt) != OGMR_STATUS_OK) return 76;
        if (diagSt.diagCount < 1u || diagSt.lastDiagSourceTag != 0x123456789ABCDEF0ull ||
            diagSt.entryIndexOk != 1u) return 77;
        ogmrExecutionRelease(diagExec);
    }

    /* Tertiary Execution to smoke-check OgmrCancelResidualInfo and OgmrCancelResidualFn in pure C11 */
    {
        C11SmokeState cancelSt;
        memset(&cancelSt, 0, sizeof(cancelSt));
        cancelSt.actConcept = cZap;
        cancelSt.triggerHold = 1u;
        OgmrExecutionDesc cancelDesc = { { &initPayload, sizeof(initPayload) }, 0xFEDCBA9876543210ull, OGMR_STEP_MODE_FIXED };
        OgmrExecution cancelExec = NULL;
        if (ogmrExecutionCreate(graph, adp, &cancelDesc, &cancelExec) != OGMR_STATUS_OK || !cancelExec) return 78;
        if (ogmrExecutionStep(cancelExec, 1.0, &cancelSt) != OGMR_STATUS_OK) return 79;
        if (ogmrExecutionGetState(cancelExec) != OGMR_EXECUTION_STATE_ACTIVE) return 80;
        if (ogmrExecutionCancel(cancelExec, &cancelSt) != OGMR_STATUS_OK) return 81;
        if (ogmrExecutionGetState(cancelExec) != OGMR_EXECUTION_STATE_CANCELLED) return 82;
        if (cancelSt.cancelResidualCount != 1u ||
            fabs(cancelSt.cancelResidualTotal - 30.0) > 1e-12 ||
            cancelSt.cancelResidualMeasure != mFire ||
            cancelSt.cancelResidualLocusOk != 1u ||
            cancelSt.cancelResidualLocus != C11_TAG_OUT_STEP ||
            cancelSt.cancelResidualSourceTag != 0xFEDCBA9876543210ull) return 83;
        ogmrExecutionRelease(cancelExec);
    }

    /* Release Graph and Adapter BEFORE stepping Execution (order-independent lifetime) */
    ogmrGraphRelease(graph);
    ogmrAdapterRelease(adp);

    if (ogmrExecutionGetState(exec) != OGMR_EXECUTION_STATE_ACTIVE) return 53;
    if (ogmrExecutionStep(exec, 1.0, &st) != OGMR_STATUS_OK) return 54;
    if (ogmrExecutionGetState(exec) != OGMR_EXECUTION_STATE_FINISHED) return 55;
    if (fabs(st.absorbed - 40.0) > 1e-12 || fabs(st.unhandled - 5.0) > 1e-12 || fabs(st.seenParam - 100.0) > 1e-12) return 56;
    if (st.inOpens != 1u || st.inCloses != 1u || st.outOpens != 1u || st.outCloses != 1u) return 57;
    if (st.outNonePulseSteps != 0u || st.outNoneStreamSteps != 1u || st.flowKindOk != 1u || st.entryIndexOk != 1u) return 58;
    if (st.ctxOk != 3u || st.isolationOk != 6u || st.diagCount != 0u) return 59;

    /* Terminal Execution rejects further Step/Cancel with INVALID_STATE */
    if (ogmrExecutionStep(exec, 1.0, &st) != OGMR_STATUS_INVALID_STATE) return 60;
    if (ogmrExecutionCancel(exec, &st) != OGMR_STATUS_INVALID_STATE) return 61;

    ogmrExecutionRelease(exec);

    /* NULL-safe AddRef (all 4) & Release (all 8) */
    ogmrContextAddRef(NULL);
    ogmrLexiconAddRef(NULL);
    ogmrGraphAddRef(NULL);
    ogmrAdapterAddRef(NULL);
    ogmrContextRelease(NULL);
    ogmrLexiconBuilderRelease(NULL);
    ogmrLexiconRelease(NULL);
    ogmrGraphBuilderRelease(NULL);
    ogmrGraphRelease(NULL);
    ogmrAdapterBuilderRelease(NULL);
    ogmrAdapterRelease(NULL);
    ogmrExecutionRelease(NULL);
    return 0;
}
