/* AUTO-GENERATED FROM LEAN 4 (formal/OGMR/Bindings/AbiSpec.lean via ogmr_spec_gen) -- DO NOT EDIT MANUALLY */
#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>
#include "ogmr/ogmr.h"

#if defined(_WIN32) || defined(__CYGWIN__)
#  define OGMR_EXPECTED_CALL __cdecl
#else
#  define OGMR_EXPECTED_CALL
#endif

_Static_assert(OGMR_VERSION_MAJOR == 0u, "OGMR_VERSION_MAJOR mismatch");
_Static_assert(OGMR_VERSION_MINOR == 9u, "OGMR_VERSION_MINOR mismatch");
_Static_assert(((OGMR_VERSION_PATCH) == 0 || (OGMR_VERSION_PATCH) > 0) && ((uint64_t)(OGMR_VERSION_PATCH) <= 0xFFFu), "OGMR_VERSION_PATCH must lie in [0, 4095]");
_Static_assert(OGMR_MAKE_VERSION(0u, 9u, 0u) == ((0u << 22) | (9u << 12) | 0u), "OGMR_MAKE_VERSION baseline packing mismatch");
_Static_assert(OGMR_MAKE_VERSION(1u, 2u, 3u) == ((1u << 22) | (2u << 12) | 3u), "OGMR_MAKE_VERSION asymmetric packing mismatch");
_Static_assert(OGMR_MAKE_VERSION(0x3FFu, 0x3FFu, 0xFFFu) == 0xFFFFFFFFu, "OGMR_MAKE_VERSION full-range packing mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 0)) == (1u << 0), "OGMR_MAKE_VERSION patch bit 0 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 1)) == (1u << 1), "OGMR_MAKE_VERSION patch bit 1 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 2)) == (1u << 2), "OGMR_MAKE_VERSION patch bit 2 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 3)) == (1u << 3), "OGMR_MAKE_VERSION patch bit 3 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 4)) == (1u << 4), "OGMR_MAKE_VERSION patch bit 4 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 5)) == (1u << 5), "OGMR_MAKE_VERSION patch bit 5 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 6)) == (1u << 6), "OGMR_MAKE_VERSION patch bit 6 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 7)) == (1u << 7), "OGMR_MAKE_VERSION patch bit 7 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 8)) == (1u << 8), "OGMR_MAKE_VERSION patch bit 8 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 9)) == (1u << 9), "OGMR_MAKE_VERSION patch bit 9 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 10)) == (1u << 10), "OGMR_MAKE_VERSION patch bit 10 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, (1u << 11)) == (1u << 11), "OGMR_MAKE_VERSION patch bit 11 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 0), 0u) == (1u << 12), "OGMR_MAKE_VERSION minor bit 0 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 1), 0u) == (1u << 13), "OGMR_MAKE_VERSION minor bit 1 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 2), 0u) == (1u << 14), "OGMR_MAKE_VERSION minor bit 2 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 3), 0u) == (1u << 15), "OGMR_MAKE_VERSION minor bit 3 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 4), 0u) == (1u << 16), "OGMR_MAKE_VERSION minor bit 4 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 5), 0u) == (1u << 17), "OGMR_MAKE_VERSION minor bit 5 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 6), 0u) == (1u << 18), "OGMR_MAKE_VERSION minor bit 6 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 7), 0u) == (1u << 19), "OGMR_MAKE_VERSION minor bit 7 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 8), 0u) == (1u << 20), "OGMR_MAKE_VERSION minor bit 8 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, (1u << 9), 0u) == (1u << 21), "OGMR_MAKE_VERSION minor bit 9 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 0), 0u, 0u) == (1u << 22), "OGMR_MAKE_VERSION major bit 0 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 1), 0u, 0u) == (1u << 23), "OGMR_MAKE_VERSION major bit 1 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 2), 0u, 0u) == (1u << 24), "OGMR_MAKE_VERSION major bit 2 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 3), 0u, 0u) == (1u << 25), "OGMR_MAKE_VERSION major bit 3 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 4), 0u, 0u) == (1u << 26), "OGMR_MAKE_VERSION major bit 4 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 5), 0u, 0u) == (1u << 27), "OGMR_MAKE_VERSION major bit 5 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 6), 0u, 0u) == (1u << 28), "OGMR_MAKE_VERSION major bit 6 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 7), 0u, 0u) == (1u << 29), "OGMR_MAKE_VERSION major bit 7 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 8), 0u, 0u) == (1u << 30), "OGMR_MAKE_VERSION major bit 8 mismatch");
_Static_assert(OGMR_MAKE_VERSION((1u << 9), 0u, 0u) == (1u << 31), "OGMR_MAKE_VERSION major bit 9 mismatch");
_Static_assert(OGMR_MAKE_VERSION(0x400u, 0u, 0u) == 0u, "OGMR_MAKE_VERSION major overflow mask mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0x400u, 0u) == 0u, "OGMR_MAKE_VERSION minor overflow mask mismatch");
_Static_assert(OGMR_MAKE_VERSION(0u, 0u, 0x1000u) == 0u, "OGMR_MAKE_VERSION patch overflow mask mismatch");
_Static_assert(OGMR_VERSION == (((uint32_t)(OGMR_VERSION_MAJOR) << 22) | ((uint32_t)(OGMR_VERSION_MINOR) << 12) | (uint32_t)(OGMR_VERSION_PATCH)), "OGMR_VERSION packing mismatch");
_Static_assert(sizeof(OgmrBool) == 4, "OgmrBool must be 4 bytes");
_Static_assert(OGMR_FALSE == 0u, "OGMR_FALSE must be 0");
_Static_assert(OGMR_TRUE == 1u, "OGMR_TRUE must be 1");
_Static_assert(OGMR_STRLEN == SIZE_MAX, "OGMR_STRLEN must equal SIZE_MAX");
_Static_assert(OGMR_MEASURE_ID_NONE == 0u, "OGMR_MEASURE_ID_NONE must be 0");
_Static_assert(OGMR_CONCEPT_ID_NONE == 0u, "OGMR_CONCEPT_ID_NONE must be 0");
_Static_assert(OGMR_NODE_ID_NONE == 0u, "OGMR_NODE_ID_NONE must be 0");
_Static_assert(OGMR_INSTANCE_ID_NONE == 0u, "OGMR_INSTANCE_ID_NONE must be 0");

/* All 12 opaque pointer handles */
_Static_assert(sizeof(OgmrContext) == sizeof(void*), "OgmrContext must be an opaque pointer handle");
_Static_assert(sizeof(OgmrLexicon) == sizeof(void*), "OgmrLexicon must be an opaque pointer handle");
_Static_assert(sizeof(OgmrPattern) == sizeof(void*), "OgmrPattern must be an opaque pointer handle");
_Static_assert(sizeof(OgmrGraph) == sizeof(void*), "OgmrGraph must be an opaque pointer handle");
_Static_assert(sizeof(OgmrLexiconBuilder) == sizeof(void*), "OgmrLexiconBuilder must be an opaque pointer handle");
_Static_assert(sizeof(OgmrPatternBuilder) == sizeof(void*), "OgmrPatternBuilder must be an opaque pointer handle");
_Static_assert(sizeof(OgmrCompositionBuilder) == sizeof(void*), "OgmrCompositionBuilder must be an opaque pointer handle");
_Static_assert(sizeof(OgmrRun) == sizeof(void*), "OgmrRun must be an opaque pointer handle");
_Static_assert(sizeof(OgmrChannel) == sizeof(void*), "OgmrChannel must be an opaque pointer handle");
_Static_assert(sizeof(OgmrOpenContext) == sizeof(void*), "OgmrOpenContext must be an opaque pointer handle");
_Static_assert(sizeof(OgmrStepContext) == sizeof(void*), "OgmrStepContext must be an opaque pointer handle");
_Static_assert(sizeof(OgmrLocusSink) == sizeof(void*), "OgmrLocusSink must be an opaque pointer handle");

/* All 4 32-bit value IDs */
_Static_assert(sizeof(OgmrMeasureId) == 4, "OgmrMeasureId must be 4 bytes");
_Static_assert(sizeof(OgmrConceptId) == 4, "OgmrConceptId must be 4 bytes");
_Static_assert(sizeof(OgmrNodeId) == 4, "OgmrNodeId must be 4 bytes");
_Static_assert(sizeof(OgmrInstanceId) == 4, "OgmrInstanceId must be 4 bytes");

_Static_assert(sizeof(OgmrStatus) == 4, "OgmrStatus must be 4 bytes");
_Static_assert((uint32_t)OGMR_STATUS_OK == 0u, "OGMR_STATUS_OK value mismatch");
_Static_assert((uint32_t)OGMR_STATUS_INVALID_ARGUMENT == 1u, "OGMR_STATUS_INVALID_ARGUMENT value mismatch");
_Static_assert((uint32_t)OGMR_STATUS_INVALID_STATE == 2u, "OGMR_STATUS_INVALID_STATE value mismatch");
_Static_assert((uint32_t)OGMR_STATUS_VALIDATION_FAILED == 3u, "OGMR_STATUS_VALIDATION_FAILED value mismatch");
_Static_assert((uint32_t)OGMR_STATUS_ALREADY_EXISTS == 4u, "OGMR_STATUS_ALREADY_EXISTS value mismatch");
_Static_assert((uint32_t)OGMR_STATUS_REENTRANT_CALL == 5u, "OGMR_STATUS_REENTRANT_CALL value mismatch");
_Static_assert((uint32_t)OGMR_STATUS_NOT_FOUND == 6u, "OGMR_STATUS_NOT_FOUND value mismatch");
_Static_assert((uint32_t)OGMR_STATUS_OUT_OF_MEMORY == 7u, "OGMR_STATUS_OUT_OF_MEMORY value mismatch");
_Static_assert((uint32_t)OGMR_STATUS_FORCE32 == 2147483647u, "OGMR_STATUS_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrExitKind) == 4, "OgmrExitKind must be 4 bytes");
_Static_assert((uint32_t)OGMR_EXIT_KIND_NONE == 0u, "OGMR_EXIT_KIND_NONE value mismatch");
_Static_assert((uint32_t)OGMR_EXIT_KIND_FLOW == 1u, "OGMR_EXIT_KIND_FLOW value mismatch");
_Static_assert((uint32_t)OGMR_EXIT_KIND_MATCH == 2u, "OGMR_EXIT_KIND_MATCH value mismatch");
_Static_assert((uint32_t)OGMR_EXIT_KIND_REST == 3u, "OGMR_EXIT_KIND_REST value mismatch");
_Static_assert((uint32_t)OGMR_EXIT_KIND_FORCE32 == 2147483647u, "OGMR_EXIT_KIND_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrStepMode) == 4, "OgmrStepMode must be 4 bytes");
_Static_assert((uint32_t)OGMR_STEP_MODE_FIXED == 0u, "OGMR_STEP_MODE_FIXED value mismatch");
_Static_assert((uint32_t)OGMR_STEP_MODE_EXACT_SUBSTEP == 1u, "OGMR_STEP_MODE_EXACT_SUBSTEP value mismatch");
_Static_assert((uint32_t)OGMR_STEP_MODE_FORCE32 == 2147483647u, "OGMR_STEP_MODE_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrRunState) == 4, "OgmrRunState must be 4 bytes");
_Static_assert((uint32_t)OGMR_RUN_STATE_FINISHED == 0u, "OGMR_RUN_STATE_FINISHED value mismatch");
_Static_assert((uint32_t)OGMR_RUN_STATE_ACTIVE == 1u, "OGMR_RUN_STATE_ACTIVE value mismatch");
_Static_assert((uint32_t)OGMR_RUN_STATE_CANCELLED == 2u, "OGMR_RUN_STATE_CANCELLED value mismatch");
_Static_assert((uint32_t)OGMR_RUN_STATE_FORCE32 == 2147483647u, "OGMR_RUN_STATE_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrChannelDirection) == 4, "OgmrChannelDirection must be 4 bytes");
_Static_assert((uint32_t)OGMR_CHANNEL_DIRECTION_IN == 0u, "OGMR_CHANNEL_DIRECTION_IN value mismatch");
_Static_assert((uint32_t)OGMR_CHANNEL_DIRECTION_OUT == 1u, "OGMR_CHANNEL_DIRECTION_OUT value mismatch");
_Static_assert((uint32_t)OGMR_CHANNEL_DIRECTION_FORCE32 == 2147483647u, "OGMR_CHANNEL_DIRECTION_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrCloseReason) == 4, "OgmrCloseReason must be 4 bytes");
_Static_assert((uint32_t)OGMR_CLOSE_REASON_DEPLETED == 0u, "OGMR_CLOSE_REASON_DEPLETED value mismatch");
_Static_assert((uint32_t)OGMR_CLOSE_REASON_BY_WORLD == 1u, "OGMR_CLOSE_REASON_BY_WORLD value mismatch");
_Static_assert((uint32_t)OGMR_CLOSE_REASON_CANCELLED == 2u, "OGMR_CLOSE_REASON_CANCELLED value mismatch");
_Static_assert((uint32_t)OGMR_CLOSE_REASON_FORCE32 == 2147483647u, "OGMR_CLOSE_REASON_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrDiagnosticCode) == 4, "OgmrDiagnosticCode must be 4 bytes");
_Static_assert((uint32_t)OGMR_DIAGNOSTIC_CODE_NONE == 0u, "OGMR_DIAGNOSTIC_CODE_NONE value mismatch");
_Static_assert((uint32_t)OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED == 1u, "OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED value mismatch");
_Static_assert((uint32_t)OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED == 2u, "OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED value mismatch");
_Static_assert((uint32_t)OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED == 3u, "OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED value mismatch");
_Static_assert((uint32_t)OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED == 4u, "OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED value mismatch");
_Static_assert((uint32_t)OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT == 5u, "OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT value mismatch");
_Static_assert((uint32_t)OGMR_DIAGNOSTIC_CODE_FORCE32 == 2147483647u, "OGMR_DIAGNOSTIC_CODE_FORCE32 value mismatch");

/* 64-bit LP64/LLP64 struct layout checks (documented verified ABI is 64-bit; typedef/field-type checks remain unconditional on all targets) */
#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrBytesView) == 16, "sizeof(OgmrBytesView) != 16");
_Static_assert(alignof(OgmrBytesView) == 8, "alignof(OgmrBytesView) != 8");
_Static_assert(offsetof(OgmrBytesView, data) == 0, "offsetof(OgmrBytesView, data) != 0");
_Static_assert(offsetof(OgmrBytesView, size) == 8, "offsetof(OgmrBytesView, size) != 8");
#endif
typedef const void* CheckFieldType_OgmrBytesView_data;
typedef size_t CheckFieldType_OgmrBytesView_size;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrStringView) == 16, "sizeof(OgmrStringView) != 16");
_Static_assert(alignof(OgmrStringView) == 8, "alignof(OgmrStringView) != 8");
_Static_assert(offsetof(OgmrStringView, data) == 0, "offsetof(OgmrStringView, data) != 0");
_Static_assert(offsetof(OgmrStringView, length) == 8, "offsetof(OgmrStringView, length) != 8");
#endif
typedef const char* CheckFieldType_OgmrStringView_data;
typedef size_t CheckFieldType_OgmrStringView_length;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrRange) == 16, "sizeof(OgmrRange) != 16");
_Static_assert(alignof(OgmrRange) == 8, "alignof(OgmrRange) != 8");
_Static_assert(offsetof(OgmrRange, min) == 0, "offsetof(OgmrRange, min) != 0");
_Static_assert(offsetof(OgmrRange, max) == 8, "offsetof(OgmrRange, max) != 8");
#endif
typedef double CheckFieldType_OgmrRange_min;
typedef double CheckFieldType_OgmrRange_max;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrAllocator) == 32, "sizeof(OgmrAllocator) != 32");
_Static_assert(alignof(OgmrAllocator) == 8, "alignof(OgmrAllocator) != 8");
_Static_assert(offsetof(OgmrAllocator, userdata) == 0, "offsetof(OgmrAllocator, userdata) != 0");
_Static_assert(offsetof(OgmrAllocator, allocate) == 8, "offsetof(OgmrAllocator, allocate) != 8");
_Static_assert(offsetof(OgmrAllocator, reallocate) == 16, "offsetof(OgmrAllocator, reallocate) != 16");
_Static_assert(offsetof(OgmrAllocator, deallocate) == 24, "offsetof(OgmrAllocator, deallocate) != 24");
#endif
typedef void* CheckFieldType_OgmrAllocator_userdata;
typedef OgmrAllocateFn CheckFieldType_OgmrAllocator_allocate;
typedef OgmrReallocateFn CheckFieldType_OgmrAllocator_reallocate;
typedef OgmrDeallocateFn CheckFieldType_OgmrAllocator_deallocate;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrContextDesc) == 24, "sizeof(OgmrContextDesc) != 24");
_Static_assert(alignof(OgmrContextDesc) == 8, "alignof(OgmrContextDesc) != 8");
_Static_assert(offsetof(OgmrContextDesc, allocator) == 0, "offsetof(OgmrContextDesc, allocator) != 0");
_Static_assert(offsetof(OgmrContextDesc, maxActivationsPerStep) == 8, "offsetof(OgmrContextDesc, maxActivationsPerStep) != 8");
_Static_assert(offsetof(OgmrContextDesc, quantumEpsilon) == 16, "offsetof(OgmrContextDesc, quantumEpsilon) != 16");
#endif
typedef const OgmrAllocator* CheckFieldType_OgmrContextDesc_allocator;
typedef uint32_t CheckFieldType_OgmrContextDesc_maxActivationsPerStep;
typedef double CheckFieldType_OgmrContextDesc_quantumEpsilon;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrConceptDesc) == 32, "sizeof(OgmrConceptDesc) != 32");
_Static_assert(alignof(OgmrConceptDesc) == 8, "alignof(OgmrConceptDesc) != 8");
_Static_assert(offsetof(OgmrConceptDesc, name) == 0, "offsetof(OgmrConceptDesc, name) != 0");
_Static_assert(offsetof(OgmrConceptDesc, measureId) == 16, "offsetof(OgmrConceptDesc, measureId) != 16");
_Static_assert(offsetof(OgmrConceptDesc, paramRangeCount) == 20, "offsetof(OgmrConceptDesc, paramRangeCount) != 20");
_Static_assert(offsetof(OgmrConceptDesc, paramRanges) == 24, "offsetof(OgmrConceptDesc, paramRanges) != 24");
#endif
typedef OgmrStringView CheckFieldType_OgmrConceptDesc_name;
typedef OgmrMeasureId CheckFieldType_OgmrConceptDesc_measureId;
typedef uint32_t CheckFieldType_OgmrConceptDesc_paramRangeCount;
typedef const OgmrRange* CheckFieldType_OgmrConceptDesc_paramRanges;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrNodeDesc) == 40, "sizeof(OgmrNodeDesc) != 40");
_Static_assert(alignof(OgmrNodeDesc) == 8, "alignof(OgmrNodeDesc) != 8");
_Static_assert(offsetof(OgmrNodeDesc, measureId) == 0, "offsetof(OgmrNodeDesc, measureId) != 0");
_Static_assert(offsetof(OgmrNodeDesc, conceptId) == 4, "offsetof(OgmrNodeDesc, conceptId) != 4");
_Static_assert(offsetof(OgmrNodeDesc, threshold) == 8, "offsetof(OgmrNodeDesc, threshold) != 8");
_Static_assert(offsetof(OgmrNodeDesc, leak) == 16, "offsetof(OgmrNodeDesc, leak) != 16");
_Static_assert(offsetof(OgmrNodeDesc, paramCount) == 24, "offsetof(OgmrNodeDesc, paramCount) != 24");
_Static_assert(offsetof(OgmrNodeDesc, params) == 32, "offsetof(OgmrNodeDesc, params) != 32");
#endif
typedef OgmrMeasureId CheckFieldType_OgmrNodeDesc_measureId;
typedef OgmrConceptId CheckFieldType_OgmrNodeDesc_conceptId;
typedef double CheckFieldType_OgmrNodeDesc_threshold;
typedef double CheckFieldType_OgmrNodeDesc_leak;
typedef uint32_t CheckFieldType_OgmrNodeDesc_paramCount;
typedef const double* CheckFieldType_OgmrNodeDesc_params;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrChannelDesc) == 32, "sizeof(OgmrChannelDesc) != 32");
_Static_assert(alignof(OgmrChannelDesc) == 8, "alignof(OgmrChannelDesc) != 8");
_Static_assert(offsetof(OgmrChannelDesc, fromNodeId) == 0, "offsetof(OgmrChannelDesc, fromNodeId) != 0");
_Static_assert(offsetof(OgmrChannelDesc, toNodeId) == 4, "offsetof(OgmrChannelDesc, toNodeId) != 4");
_Static_assert(offsetof(OgmrChannelDesc, exitKind) == 8, "offsetof(OgmrChannelDesc, exitKind) != 8");
_Static_assert(offsetof(OgmrChannelDesc, weight) == 16, "offsetof(OgmrChannelDesc, weight) != 16");
_Static_assert(offsetof(OgmrChannelDesc, bandwidth) == 24, "offsetof(OgmrChannelDesc, bandwidth) != 24");
#endif
typedef OgmrNodeId CheckFieldType_OgmrChannelDesc_fromNodeId;
typedef OgmrNodeId CheckFieldType_OgmrChannelDesc_toNodeId;
typedef OgmrExitKind CheckFieldType_OgmrChannelDesc_exitKind;
typedef double CheckFieldType_OgmrChannelDesc_weight;
typedef double CheckFieldType_OgmrChannelDesc_bandwidth;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrWireDesc) == 40, "sizeof(OgmrWireDesc) != 40");
_Static_assert(alignof(OgmrWireDesc) == 8, "alignof(OgmrWireDesc) != 8");
_Static_assert(offsetof(OgmrWireDesc, fromInstanceId) == 0, "offsetof(OgmrWireDesc, fromInstanceId) != 0");
_Static_assert(offsetof(OgmrWireDesc, fromNodeId) == 4, "offsetof(OgmrWireDesc, fromNodeId) != 4");
_Static_assert(offsetof(OgmrWireDesc, exitKind) == 8, "offsetof(OgmrWireDesc, exitKind) != 8");
_Static_assert(offsetof(OgmrWireDesc, toInstanceId) == 12, "offsetof(OgmrWireDesc, toInstanceId) != 12");
_Static_assert(offsetof(OgmrWireDesc, toNodeId) == 16, "offsetof(OgmrWireDesc, toNodeId) != 16");
_Static_assert(offsetof(OgmrWireDesc, weight) == 24, "offsetof(OgmrWireDesc, weight) != 24");
_Static_assert(offsetof(OgmrWireDesc, bandwidth) == 32, "offsetof(OgmrWireDesc, bandwidth) != 32");
#endif
typedef OgmrInstanceId CheckFieldType_OgmrWireDesc_fromInstanceId;
typedef OgmrNodeId CheckFieldType_OgmrWireDesc_fromNodeId;
typedef OgmrExitKind CheckFieldType_OgmrWireDesc_exitKind;
typedef OgmrInstanceId CheckFieldType_OgmrWireDesc_toInstanceId;
typedef OgmrNodeId CheckFieldType_OgmrWireDesc_toNodeId;
typedef double CheckFieldType_OgmrWireDesc_weight;
typedef double CheckFieldType_OgmrWireDesc_bandwidth;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrRunDesc) == 32, "sizeof(OgmrRunDesc) != 32");
_Static_assert(alignof(OgmrRunDesc) == 8, "alignof(OgmrRunDesc) != 8");
_Static_assert(offsetof(OgmrRunDesc, initialLocus) == 0, "offsetof(OgmrRunDesc, initialLocus) != 0");
_Static_assert(offsetof(OgmrRunDesc, sourceTag) == 16, "offsetof(OgmrRunDesc, sourceTag) != 16");
_Static_assert(offsetof(OgmrRunDesc, stepMode) == 24, "offsetof(OgmrRunDesc, stepMode) != 24");
#endif
typedef OgmrBytesView CheckFieldType_OgmrRunDesc_initialLocus;
typedef uint64_t CheckFieldType_OgmrRunDesc_sourceTag;
typedef OgmrStepMode CheckFieldType_OgmrRunDesc_stepMode;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrChannelOpen) == 64, "sizeof(OgmrChannelOpen) != 64");
_Static_assert(alignof(OgmrChannelOpen) == 8, "alignof(OgmrChannelOpen) != 8");
_Static_assert(offsetof(OgmrChannelOpen, channel) == 0, "offsetof(OgmrChannelOpen, channel) != 0");
_Static_assert(offsetof(OgmrChannelOpen, direction) == 8, "offsetof(OgmrChannelOpen, direction) != 8");
_Static_assert(offsetof(OgmrChannelOpen, measureId) == 12, "offsetof(OgmrChannelOpen, measureId) != 12");
_Static_assert(offsetof(OgmrChannelOpen, conceptId) == 16, "offsetof(OgmrChannelOpen, conceptId) != 16");
_Static_assert(offsetof(OgmrChannelOpen, paramCount) == 20, "offsetof(OgmrChannelOpen, paramCount) != 20");
_Static_assert(offsetof(OgmrChannelOpen, params) == 24, "offsetof(OgmrChannelOpen, params) != 24");
_Static_assert(offsetof(OgmrChannelOpen, topologyBandwidth) == 32, "offsetof(OgmrChannelOpen, topologyBandwidth) != 32");
_Static_assert(offsetof(OgmrChannelOpen, locus) == 40, "offsetof(OgmrChannelOpen, locus) != 40");
_Static_assert(offsetof(OgmrChannelOpen, sourceTag) == 56, "offsetof(OgmrChannelOpen, sourceTag) != 56");
#endif
typedef OgmrChannel CheckFieldType_OgmrChannelOpen_channel;
typedef OgmrChannelDirection CheckFieldType_OgmrChannelOpen_direction;
typedef OgmrMeasureId CheckFieldType_OgmrChannelOpen_measureId;
typedef OgmrConceptId CheckFieldType_OgmrChannelOpen_conceptId;
typedef uint32_t CheckFieldType_OgmrChannelOpen_paramCount;
typedef const double* CheckFieldType_OgmrChannelOpen_params;
typedef double CheckFieldType_OgmrChannelOpen_topologyBandwidth;
typedef OgmrBytesView CheckFieldType_OgmrChannelOpen_locus;
typedef uint64_t CheckFieldType_OgmrChannelOpen_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrChannelStep) == 72, "sizeof(OgmrChannelStep) != 72");
_Static_assert(alignof(OgmrChannelStep) == 8, "alignof(OgmrChannelStep) != 8");
_Static_assert(offsetof(OgmrChannelStep, channel) == 0, "offsetof(OgmrChannelStep, channel) != 0");
_Static_assert(offsetof(OgmrChannelStep, direction) == 8, "offsetof(OgmrChannelStep, direction) != 8");
_Static_assert(offsetof(OgmrChannelStep, measureId) == 12, "offsetof(OgmrChannelStep, measureId) != 12");
_Static_assert(offsetof(OgmrChannelStep, conceptId) == 16, "offsetof(OgmrChannelStep, conceptId) != 16");
_Static_assert(offsetof(OgmrChannelStep, paramCount) == 20, "offsetof(OgmrChannelStep, paramCount) != 20");
_Static_assert(offsetof(OgmrChannelStep, params) == 24, "offsetof(OgmrChannelStep, params) != 24");
_Static_assert(offsetof(OgmrChannelStep, dTau) == 32, "offsetof(OgmrChannelStep, dTau) != 32");
_Static_assert(offsetof(OgmrChannelStep, budget) == 40, "offsetof(OgmrChannelStep, budget) != 40");
_Static_assert(offsetof(OgmrChannelStep, locus) == 48, "offsetof(OgmrChannelStep, locus) != 48");
_Static_assert(offsetof(OgmrChannelStep, sourceTag) == 64, "offsetof(OgmrChannelStep, sourceTag) != 64");
#endif
typedef OgmrChannel CheckFieldType_OgmrChannelStep_channel;
typedef OgmrChannelDirection CheckFieldType_OgmrChannelStep_direction;
typedef OgmrMeasureId CheckFieldType_OgmrChannelStep_measureId;
typedef OgmrConceptId CheckFieldType_OgmrChannelStep_conceptId;
typedef uint32_t CheckFieldType_OgmrChannelStep_paramCount;
typedef const double* CheckFieldType_OgmrChannelStep_params;
typedef double CheckFieldType_OgmrChannelStep_dTau;
typedef double CheckFieldType_OgmrChannelStep_budget;
typedef OgmrBytesView CheckFieldType_OgmrChannelStep_locus;
typedef uint64_t CheckFieldType_OgmrChannelStep_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrChannelClose) == 64, "sizeof(OgmrChannelClose) != 64");
_Static_assert(alignof(OgmrChannelClose) == 8, "alignof(OgmrChannelClose) != 8");
_Static_assert(offsetof(OgmrChannelClose, channel) == 0, "offsetof(OgmrChannelClose, channel) != 0");
_Static_assert(offsetof(OgmrChannelClose, direction) == 8, "offsetof(OgmrChannelClose, direction) != 8");
_Static_assert(offsetof(OgmrChannelClose, measureId) == 12, "offsetof(OgmrChannelClose, measureId) != 12");
_Static_assert(offsetof(OgmrChannelClose, conceptId) == 16, "offsetof(OgmrChannelClose, conceptId) != 16");
_Static_assert(offsetof(OgmrChannelClose, reason) == 20, "offsetof(OgmrChannelClose, reason) != 20");
_Static_assert(offsetof(OgmrChannelClose, paramCount) == 24, "offsetof(OgmrChannelClose, paramCount) != 24");
_Static_assert(offsetof(OgmrChannelClose, params) == 32, "offsetof(OgmrChannelClose, params) != 32");
_Static_assert(offsetof(OgmrChannelClose, locus) == 40, "offsetof(OgmrChannelClose, locus) != 40");
_Static_assert(offsetof(OgmrChannelClose, sourceTag) == 56, "offsetof(OgmrChannelClose, sourceTag) != 56");
#endif
typedef OgmrChannel CheckFieldType_OgmrChannelClose_channel;
typedef OgmrChannelDirection CheckFieldType_OgmrChannelClose_direction;
typedef OgmrMeasureId CheckFieldType_OgmrChannelClose_measureId;
typedef OgmrConceptId CheckFieldType_OgmrChannelClose_conceptId;
typedef OgmrCloseReason CheckFieldType_OgmrChannelClose_reason;
typedef uint32_t CheckFieldType_OgmrChannelClose_paramCount;
typedef const double* CheckFieldType_OgmrChannelClose_params;
typedef OgmrBytesView CheckFieldType_OgmrChannelClose_locus;
typedef uint64_t CheckFieldType_OgmrChannelClose_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrLocusMergeEntry) == 24, "sizeof(OgmrLocusMergeEntry) != 24");
_Static_assert(alignof(OgmrLocusMergeEntry) == 8, "alignof(OgmrLocusMergeEntry) != 8");
_Static_assert(offsetof(OgmrLocusMergeEntry, locus) == 0, "offsetof(OgmrLocusMergeEntry, locus) != 0");
_Static_assert(offsetof(OgmrLocusMergeEntry, weight) == 16, "offsetof(OgmrLocusMergeEntry, weight) != 16");
#endif
typedef OgmrBytesView CheckFieldType_OgmrLocusMergeEntry_locus;
typedef double CheckFieldType_OgmrLocusMergeEntry_weight;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrDiagnostic) == 32, "sizeof(OgmrDiagnostic) != 32");
_Static_assert(alignof(OgmrDiagnostic) == 8, "alignof(OgmrDiagnostic) != 8");
_Static_assert(offsetof(OgmrDiagnostic, code) == 0, "offsetof(OgmrDiagnostic, code) != 0");
_Static_assert(offsetof(OgmrDiagnostic, channel) == 8, "offsetof(OgmrDiagnostic, channel) != 8");
_Static_assert(offsetof(OgmrDiagnostic, reported) == 16, "offsetof(OgmrDiagnostic, reported) != 16");
_Static_assert(offsetof(OgmrDiagnostic, clamped) == 24, "offsetof(OgmrDiagnostic, clamped) != 24");
#endif
typedef OgmrDiagnosticCode CheckFieldType_OgmrDiagnostic_code;
typedef OgmrChannel CheckFieldType_OgmrDiagnostic_channel;
typedef double CheckFieldType_OgmrDiagnostic_reported;
typedef double CheckFieldType_OgmrDiagnostic_clamped;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrAdapter) == 48, "sizeof(OgmrAdapter) != 48");
_Static_assert(alignof(OgmrAdapter) == 8, "alignof(OgmrAdapter) != 8");
_Static_assert(offsetof(OgmrAdapter, userdata) == 0, "offsetof(OgmrAdapter, userdata) != 0");
_Static_assert(offsetof(OgmrAdapter, openChannel) == 8, "offsetof(OgmrAdapter, openChannel) != 8");
_Static_assert(offsetof(OgmrAdapter, stepChannel) == 16, "offsetof(OgmrAdapter, stepChannel) != 16");
_Static_assert(offsetof(OgmrAdapter, closeChannel) == 24, "offsetof(OgmrAdapter, closeChannel) != 24");
_Static_assert(offsetof(OgmrAdapter, mergeLoci) == 32, "offsetof(OgmrAdapter, mergeLoci) != 32");
_Static_assert(offsetof(OgmrAdapter, onDiagnostic) == 40, "offsetof(OgmrAdapter, onDiagnostic) != 40");
#endif
typedef void* CheckFieldType_OgmrAdapter_userdata;
typedef OgmrOpenChannelFn CheckFieldType_OgmrAdapter_openChannel;
typedef OgmrStepChannelFn CheckFieldType_OgmrAdapter_stepChannel;
typedef OgmrCloseChannelFn CheckFieldType_OgmrAdapter_closeChannel;
typedef OgmrMergeLociFn CheckFieldType_OgmrAdapter_mergeLoci;
typedef OgmrDiagnosticFn CheckFieldType_OgmrAdapter_onDiagnostic;

/* Exact C11 typedef signature checks for all 8 callback function-pointer types */
typedef void* (OGMR_EXPECTED_CALL *CheckCb_OgmrAllocateFn)(void* userdata, size_t size, size_t alignment);
typedef void* (OGMR_EXPECTED_CALL *CheckCb_OgmrReallocateFn)(void* userdata, void* ptr, size_t oldSize, size_t newSize, size_t alignment);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrDeallocateFn)(void* userdata, void* ptr, size_t size, size_t alignment);
typedef double (OGMR_EXPECTED_CALL *CheckCb_OgmrOpenChannelFn)(void* userdata, const OgmrChannelOpen* openInfo, OgmrOpenContext context);
typedef double (OGMR_EXPECTED_CALL *CheckCb_OgmrStepChannelFn)(void* userdata, const OgmrChannelStep* stepInfo, OgmrStepContext context);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrCloseChannelFn)(void* userdata, const OgmrChannelClose* closeInfo);
typedef OgmrBool (OGMR_EXPECTED_CALL *CheckCb_OgmrMergeLociFn)(void* userdata, uint32_t entryCount, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrDiagnosticFn)(void* userdata, const OgmrDiagnostic* diagnostic);

/* Exact C11 function-pointer signature checks for all 36 exported core API functions */
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrContextCreate)(const OgmrContextDesc* desc, OgmrContext* outContext);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrContextRelease)(OgmrContext context);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderCreate)(OgmrContext context, OgmrLexiconBuilder* outBuilder);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderImport)(OgmrLexiconBuilder builder, OgmrLexicon sourceLexicon);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderAddMeasure)(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderAddConversion)(OgmrLexiconBuilder builder, OgmrMeasureId fromMeasureId, OgmrMeasureId toMeasureId, double rate, double loss);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderAddConcept)(OgmrLexiconBuilder builder, const OgmrConceptDesc* desc, OgmrConceptId* outConceptId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderBuild)(OgmrLexiconBuilder builder, OgmrLexicon* outLexicon);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderRelease)(OgmrLexiconBuilder builder);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconRelease)(OgmrLexicon lexicon);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrPatternBuilderCreate)(OgmrLexicon lexicon, OgmrPatternBuilder* outBuilder);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrPatternBuilderAddNode)(OgmrPatternBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrPatternBuilderAddChannel)(OgmrPatternBuilder builder, const OgmrChannelDesc* desc);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrPatternBuilderBuild)(OgmrPatternBuilder builder, OgmrPattern* outPattern);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrPatternBuilderBuildGraph)(OgmrPatternBuilder builder, OgmrGraph* outGraph);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrPatternBuilderRelease)(OgmrPatternBuilder builder);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrPatternRelease)(OgmrPattern pattern);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrCompositionBuilderCreate)(OgmrLexicon lexicon, OgmrCompositionBuilder* outBuilder);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrCompositionBuilderAddInstance)(OgmrCompositionBuilder builder, OgmrPattern pattern, OgmrInstanceId* outInstanceId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrCompositionBuilderAddWire)(OgmrCompositionBuilder builder, const OgmrWireDesc* desc);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrCompositionBuilderBuildGraph)(OgmrCompositionBuilder builder, OgmrGraph* outGraph);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrCompositionBuilderRelease)(OgmrCompositionBuilder builder);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphRelease)(OgmrGraph graph);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrOpenContextSetLocus)(OgmrOpenContext context, OgmrBytesView locus);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrOpenContextClose)(OgmrOpenContext context);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrStepContextSetLocus)(OgmrStepContext context, OgmrBytesView locus);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrStepContextAddMatch)(OgmrStepContext context, OgmrBytesView hitLocus, double gain);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrStepContextClose)(OgmrStepContext context);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLocusSinkWrite)(OgmrLocusSink sink, OgmrBytesView locus);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrRunCreate)(OgmrGraph graph, const OgmrAdapter* adapter, const OgmrRunDesc* desc, OgmrRun* outRun);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrRunStep)(OgmrRun run, double dTau);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrRunCancel)(OgmrRun run);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrRunRelease)(OgmrRun run);
typedef OgmrRunState (OGMR_EXPECTED_CALL *CheckFn_ogmrRunGetState)(OgmrRun run);
typedef OgmrRun (OGMR_EXPECTED_CALL *CheckFn_ogmrChannelGetRun)(OgmrChannel channel);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrChannelWake)(OgmrChannel channel);

typedef void (OGMR_EXPECTED_CALL *OgmrOpaqueFnPtr)(void);
size_t ogmr_abi_verify_signatures_and_link(void);
size_t ogmr_abi_verify_signatures_and_link(void) {
    volatile OgmrOpaqueFnPtr sink = (OgmrOpaqueFnPtr)0;
    size_t count = 0u;
    /* Exact opaque handle pointer-to-struct type checks (rejects uintptr_t, void*, or swapped handles) */
    { struct OgmrContextImpl** ph1 = (OgmrContext*)0; OgmrContext* ph2 = (struct OgmrContextImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrLexiconImpl** ph1 = (OgmrLexicon*)0; OgmrLexicon* ph2 = (struct OgmrLexiconImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrPatternImpl** ph1 = (OgmrPattern*)0; OgmrPattern* ph2 = (struct OgmrPatternImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrGraphImpl** ph1 = (OgmrGraph*)0; OgmrGraph* ph2 = (struct OgmrGraphImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrLexiconBuilderImpl** ph1 = (OgmrLexiconBuilder*)0; OgmrLexiconBuilder* ph2 = (struct OgmrLexiconBuilderImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrPatternBuilderImpl** ph1 = (OgmrPatternBuilder*)0; OgmrPatternBuilder* ph2 = (struct OgmrPatternBuilderImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrCompositionBuilderImpl** ph1 = (OgmrCompositionBuilder*)0; OgmrCompositionBuilder* ph2 = (struct OgmrCompositionBuilderImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrRunImpl** ph1 = (OgmrRun*)0; OgmrRun* ph2 = (struct OgmrRunImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrChannelImpl** ph1 = (OgmrChannel*)0; OgmrChannel* ph2 = (struct OgmrChannelImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrOpenContextImpl** ph1 = (OgmrOpenContext*)0; OgmrOpenContext* ph2 = (struct OgmrOpenContextImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrStepContextImpl** ph1 = (OgmrStepContext*)0; OgmrStepContext* ph2 = (struct OgmrStepContextImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrLocusSinkImpl** ph1 = (OgmrLocusSink*)0; OgmrLocusSink* ph2 = (struct OgmrLocusSinkImpl**)0; (void)ph1; (void)ph2; }
    /* Exact uint32_t value-ID and OgmrBool type checks (rejects signed int32_t or width mismatch) */
    { uint32_t* pb1 = (OgmrBool*)0; OgmrBool* pb2 = (uint32_t*)0; (void)pb1; (void)pb2; }
    { uint32_t* pi1 = (OgmrMeasureId*)0; OgmrMeasureId* pi2 = (uint32_t*)0; (void)pi1; (void)pi2; }
    { uint32_t* pi1 = (OgmrConceptId*)0; OgmrConceptId* pi2 = (uint32_t*)0; (void)pi1; (void)pi2; }
    { uint32_t* pi1 = (OgmrNodeId*)0; OgmrNodeId* pi2 = (uint32_t*)0; (void)pi1; (void)pi2; }
    { uint32_t* pi1 = (OgmrInstanceId*)0; OgmrInstanceId* pi2 = (uint32_t*)0; (void)pi1; (void)pi2; }
    { CheckCb_OgmrAllocateFn* p1 = (OgmrAllocateFn*)0; OgmrAllocateFn* p2 = (CheckCb_OgmrAllocateFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrReallocateFn* p1 = (OgmrReallocateFn*)0; OgmrReallocateFn* p2 = (CheckCb_OgmrReallocateFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrDeallocateFn* p1 = (OgmrDeallocateFn*)0; OgmrDeallocateFn* p2 = (CheckCb_OgmrDeallocateFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrOpenChannelFn* p1 = (OgmrOpenChannelFn*)0; OgmrOpenChannelFn* p2 = (CheckCb_OgmrOpenChannelFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrStepChannelFn* p1 = (OgmrStepChannelFn*)0; OgmrStepChannelFn* p2 = (CheckCb_OgmrStepChannelFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrCloseChannelFn* p1 = (OgmrCloseChannelFn*)0; OgmrCloseChannelFn* p2 = (CheckCb_OgmrCloseChannelFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrMergeLociFn* p1 = (OgmrMergeLociFn*)0; OgmrMergeLociFn* p2 = (CheckCb_OgmrMergeLociFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrDiagnosticFn* p1 = (OgmrDiagnosticFn*)0; OgmrDiagnosticFn* p2 = (CheckCb_OgmrDiagnosticFn*)0; (void)p1; (void)p2; }
    { OgmrBytesView dummy = {0};
        CheckFieldType_OgmrBytesView_data* pf_data = &dummy.data; (void)pf_data;
        CheckFieldType_OgmrBytesView_size* pf_size = &dummy.size; (void)pf_size;
    }
    { OgmrStringView dummy = {0};
        CheckFieldType_OgmrStringView_data* pf_data = &dummy.data; (void)pf_data;
        CheckFieldType_OgmrStringView_length* pf_length = &dummy.length; (void)pf_length;
    }
    { OgmrRange dummy = {0};
        CheckFieldType_OgmrRange_min* pf_min = &dummy.min; (void)pf_min;
        CheckFieldType_OgmrRange_max* pf_max = &dummy.max; (void)pf_max;
    }
    { OgmrAllocator dummy = {0};
        CheckFieldType_OgmrAllocator_userdata* pf_userdata = &dummy.userdata; (void)pf_userdata;
        CheckFieldType_OgmrAllocator_allocate* pf_allocate = &dummy.allocate; (void)pf_allocate;
        CheckFieldType_OgmrAllocator_reallocate* pf_reallocate = &dummy.reallocate; (void)pf_reallocate;
        CheckFieldType_OgmrAllocator_deallocate* pf_deallocate = &dummy.deallocate; (void)pf_deallocate;
    }
    { OgmrContextDesc dummy = {0};
        CheckFieldType_OgmrContextDesc_allocator* pf_allocator = &dummy.allocator; (void)pf_allocator;
        CheckFieldType_OgmrContextDesc_maxActivationsPerStep* pf_maxActivationsPerStep = &dummy.maxActivationsPerStep; (void)pf_maxActivationsPerStep;
        CheckFieldType_OgmrContextDesc_quantumEpsilon* pf_quantumEpsilon = &dummy.quantumEpsilon; (void)pf_quantumEpsilon;
    }
    { OgmrConceptDesc dummy = {0};
        CheckFieldType_OgmrConceptDesc_name* pf_name = &dummy.name; (void)pf_name;
        CheckFieldType_OgmrConceptDesc_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrConceptDesc_paramRangeCount* pf_paramRangeCount = &dummy.paramRangeCount; (void)pf_paramRangeCount;
        CheckFieldType_OgmrConceptDesc_paramRanges* pf_paramRanges = &dummy.paramRanges; (void)pf_paramRanges;
    }
    { OgmrNodeDesc dummy = {0};
        CheckFieldType_OgmrNodeDesc_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrNodeDesc_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrNodeDesc_threshold* pf_threshold = &dummy.threshold; (void)pf_threshold;
        CheckFieldType_OgmrNodeDesc_leak* pf_leak = &dummy.leak; (void)pf_leak;
        CheckFieldType_OgmrNodeDesc_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrNodeDesc_params* pf_params = &dummy.params; (void)pf_params;
    }
    { OgmrChannelDesc dummy = {0};
        CheckFieldType_OgmrChannelDesc_fromNodeId* pf_fromNodeId = &dummy.fromNodeId; (void)pf_fromNodeId;
        CheckFieldType_OgmrChannelDesc_toNodeId* pf_toNodeId = &dummy.toNodeId; (void)pf_toNodeId;
        CheckFieldType_OgmrChannelDesc_exitKind* pf_exitKind = &dummy.exitKind; (void)pf_exitKind;
        CheckFieldType_OgmrChannelDesc_weight* pf_weight = &dummy.weight; (void)pf_weight;
        CheckFieldType_OgmrChannelDesc_bandwidth* pf_bandwidth = &dummy.bandwidth; (void)pf_bandwidth;
    }
    { OgmrWireDesc dummy = {0};
        CheckFieldType_OgmrWireDesc_fromInstanceId* pf_fromInstanceId = &dummy.fromInstanceId; (void)pf_fromInstanceId;
        CheckFieldType_OgmrWireDesc_fromNodeId* pf_fromNodeId = &dummy.fromNodeId; (void)pf_fromNodeId;
        CheckFieldType_OgmrWireDesc_exitKind* pf_exitKind = &dummy.exitKind; (void)pf_exitKind;
        CheckFieldType_OgmrWireDesc_toInstanceId* pf_toInstanceId = &dummy.toInstanceId; (void)pf_toInstanceId;
        CheckFieldType_OgmrWireDesc_toNodeId* pf_toNodeId = &dummy.toNodeId; (void)pf_toNodeId;
        CheckFieldType_OgmrWireDesc_weight* pf_weight = &dummy.weight; (void)pf_weight;
        CheckFieldType_OgmrWireDesc_bandwidth* pf_bandwidth = &dummy.bandwidth; (void)pf_bandwidth;
    }
    { OgmrRunDesc dummy = {0};
        CheckFieldType_OgmrRunDesc_initialLocus* pf_initialLocus = &dummy.initialLocus; (void)pf_initialLocus;
        CheckFieldType_OgmrRunDesc_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
        CheckFieldType_OgmrRunDesc_stepMode* pf_stepMode = &dummy.stepMode; (void)pf_stepMode;
    }
    { OgmrChannelOpen dummy = {0};
        CheckFieldType_OgmrChannelOpen_channel* pf_channel = &dummy.channel; (void)pf_channel;
        CheckFieldType_OgmrChannelOpen_direction* pf_direction = &dummy.direction; (void)pf_direction;
        CheckFieldType_OgmrChannelOpen_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrChannelOpen_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrChannelOpen_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrChannelOpen_params* pf_params = &dummy.params; (void)pf_params;
        CheckFieldType_OgmrChannelOpen_topologyBandwidth* pf_topologyBandwidth = &dummy.topologyBandwidth; (void)pf_topologyBandwidth;
        CheckFieldType_OgmrChannelOpen_locus* pf_locus = &dummy.locus; (void)pf_locus;
        CheckFieldType_OgmrChannelOpen_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrChannelStep dummy = {0};
        CheckFieldType_OgmrChannelStep_channel* pf_channel = &dummy.channel; (void)pf_channel;
        CheckFieldType_OgmrChannelStep_direction* pf_direction = &dummy.direction; (void)pf_direction;
        CheckFieldType_OgmrChannelStep_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrChannelStep_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrChannelStep_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrChannelStep_params* pf_params = &dummy.params; (void)pf_params;
        CheckFieldType_OgmrChannelStep_dTau* pf_dTau = &dummy.dTau; (void)pf_dTau;
        CheckFieldType_OgmrChannelStep_budget* pf_budget = &dummy.budget; (void)pf_budget;
        CheckFieldType_OgmrChannelStep_locus* pf_locus = &dummy.locus; (void)pf_locus;
        CheckFieldType_OgmrChannelStep_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrChannelClose dummy = {0};
        CheckFieldType_OgmrChannelClose_channel* pf_channel = &dummy.channel; (void)pf_channel;
        CheckFieldType_OgmrChannelClose_direction* pf_direction = &dummy.direction; (void)pf_direction;
        CheckFieldType_OgmrChannelClose_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrChannelClose_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrChannelClose_reason* pf_reason = &dummy.reason; (void)pf_reason;
        CheckFieldType_OgmrChannelClose_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrChannelClose_params* pf_params = &dummy.params; (void)pf_params;
        CheckFieldType_OgmrChannelClose_locus* pf_locus = &dummy.locus; (void)pf_locus;
        CheckFieldType_OgmrChannelClose_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrLocusMergeEntry dummy = {0};
        CheckFieldType_OgmrLocusMergeEntry_locus* pf_locus = &dummy.locus; (void)pf_locus;
        CheckFieldType_OgmrLocusMergeEntry_weight* pf_weight = &dummy.weight; (void)pf_weight;
    }
    { OgmrDiagnostic dummy = {0};
        CheckFieldType_OgmrDiagnostic_code* pf_code = &dummy.code; (void)pf_code;
        CheckFieldType_OgmrDiagnostic_channel* pf_channel = &dummy.channel; (void)pf_channel;
        CheckFieldType_OgmrDiagnostic_reported* pf_reported = &dummy.reported; (void)pf_reported;
        CheckFieldType_OgmrDiagnostic_clamped* pf_clamped = &dummy.clamped; (void)pf_clamped;
    }
    { OgmrAdapter dummy = {0};
        CheckFieldType_OgmrAdapter_userdata* pf_userdata = &dummy.userdata; (void)pf_userdata;
        CheckFieldType_OgmrAdapter_openChannel* pf_openChannel = &dummy.openChannel; (void)pf_openChannel;
        CheckFieldType_OgmrAdapter_stepChannel* pf_stepChannel = &dummy.stepChannel; (void)pf_stepChannel;
        CheckFieldType_OgmrAdapter_closeChannel* pf_closeChannel = &dummy.closeChannel; (void)pf_closeChannel;
        CheckFieldType_OgmrAdapter_mergeLoci* pf_mergeLoci = &dummy.mergeLoci; (void)pf_mergeLoci;
        CheckFieldType_OgmrAdapter_onDiagnostic* pf_onDiagnostic = &dummy.onDiagnostic; (void)pf_onDiagnostic;
    }
    { CheckFn_ogmrContextCreate p_ogmrContextCreate = &ogmrContextCreate; sink = (OgmrOpaqueFnPtr)p_ogmrContextCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrContextRelease p_ogmrContextRelease = &ogmrContextRelease; sink = (OgmrOpaqueFnPtr)p_ogmrContextRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderCreate p_ogmrLexiconBuilderCreate = &ogmrLexiconBuilderCreate; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderImport p_ogmrLexiconBuilderImport = &ogmrLexiconBuilderImport; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderImport; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderAddMeasure p_ogmrLexiconBuilderAddMeasure = &ogmrLexiconBuilderAddMeasure; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderAddMeasure; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderAddConversion p_ogmrLexiconBuilderAddConversion = &ogmrLexiconBuilderAddConversion; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderAddConversion; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderAddConcept p_ogmrLexiconBuilderAddConcept = &ogmrLexiconBuilderAddConcept; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderAddConcept; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderBuild p_ogmrLexiconBuilderBuild = &ogmrLexiconBuilderBuild; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderBuild; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderRelease p_ogmrLexiconBuilderRelease = &ogmrLexiconBuilderRelease; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconRelease p_ogmrLexiconRelease = &ogmrLexiconRelease; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrPatternBuilderCreate p_ogmrPatternBuilderCreate = &ogmrPatternBuilderCreate; sink = (OgmrOpaqueFnPtr)p_ogmrPatternBuilderCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrPatternBuilderAddNode p_ogmrPatternBuilderAddNode = &ogmrPatternBuilderAddNode; sink = (OgmrOpaqueFnPtr)p_ogmrPatternBuilderAddNode; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrPatternBuilderAddChannel p_ogmrPatternBuilderAddChannel = &ogmrPatternBuilderAddChannel; sink = (OgmrOpaqueFnPtr)p_ogmrPatternBuilderAddChannel; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrPatternBuilderBuild p_ogmrPatternBuilderBuild = &ogmrPatternBuilderBuild; sink = (OgmrOpaqueFnPtr)p_ogmrPatternBuilderBuild; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrPatternBuilderBuildGraph p_ogmrPatternBuilderBuildGraph = &ogmrPatternBuilderBuildGraph; sink = (OgmrOpaqueFnPtr)p_ogmrPatternBuilderBuildGraph; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrPatternBuilderRelease p_ogmrPatternBuilderRelease = &ogmrPatternBuilderRelease; sink = (OgmrOpaqueFnPtr)p_ogmrPatternBuilderRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrPatternRelease p_ogmrPatternRelease = &ogmrPatternRelease; sink = (OgmrOpaqueFnPtr)p_ogmrPatternRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrCompositionBuilderCreate p_ogmrCompositionBuilderCreate = &ogmrCompositionBuilderCreate; sink = (OgmrOpaqueFnPtr)p_ogmrCompositionBuilderCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrCompositionBuilderAddInstance p_ogmrCompositionBuilderAddInstance = &ogmrCompositionBuilderAddInstance; sink = (OgmrOpaqueFnPtr)p_ogmrCompositionBuilderAddInstance; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrCompositionBuilderAddWire p_ogmrCompositionBuilderAddWire = &ogmrCompositionBuilderAddWire; sink = (OgmrOpaqueFnPtr)p_ogmrCompositionBuilderAddWire; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrCompositionBuilderBuildGraph p_ogmrCompositionBuilderBuildGraph = &ogmrCompositionBuilderBuildGraph; sink = (OgmrOpaqueFnPtr)p_ogmrCompositionBuilderBuildGraph; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrCompositionBuilderRelease p_ogmrCompositionBuilderRelease = &ogmrCompositionBuilderRelease; sink = (OgmrOpaqueFnPtr)p_ogmrCompositionBuilderRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphRelease p_ogmrGraphRelease = &ogmrGraphRelease; sink = (OgmrOpaqueFnPtr)p_ogmrGraphRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrOpenContextSetLocus p_ogmrOpenContextSetLocus = &ogmrOpenContextSetLocus; sink = (OgmrOpaqueFnPtr)p_ogmrOpenContextSetLocus; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrOpenContextClose p_ogmrOpenContextClose = &ogmrOpenContextClose; sink = (OgmrOpaqueFnPtr)p_ogmrOpenContextClose; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrStepContextSetLocus p_ogmrStepContextSetLocus = &ogmrStepContextSetLocus; sink = (OgmrOpaqueFnPtr)p_ogmrStepContextSetLocus; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrStepContextAddMatch p_ogmrStepContextAddMatch = &ogmrStepContextAddMatch; sink = (OgmrOpaqueFnPtr)p_ogmrStepContextAddMatch; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrStepContextClose p_ogmrStepContextClose = &ogmrStepContextClose; sink = (OgmrOpaqueFnPtr)p_ogmrStepContextClose; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLocusSinkWrite p_ogmrLocusSinkWrite = &ogmrLocusSinkWrite; sink = (OgmrOpaqueFnPtr)p_ogmrLocusSinkWrite; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrRunCreate p_ogmrRunCreate = &ogmrRunCreate; sink = (OgmrOpaqueFnPtr)p_ogmrRunCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrRunStep p_ogmrRunStep = &ogmrRunStep; sink = (OgmrOpaqueFnPtr)p_ogmrRunStep; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrRunCancel p_ogmrRunCancel = &ogmrRunCancel; sink = (OgmrOpaqueFnPtr)p_ogmrRunCancel; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrRunRelease p_ogmrRunRelease = &ogmrRunRelease; sink = (OgmrOpaqueFnPtr)p_ogmrRunRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrRunGetState p_ogmrRunGetState = &ogmrRunGetState; sink = (OgmrOpaqueFnPtr)p_ogmrRunGetState; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrChannelGetRun p_ogmrChannelGetRun = &ogmrChannelGetRun; sink = (OgmrOpaqueFnPtr)p_ogmrChannelGetRun; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrChannelWake p_ogmrChannelWake = &ogmrChannelWake; sink = (OgmrOpaqueFnPtr)p_ogmrChannelWake; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    return count;
}

void ogmr_abi_verify_signatures_compile_only(void);
void ogmr_abi_verify_signatures_compile_only(void) {
    (void)ogmr_abi_verify_signatures_and_link();
}
