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

_Static_assert(OGMR_VERSION_MAJOR == 1u, "OGMR_VERSION_MAJOR mismatch");
_Static_assert(OGMR_VERSION_MINOR == 0u, "OGMR_VERSION_MINOR mismatch");
_Static_assert(((OGMR_VERSION_PATCH) == 0 || (OGMR_VERSION_PATCH) > 0) && ((uint64_t)(OGMR_VERSION_PATCH) <= 0xFFFu), "OGMR_VERSION_PATCH must lie in [0, 4095]");
_Static_assert(OGMR_MAKE_VERSION(1u, 0u, 0u) == ((1u << 22) | (0u << 12) | 0u), "OGMR_MAKE_VERSION baseline packing mismatch");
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
_Static_assert(OGMR_CHANNEL_ID_NONE == 0ull, "OGMR_CHANNEL_ID_NONE must be 0");

/* All 12 opaque pointer handles */
_Static_assert(sizeof(OgmrContext) == sizeof(void*), "OgmrContext must be an opaque pointer handle");
_Static_assert(sizeof(OgmrLexicon) == sizeof(void*), "OgmrLexicon must be an opaque pointer handle");
_Static_assert(sizeof(OgmrGraph) == sizeof(void*), "OgmrGraph must be an opaque pointer handle");
_Static_assert(sizeof(OgmrAdapter) == sizeof(void*), "OgmrAdapter must be an opaque pointer handle");
_Static_assert(sizeof(OgmrLexiconBuilder) == sizeof(void*), "OgmrLexiconBuilder must be an opaque pointer handle");
_Static_assert(sizeof(OgmrGraphBuilder) == sizeof(void*), "OgmrGraphBuilder must be an opaque pointer handle");
_Static_assert(sizeof(OgmrAdapterBuilder) == sizeof(void*), "OgmrAdapterBuilder must be an opaque pointer handle");
_Static_assert(sizeof(OgmrExecution) == sizeof(void*), "OgmrExecution must be an opaque pointer handle");
_Static_assert(sizeof(OgmrChannelOpenContext) == sizeof(void*), "OgmrChannelOpenContext must be an opaque pointer handle");
_Static_assert(sizeof(OgmrInChannelContext) == sizeof(void*), "OgmrInChannelContext must be an opaque pointer handle");
_Static_assert(sizeof(OgmrOutChannelContext) == sizeof(void*), "OgmrOutChannelContext must be an opaque pointer handle");
_Static_assert(sizeof(OgmrLocusSink) == sizeof(void*), "OgmrLocusSink must be an opaque pointer handle");

/* All 5 value IDs (32-bit and 64-bit) */
_Static_assert(sizeof(OgmrMeasureId) == 4, "OgmrMeasureId must be 4 bytes");
_Static_assert(sizeof(OgmrConceptId) == 4, "OgmrConceptId must be 4 bytes");
_Static_assert(sizeof(OgmrNodeId) == 4, "OgmrNodeId must be 4 bytes");
_Static_assert(sizeof(OgmrInstanceId) == 4, "OgmrInstanceId must be 4 bytes");
_Static_assert(sizeof(OgmrChannelId) == 8, "OgmrChannelId must be 8 bytes");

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

_Static_assert(sizeof(OgmrExecutionState) == 4, "OgmrExecutionState must be 4 bytes");
_Static_assert((uint32_t)OGMR_EXECUTION_STATE_FINISHED == 0u, "OGMR_EXECUTION_STATE_FINISHED value mismatch");
_Static_assert((uint32_t)OGMR_EXECUTION_STATE_ACTIVE == 1u, "OGMR_EXECUTION_STATE_ACTIVE value mismatch");
_Static_assert((uint32_t)OGMR_EXECUTION_STATE_CANCELLED == 2u, "OGMR_EXECUTION_STATE_CANCELLED value mismatch");
_Static_assert((uint32_t)OGMR_EXECUTION_STATE_FORCE32 == 2147483647u, "OGMR_EXECUTION_STATE_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrFlowKind) == 4, "OgmrFlowKind must be 4 bytes");
_Static_assert((uint32_t)OGMR_FLOW_KIND_CONTINUOUS == 0u, "OGMR_FLOW_KIND_CONTINUOUS value mismatch");
_Static_assert((uint32_t)OGMR_FLOW_KIND_PULSE == 1u, "OGMR_FLOW_KIND_PULSE value mismatch");
_Static_assert((uint32_t)OGMR_FLOW_KIND_FORCE32 == 2147483647u, "OGMR_FLOW_KIND_FORCE32 value mismatch");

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
_Static_assert((uint32_t)OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS == 6u, "OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS value mismatch");
_Static_assert((uint32_t)OGMR_DIAGNOSTIC_CODE_FORCE32 == 2147483647u, "OGMR_DIAGNOSTIC_CODE_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrJsonErrorCode) == 4, "OgmrJsonErrorCode must be 4 bytes");
_Static_assert((uint32_t)OGMR_JSON_ERROR_NONE == 0u, "OGMR_JSON_ERROR_NONE value mismatch");
_Static_assert((uint32_t)OGMR_JSON_ERROR_SYNTAX == 1u, "OGMR_JSON_ERROR_SYNTAX value mismatch");
_Static_assert((uint32_t)OGMR_JSON_ERROR_SCHEMA_TYPE == 2u, "OGMR_JSON_ERROR_SCHEMA_TYPE value mismatch");
_Static_assert((uint32_t)OGMR_JSON_ERROR_MISSING_FIELD == 3u, "OGMR_JSON_ERROR_MISSING_FIELD value mismatch");
_Static_assert((uint32_t)OGMR_JSON_ERROR_UNKNOWN_FIELD == 4u, "OGMR_JSON_ERROR_UNKNOWN_FIELD value mismatch");
_Static_assert((uint32_t)OGMR_JSON_ERROR_UNRESOLVED_REF == 5u, "OGMR_JSON_ERROR_UNRESOLVED_REF value mismatch");
_Static_assert((uint32_t)OGMR_JSON_ERROR_DUPLICATE_NAME == 6u, "OGMR_JSON_ERROR_DUPLICATE_NAME value mismatch");
_Static_assert((uint32_t)OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE == 7u, "OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE value mismatch");
_Static_assert((uint32_t)OGMR_JSON_ERROR_VALIDATION_FAILED == 8u, "OGMR_JSON_ERROR_VALIDATION_FAILED value mismatch");
_Static_assert((uint32_t)OGMR_JSON_ERROR_FORCE32 == 2147483647u, "OGMR_JSON_ERROR_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrValidationErrorCode) == 4, "OgmrValidationErrorCode must be 4 bytes");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_NONE == 0u, "OGMR_VALIDATION_ERROR_NONE value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE == 1u, "OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_EMPTY_GRAPH == 2u, "OGMR_VALIDATION_ERROR_EMPTY_GRAPH value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW == 3u, "OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE == 4u, "OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION == 5u, "OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE == 6u, "OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE == 7u, "OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT == 8u, "OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND == 9u, "OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT == 10u, "OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE == 11u, "OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT == 12u, "OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE == 13u, "OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE value mismatch");
_Static_assert((uint32_t)OGMR_VALIDATION_ERROR_FORCE32 == 2147483647u, "OGMR_VALIDATION_ERROR_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrAdapterStrictFlags) == 4, "OgmrAdapterStrictFlags must be 4 bytes");
_Static_assert((uint32_t)OGMR_ADAPTER_STRICT_NONE == 0u, "OGMR_ADAPTER_STRICT_NONE value mismatch");
_Static_assert((uint32_t)OGMR_ADAPTER_STRICT_IN == 1u, "OGMR_ADAPTER_STRICT_IN value mismatch");
_Static_assert((uint32_t)OGMR_ADAPTER_STRICT_OUT_CONCEPT == 2u, "OGMR_ADAPTER_STRICT_OUT_CONCEPT value mismatch");
_Static_assert((uint32_t)OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT == 4u, "OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT value mismatch");
_Static_assert((uint32_t)OGMR_ADAPTER_STRICT_OUT_NONE == 8u, "OGMR_ADAPTER_STRICT_OUT_NONE value mismatch");
_Static_assert((uint32_t)OGMR_ADAPTER_STRICT_LOCUS_TOTAL == 16u, "OGMR_ADAPTER_STRICT_LOCUS_TOTAL value mismatch");
_Static_assert((uint32_t)OGMR_ADAPTER_STRICT_DEFAULT == 3u, "OGMR_ADAPTER_STRICT_DEFAULT value mismatch");
_Static_assert((uint32_t)OGMR_ADAPTER_STRICT_ALL == 31u, "OGMR_ADAPTER_STRICT_ALL value mismatch");
_Static_assert((uint32_t)OGMR_ADAPTER_STRICT_FORCE32 == 2147483647u, "OGMR_ADAPTER_STRICT_FORCE32 value mismatch");

_Static_assert(sizeof(OgmrUnhandledLocusPolicy) == 4, "OgmrUnhandledLocusPolicy must be 4 bytes");
_Static_assert((uint32_t)OGMR_UNHANDLED_LOCUS_POLICY_REST == 0u, "OGMR_UNHANDLED_LOCUS_POLICY_REST value mismatch");
_Static_assert((uint32_t)OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE == 1u, "OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE value mismatch");
_Static_assert((uint32_t)OGMR_UNHANDLED_LOCUS_POLICY_FORCE32 == 2147483647u, "OGMR_UNHANDLED_LOCUS_POLICY_FORCE32 value mismatch");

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
_Static_assert(sizeof(OgmrParamDesc) == 32, "sizeof(OgmrParamDesc) != 32");
_Static_assert(alignof(OgmrParamDesc) == 8, "alignof(OgmrParamDesc) != 8");
_Static_assert(offsetof(OgmrParamDesc, name) == 0, "offsetof(OgmrParamDesc, name) != 0");
_Static_assert(offsetof(OgmrParamDesc, range) == 16, "offsetof(OgmrParamDesc, range) != 16");
#endif
typedef OgmrStringView CheckFieldType_OgmrParamDesc_name;
typedef OgmrRange CheckFieldType_OgmrParamDesc_range;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrConceptDesc) == 40, "sizeof(OgmrConceptDesc) != 40");
_Static_assert(alignof(OgmrConceptDesc) == 8, "alignof(OgmrConceptDesc) != 8");
_Static_assert(offsetof(OgmrConceptDesc, name) == 0, "offsetof(OgmrConceptDesc, name) != 0");
_Static_assert(offsetof(OgmrConceptDesc, allowedMeasureCount) == 16, "offsetof(OgmrConceptDesc, allowedMeasureCount) != 16");
_Static_assert(offsetof(OgmrConceptDesc, paramCount) == 20, "offsetof(OgmrConceptDesc, paramCount) != 20");
_Static_assert(offsetof(OgmrConceptDesc, allowedMeasures) == 24, "offsetof(OgmrConceptDesc, allowedMeasures) != 24");
_Static_assert(offsetof(OgmrConceptDesc, params) == 32, "offsetof(OgmrConceptDesc, params) != 32");
#endif
typedef OgmrStringView CheckFieldType_OgmrConceptDesc_name;
typedef uint32_t CheckFieldType_OgmrConceptDesc_allowedMeasureCount;
typedef uint32_t CheckFieldType_OgmrConceptDesc_paramCount;
typedef const OgmrMeasureId* CheckFieldType_OgmrConceptDesc_allowedMeasures;
typedef const OgmrParamDesc* CheckFieldType_OgmrConceptDesc_params;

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
_Static_assert(sizeof(OgmrNamedGraph) == 24, "sizeof(OgmrNamedGraph) != 24");
_Static_assert(alignof(OgmrNamedGraph) == 8, "alignof(OgmrNamedGraph) != 8");
_Static_assert(offsetof(OgmrNamedGraph, name) == 0, "offsetof(OgmrNamedGraph, name) != 0");
_Static_assert(offsetof(OgmrNamedGraph, graph) == 16, "offsetof(OgmrNamedGraph, graph) != 16");
#endif
typedef OgmrStringView CheckFieldType_OgmrNamedGraph_name;
typedef OgmrGraph CheckFieldType_OgmrNamedGraph_graph;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrJsonError) == 24, "sizeof(OgmrJsonError) != 24");
_Static_assert(alignof(OgmrJsonError) == 8, "alignof(OgmrJsonError) != 8");
_Static_assert(offsetof(OgmrJsonError, byteOffset) == 0, "offsetof(OgmrJsonError, byteOffset) != 0");
_Static_assert(offsetof(OgmrJsonError, line) == 8, "offsetof(OgmrJsonError, line) != 8");
_Static_assert(offsetof(OgmrJsonError, column) == 12, "offsetof(OgmrJsonError, column) != 12");
_Static_assert(offsetof(OgmrJsonError, code) == 16, "offsetof(OgmrJsonError, code) != 16");
#endif
typedef size_t CheckFieldType_OgmrJsonError_byteOffset;
typedef uint32_t CheckFieldType_OgmrJsonError_line;
typedef uint32_t CheckFieldType_OgmrJsonError_column;
typedef OgmrJsonErrorCode CheckFieldType_OgmrJsonError_code;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrExecutionDesc) == 32, "sizeof(OgmrExecutionDesc) != 32");
_Static_assert(alignof(OgmrExecutionDesc) == 8, "alignof(OgmrExecutionDesc) != 8");
_Static_assert(offsetof(OgmrExecutionDesc, initialLocus) == 0, "offsetof(OgmrExecutionDesc, initialLocus) != 0");
_Static_assert(offsetof(OgmrExecutionDesc, sourceTag) == 16, "offsetof(OgmrExecutionDesc, sourceTag) != 16");
_Static_assert(offsetof(OgmrExecutionDesc, stepMode) == 24, "offsetof(OgmrExecutionDesc, stepMode) != 24");
#endif
typedef OgmrBytesView CheckFieldType_OgmrExecutionDesc_initialLocus;
typedef uint64_t CheckFieldType_OgmrExecutionDesc_sourceTag;
typedef OgmrStepMode CheckFieldType_OgmrExecutionDesc_stepMode;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrMeasureInfo) == 24, "sizeof(OgmrMeasureInfo) != 24");
_Static_assert(alignof(OgmrMeasureInfo) == 8, "alignof(OgmrMeasureInfo) != 8");
_Static_assert(offsetof(OgmrMeasureInfo, id) == 0, "offsetof(OgmrMeasureInfo, id) != 0");
_Static_assert(offsetof(OgmrMeasureInfo, name) == 8, "offsetof(OgmrMeasureInfo, name) != 8");
#endif
typedef OgmrMeasureId CheckFieldType_OgmrMeasureInfo_id;
typedef OgmrStringView CheckFieldType_OgmrMeasureInfo_name;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrConceptInfo) == 48, "sizeof(OgmrConceptInfo) != 48");
_Static_assert(alignof(OgmrConceptInfo) == 8, "alignof(OgmrConceptInfo) != 8");
_Static_assert(offsetof(OgmrConceptInfo, id) == 0, "offsetof(OgmrConceptInfo, id) != 0");
_Static_assert(offsetof(OgmrConceptInfo, allowedMeasureCount) == 4, "offsetof(OgmrConceptInfo, allowedMeasureCount) != 4");
_Static_assert(offsetof(OgmrConceptInfo, name) == 8, "offsetof(OgmrConceptInfo, name) != 8");
_Static_assert(offsetof(OgmrConceptInfo, allowedMeasures) == 24, "offsetof(OgmrConceptInfo, allowedMeasures) != 24");
_Static_assert(offsetof(OgmrConceptInfo, paramCount) == 32, "offsetof(OgmrConceptInfo, paramCount) != 32");
_Static_assert(offsetof(OgmrConceptInfo, params) == 40, "offsetof(OgmrConceptInfo, params) != 40");
#endif
typedef OgmrConceptId CheckFieldType_OgmrConceptInfo_id;
typedef uint32_t CheckFieldType_OgmrConceptInfo_allowedMeasureCount;
typedef OgmrStringView CheckFieldType_OgmrConceptInfo_name;
typedef const OgmrMeasureId* CheckFieldType_OgmrConceptInfo_allowedMeasures;
typedef uint32_t CheckFieldType_OgmrConceptInfo_paramCount;
typedef const OgmrParamDesc* CheckFieldType_OgmrConceptInfo_params;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrConversionInfo) == 24, "sizeof(OgmrConversionInfo) != 24");
_Static_assert(alignof(OgmrConversionInfo) == 8, "alignof(OgmrConversionInfo) != 8");
_Static_assert(offsetof(OgmrConversionInfo, fromMeasureId) == 0, "offsetof(OgmrConversionInfo, fromMeasureId) != 0");
_Static_assert(offsetof(OgmrConversionInfo, toMeasureId) == 4, "offsetof(OgmrConversionInfo, toMeasureId) != 4");
_Static_assert(offsetof(OgmrConversionInfo, rate) == 8, "offsetof(OgmrConversionInfo, rate) != 8");
_Static_assert(offsetof(OgmrConversionInfo, loss) == 16, "offsetof(OgmrConversionInfo, loss) != 16");
#endif
typedef OgmrMeasureId CheckFieldType_OgmrConversionInfo_fromMeasureId;
typedef OgmrMeasureId CheckFieldType_OgmrConversionInfo_toMeasureId;
typedef double CheckFieldType_OgmrConversionInfo_rate;
typedef double CheckFieldType_OgmrConversionInfo_loss;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrConversionRoute) == 24, "sizeof(OgmrConversionRoute) != 24");
_Static_assert(alignof(OgmrConversionRoute) == 8, "alignof(OgmrConversionRoute) != 8");
_Static_assert(offsetof(OgmrConversionRoute, reachable) == 0, "offsetof(OgmrConversionRoute, reachable) != 0");
_Static_assert(offsetof(OgmrConversionRoute, hops) == 4, "offsetof(OgmrConversionRoute, hops) != 4");
_Static_assert(offsetof(OgmrConversionRoute, rate) == 8, "offsetof(OgmrConversionRoute, rate) != 8");
_Static_assert(offsetof(OgmrConversionRoute, retention) == 16, "offsetof(OgmrConversionRoute, retention) != 16");
#endif
typedef OgmrBool CheckFieldType_OgmrConversionRoute_reachable;
typedef uint32_t CheckFieldType_OgmrConversionRoute_hops;
typedef double CheckFieldType_OgmrConversionRoute_rate;
typedef double CheckFieldType_OgmrConversionRoute_retention;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrNodeInfo) == 48, "sizeof(OgmrNodeInfo) != 48");
_Static_assert(alignof(OgmrNodeInfo) == 8, "alignof(OgmrNodeInfo) != 8");
_Static_assert(offsetof(OgmrNodeInfo, id) == 0, "offsetof(OgmrNodeInfo, id) != 0");
_Static_assert(offsetof(OgmrNodeInfo, instanceId) == 4, "offsetof(OgmrNodeInfo, instanceId) != 4");
_Static_assert(offsetof(OgmrNodeInfo, sourceNodeId) == 8, "offsetof(OgmrNodeInfo, sourceNodeId) != 8");
_Static_assert(offsetof(OgmrNodeInfo, measureId) == 12, "offsetof(OgmrNodeInfo, measureId) != 12");
_Static_assert(offsetof(OgmrNodeInfo, conceptId) == 16, "offsetof(OgmrNodeInfo, conceptId) != 16");
_Static_assert(offsetof(OgmrNodeInfo, paramCount) == 20, "offsetof(OgmrNodeInfo, paramCount) != 20");
_Static_assert(offsetof(OgmrNodeInfo, threshold) == 24, "offsetof(OgmrNodeInfo, threshold) != 24");
_Static_assert(offsetof(OgmrNodeInfo, leak) == 32, "offsetof(OgmrNodeInfo, leak) != 32");
_Static_assert(offsetof(OgmrNodeInfo, params) == 40, "offsetof(OgmrNodeInfo, params) != 40");
#endif
typedef OgmrNodeId CheckFieldType_OgmrNodeInfo_id;
typedef OgmrInstanceId CheckFieldType_OgmrNodeInfo_instanceId;
typedef OgmrNodeId CheckFieldType_OgmrNodeInfo_sourceNodeId;
typedef OgmrMeasureId CheckFieldType_OgmrNodeInfo_measureId;
typedef OgmrConceptId CheckFieldType_OgmrNodeInfo_conceptId;
typedef uint32_t CheckFieldType_OgmrNodeInfo_paramCount;
typedef double CheckFieldType_OgmrNodeInfo_threshold;
typedef double CheckFieldType_OgmrNodeInfo_leak;
typedef const double* CheckFieldType_OgmrNodeInfo_params;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrChannelInfo) == 32, "sizeof(OgmrChannelInfo) != 32");
_Static_assert(alignof(OgmrChannelInfo) == 8, "alignof(OgmrChannelInfo) != 8");
_Static_assert(offsetof(OgmrChannelInfo, fromNodeId) == 0, "offsetof(OgmrChannelInfo, fromNodeId) != 0");
_Static_assert(offsetof(OgmrChannelInfo, toNodeId) == 4, "offsetof(OgmrChannelInfo, toNodeId) != 4");
_Static_assert(offsetof(OgmrChannelInfo, exitKind) == 8, "offsetof(OgmrChannelInfo, exitKind) != 8");
_Static_assert(offsetof(OgmrChannelInfo, instanceId) == 12, "offsetof(OgmrChannelInfo, instanceId) != 12");
_Static_assert(offsetof(OgmrChannelInfo, weight) == 16, "offsetof(OgmrChannelInfo, weight) != 16");
_Static_assert(offsetof(OgmrChannelInfo, bandwidth) == 24, "offsetof(OgmrChannelInfo, bandwidth) != 24");
#endif
typedef OgmrNodeId CheckFieldType_OgmrChannelInfo_fromNodeId;
typedef OgmrNodeId CheckFieldType_OgmrChannelInfo_toNodeId;
typedef OgmrExitKind CheckFieldType_OgmrChannelInfo_exitKind;
typedef OgmrInstanceId CheckFieldType_OgmrChannelInfo_instanceId;
typedef double CheckFieldType_OgmrChannelInfo_weight;
typedef double CheckFieldType_OgmrChannelInfo_bandwidth;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrInstanceInfo) == 24, "sizeof(OgmrInstanceInfo) != 24");
_Static_assert(alignof(OgmrInstanceInfo) == 8, "alignof(OgmrInstanceInfo) != 8");
_Static_assert(offsetof(OgmrInstanceInfo, id) == 0, "offsetof(OgmrInstanceInfo, id) != 0");
_Static_assert(offsetof(OgmrInstanceInfo, firstNodeId) == 4, "offsetof(OgmrInstanceInfo, firstNodeId) != 4");
_Static_assert(offsetof(OgmrInstanceInfo, nodeCount) == 8, "offsetof(OgmrInstanceInfo, nodeCount) != 8");
_Static_assert(offsetof(OgmrInstanceInfo, graph) == 16, "offsetof(OgmrInstanceInfo, graph) != 16");
#endif
typedef OgmrInstanceId CheckFieldType_OgmrInstanceInfo_id;
typedef OgmrNodeId CheckFieldType_OgmrInstanceInfo_firstNodeId;
typedef uint32_t CheckFieldType_OgmrInstanceInfo_nodeCount;
typedef OgmrGraph CheckFieldType_OgmrInstanceInfo_graph;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrGraphEntryInfo) == 16, "sizeof(OgmrGraphEntryInfo) != 16");
_Static_assert(alignof(OgmrGraphEntryInfo) == 8, "alignof(OgmrGraphEntryInfo) != 8");
_Static_assert(offsetof(OgmrGraphEntryInfo, measureId) == 0, "offsetof(OgmrGraphEntryInfo, measureId) != 0");
_Static_assert(offsetof(OgmrGraphEntryInfo, topologyBandwidth) == 8, "offsetof(OgmrGraphEntryInfo, topologyBandwidth) != 8");
#endif
typedef OgmrMeasureId CheckFieldType_OgmrGraphEntryInfo_measureId;
typedef double CheckFieldType_OgmrGraphEntryInfo_topologyBandwidth;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrInChannelOpenInfo) == 56, "sizeof(OgmrInChannelOpenInfo) != 56");
_Static_assert(alignof(OgmrInChannelOpenInfo) == 8, "alignof(OgmrInChannelOpenInfo) != 8");
_Static_assert(offsetof(OgmrInChannelOpenInfo, channelId) == 0, "offsetof(OgmrInChannelOpenInfo, channelId) != 0");
_Static_assert(offsetof(OgmrInChannelOpenInfo, measureId) == 8, "offsetof(OgmrInChannelOpenInfo, measureId) != 8");
_Static_assert(offsetof(OgmrInChannelOpenInfo, entryIndex) == 12, "offsetof(OgmrInChannelOpenInfo, entryIndex) != 12");
_Static_assert(offsetof(OgmrInChannelOpenInfo, entryCount) == 16, "offsetof(OgmrInChannelOpenInfo, entryCount) != 16");
_Static_assert(offsetof(OgmrInChannelOpenInfo, topologyBandwidth) == 24, "offsetof(OgmrInChannelOpenInfo, topologyBandwidth) != 24");
_Static_assert(offsetof(OgmrInChannelOpenInfo, inLocus) == 32, "offsetof(OgmrInChannelOpenInfo, inLocus) != 32");
_Static_assert(offsetof(OgmrInChannelOpenInfo, sourceTag) == 48, "offsetof(OgmrInChannelOpenInfo, sourceTag) != 48");
#endif
typedef OgmrChannelId CheckFieldType_OgmrInChannelOpenInfo_channelId;
typedef OgmrMeasureId CheckFieldType_OgmrInChannelOpenInfo_measureId;
typedef uint32_t CheckFieldType_OgmrInChannelOpenInfo_entryIndex;
typedef uint32_t CheckFieldType_OgmrInChannelOpenInfo_entryCount;
typedef double CheckFieldType_OgmrInChannelOpenInfo_topologyBandwidth;
typedef OgmrBytesView CheckFieldType_OgmrInChannelOpenInfo_inLocus;
typedef uint64_t CheckFieldType_OgmrInChannelOpenInfo_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrInChannelStepInfo) == 72, "sizeof(OgmrInChannelStepInfo) != 72");
_Static_assert(alignof(OgmrInChannelStepInfo) == 8, "alignof(OgmrInChannelStepInfo) != 8");
_Static_assert(offsetof(OgmrInChannelStepInfo, channelId) == 0, "offsetof(OgmrInChannelStepInfo, channelId) != 0");
_Static_assert(offsetof(OgmrInChannelStepInfo, measureId) == 8, "offsetof(OgmrInChannelStepInfo, measureId) != 8");
_Static_assert(offsetof(OgmrInChannelStepInfo, dTau) == 16, "offsetof(OgmrInChannelStepInfo, dTau) != 16");
_Static_assert(offsetof(OgmrInChannelStepInfo, budget) == 24, "offsetof(OgmrInChannelStepInfo, budget) != 24");
_Static_assert(offsetof(OgmrInChannelStepInfo, inLocus) == 32, "offsetof(OgmrInChannelStepInfo, inLocus) != 32");
_Static_assert(offsetof(OgmrInChannelStepInfo, outLocus) == 48, "offsetof(OgmrInChannelStepInfo, outLocus) != 48");
_Static_assert(offsetof(OgmrInChannelStepInfo, sourceTag) == 64, "offsetof(OgmrInChannelStepInfo, sourceTag) != 64");
#endif
typedef OgmrChannelId CheckFieldType_OgmrInChannelStepInfo_channelId;
typedef OgmrMeasureId CheckFieldType_OgmrInChannelStepInfo_measureId;
typedef double CheckFieldType_OgmrInChannelStepInfo_dTau;
typedef double CheckFieldType_OgmrInChannelStepInfo_budget;
typedef OgmrBytesView CheckFieldType_OgmrInChannelStepInfo_inLocus;
typedef OgmrBytesView CheckFieldType_OgmrInChannelStepInfo_outLocus;
typedef uint64_t CheckFieldType_OgmrInChannelStepInfo_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrInChannelCloseInfo) == 56, "sizeof(OgmrInChannelCloseInfo) != 56");
_Static_assert(alignof(OgmrInChannelCloseInfo) == 8, "alignof(OgmrInChannelCloseInfo) != 8");
_Static_assert(offsetof(OgmrInChannelCloseInfo, channelId) == 0, "offsetof(OgmrInChannelCloseInfo, channelId) != 0");
_Static_assert(offsetof(OgmrInChannelCloseInfo, measureId) == 8, "offsetof(OgmrInChannelCloseInfo, measureId) != 8");
_Static_assert(offsetof(OgmrInChannelCloseInfo, reason) == 12, "offsetof(OgmrInChannelCloseInfo, reason) != 12");
_Static_assert(offsetof(OgmrInChannelCloseInfo, inLocus) == 16, "offsetof(OgmrInChannelCloseInfo, inLocus) != 16");
_Static_assert(offsetof(OgmrInChannelCloseInfo, outLocus) == 32, "offsetof(OgmrInChannelCloseInfo, outLocus) != 32");
_Static_assert(offsetof(OgmrInChannelCloseInfo, sourceTag) == 48, "offsetof(OgmrInChannelCloseInfo, sourceTag) != 48");
#endif
typedef OgmrChannelId CheckFieldType_OgmrInChannelCloseInfo_channelId;
typedef OgmrMeasureId CheckFieldType_OgmrInChannelCloseInfo_measureId;
typedef OgmrCloseReason CheckFieldType_OgmrInChannelCloseInfo_reason;
typedef OgmrBytesView CheckFieldType_OgmrInChannelCloseInfo_inLocus;
typedef OgmrBytesView CheckFieldType_OgmrInChannelCloseInfo_outLocus;
typedef uint64_t CheckFieldType_OgmrInChannelCloseInfo_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrOutChannelOpenInfo) == 64, "sizeof(OgmrOutChannelOpenInfo) != 64");
_Static_assert(alignof(OgmrOutChannelOpenInfo) == 8, "alignof(OgmrOutChannelOpenInfo) != 8");
_Static_assert(offsetof(OgmrOutChannelOpenInfo, channelId) == 0, "offsetof(OgmrOutChannelOpenInfo, channelId) != 0");
_Static_assert(offsetof(OgmrOutChannelOpenInfo, flowKind) == 8, "offsetof(OgmrOutChannelOpenInfo, flowKind) != 8");
_Static_assert(offsetof(OgmrOutChannelOpenInfo, measureId) == 12, "offsetof(OgmrOutChannelOpenInfo, measureId) != 12");
_Static_assert(offsetof(OgmrOutChannelOpenInfo, conceptId) == 16, "offsetof(OgmrOutChannelOpenInfo, conceptId) != 16");
_Static_assert(offsetof(OgmrOutChannelOpenInfo, paramCount) == 20, "offsetof(OgmrOutChannelOpenInfo, paramCount) != 20");
_Static_assert(offsetof(OgmrOutChannelOpenInfo, params) == 24, "offsetof(OgmrOutChannelOpenInfo, params) != 24");
_Static_assert(offsetof(OgmrOutChannelOpenInfo, topologyBandwidth) == 32, "offsetof(OgmrOutChannelOpenInfo, topologyBandwidth) != 32");
_Static_assert(offsetof(OgmrOutChannelOpenInfo, inLocus) == 40, "offsetof(OgmrOutChannelOpenInfo, inLocus) != 40");
_Static_assert(offsetof(OgmrOutChannelOpenInfo, sourceTag) == 56, "offsetof(OgmrOutChannelOpenInfo, sourceTag) != 56");
#endif
typedef OgmrChannelId CheckFieldType_OgmrOutChannelOpenInfo_channelId;
typedef OgmrFlowKind CheckFieldType_OgmrOutChannelOpenInfo_flowKind;
typedef OgmrMeasureId CheckFieldType_OgmrOutChannelOpenInfo_measureId;
typedef OgmrConceptId CheckFieldType_OgmrOutChannelOpenInfo_conceptId;
typedef uint32_t CheckFieldType_OgmrOutChannelOpenInfo_paramCount;
typedef const double* CheckFieldType_OgmrOutChannelOpenInfo_params;
typedef double CheckFieldType_OgmrOutChannelOpenInfo_topologyBandwidth;
typedef OgmrBytesView CheckFieldType_OgmrOutChannelOpenInfo_inLocus;
typedef uint64_t CheckFieldType_OgmrOutChannelOpenInfo_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrOutChannelPulseInfo) == 80, "sizeof(OgmrOutChannelPulseInfo) != 80");
_Static_assert(alignof(OgmrOutChannelPulseInfo) == 8, "alignof(OgmrOutChannelPulseInfo) != 8");
_Static_assert(offsetof(OgmrOutChannelPulseInfo, channelId) == 0, "offsetof(OgmrOutChannelPulseInfo, channelId) != 0");
_Static_assert(offsetof(OgmrOutChannelPulseInfo, measureId) == 8, "offsetof(OgmrOutChannelPulseInfo, measureId) != 8");
_Static_assert(offsetof(OgmrOutChannelPulseInfo, conceptId) == 12, "offsetof(OgmrOutChannelPulseInfo, conceptId) != 12");
_Static_assert(offsetof(OgmrOutChannelPulseInfo, paramCount) == 16, "offsetof(OgmrOutChannelPulseInfo, paramCount) != 16");
_Static_assert(offsetof(OgmrOutChannelPulseInfo, params) == 24, "offsetof(OgmrOutChannelPulseInfo, params) != 24");
_Static_assert(offsetof(OgmrOutChannelPulseInfo, budget) == 32, "offsetof(OgmrOutChannelPulseInfo, budget) != 32");
_Static_assert(offsetof(OgmrOutChannelPulseInfo, inLocus) == 40, "offsetof(OgmrOutChannelPulseInfo, inLocus) != 40");
_Static_assert(offsetof(OgmrOutChannelPulseInfo, outLocus) == 56, "offsetof(OgmrOutChannelPulseInfo, outLocus) != 56");
_Static_assert(offsetof(OgmrOutChannelPulseInfo, sourceTag) == 72, "offsetof(OgmrOutChannelPulseInfo, sourceTag) != 72");
#endif
typedef OgmrChannelId CheckFieldType_OgmrOutChannelPulseInfo_channelId;
typedef OgmrMeasureId CheckFieldType_OgmrOutChannelPulseInfo_measureId;
typedef OgmrConceptId CheckFieldType_OgmrOutChannelPulseInfo_conceptId;
typedef uint32_t CheckFieldType_OgmrOutChannelPulseInfo_paramCount;
typedef const double* CheckFieldType_OgmrOutChannelPulseInfo_params;
typedef double CheckFieldType_OgmrOutChannelPulseInfo_budget;
typedef OgmrBytesView CheckFieldType_OgmrOutChannelPulseInfo_inLocus;
typedef OgmrBytesView CheckFieldType_OgmrOutChannelPulseInfo_outLocus;
typedef uint64_t CheckFieldType_OgmrOutChannelPulseInfo_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrOutChannelStreamInfo) == 88, "sizeof(OgmrOutChannelStreamInfo) != 88");
_Static_assert(alignof(OgmrOutChannelStreamInfo) == 8, "alignof(OgmrOutChannelStreamInfo) != 8");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, channelId) == 0, "offsetof(OgmrOutChannelStreamInfo, channelId) != 0");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, measureId) == 8, "offsetof(OgmrOutChannelStreamInfo, measureId) != 8");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, conceptId) == 12, "offsetof(OgmrOutChannelStreamInfo, conceptId) != 12");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, paramCount) == 16, "offsetof(OgmrOutChannelStreamInfo, paramCount) != 16");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, params) == 24, "offsetof(OgmrOutChannelStreamInfo, params) != 24");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, dTau) == 32, "offsetof(OgmrOutChannelStreamInfo, dTau) != 32");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, budget) == 40, "offsetof(OgmrOutChannelStreamInfo, budget) != 40");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, inLocus) == 48, "offsetof(OgmrOutChannelStreamInfo, inLocus) != 48");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, outLocus) == 64, "offsetof(OgmrOutChannelStreamInfo, outLocus) != 64");
_Static_assert(offsetof(OgmrOutChannelStreamInfo, sourceTag) == 80, "offsetof(OgmrOutChannelStreamInfo, sourceTag) != 80");
#endif
typedef OgmrChannelId CheckFieldType_OgmrOutChannelStreamInfo_channelId;
typedef OgmrMeasureId CheckFieldType_OgmrOutChannelStreamInfo_measureId;
typedef OgmrConceptId CheckFieldType_OgmrOutChannelStreamInfo_conceptId;
typedef uint32_t CheckFieldType_OgmrOutChannelStreamInfo_paramCount;
typedef const double* CheckFieldType_OgmrOutChannelStreamInfo_params;
typedef double CheckFieldType_OgmrOutChannelStreamInfo_dTau;
typedef double CheckFieldType_OgmrOutChannelStreamInfo_budget;
typedef OgmrBytesView CheckFieldType_OgmrOutChannelStreamInfo_inLocus;
typedef OgmrBytesView CheckFieldType_OgmrOutChannelStreamInfo_outLocus;
typedef uint64_t CheckFieldType_OgmrOutChannelStreamInfo_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrOutChannelCloseInfo) == 72, "sizeof(OgmrOutChannelCloseInfo) != 72");
_Static_assert(alignof(OgmrOutChannelCloseInfo) == 8, "alignof(OgmrOutChannelCloseInfo) != 8");
_Static_assert(offsetof(OgmrOutChannelCloseInfo, channelId) == 0, "offsetof(OgmrOutChannelCloseInfo, channelId) != 0");
_Static_assert(offsetof(OgmrOutChannelCloseInfo, measureId) == 8, "offsetof(OgmrOutChannelCloseInfo, measureId) != 8");
_Static_assert(offsetof(OgmrOutChannelCloseInfo, conceptId) == 12, "offsetof(OgmrOutChannelCloseInfo, conceptId) != 12");
_Static_assert(offsetof(OgmrOutChannelCloseInfo, reason) == 16, "offsetof(OgmrOutChannelCloseInfo, reason) != 16");
_Static_assert(offsetof(OgmrOutChannelCloseInfo, paramCount) == 20, "offsetof(OgmrOutChannelCloseInfo, paramCount) != 20");
_Static_assert(offsetof(OgmrOutChannelCloseInfo, params) == 24, "offsetof(OgmrOutChannelCloseInfo, params) != 24");
_Static_assert(offsetof(OgmrOutChannelCloseInfo, inLocus) == 32, "offsetof(OgmrOutChannelCloseInfo, inLocus) != 32");
_Static_assert(offsetof(OgmrOutChannelCloseInfo, outLocus) == 48, "offsetof(OgmrOutChannelCloseInfo, outLocus) != 48");
_Static_assert(offsetof(OgmrOutChannelCloseInfo, sourceTag) == 64, "offsetof(OgmrOutChannelCloseInfo, sourceTag) != 64");
#endif
typedef OgmrChannelId CheckFieldType_OgmrOutChannelCloseInfo_channelId;
typedef OgmrMeasureId CheckFieldType_OgmrOutChannelCloseInfo_measureId;
typedef OgmrConceptId CheckFieldType_OgmrOutChannelCloseInfo_conceptId;
typedef OgmrCloseReason CheckFieldType_OgmrOutChannelCloseInfo_reason;
typedef uint32_t CheckFieldType_OgmrOutChannelCloseInfo_paramCount;
typedef const double* CheckFieldType_OgmrOutChannelCloseInfo_params;
typedef OgmrBytesView CheckFieldType_OgmrOutChannelCloseInfo_inLocus;
typedef OgmrBytesView CheckFieldType_OgmrOutChannelCloseInfo_outLocus;
typedef uint64_t CheckFieldType_OgmrOutChannelCloseInfo_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrLocusMergeEntry) == 24, "sizeof(OgmrLocusMergeEntry) != 24");
_Static_assert(alignof(OgmrLocusMergeEntry) == 8, "alignof(OgmrLocusMergeEntry) != 8");
_Static_assert(offsetof(OgmrLocusMergeEntry, locus) == 0, "offsetof(OgmrLocusMergeEntry, locus) != 0");
_Static_assert(offsetof(OgmrLocusMergeEntry, weight) == 16, "offsetof(OgmrLocusMergeEntry, weight) != 16");
#endif
typedef OgmrBytesView CheckFieldType_OgmrLocusMergeEntry_locus;
typedef double CheckFieldType_OgmrLocusMergeEntry_weight;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrDiagnostic) == 40, "sizeof(OgmrDiagnostic) != 40");
_Static_assert(alignof(OgmrDiagnostic) == 8, "alignof(OgmrDiagnostic) != 8");
_Static_assert(offsetof(OgmrDiagnostic, code) == 0, "offsetof(OgmrDiagnostic, code) != 0");
_Static_assert(offsetof(OgmrDiagnostic, channelId) == 8, "offsetof(OgmrDiagnostic, channelId) != 8");
_Static_assert(offsetof(OgmrDiagnostic, reported) == 16, "offsetof(OgmrDiagnostic, reported) != 16");
_Static_assert(offsetof(OgmrDiagnostic, clamped) == 24, "offsetof(OgmrDiagnostic, clamped) != 24");
_Static_assert(offsetof(OgmrDiagnostic, sourceTag) == 32, "offsetof(OgmrDiagnostic, sourceTag) != 32");
#endif
typedef OgmrDiagnosticCode CheckFieldType_OgmrDiagnostic_code;
typedef OgmrChannelId CheckFieldType_OgmrDiagnostic_channelId;
typedef double CheckFieldType_OgmrDiagnostic_reported;
typedef double CheckFieldType_OgmrDiagnostic_clamped;
typedef uint64_t CheckFieldType_OgmrDiagnostic_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrValidationError) == 40, "sizeof(OgmrValidationError) != 40");
_Static_assert(alignof(OgmrValidationError) == 8, "alignof(OgmrValidationError) != 8");
_Static_assert(offsetof(OgmrValidationError, code) == 0, "offsetof(OgmrValidationError, code) != 0");
_Static_assert(offsetof(OgmrValidationError, instanceId) == 4, "offsetof(OgmrValidationError, instanceId) != 4");
_Static_assert(offsetof(OgmrValidationError, nodeId) == 8, "offsetof(OgmrValidationError, nodeId) != 8");
_Static_assert(offsetof(OgmrValidationError, exitKind) == 12, "offsetof(OgmrValidationError, exitKind) != 12");
_Static_assert(offsetof(OgmrValidationError, measureId) == 16, "offsetof(OgmrValidationError, measureId) != 16");
_Static_assert(offsetof(OgmrValidationError, toMeasureId) == 20, "offsetof(OgmrValidationError, toMeasureId) != 20");
_Static_assert(offsetof(OgmrValidationError, conceptId) == 24, "offsetof(OgmrValidationError, conceptId) != 24");
_Static_assert(offsetof(OgmrValidationError, value) == 32, "offsetof(OgmrValidationError, value) != 32");
#endif
typedef OgmrValidationErrorCode CheckFieldType_OgmrValidationError_code;
typedef OgmrInstanceId CheckFieldType_OgmrValidationError_instanceId;
typedef OgmrNodeId CheckFieldType_OgmrValidationError_nodeId;
typedef OgmrExitKind CheckFieldType_OgmrValidationError_exitKind;
typedef OgmrMeasureId CheckFieldType_OgmrValidationError_measureId;
typedef OgmrMeasureId CheckFieldType_OgmrValidationError_toMeasureId;
typedef OgmrConceptId CheckFieldType_OgmrValidationError_conceptId;
typedef double CheckFieldType_OgmrValidationError_value;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrCancelResidualInfo) == 40, "sizeof(OgmrCancelResidualInfo) != 40");
_Static_assert(alignof(OgmrCancelResidualInfo) == 8, "alignof(OgmrCancelResidualInfo) != 8");
_Static_assert(offsetof(OgmrCancelResidualInfo, measureId) == 0, "offsetof(OgmrCancelResidualInfo, measureId) != 0");
_Static_assert(offsetof(OgmrCancelResidualInfo, amount) == 8, "offsetof(OgmrCancelResidualInfo, amount) != 8");
_Static_assert(offsetof(OgmrCancelResidualInfo, locus) == 16, "offsetof(OgmrCancelResidualInfo, locus) != 16");
_Static_assert(offsetof(OgmrCancelResidualInfo, sourceTag) == 32, "offsetof(OgmrCancelResidualInfo, sourceTag) != 32");
#endif
typedef OgmrMeasureId CheckFieldType_OgmrCancelResidualInfo_measureId;
typedef double CheckFieldType_OgmrCancelResidualInfo_amount;
typedef OgmrBytesView CheckFieldType_OgmrCancelResidualInfo_locus;
typedef uint64_t CheckFieldType_OgmrCancelResidualInfo_sourceTag;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrInHandler) == 24, "sizeof(OgmrInHandler) != 24");
_Static_assert(alignof(OgmrInHandler) == 8, "alignof(OgmrInHandler) != 8");
_Static_assert(offsetof(OgmrInHandler, open) == 0, "offsetof(OgmrInHandler, open) != 0");
_Static_assert(offsetof(OgmrInHandler, step) == 8, "offsetof(OgmrInHandler, step) != 8");
_Static_assert(offsetof(OgmrInHandler, close) == 16, "offsetof(OgmrInHandler, close) != 16");
#endif
typedef OgmrInChannelOpenFn CheckFieldType_OgmrInHandler_open;
typedef OgmrInChannelStepFn CheckFieldType_OgmrInHandler_step;
typedef OgmrInChannelCloseFn CheckFieldType_OgmrInHandler_close;

#if UINTPTR_MAX > 0xFFFFFFFFu
_Static_assert(sizeof(OgmrOutHandler) == 32, "sizeof(OgmrOutHandler) != 32");
_Static_assert(alignof(OgmrOutHandler) == 8, "alignof(OgmrOutHandler) != 8");
_Static_assert(offsetof(OgmrOutHandler, open) == 0, "offsetof(OgmrOutHandler, open) != 0");
_Static_assert(offsetof(OgmrOutHandler, pulse) == 8, "offsetof(OgmrOutHandler, pulse) != 8");
_Static_assert(offsetof(OgmrOutHandler, stream) == 16, "offsetof(OgmrOutHandler, stream) != 16");
_Static_assert(offsetof(OgmrOutHandler, close) == 24, "offsetof(OgmrOutHandler, close) != 24");
#endif
typedef OgmrOutChannelOpenFn CheckFieldType_OgmrOutHandler_open;
typedef OgmrOutChannelPulseFn CheckFieldType_OgmrOutHandler_pulse;
typedef OgmrOutChannelStreamFn CheckFieldType_OgmrOutHandler_stream;
typedef OgmrOutChannelCloseFn CheckFieldType_OgmrOutHandler_close;

/* Exact C11 typedef signature checks for all 15 callback function-pointer types */
typedef void* (OGMR_EXPECTED_CALL *CheckCb_OgmrAllocateFn)(void* userdata, size_t size, size_t alignment);
typedef void* (OGMR_EXPECTED_CALL *CheckCb_OgmrReallocateFn)(void* userdata, void* ptr, size_t oldSize, size_t newSize, size_t alignment);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrDeallocateFn)(void* userdata, void* ptr, size_t size, size_t alignment);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrInChannelOpenFn)(void* userdata, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext context);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrInChannelStepFn)(void* userdata, const OgmrInChannelStepInfo* info, OgmrInChannelContext context);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrInChannelCloseFn)(void* userdata, const OgmrInChannelCloseInfo* info);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrOutChannelOpenFn)(void* userdata, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext context);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrOutChannelPulseFn)(void* userdata, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext context);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrOutChannelStreamFn)(void* userdata, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext context);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrOutChannelCloseFn)(void* userdata, const OgmrOutChannelCloseInfo* info);
typedef OgmrBool (OGMR_EXPECTED_CALL *CheckCb_OgmrMergeLociFn)(void* userdata, uint32_t entryCount, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrDiagnosticFn)(void* userdata, const OgmrDiagnostic* diagnostic);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrCancelResidualFn)(void* userdata, const OgmrCancelResidualInfo* info);
typedef uint32_t (OGMR_EXPECTED_CALL *CheckCb_OgmrClassifyLocusFn)(void* userdata, OgmrBytesView locus);
typedef void (OGMR_EXPECTED_CALL *CheckCb_OgmrStringSinkFn)(void* userdata, OgmrStringView text);

/* Exact C11 function-pointer signature checks for all 89 exported C11 API functions */
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrContextCreate)(const OgmrContextDesc* desc, OgmrContext* outContext);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrContextAddRef)(OgmrContext context);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrContextRelease)(OgmrContext context);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderCreate)(OgmrContext context, OgmrLexiconBuilder* outBuilder);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderImport)(OgmrLexiconBuilder builder, OgmrLexicon sourceLexicon);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderAddMeasure)(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderAddConversion)(OgmrLexiconBuilder builder, OgmrMeasureId fromId, OgmrMeasureId toId, double rate, double loss);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderAddConcept)(OgmrLexiconBuilder builder, const OgmrConceptDesc* desc, OgmrConceptId* outConceptId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderLoadJson)(OgmrLexiconBuilder builder, uint32_t importCount, const OgmrLexicon* imports, OgmrStringView json, OgmrJsonError* outError);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderClear)(OgmrLexiconBuilder builder);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderBuild)(OgmrLexiconBuilder builder, OgmrLexicon* outLexicon);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderGetLastError)(OgmrLexiconBuilder builder, OgmrValidationError* outError);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconBuilderRelease)(OgmrLexiconBuilder builder);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconAddRef)(OgmrLexicon lexicon);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconRelease)(OgmrLexicon lexicon);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconFindMeasure)(OgmrLexicon lexicon, OgmrStringView name, OgmrMeasureId* outId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconFindConcept)(OgmrLexicon lexicon, OgmrStringView name, OgmrConceptId* outId);
typedef uint32_t (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconGetMeasureCount)(OgmrLexicon lexicon);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconGetMeasureAt)(OgmrLexicon lexicon, uint32_t index, OgmrMeasureInfo* outInfo);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconGetMeasureInfo)(OgmrLexicon lexicon, OgmrMeasureId id, OgmrMeasureInfo* outInfo);
typedef uint32_t (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconGetConceptCount)(OgmrLexicon lexicon);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconGetConceptAt)(OgmrLexicon lexicon, uint32_t index, OgmrConceptInfo* outInfo);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconGetConceptInfo)(OgmrLexicon lexicon, OgmrConceptId id, OgmrConceptInfo* outInfo);
typedef uint32_t (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconGetConversionCount)(OgmrLexicon lexicon);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconGetConversionAt)(OgmrLexicon lexicon, uint32_t index, OgmrConversionInfo* outInfo);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconGetConversionRoute)(OgmrLexicon lexicon, OgmrMeasureId fromId, OgmrMeasureId toId, OgmrConversionRoute* outRoute);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLexiconDumpJson)(OgmrLexicon lexicon, OgmrStringSinkFn sink, void* userdata);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderCreate)(OgmrLexicon lexicon, OgmrGraphBuilder* outBuilder);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderAddNode)(OgmrGraphBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderAddInstance)(OgmrGraphBuilder builder, OgmrGraph graph, OgmrInstanceId* outInstanceId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderGetInstanceNode)(OgmrGraphBuilder builder, OgmrInstanceId instanceId, OgmrNodeId graphNodeId, OgmrNodeId* outNodeId);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderAddChannel)(OgmrGraphBuilder builder, const OgmrChannelDesc* desc);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderLoadJson)(OgmrGraphBuilder builder, uint32_t graphCount, const OgmrNamedGraph* graphs, OgmrStringView json, OgmrJsonError* outError);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderClear)(OgmrGraphBuilder builder);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderBuild)(OgmrGraphBuilder builder, OgmrGraph* outGraph);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderGetLastError)(OgmrGraphBuilder builder, OgmrValidationError* outError);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphBuilderRelease)(OgmrGraphBuilder builder);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphAddRef)(OgmrGraph graph);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphRelease)(OgmrGraph graph);
typedef uint32_t (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetNodeCount)(OgmrGraph graph);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetNodeAt)(OgmrGraph graph, uint32_t index, OgmrNodeInfo* outInfo);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetNodeInfo)(OgmrGraph graph, OgmrNodeId nodeId, OgmrNodeInfo* outInfo);
typedef uint32_t (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetChannelCount)(OgmrGraph graph);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetChannelAt)(OgmrGraph graph, uint32_t index, OgmrChannelInfo* outInfo);
typedef uint32_t (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetInstanceCount)(OgmrGraph graph);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetInstanceAt)(OgmrGraph graph, uint32_t index, OgmrInstanceInfo* outInfo);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetInstanceInfo)(OgmrGraph graph, OgmrInstanceId instanceId, OgmrInstanceInfo* outInfo);
typedef uint32_t (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetEntryCount)(OgmrGraph graph);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphGetEntryAt)(OgmrGraph graph, uint32_t index, OgmrGraphEntryInfo* outInfo);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrGraphDumpJson)(OgmrGraph graph, OgmrStringSinkFn sink, void* userdata);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderCreate)(OgmrContext context, OgmrAdapterBuilder* outBuilder);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetInChannelOpen)(OgmrAdapterBuilder builder, OgmrInChannelOpenFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetInChannelStep)(OgmrAdapterBuilder builder, OgmrInChannelStepFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetInChannelClose)(OgmrAdapterBuilder builder, OgmrInChannelCloseFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetOutChannelOpen)(OgmrAdapterBuilder builder, OgmrOutChannelOpenFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetOutChannelPulse)(OgmrAdapterBuilder builder, OgmrOutChannelPulseFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetOutChannelStream)(OgmrAdapterBuilder builder, OgmrOutChannelStreamFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetOutChannelClose)(OgmrAdapterBuilder builder, OgmrOutChannelCloseFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetMergeLoci)(OgmrAdapterBuilder builder, OgmrMergeLociFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetDiagnostic)(OgmrAdapterBuilder builder, OgmrDiagnosticFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetCancelResidual)(OgmrAdapterBuilder builder, OgmrCancelResidualFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetStrictFlags)(OgmrAdapterBuilder builder, uint32_t strictFlags);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetUnhandledLocusPolicy)(OgmrAdapterBuilder builder, OgmrUnhandledLocusPolicy policy);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetClassifyLocus)(OgmrAdapterBuilder builder, OgmrClassifyLocusFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetInHandler)(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId, const OgmrInHandler* handler);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetOutHandler)(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId, OgmrConceptId conceptId, const OgmrOutHandler* handler);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderSetMergeLociForLocus)(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMergeLociFn fn);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderClear)(OgmrAdapterBuilder builder);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderBuild)(OgmrAdapterBuilder builder, OgmrAdapter* outAdapter);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterBuilderRelease)(OgmrAdapterBuilder builder);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterAddRef)(OgmrAdapter adapter);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterValidateGraph)(OgmrAdapter adapter, OgmrGraph graph, OgmrValidationError* outError);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrAdapterRelease)(OgmrAdapter adapter);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrChannelOpenContextSetBandwidth)(OgmrChannelOpenContext context, double bandwidth);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrChannelOpenContextSetOutLocus)(OgmrChannelOpenContext context, OgmrBytesView outLocus);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrChannelOpenContextClose)(OgmrChannelOpenContext context);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrInChannelContextSupply)(OgmrInChannelContext context, double amount);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrInChannelContextSetOutLocus)(OgmrInChannelContext context, OgmrBytesView outLocus);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrInChannelContextClose)(OgmrInChannelContext context);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrOutChannelContextConsume)(OgmrOutChannelContext context, double amount);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrOutChannelContextAddMatch)(OgmrOutChannelContext context, OgmrBytesView hitLocus, double gain);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrOutChannelContextSetOutLocus)(OgmrOutChannelContext context, OgmrBytesView outLocus);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrOutChannelContextClose)(OgmrOutChannelContext context);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrLocusSinkWrite)(OgmrLocusSink sink, OgmrBytesView locus);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrExecutionCreate)(OgmrGraph graph, OgmrAdapter adapter, const OgmrExecutionDesc* desc, OgmrExecution* outExecution);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrExecutionStep)(OgmrExecution execution, double dTau, void* userdata);
typedef OgmrStatus (OGMR_EXPECTED_CALL *CheckFn_ogmrExecutionCancel)(OgmrExecution execution, void* userdata);
typedef OgmrExecutionState (OGMR_EXPECTED_CALL *CheckFn_ogmrExecutionGetState)(OgmrExecution execution);
typedef void (OGMR_EXPECTED_CALL *CheckFn_ogmrExecutionRelease)(OgmrExecution execution);

typedef void (OGMR_EXPECTED_CALL *OgmrOpaqueFnPtr)(void);
size_t ogmr_abi_verify_signatures_and_link(void);
size_t ogmr_abi_verify_signatures_and_link(void) {
    volatile OgmrOpaqueFnPtr sink = (OgmrOpaqueFnPtr)0;
    size_t count = 0u;
    /* Exact opaque handle pointer-to-struct type checks (rejects uintptr_t, void*, or swapped handles) */
    { struct OgmrContextImpl** ph1 = (OgmrContext*)0; OgmrContext* ph2 = (struct OgmrContextImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrLexiconImpl** ph1 = (OgmrLexicon*)0; OgmrLexicon* ph2 = (struct OgmrLexiconImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrGraphImpl** ph1 = (OgmrGraph*)0; OgmrGraph* ph2 = (struct OgmrGraphImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrAdapterImpl** ph1 = (OgmrAdapter*)0; OgmrAdapter* ph2 = (struct OgmrAdapterImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrLexiconBuilderImpl** ph1 = (OgmrLexiconBuilder*)0; OgmrLexiconBuilder* ph2 = (struct OgmrLexiconBuilderImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrGraphBuilderImpl** ph1 = (OgmrGraphBuilder*)0; OgmrGraphBuilder* ph2 = (struct OgmrGraphBuilderImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrAdapterBuilderImpl** ph1 = (OgmrAdapterBuilder*)0; OgmrAdapterBuilder* ph2 = (struct OgmrAdapterBuilderImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrExecutionImpl** ph1 = (OgmrExecution*)0; OgmrExecution* ph2 = (struct OgmrExecutionImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrChannelOpenContextImpl** ph1 = (OgmrChannelOpenContext*)0; OgmrChannelOpenContext* ph2 = (struct OgmrChannelOpenContextImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrInChannelContextImpl** ph1 = (OgmrInChannelContext*)0; OgmrInChannelContext* ph2 = (struct OgmrInChannelContextImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrOutChannelContextImpl** ph1 = (OgmrOutChannelContext*)0; OgmrOutChannelContext* ph2 = (struct OgmrOutChannelContextImpl**)0; (void)ph1; (void)ph2; }
    { struct OgmrLocusSinkImpl** ph1 = (OgmrLocusSink*)0; OgmrLocusSink* ph2 = (struct OgmrLocusSinkImpl**)0; (void)ph1; (void)ph2; }
    /* Exact value-ID (uint32_t / uint64_t) and OgmrBool type checks (rejects signedness or width mismatch) */
    { uint32_t* pb1 = (OgmrBool*)0; OgmrBool* pb2 = (uint32_t*)0; (void)pb1; (void)pb2; }
    { uint32_t* pi1 = (OgmrMeasureId*)0; OgmrMeasureId* pi2 = (uint32_t*)0; (void)pi1; (void)pi2; }
    { uint32_t* pi1 = (OgmrConceptId*)0; OgmrConceptId* pi2 = (uint32_t*)0; (void)pi1; (void)pi2; }
    { uint32_t* pi1 = (OgmrNodeId*)0; OgmrNodeId* pi2 = (uint32_t*)0; (void)pi1; (void)pi2; }
    { uint32_t* pi1 = (OgmrInstanceId*)0; OgmrInstanceId* pi2 = (uint32_t*)0; (void)pi1; (void)pi2; }
    { uint64_t* pi1 = (OgmrChannelId*)0; OgmrChannelId* pi2 = (uint64_t*)0; (void)pi1; (void)pi2; }
    { CheckCb_OgmrAllocateFn* p1 = (OgmrAllocateFn*)0; OgmrAllocateFn* p2 = (CheckCb_OgmrAllocateFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrReallocateFn* p1 = (OgmrReallocateFn*)0; OgmrReallocateFn* p2 = (CheckCb_OgmrReallocateFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrDeallocateFn* p1 = (OgmrDeallocateFn*)0; OgmrDeallocateFn* p2 = (CheckCb_OgmrDeallocateFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrInChannelOpenFn* p1 = (OgmrInChannelOpenFn*)0; OgmrInChannelOpenFn* p2 = (CheckCb_OgmrInChannelOpenFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrInChannelStepFn* p1 = (OgmrInChannelStepFn*)0; OgmrInChannelStepFn* p2 = (CheckCb_OgmrInChannelStepFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrInChannelCloseFn* p1 = (OgmrInChannelCloseFn*)0; OgmrInChannelCloseFn* p2 = (CheckCb_OgmrInChannelCloseFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrOutChannelOpenFn* p1 = (OgmrOutChannelOpenFn*)0; OgmrOutChannelOpenFn* p2 = (CheckCb_OgmrOutChannelOpenFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrOutChannelPulseFn* p1 = (OgmrOutChannelPulseFn*)0; OgmrOutChannelPulseFn* p2 = (CheckCb_OgmrOutChannelPulseFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrOutChannelStreamFn* p1 = (OgmrOutChannelStreamFn*)0; OgmrOutChannelStreamFn* p2 = (CheckCb_OgmrOutChannelStreamFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrOutChannelCloseFn* p1 = (OgmrOutChannelCloseFn*)0; OgmrOutChannelCloseFn* p2 = (CheckCb_OgmrOutChannelCloseFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrMergeLociFn* p1 = (OgmrMergeLociFn*)0; OgmrMergeLociFn* p2 = (CheckCb_OgmrMergeLociFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrDiagnosticFn* p1 = (OgmrDiagnosticFn*)0; OgmrDiagnosticFn* p2 = (CheckCb_OgmrDiagnosticFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrCancelResidualFn* p1 = (OgmrCancelResidualFn*)0; OgmrCancelResidualFn* p2 = (CheckCb_OgmrCancelResidualFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrClassifyLocusFn* p1 = (OgmrClassifyLocusFn*)0; OgmrClassifyLocusFn* p2 = (CheckCb_OgmrClassifyLocusFn*)0; (void)p1; (void)p2; }
    { CheckCb_OgmrStringSinkFn* p1 = (OgmrStringSinkFn*)0; OgmrStringSinkFn* p2 = (CheckCb_OgmrStringSinkFn*)0; (void)p1; (void)p2; }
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
    { OgmrParamDesc dummy = {0};
        CheckFieldType_OgmrParamDesc_name* pf_name = &dummy.name; (void)pf_name;
        CheckFieldType_OgmrParamDesc_range* pf_range = &dummy.range; (void)pf_range;
    }
    { OgmrConceptDesc dummy = {0};
        CheckFieldType_OgmrConceptDesc_name* pf_name = &dummy.name; (void)pf_name;
        CheckFieldType_OgmrConceptDesc_allowedMeasureCount* pf_allowedMeasureCount = &dummy.allowedMeasureCount; (void)pf_allowedMeasureCount;
        CheckFieldType_OgmrConceptDesc_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrConceptDesc_allowedMeasures* pf_allowedMeasures = &dummy.allowedMeasures; (void)pf_allowedMeasures;
        CheckFieldType_OgmrConceptDesc_params* pf_params = &dummy.params; (void)pf_params;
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
    { OgmrNamedGraph dummy = {0};
        CheckFieldType_OgmrNamedGraph_name* pf_name = &dummy.name; (void)pf_name;
        CheckFieldType_OgmrNamedGraph_graph* pf_graph = &dummy.graph; (void)pf_graph;
    }
    { OgmrJsonError dummy = {0};
        CheckFieldType_OgmrJsonError_byteOffset* pf_byteOffset = &dummy.byteOffset; (void)pf_byteOffset;
        CheckFieldType_OgmrJsonError_line* pf_line = &dummy.line; (void)pf_line;
        CheckFieldType_OgmrJsonError_column* pf_column = &dummy.column; (void)pf_column;
        CheckFieldType_OgmrJsonError_code* pf_code = &dummy.code; (void)pf_code;
    }
    { OgmrExecutionDesc dummy = {0};
        CheckFieldType_OgmrExecutionDesc_initialLocus* pf_initialLocus = &dummy.initialLocus; (void)pf_initialLocus;
        CheckFieldType_OgmrExecutionDesc_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
        CheckFieldType_OgmrExecutionDesc_stepMode* pf_stepMode = &dummy.stepMode; (void)pf_stepMode;
    }
    { OgmrMeasureInfo dummy = {0};
        CheckFieldType_OgmrMeasureInfo_id* pf_id = &dummy.id; (void)pf_id;
        CheckFieldType_OgmrMeasureInfo_name* pf_name = &dummy.name; (void)pf_name;
    }
    { OgmrConceptInfo dummy = {0};
        CheckFieldType_OgmrConceptInfo_id* pf_id = &dummy.id; (void)pf_id;
        CheckFieldType_OgmrConceptInfo_allowedMeasureCount* pf_allowedMeasureCount = &dummy.allowedMeasureCount; (void)pf_allowedMeasureCount;
        CheckFieldType_OgmrConceptInfo_name* pf_name = &dummy.name; (void)pf_name;
        CheckFieldType_OgmrConceptInfo_allowedMeasures* pf_allowedMeasures = &dummy.allowedMeasures; (void)pf_allowedMeasures;
        CheckFieldType_OgmrConceptInfo_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrConceptInfo_params* pf_params = &dummy.params; (void)pf_params;
    }
    { OgmrConversionInfo dummy = {0};
        CheckFieldType_OgmrConversionInfo_fromMeasureId* pf_fromMeasureId = &dummy.fromMeasureId; (void)pf_fromMeasureId;
        CheckFieldType_OgmrConversionInfo_toMeasureId* pf_toMeasureId = &dummy.toMeasureId; (void)pf_toMeasureId;
        CheckFieldType_OgmrConversionInfo_rate* pf_rate = &dummy.rate; (void)pf_rate;
        CheckFieldType_OgmrConversionInfo_loss* pf_loss = &dummy.loss; (void)pf_loss;
    }
    { OgmrConversionRoute dummy = {0};
        CheckFieldType_OgmrConversionRoute_reachable* pf_reachable = &dummy.reachable; (void)pf_reachable;
        CheckFieldType_OgmrConversionRoute_hops* pf_hops = &dummy.hops; (void)pf_hops;
        CheckFieldType_OgmrConversionRoute_rate* pf_rate = &dummy.rate; (void)pf_rate;
        CheckFieldType_OgmrConversionRoute_retention* pf_retention = &dummy.retention; (void)pf_retention;
    }
    { OgmrNodeInfo dummy = {0};
        CheckFieldType_OgmrNodeInfo_id* pf_id = &dummy.id; (void)pf_id;
        CheckFieldType_OgmrNodeInfo_instanceId* pf_instanceId = &dummy.instanceId; (void)pf_instanceId;
        CheckFieldType_OgmrNodeInfo_sourceNodeId* pf_sourceNodeId = &dummy.sourceNodeId; (void)pf_sourceNodeId;
        CheckFieldType_OgmrNodeInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrNodeInfo_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrNodeInfo_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrNodeInfo_threshold* pf_threshold = &dummy.threshold; (void)pf_threshold;
        CheckFieldType_OgmrNodeInfo_leak* pf_leak = &dummy.leak; (void)pf_leak;
        CheckFieldType_OgmrNodeInfo_params* pf_params = &dummy.params; (void)pf_params;
    }
    { OgmrChannelInfo dummy = {0};
        CheckFieldType_OgmrChannelInfo_fromNodeId* pf_fromNodeId = &dummy.fromNodeId; (void)pf_fromNodeId;
        CheckFieldType_OgmrChannelInfo_toNodeId* pf_toNodeId = &dummy.toNodeId; (void)pf_toNodeId;
        CheckFieldType_OgmrChannelInfo_exitKind* pf_exitKind = &dummy.exitKind; (void)pf_exitKind;
        CheckFieldType_OgmrChannelInfo_instanceId* pf_instanceId = &dummy.instanceId; (void)pf_instanceId;
        CheckFieldType_OgmrChannelInfo_weight* pf_weight = &dummy.weight; (void)pf_weight;
        CheckFieldType_OgmrChannelInfo_bandwidth* pf_bandwidth = &dummy.bandwidth; (void)pf_bandwidth;
    }
    { OgmrInstanceInfo dummy = {0};
        CheckFieldType_OgmrInstanceInfo_id* pf_id = &dummy.id; (void)pf_id;
        CheckFieldType_OgmrInstanceInfo_firstNodeId* pf_firstNodeId = &dummy.firstNodeId; (void)pf_firstNodeId;
        CheckFieldType_OgmrInstanceInfo_nodeCount* pf_nodeCount = &dummy.nodeCount; (void)pf_nodeCount;
        CheckFieldType_OgmrInstanceInfo_graph* pf_graph = &dummy.graph; (void)pf_graph;
    }
    { OgmrGraphEntryInfo dummy = {0};
        CheckFieldType_OgmrGraphEntryInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrGraphEntryInfo_topologyBandwidth* pf_topologyBandwidth = &dummy.topologyBandwidth; (void)pf_topologyBandwidth;
    }
    { OgmrInChannelOpenInfo dummy = {0};
        CheckFieldType_OgmrInChannelOpenInfo_channelId* pf_channelId = &dummy.channelId; (void)pf_channelId;
        CheckFieldType_OgmrInChannelOpenInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrInChannelOpenInfo_entryIndex* pf_entryIndex = &dummy.entryIndex; (void)pf_entryIndex;
        CheckFieldType_OgmrInChannelOpenInfo_entryCount* pf_entryCount = &dummy.entryCount; (void)pf_entryCount;
        CheckFieldType_OgmrInChannelOpenInfo_topologyBandwidth* pf_topologyBandwidth = &dummy.topologyBandwidth; (void)pf_topologyBandwidth;
        CheckFieldType_OgmrInChannelOpenInfo_inLocus* pf_inLocus = &dummy.inLocus; (void)pf_inLocus;
        CheckFieldType_OgmrInChannelOpenInfo_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrInChannelStepInfo dummy = {0};
        CheckFieldType_OgmrInChannelStepInfo_channelId* pf_channelId = &dummy.channelId; (void)pf_channelId;
        CheckFieldType_OgmrInChannelStepInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrInChannelStepInfo_dTau* pf_dTau = &dummy.dTau; (void)pf_dTau;
        CheckFieldType_OgmrInChannelStepInfo_budget* pf_budget = &dummy.budget; (void)pf_budget;
        CheckFieldType_OgmrInChannelStepInfo_inLocus* pf_inLocus = &dummy.inLocus; (void)pf_inLocus;
        CheckFieldType_OgmrInChannelStepInfo_outLocus* pf_outLocus = &dummy.outLocus; (void)pf_outLocus;
        CheckFieldType_OgmrInChannelStepInfo_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrInChannelCloseInfo dummy = {0};
        CheckFieldType_OgmrInChannelCloseInfo_channelId* pf_channelId = &dummy.channelId; (void)pf_channelId;
        CheckFieldType_OgmrInChannelCloseInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrInChannelCloseInfo_reason* pf_reason = &dummy.reason; (void)pf_reason;
        CheckFieldType_OgmrInChannelCloseInfo_inLocus* pf_inLocus = &dummy.inLocus; (void)pf_inLocus;
        CheckFieldType_OgmrInChannelCloseInfo_outLocus* pf_outLocus = &dummy.outLocus; (void)pf_outLocus;
        CheckFieldType_OgmrInChannelCloseInfo_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrOutChannelOpenInfo dummy = {0};
        CheckFieldType_OgmrOutChannelOpenInfo_channelId* pf_channelId = &dummy.channelId; (void)pf_channelId;
        CheckFieldType_OgmrOutChannelOpenInfo_flowKind* pf_flowKind = &dummy.flowKind; (void)pf_flowKind;
        CheckFieldType_OgmrOutChannelOpenInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrOutChannelOpenInfo_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrOutChannelOpenInfo_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrOutChannelOpenInfo_params* pf_params = &dummy.params; (void)pf_params;
        CheckFieldType_OgmrOutChannelOpenInfo_topologyBandwidth* pf_topologyBandwidth = &dummy.topologyBandwidth; (void)pf_topologyBandwidth;
        CheckFieldType_OgmrOutChannelOpenInfo_inLocus* pf_inLocus = &dummy.inLocus; (void)pf_inLocus;
        CheckFieldType_OgmrOutChannelOpenInfo_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrOutChannelPulseInfo dummy = {0};
        CheckFieldType_OgmrOutChannelPulseInfo_channelId* pf_channelId = &dummy.channelId; (void)pf_channelId;
        CheckFieldType_OgmrOutChannelPulseInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrOutChannelPulseInfo_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrOutChannelPulseInfo_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrOutChannelPulseInfo_params* pf_params = &dummy.params; (void)pf_params;
        CheckFieldType_OgmrOutChannelPulseInfo_budget* pf_budget = &dummy.budget; (void)pf_budget;
        CheckFieldType_OgmrOutChannelPulseInfo_inLocus* pf_inLocus = &dummy.inLocus; (void)pf_inLocus;
        CheckFieldType_OgmrOutChannelPulseInfo_outLocus* pf_outLocus = &dummy.outLocus; (void)pf_outLocus;
        CheckFieldType_OgmrOutChannelPulseInfo_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrOutChannelStreamInfo dummy = {0};
        CheckFieldType_OgmrOutChannelStreamInfo_channelId* pf_channelId = &dummy.channelId; (void)pf_channelId;
        CheckFieldType_OgmrOutChannelStreamInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrOutChannelStreamInfo_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrOutChannelStreamInfo_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrOutChannelStreamInfo_params* pf_params = &dummy.params; (void)pf_params;
        CheckFieldType_OgmrOutChannelStreamInfo_dTau* pf_dTau = &dummy.dTau; (void)pf_dTau;
        CheckFieldType_OgmrOutChannelStreamInfo_budget* pf_budget = &dummy.budget; (void)pf_budget;
        CheckFieldType_OgmrOutChannelStreamInfo_inLocus* pf_inLocus = &dummy.inLocus; (void)pf_inLocus;
        CheckFieldType_OgmrOutChannelStreamInfo_outLocus* pf_outLocus = &dummy.outLocus; (void)pf_outLocus;
        CheckFieldType_OgmrOutChannelStreamInfo_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrOutChannelCloseInfo dummy = {0};
        CheckFieldType_OgmrOutChannelCloseInfo_channelId* pf_channelId = &dummy.channelId; (void)pf_channelId;
        CheckFieldType_OgmrOutChannelCloseInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrOutChannelCloseInfo_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrOutChannelCloseInfo_reason* pf_reason = &dummy.reason; (void)pf_reason;
        CheckFieldType_OgmrOutChannelCloseInfo_paramCount* pf_paramCount = &dummy.paramCount; (void)pf_paramCount;
        CheckFieldType_OgmrOutChannelCloseInfo_params* pf_params = &dummy.params; (void)pf_params;
        CheckFieldType_OgmrOutChannelCloseInfo_inLocus* pf_inLocus = &dummy.inLocus; (void)pf_inLocus;
        CheckFieldType_OgmrOutChannelCloseInfo_outLocus* pf_outLocus = &dummy.outLocus; (void)pf_outLocus;
        CheckFieldType_OgmrOutChannelCloseInfo_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrLocusMergeEntry dummy = {0};
        CheckFieldType_OgmrLocusMergeEntry_locus* pf_locus = &dummy.locus; (void)pf_locus;
        CheckFieldType_OgmrLocusMergeEntry_weight* pf_weight = &dummy.weight; (void)pf_weight;
    }
    { OgmrDiagnostic dummy = {0};
        CheckFieldType_OgmrDiagnostic_code* pf_code = &dummy.code; (void)pf_code;
        CheckFieldType_OgmrDiagnostic_channelId* pf_channelId = &dummy.channelId; (void)pf_channelId;
        CheckFieldType_OgmrDiagnostic_reported* pf_reported = &dummy.reported; (void)pf_reported;
        CheckFieldType_OgmrDiagnostic_clamped* pf_clamped = &dummy.clamped; (void)pf_clamped;
        CheckFieldType_OgmrDiagnostic_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrValidationError dummy = {0};
        CheckFieldType_OgmrValidationError_code* pf_code = &dummy.code; (void)pf_code;
        CheckFieldType_OgmrValidationError_instanceId* pf_instanceId = &dummy.instanceId; (void)pf_instanceId;
        CheckFieldType_OgmrValidationError_nodeId* pf_nodeId = &dummy.nodeId; (void)pf_nodeId;
        CheckFieldType_OgmrValidationError_exitKind* pf_exitKind = &dummy.exitKind; (void)pf_exitKind;
        CheckFieldType_OgmrValidationError_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrValidationError_toMeasureId* pf_toMeasureId = &dummy.toMeasureId; (void)pf_toMeasureId;
        CheckFieldType_OgmrValidationError_conceptId* pf_conceptId = &dummy.conceptId; (void)pf_conceptId;
        CheckFieldType_OgmrValidationError_value* pf_value = &dummy.value; (void)pf_value;
    }
    { OgmrCancelResidualInfo dummy = {0};
        CheckFieldType_OgmrCancelResidualInfo_measureId* pf_measureId = &dummy.measureId; (void)pf_measureId;
        CheckFieldType_OgmrCancelResidualInfo_amount* pf_amount = &dummy.amount; (void)pf_amount;
        CheckFieldType_OgmrCancelResidualInfo_locus* pf_locus = &dummy.locus; (void)pf_locus;
        CheckFieldType_OgmrCancelResidualInfo_sourceTag* pf_sourceTag = &dummy.sourceTag; (void)pf_sourceTag;
    }
    { OgmrInHandler dummy = {0};
        CheckFieldType_OgmrInHandler_open* pf_open = &dummy.open; (void)pf_open;
        CheckFieldType_OgmrInHandler_step* pf_step = &dummy.step; (void)pf_step;
        CheckFieldType_OgmrInHandler_close* pf_close = &dummy.close; (void)pf_close;
    }
    { OgmrOutHandler dummy = {0};
        CheckFieldType_OgmrOutHandler_open* pf_open = &dummy.open; (void)pf_open;
        CheckFieldType_OgmrOutHandler_pulse* pf_pulse = &dummy.pulse; (void)pf_pulse;
        CheckFieldType_OgmrOutHandler_stream* pf_stream = &dummy.stream; (void)pf_stream;
        CheckFieldType_OgmrOutHandler_close* pf_close = &dummy.close; (void)pf_close;
    }
    { CheckFn_ogmrContextCreate p_ogmrContextCreate = &ogmrContextCreate; sink = (OgmrOpaqueFnPtr)p_ogmrContextCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrContextAddRef p_ogmrContextAddRef = &ogmrContextAddRef; sink = (OgmrOpaqueFnPtr)p_ogmrContextAddRef; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrContextRelease p_ogmrContextRelease = &ogmrContextRelease; sink = (OgmrOpaqueFnPtr)p_ogmrContextRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderCreate p_ogmrLexiconBuilderCreate = &ogmrLexiconBuilderCreate; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderImport p_ogmrLexiconBuilderImport = &ogmrLexiconBuilderImport; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderImport; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderAddMeasure p_ogmrLexiconBuilderAddMeasure = &ogmrLexiconBuilderAddMeasure; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderAddMeasure; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderAddConversion p_ogmrLexiconBuilderAddConversion = &ogmrLexiconBuilderAddConversion; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderAddConversion; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderAddConcept p_ogmrLexiconBuilderAddConcept = &ogmrLexiconBuilderAddConcept; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderAddConcept; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderLoadJson p_ogmrLexiconBuilderLoadJson = &ogmrLexiconBuilderLoadJson; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderLoadJson; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderClear p_ogmrLexiconBuilderClear = &ogmrLexiconBuilderClear; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderClear; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderBuild p_ogmrLexiconBuilderBuild = &ogmrLexiconBuilderBuild; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderBuild; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderGetLastError p_ogmrLexiconBuilderGetLastError = &ogmrLexiconBuilderGetLastError; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderGetLastError; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconBuilderRelease p_ogmrLexiconBuilderRelease = &ogmrLexiconBuilderRelease; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconBuilderRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconAddRef p_ogmrLexiconAddRef = &ogmrLexiconAddRef; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconAddRef; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconRelease p_ogmrLexiconRelease = &ogmrLexiconRelease; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconFindMeasure p_ogmrLexiconFindMeasure = &ogmrLexiconFindMeasure; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconFindMeasure; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconFindConcept p_ogmrLexiconFindConcept = &ogmrLexiconFindConcept; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconFindConcept; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconGetMeasureCount p_ogmrLexiconGetMeasureCount = &ogmrLexiconGetMeasureCount; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconGetMeasureCount; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconGetMeasureAt p_ogmrLexiconGetMeasureAt = &ogmrLexiconGetMeasureAt; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconGetMeasureAt; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconGetMeasureInfo p_ogmrLexiconGetMeasureInfo = &ogmrLexiconGetMeasureInfo; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconGetMeasureInfo; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconGetConceptCount p_ogmrLexiconGetConceptCount = &ogmrLexiconGetConceptCount; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconGetConceptCount; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconGetConceptAt p_ogmrLexiconGetConceptAt = &ogmrLexiconGetConceptAt; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconGetConceptAt; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconGetConceptInfo p_ogmrLexiconGetConceptInfo = &ogmrLexiconGetConceptInfo; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconGetConceptInfo; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconGetConversionCount p_ogmrLexiconGetConversionCount = &ogmrLexiconGetConversionCount; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconGetConversionCount; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconGetConversionAt p_ogmrLexiconGetConversionAt = &ogmrLexiconGetConversionAt; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconGetConversionAt; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconGetConversionRoute p_ogmrLexiconGetConversionRoute = &ogmrLexiconGetConversionRoute; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconGetConversionRoute; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLexiconDumpJson p_ogmrLexiconDumpJson = &ogmrLexiconDumpJson; sink = (OgmrOpaqueFnPtr)p_ogmrLexiconDumpJson; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderCreate p_ogmrGraphBuilderCreate = &ogmrGraphBuilderCreate; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderAddNode p_ogmrGraphBuilderAddNode = &ogmrGraphBuilderAddNode; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderAddNode; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderAddInstance p_ogmrGraphBuilderAddInstance = &ogmrGraphBuilderAddInstance; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderAddInstance; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderGetInstanceNode p_ogmrGraphBuilderGetInstanceNode = &ogmrGraphBuilderGetInstanceNode; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderGetInstanceNode; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderAddChannel p_ogmrGraphBuilderAddChannel = &ogmrGraphBuilderAddChannel; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderAddChannel; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderLoadJson p_ogmrGraphBuilderLoadJson = &ogmrGraphBuilderLoadJson; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderLoadJson; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderClear p_ogmrGraphBuilderClear = &ogmrGraphBuilderClear; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderClear; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderBuild p_ogmrGraphBuilderBuild = &ogmrGraphBuilderBuild; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderBuild; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderGetLastError p_ogmrGraphBuilderGetLastError = &ogmrGraphBuilderGetLastError; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderGetLastError; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphBuilderRelease p_ogmrGraphBuilderRelease = &ogmrGraphBuilderRelease; sink = (OgmrOpaqueFnPtr)p_ogmrGraphBuilderRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphAddRef p_ogmrGraphAddRef = &ogmrGraphAddRef; sink = (OgmrOpaqueFnPtr)p_ogmrGraphAddRef; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphRelease p_ogmrGraphRelease = &ogmrGraphRelease; sink = (OgmrOpaqueFnPtr)p_ogmrGraphRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetNodeCount p_ogmrGraphGetNodeCount = &ogmrGraphGetNodeCount; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetNodeCount; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetNodeAt p_ogmrGraphGetNodeAt = &ogmrGraphGetNodeAt; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetNodeAt; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetNodeInfo p_ogmrGraphGetNodeInfo = &ogmrGraphGetNodeInfo; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetNodeInfo; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetChannelCount p_ogmrGraphGetChannelCount = &ogmrGraphGetChannelCount; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetChannelCount; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetChannelAt p_ogmrGraphGetChannelAt = &ogmrGraphGetChannelAt; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetChannelAt; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetInstanceCount p_ogmrGraphGetInstanceCount = &ogmrGraphGetInstanceCount; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetInstanceCount; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetInstanceAt p_ogmrGraphGetInstanceAt = &ogmrGraphGetInstanceAt; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetInstanceAt; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetInstanceInfo p_ogmrGraphGetInstanceInfo = &ogmrGraphGetInstanceInfo; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetInstanceInfo; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetEntryCount p_ogmrGraphGetEntryCount = &ogmrGraphGetEntryCount; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetEntryCount; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphGetEntryAt p_ogmrGraphGetEntryAt = &ogmrGraphGetEntryAt; sink = (OgmrOpaqueFnPtr)p_ogmrGraphGetEntryAt; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrGraphDumpJson p_ogmrGraphDumpJson = &ogmrGraphDumpJson; sink = (OgmrOpaqueFnPtr)p_ogmrGraphDumpJson; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderCreate p_ogmrAdapterBuilderCreate = &ogmrAdapterBuilderCreate; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetInChannelOpen p_ogmrAdapterBuilderSetInChannelOpen = &ogmrAdapterBuilderSetInChannelOpen; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetInChannelOpen; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetInChannelStep p_ogmrAdapterBuilderSetInChannelStep = &ogmrAdapterBuilderSetInChannelStep; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetInChannelStep; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetInChannelClose p_ogmrAdapterBuilderSetInChannelClose = &ogmrAdapterBuilderSetInChannelClose; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetInChannelClose; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetOutChannelOpen p_ogmrAdapterBuilderSetOutChannelOpen = &ogmrAdapterBuilderSetOutChannelOpen; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetOutChannelOpen; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetOutChannelPulse p_ogmrAdapterBuilderSetOutChannelPulse = &ogmrAdapterBuilderSetOutChannelPulse; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetOutChannelPulse; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetOutChannelStream p_ogmrAdapterBuilderSetOutChannelStream = &ogmrAdapterBuilderSetOutChannelStream; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetOutChannelStream; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetOutChannelClose p_ogmrAdapterBuilderSetOutChannelClose = &ogmrAdapterBuilderSetOutChannelClose; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetOutChannelClose; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetMergeLoci p_ogmrAdapterBuilderSetMergeLoci = &ogmrAdapterBuilderSetMergeLoci; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetMergeLoci; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetDiagnostic p_ogmrAdapterBuilderSetDiagnostic = &ogmrAdapterBuilderSetDiagnostic; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetDiagnostic; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetCancelResidual p_ogmrAdapterBuilderSetCancelResidual = &ogmrAdapterBuilderSetCancelResidual; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetCancelResidual; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetStrictFlags p_ogmrAdapterBuilderSetStrictFlags = &ogmrAdapterBuilderSetStrictFlags; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetStrictFlags; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetUnhandledLocusPolicy p_ogmrAdapterBuilderSetUnhandledLocusPolicy = &ogmrAdapterBuilderSetUnhandledLocusPolicy; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetUnhandledLocusPolicy; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetClassifyLocus p_ogmrAdapterBuilderSetClassifyLocus = &ogmrAdapterBuilderSetClassifyLocus; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetClassifyLocus; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetInHandler p_ogmrAdapterBuilderSetInHandler = &ogmrAdapterBuilderSetInHandler; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetInHandler; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetOutHandler p_ogmrAdapterBuilderSetOutHandler = &ogmrAdapterBuilderSetOutHandler; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetOutHandler; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderSetMergeLociForLocus p_ogmrAdapterBuilderSetMergeLociForLocus = &ogmrAdapterBuilderSetMergeLociForLocus; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderSetMergeLociForLocus; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderClear p_ogmrAdapterBuilderClear = &ogmrAdapterBuilderClear; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderClear; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderBuild p_ogmrAdapterBuilderBuild = &ogmrAdapterBuilderBuild; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderBuild; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterBuilderRelease p_ogmrAdapterBuilderRelease = &ogmrAdapterBuilderRelease; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterBuilderRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterAddRef p_ogmrAdapterAddRef = &ogmrAdapterAddRef; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterAddRef; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterValidateGraph p_ogmrAdapterValidateGraph = &ogmrAdapterValidateGraph; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterValidateGraph; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrAdapterRelease p_ogmrAdapterRelease = &ogmrAdapterRelease; sink = (OgmrOpaqueFnPtr)p_ogmrAdapterRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrChannelOpenContextSetBandwidth p_ogmrChannelOpenContextSetBandwidth = &ogmrChannelOpenContextSetBandwidth; sink = (OgmrOpaqueFnPtr)p_ogmrChannelOpenContextSetBandwidth; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrChannelOpenContextSetOutLocus p_ogmrChannelOpenContextSetOutLocus = &ogmrChannelOpenContextSetOutLocus; sink = (OgmrOpaqueFnPtr)p_ogmrChannelOpenContextSetOutLocus; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrChannelOpenContextClose p_ogmrChannelOpenContextClose = &ogmrChannelOpenContextClose; sink = (OgmrOpaqueFnPtr)p_ogmrChannelOpenContextClose; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrInChannelContextSupply p_ogmrInChannelContextSupply = &ogmrInChannelContextSupply; sink = (OgmrOpaqueFnPtr)p_ogmrInChannelContextSupply; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrInChannelContextSetOutLocus p_ogmrInChannelContextSetOutLocus = &ogmrInChannelContextSetOutLocus; sink = (OgmrOpaqueFnPtr)p_ogmrInChannelContextSetOutLocus; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrInChannelContextClose p_ogmrInChannelContextClose = &ogmrInChannelContextClose; sink = (OgmrOpaqueFnPtr)p_ogmrInChannelContextClose; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrOutChannelContextConsume p_ogmrOutChannelContextConsume = &ogmrOutChannelContextConsume; sink = (OgmrOpaqueFnPtr)p_ogmrOutChannelContextConsume; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrOutChannelContextAddMatch p_ogmrOutChannelContextAddMatch = &ogmrOutChannelContextAddMatch; sink = (OgmrOpaqueFnPtr)p_ogmrOutChannelContextAddMatch; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrOutChannelContextSetOutLocus p_ogmrOutChannelContextSetOutLocus = &ogmrOutChannelContextSetOutLocus; sink = (OgmrOpaqueFnPtr)p_ogmrOutChannelContextSetOutLocus; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrOutChannelContextClose p_ogmrOutChannelContextClose = &ogmrOutChannelContextClose; sink = (OgmrOpaqueFnPtr)p_ogmrOutChannelContextClose; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrLocusSinkWrite p_ogmrLocusSinkWrite = &ogmrLocusSinkWrite; sink = (OgmrOpaqueFnPtr)p_ogmrLocusSinkWrite; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrExecutionCreate p_ogmrExecutionCreate = &ogmrExecutionCreate; sink = (OgmrOpaqueFnPtr)p_ogmrExecutionCreate; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrExecutionStep p_ogmrExecutionStep = &ogmrExecutionStep; sink = (OgmrOpaqueFnPtr)p_ogmrExecutionStep; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrExecutionCancel p_ogmrExecutionCancel = &ogmrExecutionCancel; sink = (OgmrOpaqueFnPtr)p_ogmrExecutionCancel; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrExecutionGetState p_ogmrExecutionGetState = &ogmrExecutionGetState; sink = (OgmrOpaqueFnPtr)p_ogmrExecutionGetState; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    { CheckFn_ogmrExecutionRelease p_ogmrExecutionRelease = &ogmrExecutionRelease; sink = (OgmrOpaqueFnPtr)p_ogmrExecutionRelease; count += (sink != (OgmrOpaqueFnPtr)0) ? 1u : 0u; }
    return count;
}
