/* AUTO-GENERATED FROM LEAN 4 (formal/OGMR/Bindings/AbiSpec.lean via ogmr_spec_gen) -- DO NOT EDIT MANUALLY */
/* OGMR Core C11 ABI -- v1.0.0 (Spec v1.0) */
/*
 * Normative specification: see spec/c-api.md (and spec/interface.md, spec/runtime.md, spec/theory.md).
 * Key host integration invariants:
 *  - Natural platform struct packing is REQUIRED (do not include under #pragma pack(1)).
 *  - Output pointers (*out*) are cleared/zeroed on entry; all ogmr*AddRef(NULL) and
 *    ogmr*Release(NULL) calls are safe no-ops.
 *  - Custom OgmrAllocator (if non-NULL) requires all 3 callbacks; alignment is a non-zero power of 2;
 *    reallocate must leave ptr untouched on NULL failure; allocator.userdata must outlive OgmrContext
 *    and every derived Lexicon, Pattern, Graph, Adapter, Builder, and Execution.
 *  - Shared immutable handles (OgmrContext, OgmrLexicon, OgmrPattern, OgmrGraph, OgmrAdapter) are
 *    thread-safe for concurrent reads with order-independent atomic refcounting; OgmrAdapter is
 *    stateless and receives per-call world userdata on ogmrExecutionStep / ogmrExecutionCancel.
 *  - Single-owner mutable builders and each OgmrExecution require external synchronization;
 *    non-reentrancy is enforced per OgmrExecution (and per builder during allocator callbacks).
 *  - Scoped tokens (OgmrChannelOpenContext, OgmrInChannelContext, OgmrOutChannelContext, OgmrLocusSink) are valid only
 *    during their enclosing callback (OgmrOutChannelContext is NULL on read-only OUT(NONE) calls).
 *  - Callback payload pointers and their embedded views (inLocus, outLocus, params, entries) are
 *    borrowed only for the duration of the enclosing callback.
 */

#ifndef OGMR_H
#define OGMR_H

#include <stddef.h>
#include <stdint.h>

/* ========================================================================= */
/* 1. ABI Export, Calling Convention & Version                               */
/* ========================================================================= */

#define OGMR_VERSION_MAJOR 1u
#define OGMR_VERSION_MINOR 0u
#define OGMR_VERSION_PATCH 0u

#define OGMR_MAKE_VERSION(major, minor, patch) \
    ((((uint32_t)(major) & 0x3FFu) << 22) | (((uint32_t)(minor) & 0x3FFu) << 12) | ((uint32_t)(patch) & 0xFFFu))

#define OGMR_VERSION \
    OGMR_MAKE_VERSION(OGMR_VERSION_MAJOR, OGMR_VERSION_MINOR, OGMR_VERSION_PATCH)

#ifndef OGMR_API
#  if defined(OGMR_STATIC)
#    define OGMR_API
#  elif defined(_WIN32) || defined(__CYGWIN__)
#    if defined(OGMR_EXPORTS)
#      define OGMR_API __declspec(dllexport)
#    else
#      define OGMR_API __declspec(dllimport)
#    endif
#  elif (defined(__GNUC__) && __GNUC__ >= 4) || defined(__clang__)
#    define OGMR_API __attribute__((visibility("default")))
#  else
#    define OGMR_API
#  endif
#endif

#ifndef OGMR_CALL
#  if defined(_WIN32) || defined(__CYGWIN__)
#    define OGMR_CALL __cdecl
#  else
#    define OGMR_CALL
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================= */
/* 2. Fundamental Value Types & Sentinels                                    */
/* ========================================================================= */

typedef uint32_t OgmrBool;
#define OGMR_FALSE ((OgmrBool)0u)
#define OGMR_TRUE  ((OgmrBool)1u)
#define OGMR_STRLEN SIZE_MAX

/* Context-global monotonic measure identifier (0 = OGMR_MEASURE_ID_NONE). */
typedef uint32_t OgmrMeasureId;
#define OGMR_MEASURE_ID_NONE ((OgmrMeasureId)0u)
/* Context-global monotonic concept identifier (0 = OGMR_CONCEPT_ID_NONE). */
typedef uint32_t OgmrConceptId;
#define OGMR_CONCEPT_ID_NONE ((OgmrConceptId)0u)
/* 1-based local node identifier within an OgmrPattern (0 = OGMR_NODE_ID_NONE). */
typedef uint32_t OgmrNodeId;
#define OGMR_NODE_ID_NONE ((OgmrNodeId)0u)
/* 1-based local instance identifier within an OgmrGraphBuilder (0 = OGMR_INSTANCE_ID_NONE). */
typedef uint32_t OgmrInstanceId;
#define OGMR_INSTANCE_ID_NONE ((OgmrInstanceId)0u)
/* 1-based monotonic per-Execution channel correlation key (0 = OGMR_CHANNEL_ID_NONE). */
typedef uint64_t OgmrChannelId;
#define OGMR_CHANNEL_ID_NONE ((OgmrChannelId)0ull)

/* ========================================================================= */
/* 3. Opaque Handles (14)                                                   */
/* ========================================================================= */

/* --- Shared Immutable & Root --- */

/* Root handle owning allocator policy, activation and precision settings, and Context-global
 * Measure/Concept ID allocation.
 */
typedef struct OgmrContextImpl* OgmrContext;
/* Compiled immutable arbitrage-free lexicon with precomputed canonical optimal conversion
 * routes, supporting read-only queries and canonical JSON export.
 */
typedef struct OgmrLexiconImpl* OgmrLexicon;
/* Compiled immutable reusable subgraph G = (V, E) for composition in OgmrGraphBuilder,
 * supporting read-only queries and canonical JSON export.
 */
typedef struct OgmrPatternImpl* OgmrPattern;
/* Compiled immutable executable graph (requires >= 1 automatic IN entry), supporting
 * read-only entry inspection.
 */
typedef struct OgmrGraphImpl* OgmrGraph;
/* Stateless immutable callback dispatch table reusable across Executions and worlds; world
 * userdata is supplied per Step/Cancel call.
 */
typedef struct OgmrAdapterImpl* OgmrAdapter;

/* --- Single-Owner Mutable --- */

/* Lexicon builder supporting atomic diamond import, atomic LoadJson, Clear reuse, and
 * intact-across-Build editing.
 */
typedef struct OgmrLexiconBuilderImpl* OgmrLexiconBuilder;
/* Pattern builder supporting atomic LoadJson, Clear reuse, and compilation to OgmrPattern or
 * directly to OgmrGraph.
 */
typedef struct OgmrPatternBuilderImpl* OgmrPatternBuilder;
/* Graph composition builder supporting multi-instance wiring, atomic LoadJson, Clear reuse,
 * and compilation into OgmrGraph.
 */
typedef struct OgmrGraphBuilderImpl* OgmrGraphBuilder;
/* Stateless adapter builder supporting callback setters, Clear reuse, and
 * intact-across-Build compilation into OgmrAdapter.
 */
typedef struct OgmrAdapterBuilderImpl* OgmrAdapterBuilder;
/* Execution instance receiving per-call world userdata on Step/Cancel, with callback-free
 * Create/Release and per-Execution non-reentrancy.
 */
typedef struct OgmrExecutionImpl* OgmrExecution;

/* --- Scoped Callback Tokens --- */

/* Stack-frame-scoped non-owning token valid only during an active inChannelOpen or
 * outChannelOpen callback.
 */
typedef struct OgmrChannelOpenContextImpl* OgmrChannelOpenContext;
/* Stack-frame-scoped non-owning token valid only during an active inChannelStep callback. */
typedef struct OgmrInChannelContextImpl* OgmrInChannelContext;
/* Stack-frame-scoped non-owning token valid only during an active outChannelPulse or
 * outChannelStream callback on OUT(concept) (NULL on read-only OUT(NONE)).
 */
typedef struct OgmrOutChannelContextImpl* OgmrOutChannelContext;
/* Stack-frame-scoped non-owning write sink valid only during an active mergeLoci callback. */
typedef struct OgmrLocusSinkImpl* OgmrLocusSink;

/* ========================================================================= */
/* 4. Enumerations (8 *_FORCE32 4-Byte Enums)                                */
/* ========================================================================= */

/* Uniform C11 status codes across authoring, JSON interchange, read-only query, scoped
 * callback, and execution APIs.
 */
typedef enum OgmrStatus {
    /* Operation succeeded. */
    OGMR_STATUS_OK = 0,
    /* NULL required pointer, empty name, NaN/invalid float, invalid range/whitelist/arity,
     * out-of-bounds index, bandwidth < 0.0, negative/non-finite dTau, cross-Context asset or
     * live foreign callback token, or 0 sentinel ID.
     */
    OGMR_STATUS_INVALID_ARGUMENT = 1,
    /* Expired callback token (regardless of former Context) or terminal Execution
     * (FINISHED/CANCELLED).
     */
    OGMR_STATUS_INVALID_STATE = 2,
    /* Lexicon arbitrage cycle, sub-Markov weight sum > 1, unreachable measure conversion,
     * non-contractive zero-latency cycle, missing automatic IN entry, missing required
     * Adapter callback, or malformed/invalid JSON payload.
     */
    OGMR_STATUS_VALIDATION_FAILED = 3,
    /* Duplicate measure/concept name within a Lexicon namespace or conflicting distinct-ID
     * name collision during atomic Import.
     */
    OGMR_STATUS_ALREADY_EXISTS = 4,
    /* Execution call targeting an Execution executing an Adapter callback, or same-thread
     * allocator callback reentry into a mutable builder.
     */
    OGMR_STATUS_REENTRANT_CALL = 5,
    /* Unknown non-zero measure/concept/node/instance ID or absent symbol name in read-only
     * lookup queries.
     */
    OGMR_STATUS_NOT_FOUND = 6,
    /* Memory allocation failed (allocator returned NULL). */
    OGMR_STATUS_OUT_OF_MEMORY = 7,
    OGMR_STATUS_FORCE32 = 0x7FFFFFFF
} OgmrStatus;

/* Outgoing edge exit discipline on pattern channels and graph composition channels. */
typedef enum OgmrExitKind {
    /* Outgoing edge from an internal node without a concept (conceptId == 0). */
    OGMR_EXIT_KIND_NONE = 0,
    /* Static pre-split FLOW edge from a world-action node (conceptId != 0), sliced from dq
     * (capped by Q and remaining per-tick B_eff * dTau).
     */
    OGMR_EXIT_KIND_FLOW = 1,
    /* Objective contact/target coupling MATCH edge from a world-action node. */
    OGMR_EXIT_KIND_MATCH = 2,
    /* Residual complement REST edge from a world-action node. */
    OGMR_EXIT_KIND_REST = 3,
    OGMR_EXIT_KIND_FORCE32 = 0x7FFFFFFF
} OgmrExitKind;

/* Intra-step LIF threshold-crossing timing mode. */
typedef enum OgmrStepMode {
    /* Single-step Refill-Then-Slice execution with uniform start-of-step LIF decay. */
    OGMR_STEP_MODE_FIXED = 0,
    /* Splits intra-step LIF threshold crossings at tau0 and propagates remaining step time
     * (dTau - tau0) downstream (exact linear crossing for leak == 0.0; analytical
     * exponential crossing for leak > 0.0).
     */
    OGMR_STEP_MODE_EXACT_SUBSTEP = 1,
    OGMR_STEP_MODE_FORCE32 = 0x7FFFFFFF
} OgmrStepMode;

/* Lifecycle state of an OgmrExecution (0 = FINISHED for zero-initialized safety). */
typedef enum OgmrExecutionState {
    /* Naturally drained terminal state with no remaining buffered or in-flight measure (also
     * returned for NULL).
     */
    OGMR_EXECUTION_STATE_FINISHED = 0,
    /* Live execution accepting ogmrExecutionStep and ogmrExecutionCancel. */
    OGMR_EXECUTION_STATE_ACTIVE = 1,
    /* Explicitly cancelled via ogmrExecutionCancel. */
    OGMR_EXECUTION_STATE_CANCELLED = 2,
    OGMR_EXECUTION_STATE_FORCE32 = 0x7FFFFFFF
} OgmrExecutionState;

/* Graph-derived delivery regime reported to outChannelOpen for OUT(concept) channels. */
typedef enum OgmrFlowKind {
    /* Continuous stream arriving from an IN entry, finite-bandwidth internal pipe, or
     * streaming FLOW exit.
     */
    OGMR_FLOW_KIND_CONTINUOUS = 0,
    /* Discrete quantum arriving from a .lif threshold firing or an unsealing OUT channel
     * close.
     */
    OGMR_FLOW_KIND_PULSE = 1,
    OGMR_FLOW_KIND_FORCE32 = 0x7FFFFFFF
} OgmrFlowKind;

/* Cause reported in inChannelClose / outChannelClose for every opened boundary channel
 * teardown.
 */
typedef enum OgmrCloseReason {
    /* Natural measure depletion, instantaneous pulse settlement, or quiescent Execution
     * drain.
     */
    OGMR_CLOSE_REASON_DEPLETED = 0,
    /* Explicitly closed by Adapter via ogmrChannelOpenContextClose,
     * ogmrInChannelContextClose, or ogmrOutChannelContextClose (in outChannelStream).
     */
    OGMR_CLOSE_REASON_BY_WORLD = 1,
    /* Host invoked ogmrExecutionCancel. */
    OGMR_CLOSE_REASON_CANCELLED = 2,
    OGMR_CLOSE_REASON_FORCE32 = 0x7FFFFFFF
} OgmrCloseReason;

/* Runtime clamping and activation-budget diagnostic codes. */
typedef enum OgmrDiagnosticCode {
    /* Sentinel / no diagnostic. */
    OGMR_DIAGNOSTIC_CODE_NONE = 0,
    /* inChannelOpen or outChannelOpen bandwidth was NaN, -INFINITY, or < 0.0; clamped to 0.0
     * (sealed hold).
     */
    OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED = 1,
    /* inChannelStep supplied amount was NaN, +-INFINITY, < 0.0, or > budget; clamped to
     * [0.0, budget].
     */
    OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED = 2,
    /* outChannelPulse or outChannelStream consumed amount was NaN, +-INFINITY, < 0.0, or >
     * budget; clamped to [0.0, budget].
     */
    OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED = 3,
    /* Sum of step ogmrOutChannelContextAddMatch gains exceeded 1.0; normalized
     * proportionally preserving pairwise ratios.
     */
    OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED = 4,
    /* Reached maxActivationsPerStep with unfinished ready wave work remaining; deferred work
     * preserved for next step.
     */
    OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT = 5,
    OGMR_DIAGNOSTIC_CODE_FORCE32 = 0x7FFFFFFF
} OgmrDiagnosticCode;

/* Structured error codes reported in OgmrJsonError by builder LoadJson operations. */
typedef enum OgmrJsonErrorCode {
    /* No error (zero-initialized sentinel). */
    OGMR_JSON_ERROR_NONE = 0,
    /* RFC-8259 lexical or syntactic JSON parse error. */
    OGMR_JSON_ERROR_SYNTAX = 1,
    /* JSON value has an unexpected structural or primitive type. */
    OGMR_JSON_ERROR_SCHEMA_TYPE = 2,
    /* Required JSON object field or non-inheritable measure/parameter is missing. */
    OGMR_JSON_ERROR_MISSING_FIELD = 3,
    /* Unrecognized JSON object field or unknown named concept parameter. */
    OGMR_JSON_ERROR_UNKNOWN_FIELD = 4,
    /* Unknown measure, concept, pattern, instance, or node index/name reference. */
    OGMR_JSON_ERROR_UNRESOLVED_REF = 5,
    /* Duplicate measure, concept, whitelist entry, parameter, local node, or instance name. */
    OGMR_JSON_ERROR_DUPLICATE_NAME = 6,
    /* Empty name, invalid range, non-finite scalar, weight outside [0, 1], bandwidth < 0, or
     * negative threshold/leak.
     */
    OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE = 7,
    /* Semantic graph/lexicon invariant violation (e.g., parameter count mismatch,
     * incompatible exitKind, or static validation failure).
     */
    OGMR_JSON_ERROR_VALIDATION_FAILED = 8,
    OGMR_JSON_ERROR_FORCE32 = 0x7FFFFFFF
} OgmrJsonErrorCode;

/* ========================================================================= */
/* 5. Callback Typedefs (13) & Standard-Layout Structs (29)                   */
/* ========================================================================= */

typedef struct OgmrBytesView OgmrBytesView;
typedef struct OgmrStringView OgmrStringView;
typedef struct OgmrRange OgmrRange;
typedef struct OgmrAllocator OgmrAllocator;
typedef struct OgmrContextDesc OgmrContextDesc;
typedef struct OgmrParamDesc OgmrParamDesc;
typedef struct OgmrConceptDesc OgmrConceptDesc;
typedef struct OgmrNodeDesc OgmrNodeDesc;
typedef struct OgmrChannelDesc OgmrChannelDesc;
typedef struct OgmrGraphChannelDesc OgmrGraphChannelDesc;
typedef struct OgmrNamedPattern OgmrNamedPattern;
typedef struct OgmrJsonError OgmrJsonError;
typedef struct OgmrExecutionDesc OgmrExecutionDesc;
typedef struct OgmrMeasureInfo OgmrMeasureInfo;
typedef struct OgmrConceptInfo OgmrConceptInfo;
typedef struct OgmrConversionInfo OgmrConversionInfo;
typedef struct OgmrConversionRoute OgmrConversionRoute;
typedef struct OgmrNodeInfo OgmrNodeInfo;
typedef struct OgmrChannelInfo OgmrChannelInfo;
typedef struct OgmrGraphEntryInfo OgmrGraphEntryInfo;
typedef struct OgmrInChannelOpenInfo OgmrInChannelOpenInfo;
typedef struct OgmrInChannelStepInfo OgmrInChannelStepInfo;
typedef struct OgmrInChannelCloseInfo OgmrInChannelCloseInfo;
typedef struct OgmrOutChannelOpenInfo OgmrOutChannelOpenInfo;
typedef struct OgmrOutChannelPulseInfo OgmrOutChannelPulseInfo;
typedef struct OgmrOutChannelStreamInfo OgmrOutChannelStreamInfo;
typedef struct OgmrOutChannelCloseInfo OgmrOutChannelCloseInfo;
typedef struct OgmrLocusMergeEntry OgmrLocusMergeEntry;
typedef struct OgmrDiagnostic OgmrDiagnostic;

typedef void* (OGMR_CALL *OgmrAllocateFn)(void* userdata, size_t size, size_t alignment);
typedef void* (OGMR_CALL *OgmrReallocateFn)(void* userdata, void* ptr, size_t oldSize, size_t newSize, size_t alignment);
typedef void (OGMR_CALL *OgmrDeallocateFn)(void* userdata, void* ptr, size_t size, size_t alignment);
typedef void (OGMR_CALL *OgmrInChannelOpenFn)(void* userdata, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext context);
typedef void (OGMR_CALL *OgmrInChannelStepFn)(void* userdata, const OgmrInChannelStepInfo* info, OgmrInChannelContext context);
typedef void (OGMR_CALL *OgmrInChannelCloseFn)(void* userdata, const OgmrInChannelCloseInfo* info);
typedef void (OGMR_CALL *OgmrOutChannelOpenFn)(void* userdata, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext context);
typedef void (OGMR_CALL *OgmrOutChannelPulseFn)(void* userdata, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext context);
typedef void (OGMR_CALL *OgmrOutChannelStreamFn)(void* userdata, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext context);
typedef void (OGMR_CALL *OgmrOutChannelCloseFn)(void* userdata, const OgmrOutChannelCloseInfo* info);
typedef OgmrBool (OGMR_CALL *OgmrMergeLociFn)(void* userdata, uint32_t entryCount, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink);
typedef void (OGMR_CALL *OgmrDiagnosticFn)(void* userdata, const OgmrDiagnostic* diagnostic);
typedef void (OGMR_CALL *OgmrStringSinkFn)(void* userdata, OgmrStringView text);

/* Non-owning opaque byte slice representing a world locus (16-byte aligned when non-empty
 * from Core).
 */
struct OgmrBytesView {
    /* Pointer to bytes (NULL permitted iff size == 0). */
    const void* data;
    /* Byte length. */
    size_t size;
};

/* Non-owning UTF-8 byte slice (pass OGMR_STRLEN for NUL-terminated C strings). */
struct OgmrStringView {
    /* UTF-8 byte pointer (NULL permitted iff length == 0). */
    const char* data;
    /* UTF-8 byte count (not codepoints) or OGMR_STRLEN. */
    size_t length;
};

/* Closed non-empty real interval [min, max] allowing -INFINITY and +INFINITY unbounded
 * endpoints.
 */
struct OgmrRange {
    /* Lower bound (not NaN, not +INFINITY, min <= max). */
    double min;
    /* Upper bound (not NaN, not -INFINITY, min <= max). */
    double max;
};

/* Optional custom aligned memory allocator (copied by value into OgmrContext). */
struct OgmrAllocator {
    /* Opaque allocator context (must outlive OgmrContext and all derived objects). */
    void* userdata;
    /* Required aligned allocation callback. */
    OgmrAllocateFn allocate;
    /* Required aligned reallocation callback. */
    OgmrReallocateFn reallocate;
    /* Required aligned deallocation callback. */
    OgmrDeallocateFn deallocate;
};

/* Engine-level step-activation budget and numerical precision configuration (zero-init uses
 * safe defaults).
 */
struct OgmrContextDesc {
    /* Custom allocator or NULL for standard system heap. */
    const OgmrAllocator* allocator;
    /* Synchronous cascade/LIF activation cap per step (0 = default 65536). */
    uint32_t maxActivationsPerStep;
    /* Dimensionless relative dust ratio (<0/NaN/Inf invalid; 0.0 = default 1e-9). */
    double quantumEpsilon;
};

/* Concept parameter descriptor with optional UTF-8 name and closed clamp interval. */
struct OgmrParamDesc {
    /* Optional UTF-8 parameter name (empty = positional only; non-empty names must be unique
     * within a Concept).
     */
    OgmrStringView name;
    /* Validated closed parameter clamp interval [min, max]. */
    OgmrRange range;
};

/* Lexicon concept descriptor with static measure whitelist and parameter specs. */
struct OgmrConceptDesc {
    /* Required non-empty UTF-8 concept name unique within the Concept namespace. */
    OgmrStringView name;
    /* Measure whitelist count (0 = accept any measure; 1 = unique bound measure with
     * auto-inherit; >=2 = explicit whitelist).
     */
    uint32_t allowedMeasureCount;
    /* Concept parameter arity. */
    uint32_t paramCount;
    /* Distinct registered non-zero measure IDs (count-before-pointer; NULL allowed iff
     * allowedMeasureCount == 0).
     */
    const OgmrMeasureId* allowedMeasures;
    /* Parameter descriptors (count-before-pointer; NULL allowed iff paramCount == 0). */
    const OgmrParamDesc* params;
};

/* Pattern node descriptor. */
struct OgmrNodeDesc {
    /* 0 = auto-inherit when concept has exactly 1 allowed measure; otherwise explicit
     * registered measure ID satisfying concept whitelist.
     */
    OgmrMeasureId measureId;
    /* 0 = internal node (becomes an automatic IN entry in OgmrGraph iff total in-degree is
     * 0); non-zero = OUT(concept) action node.
     */
    OgmrConceptId conceptId;
    /* Finite LIF threshold >= 0.0. */
    double threshold;
    /* Finite LIF leak rate >= 0.0 (permitted > 0.0 when threshold == 0.0; ignored on
     * lowering).
     */
    double leak;
    /* Must equal 0 if conceptId == 0, else concept.paramCount. */
    uint32_t paramCount;
    /* Finite parameter values clamped to concept.params[i].range during compilation. */
    const double* params;
};

/* Directed internal channel descriptor connecting two nodes in a Pattern. */
struct OgmrChannelDesc {
    /* 1-based source node ID (must != 0). */
    OgmrNodeId fromNodeId;
    /* 1-based target node ID (must != 0). */
    OgmrNodeId toNodeId;
    /* NONE for internal source; FLOW, MATCH, or REST for concept source. */
    OgmrExitKind exitKind;
    /* Finite sub-Markovian weight in [0.0, 1.0]. */
    double weight;
    /* Non-negative channel capacity in [0.0, +INFINITY] (0.0 and +INFINITY both denote
     * infinite bandwidth).
     */
    double bandwidth;
};

/* Inter-instance internal channel descriptor for OgmrGraphBuilder. */
struct OgmrGraphChannelDesc {
    /* 1-based source instance ID (must != 0). */
    OgmrInstanceId fromInstanceId;
    /* 1-based source node ID within source Pattern (must != 0). */
    OgmrNodeId fromNodeId;
    /* Validated against source node conceptId. */
    OgmrExitKind exitKind;
    /* 1-based target instance ID (must != 0). */
    OgmrInstanceId toInstanceId;
    /* 1-based target node ID within target Pattern (must != 0). */
    OgmrNodeId toNodeId;
    /* Finite sub-Markovian weight in [0.0, 1.0]. */
    double weight;
    /* Non-negative channel capacity in [0.0, +INFINITY] (0.0 and +INFINITY both denote
     * infinite bandwidth).
     */
    double bandwidth;
};

/* Named compiled Pattern entry supplied to ogmrGraphBuilderLoadJson. */
struct OgmrNamedPattern {
    /* Required non-empty unique UTF-8 pattern identifier referenced by graph JSON instances. */
    OgmrStringView name;
    /* Required non-NULL compiled OgmrPattern handle from the same OgmrContext. */
    OgmrPattern pattern;
};

/* Pure-value JSON parse/validation diagnostic output. */
struct OgmrJsonError {
    /* 0-based UTF-8 byte offset of the failure in the JSON input (0 if unavailable). */
    size_t byteOffset;
    /* 1-based source line number (0 if unavailable). */
    uint32_t line;
    /* 1-based source column number (0 if unavailable). */
    uint32_t column;
    /* Structured error category (OGMR_JSON_ERROR_NONE on success). */
    OgmrJsonErrorCode code;
};

/* Optional per-Execution configuration (Core copies *desc and any initialLocus bytes during
 * ogmrExecutionCreate).
 */
struct OgmrExecutionDesc {
    /* Initial locus copied by Core and passed as inLocus to canonical automatic IN opens. */
    OgmrBytesView initialLocus;
    /* Opaque host owner/caster tag (0 is valid and uninterpreted by Core). */
    uint64_t sourceTag;
    /* OGMR_STEP_MODE_FIXED (0) or OGMR_STEP_MODE_EXACT_SUBSTEP (1). */
    OgmrStepMode stepMode;
};

/* Read-only measure metadata borrowed from an OgmrLexicon. */
struct OgmrMeasureInfo {
    /* Context-unique measure identifier. */
    OgmrMeasureId id;
    /* Borrowed UTF-8 measure name valid while the owning OgmrLexicon is alive. */
    OgmrStringView name;
};

/* Read-only concept metadata borrowed from an OgmrLexicon. */
struct OgmrConceptInfo {
    /* Context-unique concept identifier. */
    OgmrConceptId id;
    /* Measure whitelist count (0 = any measure). */
    uint32_t allowedMeasureCount;
    /* Borrowed UTF-8 concept name valid while the owning OgmrLexicon is alive. */
    OgmrStringView name;
    /* Borrowed whitelist array (NULL when allowedMeasureCount == 0). */
    const OgmrMeasureId* allowedMeasures;
    /* Concept parameter arity. */
    uint32_t paramCount;
    /* Borrowed parameter descriptor array (NULL when paramCount == 0). */
    const OgmrParamDesc* params;
};

/* Read-only raw directed conversion edge metadata from an OgmrLexicon. */
struct OgmrConversionInfo {
    /* Source measure identifier. */
    OgmrMeasureId fromMeasureId;
    /* Target measure identifier. */
    OgmrMeasureId toMeasureId;
    /* Direct conversion rate (> 0.0). */
    double rate;
    /* Direct fractional conversion waste in [0.0, 1.0). */
    double loss;
};

/* Compiled canonical optimal all-pairs conversion route summary. */
struct OgmrConversionRoute {
    /* OGMR_TRUE if a directed path exists from fromId to toId, else OGMR_FALSE. */
    OgmrBool reachable;
    /* Minimum-hop count along the canonical optimal route (0 for self-route or unreachable). */
    uint32_t hops;
    /* Cumulative optimal conversion rate product (1.0 for self-route; 0.0 if unreachable). */
    double rate;
    /* Cumulative retention product prod(1 - loss) in (0.0, 1.0] (1.0 for self-route; 0.0 if
     * unreachable).
     */
    double retention;
};

/* Read-only node metadata borrowed from an OgmrPattern. */
struct OgmrNodeInfo {
    /* 1-based local node identifier within the Pattern. */
    OgmrNodeId id;
    /* Resolved Context-unique measure identifier. */
    OgmrMeasureId measureId;
    /* 0 for internal node, else Context-unique concept identifier. */
    OgmrConceptId conceptId;
    /* Parameter count (0 for internal node). */
    uint32_t paramCount;
    /* LIF threshold >= 0.0. */
    double threshold;
    /* LIF leak rate >= 0.0. */
    double leak;
    /* Borrowed parameter array valid while the owning OgmrPattern is alive (NULL when
     * paramCount == 0).
     */
    const double* params;
};

/* Read-only internal channel metadata from an OgmrPattern. */
struct OgmrChannelInfo {
    /* 1-based source node identifier. */
    OgmrNodeId fromNodeId;
    /* 1-based target node identifier. */
    OgmrNodeId toNodeId;
    /* Exit discipline (NONE, FLOW, MATCH, or REST). */
    OgmrExitKind exitKind;
    /* Sub-Markovian edge weight in [0.0, 1.0]. */
    double weight;
    /* Positive internal channel capacity in (0.0, +INFINITY]. */
    double bandwidth;
};

/* Read-only canonical automatic IN entry preview from a compiled OgmrGraph. */
struct OgmrGraphEntryInfo {
    /* Context-unique measure identifier of the automatic IN entry. */
    OgmrMeasureId measureId;
    /* Core-derived positive transitive bottleneck bandwidth in (0.0, +INFINITY]. */
    double topologyBandwidth;
};

/* Automatic IN boundary channel opening payload delivered to optional inChannelOpen. */
struct OgmrInChannelOpenInfo {
    /* 1-based monotonic per-Execution channel correlation key. */
    OgmrChannelId channelId;
    /* Context-unique measure ID. */
    OgmrMeasureId measureId;
    /* Core-derived transitive downstream drain capacity in (0.0, +INFINITY]. */
    double topologyBandwidth;
    /* 16-byte aligned initial Execution arrival locus (isolated from outLocus). */
    OgmrBytesView inLocus;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* Continuous IN boundary supply step payload delivered to inChannelStep. */
struct OgmrInChannelStepInfo {
    /* 1-based monotonic per-Execution channel correlation key. */
    OgmrChannelId channelId;
    /* Context-unique measure ID. */
    OgmrMeasureId measureId;
    /* Step duration in binary64 (>= 0.0). */
    double dTau;
    /* Supply ceiling for this step: 0.0 when dTau == 0.0, else B_eff * dTau (+INFINITY when
     * B_eff == +INFINITY and dTau > 0.0).
     */
    double budget;
    /* 16-byte aligned fixed initial arrival locus (never overwritten by outLocus). */
    OgmrBytesView inLocus;
    /* 16-byte aligned persistent world-owned outLocus (tracks inLocus until set via
     * ogmrChannelOpenContextSetOutLocus or ogmrInChannelContextSetOutLocus).
     */
    OgmrBytesView outLocus;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* IN boundary channel teardown payload delivered to optional inChannelClose. */
struct OgmrInChannelCloseInfo {
    /* 1-based monotonic per-Execution channel correlation key. */
    OgmrChannelId channelId;
    /* Context-unique measure ID. */
    OgmrMeasureId measureId;
    /* BY_WORLD or CANCELLED. */
    OgmrCloseReason reason;
    /* 16-byte aligned fixed arrival locus. */
    OgmrBytesView inLocus;
    /* 16-byte aligned final persistent world-owned outLocus. */
    OgmrBytesView outLocus;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* OUT(concept) boundary channel creation payload delivered to outChannelOpen (never called
 * for OUT(NONE)).
 */
struct OgmrOutChannelOpenInfo {
    /* 1-based monotonic per-Execution channel correlation key. */
    OgmrChannelId channelId;
    /* Graph-derived delivery regime: OGMR_FLOW_KIND_CONTINUOUS or OGMR_FLOW_KIND_PULSE. */
    OgmrFlowKind flowKind;
    /* Context-unique measure ID. */
    OgmrMeasureId measureId;
    /* Non-zero Context-unique concept ID. */
    OgmrConceptId conceptId;
    /* Clamped parameter count. */
    uint32_t paramCount;
    /* Immutable clamped parameter array (NULL when paramCount == 0). */
    const double* params;
    /* Core-derived transitive unit-consistent bottleneck capacity in [0.0, +INFINITY]. */
    double topologyBandwidth;
    /* 16-byte aligned upstream arrival context locus (isolated from outLocus). */
    OgmrBytesView inLocus;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* Instantaneous pulse settlement payload delivered to outChannelPulse (no dTau; conceptId ==
 * 0 denotes discrete read-only OUT(NONE) dissipation).
 */
struct OgmrOutChannelPulseInfo {
    /* 1-based monotonic per-Execution channel correlation key. */
    OgmrChannelId channelId;
    /* Context-unique measure ID. */
    OgmrMeasureId measureId;
    /* Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for discrete
     * read-only OUT(NONE).
     */
    OgmrConceptId conceptId;
    /* Clamped parameter count (0 for OUT(NONE)). */
    uint32_t paramCount;
    /* Immutable clamped parameter array (NULL when paramCount == 0). */
    const double* params;
    /* Downward-safe post-FLOW budget (1 - flowWeight) * Q for OUT(concept), or Q for
     * discrete OUT(NONE).
     */
    double budget;
    /* Static pre-split FLOW fraction in [0.0, 1.0] (0.0 on OUT(NONE)). */
    double flowWeight;
    /* 16-byte aligned upstream arrival locus (never overwritten by outLocus). */
    OgmrBytesView inLocus;
    /* 16-byte aligned persistent world-owned outLocus (equals inLocus on OUT(NONE)). */
    OgmrBytesView outLocus;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* Time-stepped output payload delivered to outChannelStream (CONTINUOUS, PULSE with finite
 * B_eff, or coalesced continuous OUT(NONE) when conceptId == 0).
 */
struct OgmrOutChannelStreamInfo {
    /* 1-based monotonic per-Execution channel correlation key. */
    OgmrChannelId channelId;
    /* Context-unique measure ID. */
    OgmrMeasureId measureId;
    /* Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for continuous
     * read-only OUT(NONE).
     */
    OgmrConceptId conceptId;
    /* Clamped parameter count (0 for OUT(NONE)). */
    uint32_t paramCount;
    /* Immutable clamped parameter array (NULL when paramCount == 0). */
    const double* params;
    /* Effective step duration in binary64 (>= 0.0; remaining sub-step duration under
     * EXACT_SUBSTEP).
     */
    double dTau;
    /* Downward-safe post-FLOW sliced budget (1 - flowWeight) * dq (capped by Q and remaining
     * per-tick B_eff * dTau) for OUT(concept), or coalesced dissipation for OUT(NONE).
     */
    double budget;
    /* Static pre-split FLOW fraction in [0.0, 1.0] (0.0 on OUT(NONE)). */
    double flowWeight;
    /* 16-byte aligned upstream arrival locus (never overwritten by outLocus). */
    OgmrBytesView inLocus;
    /* 16-byte aligned persistent world-owned outLocus (tracks inLocus until set; equals
     * inLocus on OUT(NONE)).
     */
    OgmrBytesView outLocus;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* OUT(concept) teardown payload delivered to outChannelClose (paired 1:1 with outChannelOpen
 * under natural termination and cancellation; skipped on Release; never called for
 * OUT(NONE)).
 */
struct OgmrOutChannelCloseInfo {
    /* 1-based monotonic per-Execution channel correlation key. */
    OgmrChannelId channelId;
    /* Context-unique measure ID. */
    OgmrMeasureId measureId;
    /* Non-zero Context-unique concept ID. */
    OgmrConceptId conceptId;
    /* DEPLETED, BY_WORLD, or CANCELLED. */
    OgmrCloseReason reason;
    /* Clamped parameter count. */
    uint32_t paramCount;
    /* Immutable clamped parameter array (NULL when paramCount == 0). */
    const double* params;
    /* 16-byte aligned final upstream arrival locus. */
    OgmrBytesView inLocus;
    /* 16-byte aligned final persistent world-owned outLocus. */
    OgmrBytesView outLocus;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* Weighted locus entry passed to N-ary mergeLoci. */
struct OgmrLocusMergeEntry {
    /* 16-byte aligned incoming branch locus. */
    OgmrBytesView locus;
    /* Unnormalized positive scalar measure weight (need not sum to 1). */
    double weight;
};

/* Runtime clamping and activation-budget diagnostic payload. */
struct OgmrDiagnostic {
    /* Diagnostic code (1..5). */
    OgmrDiagnosticCode code;
    /* Triggering channel correlation ID (OGMR_CHANNEL_ID_NONE for ACTIVATION_LIMIT_HIT). */
    OgmrChannelId channelId;
    /* Raw Adapter submitted value, gain sum, or activation cap. */
    double reported;
    /* Clamped value applied by Core. */
    double clamped;
};

/* ========================================================================= */
/* 6. Exported C11 Functions (84)                                            */
/* ========================================================================= */

/* --- Context Management (3) --- */

/* Creates a reference-counted OgmrContext owning allocator configuration, activation-budget
 * and precision settings, and global Measure/Concept ID allocation.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrContextCreate(const OgmrContextDesc* desc, OgmrContext* outContext);

/* Atomically increments the reference count of context (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrContextAddRef(OgmrContext context);

/* Atomically decrements the reference count of context and destroys it at zero (NULL-safe
 * no-op; dependent objects retain internal references).
 */
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);

/* --- Lexicon Authoring, Inspection & Lifecycle (23) --- */

/* Creates a single-owner mutable OgmrLexiconBuilder associated with context. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(OgmrContext context, OgmrLexiconBuilder* outBuilder);

/* Atomically imports all measures, concepts, and conversions from sourceLexicon, preserving
 * IDs. Repeated imports of the same ID are idempotent; distinct-ID name collisions fail
 * atomically.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(OgmrLexiconBuilder builder, OgmrLexicon sourceLexicon);

/* Registers a new measure with a non-empty unique UTF-8 name in the Measure namespace and
 * allocates a Context-unique OgmrMeasureId.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);

/* Adds a directed conversion edge (fromId -> toId) with conversion rate and fractional loss.
 * Parallel edges are permitted; compilation selects the canonical optimal route.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(OgmrLexiconBuilder builder, OgmrMeasureId fromId, OgmrMeasureId toId, double rate, double loss);

/* Registers a named concept in builder with an optional measure whitelist and validated
 * parameter range descriptors, writing its Context-unique OgmrConceptId.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(OgmrLexiconBuilder builder, const OgmrConceptDesc* desc, OgmrConceptId* outConceptId);

/* Parses and validates a Lexicon JSON document (optionally importing imports first) and
 * atomically replaces builder on success. Leaves builder untouched on failure and fills
 * *outError.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderLoadJson(OgmrLexiconBuilder builder, uint32_t importCount, const OgmrLexicon* imports, OgmrStringView json, OgmrJsonError* outError);

/* Clears all staged measures, concepts, and conversions while keeping capacity and
 * OgmrContext binding. Context IDs are never recycled and previously built lexicons stay
 * unaffected.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderClear(OgmrLexiconBuilder builder);

/* Validates global no-arbitrage (prod(rate / (1 - loss)) <= 1 on every cycle) and compiles
 * canonical optimal conversion routes into an immutable OgmrLexicon. Leaves builder intact.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(OgmrLexiconBuilder builder, OgmrLexicon* outLexicon);

/* Releases a single-owner mutable OgmrLexiconBuilder (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);

/* Atomically increments the reference count of an immutable OgmrLexicon (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrLexiconAddRef(OgmrLexicon lexicon);

/* Atomically decrements the reference count of an immutable OgmrLexicon (NULL-safe no-op;
 * retained internally by dependent Patterns, Graphs, and Builders).
 */
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);

/* Looks up a measure by UTF-8 name in lexicon and writes its Context-unique OgmrMeasureId to
 * *outId.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindMeasure(OgmrLexicon lexicon, OgmrStringView name, OgmrMeasureId* outId);

/* Looks up a concept by UTF-8 name in lexicon and writes its Context-unique OgmrConceptId to
 * *outId.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindConcept(OgmrLexicon lexicon, OgmrStringView name, OgmrConceptId* outId);

/* Returns the number of measures in lexicon, or 0 if lexicon == NULL. */
OGMR_API uint32_t OGMR_CALL ogmrLexiconGetMeasureCount(OgmrLexicon lexicon);

/* Writes read-only metadata for the index-th measure (0-based, ascending by OgmrMeasureId)
 * into *outInfo. Borrowed outInfo->name stays valid while lexicon is alive.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetMeasureAt(OgmrLexicon lexicon, uint32_t index, OgmrMeasureInfo* outInfo);

/* Writes read-only metadata for measure id into *outInfo. Borrowed outInfo->name stays valid
 * while lexicon is alive.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetMeasureInfo(OgmrLexicon lexicon, OgmrMeasureId id, OgmrMeasureInfo* outInfo);

/* Returns the number of concepts in lexicon, or 0 if lexicon == NULL. */
OGMR_API uint32_t OGMR_CALL ogmrLexiconGetConceptCount(OgmrLexicon lexicon);

/* Writes metadata for the 0-based index-th concept (ascending by OgmrConceptId) into
 * *outInfo. Borrowed views (name, allowedMeasures, params) live as long as lexicon.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConceptAt(OgmrLexicon lexicon, uint32_t index, OgmrConceptInfo* outInfo);

/* Writes read-only metadata for concept id into *outInfo. Borrowed views stay valid while
 * lexicon is alive.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConceptInfo(OgmrLexicon lexicon, OgmrConceptId id, OgmrConceptInfo* outInfo);

/* Returns the number of raw directed conversion edges stored in lexicon, or 0 if lexicon ==
 * NULL.
 */
OGMR_API uint32_t OGMR_CALL ogmrLexiconGetConversionCount(OgmrLexicon lexicon);

/* Writes read-only metadata for the index-th raw conversion edge (0-based) into *outInfo. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConversionAt(OgmrLexicon lexicon, uint32_t index, OgmrConversionInfo* outInfo);

/* Queries the compiled canonical optimal conversion route from fromId to toId. Unreachable
 * pairs return reachable == OGMR_FALSE; self-routes return hops == 0, rate == 1.0, retention
 * == 1.0.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConversionRoute(OgmrLexicon lexicon, OgmrMeasureId fromId, OgmrMeasureId toId, OgmrConversionRoute* outRoute);

/* Serializes lexicon to canonical UTF-8 JSON using its OgmrContext allocator, delivers it
 * synchronously to sink(userdata, text), and frees temporary buffers before returning.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconDumpJson(OgmrLexicon lexicon, OgmrStringSinkFn sink, void* userdata);

/* --- Pattern Authoring, Inspection & Lifecycle (16) --- */

/* Creates an OgmrPatternBuilder bound to lexicon. */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderCreate(OgmrLexicon lexicon, OgmrPatternBuilder* outBuilder);

/* Adds a node to builder, validating its measure against the concept whitelist and checking
 * parameter arity, and writes its 1-based local OgmrNodeId.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(OgmrPatternBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);

/* Adds a directed internal channel (fromNodeId -> toNodeId) with bandwidth >= 0.0 (0.0 and
 * +INFINITY both denote unbounded infinite capacity) and finite sub-Markovian weight in
 * [0.0, 1.0].
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddChannel(OgmrPatternBuilder builder, const OgmrChannelDesc* desc);

/* Parses and validates a Pattern JSON document against builder's bound OgmrLexicon and
 * atomically replaces builder on success. Leaves builder untouched on failure and fills
 * *outError.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderLoadJson(OgmrPatternBuilder builder, OgmrStringView json, OgmrJsonError* outError);

/* Clears all staged nodes and channels while keeping capacity and OgmrLexicon binding,
 * restarting OgmrNodeId numbering at 1. Previously built patterns and graphs stay
 * unaffected.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderClear(OgmrPatternBuilder builder);

/* Validates and compiles a reusable immutable OgmrPattern fragment for graph composition.
 * Leaves builder intact.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuild(OgmrPatternBuilder builder, OgmrPattern* outPattern);

/* Compiles a standalone pattern directly into an executable OgmrGraph, validating weights,
 * conversion reachability, zero-latency cycles, and at least one automatic IN entry. Leaves
 * builder intact.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuildGraph(OgmrPatternBuilder builder, OgmrGraph* outGraph);

/* Releases a single-owner mutable OgmrPatternBuilder (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder);

/* Atomically increments the reference count of an immutable OgmrPattern (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrPatternAddRef(OgmrPattern pattern);

/* Atomically decrements the reference count of an immutable OgmrPattern (NULL-safe no-op;
 * retained internally by dependent GraphBuilders).
 */
OGMR_API void OGMR_CALL ogmrPatternRelease(OgmrPattern pattern);

/* Returns the number of nodes in pattern, or 0 if pattern == NULL. */
OGMR_API uint32_t OGMR_CALL ogmrPatternGetNodeCount(OgmrPattern pattern);

/* Writes read-only metadata for the index-th node (0-based, id = index + 1) into *outInfo.
 * Borrowed outInfo->params stays valid while pattern is alive.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternGetNodeAt(OgmrPattern pattern, uint32_t index, OgmrNodeInfo* outInfo);

/* Writes read-only metadata for 1-based nodeId into *outInfo. Borrowed outInfo->params stays
 * valid while pattern is alive.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternGetNodeInfo(OgmrPattern pattern, OgmrNodeId nodeId, OgmrNodeInfo* outInfo);

/* Returns the number of internal channels in pattern, or 0 if pattern == NULL. */
OGMR_API uint32_t OGMR_CALL ogmrPatternGetChannelCount(OgmrPattern pattern);

/* Writes read-only metadata for the index-th internal channel (0-based) into *outInfo. */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternGetChannelAt(OgmrPattern pattern, uint32_t index, OgmrChannelInfo* outInfo);

/* Serializes pattern to canonical UTF-8 JSON using its OgmrContext allocator, delivers it
 * synchronously to sink(userdata, text), and frees temporary buffers before returning.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternDumpJson(OgmrPattern pattern, OgmrStringSinkFn sink, void* userdata);

/* --- Graph Composition, Inspection & Lifecycle (11) --- */

/* Creates a single-owner mutable OgmrGraphBuilder targeting unified compiled lexicon. */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderCreate(OgmrLexicon lexicon, OgmrGraphBuilder* outBuilder);

/* Instantiates pattern in builder and writes its 1-based OgmrInstanceId. All Measure and
 * Concept IDs in pattern must share builder's OgmrContext and target OgmrLexicon.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddInstance(OgmrGraphBuilder builder, OgmrPattern pattern, OgmrInstanceId* outInstanceId);

/* Adds an inter-instance internal channel (fromInstanceId, fromNodeId, exitKind) ->
 * (toInstanceId, toNodeId) with bandwidth >= 0.0 (0.0 and +INFINITY denote infinite
 * capacity) and weight in [0.0, 1.0].
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddChannel(OgmrGraphBuilder builder, const OgmrGraphChannelDesc* desc);

/* Parses and validates a Graph JSON document referencing patterns and atomically replaces
 * builder on success. Leaves builder untouched on failure and fills *outError if non-NULL.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderLoadJson(OgmrGraphBuilder builder, uint32_t patternCount, const OgmrNamedPattern* patterns, OgmrStringView json, OgmrJsonError* outError);

/* Clears all staged instances and channels while keeping capacity and OgmrLexicon binding,
 * restarting OgmrInstanceId numbering at 1. Previously built graphs stay unaffected.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderClear(OgmrGraphBuilder builder);

/* Flattens instances and channels into an executable OgmrGraph with unified node topology,
 * validating weights, reachability, at least one automatic IN entry, and zero-latency
 * cycles. Leaves builder intact.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderBuild(OgmrGraphBuilder builder, OgmrGraph* outGraph);

/* Releases a single-owner mutable OgmrGraphBuilder (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrGraphBuilderRelease(OgmrGraphBuilder builder);

/* Atomically increments the reference count of an immutable OgmrGraph (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrGraphAddRef(OgmrGraph graph);

/* Atomically decrements the reference count of an immutable OgmrGraph (NULL-safe no-op;
 * retained internally by active Executions).
 */
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);

/* Returns the number of canonical automatic IN entries in graph, or 0 if graph == NULL. */
OGMR_API uint32_t OGMR_CALL ogmrGraphGetEntryCount(OgmrGraph graph);

/* Writes read-only metadata (measureId and Core-derived topologyBandwidth) for the index-th
 * canonical automatic IN entry (0-based, in canonical opening order) into *outInfo.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetEntryAt(OgmrGraph graph, uint32_t index, OgmrGraphEntryInfo* outInfo);

/* --- Stateless Adapter Building & Lifecycle (15) --- */

/* Creates a single-owner mutable OgmrAdapterBuilder associated with context (all callbacks
 * initialized to NULL).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderCreate(OgmrContext context, OgmrAdapterBuilder* outBuilder);

/* Configures or clears (NULL = default +INFINITY bandwidth, outLocus = inLocus, stay open)
 * the optional inChannelOpen callback on builder.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelOpen(OgmrAdapterBuilder builder, OgmrInChannelOpenFn fn);

/* Configures or clears (NULL) the required inChannelStep callback on builder. */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelStep(OgmrAdapterBuilder builder, OgmrInChannelStepFn fn);

/* Configures or clears (NULL = no-op) the optional inChannelClose callback on builder. */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelClose(OgmrAdapterBuilder builder, OgmrInChannelCloseFn fn);

/* Configures or clears (NULL) the required outChannelOpen callback on builder (invoked only
 * for OUT(concept) with conceptId != 0).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelOpen(OgmrAdapterBuilder builder, OgmrOutChannelOpenFn fn);

/* Configures or clears (NULL) the required outChannelPulse callback on builder (handles
 * instantaneous PULSE with B_eff == +INFINITY and discrete OUT(NONE)).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelPulse(OgmrAdapterBuilder builder, OgmrOutChannelPulseFn fn);

/* Configures or clears (NULL) the required outChannelStream callback on builder (handles
 * CONTINUOUS, PULSE with finite B_eff, and coalesced continuous OUT(NONE)).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelStream(OgmrAdapterBuilder builder, OgmrOutChannelStreamFn fn);

/* Configures or clears (NULL) the required outChannelClose callback on builder (paired 1:1
 * with outChannelOpen under natural termination and cancellation; ogmrExecutionRelease skips
 * callbacks; never called for OUT(NONE)).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelClose(OgmrAdapterBuilder builder, OgmrOutChannelCloseFn fn);

/* Configures or clears (NULL = maximum-weight fallback) the optional N-ary mergeLoci
 * callback on builder.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetMergeLoci(OgmrAdapterBuilder builder, OgmrMergeLociFn fn);

/* Configures or clears (NULL) the optional runtime clamping and activation-limit diagnostic
 * callback on builder.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetDiagnostic(OgmrAdapterBuilder builder, OgmrDiagnosticFn fn);

/* Clears all configured callbacks on builder back to NULL while retaining its OgmrContext
 * binding. Previously built OgmrAdapter handles are unaffected.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderClear(OgmrAdapterBuilder builder);

/* Validates that inChannelStep, outChannelOpen, outChannelPulse, outChannelStream, and
 * outChannelClose are set and compiles a stateless immutable OgmrAdapter reusable across
 * Executions and worlds. Leaves builder intact.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderBuild(OgmrAdapterBuilder builder, OgmrAdapter* outAdapter);

/* Releases a single-owner mutable OgmrAdapterBuilder (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrAdapterBuilderRelease(OgmrAdapterBuilder builder);

/* Atomically increments the reference count of a stateless immutable OgmrAdapter (NULL-safe
 * no-op).
 */
OGMR_API void OGMR_CALL ogmrAdapterAddRef(OgmrAdapter adapter);

/* Atomically decrements the reference count of a stateless immutable OgmrAdapter (NULL-safe
 * no-op; retained internally by active Executions).
 */
OGMR_API void OGMR_CALL ogmrAdapterRelease(OgmrAdapter adapter);

/* --- Scoped Callback Context Actions (11) --- */

/* Sets the effective boundary bandwidth B_eff on an opening IN or OUT(concept) channel (last
 * write wins; default +INFINITY; explicit 0.0 holds buffer sealed). Values < 0.0, -INFINITY,
 * or NaN clamp to 0.0 with OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextSetBandwidth(OgmrChannelOpenContext context, double bandwidth);

/* Initializes the persistent world-owned outLocus inside inChannelOpen or outChannelOpen
 * (copied immediately; last write wins), isolated from inLocus.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextSetOutLocus(OgmrChannelOpenContext context, OgmrBytesView outLocus);

/* Requests immediate closure of the opening channel with OGMR_CLOSE_REASON_BY_WORLD. On
 * inChannelOpen, skips stepping and delivers inChannelClose; on outChannelOpen, skips
 * stepping, routes arriving measure to REST preserving flowKind, and delivers
 * outChannelClose.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextClose(OgmrChannelOpenContext context);

/* Submits continuous external supply measure on an IN channel during inChannelStep (last
 * write wins; default 0.0). Values < 0.0, non-finite, or > budget clamp to [0.0, budget]
 * with OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextSupply(OgmrInChannelContext context, double amount);

/* Updates the persistent world-owned outLocus inside inChannelStep (copied immediately; last
 * write wins), isolated from inLocus and propagated on emitted tokens.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextSetOutLocus(OgmrInChannelContext context, OgmrBytesView outLocus);

/* Schedules IN channel closure at the end of inChannelStep and delivers optional
 * inChannelClose(OGMR_CLOSE_REASON_BY_WORLD).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextClose(OgmrInChannelContext context);

/* Records external consumption drawn from budget on an OUT(concept) channel during
 * outChannelPulse or outChannelStream (last write wins; default 0.0). Values < 0.0,
 * non-finite, or > budget clamp to [0.0, budget] with OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextConsume(OgmrOutChannelContext context, double amount);

/* Appends a target coupling share (gain >= 0.0) on an OUT(concept) outChannelPulse or
 * outChannelStream call, applied to the unconsumed residual pool (plus unsealed remainder on
 * close); gains summing above 1.0 normalize proportionally with
 * OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextAddMatch(OgmrOutChannelContext context, OgmrBytesView hitLocus, double gain);

/* Updates the persistent world-owned outLocus inside outChannelPulse or outChannelStream on
 * OUT(concept) (copied immediately; last write wins), isolated from inLocus and carried on
 * subsequent callbacks and downstream exits.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextSetOutLocus(OgmrOutChannelContext context, OgmrBytesView outLocus);

/* During outChannelStream, schedules channel closure at the end of the step, unsealing
 * buffered remainder q_after into the MATCH/REST pool (PULSE origin) and delivering
 * outChannelClose(OGMR_CLOSE_REASON_BY_WORLD). During outChannelPulse, performs a pure no-op
 * returning OGMR_STATUS_OK (pulse channels always close with OGMR_CLOSE_REASON_DEPLETED).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextClose(OgmrOutChannelContext context);

/* Copies a merged locus payload into an active OgmrLocusSink during mergeLoci (last write
 * wins; ignored if mergeLoci returns OGMR_FALSE).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);

/* --- Execution Lifecycle (5) --- */

/* Creates an ACTIVE OgmrExecution binding graph and adapter (copying *desc and initialLocus
 * bytes). Invokes no Adapter callbacks; automatic IN channels open on the first step.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCreate(OgmrGraph graph, OgmrAdapter adapter, const OgmrExecutionDesc* desc, OgmrExecution* outExecution);

/* Advances an ACTIVE Execution by dTau >= 0.0 (0.0 runs an instantaneous pulse step without
 * draining finite channels), forwarding userdata to every Adapter callback invoked during
 * the call.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionStep(OgmrExecution execution, double dTau, void* userdata);

/* Cancels an ACTIVE Execution, delivering inChannelClose / outChannelClose with
 * OGMR_CLOSE_REASON_CANCELLED and userdata to all open IN and OUT(concept) channels (without
 * stepping or cascading) and transitioning to CANCELLED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCancel(OgmrExecution execution, void* userdata);

/* Returns OGMR_EXECUTION_STATE_FINISHED (0) for NULL or naturally drained Executions,
 * OGMR_EXECUTION_STATE_ACTIVE (1), or OGMR_EXECUTION_STATE_CANCELLED (2).
 */
OGMR_API OgmrExecutionState OGMR_CALL ogmrExecutionGetState(OgmrExecution execution);

/* Destroys execution (NULL-safe no-op) without invoking Adapter callbacks. Call
 * ogmrExecutionCancel beforehand if open channels require close notifications.
 */
OGMR_API void OGMR_CALL ogmrExecutionRelease(OgmrExecution execution);

#ifdef __cplusplus
} /* extern "C" */
#endif

#endif /* OGMR_H */
