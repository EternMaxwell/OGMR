/* AUTO-GENERATED FROM LEAN 4 (formal/OGMR/Bindings/AbiSpec.lean via ogmr_spec_gen) -- DO NOT EDIT MANUALLY */
/* OGMR Core C11 ABI -- v1.1.0 (Spec v1.1) */
/*
 * Normative specification: see spec/c-api.md (and spec/interface.md, spec/runtime.md, spec/theory.md).
 * Key host integration invariants:
 *  - Natural platform struct packing is REQUIRED (do not include under #pragma pack(1)).
 *  - Output pointers (*out*) are cleared/zeroed on entry; all ogmr*AddRef(NULL) and
 *    ogmr*Release(NULL) calls are safe no-ops.
 *  - Custom OgmrAllocator (if non-NULL) requires all 3 callbacks; alignment is a non-zero power of 2;
 *    reallocate must leave ptr untouched on NULL failure; allocator.userdata must outlive OgmrContext
 *    and every derived Lexicon, Graph, Adapter, Builder, and Execution.
 *  - Shared immutable handles (OgmrContext, OgmrLexicon, OgmrGraph, OgmrAdapter) are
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
#define OGMR_VERSION_MINOR 1u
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
/* 1-based local node identifier within an OgmrGraph or OgmrGraphBuilder (0 =
 * OGMR_NODE_ID_NONE).
 */
typedef uint32_t OgmrNodeId;
#define OGMR_NODE_ID_NONE ((OgmrNodeId)0u)
/* 1-based local child subgraph instance identifier within an OgmrGraph or OgmrGraphBuilder
 * (0 = OGMR_INSTANCE_ID_NONE).
 */
typedef uint32_t OgmrInstanceId;
#define OGMR_INSTANCE_ID_NONE ((OgmrInstanceId)0u)
/* 1-based monotonic per-Execution channel correlation key (0 = OGMR_CHANNEL_ID_NONE). */
typedef uint64_t OgmrChannelId;
#define OGMR_CHANNEL_ID_NONE ((OgmrChannelId)0ull)

/* ========================================================================= */
/* 3. Opaque Handles (12)                                                   */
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
/* Compiled immutable flow graph G = (V, E) retaining its lossless authored surface, direct
 * child subgraph instance DAG, node/channel provenance, and compiled Core IR (when
 * entryCount >= 1); reusable in OgmrGraphBuilder for any entryCount >= 0, executable in
 * ogmrExecutionCreate when entryCount >= 1, supporting read-only introspection and canonical
 * flat JSON export.
 */
typedef struct OgmrGraphImpl* OgmrGraph;
/* Stateless immutable callback dispatch table (global fallbacks plus optional (locusTag,
 * measureId, conceptId) specializations, strictFlags, classifyLocus, and
 * unhandledLocusPolicy) reusable across Executions and worlds; world userdata is supplied
 * per Step/Cancel call.
 */
typedef struct OgmrAdapterImpl* OgmrAdapter;

/* --- Single-Owner Mutable --- */

/* Lexicon builder supporting atomic diamond import, atomic LoadJson, Clear reuse, and
 * intact-across-Build editing.
 */
typedef struct OgmrLexiconBuilderImpl* OgmrLexiconBuilder;
/* Unified graph authoring and nested subgraph composition builder supporting direct nodes,
 * child OgmrGraph instances, unified channels, atomic LoadJson, Clear reuse, structured
 * GetLastError diagnostics, and compilation into OgmrGraph.
 */
typedef struct OgmrGraphBuilderImpl* OgmrGraphBuilder;
/* Stateless adapter builder supporting global callback setters, specialized IN/OUT/mergeLoci
 * handlers, strictFlags, classifyLocus, unhandledLocusPolicy, Clear reuse, and
 * intact-across-Build compilation into OgmrAdapter.
 */
typedef struct OgmrAdapterBuilderImpl* OgmrAdapterBuilder;
/* Execution instance receiving per-call world userdata on Step/Cancel, with zero Adapter
 * callbacks on Create/Release and per-Execution non-reentrancy.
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
/* 4. Enumerations (11 *_FORCE32 4-Byte Enums)                                */
/* ========================================================================= */

/* Uniform C11 status codes across authoring, JSON interchange, read-only query, scoped
 * callback, and execution APIs.
 */
typedef enum OgmrStatus {
    /* Operation succeeded. */
    OGMR_STATUS_OK = 0,
    /* NULL required pointer, empty name, invalid range/whitelist/arity, out-of-bounds index,
     * cross-Context asset or live foreign callback token, 0 sentinel ID, unknown strictFlags
     * bit or enum value, forbidden handler key/NULL combination, or NaN/invalid float,
     * negative/non-finite dTau, or bandwidth < 0.0 on non-clamping operations (authored
     * internal channels, dTau, ogmrOutChannelContextAddMatch gains, and builder scalars; by
     * contrast, ogmrChannelOpenContextSetBandwidth, ogmrInChannelContextSupply, and
     * ogmrOutChannelContextConsume clamp out-of-range/non-finite values with diagnostics).
     */
    OGMR_STATUS_INVALID_ARGUMENT = 1,
    /* Expired callback token (regardless of former Context), wrong callback scope or
     * disallowed action for the active channel role, or terminal Execution
     * (FINISHED/CANCELLED).
     */
    OGMR_STATUS_INVALID_STATE = 2,
    /* Lexicon arbitrage cycle, empty 0-node graph, sub-Markov weight sum > 1 + n * 2^-52,
     * unreachable measure conversion, non-contractive zero-latency cycle, 0-entry graph or
     * insufficient Adapter coverage in ogmrAdapterValidateGraph / ogmrExecutionCreate,
     * incomplete or partial Adapter callback set in ogmrAdapterBuilderBuild, or
     * malformed/invalid/cyclic JSON payload (builder build errors inspectable via
     * ogmr*BuilderGetLastError).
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

/* Outgoing edge exit discipline on internal graph channels. */
typedef enum OgmrExitKind {
    /* Outgoing edge from an internal node without a concept (conceptId == 0). */
    OGMR_EXIT_KIND_NONE = 0,
    /* Static pre-split FLOW edge from a world-action node (conceptId != 0), sliced from dq
     * (Q when B_eff == +INFINITY, else min(Q, max(0, B_eff * t_avail - D)) under Tier 1's
     * piecewise available-window t_avail and earlier current-tick discharge D settlement
     * rule).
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

/* Runtime clamping, activation-budget, and unhandled-locus diagnostic codes. */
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
    /* Sum of ogmrOutChannelContextAddMatch gains appended during one outChannelPulse or
     * outChannelStream callback exceeded 1.0; normalized proportionally preserving pairwise
     * ratios.
     */
    OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED = 4,
    /* Reached maxActivationsPerStep with unfinished ready wave work remaining; deferred work
     * preserved for next step.
     */
    OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT = 5,
    /* Classified runtime locusTag had no matching global or specialized handler under
     * configured strictFlags (reported = (double)locusTag, clamped = 0.0; channelId =
     * channel ID for IN/OUT(concept) or OGMR_CHANNEL_ID_NONE for OUT(NONE)).
     */
    OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS = 6,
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
    /* Unknown measure, concept, external graph, inline subgraph, instance, or node
     * index/name reference.
     */
    OGMR_JSON_ERROR_UNRESOLVED_REF = 5,
    /* Duplicate measure, concept, whitelist entry, parameter, inline subgraph, local node,
     * or instance name.
     */
    OGMR_JSON_ERROR_DUPLICATE_NAME = 6,
    /* Empty name, invalid range, non-finite scalar, weight outside [0, 1], bandwidth < 0, or
     * negative threshold/leak.
     */
    OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE = 7,
    /* Semantic graph/lexicon invariant violation (e.g., empty 0-node graph, cyclic or
     * over-depth (> 64) inline subgraphs, parameter count mismatch, incompatible exitKind,
     * or static validation failure).
     */
    OGMR_JSON_ERROR_VALIDATION_FAILED = 8,
    OGMR_JSON_ERROR_FORCE32 = 0x7FFFFFFF
} OgmrJsonErrorCode;

/* Structured static validation error codes reported in OgmrValidationError by authoring
 * builders and ogmrAdapterValidateGraph.
 */
typedef enum OgmrValidationErrorCode {
    /* No validation error (zero-initialized sentinel). */
    OGMR_VALIDATION_ERROR_NONE = 0,
    /* Conversion graph contains a conversion cycle whose compounded conversion gain
     * (prod(rate / (1 - loss))) exceeds 1.
     */
    OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE = 1,
    /* Graph has no nodes at ogmrGraphBuilderBuild (or zero automatic IN entries at
     * ogmrAdapterValidateGraph; non-empty 0-entry graphs are valid reusable subgraphs
     * rejected only when validated for Execution).
     */
    OGMR_VALIDATION_ERROR_EMPTY_GRAPH = 2,
    /* Outgoing (node, exit) weight sum exceeds the 1 + n * 2^-52 binary64 rounding
     * tolerance.
     */
    OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW = 3,
    /* Infinite-bandwidth zero-latency cycle fails contraction (< 1). */
    OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE = 4,
    /* Channel connects two measures with no valid conversion route in the bound Lexicon. */
    OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION = 5,
    /* Node measure is excluded by its concept's allowedMeasures whitelist. */
    OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE = 6,
    /* Explicit measureId is not registered in the bound Lexicon, measureId is omitted (0)
     * without a single-element concept whitelist for auto-inheritance, or a referenced
     * child-graph measure is absent from the builder's target Lexicon.
     */
    OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE = 7,
    /* Node parameter count does not match its concept's parameter specification. */
    OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT = 8,
    /* Channel exitKind is incompatible with its source node's concept presence. */
    OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND = 9,
    /* Concept ID is not registered in the bound Lexicon (on direct node authoring or
     * subgraph instantiation).
     */
    OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT = 10,
    /* Automatic IN entry measureId is not covered by the Adapter under its configured
     * strictFlags and classifyLocus (measureId set).
     */
    OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE = 11,
    /* OUT(concept) node (measureId, conceptId) is not covered by the Adapter under its
     * configured strictFlags and classifyLocus (nodeId, measureId, conceptId set).
     */
    OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT = 12,
    /* OUT(NONE)-emitting node measureId is not covered by the Adapter under its configured
     * strictFlags, classifyLocus, and unhandledLocusPolicy (nodeId, measureId set).
     */
    OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE = 13,
    OGMR_VALIDATION_ERROR_FORCE32 = 0x7FFFFFFF
} OgmrValidationErrorCode;

/* Bitmask constants controlling static and runtime fallback restrictions on OgmrAdapter
 * (passed as uint32_t to ogmrAdapterBuilderSetStrictFlags; default 0 =
 * OGMR_ADAPTER_STRICT_NONE).
 */
typedef enum OgmrAdapterStrictFlags {
    /* No strict fallback restrictions (v1.0-compatible default; global fallbacks permitted
     * everywhere).
     */
    OGMR_ADAPTER_STRICT_NONE = 0,
    /* Disallow global (0, 0) IN fallback; require specialized InHandler(L, m) coverage for
     * automatic IN entries.
     */
    OGMR_ADAPTER_STRICT_IN = 1,
    /* Disallow global (0, 0, 0) OUT fallback for OUT(concept) nodes; concept-wildcard (L, 0,
     * c) handlers remain permitted.
     */
    OGMR_ADAPTER_STRICT_OUT_CONCEPT = 2,
    /* Disallow both global (0, 0, 0) fallback and (L, 0, c) concept-wildcard handlers;
     * require exact (L, m, c) OUT(concept) handlers (implies
     * OGMR_ADAPTER_STRICT_OUT_CONCEPT).
     */
    OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT = 4,
    /* Disallow default OutHandler(0, 0, 0) and global outChannelPulse/outChannelStream
     * fallback for OUT(NONE); require per-measure OutHandler(L, m, 0).
     */
    OGMR_ADAPTER_STRICT_OUT_NONE = 8,
    /* Require locus-wildcard (L == 0) coverage during static validation alongside any
     * locus-specific (L != 0) handlers, guaranteeing total runtime dispatch with zero
     * UNHANDLED_LOCUS occurrences.
     */
    OGMR_ADAPTER_STRICT_LOCUS_TOTAL = 16,
    /* Recommended strict preset combining OGMR_ADAPTER_STRICT_IN |
     * OGMR_ADAPTER_STRICT_OUT_CONCEPT (0x03).
     */
    OGMR_ADAPTER_STRICT_DEFAULT = 3,
    /* Mask of all five defined strict bits (0x1F). */
    OGMR_ADAPTER_STRICT_ALL = 31,
    OGMR_ADAPTER_STRICT_FORCE32 = 0x7FFFFFFF
} OgmrAdapterStrictFlags;

/* Runtime routing policy applied when an arriving OUT(concept) channel's classified locusTag
 * has no matching handler (default 0 = OGMR_UNHANDLED_LOCUS_POLICY_REST).
 */
typedef enum OgmrUnhandledLocusPolicy {
    /* Emit OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS and route arriving OUT(concept) measure to
     * the node's REST exit preserving flowKind (unrouted REST spills to OUT(NONE) as usual).
     */
    OGMR_UNHANDLED_LOCUS_POLICY_REST = 0,
    /* Emit OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS and dissipate arriving OUT(concept) measure
     * directly to OUT(NONE), bypassing downstream REST edges.
     */
    OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE = 1,
    OGMR_UNHANDLED_LOCUS_POLICY_FORCE32 = 0x7FFFFFFF
} OgmrUnhandledLocusPolicy;

/* ========================================================================= */
/* 5. Callback Typedefs (15) & Standard-Layout Structs (33)                   */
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
typedef struct OgmrNamedGraph OgmrNamedGraph;
typedef struct OgmrJsonError OgmrJsonError;
typedef struct OgmrExecutionDesc OgmrExecutionDesc;
typedef struct OgmrMeasureInfo OgmrMeasureInfo;
typedef struct OgmrConceptInfo OgmrConceptInfo;
typedef struct OgmrConversionInfo OgmrConversionInfo;
typedef struct OgmrConversionRoute OgmrConversionRoute;
typedef struct OgmrNodeInfo OgmrNodeInfo;
typedef struct OgmrChannelInfo OgmrChannelInfo;
typedef struct OgmrInstanceInfo OgmrInstanceInfo;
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
typedef struct OgmrValidationError OgmrValidationError;
typedef struct OgmrCancelResidualInfo OgmrCancelResidualInfo;
typedef struct OgmrInHandler OgmrInHandler;
typedef struct OgmrOutHandler OgmrOutHandler;

/* Custom allocator callback (required when OgmrContextDesc.allocator is non-NULL). Allocates
 * at least size bytes (never 0) aligned to non-zero power-of-two alignment (size need not be
 * a multiple of alignment), returning NULL on failure; userdata must outlive OgmrContext and
 * all derived objects.
 */
typedef void* (OGMR_CALL *OgmrAllocateFn)(void* userdata, size_t size, size_t alignment);
/* Custom allocator callback (required when OgmrContextDesc.allocator is non-NULL). Resizes
 * non-NULL ptr from oldSize to non-zero newSize with the original power-of-two alignment,
 * returning the new pointer or NULL on failure while leaving ptr untouched; userdata must
 * outlive OgmrContext and all derived objects.
 */
typedef void* (OGMR_CALL *OgmrReallocateFn)(void* userdata, void* ptr, size_t oldSize, size_t newSize, size_t alignment);
/* Custom allocator callback (required when OgmrContextDesc.allocator is non-NULL). Frees
 * non-NULL ptr previously allocated with (size, alignment); Core never passes NULL; userdata
 * must outlive OgmrContext and all derived objects.
 */
typedef void (OGMR_CALL *OgmrDeallocateFn)(void* userdata, void* ptr, size_t size, size_t alignment);
/* Optional Adapter callback (NULL defaults to +INFINITY bandwidth, outLocus = inLocus, and
 * remaining open). Invoked once per automatic IN entry on the first step to configure B_eff,
 * initial outLocus, or immediate close via context; info, its borrowed inLocus view, and
 * context are valid only during the call, and userdata is the per-call ogmrExecutionStep
 * pointer.
 */
typedef void (OGMR_CALL *OgmrInChannelOpenFn)(void* userdata, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext context);
/* IN supply callback (required inside OgmrInHandler and when configuring the global IN
 * fallback). Invoked once per active IN channel each step to submit supply via
 * ogmrInChannelContextSupply, update outLocus, or close; info, its borrowed locus views, and
 * context are valid only during the call, and userdata is the per-call ogmrExecutionStep
 * pointer.
 */
typedef void (OGMR_CALL *OgmrInChannelStepFn)(void* userdata, const OgmrInChannelStepInfo* info, OgmrInChannelContext context);
/* Optional Adapter callback (NULL ignores IN close notifications). Invoked once when an open
 * IN channel closes (BY_WORLD or CANCELLED; skipped on ogmrExecutionRelease); info and its
 * borrowed inLocus/outLocus views are valid only during the call.
 */
typedef void (OGMR_CALL *OgmrInChannelCloseFn)(void* userdata, const OgmrInChannelCloseInfo* info);
/* OUT(concept) open callback (required when configuring the global OUT fallback or a
 * specialized OUT(concept) OgmrOutHandler; MUST be NULL for OUT(NONE) OgmrOutHandler).
 * Invoked when an OUT(concept) channel opens (never for OUT(NONE)) to configure B_eff,
 * initial outLocus, or immediate close via context; info, borrowed params/inLocus views, and
 * context are valid only during the call.
 */
typedef void (OGMR_CALL *OgmrOutChannelOpenFn)(void* userdata, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext context);
/* OUT pulse callback (required inside OgmrOutHandler and when configuring the global OUT
 * fallback). Delivers instantaneous OUT(concept) pulses (B_eff == +INFINITY, non-NULL
 * context) and discrete read-only OUT(NONE) dissipations (conceptId == 0, context == NULL);
 * info, borrowed params/locus views, and context are valid only during the call.
 */
typedef void (OGMR_CALL *OgmrOutChannelPulseFn)(void* userdata, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext context);
/* OUT stream callback (required inside OgmrOutHandler and when configuring the global OUT
 * fallback). Delivers time-stepped OUT(concept) slices (non-NULL context) and coalesced
 * continuous read-only OUT(NONE) dissipations (conceptId == 0, context == NULL); info,
 * borrowed params/locus views, and context are valid only during the call.
 */
typedef void (OGMR_CALL *OgmrOutChannelStreamFn)(void* userdata, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext context);
/* OUT(concept) close callback (required when configuring the global OUT fallback or a
 * specialized OUT(concept) OgmrOutHandler; MUST be NULL for OUT(NONE) OgmrOutHandler).
 * Paired 1:1 with outChannelOpen under natural termination (DEPLETED/BY_WORLD) and
 * cancellation (CANCELLED), skipped on ogmrExecutionRelease, and never called for OUT(NONE);
 * info and its borrowed params/locus views are valid only during the call.
 */
typedef void (OGMR_CALL *OgmrOutChannelCloseFn)(void* userdata, const OgmrOutChannelCloseInfo* info);
/* Optional Adapter callback (NULL selects deterministic first-maximum-weight fallback; may
 * also be registered per non-zero locusTag via ogmrAdapterBuilderSetMergeLociForLocus).
 * Merges entryCount >= 2 loci whose internal logical weights are positive by writing via
 * ogmrLocusSinkWrite and returning OGMR_TRUE; returning OGMR_FALSE or omitting a successful
 * write triggers the deterministic first-maximum-weight fallback computed over internal
 * logical positive weights. Core may commonly rescale entries[i].weight to fit binary64 so
 * extremely small relative weights can project to 0.0; custom mergeLoci callbacks must
 * tolerate 0.0 weight entries. Entries, nested locus views, and sink are valid only during
 * the call.
 */
typedef OgmrBool (OGMR_CALL *OgmrMergeLociFn)(void* userdata, uint32_t entryCount, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink);
/* Optional Adapter callback (NULL disables runtime diagnostics). Receives read-only
 * clamping, activation-limit, and unhandled-locus notifications during stepping; diagnostic
 * is borrowed only for the duration of the call.
 */
typedef void (OGMR_CALL *OgmrDiagnosticFn)(void* userdata, const OgmrDiagnostic* diagnostic);
/* Optional Adapter callback (NULL suppresses residual notifications only; open-channel close
 * callbacks still run during ogmrExecutionCancel). Receives topology-agnostic positive held
 * residuals drained during ogmrExecutionCancel; info and its borrowed locus view are valid
 * only during the call.
 */
typedef void (OGMR_CALL *OgmrCancelResidualFn)(void* userdata, const OgmrCancelResidualInfo* info);
/* Optional stateless locus classifier callback (NULL disables locus classification and
 * treats every locus as tag 0). Invoked with the live per-call ogmrExecutionStep or
 * ogmrExecutionCancel userdata under the Execution non-reentrancy guard to map a 16-byte
 * aligned locus view to a uint32_t locusTag (0 = wildcard/unclassified; non-zero selects
 * locus-specialized handlers and mergeLociForLocus overrides); locus is borrowed only for
 * the duration of the call.
 */
typedef uint32_t (OGMR_CALL *OgmrClassifyLocusFn)(void* userdata, OgmrBytesView locus);
/* Required synchronous JSON output callback passed to ogmrLexiconDumpJson and
 * ogmrGraphDumpJson (MUST be non-NULL). Receives a borrowed UTF-8 JSON slice text valid only
 * during the call (allocated via the owning OgmrContext allocator and freed before the dump
 * function returns); userdata is forwarded uninterpreted.
 */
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

/* Graph node descriptor for ogmrGraphBuilderAddNode. */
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

/* Directed internal channel descriptor connecting any two unified nodes (local or
 * instantiated) in OgmrGraphBuilder.
 */
struct OgmrChannelDesc {
    /* 1-based unified source node ID in OgmrGraphBuilder (must != 0). */
    OgmrNodeId fromNodeId;
    /* 1-based unified target node ID in OgmrGraphBuilder (must != 0). */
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

/* Named compiled OgmrGraph entry supplied to ogmrGraphBuilderLoadJson for external subgraph
 * references.
 */
struct OgmrNamedGraph {
    /* Required non-empty unique UTF-8 graph identifier referenced by graph JSON instances. */
    OgmrStringView name;
    /* Required non-NULL compiled OgmrGraph handle from the same OgmrContext. */
    OgmrGraph graph;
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

/* Read-only node metadata and provenance borrowed from an OgmrGraph. */
struct OgmrNodeInfo {
    /* 1-based local node identifier within the OgmrGraph. */
    OgmrNodeId id;
    /* 0 for a direct local node, or the owning 1-based child OgmrInstanceId. */
    OgmrInstanceId instanceId;
    /* 0 for a direct local node, or the 1-based OgmrNodeId within the child OgmrGraph when
     * instanceId != 0.
     */
    OgmrNodeId sourceNodeId;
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
    /* Borrowed parameter array valid while the owning OgmrGraph is alive (NULL when
     * paramCount == 0).
     */
    const double* params;
};

/* Read-only internal channel metadata and provenance from an OgmrGraph. */
struct OgmrChannelInfo {
    /* 1-based unified source node identifier within the OgmrGraph. */
    OgmrNodeId fromNodeId;
    /* 1-based unified target node identifier within the OgmrGraph. */
    OgmrNodeId toNodeId;
    /* Exit discipline (NONE, FLOW, MATCH, or REST). */
    OgmrExitKind exitKind;
    /* 0 for a direct channel added via ogmrGraphBuilderAddChannel, or the owning 1-based
     * child OgmrInstanceId for an expanded child channel.
     */
    OgmrInstanceId instanceId;
    /* Authored sub-Markovian edge weight in [0.0, 1.0]. */
    double weight;
    /* Positive internal channel capacity in (0.0, +INFINITY]. */
    double bandwidth;
};

/* Read-only direct child subgraph instance metadata borrowed from an OgmrGraph. */
struct OgmrInstanceInfo {
    /* 1-based local child subgraph instance identifier within the parent OgmrGraph. */
    OgmrInstanceId id;
    /* 1-based starting OgmrNodeId in the parent OgmrGraph for this instance's contiguous
     * node slice.
     */
    OgmrNodeId firstNodeId;
    /* Number of nodes contributed by this child instance (matches
     * ogmrGraphGetNodeCount(graph)).
     */
    uint32_t nodeCount;
    /* Borrowed non-NULL child OgmrGraph handle valid while the parent OgmrGraph is alive
     * (call ogmrGraphAddRef to retain independently).
     */
    OgmrGraph graph;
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
    /* 0-based canonical automatic IN entry index in [0, entryCount). */
    uint32_t entryIndex;
    /* Total number of automatic IN entries in the Graph. */
    uint32_t entryCount;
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
    /* Published binary64 supply ceiling for this step: 0.0 when dTau == 0.0, +INFINITY when
     * unbounded (B_eff == +INFINITY) and dTau > 0.0, and for finite B_eff with dTau > 0.0,
     * the downward-safe binary64 projection of the mathematical product B_eff * dTau
     * saturated at DBL_MAX on finite overflow (e.g., B_eff = DBL_MAX, dTau = 2.0 publishes
     * DBL_MAX).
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
 * 0 denotes discrete read-only OUT(NONE) dissipation). Downstream exit weights are never
 * exposed.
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
    /* Downward-safe post-FLOW budget (1 - W_flow) * Q (capped at DBL_MAX) for OUT(concept),
     * or the downward-safe binary64 projection of the discrete OUT(NONE) spill (possibly
     * overflow-chunked across up to 20 callbacks, or 0.0 for positive sub-DBL_TRUE_MIN
     * remainders; see Section 1.1).
     */
    double budget;
    /* 16-byte aligned upstream arrival locus (never overwritten by outLocus). */
    OgmrBytesView inLocus;
    /* 16-byte aligned persistent world-owned outLocus (equals inLocus on OUT(NONE)). */
    OgmrBytesView outLocus;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* Time-stepped output payload delivered to outChannelStream (CONTINUOUS, PULSE with finite
 * B_eff, or coalesced continuous OUT(NONE) when conceptId == 0). Downstream exit weights are
 * never exposed.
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
    /* Downward-safe binary64 projection of the channel's available time window (t_avail >=
     * 0.0) on OUT(concept), subject to Tier 1's piecewise t_avail and earlier current-tick
     * discharge (D) settlement rule, or longest pending active window on coalesced
     * continuous OUT(NONE).
     */
    double dTau;
    /* Downward-safe post-FLOW sliced budget (1 - W_flow) * dq (with dq = Q when B_eff ==
     * +INFINITY, else min(Q, max(0, B_eff * t_avail - D)) under Tier 1's piecewise t_avail
     * and earlier current-tick discharge (D) settlement rule; capped at DBL_MAX) for
     * OUT(concept), or coalesced dissipation for OUT(NONE).
     */
    double budget;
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
    /* Unnormalized non-negative binary64 measure weight (need not sum to 1). Core selects
     * entries and evaluates the default first-maximum-weight fallback using internal logical
     * positive weights, then may commonly rescale entries[i].weight to fit binary64;
     * extremely small relative weights can project to 0.0, so custom mergeLoci callbacks
     * must tolerate 0.0 weight entries.
     */
    double weight;
};

/* Runtime clamping, activation-budget, and unhandled-locus diagnostic payload. */
struct OgmrDiagnostic {
    /* Diagnostic code (1..6). */
    OgmrDiagnosticCode code;
    /* Triggering channel correlation ID (OGMR_CHANNEL_ID_NONE for ACTIVATION_LIMIT_HIT and
     * OUT(NONE) UNHANDLED_LOCUS).
     */
    OgmrChannelId channelId;
    /* Raw Adapter submitted value, gain sum, activation cap, or (double)locusTag for
     * UNHANDLED_LOCUS.
     */
    double reported;
    /* Clamped value applied by Core (0.0 for UNHANDLED_LOCUS). */
    double clamped;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* Zero-allocation structured static validation error reported via builder GetLastError and
 * ogmrAdapterValidateGraph.
 */
struct OgmrValidationError {
    /* Structured validation error code (OGMR_VALIDATION_ERROR_NONE when none). */
    OgmrValidationErrorCode code;
    /* 0 for a direct local node, a non-instance error, or a JSON validation error inside an
     * inline nested subgraph; otherwise the owning 1-based child OgmrInstanceId.
     */
    OgmrInstanceId instanceId;
    /* Offending unified 1-based builder OgmrNodeId (0 when not applicable or when a JSON
     * validation error occurred inside an inline nested subgraph rather than at a root-graph
     * node).
     */
    OgmrNodeId nodeId;
    /* Offending exit kind (OGMR_EXIT_KIND_NONE when not applicable). */
    OgmrExitKind exitKind;
    /* Primary or source measure ID involved (0 when not applicable). */
    OgmrMeasureId measureId;
    /* Target measure ID for unreachable conversion or cycle (0 when not applicable). */
    OgmrMeasureId toMeasureId;
    /* Offending concept ID (0 when not applicable). */
    OgmrConceptId conceptId;
    /* Offending numeric value such as overflowing weight sum or cycle gain (0.0 when not
     * applicable). For OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE, while exact rational
     * validation proves cycle gain > 1, this binary64 double diagnostic may round to 1.0 for
     * sub-ULP arbitrage gains (e.g., rate 1, loss 2^-54), so callers MUST key on code ==
     * OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE rather than asserting value > 1.0.
     */
    double value;
};

/* Topology-agnostic positive residual measure drained during ogmrExecutionCancel, delivered
 * to optional cancelResidual.
 */
struct OgmrCancelResidualInfo {
    /* Context-unique measure ID of the cancelled residual. */
    OgmrMeasureId measureId;
    /* Downward-safe finite positive residual amount in [DBL_TRUE_MIN, DBL_MAX], governed by
     * the binary64 overflow chunking, downward projection, and sub-DBL_TRUE_MIN omission
     * rules in Section 1.1.
     */
    double amount;
    /* 16-byte aligned locus where the residual was held (output channel outLocus, node locus
     * or initLocus, internal buffer locus, or token locus).
     */
    OgmrBytesView locus;
    /* Execution sourceTag. */
    uint64_t sourceTag;
};

/* Specialized IN channel handler bundle registered via ogmrAdapterBuilderSetInHandler. */
struct OgmrInHandler {
    /* Optional IN open callback (NULL = default +INFINITY bandwidth, outLocus = inLocus,
     * stay open).
     */
    OgmrInChannelOpenFn open;
    /* Required non-NULL IN step callback. */
    OgmrInChannelStepFn step;
    /* Optional IN close callback (NULL = no-op). */
    OgmrInChannelCloseFn close;
};

/* Unified specialized OUT handler bundle registered via ogmrAdapterBuilderSetOutHandler for
 * both OUT(concept) (conceptId != 0) and OUT(NONE) (conceptId == 0).
 */
struct OgmrOutHandler {
    /* Required non-NULL when conceptId != 0; MUST be NULL when conceptId == 0 (OUT(NONE)). */
    OgmrOutChannelOpenFn open;
    /* Required non-NULL pulse settlement callback. */
    OgmrOutChannelPulseFn pulse;
    /* Required non-NULL stream settlement callback. */
    OgmrOutChannelStreamFn stream;
    /* Required non-NULL when conceptId != 0; MUST be NULL when conceptId == 0 (OUT(NONE)). */
    OgmrOutChannelCloseFn close;
};

/* ========================================================================= */
/* 6. Exported C11 Functions (89)                                            */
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

/* --- Lexicon Authoring, Inspection & Lifecycle (24) --- */

/* Creates a single-owner mutable OgmrLexiconBuilder associated with context. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(OgmrContext context, OgmrLexiconBuilder* outBuilder);

/* Atomically imports all measures, concepts, and conversions from sourceLexicon, preserving
 * IDs. Repeated imports of the same ID are idempotent; resets the previous GetLastError
 * diagnostic on entry, and on failure leaves prior staged authored content and Context ID
 * allocator state unchanged.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(OgmrLexiconBuilder builder, OgmrLexicon sourceLexicon);

/* Registers a new measure with a non-empty unique UTF-8 name in the Measure namespace and
 * allocates a Context-unique OgmrMeasureId. Resets the previous GetLastError diagnostic on
 * entry; failure leaves prior staged authored content and Context ID allocator state
 * unchanged.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);

/* Adds a directed conversion edge (fromId -> toId) with conversion rate and fractional loss.
 * Parallel edges are permitted; compilation selects the canonical optimal route. Resets the
 * previous GetLastError diagnostic on entry; failure leaves prior staged authored content
 * and Context ID allocator state unchanged.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(OgmrLexiconBuilder builder, OgmrMeasureId fromId, OgmrMeasureId toId, double rate, double loss);

/* Registers a named concept in builder with an optional measure whitelist and validated
 * parameter range descriptors, writing its Context-unique OgmrConceptId. Resets the previous
 * GetLastError diagnostic on entry; failure leaves prior staged authored content and Context
 * ID allocator state unchanged.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(OgmrLexiconBuilder builder, const OgmrConceptDesc* desc, OgmrConceptId* outConceptId);

/* Parses and validates an ogmr-lexicon/1.0.0 UTF-8 JSON document (OGMR_STRLEN permitted; see
 * spec/interface.md Section 4 and spec/schemas/), optionally importing imports first, and
 * atomically replaces staged content on success. Resets the previous GetLastError diagnostic
 * on entry; temporary parse buffers use the OgmrContext allocator and are freed before
 * return. On failure, leaves prior staged authored content and Context ID allocator state
 * unchanged, populates *outError (OgmrJsonError, if non-NULL), and records any semantic
 * validation failure in ogmrLexiconBuilderGetLastError.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderLoadJson(OgmrLexiconBuilder builder, uint32_t importCount, const OgmrLexicon* imports, OgmrStringView json, OgmrJsonError* outError);

/* Clears all staged measures, concepts, and conversions while keeping capacity and
 * OgmrContext binding. Context IDs are never recycled and previously built lexicons stay
 * unaffected.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderClear(OgmrLexiconBuilder builder);

/* Validates global no-arbitrage in exact rational arithmetic (prod(rate / (1 - loss)) <= 1
 * on every cycle) and compiles canonical optimal conversion routes into an immutable
 * OgmrLexicon. Preserves prior staged authored content, resets
 * ogmrLexiconBuilderGetLastError on entry (when accepted), and records a structured
 * OgmrValidationError whenever validation fails (non-validation failures such as a NULL
 * outLexicon returning OGMR_STATUS_INVALID_ARGUMENT or OGMR_STATUS_OUT_OF_MEMORY do not
 * produce a validation error; always key on code, see OgmrValidationError.value).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(OgmrLexiconBuilder builder, OgmrLexicon* outLexicon);

/* Copies the most recent structured static validation error stored on builder into *outError
 * without allocating or mutating builder state. Read-only queries preserve the stored
 * diagnostic; an accepted mutable builder operation resets the previous diagnostic on entry
 * and records a new structured validation error when validation fails (zeroed initially and
 * after Clear or any non-failing mutable operation).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderGetLastError(OgmrLexiconBuilder builder, OgmrValidationError* outError);

/* Releases a single-owner mutable OgmrLexiconBuilder (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);

/* Atomically increments the reference count of an immutable OgmrLexicon (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrLexiconAddRef(OgmrLexicon lexicon);

/* Atomically decrements the reference count of an immutable OgmrLexicon (NULL-safe no-op;
 * retained internally by dependent Graphs and Builders).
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

/* Serializes lexicon to canonical ogmr-lexicon/1.0.0 UTF-8 JSON (see spec/interface.md
 * Section 4 and spec/schemas/) using its OgmrContext allocator, delivers the borrowed UTF-8
 * slice synchronously to OgmrStringSinkFn sink(userdata, text), and frees all temporary
 * buffers before returning.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconDumpJson(OgmrLexicon lexicon, OgmrStringSinkFn sink, void* userdata);

/* --- Graph Authoring, Composition, Inspection & Lifecycle (23) --- */

/* Creates a single-owner mutable OgmrGraphBuilder bound to compiled lexicon. */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderCreate(OgmrLexicon lexicon, OgmrGraphBuilder* outBuilder);

/* Adds a direct local node (instanceId == 0) to builder, validating its measure against the
 * concept whitelist and checking parameter arity, and writes its 1-based unified OgmrNodeId.
 * Resets the previous GetLastError diagnostic on entry; failure leaves prior staged authored
 * content unchanged and records any structured validation error in GetLastError.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddNode(OgmrGraphBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);

/* Instantiates compiled child graph (with any entryCount >= 0, including nested child
 * graphs) as a contiguous node slice in builder, copying its internal nodes and channels
 * with provenance, and writes its 1-based OgmrInstanceId. All Measure and Concept IDs used
 * by graph must share builder's OgmrContext and exist in builder's target OgmrLexicon.
 * Resets the previous GetLastError diagnostic on entry; failure leaves prior staged authored
 * content unchanged and records any unresolved Measure/Concept error in GetLastError.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddInstance(OgmrGraphBuilder builder, OgmrGraph graph, OgmrInstanceId* outInstanceId);

/* Maps a 1-based graphNodeId inside child instance instanceId to its unified 1-based
 * OgmrNodeId in builder (firstNodeId + (graphNodeId - 1)) for use in
 * ogmrGraphBuilderAddChannel.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderGetInstanceNode(OgmrGraphBuilder builder, OgmrInstanceId instanceId, OgmrNodeId graphNodeId, OgmrNodeId* outNodeId);

/* Adds a direct directed internal channel (instanceId == 0) connecting any two unified nodes
 * (fromNodeId -> toNodeId) in builder (local or instantiated) with bandwidth >= 0.0 (0.0 and
 * +INFINITY both denote unbounded infinite capacity) and finite sub-Markovian weight in
 * [0.0, 1.0]. Resets the previous GetLastError diagnostic on entry; failure leaves prior
 * staged authored content unchanged and records any OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND
 * error in GetLastError.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddChannel(OgmrGraphBuilder builder, const OgmrChannelDesc* desc);

/* Parses and validates an ogmr-graph/1.0.0 UTF-8 JSON document (OGMR_STRLEN permitted; see
 * spec/interface.md Section 4 and spec/schemas/), resolving external subgraph references
 * from graphs (OgmrNamedGraph entries must have unique non-empty names and may alias the
 * same OgmrGraph handle), and atomically replaces staged content on success. Resets the
 * previous GetLastError diagnostic on entry; temporary parse buffers use the OgmrContext
 * allocator and are freed before return. On failure, leaves prior staged authored content
 * unchanged, populates *outError (OgmrJsonError, if non-NULL), and records any semantic
 * validation failure in ogmrGraphBuilderGetLastError (zeroing instanceId and nodeId when the
 * error occurred inside an inline nested subgraph rather than at a root-graph node).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderLoadJson(OgmrGraphBuilder builder, uint32_t graphCount, const OgmrNamedGraph* graphs, OgmrStringView json, OgmrJsonError* outError);

/* Clears all staged nodes, child instances, and channels while keeping capacity and
 * OgmrLexicon binding, restarting both OgmrNodeId and OgmrInstanceId numbering at 1.
 * Previously built graphs stay unaffected.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderClear(OgmrGraphBuilder builder);

/* Validates and compiles staged nodes, child subgraph instances, and channels into an
 * immutable OgmrGraph retaining its lossless authored surface, child instance DAG, and
 * bidirectional provenance. Tolerates outgoing (node, exit) binary64 weight sums in (1, 1 +
 * n * 2^-52] via 1-ULP downward weight projection into Core IR (see Section 1.1) while
 * preserving authored weights unchanged. Compiles Core IR whenever entryCount >= 1;
 * non-empty 0-entry graphs succeed as reusable subgraphs (entryCount == 0, rejected at
 * ogmrAdapterValidateGraph and ogmrExecutionCreate). Preserves prior staged authored
 * content, resets ogmrGraphBuilderGetLastError on entry (when accepted), and records a
 * structured OgmrValidationError whenever validation fails (non-validation failures such as
 * a NULL outGraph returning OGMR_STATUS_INVALID_ARGUMENT or OGMR_STATUS_OUT_OF_MEMORY do not
 * produce a validation error).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderBuild(OgmrGraphBuilder builder, OgmrGraph* outGraph);

/* Copies the most recent structured static validation error stored on builder into *outError
 * without allocating or mutating builder state. Read-only queries (including
 * ogmrGraphBuilderGetInstanceNode and ogmrGraphBuilderGetLastError) preserve the stored
 * diagnostic; an accepted mutable builder operation resets the previous diagnostic on entry
 * and records a new structured validation error when validation fails (zeroed initially and
 * after Clear or any non-failing mutable operation).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderGetLastError(OgmrGraphBuilder builder, OgmrValidationError* outError);

/* Releases a single-owner mutable OgmrGraphBuilder (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrGraphBuilderRelease(OgmrGraphBuilder builder);

/* Atomically increments the reference count of an immutable OgmrGraph (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrGraphAddRef(OgmrGraph graph);

/* Atomically decrements the reference count of an immutable OgmrGraph (NULL-safe no-op;
 * retained internally by dependent GraphBuilders, parent OgmrGraphs, and active Executions).
 */
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);

/* Returns the total number of unified nodes in graph, or 0 if graph == NULL. */
OGMR_API uint32_t OGMR_CALL ogmrGraphGetNodeCount(OgmrGraph graph);

/* Writes read-only metadata and provenance (id = index + 1, instanceId, sourceNodeId) for
 * the index-th unified node (0-based) into *outInfo. Borrowed outInfo->params stays valid
 * while graph is alive.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetNodeAt(OgmrGraph graph, uint32_t index, OgmrNodeInfo* outInfo);

/* Writes read-only metadata and provenance for 1-based unified nodeId into *outInfo.
 * Borrowed outInfo->params stays valid while graph is alive.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetNodeInfo(OgmrGraph graph, OgmrNodeId nodeId, OgmrNodeInfo* outInfo);

/* Returns the total number of internal channels in graph, or 0 if graph == NULL. */
OGMR_API uint32_t OGMR_CALL ogmrGraphGetChannelCount(OgmrGraph graph);

/* Writes read-only metadata and provenance (instanceId == 0 for direct channels or owning
 * 1-based child OgmrInstanceId) for the index-th internal channel (0-based) into *outInfo.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetChannelAt(OgmrGraph graph, uint32_t index, OgmrChannelInfo* outInfo);

/* Returns the number of direct child subgraph instances recorded in graph, or 0 if graph ==
 * NULL.
 */
OGMR_API uint32_t OGMR_CALL ogmrGraphGetInstanceCount(OgmrGraph graph);

/* Writes read-only metadata for the index-th direct child subgraph instance (0-based, id =
 * index + 1) into *outInfo. Borrowed outInfo->graph stays valid while graph is alive (call
 * ogmrGraphAddRef to retain independently).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetInstanceAt(OgmrGraph graph, uint32_t index, OgmrInstanceInfo* outInfo);

/* Writes read-only metadata for 1-based direct child subgraph instanceId into *outInfo.
 * Borrowed outInfo->graph stays valid while graph is alive (call ogmrGraphAddRef to retain
 * independently).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetInstanceInfo(OgmrGraph graph, OgmrInstanceId instanceId, OgmrInstanceInfo* outInfo);

/* Returns the number of canonical automatic IN entries in graph (0 for graph == NULL or a
 * valid 0-entry reusable subgraph).
 */
OGMR_API uint32_t OGMR_CALL ogmrGraphGetEntryCount(OgmrGraph graph);

/* Writes read-only metadata (measureId and Core-derived topologyBandwidth) for the index-th
 * canonical automatic IN entry (0-based, in canonical opening order) into *outInfo.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetEntryAt(OgmrGraph graph, uint32_t index, OgmrGraphEntryInfo* outInfo);

/* Serializes graph to canonical flat ogmr-graph/1.0.0 UTF-8 JSON (see spec/interface.md
 * Section 4 and spec/schemas/) using its OgmrContext allocator, delivers the borrowed UTF-8
 * slice synchronously to OgmrStringSinkFn sink(userdata, text), and frees all temporary
 * buffers before returning.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrGraphDumpJson(OgmrGraph graph, OgmrStringSinkFn sink, void* userdata);

/* --- Stateless Adapter Building & Lifecycle (23) --- */

/* Creates a single-owner mutable OgmrAdapterBuilder associated with context (all callbacks
 * and specialized handlers cleared, strictFlags = OGMR_ADAPTER_STRICT_NONE,
 * unhandledLocusPolicy = OGMR_UNHANDLED_LOCUS_POLICY_REST).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderCreate(OgmrContext context, OgmrAdapterBuilder* outBuilder);

/* Configures or clears (NULL = default +INFINITY bandwidth, outLocus = inLocus, stay open)
 * the optional global fallback inChannelOpen callback on builder.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelOpen(OgmrAdapterBuilder builder, OgmrInChannelOpenFn fn);

/* Configures or clears (NULL) the global fallback inChannelStep callback on builder
 * (required when global inChannelOpen/inChannelClose are set or no specialized IN handler is
 * registered).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelStep(OgmrAdapterBuilder builder, OgmrInChannelStepFn fn);

/* Configures or clears (NULL = no-op) the optional global fallback inChannelClose callback
 * on builder.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelClose(OgmrAdapterBuilder builder, OgmrInChannelCloseFn fn);

/* Configures or clears (NULL) the global fallback outChannelOpen callback on builder
 * (invoked only for OUT(concept) with conceptId != 0; global OUT callbacks must be either
 * all 4 set or all 4 NULL at build time).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelOpen(OgmrAdapterBuilder builder, OgmrOutChannelOpenFn fn);

/* Configures or clears (NULL) the global fallback outChannelPulse callback on builder
 * (handles instantaneous PULSE with B_eff == +INFINITY and discrete OUT(NONE); global OUT
 * callbacks must be either all 4 set or all 4 NULL at build time).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelPulse(OgmrAdapterBuilder builder, OgmrOutChannelPulseFn fn);

/* Configures or clears (NULL) the global fallback outChannelStream callback on builder
 * (handles CONTINUOUS, PULSE with finite B_eff, and coalesced continuous OUT(NONE); global
 * OUT callbacks must be either all 4 set or all 4 NULL at build time).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelStream(OgmrAdapterBuilder builder, OgmrOutChannelStreamFn fn);

/* Configures or clears (NULL) the global fallback outChannelClose callback on builder
 * (paired 1:1 with outChannelOpen under natural termination and cancellation;
 * ogmrExecutionRelease skips callbacks; never called for OUT(NONE); global OUT callbacks
 * must be either all 4 set or all 4 NULL at build time).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelClose(OgmrAdapterBuilder builder, OgmrOutChannelCloseFn fn);

/* Configures or clears the optional global N-ary mergeLoci callback on builder (invoked when
 * no locus-specific mergeLociForLocus override applies). Core uses the deterministic
 * first-maximum-weight fallback whenever mergeLoci is NULL, returns OGMR_FALSE, or does not
 * call ogmrLocusSinkWrite successfully.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetMergeLoci(OgmrAdapterBuilder builder, OgmrMergeLociFn fn);

/* Configures or clears (NULL) the optional runtime clamping, activation-limit, and
 * unhandled-locus diagnostic callback on builder.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetDiagnostic(OgmrAdapterBuilder builder, OgmrDiagnosticFn fn);

/* Configures or clears (NULL suppresses cancelResidual notifications only; open-channel
 * inChannelClose / outChannelClose callbacks still run during ogmrExecutionCancel) the
 * optional topology-agnostic cancelResidual callback on builder.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetCancelResidual(OgmrAdapterBuilder builder, OgmrCancelResidualFn fn);

/* Configures the 5-bit OgmrAdapterStrictFlags bitmask on builder controlling which global or
 * wildcard fallbacks are permitted during static graph validation and runtime handler
 * dispatch (default OGMR_ADAPTER_STRICT_NONE = 0; reset to 0 by ogmrAdapterBuilderClear).
 * Rejects any unknown bit outside OGMR_ADAPTER_STRICT_ALL (0x1F).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetStrictFlags(OgmrAdapterBuilder builder, uint32_t strictFlags);

/* Configures the runtime routing policy applied when an arriving OUT(concept) channel's
 * classified locusTag has no matching handler (default OGMR_UNHANDLED_LOCUS_POLICY_REST;
 * reset to REST by ogmrAdapterBuilderClear).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetUnhandledLocusPolicy(OgmrAdapterBuilder builder, OgmrUnhandledLocusPolicy policy);

/* Configures or clears (NULL = disabled, treating every locus as tag 0) the optional
 * stateless classifyLocus callback on builder. When NULL, locus-specific (locusTag != 0)
 * handlers and mergeLociForLocus overrides are unreachable and excluded from static graph
 * coverage.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetClassifyLocus(OgmrAdapterBuilder builder, OgmrClassifyLocusFn fn);

/* Registers, replaces, or removes (handler == NULL, idempotent) a specialized IN channel
 * handler bundle for (locusTag, measureId) on builder (locusTag == 0 matches any locus;
 * measureId MUST be non-zero). Precedence at channel open: (L, m) [when L != 0] > (0, m) >
 * global (0, 0) [when !STRICT_IN].
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInHandler(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId, const OgmrInHandler* handler);

/* Registers, replaces, or removes (handler == NULL, idempotent) a specialized OUT handler
 * bundle for (locusTag, measureId, conceptId) on builder. When conceptId != 0
 * (OUT(concept)), locusTag and measureId may be 0 or non-zero and handler != NULL requires
 * all four callbacks (open, pulse, stream, close) non-NULL. When conceptId == 0 (OUT(NONE)),
 * keys (0, 0, 0), (0, m, 0), and (L, m, 0) are valid while (L != 0, 0, 0) is rejected to
 * prevent diamond ambiguity, and handler != NULL requires open == NULL && close == NULL &&
 * pulse != NULL && stream != NULL.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutHandler(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId, OgmrConceptId conceptId, const OgmrOutHandler* handler);

/* Registers, replaces, or removes (fn == NULL, idempotent) a locus-specific mergeLoci
 * override for non-zero locusTag on builder. Invoked when classifyLocus != NULL and all
 * entryCount >= 2 incoming merge entries classify to the same non-zero locusTag (if that
 * override returns OGMR_FALSE or omits a successful ogmrLocusSinkWrite, Core falls back
 * directly to the deterministic first-maximum-weight entry without invoking global
 * mergeLoci); otherwise Core falls back to global mergeLoci and then the deterministic
 * first-maximum-weight fallback.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetMergeLociForLocus(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMergeLociFn fn);

/* Clears all global callbacks, specialized IN/OUT handlers, classifyLocus, mergeLociForLocus
 * overrides, resets strictFlags to OGMR_ADAPTER_STRICT_NONE (0) and unhandledLocusPolicy to
 * OGMR_UNHANDLED_LOCUS_POLICY_REST (0), while retaining its OgmrContext binding. Previously
 * built OgmrAdapter handles are unaffected.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderClear(OgmrAdapterBuilder builder);

/* Validates global/specialized handler completeness and compiles a stateless immutable
 * OgmrAdapter reusable across Executions and worlds. Global IN fallback must be either valid
 * (inChannelStep != NULL) or completely unset (inChannelOpen == NULL && inChannelStep ==
 * NULL && inChannelClose == NULL with at least one ogmrAdapterBuilderSetInHandler
 * registration). Global OUT fallback must be either complete (all four of outChannelOpen,
 * outChannelPulse, outChannelStream, outChannelClose non-NULL) or completely unset (all four
 * NULL). Partial global IN or OUT callback sets and adapters with no global or specialized
 * IN handler are rejected with OGMR_STATUS_VALIDATION_FAILED. Leaves builder intact.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderBuild(OgmrAdapterBuilder builder, OgmrAdapter* outAdapter);

/* Releases a single-owner mutable OgmrAdapterBuilder (NULL-safe no-op). */
OGMR_API void OGMR_CALL ogmrAdapterBuilderRelease(OgmrAdapterBuilder builder);

/* Atomically increments the reference count of a stateless immutable OgmrAdapter (NULL-safe
 * no-op).
 */
OGMR_API void OGMR_CALL ogmrAdapterAddRef(OgmrAdapter adapter);

/* Pure, thread-safe read-only pre-flight check performing the exact static coverage
 * validation run by ogmrExecutionCreate. Verifies that adapter and graph share the same
 * OgmrContext, ogmrGraphGetEntryCount(graph) >= 1, and every automatic IN entry,
 * OUT(concept) node, and static OUT(NONE) emission requirement is covered on the compiled
 * projected graph under adapter's strictFlags, classifyLocus, and unhandledLocusPolicy
 * (locus-specific L != 0 handlers never satisfy static coverage when classifyLocus == NULL
 * or OGMR_ADAPTER_STRICT_LOCUS_TOTAL is enabled). Static OUT(NONE) requirements cover all
 * five emission sources: (1) incomplete projected routing splits (< 1.0 after binary64 1-ULP
 * downward projection on conceptless NONE or concept MATCH/REST), (2) LIF threshold storage
 * or positive leakage (threshold > 0.0 or leak > 0.0), (3) lossy measure conversion hops
 * along positive-weight edges' canonical routes (including intermediate hop source measures
 * attributed to the edge's source nodeId), (4a) non-LIF nodes reachable along zero-latency
 * positive-weight non-LIF edges from any directed non-LIF zero-latency cycle (quantum
 * cutoff) and (4b) concept nodes lying on any positive-weight infinite-bandwidth directed
 * cycle including LIF-mediated cycles (blocked re-entry), and (5) concept nodes with
 * uncovered (0, m, c) dispatch when unhandledLocusPolicy ==
 * OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE. When outError != NULL, zeroes *outError on entry and
 * populates structured failure fields on OGMR_STATUS_VALIDATION_FAILED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterValidateGraph(OgmrAdapter adapter, OgmrGraph graph, OgmrValidationError* outError);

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

/* Schedules IN channel closure at the end of the current inChannelStep callback and delivers
 * optional inChannelClose(OGMR_CLOSE_REASON_BY_WORLD).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextClose(OgmrInChannelContext context);

/* Records external consumption drawn from budget on an OUT(concept) channel during
 * outChannelPulse or outChannelStream (last write wins; default 0.0). Values < 0.0,
 * non-finite, or > budget clamp to [0.0, budget] with OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextConsume(OgmrOutChannelContext context, double amount);

/* Appends a target coupling share (gain >= 0.0) on an OUT(concept) outChannelPulse or
 * outChannelStream call, applied to the unconsumed residual pool (plus unsealed remainder on
 * close); if the gains appended during that single output callback sum above 1.0, Core
 * normalizes them proportionally with OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextAddMatch(OgmrOutChannelContext context, OgmrBytesView hitLocus, double gain);

/* Updates the persistent world-owned outLocus inside outChannelPulse or outChannelStream on
 * OUT(concept) (copied immediately; last write wins), isolated from inLocus and carried on
 * subsequent callbacks and downstream exits.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextSetOutLocus(OgmrOutChannelContext context, OgmrBytesView outLocus);

/* On outChannelStream, schedules channel closure (OGMR_CLOSE_REASON_BY_WORLD) and q_after
 * unsealing into the MATCH/REST pool (PULSE origin) at the end of the current output
 * settlement, before subsequent cascade processing. During outChannelPulse, performs a pure
 * no-op returning OGMR_STATUS_OK (pulse channels always close with
 * OGMR_CLOSE_REASON_DEPLETED).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextClose(OgmrOutChannelContext context);

/* Copies a merged locus payload into an active OgmrLocusSink during mergeLoci (last
 * successful write wins). Core falls back to the deterministic first-maximum-weight input
 * locus whenever mergeLoci is NULL, returns OGMR_FALSE, or does not call ogmrLocusSinkWrite
 * successfully.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);

/* --- Execution Lifecycle (5) --- */

/* Creates an ACTIVE OgmrExecution binding executable graph (ogmrGraphGetEntryCount(graph) >=
 * 1) and adapter (copying *desc and initialLocus bytes). Runs the exact static graph
 * coverage check of ogmrAdapterValidateGraph before allocating execution state, and invokes
 * no Adapter callbacks; automatic IN channels open on the first step. Rejects valid 0-entry
 * reusable graphs and uncovered graphs under adapter's strictFlags, classifyLocus, and
 * unhandledLocusPolicy with OGMR_STATUS_VALIDATION_FAILED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCreate(OgmrGraph graph, OgmrAdapter adapter, const OgmrExecutionDesc* desc, OgmrExecution* outExecution);

/* Advances an ACTIVE Execution by dTau >= 0.0, forwarding userdata to every Adapter callback
 * invoked during the call. A zero-duration step (dTau == 0.0) provides zero finite-bandwidth
 * transfer capacity: open IN channels still receive zero-budget steps, instantaneous work
 * and explicit closure/unsealing may run, and Stage 3 protects continuous concept channels
 * from ordinary depletion closure (see Tier 1 Section 4).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionStep(OgmrExecution execution, double dTau, void* userdata);

/* Cancels an ACTIVE Execution, delivering inChannelClose / outChannelClose with
 * OGMR_CLOSE_REASON_CANCELLED and userdata to all open IN and OUT(concept) channels, then
 * draining all positive held residual measure in canonical four-pass order (outChannels,
 * nodeAcc, intBufs, pendingTokens) into the cancelled ledger column while invoking optional
 * cancelResidual (without stepping or cascading), zeroing physical held measure, and
 * transitioning to CANCELLED. Binary64 overflow chunking, downward projection, and
 * sub-DBL_TRUE_MIN omission for drained residual slots follow Section 1.1.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCancel(OgmrExecution execution, void* userdata);

/* Returns OGMR_EXECUTION_STATE_FINISHED (0) for NULL or naturally drained Executions,
 * OGMR_EXECUTION_STATE_ACTIVE (1), or OGMR_EXECUTION_STATE_CANCELLED (2). Accepts NULL or a
 * live handle only (never a released handle).
 */
OGMR_API OgmrExecutionState OGMR_CALL ogmrExecutionGetState(OgmrExecution execution);

/* Destroys execution (NULL-safe no-op) without invoking Adapter callbacks, ending the
 * handle's usable lifetime. Call ogmrExecutionCancel beforehand if open channels require
 * close notifications.
 */
OGMR_API void OGMR_CALL ogmrExecutionRelease(OgmrExecution execution);

#ifdef __cplusplus
} /* extern "C" */
#endif

#endif /* OGMR_H */
