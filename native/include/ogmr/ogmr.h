/**
 * @file ogmr.h
 * @brief OGMR Core C11 ABI — Spec v0.9 (Native Implementation Patch 0 -> 0.9.0)
 *
 * Architectural pillars (36 flat orthogonal C11 functions; zero unions; zero nested pointer arrays):
 *  - Pure G = (V, E) surface graph: Patterns contain ONLY Nodes and internal Channels (B > 0).
 *    - Auto-OUT: any Node with conceptId != 0 automatically acts on WORLD via an OUT channel.
 *    - Auto-IN : on BuildGraph, any Node with conceptId == 0 and internal in-degree == 0
 *                automatically opens an entry IN channel in Order-B canonical topological signature order
 *                (requires >= 1 on a runnable Graph).
 *    - Zero AddEntry, zero AddWorldOut, zero Port, zero Bridge, zero 0 = WORLD overload.
 *  - Context-unique IDs + separate Measure/Concept non-empty unique names per Lexicon + Import:
 *    cross-lexicon bridging is simply a merged Lexicon (Import A, Import B, AddConversion)
 *    with one global Bellman-Ford no-arbitrage check and one global lexicographic APSP table.
 *  - Zero boundary B in Graph/Builder: Core derives read-only transitive unit-consistent topologyBandwidth
 *    across stateless routers from incident internal edges and openChannel authoritatively returns B_eff in [0, +INFINITY].
 *  - Pure-callback Paradigm A with first-class arena-owned OgmrChannel handle (NULL = none; zero refcount,
 *    zero channelUserdata, zero out-of-callback mutators), compile-time-scoped OgmrOpenContext / OgmrStepContext,
 *    O(1) ogmrChannelGetRun(ch), single payload-free ogmrChannelWake(ch), and zero-callback Create / Release.
 *  - General ABI contracts:
 *    - Output clearing: every function taking a non-NULL *out* handle or ID pointer unconditionally clears
 *      it to NULL or 0 (OGMR_*_ID_NONE) on entry before validating any other arguments.
 *    - Null-safe release: all 8 ogmr*Release(NULL) functions are safe no-ops.
 *    - Concurrency & reentrancy: compiled immutable assets (OgmrLexicon, OgmrPattern, OgmrGraph) may be
 *      shared concurrently across threads; mutable builders, OgmrContext ID allocation, and each OgmrRun
 *      require external synchronization if shared across threads. Non-reentrancy (OGMR_STATUS_REENTRANT_CALL)
 *      is scoped per OgmrRun (callbacks on runA must not call ogmrRunStep, ogmrRunCancel, ogmrRunRelease,
 *      or ogmrChannelWake on runA; read-only ogmrRunGetState and ogmrChannelGetRun are permitted, and distinct Runs are independent).
 *  - Read-only reflection / Lexicon lookup / ledger query APIs and JSON helpers are deferred non-core profiles.
 */

#ifndef OGMR_H
#define OGMR_H

#include <stddef.h>
#include <stdint.h>

/* ========================================================================= */
/* 1. ABI Export, Calling Convention & Version                               */
/* ========================================================================= */

/* Protocol & ABI compatibility baseline (`MAJOR.MINOR`) is locked to the OGMR
 * formal specification by Gate 3A `_Static_assert`. `OGMR_VERSION_PATCH` is the
 * independent native implementation/API patch counter (bug fixes & optimizations
 * with zero semantic or ABI change) and evolves independently of `formal/`. */
#define OGMR_VERSION_MAJOR 0u
#define OGMR_VERSION_MINOR 9u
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
/* 2. Fundamental Value Types, Sentinels & Status                            */
/* ========================================================================= */

typedef uint32_t OgmrBool;
#define OGMR_FALSE ((OgmrBool)0u)
#define OGMR_TRUE  ((OgmrBool)1u)

/** Pass as OgmrStringView.length when data is a NUL-terminated UTF-8 C string. */
#define OGMR_STRLEN SIZE_MAX

/**
 * All valid value IDs are allocated and returned by Core; 0 is ALWAYS reserved as NONE / INVALID.
 *  - OgmrMeasureId / OgmrConceptId are globally unique within an OgmrContext (never collide across Lexicons).
 *  - OgmrNodeId is 1-based and local to its Pattern; OgmrInstanceId is 1-based and local to its Composition.
 */
typedef uint32_t OgmrMeasureId;
typedef uint32_t OgmrConceptId;
typedef uint32_t OgmrNodeId;
typedef uint32_t OgmrInstanceId;

#define OGMR_MEASURE_ID_NONE  ((OgmrMeasureId)0u)
#define OGMR_CONCEPT_ID_NONE  ((OgmrConceptId)0u)
#define OGMR_NODE_ID_NONE     ((OgmrNodeId)0u)
#define OGMR_INSTANCE_ID_NONE ((OgmrInstanceId)0u)

/**
 * Non-owning opaque byte slice (world Locus x). Must satisfy: size == 0 || data != NULL.
 * Alignment guarantee: every non-empty OgmrBytesView.data passed BY Core to any Adapter callback
 * is aligned to at least max(16, alignof(max_align_t)) bytes (16 bytes on 64-bit platforms; data == NULL when size == 0), so C/C++ Adapters
 * may safely cast data directly to standard-layout structs without unaligned-access undefined behavior.
 */
typedef struct OgmrBytesView {
    const void* data;
    size_t      size;
} OgmrBytesView;

/**
 * Non-owning UTF-8 byte slice (not required to be NUL-terminated unless length == OGMR_STRLEN).
 * Must satisfy: length == 0 || data != NULL. Length is measured in UTF-8 bytes (not codepoints).
 */
typedef struct OgmrStringView {
    const char* data;
    size_t      length;
} OgmrStringView;

/**
 * Closed non-empty real numeric range [min, max] allowing single-sided or double-sided unbounded endpoints.
 * Must satisfy: !isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max.
 */
typedef struct OgmrRange {
    double min;
    double max;
} OgmrRange;

/**
 * Uniform ID & handle validation contract across all authoring, query, and runtime functions:
 *  - Passing 0 (OGMR_*_ID_NONE) or NULL where a valid ID/handle is required returns OGMR_STATUS_INVALID_ARGUMENT.
 *  - Passing an unknown non-zero ID returns OGMR_STATUS_NOT_FOUND.
 *  - Passing a closed OgmrChannel, terminal OUT(NONE) sink, or non-ACTIVE OgmrRun returns OGMR_STATUS_INVALID_STATE.
 */
typedef enum OgmrStatus {
    OGMR_STATUS_OK                = 0,
    OGMR_STATUS_INVALID_ARGUMENT  = 1, /* NULL ptr, empty name, NaN/invalid float, bad range/arity, B <= 0, 0 ID */
    OGMR_STATUS_INVALID_STATE     = 2, /* Expired callback context, non-active run, closed channel, terminal OUT(NONE) op */
    OGMR_STATUS_VALIDATION_FAILED = 3, /* Arbitrage cycle, weight sum > 1, non-contractive B=inf cycle, 0 auto-IN */
    OGMR_STATUS_ALREADY_EXISTS    = 4, /* Duplicate measure/concept name or conflicting Import name collision */
    OGMR_STATUS_REENTRANT_CALL    = 5, /* ogmrRunStep, ogmrRunCancel, or ogmrChannelWake invoked from inside an Adapter callback on that Run */
    OGMR_STATUS_NOT_FOUND         = 6, /* Unknown non-zero measure/concept/node/instance ID */
    OGMR_STATUS_OUT_OF_MEMORY     = 7, /* Allocator returned NULL */
    OGMR_STATUS_FORCE32           = 0x7FFFFFFF
} OgmrStatus;

/* ========================================================================= */
/* 3. Opaque Handles (4 Assets + 3 Builders + 2 Runtime + 3 Scoped Tokens)   */
/* ========================================================================= */

/** Engine context (allocator + engine-level numerical/DoS guards + global Measure/Concept ID counter). */
typedef struct OgmrContextImpl*            OgmrContext;

/** Compiled immutable assets (internally retained by dependents; safe to release in any order; Release(NULL) is a no-op). */
typedef struct OgmrLexiconImpl*            OgmrLexicon;
typedef struct OgmrPatternImpl*            OgmrPattern;
typedef struct OgmrGraphImpl*              OgmrGraph;

/** Authoring builders (explicitly released via ogmr*BuilderRelease; Build/BuildGraph leaves builder intact). */
typedef struct OgmrLexiconBuilderImpl*     OgmrLexiconBuilder;
typedef struct OgmrPatternBuilderImpl*     OgmrPatternBuilder;
typedef struct OgmrCompositionBuilderImpl* OgmrCompositionBuilder;

/** Single-owner mutable runtime instance (Release(NULL) is a no-op). */
typedef struct OgmrRunImpl*                OgmrRun;

/**
 * First-class arena-owned boundary channel handle (NULL = none; zero refcount; zero channelUserdata).
 * Remains memory-valid inside its owning OgmrRun's arena until ogmrRunRelease (after close, ogmrChannelWake
 * safely returns OGMR_STATUS_INVALID_STATE without use-after-free). Never collides across concurrent Runs.
 */
typedef struct OgmrChannelImpl*            OgmrChannel;

/** Scoped non-owning callback tokens valid ONLY during their corresponding Adapter callback invocation. */
typedef struct OgmrOpenContextImpl*        OgmrOpenContext;
typedef struct OgmrStepContextImpl*        OgmrStepContext;
typedef struct OgmrLocusSinkImpl*          OgmrLocusSink;

/* ========================================================================= */
/* 4. Context & Custom Allocator (2 Functions)                               */
/* ========================================================================= */

typedef void* (OGMR_CALL *OgmrAllocateFn)(void* userdata, size_t size, size_t alignment);
typedef void* (OGMR_CALL *OgmrReallocateFn)(void* userdata, void* ptr, size_t oldSize, size_t newSize, size_t alignment);
typedef void  (OGMR_CALL *OgmrDeallocateFn)(void* userdata, void* ptr, size_t size, size_t alignment);

/**
 * Optional custom aligned memory allocator (copied by value into OgmrContext; all 3 callbacks required if non-NULL).
 *  - alignment is guaranteed to be a non-zero power of 2; size is NOT guaranteed to be a multiple of alignment.
 *  - allocate / reallocate are never called with size == 0 or newSize == 0; reallocate receives non-NULL ptr with
 *    original (oldSize, alignment) and MUST leave ptr untouched on NULL failure; deallocate is never called with NULL.
 *  - userdata MUST outlive OgmrContext and every Lexicon / Pattern / Graph / Builder / Run derived from it.
 */
typedef struct OgmrAllocator {
    void*            userdata;
    OgmrAllocateFn   allocate;
    OgmrReallocateFn reallocate;
    OgmrDeallocateFn deallocate;
} OgmrAllocator;

/** Engine-level numerical & DoS safety configuration (zero-init uses safe defaults). */
typedef struct OgmrContextDesc {
    const OgmrAllocator* allocator;             /* NULL = standard system heap */
    uint32_t             maxActivationsPerStep; /* Synchronous cascade/LIF cap per step; 0 = default (65536) */
    double               quantumEpsilon;        /* Dimensionless relative dust ratio (rem < eps*Theta_v, amt < eps*refScale); 0.0 = default (1e-9); <0/NaN/Inf -> INVALID_ARGUMENT */
} OgmrContextDesc;

OGMR_API OgmrStatus OGMR_CALL ogmrContextCreate(
    const OgmrContextDesc* desc, /* NULL allowed = all defaults */
    OgmrContext*           outContext);

OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);

/* ========================================================================= */
/* 5. Lexicon: Multi-Source Import + Unique Names + APSP (8 Functions)       */
/* ========================================================================= */

typedef struct OgmrConceptDesc {
    OgmrStringView   name;            /* Required non-empty; unique among concepts within the Lexicon */
    OgmrMeasureId    measureId;       /* Optional bound measure (0 = unbound dimensionless/1-homogeneous operator; else must exist in builder) */
    uint32_t         paramRangeCount;
    const OgmrRange* paramRanges;     /* Must satisfy: paramRangeCount == 0 || paramRanges != NULL */
} OgmrConceptDesc;

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(
    OgmrContext         context,
    OgmrLexiconBuilder* outBuilder);

/**
 * Imports all measures, concepts, and conversions from sourceLexicon (same OgmrContext; cross-Context -> INVALID_ARGUMENT)
 * into builder, preserving their exact Context-unique IDs.
 *  - Measures and Concepts occupy two separate per-Lexicon name namespaces.
 *  - Diamond imports of the SAME ID are idempotent (deduplicated cleanly).
 *  - Different IDs sharing the SAME name within the same namespace fail with OGMR_STATUS_ALREADY_EXISTS.
 *  - Atomic on failure: if Import returns any error status, builder remains completely unmodified.
 *  - Cross-lexicon bridging is simply: Import(LexA) + Import(LexB) + AddConversion(...) + Build!
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(
    OgmrLexiconBuilder builder,
    OgmrLexicon        sourceLexicon);

/** Registers a new measure (name non-empty, unique among measures in this Lexicon) and writes its Context-unique ID. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(
    OgmrLexiconBuilder builder,
    OgmrStringView     name,
    OgmrMeasureId*     outMeasureId);

/**
 * Adds a directed measure conversion edge (fromMeasureId -> toMeasureId):
 *  - rate > 0 (finite), 0 <= loss < 1 (finite; 0 = lossless).
 *  - Multiple parallel edges between the same (fromMeasureId, toMeasureId) pair are permitted (Import-safe; APSP selects optimal).
 *  - On Build, Core enforces global no-arbitrage across all imported & added edges:
 *    every directed cycle satisfies prod(rate / (1 - loss)) <= 1, and precomputes canonical lexicographic APSP:
 *    (1. max total rate, 2. min total loss, 3. min hops, 4. lexicographically smallest OgmrMeasureId vertex sequence).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(
    OgmrLexiconBuilder builder,
    OgmrMeasureId      fromMeasureId,
    OgmrMeasureId      toMeasureId,
    double             rate,
    double             loss);

/** Registers a new concept (name non-empty, unique among concepts in this Lexicon) and writes its Context-unique ID. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(
    OgmrLexiconBuilder     builder,
    const OgmrConceptDesc* desc,
    OgmrConceptId*         outConceptId);

OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(
    OgmrLexiconBuilder builder,
    OgmrLexicon*       outLexicon);

OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);

OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);

/* ========================================================================= */
/* 6. Pure G = (V, E) Pattern & Composition Authoring (7 + 6 Functions)      */
/* ========================================================================= */

typedef enum OgmrExitKind {
    OGMR_EXIT_KIND_NONE    = 0, /* Outgoing edge from pure internal node (conceptId == 0) */
    OGMR_EXIT_KIND_FLOW    = 1, /* Outgoing static pre-split FLOW edge from world-out node (conceptId != 0) */
    OGMR_EXIT_KIND_MATCH   = 2, /* Outgoing objective contact/match edge from world-out node (conceptId != 0) */
    OGMR_EXIT_KIND_REST    = 3, /* Outgoing residual complement edge from world-out node (conceptId != 0) */
    OGMR_EXIT_KIND_FORCE32 = 0x7FFFFFFF
} OgmrExitKind;

/**
 * Surface graph node descriptor (40 bytes on 64-bit).
 * Strict measure & parameter arity:
 *  - If conceptId != OGMR_CONCEPT_ID_NONE and the concept binds a measure: measureId may be 0 (auto-inherit)
 *    or equal to concept.measureId; a non-zero mismatch fails immediately in AddNode with OGMR_STATUS_INVALID_ARGUMENT.
 *  - If conceptId == OGMR_CONCEPT_ID_NONE: paramCount MUST be 0 (else OGMR_STATUS_INVALID_ARGUMENT).
 *  - If conceptId != OGMR_CONCEPT_ID_NONE: paramCount MUST equal concept.paramRangeCount (else OGMR_STATUS_INVALID_ARGUMENT),
 *    and finite values in params[] are clamped by Core to concept.paramRanges[i].
 */
typedef struct OgmrNodeDesc {
    OgmrMeasureId measureId;  /* 0 = inherit from conceptId (required non-0 if conceptId == 0 or concept is unbound) */
    OgmrConceptId conceptId;  /* 0 = pure internal node (auto-IN if inDeg == 0); != 0 = auto world-OUT node */
    double        threshold;  /* Theta >= 0 finite (0 = router/worldOut; > 0 = LIF scalar accumulator) */
    double        leak;       /* Gamma >= 0 finite (allowed > 0 when Theta == 0 for generators; dropped on lowering) */
    uint32_t      paramCount;
    const double* params;     /* Must satisfy: paramCount == 0 || params != NULL; all entries must be finite */
} OgmrNodeDesc;

/** Pure internal directed channel fromNodeId -> toNodeId (both != 0; strictly positive bandwidth > 0). */
typedef struct OgmrChannelDesc {
    OgmrNodeId   fromNodeId; /* Must != OGMR_NODE_ID_NONE */
    OgmrNodeId   toNodeId;   /* Must != OGMR_NODE_ID_NONE */
    OgmrExitKind exitKind;   /* Must be NONE if from.conceptId == 0; FLOW/MATCH/REST if from.conceptId != 0 */
    double       weight;     /* Finite in [0, 1]; outgoing sum per node (or per exitKind) <= 1.0 */
    double       bandwidth;  /* Strictly > 0 (finite or +INFINITY) */
} OgmrChannelDesc;

/** Direct inter-pattern internal connection (fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId). */
typedef struct OgmrWireDesc {
    OgmrInstanceId fromInstanceId; /* Must != OGMR_INSTANCE_ID_NONE */
    OgmrNodeId     fromNodeId;     /* NodeId within fromInstanceId's Pattern */
    OgmrExitKind   exitKind;       /* Validated automatically against fromNodeId.conceptId */
    OgmrInstanceId toInstanceId;   /* Must != OGMR_INSTANCE_ID_NONE */
    OgmrNodeId     toNodeId;       /* NodeId within toInstanceId's Pattern */
    double         weight;         /* Finite in [0, 1]; combined with internal edges <= 1.0 */
    double         bandwidth;      /* Strictly > 0 (finite or +INFINITY) */
} OgmrWireDesc;

/**
 * Unified builder for both standalone FlowGraphs (BuildGraph) and reusable modular Patterns (Build).
 * Patterns have ZERO explicit ports or WORLD edges: Core deduces IN/OUT boundaries automatically on BuildGraph.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderCreate(
    OgmrLexicon         lexicon,
    OgmrPatternBuilder* outBuilder);

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(
    OgmrPatternBuilder  builder,
    const OgmrNodeDesc* desc,
    OgmrNodeId*         outNodeId);

OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddChannel(
    OgmrPatternBuilder     builder,
    const OgmrChannelDesc* desc);

/** Builds an immutable reusable OgmrPattern (0 auto-IN entries allowed for composable sub-modules). */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuild(
    OgmrPatternBuilder builder,
    OgmrPattern*       outPattern);

/**
 * Direct shortcut compiling a standalone Pattern into an executable CoreIR OgmrGraph:
 * deduces auto-IN (conceptId == 0 && inDeg == 0, requires >= 1) and auto-OUT (conceptId != 0),
 * validates weight sums + APSP reachability + contractive B=+INFINITY cycle rule, and derives topologyBandwidth.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuildGraph(
    OgmrPatternBuilder builder,
    OgmrGraph*         outGraph);

OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder);
OGMR_API void OGMR_CALL ogmrPatternRelease(OgmrPattern pattern);

/**
 * Modular composition builder compiled under a unified (possibly multi-imported) Lexicon.
 * Every Pattern added via AddInstance MUST belong to the same OgmrContext and have all its referenced
 * MeasureIds and ConceptIds present (imported) in the CompositionBuilder's target Lexicon.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderCreate(
    OgmrLexicon             lexicon,
    OgmrCompositionBuilder* outBuilder);

OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddInstance(
    OgmrCompositionBuilder builder,
    OgmrPattern            pattern,
    OgmrInstanceId*        outInstanceId);

OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddWire(
    OgmrCompositionBuilder builder,
    const OgmrWireDesc*    desc);

/**
 * Flattens instances & wires, deduces auto-IN (conceptId == 0 && total inDeg == 0, requires >= 1)
 * and auto-OUT (conceptId != 0), re-validates all internal and cross-instance edges under the CompositionBuilder's
 * target Lexicon (global APSP + weight sums + contractive B=+INFINITY cycle rule), and compiles to an immutable CoreIR OgmrGraph.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderBuildGraph(
    OgmrCompositionBuilder builder,
    OgmrGraph*             outGraph);

OGMR_API void OGMR_CALL ogmrCompositionBuilderRelease(OgmrCompositionBuilder builder);
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);

/* ========================================================================= */
/* 7. Pure-Callback Runtime: Paradigm A + First-Class OgmrChannel (6 + 7)    */
/* ========================================================================= */

typedef enum OgmrStepMode {
    OGMR_STEP_MODE_FIXED         = 0, /* Single-step Refill-Then-Slice (exact semigroup for continuous channels) */
    OGMR_STEP_MODE_EXACT_SUBSTEP = 1, /* Intra-step LIF threshold crossing propagates local remDt = dTau - tau0 downstream (<= 1 ordinary Stage-2 delivery per finite-bandwidth channel/step, in addition to any Stage-0 Wake) */
    OGMR_STEP_MODE_FORCE32       = 0x7FFFFFFF
} OgmrStepMode;

/** Zero-safe terminal state: 0 = FINISHED so zero-initialized status checks never false-loop. */
typedef enum OgmrRunState {
    OGMR_RUN_STATE_FINISHED  = 0,
    OGMR_RUN_STATE_ACTIVE    = 1,
    OGMR_RUN_STATE_CANCELLED = 2,
    OGMR_RUN_STATE_FORCE32   = 0x7FFFFFFF
} OgmrRunState;

typedef enum OgmrChannelDirection {
    OGMR_CHANNEL_DIRECTION_IN      = 0,
    OGMR_CHANNEL_DIRECTION_OUT     = 1,
    OGMR_CHANNEL_DIRECTION_FORCE32 = 0x7FFFFFFF
} OgmrChannelDirection;

typedef enum OgmrCloseReason {
    OGMR_CLOSE_REASON_DEPLETED  = 0, /* Natural measure depletion / Run drained */
    OGMR_CLOSE_REASON_BY_WORLD  = 1, /* Adapter called Open/StepContextClose, or IN openChannel returned B_eff == 0 */
    OGMR_CLOSE_REASON_CANCELLED = 2, /* Host called ogmrRunCancel */
    OGMR_CLOSE_REASON_FORCE32   = 0x7FFFFFFF
} OgmrCloseReason;

typedef enum OgmrDiagnosticCode {
    OGMR_DIAGNOSTIC_CODE_NONE                 = 0,
    OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED    = 1, /* openChannel returned NaN or negative B_eff; clamped to 0.0 */
    OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED     = 2, /* IN stepChannel returned NaN, +-Inf, < 0, or > budget; clamped */
    OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED     = 3, /* OUT(concept) stepChannel returned NaN or outside [0, budget]; clamped */
    OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED   = 4, /* Sum of step AddMatch gains exceeded 1.0; proportionally normalized */
    OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT = 5, /* Hit maxActivationsPerStep; remaining ready tokens/LIF held for next step */
    OGMR_DIAGNOSTIC_CODE_FORCE32              = 0x7FFFFFFF
} OgmrDiagnosticCode;

typedef struct OgmrRunDesc {
    OgmrBytesView initialLocus; /* Copied by Core on Create; passed to auto-IN channel opens */
    uint64_t      sourceTag;    /* Opaque host caster/owner tag (0 is valid and uninterpreted by Core) */
    OgmrStepMode  stepMode;     /* FIXED (0) or EXACT_SUBSTEP (1) */
} OgmrRunDesc;

/**
 * Pure channel creation payload (ZERO measure transfer; 64 bytes on 64-bit, zero padding, zero origin IDs):
 *  - For IN and terminal OUT(NONE) sinks: conceptId == OGMR_CONCEPT_ID_NONE, paramCount == 0, params == NULL.
 *  - topologyBandwidth: transitive unit-consistent bottleneck in [0, +INFINITY] (strictly positive in (0, +INFINITY]
 *    on all IN entries and reachable OUT nodes; exact 0.0 on dead unfed cyclic router SCCs; non-zero finite bounds
 *    outside binary64 range clamp to [DBL_TRUE_MIN, DBL_MAX]; +INFINITY is reserved strictly for unbounded topological
 *    capacity; always +INFINITY for OUT(NONE) sinks).
 */
typedef struct OgmrChannelOpen {
    OgmrChannel          channel;
    OgmrChannelDirection direction;
    OgmrMeasureId        measureId;
    OgmrConceptId        conceptId;
    uint32_t             paramCount;
    const double*        params;
    double               topologyBandwidth;
    OgmrBytesView        locus;
    uint64_t             sourceTag;
} OgmrChannelOpen;

/**
 * Unified measure transfer payload for ALL B_eff in [0, +INFINITY] (72 bytes on 64-bit, zero padding):
 *  - For IN and terminal OUT(NONE) sinks: conceptId == OGMR_CONCEPT_ID_NONE, paramCount == 0, params == NULL.
 *  - For OUT(concept): params points directly to the node's immutable clamped parameter array in OgmrGraph,
 *    and sourceTag carries OgmrRunDesc.sourceTag so stateless concepts require zero external channel maps.
 */
typedef struct OgmrChannelStep {
    OgmrChannel          channel;
    OgmrChannelDirection direction;
    OgmrMeasureId        measureId;
    OgmrConceptId        conceptId;  /* 0 = NONE (IN, or OUT terminal sink where full budget -> unhandled & return ignored) */
    uint32_t             paramCount;
    const double*        params;
    double               dTau;       /* Exact active duration (0.0 on pre-step wake; sub-step on EXACT_SUBSTEP or early-deplete) */
    double               budget;     /* Scalar cap (+INFINITY on unlimited IN; 0.0 on pre-step wake) */
    OgmrBytesView        locus;
    uint64_t             sourceTag;
} OgmrChannelStep;

/**
 * Guaranteed channel close payload (64 bytes on 64-bit):
 *  - Carries the node's clamped (paramCount, params) and Run sourceTag so reversible concepts
 *    (e.g. buffs/shields) can revert world modulations without an external channel map.
 */
typedef struct OgmrChannelClose {
    OgmrChannel          channel;
    OgmrChannelDirection direction;
    OgmrMeasureId        measureId;
    OgmrConceptId        conceptId;
    OgmrCloseReason      reason;
    uint32_t             paramCount;
    const double*        params;
    OgmrBytesView        locus;
    uint64_t             sourceTag;
} OgmrChannelClose;

/** Weighted locus entry passed to mergeLoci (weight > 0 is raw unnormalized scalar measure; need not sum to 1). */
typedef struct OgmrLocusMergeEntry {
    OgmrBytesView locus;
    double        weight;
} OgmrLocusMergeEntry;

/**
 * Runtime clamping & guard diagnostic payload (32 bytes on 64-bit):
 *  - For clamp codes (1..4): reported = raw value/sum from Adapter; clamped = sanitized value/sum applied by Core.
 *  - For ACTIVATION_LIMIT_HIT: channel = NULL, reported = clamped = (double)maxActivationsPerStep.
 */
typedef struct OgmrDiagnostic {
    OgmrDiagnosticCode code;
    OgmrChannel        channel;
    double             reported;
    double             clamped;
} OgmrDiagnostic;

/* ---- Scoped Callback-Only Context Actions (INVALID outside their active callback!) ---- */

/**
 * Updates initial channel locus during openChannel (Core copies bytes immediately).
 * Returns OGMR_STATUS_INVALID_STATE if called outside openChannel or on a terminal OUT(NONE) sink.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextSetLocus(OgmrOpenContext context, OgmrBytesView locus);

/**
 * Immediately rejects/closes an IN or OUT(concept) channel upon openChannel:
 *  - Ignores openChannel's returned double bandwidth, skips stepChannel (FLOW = 0, consumed = 0),
 *    routes buffered Q directly through REST (mu_rest = Q), and invokes closeChannel(OGMR_CLOSE_REASON_BY_WORLD).
 *  - Returns OGMR_STATUS_INVALID_STATE if called outside openChannel or on an unrefusable terminal OUT(NONE) sink.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextClose(OgmrOpenContext context);

/**
 * Updates live channel locus x(tau) during stepChannel (Core copies bytes immediately).
 * Returns OGMR_STATUS_INVALID_STATE if called outside stepChannel or on a terminal OUT(NONE) sink.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextSetLocus(OgmrStepContext context, OgmrBytesView locus);

/**
 * Appends an objective contact/hit/focus coupling share during stepChannel on an OUT(concept) channel (0..N calls/step):
 *  - While channel remains open: acts strictly on current slice remainder r_slice (buffered q_after is 100% sealed).
 *  - When closing in this step : acts on released pool r_slice + q_after.
 *  - Strict contract: returns OGMR_STATUS_INVALID_STATE on IN or OUT(NONE) channels; returns OGMR_STATUS_INVALID_ARGUMENT
 *    if gain is NaN, +-INFINITY, or < 0.0. If sum(gain) across the step exceeds 1.0, Core proportionally normalizes
 *    gains to sum to 1.0 and emits OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextAddMatch(OgmrStepContext context, OgmrBytesView hitLocus, double gain);

/**
 * Requests channel close at the end of this stepChannel (releases sealed buffer into P = r_slice + q_after).
 * Returns OGMR_STATUS_INVALID_STATE if called outside stepChannel or on an unrefusable terminal OUT(NONE) sink.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextClose(OgmrStepContext context);

/**
 * Writes the merged barycenter locus inside mergeLoci callback (Core copies bytes immediately; last write wins).
 * Ignored if mergeLoci returns OGMR_FALSE; if mergeLoci returns OGMR_TRUE without writing, falls back to max-weight entry.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);

/* ---- Pure-Callback Adapter VTable (3 Required + 2 Optional; ZERO channelUserdata) ---- */

typedef double   (OGMR_CALL *OgmrOpenChannelFn)(void* userdata, const OgmrChannelOpen* openInfo, OgmrOpenContext context);
typedef double   (OGMR_CALL *OgmrStepChannelFn)(void* userdata, const OgmrChannelStep* stepInfo, OgmrStepContext context);
typedef void     (OGMR_CALL *OgmrCloseChannelFn)(void* userdata, const OgmrChannelClose* closeInfo);
typedef OgmrBool (OGMR_CALL *OgmrMergeLociFn)(void* userdata, uint32_t entryCount,
                                              const OgmrLocusMergeEntry* entries, OgmrLocusSink sink);
typedef void     (OGMR_CALL *OgmrDiagnosticFn)(void* userdata, const OgmrDiagnostic* diagnostic);

/**
 * Adapter callback table (copied by value on ogmrRunCreate; userdata must remain valid during Step and Cancel,
 * and is NEVER touched by ogmrRunCreate or ogmrRunRelease).
 */
typedef struct OgmrAdapter {
    void*              userdata;

    /**
     * Required (non-NULL): pure channel creation; Adapter authoritatively returns B_eff in [0, +INFINITY]
     * based on (direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag).
     *  - Negative or NaN return is clamped to 0.0 (+ OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED).
     *  - For auto-IN channels, returning B_eff == 0.0 (including clamped < 0 / NaN) immediately closes
     *    the IN channel with OGMR_CLOSE_REASON_BY_WORLD (zero zombie ACTIVE runs); returning B_eff == +INFINITY
     *    without calling ogmrOpenContextClose keeps the IN stream continuous.
     *  - Return value is ignored for terminal unhandled sinks (OUT with conceptId == OGMR_CONCEPT_ID_NONE).
     */
    OgmrOpenChannelFn  openChannel;

    /**
     * Required (non-NULL): unified measure transfer step.
     *  - IN: return finite supplied measure in [0, budget]. Non-finite (NaN / +-INFINITY, even when budget == +INFINITY!)
     *    or negative returns are clamped to 0.0; finite returns > budget are clamped to budget (+ SUPPLIED_CLAMPED).
     *  - OUT (conceptId != 0): return finite consumed measure in [0, budget] (clamped + CONSUMED_CLAMPED).
     *  - OUT (conceptId == 0): terminal unhandled sink; return value ignored (full budget -> unhandled).
     */
    OgmrStepChannelFn  stepChannel;

    /** Required (non-NULL): guaranteed lifecycle close (revert reversible world modulations here). */
    OgmrCloseChannelFn closeChannel;

    /**
     * Optional (NULL = keep max-weight locus): weighted barycenter invoked on EVERY non-empty
     * scalar pool merge (LIF node with Theta > 0, finite-B internal pipe, or non-empty OUT channel refill).
     */
    OgmrMergeLociFn    mergeLoci;

    /** Optional (NULL = ignore): receives runtime clamping & activation-limit diagnostics. */
    OgmrDiagnosticFn   onDiagnostic;
} OgmrAdapter;

/* ---- Minimal Run & First-Class Channel Lifecycle API (Non-Reentrant; Zero-Callback Create/Release) ---- */

/**
 * Creates a new Run (copies *adapter and *desc by value). NEVER invokes any Adapter callbacks during creation;
 * auto-IN channels are opened in Order-B canonical topological order at the start of the first ogmrRunStep call.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrRunCreate(
    OgmrGraph          graph,
    const OgmrAdapter* adapter, /* Required; openChannel, stepChannel, closeChannel must be non-NULL */
    const OgmrRunDesc* desc,    /* Optional; NULL = empty initialLocus, sourceTag 0, OGMR_STEP_MODE_FIXED */
    OgmrRun*           outRun);

/**
 * Advances an active Run by dimensionless leaf-slice increment dTau >= 0 (0.0 = pure event drain).
 *  - Returns OGMR_STATUS_REENTRANT_CALL if invoked from inside an Adapter callback on this Run.
 *  - Returns OGMR_STATUS_INVALID_ARGUMENT if run == NULL or dTau is NaN, negative, or infinite.
 *  - Returns OGMR_STATUS_INVALID_STATE if run is not OGMR_RUN_STATE_ACTIVE (i.e. already FINISHED or CANCELLED).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrRunStep(OgmrRun run, double dTau);

/**
 * Explicitly cancels an active Run: directly invokes closeChannel(OGMR_CLOSE_REASON_CANCELLED)
 * on every open boundary channel (zero stepChannel, zero cascades) and transitions to OGMR_RUN_STATE_CANCELLED.
 *  - Returns OGMR_STATUS_REENTRANT_CALL if invoked from inside an Adapter callback on this Run.
 *  - Returns OGMR_STATUS_INVALID_ARGUMENT if run == NULL.
 *  - Returns OGMR_STATUS_INVALID_STATE if run is not OGMR_RUN_STATE_ACTIVE (i.e. already FINISHED or CANCELLED).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrRunCancel(OgmrRun run);

/**
 * Destroys the Run handle and its OgmrChannel arena (no-op if run == NULL). NEVER invokes any Adapter callbacks.
 * Call ogmrRunCancel before ogmrRunRelease if active channels need explicit CLOSE notifications.
 * MUST NOT be called from inside an Adapter callback executing on this Run; if violated, Core enforces
 * a defensive no-op leaving the Run and its OgmrChannel arena intact.
 */
OGMR_API void OGMR_CALL ogmrRunRelease(OgmrRun run);

/** Returns OGMR_RUN_STATE_FINISHED (0) on NULL or naturally drained runs, ACTIVE (1), or CANCELLED (2). */
OGMR_API OgmrRunState OGMR_CALL ogmrRunGetState(OgmrRun run);

/**
 * Resolves the owning OgmrRun of a first-class OgmrChannel handle in O(1).
 * Returns NULL iff channel == NULL. Valid until the owning OgmrRun is passed to ogmrRunRelease.
 */
OGMR_API OgmrRun OGMR_CALL ogmrChannelGetRun(OgmrChannel channel);

/**
 * Payload-free 1-bit wakeup signal for dormant (B_eff == 0) or pre-step interrupted active channels.
 * Routes automatically to channel's owning OgmrRun (zero (run, id) tuple); at Stage 0 of that Run's next
 * ogmrRunStep, Core invokes stepChannel(dTau = 0.0, budget = 0.0, context) so all mutations occur inside callback.
 *  - Returns OGMR_STATUS_INVALID_ARGUMENT if channel == NULL.
 *  - Returns OGMR_STATUS_REENTRANT_CALL if invoked from inside an Adapter callback on channel's owning Run.
 *  - Returns OGMR_STATUS_INVALID_STATE if channel is already closed, is a terminal OUT(NONE) sink,
 *    or its owning Run is not OGMR_RUN_STATE_ACTIVE (arena-safe until ogmrRunRelease).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrChannelWake(OgmrChannel channel);

/*
 * NOTE: Read-only Lexicon/Graph reflection & symbol-lookup APIs, ledger query helpers, and the optional
 * JSON helper header (ogmr_json.h) are deferred non-core profiles outside the formal core ABI.
 */

#ifdef __cplusplus
} /* extern "C" */
#endif

#endif /* OGMR_H */
