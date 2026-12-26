/* AUTO-GENERATED FROM LEAN 4 (formal/OGMR/Bindings/AbiSpec.lean via ogmr_spec_gen) -- DO NOT EDIT MANUALLY */
/* OGMR Core C11 ABI -- Spec v0.9 (Native Implementation Patch 0 -> 0.9.0) */
/*
 * Normative specification: see spec/c-api.md (and spec/interface.md, spec/runtime.md, spec/theory.md).
 * Key host integration invariants:
 *  - Natural platform struct packing is REQUIRED (do not include under #pragma pack(1)).
 *  - Output pointers (*out*) are cleared to NULL or 0 on entry; all 8 ogmr*Release(NULL) are safe no-ops.
 *  - Custom OgmrAllocator (if non-NULL) requires all 3 callbacks; alignment is a non-zero power of 2;
 *    reallocate must leave ptr untouched on NULL failure; allocator.userdata must outlive OgmrContext
 *    and every derived Lexicon, Pattern, Graph, Builder, and Run.
 *  - Immutable assets (OgmrLexicon, OgmrPattern, OgmrGraph) are thread-safe for concurrent reads;
 *    mutable builders and each OgmrRun require external synchronization. Non-reentrancy is per OgmrRun.
 *  - Scoped tokens (OgmrOpenContext, OgmrStepContext, OgmrLocusSink) are valid strictly during their callback.
 */

#ifndef OGMR_H
#define OGMR_H

#include <stddef.h>
#include <stdint.h>

/* ========================================================================= */
/* 1. ABI Export, Calling Convention & Version                               */
/* ========================================================================= */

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
/* 1-based local instance identifier within an OgmrComposition (0 = OGMR_INSTANCE_ID_NONE). */
typedef uint32_t OgmrInstanceId;
#define OGMR_INSTANCE_ID_NONE ((OgmrInstanceId)0u)

/* ========================================================================= */
/* 3. Opaque Handles (12)                                                   */
/* ========================================================================= */

/* Owns allocator configuration, numerical/activation guards, and Context-global Measure/Concept ID allocation. */
typedef struct OgmrContextImpl* OgmrContext;
/* Compiled immutable arbitrage-free lexicon with canonical 4-tuple all-pairs conversion routes; thread-safe for concurrent reads. */
typedef struct OgmrLexiconImpl* OgmrLexicon;
/* Compiled immutable reusable subgraph G = (V, E) (zero automatic IN entries permitted); thread-safe for concurrent reads. */
typedef struct OgmrPatternImpl* OgmrPattern;
/* Compiled immutable executable Core IR graph with at least one automatic IN entry; thread-safe for concurrent reads. */
typedef struct OgmrGraphImpl* OgmrGraph;
/* Single-owner mutable lexicon builder supporting atomic multi-source diamond import; left intact across Build calls. */
typedef struct OgmrLexiconBuilderImpl* OgmrLexiconBuilder;
/* Single-owner mutable pattern builder compiling to either an OgmrPattern or directly to an OgmrGraph. */
typedef struct OgmrPatternBuilderImpl* OgmrPatternBuilder;
/* Single-owner mutable composition builder flattening multi-instance pattern wires into an OgmrGraph. */
typedef struct OgmrCompositionBuilderImpl* OgmrCompositionBuilder;
/* Single-owner mutable execution instance with zero-callback Create/Release and per-Run non-reentrancy. */
typedef struct OgmrRunImpl* OgmrRun;
/* First-class arena-owned boundary channel handle (NULL = none; zero reference counting; valid until ogmrRunRelease). */
typedef struct OgmrChannelImpl* OgmrChannel;
/* Stack-frame-scoped non-owning token valid strictly during an active openChannel callback. */
typedef struct OgmrOpenContextImpl* OgmrOpenContext;
/* Stack-frame-scoped non-owning token valid strictly during an active stepChannel callback. */
typedef struct OgmrStepContextImpl* OgmrStepContext;
/* Stack-frame-scoped non-owning output sink valid strictly during an active mergeLoci callback. */
typedef struct OgmrLocusSinkImpl* OgmrLocusSink;

/* ========================================================================= */
/* 4. Authoritative Enumerations (7 *_FORCE32 4-Byte Enums)                   */
/* ========================================================================= */

/* Uniform C11 status codes across authoring, scoped callback, and runtime APIs. */
typedef enum OgmrStatus {
    OGMR_STATUS_OK = 0,
    OGMR_STATUS_INVALID_ARGUMENT = 1,
    OGMR_STATUS_INVALID_STATE = 2,
    OGMR_STATUS_VALIDATION_FAILED = 3,
    OGMR_STATUS_ALREADY_EXISTS = 4,
    OGMR_STATUS_REENTRANT_CALL = 5,
    OGMR_STATUS_NOT_FOUND = 6,
    OGMR_STATUS_OUT_OF_MEMORY = 7,
    OGMR_STATUS_FORCE32 = 0x7FFFFFFF
} OgmrStatus;

/* Outgoing edge exit discipline on internal channels and composition wires. */
typedef enum OgmrExitKind {
    OGMR_EXIT_KIND_NONE = 0,
    OGMR_EXIT_KIND_FLOW = 1,
    OGMR_EXIT_KIND_MATCH = 2,
    OGMR_EXIT_KIND_REST = 3,
    OGMR_EXIT_KIND_FORCE32 = 0x7FFFFFFF
} OgmrExitKind;

/* Intra-step LIF threshold-crossing timing mode. */
typedef enum OgmrStepMode {
    OGMR_STEP_MODE_FIXED = 0,
    OGMR_STEP_MODE_EXACT_SUBSTEP = 1,
    OGMR_STEP_MODE_FORCE32 = 0x7FFFFFFF
} OgmrStepMode;

/* Lifecycle state of an OgmrRun (0 = FINISHED for zero-initialized safety). */
typedef enum OgmrRunState {
    OGMR_RUN_STATE_FINISHED = 0,
    OGMR_RUN_STATE_ACTIVE = 1,
    OGMR_RUN_STATE_CANCELLED = 2,
    OGMR_RUN_STATE_FORCE32 = 0x7FFFFFFF
} OgmrRunState;

/* Boundary channel direction relative to the Core flow graph. */
typedef enum OgmrChannelDirection {
    OGMR_CHANNEL_DIRECTION_IN = 0,
    OGMR_CHANNEL_DIRECTION_OUT = 1,
    OGMR_CHANNEL_DIRECTION_FORCE32 = 0x7FFFFFFF
} OgmrChannelDirection;

/* Cause reported in closeChannel for every boundary channel teardown. */
typedef enum OgmrCloseReason {
    OGMR_CLOSE_REASON_DEPLETED = 0,
    OGMR_CLOSE_REASON_BY_WORLD = 1,
    OGMR_CLOSE_REASON_CANCELLED = 2,
    OGMR_CLOSE_REASON_FORCE32 = 0x7FFFFFFF
} OgmrCloseReason;

/* Runtime clamping and activation-budget diagnostic codes. */
typedef enum OgmrDiagnosticCode {
    OGMR_DIAGNOSTIC_CODE_NONE = 0,
    OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED = 1,
    OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED = 2,
    OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED = 3,
    OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED = 4,
    OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT = 5,
    OGMR_DIAGNOSTIC_CODE_FORCE32 = 0x7FFFFFFF
} OgmrDiagnosticCode;

/* ========================================================================= */
/* 5. Callback Typedefs (8) & Standard-Layout Structs (16)                   */
/* ========================================================================= */

typedef struct OgmrBytesView OgmrBytesView;
typedef struct OgmrStringView OgmrStringView;
typedef struct OgmrRange OgmrRange;
typedef struct OgmrAllocator OgmrAllocator;
typedef struct OgmrContextDesc OgmrContextDesc;
typedef struct OgmrConceptDesc OgmrConceptDesc;
typedef struct OgmrNodeDesc OgmrNodeDesc;
typedef struct OgmrChannelDesc OgmrChannelDesc;
typedef struct OgmrWireDesc OgmrWireDesc;
typedef struct OgmrRunDesc OgmrRunDesc;
typedef struct OgmrChannelOpen OgmrChannelOpen;
typedef struct OgmrChannelStep OgmrChannelStep;
typedef struct OgmrChannelClose OgmrChannelClose;
typedef struct OgmrLocusMergeEntry OgmrLocusMergeEntry;
typedef struct OgmrDiagnostic OgmrDiagnostic;
typedef struct OgmrAdapter OgmrAdapter;

typedef void* (OGMR_CALL *OgmrAllocateFn)(void* userdata, size_t size, size_t alignment);
typedef void* (OGMR_CALL *OgmrReallocateFn)(void* userdata, void* ptr, size_t oldSize, size_t newSize, size_t alignment);
typedef void (OGMR_CALL *OgmrDeallocateFn)(void* userdata, void* ptr, size_t size, size_t alignment);
typedef double (OGMR_CALL *OgmrOpenChannelFn)(void* userdata, const OgmrChannelOpen* openInfo, OgmrOpenContext context);
typedef double (OGMR_CALL *OgmrStepChannelFn)(void* userdata, const OgmrChannelStep* stepInfo, OgmrStepContext context);
typedef void (OGMR_CALL *OgmrCloseChannelFn)(void* userdata, const OgmrChannelClose* closeInfo);
typedef OgmrBool (OGMR_CALL *OgmrMergeLociFn)(void* userdata, uint32_t entryCount, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink);
typedef void (OGMR_CALL *OgmrDiagnosticFn)(void* userdata, const OgmrDiagnostic* diagnostic);

/* Non-owning opaque byte slice representing a world Locus x (16-byte aligned when non-empty from Core). */
struct OgmrBytesView {
    const void* data;
    size_t size;
};

/* Non-owning UTF-8 byte slice (pass OGMR_STRLEN for NUL-terminated C strings). */
struct OgmrStringView {
    const char* data;
    size_t length;
};

/* Closed non-empty real interval [min, max] allowing -INFINITY and +INFINITY unbounded endpoints. */
struct OgmrRange {
    double min;
    double max;
};

/* Optional custom aligned memory allocator (copied by value into OgmrContext). */
struct OgmrAllocator {
    void* userdata;
    OgmrAllocateFn allocate;
    OgmrReallocateFn reallocate;
    OgmrDeallocateFn deallocate;
};

/* Engine-level numerical and DoS safety configuration (zero-init uses safe defaults). */
struct OgmrContextDesc {
    const OgmrAllocator* allocator;
    uint32_t maxActivationsPerStep;
    double quantumEpsilon;
};

/* Lexicon concept descriptor (32 bytes, zero padding). */
struct OgmrConceptDesc {
    OgmrStringView name;
    OgmrMeasureId measureId;
    uint32_t paramRangeCount;
    const OgmrRange* paramRanges;
};

/* Surface graph node descriptor (40 bytes). */
struct OgmrNodeDesc {
    OgmrMeasureId measureId;
    OgmrConceptId conceptId;
    double threshold;
    double leak;
    uint32_t paramCount;
    const double* params;
};

/* Pure internal directed measure queue descriptor (32 bytes). */
struct OgmrChannelDesc {
    OgmrNodeId fromNodeId;
    OgmrNodeId toNodeId;
    OgmrExitKind exitKind;
    double weight;
    double bandwidth;
};

/* Direct inter-pattern wire descriptor in a Composition (40 bytes). */
struct OgmrWireDesc {
    OgmrInstanceId fromInstanceId;
    OgmrNodeId fromNodeId;
    OgmrExitKind exitKind;
    OgmrInstanceId toInstanceId;
    OgmrNodeId toNodeId;
    double weight;
    double bandwidth;
};

/* Optional per-Run configuration copied by value on ogmrRunCreate (32 bytes). */
struct OgmrRunDesc {
    OgmrBytesView initialLocus;
    uint64_t sourceTag;
    OgmrStepMode stepMode;
};

/* Pure channel creation payload (64 bytes single cache line, zero padding, zero graph origin IDs). */
struct OgmrChannelOpen {
    OgmrChannel channel;
    OgmrChannelDirection direction;
    OgmrMeasureId measureId;
    OgmrConceptId conceptId;
    uint32_t paramCount;
    const double* params;
    double topologyBandwidth;
    OgmrBytesView locus;
    uint64_t sourceTag;
};

/* Unified measure transfer payload for all effective bandwidths in [0, +INFINITY] (72 bytes, zero padding). */
struct OgmrChannelStep {
    OgmrChannel channel;
    OgmrChannelDirection direction;
    OgmrMeasureId measureId;
    OgmrConceptId conceptId;
    uint32_t paramCount;
    const double* params;
    double dTau;
    double budget;
    OgmrBytesView locus;
    uint64_t sourceTag;
};

/* Guaranteed channel teardown payload (64 bytes single cache line). */
struct OgmrChannelClose {
    OgmrChannel channel;
    OgmrChannelDirection direction;
    OgmrMeasureId measureId;
    OgmrConceptId conceptId;
    OgmrCloseReason reason;
    uint32_t paramCount;
    const double* params;
    OgmrBytesView locus;
    uint64_t sourceTag;
};

/* Weighted locus entry passed to N-ary mergeLoci (24 bytes, zero padding). */
struct OgmrLocusMergeEntry {
    OgmrBytesView locus;
    double weight;
};

/* Runtime clamping and activation-budget diagnostic payload (32 bytes). */
struct OgmrDiagnostic {
    OgmrDiagnosticCode code;
    OgmrChannel channel;
    double reported;
    double clamped;
};

/* Pure-callback Adapter VTable copied by value on ogmrRunCreate (48 bytes, zero padding). */
struct OgmrAdapter {
    void* userdata;
    OgmrOpenChannelFn openChannel;
    OgmrStepChannelFn stepChannel;
    OgmrCloseChannelFn closeChannel;
    OgmrMergeLociFn mergeLoci;
    OgmrDiagnosticFn onDiagnostic;
};

/* ========================================================================= */
/* 6. Core Exported C11 Functions (36)                                       */
/* ========================================================================= */

/* --- Context Management (2) --- */

/* Creates a new `OgmrContext` owning allocator configuration, numerical/DoS safety guards, and global Measure/Concept ID allocation. */
OGMR_API OgmrStatus OGMR_CALL ogmrContextCreate(const OgmrContextDesc* desc, OgmrContext* outContext);

/* Releases an `OgmrContext` handle. Passing `NULL` is a safe no-op; dependent objects internally retain what they need. */
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);

/* --- Lexicon Authoring & Lifecycle (8) --- */

/* Creates a mutable `OgmrLexiconBuilder` associated with `context`. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(OgmrContext context, OgmrLexiconBuilder* outBuilder);

/* Atomically imports all measures, concepts, and conversion edges from `sourceLexicon` into `builder`, preserving Context-unique IDs. Diamond re-imports of the same ID are idempotent; distinct IDs colliding on the same name within a namespace fail atomically without modifying `builder`. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(OgmrLexiconBuilder builder, OgmrLexicon sourceLexicon);

/* Registers a new measure with a non-empty unique UTF-8 name in the Measure namespace and allocates a Context-unique `OgmrMeasureId`. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);

/* Adds a directed conversion edge `(fromMeasureId -> toMeasureId)` with conversion rate `rate` and fractional waste `loss`. Parallel edges between the same measure pair are permitted; compilation selects the canonical optimal route. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(OgmrLexiconBuilder builder, OgmrMeasureId fromMeasureId, OgmrMeasureId toMeasureId, double rate, double loss);

/* Registers a new concept with a non-empty unique UTF-8 name in the Concept namespace, optional bound measure (`0` = unbound dimensionless operator), and validated parameter ranges (unbounded `-INFINITY`/`+INFINITY` endpoints allowed). */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(OgmrLexiconBuilder builder, const OgmrConceptDesc* desc, OgmrConceptId* outConceptId);

/* Runs global Bellman-Ford no-arbitrage validation (`prod(rate / (1 - loss)) <= 1` on every cycle) and compiles canonical 4-tuple all-pairs conversion routes into an immutable `OgmrLexicon`. Leaves `builder` intact for further edits. */
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(OgmrLexiconBuilder builder, OgmrLexicon* outLexicon);

/* Releases a mutable `OgmrLexiconBuilder` (`NULL`-safe no-op). */
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);

/* Releases an immutable `OgmrLexicon` (`NULL`-safe no-op; retained internally by dependent Patterns, Graphs, and Builders). */
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);

/* --- Pattern Authoring & Direct Compilation (7) --- */

/* Creates a pure `G = (V, E)` `OgmrPatternBuilder` bound to compiled `lexicon`. */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderCreate(OgmrLexicon lexicon, OgmrPatternBuilder* outBuilder);

/* Adds a surface node to `builder`, enforcing strict measure agreement with any bound concept and exact parameter arity, and writes its 1-based local `OgmrNodeId`. */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(OgmrPatternBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);

/* Adds a directed internal measure queue `(fromNodeId -> toNodeId)` with strictly positive bandwidth `B in (0, +INFINITY]` and finite sub-Markovian weight in `[0, 1]`. */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddChannel(OgmrPatternBuilder builder, const OgmrChannelDesc* desc);

/* Validates and compiles a reusable immutable `OgmrPattern` (zero automatic `IN` entries permitted for composable sub-modules). Leaves `builder` intact. */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuild(OgmrPatternBuilder builder, OgmrPattern* outPattern);

/* Compiles a standalone pattern directly into an executable Core IR `OgmrGraph`: deduces canonical automatic `IN` entries (requiring `>= 1`) and automatic `OUT` nodes, validates weight sums, APSP reachability, and contractive zero-latency cycles, and derives transitive `topologyBandwidth`. */
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuildGraph(OgmrPatternBuilder builder, OgmrGraph* outGraph);

/* Releases an `OgmrPatternBuilder` (`NULL`-safe no-op). */
OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder);

/* Releases a compiled `OgmrPattern` (`NULL`-safe no-op; retained internally by dependent Compositions). */
OGMR_API void OGMR_CALL ogmrPatternRelease(OgmrPattern pattern);

/* --- Modular Composition & Graph Lifecycle (6) --- */

/* Creates a modular `OgmrCompositionBuilder` targeting unified compiled `lexicon`. */
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderCreate(OgmrLexicon lexicon, OgmrCompositionBuilder* outBuilder);

/* Instantiates `pattern` inside `builder` and writes its 1-based local `OgmrInstanceId`. All Measure and Concept IDs referenced by `pattern` MUST belong to the same `OgmrContext` and be present in `builder`'s target `OgmrLexicon`. */
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddInstance(OgmrCompositionBuilder builder, OgmrPattern pattern, OgmrInstanceId* outInstanceId);

/* Adds a direct inter-instance internal channel `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)` with strictly positive bandwidth `B > 0`. */
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddWire(OgmrCompositionBuilder builder, const OgmrWireDesc* desc);

/* Flattens all instances and wires losslessly (with zero origin-ID leakage) into a pure Core IR `OgmrGraph`, re-validating combined weight sums, global APSP reachability, automatic `IN` entries (`>= 1`), and contractive zero-latency cycles. Leaves `builder` intact. */
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderBuildGraph(OgmrCompositionBuilder builder, OgmrGraph* outGraph);

/* Releases an `OgmrCompositionBuilder` (`NULL`-safe no-op). */
OGMR_API void OGMR_CALL ogmrCompositionBuilderRelease(OgmrCompositionBuilder builder);

/* Releases a compiled `OgmrGraph` (`NULL`-safe no-op; retained internally by active Runs). */
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);

/* --- Scoped Callback Context Actions (6) --- */

/* Updates the initial channel locus inside `openChannel` (Core copies bytes immediately; last write wins). */
OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextSetLocus(OgmrOpenContext context, OgmrBytesView locus);

/* Immediately closes an `IN` or `OUT(concept)` channel during `openChannel`. Ignores the returned bandwidth, skips `stepChannel` (zero `FLOW`, zero absorption), routes arriving `Q` directly to `REST`, and invokes `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`. */
OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextClose(OgmrOpenContext context);

/* Updates the live channel locus `x(tau)` inside `stepChannel` (Core copies bytes immediately; last write wins). */
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextSetLocus(OgmrStepContext context, OgmrBytesView locus);

/* Appends a dimensionless contact/target coupling share (`gain >= 0`) on an `OUT(concept)` step (callable `0..N` times per step, preserving invocation order). Acts on `r_slice` while open, or `r_slice + q_after` when closing. If cumulative gains exceed `1.0`, Core normalizes them proportionally and emits `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`. */
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextAddMatch(OgmrStepContext context, OgmrBytesView hitLocus, double gain);

/* Requests channel closure at the end of the current `stepChannel` invocation, unsealing buffered measure into `P = r_slice + q_after` on `OUT(concept)` channels and delivering `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`. */
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextClose(OgmrStepContext context);

/* Writes the merged barycenter locus inside `mergeLoci` (Core copies bytes immediately; last write wins). Ignored if `mergeLoci` returns `OGMR_FALSE`; if `mergeLoci` returns `OGMR_TRUE` without calling this function, Core falls back to the maximum-weight entry. */
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);

/* --- Runtime Execution & First-Class Channel Control (7) --- */

/* Creates an `ACTIVE` `OgmrRun` by copying `*adapter` and `*desc` by value. NEVER invokes any Adapter callback during creation; automatic `IN` channels open in canonical topological order on the first `ogmrRunStep` call. */
OGMR_API OgmrStatus OGMR_CALL ogmrRunCreate(OgmrGraph graph, const OgmrAdapter* adapter, const OgmrRunDesc* desc, OgmrRun* outRun);

/* Advances an `ACTIVE` Run by finite time increment `dTau >= 0.0` (`0.0` performs a pure event/wakeup drain) through deterministic Stages 0..3. */
OGMR_API OgmrStatus OGMR_CALL ogmrRunStep(OgmrRun run, double dTau);

/* Explicitly cancels an `ACTIVE` Run: directly delivers `closeChannel(OGMR_CLOSE_REASON_CANCELLED)` to every open `IN`, `OUT(concept)`, and `OUT(NONE)` channel (zero `stepChannel` calls, zero cascades) and transitions to `OGMR_RUN_STATE_CANCELLED`. */
OGMR_API OgmrStatus OGMR_CALL ogmrRunCancel(OgmrRun run);

/* Destroys `run` and its entire `OgmrChannel` arena (`NULL`-safe no-op). NEVER invokes any Adapter callbacks; call `ogmrRunCancel` beforehand if open channels require close notifications. Must not be called from inside an Adapter callback executing on `run`; if violated, Core enforces a defensive no-op leaving `run` and its channel arena intact. */
OGMR_API void OGMR_CALL ogmrRunRelease(OgmrRun run);

/* Returns `OGMR_RUN_STATE_FINISHED` (`0`) for `NULL` or naturally drained runs, `OGMR_RUN_STATE_ACTIVE` (`1`), or `OGMR_RUN_STATE_CANCELLED` (`2`). */
OGMR_API OgmrRunState OGMR_CALL ogmrRunGetState(OgmrRun run);

/* Resolves the owning `OgmrRun` of a first-class `OgmrChannel` handle in `O(1)`. Returns `NULL` iff `channel == NULL`. */
OGMR_API OgmrRun OGMR_CALL ogmrChannelGetRun(OgmrChannel channel);

/* Delivers a payload-free 1-bit Stage-0 wakeup signal to `channel`'s owning `OgmrRun`. On the next `ogmrRunStep`, Stage 0 invokes `stepChannel(dTau = 0.0, budget = 0.0, context)` so all world/locus/close mutations occur strictly inside Core's callback. */
OGMR_API OgmrStatus OGMR_CALL ogmrChannelWake(OgmrChannel channel);

#ifdef __cplusplus
} /* extern "C" */
#endif

#endif /* OGMR_H */
