/*
 * OGMR Native C ABI (ogmr/0.8, Edition 11 -- dimension-agnostic information-flow runtime)
 *
 * Architecture (wgpu-native / Vulkan style):
 *  - Pure C11 header, 7-bit ASCII, zero global mutable state, explicit DLL export & ABI version.
 *  - Immutable object hierarchy (all lock-free Sync, AddRef/Release):
 *      OgmrContext  -> holds OgmrAllocator
 *        |- OgmrLexicon / OgmrBridge (descriptor or JSON)
 *        `- OgmrRegistry (compiled concept universe, dense OgmrConceptId, lexicon pins)
 *             |- OgmrSpell   (descriptor or JSON, projected & canonical)
 *             |- OgmrMagic   (compose from OgmrSpell[] or JSON, projected & canonical)
 *             `- OgmrAdapter (capabilities + precomputed O(1) routing tables + limits + vtable)
 *  - Per-cast runtime state:
 *      ogmrPerform(adapter, magic, ...) -> OgmrRun (single-owner mutable handle; Release only).
 *      Distinct OgmrRun instances share no mutable state; parallel ticking safety depends on
 *      both the host Adapter and any custom OgmrAllocator being thread-safe.
 *  - Runtime hot path carries zero strings: concepts are OgmrConceptId (uint32_t), scope args are
 *    positional double slices, and opaque Locus values are byte spans (OgmrBytesView).
 *
 * Header layout:
 *  1. Version, Export & Portability Macros
 *  2. ABI Sentinels
 *  3. Fundamental Types & Opaque Handles
 *  4. Enumerations
 *  5. Callback Typedefs
 *  6. Value Structs, Descriptors & Runtime Payloads
 *  7. API Functions
 */

#ifndef OGMR_H_
#define OGMR_H_

#include <stddef.h>
#include <stdint.h>

/* ============================================================================================
 * 1. Version, Export & Portability Macros
 * ============================================================================================ */

#define OGMR_ABI_VERSION_MAJOR 0u
#define OGMR_ABI_VERSION_MINOR 8u
#define OGMR_ABI_VERSION_PATCH 0u
#define OGMR_MAKE_VERSION(major, minor, patch) \
    ((((uint32_t)(major)) << 22) | (((uint32_t)(minor)) << 12) | ((uint32_t)(patch)))
#define OGMR_ABI_VERSION \
    OGMR_MAKE_VERSION(OGMR_ABI_VERSION_MAJOR, OGMR_ABI_VERSION_MINOR, OGMR_ABI_VERSION_PATCH)

#if defined(OGMR_SHARED_LIBRARY)
#  if defined(_WIN32) || defined(__CYGWIN__)
#    if defined(OGMR_IMPLEMENTATION)
#      define OGMR_API __declspec(dllexport)
#    else
#      define OGMR_API __declspec(dllimport)
#    endif
#  elif defined(__GNUC__) || defined(__clang__)
#    define OGMR_API __attribute__((visibility("default")))
#  else
#    define OGMR_API
#  endif
#else
#  define OGMR_API
#endif

#if !defined(OGMR_CALL)
#  if defined(_WIN32)
#    define OGMR_CALL __cdecl
#  else
#    define OGMR_CALL
#  endif
#endif

#if !defined(OGMR_NULLABLE)
#  define OGMR_NULLABLE
#endif

#if defined(__cplusplus)
#  define OGMR_INIT(type) type
extern "C" {
#else
#  define OGMR_INIT(type) (type)
#endif

/* ============================================================================================
 * 2. ABI Sentinels (protocol constants & default limits are queried via ogmrGetSpecInfo /
 *    ogmrGetDefaultSafetyLimits so compiled callers never hardcode stale DLL values)
 * ============================================================================================ */

/** Sentinel for `OgmrStringView.length`: treat `data` as a NUL-terminated UTF-8 C string. */
#define OGMR_STRLEN              SIZE_MAX
/** Sentinel for `OgmrConceptId` when absent or not found. */
#define OGMR_CONCEPT_ID_INVALID  UINT32_MAX
/** Sentinels for `OgmrSafetyLimits`: use the library's default limit (hosts may tighten or loosen). */
#define OGMR_LIMIT_U32_DEFAULT   UINT32_MAX
#define OGMR_LIMIT_F64_DEFAULT   (-1.0)

/* ============================================================================================
 * 3. Fundamental Types & Opaque Handles
 * ============================================================================================ */

typedef uint32_t OgmrBool;
#define OGMR_FALSE ((OgmrBool)0u)
#define OGMR_TRUE  ((OgmrBool)1u)

typedef uint32_t OgmrConceptId;
typedef uint64_t OgmrModifierHandle;
typedef uint64_t OgmrCarrierHandle;

/* Ref-counted immutable handles (`ogmr<Name>AddRef` / `ogmr<Name>Release`). */
typedef struct OgmrContextImpl*  OgmrContext;
typedef struct OgmrLexiconImpl*  OgmrLexicon;
typedef struct OgmrBridgeImpl*   OgmrBridge;
typedef struct OgmrRegistryImpl* OgmrRegistry;
typedef struct OgmrSpellImpl*    OgmrSpell;
typedef struct OgmrMagicImpl*    OgmrMagic;
typedef struct OgmrAdapterImpl*  OgmrAdapter;

/* Single-owner mutable per-cast runtime handle (`ogmrRunRelease`). */
typedef struct OgmrRunImpl*      OgmrRun;

/* Non-owning sink handles pointing directly to internal runtime state during callbacks. */
typedef struct OgmrLocusSinkImpl*   OgmrLocusSink;
typedef struct OgmrCarrierSinkImpl* OgmrCarrierSink;

/* ============================================================================================
 * 4. Enumerations (fixed 32-bit ABI width)
 * ============================================================================================ */

typedef enum OgmrStatus {
    OGMR_STATUS_OK               = 0,
    OGMR_STATUS_INVALID_ARGUMENT = 1,
    OGMR_STATUS_INVALID_HANDLE   = 2,
    OGMR_STATUS_OUT_OF_MEMORY    = 3,
    OGMR_STATUS_PARSE_ERROR      = 4,
    OGMR_STATUS_SCHEMA_ERROR     = 5,
    OGMR_STATUS_LEXICON_ERROR    = 6,
    OGMR_STATUS_BRIDGE_ERROR     = 7,
    OGMR_STATUS_PIN_MISMATCH     = 8,
    OGMR_STATUS_ADAPTER_ERROR    = 9,
    OGMR_STATUS_REENTRANT_CALL   = 10,
    OGMR_STATUS_WRITE_ABORTED    = 11,
    OGMR_STATUS_NOT_FOUND        = 12,
    OGMR_STATUS_INTERNAL_ERROR   = 13,
    OGMR_STATUS_FORCE32          = 0x7FFFFFFF
} OgmrStatus;

typedef enum OgmrDiagnosticSeverity {
    OGMR_DIAGNOSTIC_INFO    = 0,
    OGMR_DIAGNOSTIC_WARNING = 1,
    OGMR_DIAGNOSTIC_ERROR   = 2,
    OGMR_DIAGNOSTIC_FORCE32 = 0x7FFFFFFF
} OgmrDiagnosticSeverity;

typedef enum OgmrConceptKind {
    OGMR_CONCEPT_KIND_SIGNAL     = 0,
    OGMR_CONCEPT_KIND_MODULATION = 1,
    OGMR_CONCEPT_KIND_SCOPE      = 2,
    OGMR_CONCEPT_KIND_FORCE32    = 0x7FFFFFFF
} OgmrConceptKind;

typedef enum OgmrModulationAlgebra {
    OGMR_ALGEBRA_MULTIPLICATIVE = 0,
    OGMR_ALGEBRA_OFFSET         = 1,
    OGMR_ALGEBRA_FORCE32        = 0x7FFFFFFF
} OgmrModulationAlgebra;

typedef enum OgmrRole {
    OGMR_ROLE_NULL      = 0,
    OGMR_ROLE_EMIT      = 1,
    OGMR_ROLE_MODULATE  = 2,
    OGMR_ROLE_PROPAGATE = 3,
    OGMR_ROLE_GATE      = 4,
    OGMR_ROLE_PORT      = 5,
    OGMR_ROLE_FORCE32   = 0x7FFFFFFF
} OgmrRole;

typedef enum OgmrFlowEvent {
    OGMR_FLOW_EVENT_START   = 0,
    OGMR_FLOW_EVENT_END     = 1,
    OGMR_FLOW_EVENT_CONTACT = 2,
    OGMR_FLOW_EVENT_EXPIRE  = 3,
    OGMR_FLOW_EVENT_FORCE32 = 0x7FFFFFFF
} OgmrFlowEvent;

typedef enum OgmrGateTrigger {
    OGMR_GATE_TRIGGER_PERIODIC = 0,
    OGMR_GATE_TRIGGER_SENSE    = 1,
    OGMR_GATE_TRIGGER_FORCE32  = 0x7FFFFFFF
} OgmrGateTrigger;

typedef enum OgmrJoinMode {
    OGMR_JOIN_EACH    = 0,
    OGMR_JOIN_ALL     = 1,
    OGMR_JOIN_FORCE32 = 0x7FFFFFFF
} OgmrJoinMode;

typedef enum OgmrFidelity {
    OGMR_FIDELITY_NATIVE  = 0,
    OGMR_FIDELITY_APPROX  = 1,
    OGMR_FIDELITY_FORCE32 = 0x7FFFFFFF
} OgmrFidelity;

typedef enum OgmrEventType {
    OGMR_EVENT_ACTIVATE        = 0,
    OGMR_EVENT_FIRE            = 1,
    OGMR_EVENT_CARRIER_SPAWN   = 2,
    OGMR_EVENT_CARRIER_CONTACT = 3,
    OGMR_EVENT_CARRIER_END     = 4,
    OGMR_EVENT_MODIFIER_APPLY  = 5,
    OGMR_EVENT_MODIFIER_REVOKE = 6,
    OGMR_EVENT_ARRIVE          = 7,
    OGMR_EVENT_JOIN            = 8,
    OGMR_EVENT_JOIN_TIMEOUT    = 9,
    OGMR_EVENT_DONE            = 10,
    OGMR_EVENT_CANCEL          = 11,
    OGMR_EVENT_FORCE32         = 0x7FFFFFFF
} OgmrEventType;

/* ============================================================================================
 * 5. Callback Typedefs
 * ============================================================================================ */

/* Forward declarations for callback parameter structs (defined in Section 6). */
typedef struct OgmrStringView          OgmrStringView;
typedef struct OgmrBytesView           OgmrBytesView;
typedef struct OgmrDelivery            OgmrDelivery;
typedef struct OgmrReceipt             OgmrReceipt;
typedef struct OgmrSenseQuery          OgmrSenseQuery;
typedef struct OgmrModifierApplication OgmrModifierApplication;
typedef struct OgmrModifierResult      OgmrModifierResult;
typedef struct OgmrCarrierLaunch       OgmrCarrierLaunch;
typedef struct OgmrCarrierLaunchResult OgmrCarrierLaunchResult;
typedef struct OgmrLocusMergeEntry     OgmrLocusMergeEntry;
typedef struct OgmrLocusEvolveQuery    OgmrLocusEvolveQuery;
typedef struct OgmrEvent               OgmrEvent;

/* Allocator & userdata destructor callbacks */
typedef void* (OGMR_CALL *OgmrAllocCallback)(void* OGMR_NULLABLE userdata, size_t size, size_t align);
typedef void* (OGMR_CALL *OgmrReallocCallback)(
    void* OGMR_NULLABLE userdata,
    void* OGMR_NULLABLE ptr,
    size_t oldSize,
    size_t newSize,
    size_t align
);
typedef void (OGMR_CALL *OgmrFreeCallback)(
    void* OGMR_NULLABLE userdata,
    void* OGMR_NULLABLE ptr,
    size_t size,
    size_t align
);
/**
 * Optional destructor invoked once when an owning object (Context/Allocator or Adapter) and
 * every child/Run referencing it have been completely released. Never called if creation fails.
 */
typedef void (OGMR_CALL *OgmrUserdataDestroyCallback)(void* OGMR_NULLABLE userdata);

/** Synchronous diagnostic callback (`path` and `message` are valid only during the call). */
typedef void (OGMR_CALL *OgmrDiagnosticCallback)(
    OgmrDiagnosticSeverity severity,
    OgmrStatus status,
    OgmrStringView path,
    OgmrStringView message,
    void* OGMR_NULLABLE userdata
);

/** Streaming export callback; return OGMR_FALSE to abort (`OGMR_STATUS_WRITE_ABORTED`). */
typedef OgmrBool (OGMR_CALL *OgmrWriteCallback)(
    const uint8_t* data,
    size_t size,
    void* OGMR_NULLABLE userdata
);

/**
 * Adapter vtable callbacks:
 *  - All payload pointers, nested slices (`locus`, `scope`, `aspects`, `modifiers`, `entries`,
 *    `detail`), and sink handles (`OgmrLocusSink`, `OgmrCarrierSink`) are borrowed strictly for
 *    the duration of the callback invocation; copy any data needed afterwards.
 *  - Allocation failures inside sink setters are recorded internally and surfaced as
 *    `OGMR_STATUS_OUT_OF_MEMORY` by the enclosing `ogmrPerform` / `ogmrRunTick` call.
 *  - Synchronous: MUST NOT re-enter `ogmrRunTick`, `ogmrRunCancel`, or `ogmrRunRelease` on the
 *    currently executing run.
 */
typedef OgmrReceipt (OGMR_CALL *OgmrDeliverCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrDelivery* delivery
);
typedef double (OGMR_CALL *OgmrSenseCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrSenseQuery* query
);
typedef OgmrModifierResult (OGMR_CALL *OgmrApplyModifierCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrModifierApplication* application
);
typedef void (OGMR_CALL *OgmrMoveModifierCallback)(
    void* OGMR_NULLABLE userdata,
    OgmrModifierHandle handle,
    OgmrBytesView locus
);
typedef void (OGMR_CALL *OgmrRevokeModifierCallback)(
    void* OGMR_NULLABLE userdata,
    OgmrModifierHandle handle
);
typedef OgmrCarrierLaunchResult (OGMR_CALL *OgmrLaunchCarrierCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrCarrierLaunch* launch
);
typedef OgmrBool (OGMR_CALL *OgmrTrackCarrierCallback)(
    void* OGMR_NULLABLE userdata,
    OgmrCarrierHandle handle,
    OgmrCarrierSink sink
);
typedef void (OGMR_CALL *OgmrReleaseCarrierCallback)(
    void* OGMR_NULLABLE userdata,
    OgmrCarrierHandle handle
);
typedef OgmrBool (OGMR_CALL *OgmrMergeLociCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrLocusMergeEntry* entries,
    size_t entryCount,
    OgmrLocusSink outLocus
);
typedef OgmrBool (OGMR_CALL *OgmrEvolveLocusCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrLocusEvolveQuery* query,
    OgmrLocusSink outLocus
);
typedef void (OGMR_CALL *OgmrEventCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrEvent* event
);

/* ============================================================================================
 * 6. Value Structs, Descriptors & Runtime Payloads
 * ============================================================================================ */

/* ---- 6.1 Common Value Types --------------------------------------------------------------- */

struct OgmrStringView {
    const char* OGMR_NULLABLE data;
    size_t length;
};

#define OGMR_STRING_VIEW_INIT OGMR_INIT(OgmrStringView){ NULL, 0 }
#define OGMR_CSTR(lit)        OGMR_INIT(OgmrStringView){ (lit), OGMR_STRLEN }

struct OgmrBytesView {
    const void* OGMR_NULLABLE data;
    size_t size;
};

#define OGMR_BYTES_VIEW_INIT OGMR_INIT(OgmrBytesView){ NULL, 0 }

/**
 * Contiguous sub-range `[first, first + count)` into a flat top-level descriptor pool array.
 * `count == 0` denotes an empty range (`OGMR_INDEX_SPAN_INIT`).
 * For `count > 0`, `first <= poolCount && count <= poolCount - first` must hold, otherwise
 * descriptor creation returns `OGMR_STATUS_INVALID_ARGUMENT`.
 */
typedef struct OgmrIndexSpan {
    uint32_t first;
    uint32_t count;
} OgmrIndexSpan;

#define OGMR_INDEX_SPAN_INIT OGMR_INIT(OgmrIndexSpan){ 0, 0 }

/** SHA-256 content hash of canonical JSON. */
typedef struct OgmrHash {
    uint8_t bytes[32];
} OgmrHash;

/** Runtime-queried protocol identifiers and structural limits of the loaded library. */
typedef struct OgmrSpecInfo {
    uint32_t abiVersion;
    OgmrStringView format;
    OgmrStringView lexiconFormat;
    OgmrStringView bridgeFormat;
    uint32_t spellDrivers;
    uint32_t spellLeaves;
    uint32_t spellNodes;
    uint32_t channels;
    uint32_t aspects;
    uint32_t scopeParams;
    uint32_t maxMacroParams;
    uint32_t maxMacroNesting;
} OgmrSpecInfo;

typedef struct OgmrAllocator {
    OgmrAllocCallback alloc;
    OgmrReallocCallback OGMR_NULLABLE realloc;
    OgmrFreeCallback free;
    void* OGMR_NULLABLE userdata;
    /**
     * Optional destructor called once after every allocation made via this allocator
     * (including the Context and all derived handles/Runs) has been freed.
     * Never called if `ogmrCreateContext` fails.
     */
    OgmrUserdataDestroyCallback OGMR_NULLABLE destroyUserdata;
} OgmrAllocator;

#define OGMR_ALLOCATOR_INIT OGMR_INIT(OgmrAllocator){ NULL, NULL, NULL, NULL, NULL }

typedef struct OgmrDiagnosticSink {
    OgmrDiagnosticCallback OGMR_NULLABLE callback;
    void* OGMR_NULLABLE userdata;
} OgmrDiagnosticSink;

#define OGMR_DIAGNOSTIC_SINK_INIT OGMR_INIT(OgmrDiagnosticSink){ NULL, NULL }

/**
 * Parameter range `{ min, max, default, log? }`.
 * For optional range fields (`senseRange`, `OgmrLexiconRanges.*`), an all-zero struct
 * (`min == 0 && max == 0 && defaultValue == 0 && !isLog`, i.e. `OGMR_RANGE_INIT` or `{0}`)
 * denotes an omitted range, because valid ranges strictly require `min < max`.
 */
typedef struct OgmrRange {
    double min;
    double max;
    double defaultValue;
    /** Set OGMR_TRUE for logarithmic scaling (requires min > 0; emitted as "log": true). */
    OgmrBool isLog;
} OgmrRange;

#define OGMR_RANGE_INIT OGMR_INIT(OgmrRange){ 0.0, 0.0, 0.0, OGMR_FALSE }
#define OGMR_RANGE(minVal, maxVal, defVal, logFlag) \
    OGMR_INIT(OgmrRange){ (minVal), (maxVal), (defVal), (logFlag) }

/* ---- 6.2 Context, Lexicon, Bridge & Registry Descriptors ---------------------------------- */

typedef struct OgmrContextDescriptor {
    /** Optional allocator inherited by every object created from this Context; NULL = default. */
    const OgmrAllocator* OGMR_NULLABLE allocator;
} OgmrContextDescriptor;

#define OGMR_CONTEXT_DESCRIPTOR_INIT OGMR_INIT(OgmrContextDescriptor){ NULL }

typedef struct OgmrRefinesDesc {
    /** Leave `data == NULL` when this concept has no `refines` parent. */
    OgmrStringView parent;
    /** +1 or -1 (0 defaults to +1; ignored for `scope` concepts). */
    int32_t sign;
} OgmrRefinesDesc;

#define OGMR_REFINES_DESC_INIT OGMR_INIT(OgmrRefinesDesc){ OGMR_STRING_VIEW_INIT, 1 }

typedef struct OgmrDegradeDesc {
    OgmrStringView to;
    double weight;
    /** +1 or -1 (0 defaults to +1). */
    int32_t sign;
} OgmrDegradeDesc;

#define OGMR_DEGRADE_DESC_INIT OGMR_INIT(OgmrDegradeDesc){ OGMR_STRING_VIEW_INIT, 1.0, 1 }

typedef struct OgmrScopeParamDesc {
    OgmrStringView name;
    /** Required parameter range (`min < max`; all-zero fails validation). */
    OgmrRange range;
} OgmrScopeParamDesc;

typedef struct OgmrSignalConceptDesc {
    double cost;
    OgmrBool isSigned;
    OgmrRange senseRange;
    OgmrRefinesDesc refines;
    /** Sub-range into `OgmrLexiconDescriptor.degrades`. */
    OgmrIndexSpan degrades;
} OgmrSignalConceptDesc;

typedef struct OgmrModulationConceptDesc {
    OgmrModulationAlgebra algebra;
    double neutral;
    double bounds[2];
    double cost;
    OgmrRefinesDesc refines;
    /** Sub-range into `OgmrLexiconDescriptor.degrades`. */
    OgmrIndexSpan degrades;
} OgmrModulationConceptDesc;

typedef struct OgmrScopeConceptDesc {
    OgmrRefinesDesc refines;
    /** Sub-range into `OgmrLexiconDescriptor.scopeParams` (own declarations in positional order). */
    OgmrIndexSpan params;
} OgmrScopeConceptDesc;

typedef struct OgmrConceptDesc {
    OgmrStringView name;
    OgmrConceptKind kind;
    union {
        OgmrSignalConceptDesc signal;
        OgmrModulationConceptDesc modulation;
        OgmrScopeConceptDesc scope;
    } data;
} OgmrConceptDesc;

typedef struct OgmrLexiconRanges {
    OgmrRange onset;
    OgmrRange duration;
    OgmrRange cooldown;
    OgmrRange window;
    OgmrRange count;
    OgmrRange threshold;
} OgmrLexiconRanges;

#define OGMR_LEXICON_RANGES_INIT \
    OGMR_INIT(OgmrLexiconRanges){ \
        OGMR_RANGE_INIT, OGMR_RANGE_INIT, OGMR_RANGE_INIT, \
        OGMR_RANGE_INIT, OGMR_RANGE_INIT, OGMR_RANGE_INIT \
    }

/**
 * Structured Lexicon descriptor (macros are authoring sugar supported on the JSON loading path).
 * Concept degradation edges and scope parameter declarations live in the flat `degrades` and
 * `scopeParams` pools, indexed via `OgmrIndexSpan` fields on each `OgmrConceptDesc`.
 */
typedef struct OgmrLexiconDescriptor {
    OgmrStringView id;
    OgmrStringView version;
    const OgmrStringView* OGMR_NULLABLE extendsIds;
    size_t extendsCount;
    OgmrLexiconRanges ranges;
    const OgmrConceptDesc* OGMR_NULLABLE concepts;
    size_t conceptCount;
    const OgmrDegradeDesc* OGMR_NULLABLE degrades;
    size_t degradeCount;
    const OgmrScopeParamDesc* OGMR_NULLABLE scopeParams;
    size_t scopeParamCount;
} OgmrLexiconDescriptor;

#define OGMR_LEXICON_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrLexiconDescriptor){ \
        OGMR_STRING_VIEW_INIT, OGMR_STRING_VIEW_INIT, NULL, 0, \
        OGMR_LEXICON_RANGES_INIT, NULL, 0, NULL, 0, NULL, 0 \
    }

typedef struct OgmrBridgeMappingDesc {
    OgmrStringView fromConcept;
    /** Weighted fan-out target sub-range into `OgmrBridgeDescriptor.targets` (`count == 0` is a no-op group). */
    OgmrIndexSpan targets;
} OgmrBridgeMappingDesc;

typedef struct OgmrBridgeDescriptor {
    OgmrStringView id;
    OgmrStringView fromLexicon;
    OgmrStringView toLexicon;
    /** Ordered mapping groups; multiple entries sharing `fromConcept` are tried in order. */
    const OgmrBridgeMappingDesc* OGMR_NULLABLE mappings;
    size_t mappingCount;
    const OgmrDegradeDesc* OGMR_NULLABLE targets;
    size_t targetCount;
} OgmrBridgeDescriptor;

#define OGMR_BRIDGE_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrBridgeDescriptor){ \
        OGMR_STRING_VIEW_INIT, OGMR_STRING_VIEW_INIT, OGMR_STRING_VIEW_INIT, NULL, 0, NULL, 0 \
    }

typedef struct OgmrRegistryDescriptor {
    const OgmrLexicon* OGMR_NULLABLE lexicons;
    size_t lexiconCount;
    const OgmrBridge* OGMR_NULLABLE bridges;
    size_t bridgeCount;
} OgmrRegistryDescriptor;

#define OGMR_REGISTRY_DESCRIPTOR_INIT OGMR_INIT(OgmrRegistryDescriptor){ NULL, 0, NULL, 0 }

/* ---- 6.3 Spell & Magic Descriptors (Structured & Compose) --------------------------------- */

typedef struct OgmrChannelDesc {
    OgmrConceptId conceptId;
    double weight;
    /** Sign (+1 / -1) for signal `emit`, normalised strength in [-1, 1] for modulations. */
    double value;
} OgmrChannelDesc;

#define OGMR_CHANNEL_DESC_INIT OGMR_INIT(OgmrChannelDesc){ OGMR_CONCEPT_ID_INVALID, 1.0, 1.0 }

typedef struct OgmrEmitNodeDesc {
    /** Sub-ranges into `OgmrSpellDescriptor.channels`. */
    OgmrIndexSpan channels;
    OgmrIndexSpan aspects;
} OgmrEmitNodeDesc;

typedef struct OgmrModulateNodeDesc {
    /** Sub-range into `OgmrSpellDescriptor.channels`. */
    OgmrIndexSpan channels;
} OgmrModulateNodeDesc;

typedef struct OgmrPropagateNodeDesc {
    double count;
    double perContact;
    /** Sub-range into `OgmrSpellDescriptor.channels`. */
    OgmrIndexSpan modifiers;
} OgmrPropagateNodeDesc;

#define OGMR_PROPAGATE_NODE_DESC_INIT \
    OGMR_INIT(OgmrPropagateNodeDesc){ 1.0, 1.0, OGMR_INDEX_SPAN_INIT }

typedef struct OgmrGateNodeDesc {
    double threshold;
    double cooldown;
    double perFire;
    OgmrGateTrigger trigger;
    /** Signal concept ID when `trigger == OGMR_GATE_TRIGGER_SENSE`, else OGMR_CONCEPT_ID_INVALID. */
    OgmrConceptId sensor;
    int32_t polarity; /**< +1 or -1. */
    /** Sub-range into `OgmrSpellDescriptor.channels`. */
    OgmrIndexSpan aspects;
} OgmrGateNodeDesc;

#define OGMR_GATE_NODE_DESC_INIT \
    OGMR_INIT(OgmrGateNodeDesc){ 1.0, 1.0, 1.0, OGMR_GATE_TRIGGER_PERIODIC, OGMR_CONCEPT_ID_INVALID, 1, OGMR_INDEX_SPAN_INIT }

typedef struct OgmrPortNodeDesc {
    uint32_t port;
} OgmrPortNodeDesc;

/**
 * Single flow-graph node inside `OgmrSpellDescriptor.nodes`.
 * Always initialise with `OGMR_FLOW_NODE_DESC_INIT` (NOT `{0}` / `memset`, because `0` is a valid
 * `OgmrConceptId` and would attach concept `0` as `scopeConceptId`), and initialise the active
 * `data.<role>` union member (e.g. `OGMR_PROPAGATE_NODE_DESC_INIT`, `OGMR_GATE_NODE_DESC_INIT`).
 */
typedef struct OgmrFlowNodeDesc {
    OgmrRole role;
    /** Optional scope concept ID (`OGMR_CONCEPT_ID_INVALID` when absent; ignored for NULL/PORT). */
    OgmrConceptId scopeConceptId;
    double onset;
    double duration; /**< Ignored for NULL/PORT. */
    /** Positional argument sub-range into `OgmrSpellDescriptor.scopeArgs` (ignored when no scope). */
    OgmrIndexSpan scopeArgs;
    union {
        OgmrEmitNodeDesc emit;
        OgmrModulateNodeDesc modulate;
        OgmrPropagateNodeDesc propagate;
        OgmrGateNodeDesc gate;
        OgmrPortNodeDesc port;
    } data;
} OgmrFlowNodeDesc;

#define OGMR_FLOW_NODE_DESC_INIT \
    OGMR_INIT(OgmrFlowNodeDesc){ \
        OGMR_ROLE_NULL, OGMR_CONCEPT_ID_INVALID, 0.0, 0.0, OGMR_INDEX_SPAN_INIT, \
        { { OGMR_INDEX_SPAN_INIT, OGMR_INDEX_SPAN_INIT } } \
    }

typedef struct OgmrFlowEdgeDesc {
    uint32_t from;
    OgmrFlowEvent event;
    uint32_t to;
    double weight;
} OgmrFlowEdgeDesc;

typedef struct OgmrSpellDescriptor {
    OgmrStringView lexiconId;
    const OgmrFlowNodeDesc* OGMR_NULLABLE nodes;
    size_t nodeCount;
    const double* OGMR_NULLABLE entry;
    size_t entryCount;
    const OgmrFlowEdgeDesc* OGMR_NULLABLE edges;
    size_t edgeCount;
    const OgmrChannelDesc* OGMR_NULLABLE channels;
    size_t channelCount;
    const double* OGMR_NULLABLE scopeArgs;
    size_t scopeArgCount;
} OgmrSpellDescriptor;

#define OGMR_SPELL_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrSpellDescriptor){ \
        OGMR_STRING_VIEW_INIT, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0 \
    }

typedef struct OgmrMagicInstanceDesc {
    uint32_t defIndex;
    OgmrJoinMode join;
    double entryWeight;
    double window;
} OgmrMagicInstanceDesc;

typedef struct OgmrMagicLinkDesc {
    uint32_t fromInstance;
    uint32_t fromPort;
    uint32_t toInstance;
    double weight;
} OgmrMagicLinkDesc;

typedef struct OgmrMagicComposeDescriptor {
    const OgmrSpell* OGMR_NULLABLE defs;
    size_t defCount;
    const OgmrMagicInstanceDesc* OGMR_NULLABLE instances;
    size_t instanceCount;
    const OgmrMagicLinkDesc* OGMR_NULLABLE links;
    size_t linkCount;
} OgmrMagicComposeDescriptor;

#define OGMR_MAGIC_COMPOSE_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrMagicComposeDescriptor){ NULL, 0, NULL, 0, NULL, 0 }

/* ---- 6.4 Adapter Capabilities, Runtime Payloads & Descriptors ----------------------------- */

/**
 * Per-Adapter safety limits. Initialise with `OGMR_SAFETY_LIMITS_INIT` so unspecified fields
 * use library defaults (`OGMR_LIMIT_*_DEFAULT`); explicit `0` caps `uint32_t` counts at zero.
 * Negative or non-finite `maxBudget` / `maxDuration` select library defaults, while `maxTickDt`
 * must be finite and strictly positive (`<= 0` or non-finite falls back to the library default).
 */
typedef struct OgmrSafetyLimits {
    double maxBudget;
    uint32_t maxCarriers;
    uint32_t maxActivationsPerTick;
    uint32_t maxDeliveriesPerTick;
    uint32_t maxProcesses;
    double maxDuration;
    double maxTickDt;
} OgmrSafetyLimits;

#define OGMR_SAFETY_LIMITS_INIT \
    OGMR_INIT(OgmrSafetyLimits){ \
        OGMR_LIMIT_F64_DEFAULT, OGMR_LIMIT_U32_DEFAULT, OGMR_LIMIT_U32_DEFAULT, \
        OGMR_LIMIT_U32_DEFAULT, OGMR_LIMIT_U32_DEFAULT, OGMR_LIMIT_F64_DEFAULT, \
        OGMR_LIMIT_F64_DEFAULT \
    }

typedef struct OgmrGroundingDesc {
    OgmrConceptId conceptId;
    OgmrFidelity fidelity;
} OgmrGroundingDesc;

typedef struct OgmrWorldCapabilities {
    const OgmrGroundingDesc* OGMR_NULLABLE groundings;
    size_t groundingCount;
    const OgmrConceptId* OGMR_NULLABLE senses;
    size_t senseCount;
    const OgmrConceptId* OGMR_NULLABLE scopes;
    size_t scopeCount;
    const OgmrConceptId* OGMR_NULLABLE aspects;
    size_t aspectCount;
} OgmrWorldCapabilities;

#define OGMR_WORLD_CAPABILITIES_INIT \
    OGMR_INIT(OgmrWorldCapabilities){ NULL, 0, NULL, 0, NULL, 0, NULL, 0 }

/**
 * Borrowed runtime scope view embedded in Adapter callback payloads (valid only during the call).
 * Test presence via `conceptId != OGMR_CONCEPT_ID_INVALID` (not `args != NULL`, which is NULL for
 * zero-parameter scopes, and not `conceptId != 0`, since `0` is a valid concept ID).
 * Absent scopes are canonical `{ OGMR_CONCEPT_ID_INVALID, 0, NULL }`; when `argCount > 0`, `args`
 * is guaranteed non-NULL and holds `argCount` positional doubles in canonical inherited+own order.
 */
typedef struct OgmrScopeUse {
    OgmrConceptId conceptId;
    uint32_t argCount;
    const double* OGMR_NULLABLE args;
} OgmrScopeUse;

#define OGMR_SCOPE_USE_INIT OGMR_INIT(OgmrScopeUse){ OGMR_CONCEPT_ID_INVALID, 0, NULL }

typedef struct OgmrResolvedAspect {
    OgmrConceptId conceptId;
    double value;    /**< Value in the modulation's algebra (multiplicative factor or offset). */
    double strength; /**< Effective normalised strength in [-1, 1] after P3 budget scaling. */
} OgmrResolvedAspect;

struct OgmrDelivery {
    OgmrConceptId conceptId;
    double amount;   /**< Signed amount in the signal's own units (= routed flux / cost). */
    OgmrBytesView locus;
    OgmrScopeUse scope;
    const OgmrResolvedAspect* OGMR_NULLABLE aspects;
    size_t aspectCount;
    double progress; /**< Normalised progress in [0, 1] for continuous emit (0 for instant). */
    double elapsed;
    uint64_t source;
};

struct OgmrReceipt {
    /** Magnitude actually absorbed, 0 <= absorbed <= |amount|. Remainder dissipates. */
    double absorbed;
};

struct OgmrSenseQuery {
    OgmrConceptId conceptId;
    OgmrBytesView locus;
    OgmrScopeUse scope;
    const OgmrResolvedAspect* OGMR_NULLABLE aspects;
    size_t aspectCount;
    double elapsed;
    uint64_t source;
};

struct OgmrModifierApplication {
    OgmrConceptId conceptId;
    double value;
    double strength;
    OgmrBytesView locus;
    OgmrScopeUse scope;
    uint64_t source;
};

struct OgmrModifierResult {
    OgmrBool accepted;
    OgmrModifierHandle handle;
    /** M2 rate scale (> 0). Values <= 0 or NaN default to 1.0. */
    double costScale;
};

#define OGMR_MODIFIER_REJECTED OGMR_INIT(OgmrModifierResult){ OGMR_FALSE, 0, 1.0 }

struct OgmrCarrierLaunch {
    OgmrBytesView locus;
    uint32_t index;
    double count;
    OgmrScopeUse scope;
    const OgmrResolvedAspect* OGMR_NULLABLE modifiers;
    size_t modifierCount;
    uint64_t source;
};

struct OgmrCarrierLaunchResult {
    OgmrBool accepted;
    OgmrCarrierHandle handle;
};

#define OGMR_CARRIER_REJECTED OGMR_INIT(OgmrCarrierLaunchResult){ OGMR_FALSE, 0 }

struct OgmrLocusMergeEntry {
    OgmrBytesView locus;
    double weight;
};

struct OgmrLocusEvolveQuery {
    OgmrBytesView locus;
    const OgmrResolvedAspect* OGMR_NULLABLE aspects;
    size_t aspectCount;
    double elapsed;
};

struct OgmrEvent {
    uint64_t runId;
    double time;
    OgmrEventType type;
    int32_t instanceIndex; /**< -1 if not applicable. */
    int32_t nodeIndex;     /**< -1 if not applicable. */
    OgmrRole role;         /**< OGMR_ROLE_NULL if not applicable. */
    uint64_t processId;    /**< 0 if not applicable. */
    OgmrBytesView locus;   /**< { NULL, 0 } if not applicable. */
    double flux;
    int32_t fromInstance;  /**< -1 if not applicable. */
    int32_t fromPort;      /**< -1 if not applicable. */
    OgmrStringView detail; /**< { NULL, 0 } if not applicable. */
};

typedef struct OgmrAdapterVTable {
    /* Required */
    OgmrDeliverCallback deliver;
    OgmrSenseCallback sense;

    /* Optional reversible modifiers (provide apply + revoke if any modulation is grounded) */
    OgmrApplyModifierCallback OGMR_NULLABLE applyModifier;
    OgmrMoveModifierCallback OGMR_NULLABLE moveModifier;
    OgmrRevokeModifierCallback OGMR_NULLABLE revokeModifier;

    /* Optional propagating carriers (provide all three or leave all three NULL) */
    OgmrLaunchCarrierCallback OGMR_NULLABLE launchCarrier;
    OgmrTrackCarrierCallback OGMR_NULLABLE trackCarrier;
    OgmrReleaseCarrierCallback OGMR_NULLABLE releaseCarrier;

    /* Optional locus transformations */
    OgmrMergeLociCallback OGMR_NULLABLE mergeLoci;
    OgmrEvolveLocusCallback OGMR_NULLABLE evolveLocus;

    /* Optional lifecycle event observer */
    OgmrEventCallback OGMR_NULLABLE onEvent;
} OgmrAdapterVTable;

#define OGMR_ADAPTER_VTABLE_INIT \
    OGMR_INIT(OgmrAdapterVTable){ NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL }

typedef struct OgmrAdapterDescriptor {
    OgmrWorldCapabilities capabilities;
    OgmrSafetyLimits limits;
    OgmrAdapterVTable vtable;
    /** Opaque context pointer passed to every vtable callback for this Adapter. */
    void* OGMR_NULLABLE userdata;
    /**
     * Optional destructor called once with `userdata` when a successfully created Adapter
     * (and every OgmrRun referencing it) is released. Never called if creation fails.
     */
    OgmrUserdataDestroyCallback OGMR_NULLABLE destroyUserdata;
} OgmrAdapterDescriptor;

#define OGMR_ADAPTER_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrAdapterDescriptor){ \
        OGMR_WORLD_CAPABILITIES_INIT, OGMR_SAFETY_LIMITS_INIT, OGMR_ADAPTER_VTABLE_INIT, NULL, NULL \
    }

/* ---- 6.5 Perform Descriptor --------------------------------------------------------------- */

typedef struct OgmrPerformDescriptor {
    /** Initial opaque locus bytes (copied internally if the run persists past t = 0). */
    OgmrBytesView locus;
    /** Dimensionless flux budget (clamped to `[0, adapter.limits.maxBudget]`). */
    double budget;
    /** Optional opaque initiator ID echoed to callbacks (e.g. caster entity ID). */
    uint64_t source;
    /** Optional host-chosen ID echoed in `OgmrEvent.runId`. */
    uint64_t runId;
} OgmrPerformDescriptor;

#define OGMR_PERFORM_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrPerformDescriptor){ OGMR_BYTES_VIEW_INIT, 0.0, 0, 0 }

/* ============================================================================================
 * 7. API Functions
 *
 * Output handle contract: every `ogmr*Create*`, `ogmrRegistryComposeMagic`, and `ogmrPerform`
 * clears `*out* = NULL` whenever the output pointer is non-NULL, before validating other inputs.
 * ============================================================================================ */

/* ---- 7.1 ABI Version & Library Info ------------------------------------------------------- */

OGMR_API uint32_t OGMR_CALL ogmrGetAbiVersion(void);
OGMR_API void     OGMR_CALL ogmrGetSpecInfo(OgmrSpecInfo* outInfo);
OGMR_API void     OGMR_CALL ogmrGetDefaultSafetyLimits(OgmrSafetyLimits* outLimits);

/* ---- 7.2 Context -------------------------------------------------------------------------- */

OGMR_API OgmrStatus OGMR_CALL ogmrCreateContext(
    const OgmrContextDescriptor* OGMR_NULLABLE descriptor,
    OgmrContext* outContext
);
OGMR_API void OGMR_CALL ogmrContextAddRef(OgmrContext context);
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);

/* ---- 7.3 Lexicon & Bridge ----------------------------------------------------------------- */

OGMR_API OgmrStatus OGMR_CALL ogmrContextCreateLexicon(
    OgmrContext context,
    const OgmrLexiconDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrLexicon* outLexicon
);
OGMR_API OgmrStatus OGMR_CALL ogmrContextCreateLexiconFromJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrLexicon* outLexicon
);
OGMR_API void OGMR_CALL ogmrLexiconAddRef(OgmrLexicon lexicon);
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);

OGMR_API OgmrStatus OGMR_CALL ogmrContextCreateBridge(
    OgmrContext context,
    const OgmrBridgeDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrBridge* outBridge
);
OGMR_API OgmrStatus OGMR_CALL ogmrContextCreateBridgeFromJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrBridge* outBridge
);
OGMR_API void OGMR_CALL ogmrBridgeAddRef(OgmrBridge bridge);
OGMR_API void OGMR_CALL ogmrBridgeRelease(OgmrBridge bridge);

/* ---- 7.4 Registry ------------------------------------------------------------------------- */

/** Lexicons in `descriptor->lexicons` may be supplied in any order (resolved by `extends`). */
OGMR_API OgmrStatus OGMR_CALL ogmrContextCreateRegistry(
    OgmrContext context,
    const OgmrRegistryDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrRegistry* outRegistry
);
OGMR_API void OGMR_CALL ogmrRegistryAddRef(OgmrRegistry registry);
OGMR_API void OGMR_CALL ogmrRegistryRelease(OgmrRegistry registry);

/** Returns `OGMR_CONCEPT_ID_INVALID` if `registry` is NULL or `conceptRef` is not found. */
OGMR_API OgmrConceptId OGMR_CALL ogmrRegistryFindConcept(OgmrRegistry registry, OgmrStringView conceptRef);
OGMR_API OgmrStatus OGMR_CALL ogmrRegistryGetLexiconHash(
    OgmrRegistry registry,
    OgmrStringView lexiconId,
    OgmrHash* outHash
);

/* ---- 7.5 Standalone Schema Validation ----------------------------------------------------- */

OGMR_API OgmrStatus OGMR_CALL ogmrContextValidateLexiconJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus OGMR_CALL ogmrRegistryValidateLexiconJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus OGMR_CALL ogmrRegistryValidateBridgeJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus OGMR_CALL ogmrRegistryValidateSpellJson(
    OgmrRegistry registry,
    OgmrStringView lexiconId,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus OGMR_CALL ogmrRegistryValidateMagicJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);

/* ---- 7.6 Spell (Total Projection & Canonicalisation) -------------------------------------- */

OGMR_API OgmrStatus OGMR_CALL ogmrRegistryCreateSpell(
    OgmrRegistry registry,
    const OgmrSpellDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrSpell* outSpell
);
OGMR_API OgmrStatus OGMR_CALL ogmrRegistryCreateSpellFromJson(
    OgmrRegistry registry,
    OgmrStringView lexiconId,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrSpell* outSpell
);
OGMR_API void OGMR_CALL ogmrSpellAddRef(OgmrSpell spell);
OGMR_API void OGMR_CALL ogmrSpellRelease(OgmrSpell spell);

/** Writes the 32-byte SHA-256 hash into `*outHash` (all-zero if `spell` is NULL; no-op if `outHash` is NULL). */
OGMR_API void OGMR_CALL ogmrSpellGetHash(OgmrSpell spell, OgmrHash* outHash);
OGMR_API OgmrStatus OGMR_CALL ogmrSpellExportCanonicalJson(
    OgmrSpell spell,
    OgmrWriteCallback write,
    void* OGMR_NULLABLE userdata
);

/* ---- 7.7 Magic (Total Projection, Composition & Canonicalisation) ------------------------- */

OGMR_API OgmrStatus OGMR_CALL ogmrRegistryCreateMagicFromJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrMagic* outMagic
);
OGMR_API OgmrStatus OGMR_CALL ogmrRegistryComposeMagic(
    OgmrRegistry registry,
    const OgmrMagicComposeDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrMagic* outMagic
);
OGMR_API void OGMR_CALL ogmrMagicAddRef(OgmrMagic magic);
OGMR_API void OGMR_CALL ogmrMagicRelease(OgmrMagic magic);

/** Writes the 32-byte SHA-256 hash into `*outHash` (all-zero if `magic` is NULL; no-op if `outHash` is NULL). */
OGMR_API void OGMR_CALL ogmrMagicGetHash(OgmrMagic magic, OgmrHash* outHash);
OGMR_API OgmrStatus OGMR_CALL ogmrMagicVerifyPins(
    OgmrMagic magic,
    OgmrRegistry registry,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus OGMR_CALL ogmrMagicExportCanonicalJson(
    OgmrMagic magic,
    OgmrWriteCallback write,
    void* OGMR_NULLABLE userdata
);

/* ---- 7.8 Adapter & Callback Sinks --------------------------------------------------------- */

OGMR_API OgmrStatus OGMR_CALL ogmrRegistryCreateAdapter(
    OgmrRegistry registry,
    const OgmrAdapterDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrAdapter* outAdapter
);
OGMR_API void OGMR_CALL ogmrAdapterAddRef(OgmrAdapter adapter);
OGMR_API void OGMR_CALL ogmrAdapterRelease(OgmrAdapter adapter);

OGMR_API void OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);
OGMR_API void OGMR_CALL ogmrCarrierSinkSetLocus(OgmrCarrierSink sink, OgmrBytesView locus);
OGMR_API void OGMR_CALL ogmrCarrierSinkAddContact(
    OgmrCarrierSink sink,
    OgmrBytesView contactLocus,
    OgmrStringView detail
);
OGMR_API void OGMR_CALL ogmrCarrierSinkSetStopped(OgmrCarrierSink sink, OgmrBool stopped);

/* ---- 7.9 Perform & Run -------------------------------------------------------------------- */

/**
 * Start a cast synchronously: checks lexicon `pins`, dispatches `entry` flux, drains `t = 0`.
 * Returns `OGMR_STATUS_PIN_MISMATCH` if any pinned lexicon hash disagrees with `adapter`'s registry.
 * If the cast completes synchronously at `t = 0`, `*outRun` is set to NULL (nothing to tick/release).
 */
OGMR_API OgmrStatus OGMR_CALL ogmrPerform(
    OgmrAdapter adapter,
    OgmrMagic magic,
    const OgmrPerformDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrRun* outRun
);
/**
 * Advance a live run by `dt` seconds.
 * If `ogmrRunTick` returns an error (other than `OGMR_STATUS_REENTRANT_CALL`), the run state
 * may already have partially advanced; callers should NOT retry ticking and should tear down
 * via `ogmrRunCancel` / `ogmrRunRelease`.
 */
OGMR_API OgmrStatus OGMR_CALL ogmrRunTick(OgmrRun run, double dt);
OGMR_API OgmrStatus OGMR_CALL ogmrRunCancel(OgmrRun run);
OGMR_API OgmrBool   OGMR_CALL ogmrRunIsDone(OgmrRun run);
/** Release a run handle (revoking any remaining modifiers/carriers). MUST NOT be called re-entrantly from an adapter callback. */
OGMR_API void       OGMR_CALL ogmrRunRelease(OgmrRun run);

#if defined(__cplusplus)
} /* extern "C" */
#endif

#endif /* OGMR_H_ */
