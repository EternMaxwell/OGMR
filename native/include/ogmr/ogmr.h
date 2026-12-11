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
 *      Distinct OgmrRun instances share no mutable state; parallel ticking safety depends solely
 *      on the host Adapter.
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

/* Allocator callbacks */
typedef void* (*OgmrAllocCallback)(void* OGMR_NULLABLE userdata, size_t size, size_t align);
typedef void* (*OgmrReallocCallback)(
    void* OGMR_NULLABLE userdata,
    void* OGMR_NULLABLE ptr,
    size_t oldSize,
    size_t newSize,
    size_t align
);
typedef void (*OgmrFreeCallback)(
    void* OGMR_NULLABLE userdata,
    void* OGMR_NULLABLE ptr,
    size_t size,
    size_t align
);

/** Synchronous diagnostic callback (`path` and `message` are valid only during the call). */
typedef void (*OgmrDiagnosticCallback)(
    OgmrDiagnosticSeverity severity,
    OgmrStatus status,
    OgmrStringView path,
    OgmrStringView message,
    void* OGMR_NULLABLE userdata
);

/** Streaming export callback; return OGMR_FALSE to abort (`OGMR_STATUS_WRITE_ABORTED`). */
typedef OgmrBool (*OgmrWriteCallback)(
    const uint8_t* data,
    size_t size,
    void* OGMR_NULLABLE userdata
);

/* Adapter vtable callbacks (synchronous, MUST NOT re-enter ogmrRunTick / ogmrRunCancel) */
typedef OgmrReceipt (*OgmrDeliverCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrDelivery* delivery
);
typedef double (*OgmrSenseCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrSenseQuery* query
);
typedef OgmrModifierResult (*OgmrApplyModifierCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrModifierApplication* application
);
typedef void (*OgmrMoveModifierCallback)(
    void* OGMR_NULLABLE userdata,
    OgmrModifierHandle handle,
    OgmrBytesView locus
);
typedef void (*OgmrRevokeModifierCallback)(
    void* OGMR_NULLABLE userdata,
    OgmrModifierHandle handle
);
typedef OgmrCarrierLaunchResult (*OgmrLaunchCarrierCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrCarrierLaunch* launch
);
typedef OgmrBool (*OgmrTrackCarrierCallback)(
    void* OGMR_NULLABLE userdata,
    OgmrCarrierHandle handle,
    OgmrCarrierSink sink
);
typedef void (*OgmrReleaseCarrierCallback)(
    void* OGMR_NULLABLE userdata,
    OgmrCarrierHandle handle
);
typedef OgmrBool (*OgmrMergeLociCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrLocusMergeEntry* entries,
    size_t entryCount,
    OgmrLocusSink outLocus
);
typedef OgmrBool (*OgmrEvolveLocusCallback)(
    void* OGMR_NULLABLE userdata,
    const OgmrLocusEvolveQuery* query,
    OgmrLocusSink outLocus
);
typedef void (*OgmrEventCallback)(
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
} OgmrAllocator;

#define OGMR_ALLOCATOR_INIT OGMR_INIT(OgmrAllocator){ NULL, NULL, NULL, NULL }

typedef struct OgmrDiagnosticSink {
    OgmrDiagnosticCallback OGMR_NULLABLE callback;
    void* OGMR_NULLABLE userdata;
} OgmrDiagnosticSink;

#define OGMR_DIAGNOSTIC_SINK_INIT OGMR_INIT(OgmrDiagnosticSink){ NULL, NULL }

typedef struct OgmrRange {
    double min;
    double max;
    double defaultValue;
    OgmrBool isLog;
    /** Set OGMR_TRUE when this optional range is supplied. */
    OgmrBool present;
} OgmrRange;

#define OGMR_RANGE_INIT OGMR_INIT(OgmrRange){ 0.0, 0.0, 0.0, OGMR_FALSE, OGMR_FALSE }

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

typedef struct OgmrScopeParamDesc {
    OgmrStringView name;
    OgmrRange range;
} OgmrScopeParamDesc;

typedef struct OgmrSignalConceptDesc {
    double cost;
    OgmrBool isSigned;
    OgmrRange senseRange;
    OgmrRefinesDesc refines;
    const OgmrDegradeDesc* OGMR_NULLABLE degrades;
    size_t degradeCount;
} OgmrSignalConceptDesc;

typedef struct OgmrModulationConceptDesc {
    OgmrModulationAlgebra algebra;
    double neutral;
    double bounds[2];
    double cost;
    OgmrRefinesDesc refines;
    const OgmrDegradeDesc* OGMR_NULLABLE degrades;
    size_t degradeCount;
} OgmrModulationConceptDesc;

typedef struct OgmrScopeConceptDesc {
    OgmrRefinesDesc refines;
    const OgmrScopeParamDesc* OGMR_NULLABLE params;
    size_t paramCount;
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
 */
typedef struct OgmrLexiconDescriptor {
    OgmrStringView id;
    OgmrStringView version;
    const OgmrStringView* OGMR_NULLABLE extendsIds;
    size_t extendsCount;
    OgmrLexiconRanges ranges;
    const OgmrConceptDesc* OGMR_NULLABLE concepts;
    size_t conceptCount;
} OgmrLexiconDescriptor;

#define OGMR_LEXICON_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrLexiconDescriptor){ \
        OGMR_STRING_VIEW_INIT, OGMR_STRING_VIEW_INIT, NULL, 0, \
        OGMR_LEXICON_RANGES_INIT, NULL, 0 \
    }

typedef struct OgmrBridgeMappingDesc {
    OgmrStringView fromConcept;
    const OgmrDegradeDesc* OGMR_NULLABLE targets;
    size_t targetCount;
} OgmrBridgeMappingDesc;

typedef struct OgmrBridgeDescriptor {
    OgmrStringView id;
    OgmrStringView fromLexicon;
    OgmrStringView toLexicon;
    const OgmrBridgeMappingDesc* OGMR_NULLABLE mappings;
    size_t mappingCount;
} OgmrBridgeDescriptor;

#define OGMR_BRIDGE_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrBridgeDescriptor){ \
        OGMR_STRING_VIEW_INIT, OGMR_STRING_VIEW_INIT, OGMR_STRING_VIEW_INIT, NULL, 0 \
    }

typedef struct OgmrRegistryDescriptor {
    const OgmrLexicon* OGMR_NULLABLE lexicons;
    size_t lexiconCount;
    const OgmrBridge* OGMR_NULLABLE bridges;
    size_t bridgeCount;
} OgmrRegistryDescriptor;

#define OGMR_REGISTRY_DESCRIPTOR_INIT OGMR_INIT(OgmrRegistryDescriptor){ NULL, 0, NULL, 0 }

/* ---- 6.3 Spell & Magic Descriptors (Structured & Compose) --------------------------------- */

/**
 * Instantiated scope concept + positional parameter slice (in the scope's canonical inherited+own
 * parameter order). Used in both `OgmrSpellDescriptor` and runtime Adapter payloads.
 */
typedef struct OgmrScopeUse {
    OgmrConceptId conceptId;
    const double* OGMR_NULLABLE args;
    size_t argCount;
} OgmrScopeUse;

#define OGMR_SCOPE_USE_INIT OGMR_INIT(OgmrScopeUse){ OGMR_CONCEPT_ID_INVALID, NULL, 0 }

typedef struct OgmrChannelDesc {
    OgmrConceptId conceptId;
    double weight;
    /** Sign (+1 / -1) for signal `emit`, normalised strength in [-1, 1] for modulations. */
    double value;
} OgmrChannelDesc;

typedef struct OgmrEmitNodeDesc {
    double duration;
    const OgmrScopeUse* OGMR_NULLABLE scope;
    const OgmrChannelDesc* OGMR_NULLABLE channels;
    size_t channelCount;
    const OgmrChannelDesc* OGMR_NULLABLE aspects;
    size_t aspectCount;
} OgmrEmitNodeDesc;

typedef struct OgmrModulateNodeDesc {
    double duration;
    const OgmrScopeUse* OGMR_NULLABLE scope;
    const OgmrChannelDesc* OGMR_NULLABLE channels;
    size_t channelCount;
} OgmrModulateNodeDesc;

typedef struct OgmrPropagateNodeDesc {
    double duration;
    double count;
    double perContact;
    const OgmrScopeUse* OGMR_NULLABLE scope;
    const OgmrChannelDesc* OGMR_NULLABLE modifiers;
    size_t modifierCount;
} OgmrPropagateNodeDesc;

typedef struct OgmrGateNodeDesc {
    double duration;
    OgmrGateTrigger trigger;
    /** Signal concept ID when `trigger == OGMR_GATE_TRIGGER_SENSE`, else OGMR_CONCEPT_ID_INVALID. */
    OgmrConceptId sensor;
    int32_t polarity; /**< +1 or -1. */
    double threshold;
    double cooldown;
    double perFire;
    const OgmrScopeUse* OGMR_NULLABLE scope;
    const OgmrChannelDesc* OGMR_NULLABLE aspects;
    size_t aspectCount;
} OgmrGateNodeDesc;

typedef struct OgmrPortNodeDesc {
    uint32_t port;
} OgmrPortNodeDesc;

typedef struct OgmrFlowNodeDesc {
    OgmrRole role;
    double onset;
    union {
        OgmrEmitNodeDesc emit;
        OgmrModulateNodeDesc modulate;
        OgmrPropagateNodeDesc propagate;
        OgmrGateNodeDesc gate;
        OgmrPortNodeDesc port;
    } data;
} OgmrFlowNodeDesc;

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
} OgmrSpellDescriptor;

#define OGMR_SPELL_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrSpellDescriptor){ OGMR_STRING_VIEW_INIT, NULL, 0, NULL, 0, NULL, 0 }

typedef struct OgmrMagicInstanceDesc {
    uint32_t defIndex;
    double entryWeight;
    OgmrJoinMode join;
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

typedef struct OgmrResolvedAspect {
    OgmrConceptId conceptId;
    double value;    /**< Value in the modulation's algebra (multiplicative factor or offset). */
    double strength; /**< Effective normalised strength in [-1, 1] after P3 budget scaling. */
} OgmrResolvedAspect;

struct OgmrDelivery {
    OgmrConceptId conceptId;
    double amount;   /**< Signed amount in the signal's own units (= routed flux / cost). */
    OgmrBytesView locus;
    const OgmrScopeUse* OGMR_NULLABLE scope;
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
    const OgmrScopeUse* OGMR_NULLABLE scope;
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
    const OgmrScopeUse* OGMR_NULLABLE scope;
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
    const OgmrScopeUse* OGMR_NULLABLE scope;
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
    uint64_t processId;    /**< 0 if not applicable. */
    OgmrRole role;         /**< OGMR_ROLE_NULL if not applicable. */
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
    /** Default userdata passed to callbacks when `execUserdata` is NULL. */
    void* OGMR_NULLABLE defaultUserdata;
} OgmrAdapterDescriptor;

#define OGMR_ADAPTER_DESCRIPTOR_INIT \
    OGMR_INIT(OgmrAdapterDescriptor){ \
        OGMR_WORLD_CAPABILITIES_INIT, OGMR_SAFETY_LIMITS_INIT, OGMR_ADAPTER_VTABLE_INIT, NULL \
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
 * ============================================================================================ */

/* ---- 7.1 ABI Version & Library Info ------------------------------------------------------- */

OGMR_API uint32_t ogmrGetAbiVersion(void);
OGMR_API void     ogmrGetSpecInfo(OgmrSpecInfo* outInfo);
OGMR_API void     ogmrGetDefaultSafetyLimits(OgmrSafetyLimits* outLimits);

/* ---- 7.2 Context -------------------------------------------------------------------------- */

OGMR_API OgmrStatus ogmrCreateContext(
    const OgmrContextDescriptor* OGMR_NULLABLE descriptor,
    OgmrContext* outContext
);
OGMR_API void ogmrContextAddRef(OgmrContext context);
OGMR_API void ogmrContextRelease(OgmrContext context);

/* ---- 7.3 Lexicon & Bridge ----------------------------------------------------------------- */

OGMR_API OgmrStatus ogmrContextCreateLexicon(
    OgmrContext context,
    const OgmrLexiconDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrLexicon* outLexicon
);
OGMR_API OgmrStatus ogmrContextCreateLexiconFromJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrLexicon* outLexicon
);
OGMR_API void ogmrLexiconAddRef(OgmrLexicon lexicon);
OGMR_API void ogmrLexiconRelease(OgmrLexicon lexicon);

OGMR_API OgmrStatus ogmrContextCreateBridge(
    OgmrContext context,
    const OgmrBridgeDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrBridge* outBridge
);
OGMR_API OgmrStatus ogmrContextCreateBridgeFromJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrBridge* outBridge
);
OGMR_API void ogmrBridgeAddRef(OgmrBridge bridge);
OGMR_API void ogmrBridgeRelease(OgmrBridge bridge);

/* ---- 7.4 Registry ------------------------------------------------------------------------- */

OGMR_API OgmrStatus ogmrContextCreateRegistry(
    OgmrContext context,
    const OgmrRegistryDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrRegistry* outRegistry
);
OGMR_API void ogmrRegistryAddRef(OgmrRegistry registry);
OGMR_API void ogmrRegistryRelease(OgmrRegistry registry);

OGMR_API OgmrConceptId ogmrRegistryFindConcept(OgmrRegistry registry, OgmrStringView conceptRef);
OGMR_API OgmrStatus ogmrRegistryGetLexiconHash(
    OgmrRegistry registry,
    OgmrStringView lexiconId,
    OgmrHash* outHash
);

/* ---- 7.5 Standalone Schema Validation ----------------------------------------------------- */

OGMR_API OgmrStatus ogmrContextValidateLexiconJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus ogmrRegistryValidateLexiconJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus ogmrRegistryValidateBridgeJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus ogmrRegistryValidateSpellJson(
    OgmrRegistry registry,
    OgmrStringView lexiconId,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus ogmrRegistryValidateMagicJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);

/* ---- 7.6 Spell (Total Projection & Canonicalisation) -------------------------------------- */

OGMR_API OgmrStatus ogmrRegistryCreateSpell(
    OgmrRegistry registry,
    const OgmrSpellDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrSpell* outSpell
);
OGMR_API OgmrStatus ogmrRegistryCreateSpellFromJson(
    OgmrRegistry registry,
    OgmrStringView lexiconId,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrSpell* outSpell
);
OGMR_API void ogmrSpellAddRef(OgmrSpell spell);
OGMR_API void ogmrSpellRelease(OgmrSpell spell);

OGMR_API void ogmrSpellGetHash(OgmrSpell spell, OgmrHash* outHash);
OGMR_API OgmrStatus ogmrSpellExportCanonicalJson(
    OgmrSpell spell,
    OgmrWriteCallback write,
    void* OGMR_NULLABLE userdata
);

/* ---- 7.7 Magic (Total Projection, Composition & Canonicalisation) ------------------------- */

OGMR_API OgmrStatus ogmrRegistryCreateMagicFromJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrMagic* outMagic
);
OGMR_API OgmrStatus ogmrRegistryComposeMagic(
    OgmrRegistry registry,
    const OgmrMagicComposeDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrMagic* outMagic
);
OGMR_API void ogmrMagicAddRef(OgmrMagic magic);
OGMR_API void ogmrMagicRelease(OgmrMagic magic);

OGMR_API void ogmrMagicGetHash(OgmrMagic magic, OgmrHash* outHash);
OGMR_API OgmrStatus ogmrMagicVerifyPins(
    OgmrMagic magic,
    OgmrRegistry registry,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics
);
OGMR_API OgmrStatus ogmrMagicExportCanonicalJson(
    OgmrMagic magic,
    OgmrWriteCallback write,
    void* OGMR_NULLABLE userdata
);

/* ---- 7.8 Adapter & Callback Sinks --------------------------------------------------------- */

OGMR_API OgmrStatus ogmrRegistryCreateAdapter(
    OgmrRegistry registry,
    const OgmrAdapterDescriptor* descriptor,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrAdapter* outAdapter
);
OGMR_API void ogmrAdapterAddRef(OgmrAdapter adapter);
OGMR_API void ogmrAdapterRelease(OgmrAdapter adapter);

OGMR_API void ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);
OGMR_API void ogmrCarrierSinkSetLocus(OgmrCarrierSink sink, OgmrBytesView locus);
OGMR_API void ogmrCarrierSinkAddContact(
    OgmrCarrierSink sink,
    OgmrBytesView contactLocus,
    OgmrStringView detail
);
OGMR_API void ogmrCarrierSinkSetStopped(OgmrCarrierSink sink, OgmrBool stopped);

/* ---- 7.9 Perform & Run -------------------------------------------------------------------- */

/**
 * Start a cast synchronously: checks lexicon `pins`, dispatches `entry` flux, drains `t = 0`.
 * Returns `OGMR_STATUS_PIN_MISMATCH` if any pinned lexicon hash disagrees with `adapter`'s registry.
 * If the cast completes synchronously at `t = 0`, `*outRun` is set to NULL (nothing to tick/release).
 */
OGMR_API OgmrStatus ogmrPerform(
    OgmrAdapter adapter,
    OgmrMagic magic,
    const OgmrPerformDescriptor* descriptor,
    void* OGMR_NULLABLE execUserdata,
    const OgmrDiagnosticSink* OGMR_NULLABLE diagnostics,
    OgmrRun* outRun
);
OGMR_API OgmrStatus ogmrRunTick(OgmrRun run, double dt, void* OGMR_NULLABLE execUserdata);
OGMR_API OgmrStatus ogmrRunCancel(OgmrRun run, void* OGMR_NULLABLE execUserdata);
OGMR_API OgmrBool   ogmrRunIsDone(OgmrRun run);
OGMR_API void       ogmrRunRelease(OgmrRun run);

#if defined(__cplusplus)
} /* extern "C" */
#endif

#endif /* OGMR_H_ */
