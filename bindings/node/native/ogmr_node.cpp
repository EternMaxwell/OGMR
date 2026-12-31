#include "napi_min.h"
#include "ogmr/ogmr.h"

#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <exception>
#include <limits>
#include <memory>
#include <new>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr double kInf = std::numeric_limits<double>::infinity();
constexpr double kMaxSafeInt = 9007199254740991.0; // 2^53 - 1

/* ========================================================================= */
/* 1. Per-Env Instance Data & Error Construction                             */
/* ========================================================================= */

struct AddonInstanceData {
    napi_ref errorFactory = nullptr;
    std::unordered_set<const void*> liveBoxes;
};

AddonInstanceData* getInstanceData(napi_env env) noexcept {
    void* rawInst = nullptr;
    if (napi_get_instance_data(env, &rawInst) != napi_ok || rawInst == nullptr) {
        return nullptr;
    }
    return static_cast<AddonInstanceData*>(rawInst);
}

void unregisterLiveBox(napi_env env, const void* box) noexcept {
    AddonInstanceData* inst = getInstanceData(env);
    if (inst && box) {
        inst->liveBoxes.erase(box);
    }
}

void finalizeInstanceData(napi_env env, void* data, void* /*hint*/) {
    auto* inst = static_cast<AddonInstanceData*>(data);
    if (!inst) return;
    if (inst->errorFactory) {
        napi_delete_reference(env, inst->errorFactory);
        inst->errorFactory = nullptr;
    }
    inst->liveBoxes.clear();
    delete inst;
}

const char* statusName(OgmrStatus st) noexcept {
    switch (st) {
        case OGMR_STATUS_OK: return "OK";
        case OGMR_STATUS_INVALID_ARGUMENT: return "INVALID_ARGUMENT";
        case OGMR_STATUS_INVALID_STATE: return "INVALID_STATE";
        case OGMR_STATUS_VALIDATION_FAILED: return "VALIDATION_FAILED";
        case OGMR_STATUS_ALREADY_EXISTS: return "ALREADY_EXISTS";
        case OGMR_STATUS_REENTRANT_CALL: return "REENTRANT_CALL";
        case OGMR_STATUS_NOT_FOUND: return "NOT_FOUND";
        case OGMR_STATUS_OUT_OF_MEMORY: return "OUT_OF_MEMORY";
        default: return "UNKNOWN";
    }
}

const char* validationErrorName(uint32_t code) noexcept {
    switch (code) {
        case 0u: return "NONE";
        case 1u: return "ARBITRAGE_CYCLE";
        case 2u: return "EMPTY_GRAPH";
        case 3u: return "EXIT_WEIGHT_OVERFLOW";
        case 4u: return "ZERO_LATENCY_CYCLE";
        case 5u: return "UNREACHABLE_CONVERSION";
        case 6u: return "UNALLOWED_MEASURE";
        case 7u: return "UNRESOLVED_MEASURE";
        case 8u: return "INVALID_PARAM_COUNT";
        case 9u: return "INVALID_EXIT_KIND";
        case OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT: return "UNRESOLVED_CONCEPT";
        case OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE: return "UNHANDLED_IN_MEASURE";
        case OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT: return "UNHANDLED_OUT_CONCEPT";
        case OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE: return "UNHANDLED_OUT_NONE";
        default: return "UNKNOWN";
    }
}

napi_value makeUndefined(napi_env env) {
    napi_value v = nullptr;
    napi_get_undefined(env, &v);
    return v;
}

napi_value makeNull(napi_env env) {
    napi_value v = nullptr;
    napi_get_null(env, &v);
    return v;
}

bool setProp(napi_env env, napi_value obj, const char* name, napi_value val) {
    if (val == nullptr) return false;
    napi_property_descriptor desc{
        name, nullptr, nullptr, nullptr, nullptr, val, napi_default_jsproperty, nullptr};
    return napi_define_properties(env, obj, 1u, &desc) == napi_ok;
}

napi_value createJsonErrorObject(napi_env env, const OgmrJsonError& err) {
    napi_value obj = nullptr;
    if (napi_create_object(env, &obj) != napi_ok) return nullptr;

    napi_value vOffset = nullptr, vLine = nullptr, vCol = nullptr, vCode = nullptr;
    if (napi_create_double(env, static_cast<double>(err.byteOffset), &vOffset) != napi_ok ||
        napi_create_uint32(env, err.line, &vLine) != napi_ok ||
        napi_create_uint32(env, err.column, &vCol) != napi_ok ||
        napi_create_uint32(env, static_cast<uint32_t>(err.code), &vCode) != napi_ok) {
        return nullptr;
    }
    if (!setProp(env, obj, "byteOffset", vOffset) ||
        !setProp(env, obj, "line", vLine) ||
        !setProp(env, obj, "column", vCol) ||
        !setProp(env, obj, "code", vCode)) {
        return nullptr;
    }
    return obj;
}

napi_value createValidationErrorObject(napi_env env, const OgmrValidationError& err) {
    napi_value obj = nullptr;
    if (napi_create_object(env, &obj) != napi_ok) return nullptr;

    napi_value vCode = nullptr, vInst = nullptr, vNode = nullptr, vExit = nullptr;
    napi_value vMeasure = nullptr, vToMeasure = nullptr, vConcept = nullptr, vVal = nullptr;
    if (napi_create_uint32(env, static_cast<uint32_t>(err.code), &vCode) != napi_ok ||
        napi_create_uint32(env, err.instanceId, &vInst) != napi_ok ||
        napi_create_uint32(env, err.nodeId, &vNode) != napi_ok ||
        napi_create_uint32(env, static_cast<uint32_t>(err.exitKind), &vExit) != napi_ok ||
        napi_create_uint32(env, err.measureId, &vMeasure) != napi_ok ||
        napi_create_uint32(env, err.toMeasureId, &vToMeasure) != napi_ok ||
        napi_create_uint32(env, err.conceptId, &vConcept) != napi_ok ||
        napi_create_double(env, err.value, &vVal) != napi_ok) {
        return nullptr;
    }
    if (!setProp(env, obj, "code", vCode) ||
        !setProp(env, obj, "instanceId", vInst) ||
        !setProp(env, obj, "nodeId", vNode) ||
        !setProp(env, obj, "exitKind", vExit) ||
        !setProp(env, obj, "measureId", vMeasure) ||
        !setProp(env, obj, "toMeasureId", vToMeasure) ||
        !setProp(env, obj, "conceptId", vConcept) ||
        !setProp(env, obj, "value", vVal)) {
        return nullptr;
    }
    return obj;
}

napi_value throwOgmrError(napi_env env, OgmrStatus status, const char* op,
                          const OgmrJsonError* jsonErr = nullptr,
                          const OgmrValidationError* valErr = nullptr) {
    std::string msg = std::string(op) + " failed (" + statusName(status) + ")";
    const uint32_t valCode = valErr ? static_cast<uint32_t>(valErr->code) : 0u;
    const bool hasValErr = valCode != 0u;
    if (hasValErr) {
        msg += ": ";
        msg += validationErrorName(valCode);
    }

    void* rawInst = nullptr;
    if (napi_get_instance_data(env, &rawInst) == napi_ok && rawInst != nullptr) {
        auto* inst = static_cast<AddonInstanceData*>(rawInst);
        if (inst->errorFactory != nullptr) {
            napi_value factoryFn = nullptr;
            if (napi_get_reference_value(env, inst->errorFactory, &factoryFn) == napi_ok &&
                factoryFn != nullptr) {
                napi_value argv[4]{};
                napi_value undef = makeUndefined(env);
                if (napi_create_uint32(env, static_cast<uint32_t>(status), &argv[0]) == napi_ok &&
                    napi_create_string_utf8(env, msg.data(), msg.size(), &argv[1]) == napi_ok) {
                    if (jsonErr && jsonErr->code != OGMR_JSON_ERROR_NONE) {
                        argv[2] = createJsonErrorObject(env, *jsonErr);
                    } else {
                        argv[2] = undef;
                    }
                    if (hasValErr) {
                        argv[3] = createValidationErrorObject(env, *valErr);
                    } else {
                        argv[3] = undef;
                    }
                    if (argv[2] != nullptr && argv[3] != nullptr) {
                        napi_value errObj = nullptr;
                        if (napi_call_function(env, undef, factoryFn, 4, argv, &errObj) == napi_ok &&
                            errObj != nullptr) {
                            napi_throw(env, errObj);
                            return nullptr;
                        }
                    }
                }
            }
        }
    }

    // Fallback when invoked without JS error factory registration.
    napi_value vCode = nullptr, vMsg = nullptr, errObj = nullptr;
    if (napi_create_string_utf8(env, statusName(status), NAPI_AUTO_LENGTH, &vCode) == napi_ok &&
        napi_create_string_utf8(env, msg.data(), msg.size(), &vMsg) == napi_ok &&
        napi_create_error(env, vCode, vMsg, &errObj) == napi_ok) {
        napi_value vStatus = nullptr;
        if (napi_create_uint32(env, static_cast<uint32_t>(status), &vStatus) == napi_ok) {
            setProp(env, errObj, "status", vStatus);
        }
        if (jsonErr && jsonErr->code != OGMR_JSON_ERROR_NONE) {
            if (napi_value je = createJsonErrorObject(env, *jsonErr)) {
                setProp(env, errObj, "jsonError", je);
            }
        }
        if (hasValErr) {
            if (napi_value ve = createValidationErrorObject(env, *valErr)) {
                setProp(env, errObj, "validationError", ve);
            }
        }
        napi_throw(env, errObj);
        return nullptr;
    }

    napi_throw_error(env, statusName(status), msg.c_str());
    return nullptr;
}

template <typename Handle, OgmrStatus (OGMR_CALL* GetLastErrFn)(Handle, OgmrValidationError*)>
napi_value throwBuilderError(napi_env env, Handle builder, OgmrStatus status, const char* op,
                             const OgmrJsonError* jsonErr = nullptr,
                             bool queryOnInvalidArg = false) {
    bool shouldQueryValidationError = false;
    if (jsonErr != nullptr) {
        shouldQueryValidationError =
            status == OGMR_STATUS_NOT_FOUND ||
            jsonErr->code == OGMR_JSON_ERROR_VALIDATION_FAILED ||
            jsonErr->code == OGMR_JSON_ERROR_MISSING_FIELD ||
            jsonErr->code == OGMR_JSON_ERROR_UNRESOLVED_REF;
    } else {
        shouldQueryValidationError =
            status == OGMR_STATUS_VALIDATION_FAILED ||
            status == OGMR_STATUS_NOT_FOUND ||
            (queryOnInvalidArg && status == OGMR_STATUS_INVALID_ARGUMENT);
    }
    if (shouldQueryValidationError && builder != nullptr) {
        OgmrValidationError valErr{};
        if (GetLastErrFn(builder, &valErr) == OGMR_STATUS_OK &&
            valErr.code != OGMR_VALIDATION_ERROR_NONE) {
            return throwOgmrError(env, status, op, jsonErr, &valErr);
        }
    }
    return throwOgmrError(env, status, op, jsonErr, nullptr);
}

template <typename Fn>
napi_value runNapi(napi_env env, Fn&& fn) noexcept {
    try {
        return fn();
    } catch (const std::bad_alloc&) {
        napi_throw_error(env, "OGMR_OUT_OF_MEMORY", "Out of memory");
        return nullptr;
    } catch (const std::exception& e) {
        napi_throw_error(env, nullptr, e.what());
        return nullptr;
    } catch (...) {
        napi_throw_error(env, nullptr, "Unexpected native error");
        return nullptr;
    }
}

/* ========================================================================= */
/* 2. Type-Tagged Handle Boxes & Callback Lifetime Management                */
/* ========================================================================= */

enum class BoxKind : uint32_t {
    Context = 1,
    LexiconBuilder,
    Lexicon,
    GraphBuilder,
    Graph,
    AdapterBuilder,
    Adapter,
    Execution,
};

struct BoxHeader {
    BoxKind kind;
};

template <BoxKind K, typename Handle, void (OGMR_CALL* AddRefFn)(Handle), void (OGMR_CALL* ReleaseFn)(Handle)>
struct SharedHandleBox {
    BoxHeader header{K};
    Handle ptr = nullptr;
    uint32_t ownedRefs = 0;

    explicit SharedHandleBox(Handle h) noexcept : ptr(h), ownedRefs(h ? 1u : 0u) {}

    void addRef() noexcept {
        if (ptr && ownedRefs > 0u) {
            AddRefFn(ptr);
            ++ownedRefs;
        }
    }

    void releaseOne() noexcept {
        if (ptr && ownedRefs > 0u) {
            --ownedRefs;
            Handle p = ptr;
            if (ownedRefs == 0u) {
                ptr = nullptr;
            }
            ReleaseFn(p);
        }
    }

    void finalize() noexcept {
        if (ptr) {
            Handle p = ptr;
            uint32_t n = ownedRefs;
            ptr = nullptr;
            ownedRefs = 0u;
            while (n-- > 0u) {
                ReleaseFn(p);
            }
        }
    }
};

template <BoxKind K, typename Handle, void (OGMR_CALL* ReleaseFn)(Handle)>
struct OwnedHandleBox {
    BoxHeader header{K};
    Handle ptr = nullptr;

    explicit OwnedHandleBox(Handle h) noexcept : ptr(h) {}

    void release() noexcept {
        if (ptr) {
            Handle p = ptr;
            ptr = nullptr;
            ReleaseFn(p);
        }
    }
};

using ContextBox        = SharedHandleBox<BoxKind::Context, OgmrContext, ogmrContextAddRef, ogmrContextRelease>;
using LexiconBox        = SharedHandleBox<BoxKind::Lexicon, OgmrLexicon, ogmrLexiconAddRef, ogmrLexiconRelease>;
using GraphBox          = SharedHandleBox<BoxKind::Graph, OgmrGraph, ogmrGraphAddRef, ogmrGraphRelease>;
using LexiconBuilderBox = OwnedHandleBox<BoxKind::LexiconBuilder, OgmrLexiconBuilder, ogmrLexiconBuilderRelease>;
using GraphBuilderBox   = OwnedHandleBox<BoxKind::GraphBuilder, OgmrGraphBuilder, ogmrGraphBuilderRelease>;

template <typename Handle, void (OGMR_CALL* ReleaseFn)(Handle)>
class ScopedOgmrHandle {
public:
    ScopedOgmrHandle() noexcept = default;
    explicit ScopedOgmrHandle(Handle h) noexcept : handle_(h) {}
    ~ScopedOgmrHandle() noexcept { reset(); }

    ScopedOgmrHandle(const ScopedOgmrHandle&) = delete;
    ScopedOgmrHandle& operator=(const ScopedOgmrHandle&) = delete;

    Handle get() const noexcept { return handle_; }
    Handle* put() noexcept {
        reset();
        return &handle_;
    }

    Handle release() noexcept {
        Handle h = handle_;
        handle_ = nullptr;
        return h;
    }

    void reset(Handle h = nullptr) noexcept {
        if (handle_) {
            ReleaseFn(handle_);
        }
        handle_ = h;
    }

private:
    Handle handle_ = nullptr;
};

template <typename Handle, void (OGMR_CALL* AddRefFn)(Handle), void (OGMR_CALL* ReleaseFn)(Handle)>
class ScopedHandleRetain {
public:
    explicit ScopedHandleRetain(Handle h) noexcept : handle_(h) {
        if (handle_) AddRefFn(handle_);
    }
    ~ScopedHandleRetain() noexcept {
        if (handle_) ReleaseFn(handle_);
    }

    ScopedHandleRetain(const ScopedHandleRetain&) = delete;
    ScopedHandleRetain& operator=(const ScopedHandleRetain&) = delete;

    Handle get() const noexcept { return handle_; }

private:
    Handle handle_ = nullptr;
};

template <typename Handle, void (OGMR_CALL* ReleaseFn)(Handle)>
struct ScopedHandleVector {
    std::vector<Handle> handles;

    ScopedHandleVector() = default;
    ~ScopedHandleVector() noexcept {
        for (Handle h : handles) {
            if (h) ReleaseFn(h);
        }
    }

    ScopedHandleVector(const ScopedHandleVector&) = delete;
    ScopedHandleVector& operator=(const ScopedHandleVector&) = delete;
};

struct JsHandlerKey {
    OgmrMeasureId measureId = 0u;
    OgmrConceptId conceptId = 0u;
    uint32_t locusTag = 0u;

    bool operator==(const JsHandlerKey&) const noexcept = default;
};

struct JsHandlerKeyHash {
    size_t operator()(const JsHandlerKey& k) const noexcept {
        uint64_t h = static_cast<uint64_t>(k.measureId) * 0x9E3779B97F4A7C15ull;
        h ^= static_cast<uint64_t>(k.conceptId) * 0xBF58476D1CE4E5B9ull + (h << 6) + (h >> 2);
        h ^= static_cast<uint64_t>(k.locusTag) * 0x94D049BB133111EBull + (h << 6) + (h >> 2);
        return static_cast<size_t>(h);
    }
};

struct JsInHandlerRefs {
    napi_ref openRef = nullptr;
    napi_ref stepRef = nullptr;
    napi_ref closeRef = nullptr;

    void deleteAll(napi_env env) noexcept {
        auto del = [env](napi_ref& r) noexcept {
            if (r) {
                napi_delete_reference(env, r);
                r = nullptr;
            }
        };
        del(openRef);
        del(stepRef);
        del(closeRef);
    }
};

struct JsOutHandlerRefs {
    napi_ref openRef = nullptr;
    napi_ref pulseRef = nullptr;
    napi_ref streamRef = nullptr;
    napi_ref closeRef = nullptr;

    void deleteAll(napi_env env) noexcept {
        auto del = [env](napi_ref& r) noexcept {
            if (r) {
                napi_delete_reference(env, r);
                r = nullptr;
            }
        };
        del(openRef);
        del(pulseRef);
        del(streamRef);
        del(closeRef);
    }
};

struct JsAdapterCallbacks {
    uint32_t refCount = 1u;
    // Weak napi_ref handles (initial_refcount = 0): JS AdapterBuilder/Adapter/Execution
    // retain the JS callback functions inside V8's traceable heap to avoid uncollectable cycles.
    // Once built, the maps below are immutable so ExecutionBox pinned handler pointers remain valid.
    JsInHandlerRefs globalIn{};
    JsOutHandlerRefs globalOut{};
    napi_ref mergeRef = nullptr;
    napi_ref diagRef = nullptr;
    napi_ref cancelResidualRef = nullptr;
    napi_ref classifyLocusRef = nullptr;
    uint32_t strictFlags = OGMR_ADAPTER_STRICT_NONE;
    std::unordered_map<JsHandlerKey, JsInHandlerRefs, JsHandlerKeyHash> inHandlers;
    std::unordered_map<JsHandlerKey, JsOutHandlerRefs, JsHandlerKeyHash> outHandlers;
    std::unordered_map<uint32_t, napi_ref> mergeLociForLocus;

    const JsInHandlerRefs* resolveSpecIn(uint32_t tag, OgmrMeasureId m) const noexcept {
        if (tag != 0u) {
            auto it = inHandlers.find(JsHandlerKey{m, 0u, tag});
            if (it != inHandlers.end()) return &it->second;
        }
        auto it = inHandlers.find(JsHandlerKey{m, 0u, 0u});
        return (it != inHandlers.end()) ? &it->second : nullptr;
    }

    const JsOutHandlerRefs* resolveSpecOutConcept(
        uint32_t tag, OgmrMeasureId m, OgmrConceptId c) const noexcept {
        const bool allowWildcard = !(strictFlags & OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT);
        auto atTag = [&](uint32_t t) noexcept -> const JsOutHandlerRefs* {
            auto it = outHandlers.find(JsHandlerKey{m, c, t});
            if (it != outHandlers.end()) return &it->second;
            if (allowWildcard) {
                auto wit = outHandlers.find(JsHandlerKey{0u, c, t});
                if (wit != outHandlers.end()) return &wit->second;
            }
            return nullptr;
        };
        if (tag != 0u) {
            if (const auto* h = atTag(tag)) return h;
        }
        return atTag(0u);
    }

    const JsOutHandlerRefs* resolveSpecOutNone(uint32_t tag, OgmrMeasureId m) const noexcept {
        if (tag != 0u) {
            auto it = outHandlers.find(JsHandlerKey{m, 0u, tag});
            if (it != outHandlers.end()) return &it->second;
        }
        {
            auto it = outHandlers.find(JsHandlerKey{m, 0u, 0u});
            if (it != outHandlers.end()) return &it->second;
        }
        if (strictFlags & OGMR_ADAPTER_STRICT_OUT_NONE) return nullptr;
        {
            auto it = outHandlers.find(JsHandlerKey{0u, 0u, 0u});
            if (it != outHandlers.end()) return &it->second;
        }
        return nullptr;
    }

    napi_ref findMergeForLocus(uint32_t tag) const noexcept {
        auto it = mergeLociForLocus.find(tag);
        return (it != mergeLociForLocus.end()) ? it->second : nullptr;
    }

    void addRef() noexcept { ++refCount; }

    void release(napi_env env) noexcept {
        if (refCount == 0u) return;
        --refCount;
        if (refCount == 0u) {
            auto delRef = [env](napi_ref& r) noexcept {
                if (r) {
                    napi_delete_reference(env, r);
                    r = nullptr;
                }
            };
            globalIn.deleteAll(env);
            globalOut.deleteAll(env);
            delRef(mergeRef);
            delRef(diagRef);
            delRef(cancelResidualRef);
            delRef(classifyLocusRef);
            for (auto& kv : inHandlers) {
                kv.second.deleteAll(env);
            }
            inHandlers.clear();
            for (auto& kv : outHandlers) {
                kv.second.deleteAll(env);
            }
            outHandlers.clear();
            for (auto& kv : mergeLociForLocus) {
                delRef(kv.second);
            }
            mergeLociForLocus.clear();
            delete this;
        }
    }
};

struct ScopedCallbacksPtr {
    napi_env env = nullptr;
    JsAdapterCallbacks* ptr = nullptr;

    ScopedCallbacksPtr(napi_env e, JsAdapterCallbacks* p = nullptr) noexcept : env(e), ptr(p) {}
    ~ScopedCallbacksPtr() noexcept { reset(); }

    ScopedCallbacksPtr(const ScopedCallbacksPtr&) = delete;
    ScopedCallbacksPtr& operator=(const ScopedCallbacksPtr&) = delete;

    JsAdapterCallbacks* get() const noexcept { return ptr; }
    JsAdapterCallbacks* operator->() const noexcept { return ptr; }

    JsAdapterCallbacks* release() noexcept {
        JsAdapterCallbacks* p = ptr;
        ptr = nullptr;
        return p;
    }

    void reset(JsAdapterCallbacks* p = nullptr) noexcept {
        if (ptr) {
            ptr->release(env);
        }
        ptr = p;
    }
};

struct AdapterBuilderBox {
    BoxHeader header{BoxKind::AdapterBuilder};
    OgmrAdapterBuilder ptr = nullptr;
    JsInHandlerRefs globalIn{};
    JsOutHandlerRefs globalOut{};
    napi_ref mergeRef = nullptr;
    napi_ref diagRef = nullptr;
    napi_ref cancelResidualRef = nullptr;
    napi_ref classifyLocusRef = nullptr;
    uint32_t strictFlags = OGMR_ADAPTER_STRICT_NONE;
    std::unordered_map<JsHandlerKey, JsInHandlerRefs, JsHandlerKeyHash> inHandlers;
    std::unordered_map<JsHandlerKey, JsOutHandlerRefs, JsHandlerKeyHash> outHandlers;
    std::unordered_map<uint32_t, napi_ref> mergeLociForLocus;

    explicit AdapterBuilderBox(OgmrAdapterBuilder h) : ptr(h) {}

    void clearRefs(napi_env env) noexcept {
        auto delRef = [env](napi_ref& r) noexcept {
            if (r) {
                napi_delete_reference(env, r);
                r = nullptr;
            }
        };
        globalIn.deleteAll(env);
        globalOut.deleteAll(env);
        delRef(mergeRef);
        delRef(diagRef);
        delRef(cancelResidualRef);
        delRef(classifyLocusRef);
        strictFlags = OGMR_ADAPTER_STRICT_NONE;
        for (auto& kv : inHandlers) {
            kv.second.deleteAll(env);
        }
        inHandlers.clear();
        for (auto& kv : outHandlers) {
            kv.second.deleteAll(env);
        }
        outHandlers.clear();
        for (auto& kv : mergeLociForLocus) {
            delRef(kv.second);
        }
        mergeLociForLocus.clear();
    }

    void release(napi_env env) noexcept {
        if (ptr) {
            OgmrAdapterBuilder p = ptr;
            ptr = nullptr;
            ogmrAdapterBuilderRelease(p);
        }
        clearRefs(env);
    }
};

struct AdapterBox {
    BoxHeader header{BoxKind::Adapter};
    OgmrAdapter ptr = nullptr;
    uint32_t ownedRefs = 0u;
    JsAdapterCallbacks* cbs = nullptr;

    AdapterBox(OgmrAdapter h, JsAdapterCallbacks* callbacks) noexcept
        : ptr(h), ownedRefs(h ? 1u : 0u), cbs(callbacks) {}

    void addRef() noexcept {
        if (ptr && ownedRefs > 0u) {
            ogmrAdapterAddRef(ptr);
            ++ownedRefs;
        }
    }

    void releaseOne(napi_env env) noexcept {
        if (ptr && ownedRefs > 0u) {
            --ownedRefs;
            OgmrAdapter p = ptr;
            if (ownedRefs == 0u) {
                ptr = nullptr;
                if (cbs) {
                    cbs->release(env);
                    cbs = nullptr;
                }
            }
            ogmrAdapterRelease(p);
        }
    }

    void finalize(napi_env env) noexcept {
        if (ptr) {
            OgmrAdapter p = ptr;
            uint32_t n = ownedRefs;
            ptr = nullptr;
            ownedRefs = 0u;
            while (n-- > 0u) {
                ogmrAdapterRelease(p);
            }
        }
        if (cbs) {
            cbs->release(env);
            cbs = nullptr;
        }
    }
};

struct ExecutionBox {
    BoxHeader header{BoxKind::Execution};
    OgmrExecution ptr = nullptr;
    JsAdapterCallbacks* cbs = nullptr;
    uint32_t activeCallDepth = 0u;
    std::unordered_map<uint64_t, const JsInHandlerRefs*> pinnedInHandlers;
    std::unordered_map<uint64_t, const JsOutHandlerRefs*> pinnedOutHandlers;

    ExecutionBox(OgmrExecution h, JsAdapterCallbacks* callbacks)
        : ptr(h), cbs(callbacks) {
        if (cbs) cbs->addRef();
    }

    bool release(napi_env env) noexcept {
        if (!ptr) return true;
        if (activeCallDepth > 0u) {
            // Reentrant release inside active callback: delegate defensive no-op to Core, keep box intact.
            ogmrExecutionRelease(ptr);
            return false;
        }
        OgmrExecution p = ptr;
        ptr = nullptr;
        ogmrExecutionRelease(p);
        pinnedInHandlers.clear();
        pinnedOutHandlers.clear();
        if (cbs) {
            cbs->release(env);
            cbs = nullptr;
        }
        return true;
    }

    void finalize(napi_env env) noexcept {
        if (ptr) {
            OgmrExecution p = ptr;
            ptr = nullptr;
            ogmrExecutionRelease(p);
        }
        pinnedInHandlers.clear();
        pinnedOutHandlers.clear();
        if (cbs) {
            cbs->release(env);
            cbs = nullptr;
        }
    }
};

template <typename BoxT>
void finalizeSharedBox(napi_env env, void* data, void* /*hint*/) {
    auto* box = static_cast<BoxT*>(data);
    if (!box) return;
    unregisterLiveBox(env, box);
    box->finalize();
    delete box;
}

template <typename BoxT>
void finalizeOwnedBox(napi_env env, void* data, void* /*hint*/) {
    auto* box = static_cast<BoxT*>(data);
    if (!box) return;
    unregisterLiveBox(env, box);
    box->release();
    delete box;
}

void finalizeAdapterBuilderBox(napi_env env, void* data, void* /*hint*/) {
    auto* box = static_cast<AdapterBuilderBox*>(data);
    if (!box) return;
    unregisterLiveBox(env, box);
    box->release(env);
    delete box;
}

void finalizeAdapterBox(napi_env env, void* data, void* /*hint*/) {
    auto* box = static_cast<AdapterBox*>(data);
    if (!box) return;
    unregisterLiveBox(env, box);
    box->finalize(env);
    delete box;
}

void finalizeExecutionBox(napi_env env, void* data, void* /*hint*/) {
    auto* box = static_cast<ExecutionBox*>(data);
    if (!box) return;
    unregisterLiveBox(env, box);
    box->finalize(env);
    delete box;
}

template <typename BoxT>
napi_value createTrackedExternal(napi_env env, std::unique_ptr<BoxT>& box, napi_finalize finalizer) {
    AddonInstanceData* inst = getInstanceData(env);
    if (!inst) {
        napi_throw_error(env, nullptr, "OGMR addon instance data unavailable");
        return nullptr;
    }
    // Insert BEFORE napi_create_external so no allocation can throw after V8 registers
    // the finalizer on box.get() (preventing double-delete on std::bad_alloc).
    void* rawBox = box.get();
    inst->liveBoxes.insert(rawBox);
    napi_value ext = nullptr;
    if (napi_create_external(env, rawBox, finalizer, nullptr, &ext) != napi_ok) {
        inst->liveBoxes.erase(rawBox);
        return nullptr;
    }
    return ext;
}

template <typename BoxT, typename Handle, void (OGMR_CALL* ReleaseFn)(Handle)>
napi_value wrapSharedBox(napi_env env, ScopedOgmrHandle<Handle, ReleaseFn>& handle) {
    auto box = std::make_unique<BoxT>(nullptr);
    napi_value ext = createTrackedExternal(env, box, &finalizeSharedBox<BoxT>);
    if (!ext) {
        return nullptr;
    }
    box->ptr = handle.release();
    box->ownedRefs = box->ptr ? 1u : 0u;
    box.release();
    return ext;
}

template <typename BoxT, typename Handle, void (OGMR_CALL* ReleaseFn)(Handle)>
napi_value wrapOwnedBox(napi_env env, ScopedOgmrHandle<Handle, ReleaseFn>& handle) {
    auto box = std::make_unique<BoxT>(nullptr);
    napi_value ext = createTrackedExternal(env, box, &finalizeOwnedBox<BoxT>);
    if (!ext) {
        return nullptr;
    }
    box->ptr = handle.release();
    box.release();
    return ext;
}

template <typename BoxT, BoxKind ExpectedKind>
bool unwrapBox(napi_env env, napi_value val, BoxT*& out, const char* typeName) {
    napi_valuetype vt = napi_undefined;
    if (!val || napi_typeof(env, val, &vt) != napi_ok || vt != napi_external) {
        std::string msg = std::string("Expected native ") + typeName + " handle";
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    void* raw = nullptr;
    if (napi_get_value_external(env, val, &raw) != napi_ok || !raw) {
        napi_throw_type_error(env, nullptr, "Invalid OGMR native handle");
        return false;
    }
    AddonInstanceData* inst = getInstanceData(env);
    if (!inst || !inst->liveBoxes.contains(raw)) {
        napi_throw_type_error(env, nullptr, "Invalid OGMR native handle");
        return false;
    }
    if (static_cast<BoxHeader*>(raw)->kind != ExpectedKind) {
        std::string msg = std::string("Mismatched native handle type; expected ") + typeName;
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    out = static_cast<BoxT*>(raw);
    return true;
}

/* ========================================================================= */
/* 3. JS <-> C++ Value Conversion Helpers                                    */
/* ========================================================================= */

bool isNullOrUndefined(napi_env env, napi_value val) {
    if (!val) return true;
    napi_valuetype vt = napi_undefined;
    if (napi_typeof(env, val, &vt) != napi_ok) return true;
    return vt == napi_undefined || vt == napi_null;
}

bool getUtf8(napi_env env, napi_value val, std::string& out, const char* fieldName) {
    napi_valuetype vt = napi_undefined;
    if (!val || napi_typeof(env, val, &vt) != napi_ok || vt != napi_string) {
        std::string msg = std::string(fieldName) + " must be a string";
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    size_t len = 0u;
    if (napi_get_value_string_utf8(env, val, nullptr, 0u, &len) != napi_ok) {
        napi_throw_type_error(env, nullptr, "Failed to read string length");
        return false;
    }
    out.assign(len, '\0');
    if (len > 0u) {
        size_t copied = 0u;
        if (napi_get_value_string_utf8(env, val, out.data(), len + 1u, &copied) != napi_ok) {
            napi_throw_type_error(env, nullptr, "Failed to read UTF-8 string");
            return false;
        }
        out.resize(copied);
    }
    return true;
}

inline OgmrStringView toStringView(const std::string& s) noexcept {
    return OgmrStringView{s.empty() ? nullptr : s.data(), s.size()};
}

bool getDouble(napi_env env, napi_value val, double& out, const char* fieldName) {
    napi_valuetype vt = napi_undefined;
    if (!val || napi_typeof(env, val, &vt) != napi_ok || vt != napi_number) {
        std::string msg = std::string(fieldName) + " must be a number";
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    if (napi_get_value_double(env, val, &out) != napi_ok) {
        napi_throw_type_error(env, nullptr, "Failed to read number");
        return false;
    }
    return true;
}

bool getU32(napi_env env, napi_value val, uint32_t& out, const char* fieldName) {
    double d = 0.0;
    if (!getDouble(env, val, d, fieldName)) return false;
    if (!std::isfinite(d) || d < 0.0 || d > static_cast<double>(UINT32_MAX) || std::trunc(d) != d) {
        std::string msg = std::string(fieldName) + " must be a non-negative 32-bit unsigned integer";
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    out = static_cast<uint32_t>(d);
    return true;
}

bool getU64(napi_env env, napi_value val, uint64_t& out, const char* fieldName) {
    napi_valuetype vt = napi_undefined;
    if (!val || napi_typeof(env, val, &vt) != napi_ok) {
        std::string msg = std::string(fieldName) + " must be a bigint or non-negative safe integer";
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    if (vt == napi_bigint) {
        bool lossless = false;
        if (napi_get_value_bigint_uint64(env, val, &out, &lossless) != napi_ok || !lossless) {
            std::string msg = std::string(fieldName) + " must fit in uint64";
            napi_throw_type_error(env, nullptr, msg.c_str());
            return false;
        }
        return true;
    }
    if (vt == napi_number) {
        double d = 0.0;
        if (napi_get_value_double(env, val, &d) != napi_ok ||
            !std::isfinite(d) || d < 0.0 || d > kMaxSafeInt || std::trunc(d) != d) {
            std::string msg = std::string(fieldName) + " must be a non-negative safe integer or uint64 bigint";
            napi_throw_type_error(env, nullptr, msg.c_str());
            return false;
        }
        out = static_cast<uint64_t>(d);
        return true;
    }
    std::string msg = std::string(fieldName) + " must be a bigint or non-negative safe integer";
    napi_throw_type_error(env, nullptr, msg.c_str());
    return false;
}

bool getBytesView(napi_env env, napi_value val, OgmrBytesView& out, const char* fieldName) {
    bool isTa = false;
    if (!val || napi_is_typedarray(env, val, &isTa) != napi_ok || !isTa) {
        std::string msg = std::string(fieldName) + " must be a Uint8Array";
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    napi_typedarray_type taType = napi_int8_array;
    size_t len = 0u;
    void* data = nullptr;
    if (napi_get_typedarray_info(env, val, &taType, &len, &data, nullptr, nullptr) != napi_ok ||
        taType != napi_uint8_array) {
        std::string msg = std::string(fieldName) + " must be a Uint8Array";
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    out.data = (len > 0u) ? data : nullptr;
    out.size = len;
    return true;
}

bool getDoubleList(napi_env env, napi_value val, std::vector<double>& out, const char* fieldName) {
    bool isTa = false;
    if (napi_is_typedarray(env, val, &isTa) == napi_ok && isTa) {
        napi_typedarray_type taType = napi_int8_array;
        size_t len = 0u;
        void* data = nullptr;
        if (napi_get_typedarray_info(env, val, &taType, &len, &data, nullptr, nullptr) != napi_ok ||
            taType != napi_float64_array) {
            std::string msg = std::string(fieldName) + " must be a number[] or Float64Array";
            napi_throw_type_error(env, nullptr, msg.c_str());
            return false;
        }
        const auto* ptr = static_cast<const double*>(data);
        out.assign(ptr, ptr + len);
        return true;
    }
    bool isArr = false;
    if (napi_is_array(env, val, &isArr) != napi_ok || !isArr) {
        std::string msg = std::string(fieldName) + " must be a number[] or Float64Array";
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    uint32_t len = 0u;
    if (napi_get_array_length(env, val, &len) != napi_ok) return false;
    out.resize(len);
    for (uint32_t i = 0u; i < len; ++i) {
        napi_value elem = nullptr;
        if (napi_get_element(env, val, i, &elem) != napi_ok) return false;
        if (!getDouble(env, elem, out[i], fieldName)) return false;
    }
    return true;
}

bool getNamedPropOpt(napi_env env, napi_value obj, const char* name, napi_value& out, bool& present) {
    present = false;
    out = nullptr;
    bool has = false;
    if (napi_has_named_property(env, obj, name, &has) != napi_ok) return false;
    if (!has) return true;
    if (napi_get_named_property(env, obj, name, &out) != napi_ok) return false;
    napi_valuetype vt = napi_undefined;
    if (napi_typeof(env, out, &vt) != napi_ok) return false;
    if (vt == napi_undefined) {
        out = nullptr;
        return true;
    }
    present = true;
    return true;
}

napi_value createStringFromView(napi_env env, OgmrStringView v) {
    napi_value s = nullptr;
    if (napi_create_string_utf8(env, v.data ? v.data : "", v.length, &s) != napi_ok) {
        return nullptr;
    }
    return s;
}

napi_value createUint8ArrayCopy(napi_env env, OgmrBytesView view) {
    void* dst = nullptr;
    napi_value ab = nullptr;
    if (napi_create_arraybuffer(env, view.size, &dst, &ab) != napi_ok) return nullptr;
    if (view.size > 0u && view.data != nullptr && dst != nullptr) {
        std::memcpy(dst, view.data, view.size);
    }
    napi_value ta = nullptr;
    if (napi_create_typedarray(env, napi_uint8_array, view.size, ab, 0u, &ta) != napi_ok) {
        return nullptr;
    }
    return ta;
}

napi_value createDoubleArray(napi_env env, uint32_t count, const double* data) {
    napi_value arr = nullptr;
    if (napi_create_array_with_length(env, count, &arr) != napi_ok) return nullptr;
    for (uint32_t i = 0u; i < count; ++i) {
        napi_value v = nullptr;
        if (napi_create_double(env, data[i], &v) != napi_ok ||
            napi_set_element(env, arr, i, v) != napi_ok) {
            return nullptr;
        }
    }
    return arr;
}

napi_value createMeasureInfoObject(napi_env env, const OgmrMeasureInfo& info) {
    napi_value obj = nullptr, vId = nullptr, vName = nullptr;
    if (napi_create_object(env, &obj) != napi_ok ||
        napi_create_uint32(env, info.id, &vId) != napi_ok ||
        (vName = createStringFromView(env, info.name)) == nullptr ||
        !setProp(env, obj, "id", vId) ||
        !setProp(env, obj, "name", vName)) {
        return nullptr;
    }
    return obj;
}

napi_value createConceptInfoObject(napi_env env, const OgmrConceptInfo& info) {
    napi_value obj = nullptr, vId = nullptr, vName = nullptr, vAllowed = nullptr, vParams = nullptr;
    if (napi_create_object(env, &obj) != napi_ok ||
        napi_create_uint32(env, info.id, &vId) != napi_ok ||
        (vName = createStringFromView(env, info.name)) == nullptr ||
        napi_create_array_with_length(env, info.allowedMeasureCount, &vAllowed) != napi_ok ||
        napi_create_array_with_length(env, info.paramCount, &vParams) != napi_ok) {
        return nullptr;
    }
    for (uint32_t i = 0u; i < info.allowedMeasureCount; ++i) {
        napi_value mid = nullptr;
        if (napi_create_uint32(env, info.allowedMeasures[i], &mid) != napi_ok ||
            napi_set_element(env, vAllowed, i, mid) != napi_ok) {
            return nullptr;
        }
    }
    for (uint32_t i = 0u; i < info.paramCount; ++i) {
        napi_value pObj = nullptr, pName = nullptr, pMin = nullptr, pMax = nullptr;
        if (napi_create_object(env, &pObj) != napi_ok ||
            (pName = createStringFromView(env, info.params[i].name)) == nullptr ||
            napi_create_double(env, info.params[i].range.min, &pMin) != napi_ok ||
            napi_create_double(env, info.params[i].range.max, &pMax) != napi_ok ||
            !setProp(env, pObj, "name", pName) ||
            !setProp(env, pObj, "min", pMin) ||
            !setProp(env, pObj, "max", pMax) ||
            napi_set_element(env, vParams, i, pObj) != napi_ok) {
            return nullptr;
        }
    }
    if (!setProp(env, obj, "id", vId) ||
        !setProp(env, obj, "name", vName) ||
        !setProp(env, obj, "allowedMeasures", vAllowed) ||
        !setProp(env, obj, "params", vParams)) {
        return nullptr;
    }
    return obj;
}

napi_value createConversionInfoObject(napi_env env, const OgmrConversionInfo& info) {
    napi_value obj = nullptr, vFrom = nullptr, vTo = nullptr, vRate = nullptr, vLoss = nullptr;
    if (napi_create_object(env, &obj) != napi_ok ||
        napi_create_uint32(env, info.fromMeasureId, &vFrom) != napi_ok ||
        napi_create_uint32(env, info.toMeasureId, &vTo) != napi_ok ||
        napi_create_double(env, info.rate, &vRate) != napi_ok ||
        napi_create_double(env, info.loss, &vLoss) != napi_ok ||
        !setProp(env, obj, "fromMeasureId", vFrom) ||
        !setProp(env, obj, "toMeasureId", vTo) ||
        !setProp(env, obj, "rate", vRate) ||
        !setProp(env, obj, "loss", vLoss)) {
        return nullptr;
    }
    return obj;
}

napi_value createConversionRouteObject(napi_env env, const OgmrConversionRoute& route) {
    napi_value obj = nullptr, vReach = nullptr, vHops = nullptr, vRate = nullptr, vRet = nullptr;
    if (napi_create_object(env, &obj) != napi_ok ||
        napi_get_boolean(env, route.reachable != OGMR_FALSE, &vReach) != napi_ok ||
        napi_create_uint32(env, route.hops, &vHops) != napi_ok ||
        napi_create_double(env, route.rate, &vRate) != napi_ok ||
        napi_create_double(env, route.retention, &vRet) != napi_ok ||
        !setProp(env, obj, "reachable", vReach) ||
        !setProp(env, obj, "hops", vHops) ||
        !setProp(env, obj, "rate", vRate) ||
        !setProp(env, obj, "retention", vRet)) {
        return nullptr;
    }
    return obj;
}

napi_value createNodeInfoObject(napi_env env, const OgmrNodeInfo& info) {
    napi_value obj = nullptr, vId = nullptr, vInst = nullptr, vSrcNode = nullptr;
    napi_value vM = nullptr, vC = nullptr, vTh = nullptr, vLeak = nullptr, vParams = nullptr;
    if (napi_create_object(env, &obj) != napi_ok ||
        napi_create_uint32(env, info.id, &vId) != napi_ok ||
        napi_create_uint32(env, info.instanceId, &vInst) != napi_ok ||
        napi_create_uint32(env, info.sourceNodeId, &vSrcNode) != napi_ok ||
        napi_create_uint32(env, info.measureId, &vM) != napi_ok ||
        napi_create_uint32(env, info.conceptId, &vC) != napi_ok ||
        napi_create_double(env, info.threshold, &vTh) != napi_ok ||
        napi_create_double(env, info.leak, &vLeak) != napi_ok ||
        (vParams = createDoubleArray(env, info.paramCount, info.params)) == nullptr) {
        return nullptr;
    }
    const napi_property_descriptor props[8]{
        {"id", nullptr, nullptr, nullptr, nullptr, vId, napi_default_jsproperty, nullptr},
        {"instanceId", nullptr, nullptr, nullptr, nullptr, vInst, napi_default_jsproperty, nullptr},
        {"sourceNodeId", nullptr, nullptr, nullptr, nullptr, vSrcNode, napi_default_jsproperty, nullptr},
        {"measureId", nullptr, nullptr, nullptr, nullptr, vM, napi_default_jsproperty, nullptr},
        {"conceptId", nullptr, nullptr, nullptr, nullptr, vC, napi_default_jsproperty, nullptr},
        {"threshold", nullptr, nullptr, nullptr, nullptr, vTh, napi_default_jsproperty, nullptr},
        {"leak", nullptr, nullptr, nullptr, nullptr, vLeak, napi_default_jsproperty, nullptr},
        {"params", nullptr, nullptr, nullptr, nullptr, vParams, napi_default_jsproperty, nullptr},
    };
    if (napi_define_properties(env, obj, 8u, props) != napi_ok) {
        return nullptr;
    }
    return obj;
}

napi_value createChannelInfoObject(napi_env env, const OgmrChannelInfo& info) {
    napi_value obj = nullptr, vFrom = nullptr, vTo = nullptr, vExit = nullptr;
    napi_value vInst = nullptr, vW = nullptr, vB = nullptr;
    if (napi_create_object(env, &obj) != napi_ok ||
        napi_create_uint32(env, info.fromNodeId, &vFrom) != napi_ok ||
        napi_create_uint32(env, info.toNodeId, &vTo) != napi_ok ||
        napi_create_uint32(env, static_cast<uint32_t>(info.exitKind), &vExit) != napi_ok ||
        napi_create_uint32(env, info.instanceId, &vInst) != napi_ok ||
        napi_create_double(env, info.weight, &vW) != napi_ok ||
        napi_create_double(env, info.bandwidth, &vB) != napi_ok) {
        return nullptr;
    }
    const napi_property_descriptor props[6]{
        {"fromNodeId", nullptr, nullptr, nullptr, nullptr, vFrom, napi_default_jsproperty, nullptr},
        {"toNodeId", nullptr, nullptr, nullptr, nullptr, vTo, napi_default_jsproperty, nullptr},
        {"exitKind", nullptr, nullptr, nullptr, nullptr, vExit, napi_default_jsproperty, nullptr},
        {"instanceId", nullptr, nullptr, nullptr, nullptr, vInst, napi_default_jsproperty, nullptr},
        {"weight", nullptr, nullptr, nullptr, nullptr, vW, napi_default_jsproperty, nullptr},
        {"bandwidth", nullptr, nullptr, nullptr, nullptr, vB, napi_default_jsproperty, nullptr},
    };
    if (napi_define_properties(env, obj, 6u, props) != napi_ok) {
        return nullptr;
    }
    return obj;
}

napi_value createInstanceInfoObject(napi_env env, const OgmrInstanceInfo& info) {
    if (!info.graph) {
        return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "OgmrInstanceInfo.graph is NULL");
    }
    ogmrGraphAddRef(info.graph);
    ScopedOgmrHandle<OgmrGraph, ogmrGraphRelease> childGraph(info.graph);

    napi_value obj = nullptr, vId = nullptr, vFirst = nullptr, vCount = nullptr;
    if (napi_create_object(env, &obj) != napi_ok ||
        napi_create_uint32(env, info.id, &vId) != napi_ok ||
        napi_create_uint32(env, info.firstNodeId, &vFirst) != napi_ok ||
        napi_create_uint32(env, info.nodeCount, &vCount) != napi_ok) {
        return nullptr;
    }
    napi_value vGraph = wrapSharedBox<GraphBox>(env, childGraph);
    if (!vGraph) {
        return nullptr;
    }
    const napi_property_descriptor props[4]{
        {"id", nullptr, nullptr, nullptr, nullptr, vId, napi_default_jsproperty, nullptr},
        {"firstNodeId", nullptr, nullptr, nullptr, nullptr, vFirst, napi_default_jsproperty, nullptr},
        {"nodeCount", nullptr, nullptr, nullptr, nullptr, vCount, napi_default_jsproperty, nullptr},
        {"graph", nullptr, nullptr, nullptr, nullptr, vGraph, napi_default_jsproperty, nullptr},
    };
    if (napi_define_properties(env, obj, 4u, props) != napi_ok) {
        return nullptr;
    }
    return obj;
}

napi_value createGraphEntryInfoObject(napi_env env, const OgmrGraphEntryInfo& info) {
    napi_value obj = nullptr, vM = nullptr, vB = nullptr;
    if (napi_create_object(env, &obj) != napi_ok ||
        napi_create_uint32(env, info.measureId, &vM) != napi_ok ||
        napi_create_double(env, info.topologyBandwidth, &vB) != napi_ok ||
        !setProp(env, obj, "measureId", vM) ||
        !setProp(env, obj, "topologyBandwidth", vB)) {
        return nullptr;
    }
    return obj;
}

/* ========================================================================= */
/* 4. Scoped Callback Tokens & Exception-Safe C -> JS Trampolines            */
/* ========================================================================= */

struct HandleScopeGuard {
    napi_env env;
    napi_handle_scope scope = nullptr;
    explicit HandleScopeGuard(napi_env e) noexcept : env(e) {
        napi_open_handle_scope(env, &scope);
    }
    ~HandleScopeGuard() noexcept {
        if (scope) napi_close_handle_scope(env, scope);
    }
    HandleScopeGuard(const HandleScopeGuard&) = delete;
    HandleScopeGuard& operator=(const HandleScopeGuard&) = delete;
};

template <typename Handle>
struct ScopedTokenState {
    Handle handle;
    uint32_t refs = 1u;

    explicit ScopedTokenState(Handle h) noexcept : handle(h) {}
    void addRef() noexcept { ++refs; }
    void release() noexcept {
        if (--refs == 0u) {
            delete this;
        }
    }
};

template <typename Handle>
void finalizeScopedTokenRef(napi_env /*env*/, void* data, void* /*hint*/) {
    auto* state = static_cast<ScopedTokenState<Handle>*>(data);
    if (state) state->release();
}

template <typename Handle>
struct ScopedTokenGuard {
    ScopedTokenState<Handle>* state = nullptr;
    explicit ScopedTokenGuard(ScopedTokenState<Handle>* s) noexcept : state(s) {}
    ~ScopedTokenGuard() noexcept {
        if (state) {
            state->handle = nullptr;
            state->release();
        }
    }
    ScopedTokenGuard(const ScopedTokenGuard&) = delete;
    ScopedTokenGuard& operator=(const ScopedTokenGuard&) = delete;
};

template <typename Handle>
bool attachScopedMethod(napi_env env, napi_value obj, const char* name,
                        napi_callback cb, ScopedTokenState<Handle>* state) {
    napi_value fn = nullptr;
    if (napi_create_function(env, name, NAPI_AUTO_LENGTH, cb, state, &fn) != napi_ok) {
        return false;
    }
    state->addRef();
    if (napi_add_finalizer(env, fn, state, &finalizeScopedTokenRef<Handle>, nullptr, nullptr) != napi_ok) {
        state->release();
        return false;
    }
    return setProp(env, obj, name, fn);
}

using ChannelOpenContextState = ScopedTokenState<OgmrChannelOpenContext>;
using InChannelContextState   = ScopedTokenState<OgmrInChannelContext>;
using OutChannelContextState  = ScopedTokenState<OgmrOutChannelContext>;
using LocusSinkState          = ScopedTokenState<OgmrLocusSink>;

/* --- ChannelOpenContext (3 actions: inChannelOpen / outChannelOpen) --- */

napi_value jsChannelOpenCtxSetBandwidth(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<ChannelOpenContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "channelOpenCtx.setBandwidth (expired)");
        }
        if (argc < 1u) {
            napi_throw_type_error(env, nullptr, "setBandwidth(bandwidth) requires a number argument");
            return nullptr;
        }
        double bandwidth = 0.0;
        if (!getDouble(env, argv[0], bandwidth, "bandwidth")) return nullptr;
        const OgmrStatus st = ogmrChannelOpenContextSetBandwidth(state->handle, bandwidth);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrChannelOpenContextSetBandwidth");
        return makeUndefined(env);
    });
}

napi_value jsChannelOpenCtxSetOutLocus(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<ChannelOpenContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "channelOpenCtx.setOutLocus (expired)");
        }
        if (argc < 1u) {
            napi_throw_type_error(env, nullptr, "setOutLocus(outLocus) requires a Uint8Array argument");
            return nullptr;
        }
        OgmrBytesView outLocus{};
        if (!getBytesView(env, argv[0], outLocus, "outLocus")) return nullptr;
        const OgmrStatus st = ogmrChannelOpenContextSetOutLocus(state->handle, outLocus);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrChannelOpenContextSetOutLocus");
        return makeUndefined(env);
    });
}

napi_value jsChannelOpenCtxClose(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 0u;
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, nullptr, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<ChannelOpenContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "channelOpenCtx.close (expired)");
        }
        const OgmrStatus st = ogmrChannelOpenContextClose(state->handle);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrChannelOpenContextClose");
        return makeUndefined(env);
    });
}

napi_value createChannelOpenContextObject(napi_env env, ChannelOpenContextState* state) {
    napi_value obj = nullptr;
    if (napi_create_object(env, &obj) != napi_ok) return nullptr;
    if (!attachScopedMethod(env, obj, "setBandwidth", &jsChannelOpenCtxSetBandwidth, state) ||
        !attachScopedMethod(env, obj, "setOutLocus", &jsChannelOpenCtxSetOutLocus, state) ||
        !attachScopedMethod(env, obj, "close", &jsChannelOpenCtxClose, state)) {
        return nullptr;
    }
    return obj;
}

/* --- InChannelContext (3 actions: inChannelStep) --- */

napi_value jsInChannelCtxSupply(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<InChannelContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "inChannelCtx.supply (expired)");
        }
        if (argc < 1u) {
            napi_throw_type_error(env, nullptr, "supply(amount) requires a number argument");
            return nullptr;
        }
        double amount = 0.0;
        if (!getDouble(env, argv[0], amount, "amount")) return nullptr;
        const OgmrStatus st = ogmrInChannelContextSupply(state->handle, amount);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrInChannelContextSupply");
        return makeUndefined(env);
    });
}

napi_value jsInChannelCtxSetOutLocus(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<InChannelContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "inChannelCtx.setOutLocus (expired)");
        }
        if (argc < 1u) {
            napi_throw_type_error(env, nullptr, "setOutLocus(outLocus) requires a Uint8Array argument");
            return nullptr;
        }
        OgmrBytesView outLocus{};
        if (!getBytesView(env, argv[0], outLocus, "outLocus")) return nullptr;
        const OgmrStatus st = ogmrInChannelContextSetOutLocus(state->handle, outLocus);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrInChannelContextSetOutLocus");
        return makeUndefined(env);
    });
}

napi_value jsInChannelCtxClose(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 0u;
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, nullptr, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<InChannelContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "inChannelCtx.close (expired)");
        }
        const OgmrStatus st = ogmrInChannelContextClose(state->handle);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrInChannelContextClose");
        return makeUndefined(env);
    });
}

napi_value createInChannelContextObject(napi_env env, InChannelContextState* state) {
    napi_value obj = nullptr;
    if (napi_create_object(env, &obj) != napi_ok) return nullptr;
    if (!attachScopedMethod(env, obj, "supply", &jsInChannelCtxSupply, state) ||
        !attachScopedMethod(env, obj, "setOutLocus", &jsInChannelCtxSetOutLocus, state) ||
        !attachScopedMethod(env, obj, "close", &jsInChannelCtxClose, state)) {
        return nullptr;
    }
    return obj;
}

/* --- OutChannelContext (4 actions: outChannelPulse / outChannelStream on OUT(concept)) --- */

napi_value jsOutChannelCtxConsume(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<OutChannelContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "outChannelCtx.consume (expired)");
        }
        if (argc < 1u) {
            napi_throw_type_error(env, nullptr, "consume(amount) requires a number argument");
            return nullptr;
        }
        double amount = 0.0;
        if (!getDouble(env, argv[0], amount, "amount")) return nullptr;
        const OgmrStatus st = ogmrOutChannelContextConsume(state->handle, amount);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrOutChannelContextConsume");
        return makeUndefined(env);
    });
}

napi_value jsOutChannelCtxAddMatch(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<OutChannelContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "outChannelCtx.addMatch (expired)");
        }
        if (argc < 2u) {
            napi_throw_type_error(env, nullptr, "addMatch(hitLocus, gain) requires 2 arguments");
            return nullptr;
        }
        OgmrBytesView hitLocus{};
        double gain = 0.0;
        if (!getBytesView(env, argv[0], hitLocus, "hitLocus") ||
            !getDouble(env, argv[1], gain, "gain")) {
            return nullptr;
        }
        const OgmrStatus st = ogmrOutChannelContextAddMatch(state->handle, hitLocus, gain);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrOutChannelContextAddMatch");
        return makeUndefined(env);
    });
}

napi_value jsOutChannelCtxSetOutLocus(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<OutChannelContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "outChannelCtx.setOutLocus (expired)");
        }
        if (argc < 1u) {
            napi_throw_type_error(env, nullptr, "setOutLocus(outLocus) requires a Uint8Array argument");
            return nullptr;
        }
        OgmrBytesView outLocus{};
        if (!getBytesView(env, argv[0], outLocus, "outLocus")) return nullptr;
        const OgmrStatus st = ogmrOutChannelContextSetOutLocus(state->handle, outLocus);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrOutChannelContextSetOutLocus");
        return makeUndefined(env);
    });
}

napi_value jsOutChannelCtxClose(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 0u;
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, nullptr, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<OutChannelContextState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "outChannelCtx.close (expired)");
        }
        const OgmrStatus st = ogmrOutChannelContextClose(state->handle);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrOutChannelContextClose");
        return makeUndefined(env);
    });
}

napi_value createOutChannelContextObject(napi_env env, OutChannelContextState* state) {
    napi_value obj = nullptr;
    if (napi_create_object(env, &obj) != napi_ok) return nullptr;
    if (!attachScopedMethod(env, obj, "consume", &jsOutChannelCtxConsume, state) ||
        !attachScopedMethod(env, obj, "addMatch", &jsOutChannelCtxAddMatch, state) ||
        !attachScopedMethod(env, obj, "setOutLocus", &jsOutChannelCtxSetOutLocus, state) ||
        !attachScopedMethod(env, obj, "close", &jsOutChannelCtxClose, state)) {
        return nullptr;
    }
    return obj;
}

/* --- LocusSink (1 action: mergeLoci only) --- */

napi_value jsLocusSinkWrite(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        void* rawData = nullptr;
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, &rawData) != napi_ok) return nullptr;
        auto* state = static_cast<LocusSinkState*>(rawData);
        if (!state || !state->handle) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_STATE, "locusSink.write (expired)");
        }
        if (argc < 1u) {
            napi_throw_type_error(env, nullptr, "write(bytes) requires a Uint8Array argument");
            return nullptr;
        }
        OgmrBytesView view{};
        if (!getBytesView(env, argv[0], view, "bytes")) return nullptr;
        const OgmrStatus st = ogmrLocusSinkWrite(state->handle, view);
        if (st != OGMR_STATUS_OK) {
            return throwOgmrError(env, st, "ogmrLocusSinkWrite");
        }
        return makeUndefined(env);
    });
}

napi_value createLocusSinkObject(napi_env env, LocusSinkState* state) {
    napi_value obj = nullptr;
    if (napi_create_object(env, &obj) != napi_ok) return nullptr;
    if (!attachScopedMethod(env, obj, "write", &jsLocusSinkWrite, state)) return nullptr;
    return obj;
}

struct ExecutionCallContext {
    napi_env env = nullptr;
    napi_value world = nullptr;
    JsAdapterCallbacks* cbs = nullptr;
    ExecutionBox* box = nullptr;
    uint32_t lastClassifiedTag = 0u;
    bool hasException = false;
    bool oom = false;
    napi_ref pendingException = nullptr;

    ExecutionCallContext() = default;
    ~ExecutionCallContext() noexcept {
        if (pendingException && env) {
            napi_delete_reference(env, pendingException);
            pendingException = nullptr;
        }
    }
    ExecutionCallContext(const ExecutionCallContext&) = delete;
    ExecutionCallContext& operator=(const ExecutionCallContext&) = delete;

    void captureException() noexcept {
        const bool alreadyHadException = hasException;
        hasException = true;

        bool pending = false;
        if (napi_is_exception_pending(env, &pending) == napi_ok && pending) {
            napi_value exc = nullptr;
            if (napi_get_and_clear_last_exception(env, &exc) == napi_ok && exc != nullptr) {
                if (!alreadyHadException && pendingException == nullptr) {
                    // Box arbitrary JS exception values (including primitives such as strings,
                    // numbers, null, undefined, and symbols) into an object so napi_create_reference
                    // always succeeds under Node-API v8.
                    napi_value boxObj = nullptr;
                    napi_ref ref = nullptr;
                    napi_property_descriptor prop{
                        "v", nullptr, nullptr, nullptr, nullptr, exc, napi_default_jsproperty, nullptr};
                    if (napi_create_object(env, &boxObj) == napi_ok &&
                        boxObj != nullptr &&
                        napi_define_properties(env, boxObj, 1u, &prop) == napi_ok &&
                        napi_create_reference(env, boxObj, 1u, &ref) == napi_ok &&
                        ref != nullptr) {
                        pendingException = ref;
                    }
                }
            }
        }
    }

    void recordOom() noexcept {
        if (!hasException) {
            oom = true;
        }
        captureException();
    }

    bool rethrowIfPending() noexcept {
        if (!hasException) return false;
        napi_value exc = nullptr;
        bool hasVal = false;
        if (pendingException) {
            napi_value boxObj = nullptr;
            if (napi_get_reference_value(env, pendingException, &boxObj) == napi_ok && boxObj != nullptr) {
                if (napi_get_named_property(env, boxObj, "v", &exc) == napi_ok && exc != nullptr) {
                    hasVal = true;
                }
            }
            napi_delete_reference(env, pendingException);
            pendingException = nullptr;
        }
        const bool wasOom = oom;
        hasException = false;
        oom = false;
        if (hasVal) {
            napi_throw(env, exc);
        } else if (wasOom) {
            napi_throw_error(env, "OGMR_OUT_OF_MEMORY", "Out of memory");
        } else {
            napi_throw_error(env, nullptr, "Exception thrown inside OGMR adapter callback");
        }
        return true;
    }
};

uint32_t OGMR_CALL trampolineClassifyLocus(void* userdata, OgmrBytesView locus) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx) return 0u;
    ctx->lastClassifiedTag = 0u;
    if (ctx->hasException || !ctx->cbs || !ctx->cbs->classifyLocusRef) return 0u;

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, ctx->cbs->classifyLocusRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            return 0u;
        }

        napi_value vLocus = createUint8ArrayCopy(env, locus);
        if (!vLocus) {
            ctx->captureException();
            return 0u;
        }

        napi_value argv[2]{ctx->world, vLocus};
        napi_value result = nullptr;
        if (napi_call_function(env, makeUndefined(env), fn, 2u, argv, &result) != napi_ok) {
            ctx->captureException();
            return 0u;
        }

        uint32_t tag = 0u;
        if (!getU32(env, result, tag, "classifyLocus return value")) {
            ctx->captureException();
            return 0u;
        }
        ctx->lastClassifiedTag = tag;
        return tag;
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
        return 0u;
    } catch (...) {
        ctx->captureException();
        return 0u;
    }
}

void dispatchJsInOpen(ExecutionCallContext* ctx, const OgmrInChannelOpenInfo* info,
                      OgmrChannelOpenContext context, const JsInHandlerRefs* handler) {
    if (!ctx || !ctx->box || !info) return;

    if (ctx->hasException || !handler) {
        if (context != nullptr) (void)ogmrChannelOpenContextClose(context);
        return;
    }

    // Pre-insert (channelId -> pinned handler) BEFORE invoking JS open so no post-callback
    // allocation can throw std::bad_alloc after JS has already opened the channel.
    try {
        ctx->box->pinnedInHandlers[info->channelId] = handler;
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
        if (context != nullptr) (void)ogmrChannelOpenContextClose(context);
        return;
    } catch (...) {
        ctx->captureException();
        if (context != nullptr) (void)ogmrChannelOpenContextClose(context);
        return;
    }

    if (!handler->openRef) {
        return;
    }

    auto rollbackInChannelOpen = [&]() noexcept {
        ctx->box->pinnedInHandlers.erase(info->channelId);
        if (context != nullptr) (void)ogmrChannelOpenContextClose(context);
    };

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, handler->openRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            rollbackInChannelOpen();
            return;
        }

        napi_value infoObj = nullptr, vId = nullptr, vEntryIdx = nullptr, vEntryCnt = nullptr;
        napi_value vM = nullptr, vBw = nullptr, vIn = nullptr, vTag = nullptr;
        if (napi_create_object(env, &infoObj) != napi_ok ||
            napi_create_bigint_uint64(env, info->channelId, &vId) != napi_ok ||
            napi_create_uint32(env, info->entryIndex, &vEntryIdx) != napi_ok ||
            napi_create_uint32(env, info->entryCount, &vEntryCnt) != napi_ok ||
            napi_create_uint32(env, info->measureId, &vM) != napi_ok ||
            napi_create_double(env, info->topologyBandwidth, &vBw) != napi_ok ||
            (vIn = createUint8ArrayCopy(env, info->inLocus)) == nullptr ||
            napi_create_bigint_uint64(env, info->sourceTag, &vTag) != napi_ok ||
            !setProp(env, infoObj, "channelId", vId) ||
            !setProp(env, infoObj, "entryIndex", vEntryIdx) ||
            !setProp(env, infoObj, "entryCount", vEntryCnt) ||
            !setProp(env, infoObj, "measureId", vM) ||
            !setProp(env, infoObj, "topologyBandwidth", vBw) ||
            !setProp(env, infoObj, "inLocus", vIn) ||
            !setProp(env, infoObj, "sourceTag", vTag)) {
            ctx->captureException();
            rollbackInChannelOpen();
            return;
        }

        auto* channelOpenState = new ChannelOpenContextState(context);
        ScopedTokenGuard<OgmrChannelOpenContext> channelOpenGuard(channelOpenState);
        napi_value channelOpenCtxObj = createChannelOpenContextObject(env, channelOpenState);
        if (!channelOpenCtxObj) {
            ctx->captureException();
            rollbackInChannelOpen();
            return;
        }

        napi_value argv[3]{ctx->world, infoObj, channelOpenCtxObj};
        napi_value result = nullptr;
        const napi_status callSt = napi_call_function(env, makeUndefined(env), fn, 3u, argv, &result);
        if (callSt != napi_ok || ctx->hasException) {
            ctx->captureException();
            rollbackInChannelOpen();
            return;
        }
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
        rollbackInChannelOpen();
    } catch (...) {
        ctx->captureException();
        rollbackInChannelOpen();
    }
}

void OGMR_CALL trampolineGlobalInOpen(void* userdata, const OgmrInChannelOpenInfo* info,
                                      OgmrChannelOpenContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs) return;
    dispatchJsInOpen(ctx, info, context, &ctx->cbs->globalIn);
}

void OGMR_CALL trampolineSpecInOpen(void* userdata, const OgmrInChannelOpenInfo* info,
                                    OgmrChannelOpenContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs || !info) return;
    const uint32_t tag = ctx->cbs->classifyLocusRef ? ctx->lastClassifiedTag : 0u;
    dispatchJsInOpen(ctx, info, context, ctx->cbs->resolveSpecIn(tag, info->measureId));
}

void OGMR_CALL trampolineInChannelStep(void* userdata, const OgmrInChannelStepInfo* info,
                                       OgmrInChannelContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || ctx->hasException || !ctx->box || !info) return;

    auto it = ctx->box->pinnedInHandlers.find(info->channelId);
    if (it == ctx->box->pinnedInHandlers.end() || !it->second || !it->second->stepRef) return;
    const napi_ref stepRef = it->second->stepRef;

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, stepRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            return;
        }

        napi_value infoObj = nullptr, vId = nullptr, vM = nullptr, vDt = nullptr, vBudget = nullptr;
        napi_value vIn = nullptr, vOut = nullptr, vTag = nullptr;
        if (napi_create_object(env, &infoObj) != napi_ok ||
            napi_create_bigint_uint64(env, info->channelId, &vId) != napi_ok ||
            napi_create_uint32(env, info->measureId, &vM) != napi_ok ||
            napi_create_double(env, info->dTau, &vDt) != napi_ok ||
            napi_create_double(env, info->budget, &vBudget) != napi_ok ||
            (vIn = createUint8ArrayCopy(env, info->inLocus)) == nullptr ||
            (vOut = createUint8ArrayCopy(env, info->outLocus)) == nullptr ||
            napi_create_bigint_uint64(env, info->sourceTag, &vTag) != napi_ok ||
            !setProp(env, infoObj, "channelId", vId) ||
            !setProp(env, infoObj, "measureId", vM) ||
            !setProp(env, infoObj, "dTau", vDt) ||
            !setProp(env, infoObj, "budget", vBudget) ||
            !setProp(env, infoObj, "inLocus", vIn) ||
            !setProp(env, infoObj, "outLocus", vOut) ||
            !setProp(env, infoObj, "sourceTag", vTag)) {
            ctx->captureException();
            return;
        }

        auto* inChannelState = new InChannelContextState(context);
        ScopedTokenGuard<OgmrInChannelContext> inChannelGuard(inChannelState);
        napi_value inChannelCtxObj = createInChannelContextObject(env, inChannelState);
        if (!inChannelCtxObj) {
            ctx->captureException();
            return;
        }

        napi_value argv[3]{ctx->world, infoObj, inChannelCtxObj};
        napi_value result = nullptr;
        const napi_status callSt = napi_call_function(env, makeUndefined(env), fn, 3u, argv, &result);
        if (callSt != napi_ok) {
            ctx->captureException();
        }
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
    } catch (...) {
        ctx->captureException();
    }
}

void OGMR_CALL trampolineInChannelClose(void* userdata, const OgmrInChannelCloseInfo* info) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->box || !info) return;

    auto it = ctx->box->pinnedInHandlers.find(info->channelId);
    if (it == ctx->box->pinnedInHandlers.end()) {
        return;
    }
    const JsInHandlerRefs* handler = it->second;
    ctx->box->pinnedInHandlers.erase(it);
    if (!handler || !handler->closeRef) return;

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, handler->closeRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            return;
        }

        napi_value infoObj = nullptr, vId = nullptr, vM = nullptr, vReason = nullptr;
        napi_value vIn = nullptr, vOut = nullptr, vTag = nullptr;
        if (napi_create_object(env, &infoObj) != napi_ok ||
            napi_create_bigint_uint64(env, info->channelId, &vId) != napi_ok ||
            napi_create_uint32(env, info->measureId, &vM) != napi_ok ||
            napi_create_uint32(env, static_cast<uint32_t>(info->reason), &vReason) != napi_ok ||
            (vIn = createUint8ArrayCopy(env, info->inLocus)) == nullptr ||
            (vOut = createUint8ArrayCopy(env, info->outLocus)) == nullptr ||
            napi_create_bigint_uint64(env, info->sourceTag, &vTag) != napi_ok ||
            !setProp(env, infoObj, "channelId", vId) ||
            !setProp(env, infoObj, "measureId", vM) ||
            !setProp(env, infoObj, "reason", vReason) ||
            !setProp(env, infoObj, "inLocus", vIn) ||
            !setProp(env, infoObj, "outLocus", vOut) ||
            !setProp(env, infoObj, "sourceTag", vTag)) {
            ctx->captureException();
            return;
        }

        napi_value argv[2]{ctx->world, infoObj};
        napi_value result = nullptr;
        const napi_status callSt = napi_call_function(env, makeUndefined(env), fn, 2u, argv, &result);
        if (callSt != napi_ok) {
            ctx->captureException();
        }
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
    } catch (...) {
        ctx->captureException();
    }
}

void dispatchJsOutOpen(ExecutionCallContext* ctx, const OgmrOutChannelOpenInfo* info,
                       OgmrChannelOpenContext context, const JsOutHandlerRefs* handler) {
    if (!ctx || !ctx->box || !info) return;

    if (ctx->hasException || !handler || !handler->openRef) {
        if (context != nullptr) (void)ogmrChannelOpenContextClose(context);
        return;
    }

    // Pre-insert (channelId -> pinned handler) BEFORE invoking JS open so no post-callback
    // allocation can throw std::bad_alloc after JS has already opened the channel.
    try {
        ctx->box->pinnedOutHandlers[info->channelId] = handler;
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
        if (context != nullptr) (void)ogmrChannelOpenContextClose(context);
        return;
    } catch (...) {
        ctx->captureException();
        if (context != nullptr) (void)ogmrChannelOpenContextClose(context);
        return;
    }

    auto rollbackOutChannelOpen = [&]() noexcept {
        ctx->box->pinnedOutHandlers.erase(info->channelId);
        if (context != nullptr) (void)ogmrChannelOpenContextClose(context);
    };

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, handler->openRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            rollbackOutChannelOpen();
            return;
        }

        napi_value infoObj = nullptr, vId = nullptr, vFlowKind = nullptr, vM = nullptr, vC = nullptr;
        napi_value vParams = nullptr, vBw = nullptr, vIn = nullptr, vTag = nullptr;
        if (napi_create_object(env, &infoObj) != napi_ok ||
            napi_create_bigint_uint64(env, info->channelId, &vId) != napi_ok ||
            napi_create_uint32(env, static_cast<uint32_t>(info->flowKind), &vFlowKind) != napi_ok ||
            napi_create_uint32(env, info->measureId, &vM) != napi_ok ||
            napi_create_uint32(env, info->conceptId, &vC) != napi_ok ||
            (vParams = createDoubleArray(env, info->paramCount, info->params)) == nullptr ||
            napi_create_double(env, info->topologyBandwidth, &vBw) != napi_ok ||
            (vIn = createUint8ArrayCopy(env, info->inLocus)) == nullptr ||
            napi_create_bigint_uint64(env, info->sourceTag, &vTag) != napi_ok ||
            !setProp(env, infoObj, "channelId", vId) ||
            !setProp(env, infoObj, "flowKind", vFlowKind) ||
            !setProp(env, infoObj, "measureId", vM) ||
            !setProp(env, infoObj, "conceptId", vC) ||
            !setProp(env, infoObj, "params", vParams) ||
            !setProp(env, infoObj, "topologyBandwidth", vBw) ||
            !setProp(env, infoObj, "inLocus", vIn) ||
            !setProp(env, infoObj, "sourceTag", vTag)) {
            ctx->captureException();
            rollbackOutChannelOpen();
            return;
        }

        auto* channelOpenState = new ChannelOpenContextState(context);
        ScopedTokenGuard<OgmrChannelOpenContext> channelOpenGuard(channelOpenState);
        napi_value channelOpenCtxObj = createChannelOpenContextObject(env, channelOpenState);
        if (!channelOpenCtxObj) {
            ctx->captureException();
            rollbackOutChannelOpen();
            return;
        }

        napi_value argv[3]{ctx->world, infoObj, channelOpenCtxObj};
        napi_value result = nullptr;
        const napi_status callSt = napi_call_function(env, makeUndefined(env), fn, 3u, argv, &result);
        if (callSt != napi_ok || ctx->hasException) {
            ctx->captureException();
            rollbackOutChannelOpen();
            return;
        }
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
        rollbackOutChannelOpen();
    } catch (...) {
        ctx->captureException();
        rollbackOutChannelOpen();
    }
}

void OGMR_CALL trampolineGlobalOutOpen(void* userdata, const OgmrOutChannelOpenInfo* info,
                                       OgmrChannelOpenContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs) return;
    dispatchJsOutOpen(ctx, info, context, &ctx->cbs->globalOut);
}

void OGMR_CALL trampolineSpecOutConceptOpen(void* userdata, const OgmrOutChannelOpenInfo* info,
                                            OgmrChannelOpenContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs || !info) return;
    const uint32_t tag = ctx->cbs->classifyLocusRef ? ctx->lastClassifiedTag : 0u;
    dispatchJsOutOpen(ctx, info, context,
                      ctx->cbs->resolveSpecOutConcept(tag, info->measureId, info->conceptId));
}

void dispatchJsOutPulse(ExecutionCallContext* ctx, const OgmrOutChannelPulseInfo* info,
                        OgmrOutChannelContext context, const JsOutHandlerRefs* handler) {
    if (!ctx || ctx->hasException || !handler || !handler->pulseRef || !info) return;

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, handler->pulseRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            return;
        }

        napi_value infoObj = nullptr, vId = nullptr, vM = nullptr, vC = nullptr;
        napi_value vParams = nullptr, vBudget = nullptr;
        napi_value vIn = nullptr, vOut = nullptr, vTag = nullptr;
        if (napi_create_object(env, &infoObj) != napi_ok ||
            napi_create_bigint_uint64(env, info->channelId, &vId) != napi_ok ||
            napi_create_uint32(env, info->measureId, &vM) != napi_ok ||
            napi_create_uint32(env, info->conceptId, &vC) != napi_ok ||
            (vParams = createDoubleArray(env, info->paramCount, info->params)) == nullptr ||
            napi_create_double(env, info->budget, &vBudget) != napi_ok ||
            (vIn = createUint8ArrayCopy(env, info->inLocus)) == nullptr ||
            (vOut = createUint8ArrayCopy(env, info->outLocus)) == nullptr ||
            napi_create_bigint_uint64(env, info->sourceTag, &vTag) != napi_ok ||
            !setProp(env, infoObj, "channelId", vId) ||
            !setProp(env, infoObj, "measureId", vM) ||
            !setProp(env, infoObj, "conceptId", vC) ||
            !setProp(env, infoObj, "params", vParams) ||
            !setProp(env, infoObj, "budget", vBudget) ||
            !setProp(env, infoObj, "inLocus", vIn) ||
            !setProp(env, infoObj, "outLocus", vOut) ||
            !setProp(env, infoObj, "sourceTag", vTag)) {
            ctx->captureException();
            return;
        }

        ScopedTokenGuard<OgmrOutChannelContext> outChannelGuard(nullptr);
        napi_value outChannelCtxVal = nullptr;
        if (context != nullptr) {
            auto* outChannelState = new OutChannelContextState(context);
            outChannelGuard.state = outChannelState;
            outChannelCtxVal = createOutChannelContextObject(env, outChannelState);
            if (!outChannelCtxVal) {
                ctx->captureException();
                return;
            }
        } else {
            outChannelCtxVal = makeNull(env);
        }

        napi_value argv[3]{ctx->world, infoObj, outChannelCtxVal};
        napi_value result = nullptr;
        const napi_status callSt = napi_call_function(env, makeUndefined(env), fn, 3u, argv, &result);
        if (callSt != napi_ok) {
            ctx->captureException();
        }
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
    } catch (...) {
        ctx->captureException();
    }
}

void OGMR_CALL trampolineGlobalOutPulse(void* userdata, const OgmrOutChannelPulseInfo* info,
                                        OgmrOutChannelContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs || !ctx->box || !info) return;
    if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
        auto it = ctx->box->pinnedOutHandlers.find(info->channelId);
        const JsOutHandlerRefs* h =
            (it != ctx->box->pinnedOutHandlers.end()) ? it->second : &ctx->cbs->globalOut;
        dispatchJsOutPulse(ctx, info, context, h);
    } else {
        dispatchJsOutPulse(ctx, info, context, &ctx->cbs->globalOut);
    }
}

void OGMR_CALL trampolineSpecOutConceptPulse(void* userdata, const OgmrOutChannelPulseInfo* info,
                                             OgmrOutChannelContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->box || !info) return;
    auto it = ctx->box->pinnedOutHandlers.find(info->channelId);
    if (it == ctx->box->pinnedOutHandlers.end()) return;
    dispatchJsOutPulse(ctx, info, context, it->second);
}

void OGMR_CALL trampolineSpecOutNonePulse(void* userdata, const OgmrOutChannelPulseInfo* info,
                                          OgmrOutChannelContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs || !info) return;
    const uint32_t tag = ctx->cbs->classifyLocusRef ? ctx->lastClassifiedTag : 0u;
    dispatchJsOutPulse(ctx, info, context, ctx->cbs->resolveSpecOutNone(tag, info->measureId));
}

void dispatchJsOutStream(ExecutionCallContext* ctx, const OgmrOutChannelStreamInfo* info,
                         OgmrOutChannelContext context, const JsOutHandlerRefs* handler) {
    if (!ctx || ctx->hasException || !handler || !handler->streamRef || !info) return;

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, handler->streamRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            return;
        }

        napi_value infoObj = nullptr, vId = nullptr, vM = nullptr, vC = nullptr;
        napi_value vParams = nullptr, vDt = nullptr, vBudget = nullptr;
        napi_value vIn = nullptr, vOut = nullptr, vTag = nullptr;
        if (napi_create_object(env, &infoObj) != napi_ok ||
            napi_create_bigint_uint64(env, info->channelId, &vId) != napi_ok ||
            napi_create_uint32(env, info->measureId, &vM) != napi_ok ||
            napi_create_uint32(env, info->conceptId, &vC) != napi_ok ||
            (vParams = createDoubleArray(env, info->paramCount, info->params)) == nullptr ||
            napi_create_double(env, info->dTau, &vDt) != napi_ok ||
            napi_create_double(env, info->budget, &vBudget) != napi_ok ||
            (vIn = createUint8ArrayCopy(env, info->inLocus)) == nullptr ||
            (vOut = createUint8ArrayCopy(env, info->outLocus)) == nullptr ||
            napi_create_bigint_uint64(env, info->sourceTag, &vTag) != napi_ok ||
            !setProp(env, infoObj, "channelId", vId) ||
            !setProp(env, infoObj, "measureId", vM) ||
            !setProp(env, infoObj, "conceptId", vC) ||
            !setProp(env, infoObj, "params", vParams) ||
            !setProp(env, infoObj, "dTau", vDt) ||
            !setProp(env, infoObj, "budget", vBudget) ||
            !setProp(env, infoObj, "inLocus", vIn) ||
            !setProp(env, infoObj, "outLocus", vOut) ||
            !setProp(env, infoObj, "sourceTag", vTag)) {
            ctx->captureException();
            return;
        }

        ScopedTokenGuard<OgmrOutChannelContext> outChannelGuard(nullptr);
        napi_value outChannelCtxVal = nullptr;
        if (context != nullptr) {
            auto* outChannelState = new OutChannelContextState(context);
            outChannelGuard.state = outChannelState;
            outChannelCtxVal = createOutChannelContextObject(env, outChannelState);
            if (!outChannelCtxVal) {
                ctx->captureException();
                return;
            }
        } else {
            outChannelCtxVal = makeNull(env);
        }

        napi_value argv[3]{ctx->world, infoObj, outChannelCtxVal};
        napi_value result = nullptr;
        const napi_status callSt = napi_call_function(env, makeUndefined(env), fn, 3u, argv, &result);
        if (callSt != napi_ok) {
            ctx->captureException();
        }
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
    } catch (...) {
        ctx->captureException();
    }
}

void OGMR_CALL trampolineGlobalOutStream(void* userdata, const OgmrOutChannelStreamInfo* info,
                                         OgmrOutChannelContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs || !ctx->box || !info) return;
    if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
        auto it = ctx->box->pinnedOutHandlers.find(info->channelId);
        const JsOutHandlerRefs* h =
            (it != ctx->box->pinnedOutHandlers.end()) ? it->second : &ctx->cbs->globalOut;
        dispatchJsOutStream(ctx, info, context, h);
    } else {
        dispatchJsOutStream(ctx, info, context, &ctx->cbs->globalOut);
    }
}

void OGMR_CALL trampolineSpecOutConceptStream(void* userdata, const OgmrOutChannelStreamInfo* info,
                                              OgmrOutChannelContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->box || !info) return;
    auto it = ctx->box->pinnedOutHandlers.find(info->channelId);
    if (it == ctx->box->pinnedOutHandlers.end()) return;
    dispatchJsOutStream(ctx, info, context, it->second);
}

void OGMR_CALL trampolineSpecOutNoneStream(void* userdata, const OgmrOutChannelStreamInfo* info,
                                           OgmrOutChannelContext context) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs || !info) return;
    const uint32_t tag = ctx->cbs->classifyLocusRef ? ctx->lastClassifiedTag : 0u;
    dispatchJsOutStream(ctx, info, context, ctx->cbs->resolveSpecOutNone(tag, info->measureId));
}

void OGMR_CALL trampolineOutChannelClose(void* userdata, const OgmrOutChannelCloseInfo* info) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->box || !info) return;

    auto it = ctx->box->pinnedOutHandlers.find(info->channelId);
    if (it == ctx->box->pinnedOutHandlers.end()) {
        return;
    }
    const JsOutHandlerRefs* handler = it->second;
    ctx->box->pinnedOutHandlers.erase(it);
    if (!handler || !handler->closeRef) return;

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, handler->closeRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            return;
        }

        napi_value infoObj = nullptr, vId = nullptr, vM = nullptr, vC = nullptr;
        napi_value vReason = nullptr, vParams = nullptr, vIn = nullptr, vOut = nullptr, vTag = nullptr;
        if (napi_create_object(env, &infoObj) != napi_ok ||
            napi_create_bigint_uint64(env, info->channelId, &vId) != napi_ok ||
            napi_create_uint32(env, info->measureId, &vM) != napi_ok ||
            napi_create_uint32(env, info->conceptId, &vC) != napi_ok ||
            napi_create_uint32(env, static_cast<uint32_t>(info->reason), &vReason) != napi_ok ||
            (vParams = createDoubleArray(env, info->paramCount, info->params)) == nullptr ||
            (vIn = createUint8ArrayCopy(env, info->inLocus)) == nullptr ||
            (vOut = createUint8ArrayCopy(env, info->outLocus)) == nullptr ||
            napi_create_bigint_uint64(env, info->sourceTag, &vTag) != napi_ok ||
            !setProp(env, infoObj, "channelId", vId) ||
            !setProp(env, infoObj, "measureId", vM) ||
            !setProp(env, infoObj, "conceptId", vC) ||
            !setProp(env, infoObj, "reason", vReason) ||
            !setProp(env, infoObj, "params", vParams) ||
            !setProp(env, infoObj, "inLocus", vIn) ||
            !setProp(env, infoObj, "outLocus", vOut) ||
            !setProp(env, infoObj, "sourceTag", vTag)) {
            ctx->captureException();
            return;
        }

        napi_value argv[2]{ctx->world, infoObj};
        napi_value result = nullptr;
        const napi_status callSt = napi_call_function(env, makeUndefined(env), fn, 2u, argv, &result);
        if (callSt != napi_ok) {
            ctx->captureException();
        }
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
    } catch (...) {
        ctx->captureException();
    }
}

OgmrBool dispatchJsMergeLoci(ExecutionCallContext* ctx, uint32_t entryCount,
                             const OgmrLocusMergeEntry* entries, OgmrLocusSink sink,
                             napi_ref mergeRef) {
    if (!ctx || ctx->hasException || !mergeRef) return OGMR_FALSE;

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, mergeRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            return OGMR_FALSE;
        }

        napi_value entriesArr = nullptr;
        if (napi_create_array_with_length(env, entryCount, &entriesArr) != napi_ok) {
            ctx->captureException();
            return OGMR_FALSE;
        }
        for (uint32_t i = 0u; i < entryCount; ++i) {
            napi_value eObj = nullptr, vLocus = nullptr, vW = nullptr;
            if (napi_create_object(env, &eObj) != napi_ok ||
                (vLocus = createUint8ArrayCopy(env, entries[i].locus)) == nullptr ||
                napi_create_double(env, entries[i].weight, &vW) != napi_ok ||
                !setProp(env, eObj, "locus", vLocus) ||
                !setProp(env, eObj, "weight", vW) ||
                napi_set_element(env, entriesArr, i, eObj) != napi_ok) {
                ctx->captureException();
                return OGMR_FALSE;
            }
        }

        auto* sinkState = new LocusSinkState(sink);
        ScopedTokenGuard<OgmrLocusSink> sinkGuard(sinkState);
        napi_value sinkObj = createLocusSinkObject(env, sinkState);
        if (!sinkObj) {
            ctx->captureException();
            return OGMR_FALSE;
        }

        napi_value argv[3]{ctx->world, entriesArr, sinkObj};
        napi_value result = nullptr;
        if (napi_call_function(env, makeUndefined(env), fn, 3u, argv, &result) != napi_ok) {
            ctx->captureException();
            return OGMR_FALSE;
        }

        napi_value boolVal = nullptr;
        bool merged = false;
        if (napi_coerce_to_bool(env, result, &boolVal) == napi_ok &&
            napi_get_value_bool(env, boolVal, &merged) == napi_ok) {
            return merged ? OGMR_TRUE : OGMR_FALSE;
        }
        return OGMR_FALSE;
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
        return OGMR_FALSE;
    } catch (...) {
        ctx->captureException();
        return OGMR_FALSE;
    }
}

OgmrBool OGMR_CALL trampolineGlobalMergeLoci(void* userdata, uint32_t entryCount,
                                             const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs) return OGMR_FALSE;
    return dispatchJsMergeLoci(ctx, entryCount, entries, sink, ctx->cbs->mergeRef);
}

OgmrBool OGMR_CALL trampolineSpecMergeLoci(void* userdata, uint32_t entryCount,
                                           const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || !ctx->cbs) return OGMR_FALSE;
    return dispatchJsMergeLoci(
        ctx, entryCount, entries, sink, ctx->cbs->findMergeForLocus(ctx->lastClassifiedTag));
}

void OGMR_CALL trampolineDiagnostic(void* userdata, const OgmrDiagnostic* diagnostic) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || ctx->hasException || !ctx->cbs || !ctx->cbs->diagRef || !diagnostic) return;

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, ctx->cbs->diagRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            return;
        }

        napi_value diagObj = nullptr, vCode = nullptr, vCh = nullptr, vRep = nullptr, vClamp = nullptr, vTag = nullptr;
        if (napi_create_object(env, &diagObj) != napi_ok ||
            napi_create_uint32(env, static_cast<uint32_t>(diagnostic->code), &vCode) != napi_ok ||
            napi_create_bigint_uint64(env, diagnostic->channelId, &vCh) != napi_ok ||
            napi_create_double(env, diagnostic->reported, &vRep) != napi_ok ||
            napi_create_double(env, diagnostic->clamped, &vClamp) != napi_ok ||
            napi_create_bigint_uint64(env, diagnostic->sourceTag, &vTag) != napi_ok ||
            !setProp(env, diagObj, "code", vCode) ||
            !setProp(env, diagObj, "channelId", vCh) ||
            !setProp(env, diagObj, "reported", vRep) ||
            !setProp(env, diagObj, "clamped", vClamp) ||
            !setProp(env, diagObj, "sourceTag", vTag)) {
            ctx->captureException();
            return;
        }

        napi_value argv[2]{ctx->world, diagObj};
        napi_value result = nullptr;
        if (napi_call_function(env, makeUndefined(env), fn, 2u, argv, &result) != napi_ok) {
            ctx->captureException();
        }
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
    } catch (...) {
        ctx->captureException();
    }
}

void OGMR_CALL trampolineCancelResidual(void* userdata, const OgmrCancelResidualInfo* info) {
    auto* ctx = static_cast<ExecutionCallContext*>(userdata);
    if (!ctx || ctx->hasException || !ctx->cbs || !ctx->cbs->cancelResidualRef || !info) return;

    try {
        HandleScopeGuard scope(ctx->env);
        napi_env env = ctx->env;

        napi_value fn = nullptr;
        if (napi_get_reference_value(env, ctx->cbs->cancelResidualRef, &fn) != napi_ok || !fn) {
            ctx->captureException();
            return;
        }

        napi_value infoObj = nullptr, vM = nullptr, vAmt = nullptr, vLocus = nullptr, vTag = nullptr;
        if (napi_create_object(env, &infoObj) != napi_ok ||
            napi_create_uint32(env, info->measureId, &vM) != napi_ok ||
            napi_create_double(env, info->amount, &vAmt) != napi_ok ||
            (vLocus = createUint8ArrayCopy(env, info->locus)) == nullptr ||
            napi_create_bigint_uint64(env, info->sourceTag, &vTag) != napi_ok) {
            ctx->captureException();
            return;
        }
        const napi_property_descriptor props[4]{
            {"measureId", nullptr, nullptr, nullptr, nullptr, vM, napi_default_jsproperty, nullptr},
            {"amount", nullptr, nullptr, nullptr, nullptr, vAmt, napi_default_jsproperty, nullptr},
            {"locus", nullptr, nullptr, nullptr, nullptr, vLocus, napi_default_jsproperty, nullptr},
            {"sourceTag", nullptr, nullptr, nullptr, nullptr, vTag, napi_default_jsproperty, nullptr},
        };
        if (napi_define_properties(env, infoObj, 4u, props) != napi_ok) {
            ctx->captureException();
            return;
        }

        napi_value argv[2]{ctx->world, infoObj};
        napi_value result = nullptr;
        if (napi_call_function(env, makeUndefined(env), fn, 2u, argv, &result) != napi_ok) {
            ctx->captureException();
        }
    } catch (const std::bad_alloc&) {
        ctx->recordOom();
    } catch (...) {
        ctx->captureException();
    }
}

struct DumpJsonSinkBuffer {
    std::string out;
    bool oom = false;
};

void OGMR_CALL dumpJsonSink(void* userdata, OgmrStringView text) {
    auto* buf = static_cast<DumpJsonSinkBuffer*>(userdata);
    if (!buf || buf->oom) return;
    try {
        if (text.length > 0u && text.data != nullptr) {
            buf->out.append(text.data, text.length);
        }
    } catch (...) {
        buf->oom = true;
    }
}

/* ========================================================================= */
/* 5. N-API Entrypoints Covering All 89 C11 Exports                          */
/* ========================================================================= */

napi_value jsSetErrorFactory(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        if (argc < 1u) {
            napi_throw_type_error(env, nullptr, "_setErrorFactory requires a function");
            return nullptr;
        }
        napi_valuetype vt = napi_undefined;
        if (napi_typeof(env, argv[0], &vt) != napi_ok || vt != napi_function) {
            napi_throw_type_error(env, nullptr, "_setErrorFactory requires a function");
            return nullptr;
        }
        void* rawInst = nullptr;
        if (napi_get_instance_data(env, &rawInst) != napi_ok || !rawInst) return makeUndefined(env);
        auto* inst = static_cast<AddonInstanceData*>(rawInst);
        napi_ref newRef = nullptr;
        if (napi_create_reference(env, argv[0], 1u, &newRef) != napi_ok) return nullptr;
        if (inst->errorFactory) napi_delete_reference(env, inst->errorFactory);
        inst->errorFactory = newRef;
        return makeUndefined(env);
    });
}

/* --- Context (3) --- */

napi_value jsContextCreate(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;

        OgmrContextDesc desc{};
        const OgmrContextDesc* descPtr = nullptr;

        if (argc >= 1u && !isNullOrUndefined(env, argv[0])) {
            napi_valuetype vt = napi_undefined;
            if (napi_typeof(env, argv[0], &vt) != napi_ok || vt != napi_object) {
                napi_throw_type_error(env, nullptr, "ContextDesc must be an object");
                return nullptr;
            }
            napi_value val = nullptr;
            bool present = false;
            if (!getNamedPropOpt(env, argv[0], "maxActivationsPerStep", val, present)) return nullptr;
            if (present) {
                if (!getU32(env, val, desc.maxActivationsPerStep, "maxActivationsPerStep")) return nullptr;
            }
            if (!getNamedPropOpt(env, argv[0], "quantumEpsilon", val, present)) return nullptr;
            if (present) {
                if (!getDouble(env, val, desc.quantumEpsilon, "quantumEpsilon")) return nullptr;
            }
            descPtr = &desc;
        }

        ScopedOgmrHandle<OgmrContext, ogmrContextRelease> ctx;
        const OgmrStatus st = ogmrContextCreate(descPtr, ctx.put());
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrContextCreate");
        return wrapSharedBox<ContextBox>(env, ctx);
    });
}

napi_value jsContextAddRef(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        ContextBox* box = nullptr;
        if (argc < 1u || !unwrapBox<ContextBox, BoxKind::Context>(env, argv[0], box, "Context")) return nullptr;
        box->addRef();
        return makeUndefined(env);
    });
}

napi_value jsContextRelease(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        ContextBox* box = nullptr;
        if (argc < 1u || !unwrapBox<ContextBox, BoxKind::Context>(env, argv[0], box, "Context")) return nullptr;
        box->releaseOne();
        return makeUndefined(env);
    });
}

/* --- LexiconBuilder (10) --- */

napi_value jsLexiconBuilderCreate(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        ContextBox* ctx = nullptr;
        if (argc < 1u || !unwrapBox<ContextBox, BoxKind::Context>(env, argv[0], ctx, "Context")) return nullptr;
        ScopedOgmrHandle<OgmrLexiconBuilder, ogmrLexiconBuilderRelease> b;
        const OgmrStatus st = ogmrLexiconBuilderCreate(ctx->ptr, b.put());
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconBuilderCreate");
        return wrapOwnedBox<LexiconBuilderBox>(env, b);
    });
}

napi_value jsLexiconBuilderImport(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBuilderBox* b = nullptr;
        LexiconBox* src = nullptr;
        if (argc < 2u ||
            !unwrapBox<LexiconBuilderBox, BoxKind::LexiconBuilder>(env, argv[0], b, "LexiconBuilder") ||
            !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[1], src, "Lexicon")) {
            return nullptr;
        }
        const OgmrStatus st = ogmrLexiconBuilderImport(b->ptr, src->ptr);
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrLexiconBuilder, ogmrLexiconBuilderGetLastError>(
                env, b->ptr, st, "ogmrLexiconBuilderImport");
        }
        return makeUndefined(env);
    });
}

napi_value jsLexiconBuilderAddMeasure(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBuilderBox* b = nullptr;
        std::string name;
        if (argc < 2u ||
            !unwrapBox<LexiconBuilderBox, BoxKind::LexiconBuilder>(env, argv[0], b, "LexiconBuilder") ||
            !getUtf8(env, argv[1], name, "name")) {
            return nullptr;
        }
        OgmrMeasureId id = OGMR_MEASURE_ID_NONE;
        const OgmrStatus st = ogmrLexiconBuilderAddMeasure(b->ptr, toStringView(name), &id);
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrLexiconBuilder, ogmrLexiconBuilderGetLastError>(
                env, b->ptr, st, "ogmrLexiconBuilderAddMeasure");
        }
        napi_value res = nullptr;
        napi_create_uint32(env, id, &res);
        return res;
    });
}

napi_value jsLexiconBuilderAddConversion(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 5u;
        napi_value argv[5]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBuilderBox* b = nullptr;
        uint32_t fromId = 0u, toId = 0u;
        double rate = 0.0, loss = 0.0;
        if (argc < 4u ||
            !unwrapBox<LexiconBuilderBox, BoxKind::LexiconBuilder>(env, argv[0], b, "LexiconBuilder") ||
            !getU32(env, argv[1], fromId, "fromId") ||
            !getU32(env, argv[2], toId, "toId") ||
            !getDouble(env, argv[3], rate, "rate")) {
            return nullptr;
        }
        if (argc >= 5u && !isNullOrUndefined(env, argv[4])) {
            if (!getDouble(env, argv[4], loss, "loss")) return nullptr;
        }
        const OgmrStatus st = ogmrLexiconBuilderAddConversion(b->ptr, fromId, toId, rate, loss);
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrLexiconBuilder, ogmrLexiconBuilderGetLastError>(
                env, b->ptr, st, "ogmrLexiconBuilderAddConversion");
        }
        return makeUndefined(env);
    });
}

napi_value jsLexiconBuilderAddConcept(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBuilderBox* b = nullptr;
        if (argc < 2u ||
            !unwrapBox<LexiconBuilderBox, BoxKind::LexiconBuilder>(env, argv[0], b, "LexiconBuilder")) {
            return nullptr;
        }
        napi_valuetype vt = napi_undefined;
        if (napi_typeof(env, argv[1], &vt) != napi_ok || vt != napi_object) {
            napi_throw_type_error(env, nullptr, "ConceptDesc must be an object");
            return nullptr;
        }

        napi_value vName = nullptr;
        bool present = false;
        if (!getNamedPropOpt(env, argv[1], "name", vName, present)) return nullptr;
        if (!present) {
            napi_throw_type_error(env, nullptr, "ConceptDesc.name is required");
            return nullptr;
        }
        std::string conceptName;
        if (!getUtf8(env, vName, conceptName, "name")) return nullptr;

        std::vector<OgmrMeasureId> allowedMeasures;
        napi_value vAllowed = nullptr;
        if (!getNamedPropOpt(env, argv[1], "allowedMeasures", vAllowed, present)) return nullptr;
        if (present && !isNullOrUndefined(env, vAllowed)) {
            bool isArr = false;
            if (napi_is_array(env, vAllowed, &isArr) != napi_ok || !isArr) {
                napi_throw_type_error(env, nullptr, "allowedMeasures must be an array of numbers");
                return nullptr;
            }
            uint32_t len = 0u;
            if (napi_get_array_length(env, vAllowed, &len) != napi_ok) return nullptr;
            allowedMeasures.resize(len);
            for (uint32_t i = 0u; i < len; ++i) {
                napi_value elem = nullptr;
                if (napi_get_element(env, vAllowed, i, &elem) != napi_ok) return nullptr;
                if (!getU32(env, elem, allowedMeasures[i], "allowedMeasures[i]")) return nullptr;
            }
        }

        std::vector<std::string> paramNames;
        std::vector<OgmrRange> paramRanges;
        napi_value vParams = nullptr;
        if (!getNamedPropOpt(env, argv[1], "params", vParams, present)) return nullptr;
        if (present && !isNullOrUndefined(env, vParams)) {
            bool isArr = false;
            if (napi_is_array(env, vParams, &isArr) != napi_ok || !isArr) {
                napi_throw_type_error(env, nullptr, "params must be an array");
                return nullptr;
            }
            uint32_t len = 0u;
            if (napi_get_array_length(env, vParams, &len) != napi_ok) return nullptr;
            paramNames.resize(len);
            paramRanges.resize(len);
            for (uint32_t i = 0u; i < len; ++i) {
                napi_value pObj = nullptr;
                if (napi_get_element(env, vParams, i, &pObj) != napi_ok) return nullptr;
                napi_valuetype pvt = napi_undefined;
                if (napi_typeof(env, pObj, &pvt) != napi_ok || pvt != napi_object) {
                    napi_throw_type_error(env, nullptr, "params[i] must be an object");
                    return nullptr;
                }
                napi_value fName = nullptr, fMin = nullptr, fMax = nullptr;
                bool hasF = false;
                if (!getNamedPropOpt(env, pObj, "name", fName, hasF)) return nullptr;
                if (hasF && !isNullOrUndefined(env, fName)) {
                    if (!getUtf8(env, fName, paramNames[i], "params[i].name")) return nullptr;
                }
                double pMin = -kInf, pMax = kInf;
                if (!getNamedPropOpt(env, pObj, "min", fMin, hasF)) return nullptr;
                if (hasF && !isNullOrUndefined(env, fMin)) {
                    if (!getDouble(env, fMin, pMin, "params[i].min")) return nullptr;
                }
                if (!getNamedPropOpt(env, pObj, "max", fMax, hasF)) return nullptr;
                if (hasF && !isNullOrUndefined(env, fMax)) {
                    if (!getDouble(env, fMax, pMax, "params[i].max")) return nullptr;
                }
                paramRanges[i] = OgmrRange{pMin, pMax};
            }
        }

        std::vector<OgmrParamDesc> paramDescs(paramNames.size());
        for (size_t i = 0u; i < paramNames.size(); ++i) {
            paramDescs[i].name = toStringView(paramNames[i]);
            paramDescs[i].range = paramRanges[i];
        }

        OgmrConceptDesc desc{};
        desc.name = toStringView(conceptName);
        desc.allowedMeasureCount = static_cast<uint32_t>(allowedMeasures.size());
        desc.paramCount = static_cast<uint32_t>(paramDescs.size());
        desc.allowedMeasures = allowedMeasures.empty() ? nullptr : allowedMeasures.data();
        desc.params = paramDescs.empty() ? nullptr : paramDescs.data();

        OgmrConceptId id = OGMR_CONCEPT_ID_NONE;
        const OgmrStatus st = ogmrLexiconBuilderAddConcept(b->ptr, &desc, &id);
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrLexiconBuilder, ogmrLexiconBuilderGetLastError>(
                env, b->ptr, st, "ogmrLexiconBuilderAddConcept");
        }
        napi_value res = nullptr;
        napi_create_uint32(env, id, &res);
        return res;
    });
}

napi_value jsLexiconBuilderLoadJson(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 3u;
        napi_value argv[3]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBuilderBox* b = nullptr;
        std::string json;
        if (argc < 2u ||
            !unwrapBox<LexiconBuilderBox, BoxKind::LexiconBuilder>(env, argv[0], b, "LexiconBuilder") ||
            !getUtf8(env, argv[1], json, "json")) {
            return nullptr;
        }
        ScopedHandleVector<OgmrLexicon, ogmrLexiconRelease> retainedImports;
        if (argc >= 3u && !isNullOrUndefined(env, argv[2])) {
            bool isArr = false;
            if (napi_is_array(env, argv[2], &isArr) != napi_ok || !isArr) {
                napi_throw_type_error(env, nullptr, "imports must be an array of Lexicon handles");
                return nullptr;
            }
            uint32_t len = 0u;
            if (napi_get_array_length(env, argv[2], &len) != napi_ok) return nullptr;
            for (uint32_t i = 0u; i < len; ++i) {
                napi_value elem = nullptr;
                LexiconBox* lb = nullptr;
                if (napi_get_element(env, argv[2], i, &elem) != napi_ok ||
                    !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, elem, lb, "Lexicon")) {
                    return nullptr;
                }
                ScopedOgmrHandle<OgmrLexicon, ogmrLexiconRelease> guard;
                if (lb->ptr) {
                    ogmrLexiconAddRef(lb->ptr);
                    guard.reset(lb->ptr);
                }
                retainedImports.handles.push_back(guard.get());
                guard.release();
            }
        }
        OgmrJsonError err{};
        const OgmrStatus st = ogmrLexiconBuilderLoadJson(
            b->ptr, static_cast<uint32_t>(retainedImports.handles.size()),
            retainedImports.handles.empty() ? nullptr : retainedImports.handles.data(),
            toStringView(json), &err);
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrLexiconBuilder, ogmrLexiconBuilderGetLastError>(
                env, b->ptr, st, "ogmrLexiconBuilderLoadJson", &err);
        }
        return makeUndefined(env);
    });
}

napi_value jsLexiconBuilderClear(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBuilderBox* b = nullptr;
        if (argc < 1u ||
            !unwrapBox<LexiconBuilderBox, BoxKind::LexiconBuilder>(env, argv[0], b, "LexiconBuilder")) {
            return nullptr;
        }
        const OgmrStatus st = ogmrLexiconBuilderClear(b->ptr);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconBuilderClear");
        return makeUndefined(env);
    });
}

napi_value jsLexiconBuilderBuild(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBuilderBox* b = nullptr;
        if (argc < 1u ||
            !unwrapBox<LexiconBuilderBox, BoxKind::LexiconBuilder>(env, argv[0], b, "LexiconBuilder")) {
            return nullptr;
        }
        ScopedOgmrHandle<OgmrLexicon, ogmrLexiconRelease> lex;
        const OgmrStatus st = ogmrLexiconBuilderBuild(b->ptr, lex.put());
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrLexiconBuilder, ogmrLexiconBuilderGetLastError>(
                env, b->ptr, st, "ogmrLexiconBuilderBuild");
        }
        return wrapSharedBox<LexiconBox>(env, lex);
    });
}

napi_value jsLexiconBuilderGetLastError(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBuilderBox* b = nullptr;
        if (argc < 1u ||
            !unwrapBox<LexiconBuilderBox, BoxKind::LexiconBuilder>(env, argv[0], b, "LexiconBuilder")) {
            return nullptr;
        }
        OgmrValidationError err{};
        const OgmrStatus st = ogmrLexiconBuilderGetLastError(b->ptr, &err);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconBuilderGetLastError");
        return createValidationErrorObject(env, err);
    });
}

napi_value jsLexiconBuilderRelease(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBuilderBox* b = nullptr;
        if (argc < 1u ||
            !unwrapBox<LexiconBuilderBox, BoxKind::LexiconBuilder>(env, argv[0], b, "LexiconBuilder")) {
            return nullptr;
        }
        b->release();
        return makeUndefined(env);
    });
}

/* --- Lexicon (14) --- */

napi_value jsLexiconAddRef(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        if (argc < 1u || !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon")) return nullptr;
        lb->addRef();
        return makeUndefined(env);
    });
}

napi_value jsLexiconRelease(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        if (argc < 1u || !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon")) return nullptr;
        lb->releaseOne();
        return makeUndefined(env);
    });
}

napi_value jsLexiconFindMeasure(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        std::string name;
        if (argc < 2u ||
            !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon") ||
            !getUtf8(env, argv[1], name, "name")) {
            return nullptr;
        }
        OgmrMeasureId id = OGMR_MEASURE_ID_NONE;
        const OgmrStatus st = ogmrLexiconFindMeasure(lb->ptr, toStringView(name), &id);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconFindMeasure");
        napi_value res = nullptr;
        napi_create_uint32(env, id, &res);
        return res;
    });
}

napi_value jsLexiconFindConcept(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        std::string name;
        if (argc < 2u ||
            !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon") ||
            !getUtf8(env, argv[1], name, "name")) {
            return nullptr;
        }
        OgmrConceptId id = OGMR_CONCEPT_ID_NONE;
        const OgmrStatus st = ogmrLexiconFindConcept(lb->ptr, toStringView(name), &id);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconFindConcept");
        napi_value res = nullptr;
        napi_create_uint32(env, id, &res);
        return res;
    });
}

napi_value jsLexiconGetMeasureCount(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        if (argc < 1u || !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon")) return nullptr;
        napi_value res = nullptr;
        napi_create_uint32(env, ogmrLexiconGetMeasureCount(lb->ptr), &res);
        return res;
    });
}

napi_value jsLexiconGetMeasureAt(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        uint32_t index = 0u;
        if (argc < 2u ||
            !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon") ||
            !getU32(env, argv[1], index, "index")) {
            return nullptr;
        }
        ScopedHandleRetain<OgmrLexicon, ogmrLexiconAddRef, ogmrLexiconRelease> retain(lb->ptr);
        OgmrMeasureInfo mInfo{};
        const OgmrStatus st = ogmrLexiconGetMeasureAt(retain.get(), index, &mInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconGetMeasureAt");
        return createMeasureInfoObject(env, mInfo);
    });
}

napi_value jsLexiconGetMeasureInfo(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        uint32_t id = 0u;
        if (argc < 2u ||
            !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon") ||
            !getU32(env, argv[1], id, "measureId")) {
            return nullptr;
        }
        ScopedHandleRetain<OgmrLexicon, ogmrLexiconAddRef, ogmrLexiconRelease> retain(lb->ptr);
        OgmrMeasureInfo mInfo{};
        const OgmrStatus st = ogmrLexiconGetMeasureInfo(retain.get(), id, &mInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconGetMeasureInfo");
        return createMeasureInfoObject(env, mInfo);
    });
}

napi_value jsLexiconGetConceptCount(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        if (argc < 1u || !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon")) return nullptr;
        napi_value res = nullptr;
        napi_create_uint32(env, ogmrLexiconGetConceptCount(lb->ptr), &res);
        return res;
    });
}

napi_value jsLexiconGetConceptAt(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        uint32_t index = 0u;
        if (argc < 2u ||
            !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon") ||
            !getU32(env, argv[1], index, "index")) {
            return nullptr;
        }
        ScopedHandleRetain<OgmrLexicon, ogmrLexiconAddRef, ogmrLexiconRelease> retain(lb->ptr);
        OgmrConceptInfo cInfo{};
        const OgmrStatus st = ogmrLexiconGetConceptAt(retain.get(), index, &cInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconGetConceptAt");
        return createConceptInfoObject(env, cInfo);
    });
}

napi_value jsLexiconGetConceptInfo(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        uint32_t id = 0u;
        if (argc < 2u ||
            !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon") ||
            !getU32(env, argv[1], id, "conceptId")) {
            return nullptr;
        }
        ScopedHandleRetain<OgmrLexicon, ogmrLexiconAddRef, ogmrLexiconRelease> retain(lb->ptr);
        OgmrConceptInfo cInfo{};
        const OgmrStatus st = ogmrLexiconGetConceptInfo(retain.get(), id, &cInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconGetConceptInfo");
        return createConceptInfoObject(env, cInfo);
    });
}

napi_value jsLexiconGetConversionCount(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        if (argc < 1u || !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon")) return nullptr;
        napi_value res = nullptr;
        napi_create_uint32(env, ogmrLexiconGetConversionCount(lb->ptr), &res);
        return res;
    });
}

napi_value jsLexiconGetConversionAt(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        uint32_t index = 0u;
        if (argc < 2u ||
            !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon") ||
            !getU32(env, argv[1], index, "index")) {
            return nullptr;
        }
        OgmrConversionInfo cInfo{};
        const OgmrStatus st = ogmrLexiconGetConversionAt(lb->ptr, index, &cInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconGetConversionAt");
        return createConversionInfoObject(env, cInfo);
    });
}

napi_value jsLexiconGetConversionRoute(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 3u;
        napi_value argv[3]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        uint32_t fromId = 0u, toId = 0u;
        if (argc < 3u ||
            !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon") ||
            !getU32(env, argv[1], fromId, "fromId") ||
            !getU32(env, argv[2], toId, "toId")) {
            return nullptr;
        }
        OgmrConversionRoute route{};
        const OgmrStatus st = ogmrLexiconGetConversionRoute(lb->ptr, fromId, toId, &route);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconGetConversionRoute");
        return createConversionRouteObject(env, route);
    });
}

napi_value jsLexiconDumpJson(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        if (argc < 1u || !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon")) return nullptr;
        DumpJsonSinkBuffer buf{};
        const OgmrStatus st = ogmrLexiconDumpJson(lb->ptr, &dumpJsonSink, &buf);
        if (buf.oom) return throwOgmrError(env, OGMR_STATUS_OUT_OF_MEMORY, "ogmrLexiconDumpJson");
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrLexiconDumpJson");
        napi_value res = nullptr;
        napi_create_string_utf8(env, buf.out.data(), buf.out.size(), &res);
        return res;
    });
}

/* --- GraphBuilder (10) --- */

napi_value jsGraphBuilderCreate(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        LexiconBox* lb = nullptr;
        if (argc < 1u || !unwrapBox<LexiconBox, BoxKind::Lexicon>(env, argv[0], lb, "Lexicon")) return nullptr;
        ScopedOgmrHandle<OgmrGraphBuilder, ogmrGraphBuilderRelease> gb;
        const OgmrStatus st = ogmrGraphBuilderCreate(lb->ptr, gb.put());
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphBuilderCreate");
        return wrapOwnedBox<GraphBuilderBox>(env, gb);
    });
}

napi_value jsGraphBuilderAddNode(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBuilderBox* gb = nullptr;
        if (argc < 2u ||
            !unwrapBox<GraphBuilderBox, BoxKind::GraphBuilder>(env, argv[0], gb, "GraphBuilder")) {
            return nullptr;
        }
        napi_valuetype vt = napi_undefined;
        if (napi_typeof(env, argv[1], &vt) != napi_ok || vt != napi_object) {
            napi_throw_type_error(env, nullptr, "NodeDesc must be an object");
            return nullptr;
        }

        OgmrNodeDesc desc{};
        std::vector<double> params;
        napi_value v = nullptr;
        bool present = false;

        if (!getNamedPropOpt(env, argv[1], "measureId", v, present)) return nullptr;
        if (present && !isNullOrUndefined(env, v)) {
            if (!getU32(env, v, desc.measureId, "measureId")) return nullptr;
        }
        if (!getNamedPropOpt(env, argv[1], "conceptId", v, present)) return nullptr;
        if (present && !isNullOrUndefined(env, v)) {
            if (!getU32(env, v, desc.conceptId, "conceptId")) return nullptr;
        }
        if (!getNamedPropOpt(env, argv[1], "threshold", v, present)) return nullptr;
        if (present && !isNullOrUndefined(env, v)) {
            if (!getDouble(env, v, desc.threshold, "threshold")) return nullptr;
        }
        if (!getNamedPropOpt(env, argv[1], "leak", v, present)) return nullptr;
        if (present && !isNullOrUndefined(env, v)) {
            if (!getDouble(env, v, desc.leak, "leak")) return nullptr;
        }
        if (!getNamedPropOpt(env, argv[1], "params", v, present)) return nullptr;
        if (present && !isNullOrUndefined(env, v)) {
            if (!getDoubleList(env, v, params, "params")) return nullptr;
        }
        desc.paramCount = static_cast<uint32_t>(params.size());
        desc.params = params.empty() ? nullptr : params.data();

        OgmrNodeId nodeId = OGMR_NODE_ID_NONE;
        const OgmrStatus st = ogmrGraphBuilderAddNode(gb->ptr, &desc, &nodeId);
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrGraphBuilder, ogmrGraphBuilderGetLastError>(
                env, gb->ptr, st, "ogmrGraphBuilderAddNode", nullptr, true);
        }
        napi_value res = nullptr;
        napi_create_uint32(env, nodeId, &res);
        return res;
    });
}

napi_value jsGraphBuilderAddInstance(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBuilderBox* gb = nullptr;
        GraphBox* child = nullptr;
        if (argc < 2u ||
            !unwrapBox<GraphBuilderBox, BoxKind::GraphBuilder>(env, argv[0], gb, "GraphBuilder") ||
            !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[1], child, "Graph")) {
            return nullptr;
        }
        OgmrInstanceId instId = OGMR_INSTANCE_ID_NONE;
        const OgmrStatus st = ogmrGraphBuilderAddInstance(gb->ptr, child->ptr, &instId);
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrGraphBuilder, ogmrGraphBuilderGetLastError>(
                env, gb->ptr, st, "ogmrGraphBuilderAddInstance", nullptr, true);
        }
        napi_value res = nullptr;
        napi_create_uint32(env, instId, &res);
        return res;
    });
}

napi_value jsGraphBuilderGetInstanceNode(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 3u;
        napi_value argv[3]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBuilderBox* gb = nullptr;
        uint32_t instanceId = 0u, graphNodeId = 0u;
        if (argc < 3u ||
            !unwrapBox<GraphBuilderBox, BoxKind::GraphBuilder>(env, argv[0], gb, "GraphBuilder") ||
            !getU32(env, argv[1], instanceId, "instanceId") ||
            !getU32(env, argv[2], graphNodeId, "graphNodeId")) {
            return nullptr;
        }
        OgmrNodeId nodeId = OGMR_NODE_ID_NONE;
        const OgmrStatus st = ogmrGraphBuilderGetInstanceNode(gb->ptr, instanceId, graphNodeId, &nodeId);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphBuilderGetInstanceNode");
        napi_value res = nullptr;
        napi_create_uint32(env, nodeId, &res);
        return res;
    });
}

napi_value jsGraphBuilderAddChannel(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBuilderBox* gb = nullptr;
        if (argc < 2u ||
            !unwrapBox<GraphBuilderBox, BoxKind::GraphBuilder>(env, argv[0], gb, "GraphBuilder")) {
            return nullptr;
        }
        napi_valuetype vt = napi_undefined;
        if (napi_typeof(env, argv[1], &vt) != napi_ok || vt != napi_object) {
            napi_throw_type_error(env, nullptr, "ChannelDesc must be an object");
            return nullptr;
        }

        OgmrChannelDesc desc{};
        desc.exitKind = OGMR_EXIT_KIND_NONE;
        desc.weight = 1.0;
        desc.bandwidth = kInf;

        napi_value v = nullptr;
        bool present = false;
        if (!getNamedPropOpt(env, argv[1], "fromNodeId", v, present)) return nullptr;
        if (!present) {
            napi_throw_type_error(env, nullptr, "ChannelDesc.fromNodeId is required");
            return nullptr;
        }
        if (!getU32(env, v, desc.fromNodeId, "fromNodeId")) return nullptr;

        if (!getNamedPropOpt(env, argv[1], "toNodeId", v, present)) return nullptr;
        if (!present) {
            napi_throw_type_error(env, nullptr, "ChannelDesc.toNodeId is required");
            return nullptr;
        }
        if (!getU32(env, v, desc.toNodeId, "toNodeId")) return nullptr;

        if (!getNamedPropOpt(env, argv[1], "exitKind", v, present)) return nullptr;
        if (present && !isNullOrUndefined(env, v)) {
            uint32_t rawExit = 0u;
            if (!getU32(env, v, rawExit, "exitKind")) return nullptr;
            static_assert(sizeof(desc.exitKind) == sizeof(uint32_t), "OgmrExitKind must be 32-bit");
            std::memcpy(&desc.exitKind, &rawExit, sizeof(uint32_t));
        }
        if (!getNamedPropOpt(env, argv[1], "weight", v, present)) return nullptr;
        if (present && !isNullOrUndefined(env, v)) {
            if (!getDouble(env, v, desc.weight, "weight")) return nullptr;
        }
        if (!getNamedPropOpt(env, argv[1], "bandwidth", v, present)) return nullptr;
        if (present && !isNullOrUndefined(env, v)) {
            if (!getDouble(env, v, desc.bandwidth, "bandwidth")) return nullptr;
        }

        const OgmrStatus st = ogmrGraphBuilderAddChannel(gb->ptr, &desc);
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrGraphBuilder, ogmrGraphBuilderGetLastError>(
                env, gb->ptr, st, "ogmrGraphBuilderAddChannel", nullptr, true);
        }
        return makeUndefined(env);
    });
}

napi_value jsGraphBuilderLoadJson(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 3u;
        napi_value argv[3]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBuilderBox* gb = nullptr;
        std::string json;
        if (argc < 2u ||
            !unwrapBox<GraphBuilderBox, BoxKind::GraphBuilder>(env, argv[0], gb, "GraphBuilder") ||
            !getUtf8(env, argv[1], json, "json")) {
            return nullptr;
        }

        std::vector<std::string> graphNames;
        ScopedHandleVector<OgmrGraph, ogmrGraphRelease> retainedGraphs;
        if (argc >= 3u && !isNullOrUndefined(env, argv[2])) {
            bool isArr = false;
            if (napi_is_array(env, argv[2], &isArr) != napi_ok || !isArr) {
                napi_throw_type_error(env, nullptr, "graphs must be an array of { name, graph }");
                return nullptr;
            }
            uint32_t len = 0u;
            if (napi_get_array_length(env, argv[2], &len) != napi_ok) return nullptr;
            for (uint32_t i = 0u; i < len; ++i) {
                napi_value elem = nullptr;
                if (napi_get_element(env, argv[2], i, &elem) != napi_ok) return nullptr;
                napi_valuetype evt = napi_undefined;
                if (napi_typeof(env, elem, &evt) != napi_ok || evt != napi_object) {
                    napi_throw_type_error(env, nullptr, "graphs[i] must be an object { name, graph }");
                    return nullptr;
                }
                napi_value vName = nullptr, vGraph = nullptr;
                bool hasName = false, hasGraph = false;
                if (!getNamedPropOpt(env, elem, "name", vName, hasName)) return nullptr;
                if (!hasName) {
                    napi_throw_type_error(env, nullptr, "graphs[i].name is required");
                    return nullptr;
                }
                std::string graphName;
                if (!getUtf8(env, vName, graphName, "graphs[i].name")) return nullptr;

                GraphBox* graphBox = nullptr;
                if (!getNamedPropOpt(env, elem, "graph", vGraph, hasGraph)) return nullptr;
                if (!hasGraph) {
                    napi_throw_type_error(env, nullptr, "graphs[i].graph is required");
                    return nullptr;
                }
                if (!unwrapBox<GraphBox, BoxKind::Graph>(env, vGraph, graphBox, "Graph")) return nullptr;

                ScopedOgmrHandle<OgmrGraph, ogmrGraphRelease> graphGuard;
                if (graphBox->ptr) {
                    ogmrGraphAddRef(graphBox->ptr);
                    graphGuard.reset(graphBox->ptr);
                }
                graphNames.push_back(std::move(graphName));
                retainedGraphs.handles.push_back(graphGuard.get());
                graphGuard.release();
            }
        }

        std::vector<OgmrNamedGraph> named(graphNames.size());
        for (size_t i = 0u; i < graphNames.size(); ++i) {
            named[i].name = toStringView(graphNames[i]);
            named[i].graph = retainedGraphs.handles[i];
        }

        OgmrJsonError err{};
        const OgmrStatus st = ogmrGraphBuilderLoadJson(
            gb->ptr, static_cast<uint32_t>(named.size()),
            named.empty() ? nullptr : named.data(), toStringView(json), &err);
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrGraphBuilder, ogmrGraphBuilderGetLastError>(
                env, gb->ptr, st, "ogmrGraphBuilderLoadJson", &err);
        }
        return makeUndefined(env);
    });
}

napi_value jsGraphBuilderClear(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBuilderBox* gb = nullptr;
        if (argc < 1u ||
            !unwrapBox<GraphBuilderBox, BoxKind::GraphBuilder>(env, argv[0], gb, "GraphBuilder")) {
            return nullptr;
        }
        const OgmrStatus st = ogmrGraphBuilderClear(gb->ptr);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphBuilderClear");
        return makeUndefined(env);
    });
}

napi_value jsGraphBuilderBuild(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBuilderBox* gb = nullptr;
        if (argc < 1u ||
            !unwrapBox<GraphBuilderBox, BoxKind::GraphBuilder>(env, argv[0], gb, "GraphBuilder")) {
            return nullptr;
        }
        ScopedOgmrHandle<OgmrGraph, ogmrGraphRelease> graph;
        const OgmrStatus st = ogmrGraphBuilderBuild(gb->ptr, graph.put());
        if (st != OGMR_STATUS_OK) {
            return throwBuilderError<OgmrGraphBuilder, ogmrGraphBuilderGetLastError>(
                env, gb->ptr, st, "ogmrGraphBuilderBuild");
        }
        return wrapSharedBox<GraphBox>(env, graph);
    });
}

napi_value jsGraphBuilderGetLastError(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBuilderBox* gb = nullptr;
        if (argc < 1u ||
            !unwrapBox<GraphBuilderBox, BoxKind::GraphBuilder>(env, argv[0], gb, "GraphBuilder")) {
            return nullptr;
        }
        OgmrValidationError err{};
        const OgmrStatus st = ogmrGraphBuilderGetLastError(gb->ptr, &err);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphBuilderGetLastError");
        return createValidationErrorObject(env, err);
    });
}

napi_value jsGraphBuilderRelease(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBuilderBox* gb = nullptr;
        if (argc < 1u ||
            !unwrapBox<GraphBuilderBox, BoxKind::GraphBuilder>(env, argv[0], gb, "GraphBuilder")) {
            return nullptr;
        }
        gb->release();
        return makeUndefined(env);
    });
}

/* --- Graph (13) --- */

napi_value jsGraphAddRef(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        if (argc < 1u || !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph")) return nullptr;
        g->addRef();
        return makeUndefined(env);
    });
}

napi_value jsGraphRelease(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        if (argc < 1u || !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph")) return nullptr;
        g->releaseOne();
        return makeUndefined(env);
    });
}

napi_value jsGraphGetNodeCount(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        if (argc < 1u || !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph")) return nullptr;
        napi_value res = nullptr;
        napi_create_uint32(env, ogmrGraphGetNodeCount(g->ptr), &res);
        return res;
    });
}

napi_value jsGraphGetNodeAt(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        uint32_t index = 0u;
        if (argc < 2u ||
            !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph") ||
            !getU32(env, argv[1], index, "index")) {
            return nullptr;
        }
        ScopedHandleRetain<OgmrGraph, ogmrGraphAddRef, ogmrGraphRelease> retain(g->ptr);
        OgmrNodeInfo nInfo{};
        const OgmrStatus st = ogmrGraphGetNodeAt(retain.get(), index, &nInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphGetNodeAt");
        return createNodeInfoObject(env, nInfo);
    });
}

napi_value jsGraphGetNodeInfo(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        uint32_t nodeId = 0u;
        if (argc < 2u ||
            !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph") ||
            !getU32(env, argv[1], nodeId, "nodeId")) {
            return nullptr;
        }
        ScopedHandleRetain<OgmrGraph, ogmrGraphAddRef, ogmrGraphRelease> retain(g->ptr);
        OgmrNodeInfo nInfo{};
        const OgmrStatus st = ogmrGraphGetNodeInfo(retain.get(), nodeId, &nInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphGetNodeInfo");
        return createNodeInfoObject(env, nInfo);
    });
}

napi_value jsGraphGetChannelCount(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        if (argc < 1u || !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph")) return nullptr;
        napi_value res = nullptr;
        napi_create_uint32(env, ogmrGraphGetChannelCount(g->ptr), &res);
        return res;
    });
}

napi_value jsGraphGetChannelAt(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        uint32_t index = 0u;
        if (argc < 2u ||
            !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph") ||
            !getU32(env, argv[1], index, "index")) {
            return nullptr;
        }
        OgmrChannelInfo chInfo{};
        const OgmrStatus st = ogmrGraphGetChannelAt(g->ptr, index, &chInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphGetChannelAt");
        return createChannelInfoObject(env, chInfo);
    });
}

napi_value jsGraphGetInstanceCount(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        if (argc < 1u || !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph")) return nullptr;
        napi_value res = nullptr;
        napi_create_uint32(env, ogmrGraphGetInstanceCount(g->ptr), &res);
        return res;
    });
}

napi_value jsGraphGetInstanceAt(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        uint32_t index = 0u;
        if (argc < 2u ||
            !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph") ||
            !getU32(env, argv[1], index, "index")) {
            return nullptr;
        }
        ScopedHandleRetain<OgmrGraph, ogmrGraphAddRef, ogmrGraphRelease> retain(g->ptr);
        OgmrInstanceInfo instInfo{};
        const OgmrStatus st = ogmrGraphGetInstanceAt(retain.get(), index, &instInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphGetInstanceAt");
        return createInstanceInfoObject(env, instInfo);
    });
}

napi_value jsGraphGetInstanceInfo(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        uint32_t instanceId = 0u;
        if (argc < 2u ||
            !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph") ||
            !getU32(env, argv[1], instanceId, "instanceId")) {
            return nullptr;
        }
        ScopedHandleRetain<OgmrGraph, ogmrGraphAddRef, ogmrGraphRelease> retain(g->ptr);
        OgmrInstanceInfo instInfo{};
        const OgmrStatus st = ogmrGraphGetInstanceInfo(retain.get(), instanceId, &instInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphGetInstanceInfo");
        return createInstanceInfoObject(env, instInfo);
    });
}

napi_value jsGraphGetEntryCount(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        if (argc < 1u || !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph")) return nullptr;
        napi_value res = nullptr;
        napi_create_uint32(env, ogmrGraphGetEntryCount(g->ptr), &res);
        return res;
    });
}

napi_value jsGraphGetEntryAt(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        uint32_t index = 0u;
        if (argc < 2u ||
            !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph") ||
            !getU32(env, argv[1], index, "index")) {
            return nullptr;
        }
        OgmrGraphEntryInfo eInfo{};
        const OgmrStatus st = ogmrGraphGetEntryAt(g->ptr, index, &eInfo);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphGetEntryAt");
        return createGraphEntryInfoObject(env, eInfo);
    });
}

napi_value jsGraphDumpJson(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        if (argc < 1u || !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph")) return nullptr;
        DumpJsonSinkBuffer buf{};
        const OgmrStatus st = ogmrGraphDumpJson(g->ptr, &dumpJsonSink, &buf);
        if (buf.oom) return throwOgmrError(env, OGMR_STATUS_OUT_OF_MEMORY, "ogmrGraphDumpJson");
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrGraphDumpJson");
        napi_value res = nullptr;
        napi_create_string_utf8(env, buf.out.data(), buf.out.size(), &res);
        return res;
    });
}

/* --- AdapterBuilder (20) & Adapter (3) --- */

OgmrStatus syncGlobalInTrampolines(AdapterBuilderBox* ab) noexcept {
    if (!ab || !ab->ptr) return OGMR_STATUS_INVALID_ARGUMENT;
    const bool hasStep = (ab->globalIn.stepRef != nullptr);
    OgmrInChannelOpenFn cOpen = (hasStep || ab->globalIn.openRef != nullptr)
        ? &trampolineGlobalInOpen : nullptr;
    OgmrInChannelStepFn cStep = hasStep ? &trampolineInChannelStep : nullptr;
    OgmrInChannelCloseFn cClose = (hasStep || ab->globalIn.closeRef != nullptr)
        ? &trampolineInChannelClose : nullptr;
    OgmrStatus st = ogmrAdapterBuilderSetInChannelOpen(ab->ptr, cOpen);
    if (st != OGMR_STATUS_OK) return st;
    st = ogmrAdapterBuilderSetInChannelStep(ab->ptr, cStep);
    if (st != OGMR_STATUS_OK) return st;
    return ogmrAdapterBuilderSetInChannelClose(ab->ptr, cClose);
}

napi_value jsAdapterBuilderCreate(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        ContextBox* ctx = nullptr;
        if (argc < 1u || !unwrapBox<ContextBox, BoxKind::Context>(env, argv[0], ctx, "Context")) return nullptr;
        ScopedOgmrHandle<OgmrAdapterBuilder, ogmrAdapterBuilderRelease> ab;
        const OgmrStatus st = ogmrAdapterBuilderCreate(ctx->ptr, ab.put());
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrAdapterBuilderCreate");
        auto box = std::make_unique<AdapterBuilderBox>(nullptr);
        napi_value ext = createTrackedExternal(env, box, &finalizeAdapterBuilderBox);
        if (!ext) {
            return nullptr;
        }
        box->ptr = ab.release();
        box.release();
        return ext;
    });
}

napi_value setGlobalInCallbackHelper(napi_env env, napi_callback_info info,
                                     napi_ref JsInHandlerRefs::* refSlot,
                                     const char* opName) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        if (argc < 2u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder")) {
            return nullptr;
        }
        if (!ab->ptr) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_ARGUMENT, opName);
        }
        napi_ref newRef = nullptr;
        if (!isNullOrUndefined(env, argv[1])) {
            napi_valuetype vt = napi_undefined;
            if (napi_typeof(env, argv[1], &vt) != napi_ok || vt != napi_function) {
                std::string msg = std::string(opName) + " callback must be a function or null";
                napi_throw_type_error(env, nullptr, msg.c_str());
                return nullptr;
            }
            if (napi_create_reference(env, argv[1], 0u, &newRef) != napi_ok) return nullptr;
        }
        napi_ref oldRef = ab->globalIn.*refSlot;
        ab->globalIn.*refSlot = newRef;
        const OgmrStatus st = syncGlobalInTrampolines(ab);
        if (st != OGMR_STATUS_OK) {
            ab->globalIn.*refSlot = oldRef;
            if (newRef) napi_delete_reference(env, newRef);
            return throwOgmrError(env, st, opName);
        }
        if (oldRef) napi_delete_reference(env, oldRef);
        return makeUndefined(env);
    });
}

template <typename FnPtr, OgmrStatus (OGMR_CALL* SetFn)(OgmrAdapterBuilder, FnPtr)>
napi_value setGlobalOutCallbackHelper(napi_env env, napi_callback_info info,
                                      napi_ref JsOutHandlerRefs::* refSlot,
                                      FnPtr trampoline, const char* opName) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        if (argc < 2u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder")) {
            return nullptr;
        }
        if (isNullOrUndefined(env, argv[1])) {
            const OgmrStatus st = SetFn(ab->ptr, nullptr);
            if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, opName);
            if (ab->globalOut.*refSlot) {
                napi_delete_reference(env, ab->globalOut.*refSlot);
                ab->globalOut.*refSlot = nullptr;
            }
            return makeUndefined(env);
        }
        napi_valuetype vt = napi_undefined;
        if (napi_typeof(env, argv[1], &vt) != napi_ok || vt != napi_function) {
            std::string msg = std::string(opName) + " callback must be a function or null";
            napi_throw_type_error(env, nullptr, msg.c_str());
            return nullptr;
        }
        napi_ref newRef = nullptr;
        if (napi_create_reference(env, argv[1], 0u, &newRef) != napi_ok) return nullptr;
        const OgmrStatus st = SetFn(ab->ptr, trampoline);
        if (st != OGMR_STATUS_OK) {
            napi_delete_reference(env, newRef);
            return throwOgmrError(env, st, opName);
        }
        if (ab->globalOut.*refSlot) {
            napi_delete_reference(env, ab->globalOut.*refSlot);
        }
        ab->globalOut.*refSlot = newRef;
        return makeUndefined(env);
    });
}

template <typename FnPtr, OgmrStatus (OGMR_CALL* SetFn)(OgmrAdapterBuilder, FnPtr)>
napi_value setAdapterCallbackHelper(napi_env env, napi_callback_info info,
                                    napi_ref AdapterBuilderBox::* refSlot,
                                    FnPtr trampoline, const char* opName) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        if (argc < 2u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder")) {
            return nullptr;
        }
        if (isNullOrUndefined(env, argv[1])) {
            const OgmrStatus st = SetFn(ab->ptr, nullptr);
            if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, opName);
            if (ab->*refSlot) {
                napi_delete_reference(env, ab->*refSlot);
                ab->*refSlot = nullptr;
            }
            return makeUndefined(env);
        }
        napi_valuetype vt = napi_undefined;
        if (napi_typeof(env, argv[1], &vt) != napi_ok || vt != napi_function) {
            std::string msg = std::string(opName) + " callback must be a function or null";
            napi_throw_type_error(env, nullptr, msg.c_str());
            return nullptr;
        }
        napi_ref newRef = nullptr;
        // Weak napi_ref (initial_refcount = 0): JS AdapterBuilder holds the strong V8 reference.
        if (napi_create_reference(env, argv[1], 0u, &newRef) != napi_ok) return nullptr;
        const OgmrStatus st = SetFn(ab->ptr, trampoline);
        if (st != OGMR_STATUS_OK) {
            napi_delete_reference(env, newRef);
            return throwOgmrError(env, st, opName);
        }
        if (ab->*refSlot) {
            napi_delete_reference(env, ab->*refSlot);
        }
        ab->*refSlot = newRef;
        return makeUndefined(env);
    });
}

napi_value jsAdapterBuilderSetInChannelOpen(napi_env env, napi_callback_info info) {
    return setGlobalInCallbackHelper(
        env, info, &JsInHandlerRefs::openRef, "ogmrAdapterBuilderSetInChannelOpen");
}

napi_value jsAdapterBuilderSetInChannelStep(napi_env env, napi_callback_info info) {
    return setGlobalInCallbackHelper(
        env, info, &JsInHandlerRefs::stepRef, "ogmrAdapterBuilderSetInChannelStep");
}

napi_value jsAdapterBuilderSetInChannelClose(napi_env env, napi_callback_info info) {
    return setGlobalInCallbackHelper(
        env, info, &JsInHandlerRefs::closeRef, "ogmrAdapterBuilderSetInChannelClose");
}

napi_value jsAdapterBuilderSetOutChannelOpen(napi_env env, napi_callback_info info) {
    return setGlobalOutCallbackHelper<OgmrOutChannelOpenFn, ogmrAdapterBuilderSetOutChannelOpen>(
        env, info, &JsOutHandlerRefs::openRef, &trampolineGlobalOutOpen, "ogmrAdapterBuilderSetOutChannelOpen");
}

napi_value jsAdapterBuilderSetOutChannelPulse(napi_env env, napi_callback_info info) {
    return setGlobalOutCallbackHelper<OgmrOutChannelPulseFn, ogmrAdapterBuilderSetOutChannelPulse>(
        env, info, &JsOutHandlerRefs::pulseRef, &trampolineGlobalOutPulse, "ogmrAdapterBuilderSetOutChannelPulse");
}

napi_value jsAdapterBuilderSetOutChannelStream(napi_env env, napi_callback_info info) {
    return setGlobalOutCallbackHelper<OgmrOutChannelStreamFn, ogmrAdapterBuilderSetOutChannelStream>(
        env, info, &JsOutHandlerRefs::streamRef, &trampolineGlobalOutStream, "ogmrAdapterBuilderSetOutChannelStream");
}

napi_value jsAdapterBuilderSetOutChannelClose(napi_env env, napi_callback_info info) {
    return setGlobalOutCallbackHelper<OgmrOutChannelCloseFn, ogmrAdapterBuilderSetOutChannelClose>(
        env, info, &JsOutHandlerRefs::closeRef, &trampolineOutChannelClose, "ogmrAdapterBuilderSetOutChannelClose");
}

napi_value jsAdapterBuilderSetMergeLoci(napi_env env, napi_callback_info info) {
    return setAdapterCallbackHelper<OgmrMergeLociFn, ogmrAdapterBuilderSetMergeLoci>(
        env, info, &AdapterBuilderBox::mergeRef, &trampolineGlobalMergeLoci, "ogmrAdapterBuilderSetMergeLoci");
}

napi_value jsAdapterBuilderSetDiagnostic(napi_env env, napi_callback_info info) {
    return setAdapterCallbackHelper<OgmrDiagnosticFn, ogmrAdapterBuilderSetDiagnostic>(
        env, info, &AdapterBuilderBox::diagRef, &trampolineDiagnostic, "ogmrAdapterBuilderSetDiagnostic");
}

napi_value jsAdapterBuilderSetCancelResidual(napi_env env, napi_callback_info info) {
    return setAdapterCallbackHelper<OgmrCancelResidualFn, ogmrAdapterBuilderSetCancelResidual>(
        env, info, &AdapterBuilderBox::cancelResidualRef, &trampolineCancelResidual,
        "ogmrAdapterBuilderSetCancelResidual");
}

napi_value jsAdapterBuilderSetStrictFlags(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        uint32_t strictFlags = 0u;
        if (argc < 2u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder") ||
            !getU32(env, argv[1], strictFlags, "strictFlags")) {
            return nullptr;
        }
        const OgmrStatus st = ogmrAdapterBuilderSetStrictFlags(ab->ptr, strictFlags);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrAdapterBuilderSetStrictFlags");
        ab->strictFlags = strictFlags;
        return makeUndefined(env);
    });
}

napi_value jsAdapterBuilderSetUnhandledLocusPolicy(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        uint32_t rawPolicy = 0u;
        if (argc < 2u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder") ||
            !getU32(env, argv[1], rawPolicy, "policy")) {
            return nullptr;
        }
        if (!ab->ptr ||
            (rawPolicy != static_cast<uint32_t>(OGMR_UNHANDLED_LOCUS_POLICY_REST) &&
             rawPolicy != static_cast<uint32_t>(OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE))) {
            return throwOgmrError(env, OGMR_STATUS_INVALID_ARGUMENT, "ogmrAdapterBuilderSetUnhandledLocusPolicy");
        }
        const auto policy = static_cast<OgmrUnhandledLocusPolicy>(rawPolicy);
        const OgmrStatus st = ogmrAdapterBuilderSetUnhandledLocusPolicy(ab->ptr, policy);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrAdapterBuilderSetUnhandledLocusPolicy");
        return makeUndefined(env);
    });
}

napi_value jsAdapterBuilderSetClassifyLocus(napi_env env, napi_callback_info info) {
    return setAdapterCallbackHelper<OgmrClassifyLocusFn, ogmrAdapterBuilderSetClassifyLocus>(
        env, info, &AdapterBuilderBox::classifyLocusRef, &trampolineClassifyLocus,
        "ogmrAdapterBuilderSetClassifyLocus");
}

bool getOptionalCallbackProp(napi_env env, napi_value obj, const char* propName,
                             napi_value& outFn, bool& outPresent) {
    outFn = nullptr;
    outPresent = false;
    napi_value val = nullptr;
    bool present = false;
    if (!getNamedPropOpt(env, obj, propName, val, present)) return false;
    if (!present || isNullOrUndefined(env, val)) {
        return true;
    }
    napi_valuetype vt = napi_undefined;
    if (napi_typeof(env, val, &vt) != napi_ok || vt != napi_function) {
        std::string msg = std::string(propName) + " must be a function or null";
        napi_throw_type_error(env, nullptr, msg.c_str());
        return false;
    }
    outFn = val;
    outPresent = true;
    return true;
}

struct ScopedNapiRef {
    napi_env env = nullptr;
    napi_ref ref = nullptr;
    explicit ScopedNapiRef(napi_env e, napi_ref r = nullptr) noexcept : env(e), ref(r) {}
    ~ScopedNapiRef() noexcept {
        if (ref) {
            napi_delete_reference(env, ref);
            ref = nullptr;
        }
    }
    ScopedNapiRef(const ScopedNapiRef&) = delete;
    ScopedNapiRef& operator=(const ScopedNapiRef&) = delete;
    napi_ref release() noexcept {
        napi_ref out = ref;
        ref = nullptr;
        return out;
    }
};

struct ScopedInHandlerRefs {
    napi_env env = nullptr;
    JsInHandlerRefs refs{};
    explicit ScopedInHandlerRefs(napi_env e) noexcept : env(e) {}
    ~ScopedInHandlerRefs() noexcept { refs.deleteAll(env); }
    ScopedInHandlerRefs(const ScopedInHandlerRefs&) = delete;
    ScopedInHandlerRefs& operator=(const ScopedInHandlerRefs&) = delete;
    JsInHandlerRefs release() noexcept {
        JsInHandlerRefs out = refs;
        refs = JsInHandlerRefs{};
        return out;
    }
};

struct ScopedOutHandlerRefs {
    napi_env env = nullptr;
    JsOutHandlerRefs refs{};
    explicit ScopedOutHandlerRefs(napi_env e) noexcept : env(e) {}
    ~ScopedOutHandlerRefs() noexcept { refs.deleteAll(env); }
    ScopedOutHandlerRefs(const ScopedOutHandlerRefs&) = delete;
    ScopedOutHandlerRefs& operator=(const ScopedOutHandlerRefs&) = delete;
    JsOutHandlerRefs release() noexcept {
        JsOutHandlerRefs out = refs;
        refs = JsOutHandlerRefs{};
        return out;
    }
};

napi_value jsAdapterBuilderSetInHandler(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 4u;
        napi_value argv[4]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        uint32_t locusTag = 0u;
        uint32_t measureId = 0u;
        if (argc < 4u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder") ||
            !getU32(env, argv[1], locusTag, "locusTag") ||
            !getU32(env, argv[2], measureId, "measureId")) {
            return nullptr;
        }
        const JsHandlerKey key{measureId, 0u, locusTag};

        if (isNullOrUndefined(env, argv[3])) {
            const OgmrStatus st = ogmrAdapterBuilderSetInHandler(ab->ptr, locusTag, measureId, nullptr);
            if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrAdapterBuilderSetInHandler");
            auto it = ab->inHandlers.find(key);
            if (it != ab->inHandlers.end()) {
                it->second.deleteAll(env);
                ab->inHandlers.erase(it);
            }
            return makeUndefined(env);
        }

        napi_valuetype vt = napi_undefined;
        if (napi_typeof(env, argv[3], &vt) != napi_ok || vt != napi_object) {
            napi_throw_type_error(env, nullptr, "InHandler must be an object or null");
            return nullptr;
        }

        napi_value vOpen = nullptr, vStep = nullptr, vClose = nullptr;
        bool hasOpen = false, hasStep = false, hasClose = false;
        if (!getOptionalCallbackProp(env, argv[3], "open", vOpen, hasOpen) ||
            !getOptionalCallbackProp(env, argv[3], "step", vStep, hasStep) ||
            !getOptionalCallbackProp(env, argv[3], "close", vClose, hasClose)) {
            return nullptr;
        }

        OgmrInHandler cHandler{};
        if (hasStep) {
            // Always register open/close trampolines on valid IN handlers so ExecutionBox
            // pins the handler at channel open and releases it on close even when open/close are omitted.
            cHandler.open = &trampolineSpecInOpen;
            cHandler.step = &trampolineInChannelStep;
            cHandler.close = &trampolineInChannelClose;
        } else {
            cHandler.open = hasOpen ? &trampolineSpecInOpen : nullptr;
            cHandler.step = nullptr;
            cHandler.close = hasClose ? &trampolineInChannelClose : nullptr;
        }

        ScopedInHandlerRefs newRefs(env);
        if ((hasOpen && napi_create_reference(env, vOpen, 0u, &newRefs.refs.openRef) != napi_ok) ||
            (hasStep && napi_create_reference(env, vStep, 0u, &newRefs.refs.stepRef) != napi_ok) ||
            (hasClose && napi_create_reference(env, vClose, 0u, &newRefs.refs.closeRef) != napi_ok)) {
            return nullptr;
        }

        // Stage map node allocation BEFORE mutating C11 state so commit is strictly noexcept.
        auto [it, inserted] = ab->inHandlers.try_emplace(key);

        const OgmrStatus st = ogmrAdapterBuilderSetInHandler(ab->ptr, locusTag, measureId, &cHandler);
        if (st != OGMR_STATUS_OK) {
            if (inserted) ab->inHandlers.erase(it);
            return throwOgmrError(env, st, "ogmrAdapterBuilderSetInHandler");
        }

        if (!inserted) {
            it->second.deleteAll(env);
        }
        it->second = newRefs.release();
        return makeUndefined(env);
    });
}

napi_value jsAdapterBuilderSetOutHandler(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 5u;
        napi_value argv[5]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        uint32_t locusTag = 0u;
        uint32_t measureId = 0u;
        uint32_t conceptId = 0u;
        if (argc < 5u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder") ||
            !getU32(env, argv[1], locusTag, "locusTag") ||
            !getU32(env, argv[2], measureId, "measureId") ||
            !getU32(env, argv[3], conceptId, "conceptId")) {
            return nullptr;
        }
        const JsHandlerKey key{measureId, conceptId, locusTag};

        if (isNullOrUndefined(env, argv[4])) {
            const OgmrStatus st =
                ogmrAdapterBuilderSetOutHandler(ab->ptr, locusTag, measureId, conceptId, nullptr);
            if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrAdapterBuilderSetOutHandler");
            auto it = ab->outHandlers.find(key);
            if (it != ab->outHandlers.end()) {
                it->second.deleteAll(env);
                ab->outHandlers.erase(it);
            }
            return makeUndefined(env);
        }

        napi_valuetype vt = napi_undefined;
        if (napi_typeof(env, argv[4], &vt) != napi_ok || vt != napi_object) {
            napi_throw_type_error(env, nullptr, "OutHandler must be an object or null");
            return nullptr;
        }

        napi_value vOpen = nullptr, vPulse = nullptr, vStream = nullptr, vClose = nullptr;
        bool hasOpen = false, hasPulse = false, hasStream = false, hasClose = false;
        if (!getOptionalCallbackProp(env, argv[4], "open", vOpen, hasOpen) ||
            !getOptionalCallbackProp(env, argv[4], "pulse", vPulse, hasPulse) ||
            !getOptionalCallbackProp(env, argv[4], "stream", vStream, hasStream) ||
            !getOptionalCallbackProp(env, argv[4], "close", vClose, hasClose)) {
            return nullptr;
        }

        const bool isConcept = (conceptId != OGMR_CONCEPT_ID_NONE);
        OgmrOutHandler cHandler{};
        cHandler.open = hasOpen ? &trampolineSpecOutConceptOpen : nullptr;
        cHandler.pulse = hasPulse
            ? (isConcept ? &trampolineSpecOutConceptPulse : &trampolineSpecOutNonePulse)
            : nullptr;
        cHandler.stream = hasStream
            ? (isConcept ? &trampolineSpecOutConceptStream : &trampolineSpecOutNoneStream)
            : nullptr;
        cHandler.close = hasClose ? &trampolineOutChannelClose : nullptr;

        ScopedOutHandlerRefs newRefs(env);
        if ((hasOpen && napi_create_reference(env, vOpen, 0u, &newRefs.refs.openRef) != napi_ok) ||
            (hasPulse && napi_create_reference(env, vPulse, 0u, &newRefs.refs.pulseRef) != napi_ok) ||
            (hasStream && napi_create_reference(env, vStream, 0u, &newRefs.refs.streamRef) != napi_ok) ||
            (hasClose && napi_create_reference(env, vClose, 0u, &newRefs.refs.closeRef) != napi_ok)) {
            return nullptr;
        }

        // Stage map node allocation BEFORE mutating C11 state so commit is strictly noexcept.
        auto [it, inserted] = ab->outHandlers.try_emplace(key);

        const OgmrStatus st =
            ogmrAdapterBuilderSetOutHandler(ab->ptr, locusTag, measureId, conceptId, &cHandler);
        if (st != OGMR_STATUS_OK) {
            if (inserted) ab->outHandlers.erase(it);
            return throwOgmrError(env, st, "ogmrAdapterBuilderSetOutHandler");
        }

        if (!inserted) {
            it->second.deleteAll(env);
        }
        it->second = newRefs.release();
        return makeUndefined(env);
    });
}

napi_value jsAdapterBuilderSetMergeLociForLocus(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 3u;
        napi_value argv[3]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        uint32_t locusTag = 0u;
        if (argc < 3u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder") ||
            !getU32(env, argv[1], locusTag, "locusTag")) {
            return nullptr;
        }

        if (isNullOrUndefined(env, argv[2])) {
            const OgmrStatus st = ogmrAdapterBuilderSetMergeLociForLocus(ab->ptr, locusTag, nullptr);
            if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrAdapterBuilderSetMergeLociForLocus");
            auto it = ab->mergeLociForLocus.find(locusTag);
            if (it != ab->mergeLociForLocus.end()) {
                if (it->second) napi_delete_reference(env, it->second);
                ab->mergeLociForLocus.erase(it);
            }
            return makeUndefined(env);
        }

        napi_valuetype vt = napi_undefined;
        if (napi_typeof(env, argv[2], &vt) != napi_ok || vt != napi_function) {
            napi_throw_type_error(
                env, nullptr, "ogmrAdapterBuilderSetMergeLociForLocus callback must be a function or null");
            return nullptr;
        }

        ScopedNapiRef newRef(env);
        if (napi_create_reference(env, argv[2], 0u, &newRef.ref) != napi_ok) return nullptr;

        // Stage map node allocation BEFORE mutating C11 state so commit is strictly noexcept.
        auto [it, inserted] = ab->mergeLociForLocus.try_emplace(locusTag, nullptr);

        const OgmrStatus st =
            ogmrAdapterBuilderSetMergeLociForLocus(ab->ptr, locusTag, &trampolineSpecMergeLoci);
        if (st != OGMR_STATUS_OK) {
            if (inserted) ab->mergeLociForLocus.erase(it);
            return throwOgmrError(env, st, "ogmrAdapterBuilderSetMergeLociForLocus");
        }

        if (!inserted && it->second) {
            napi_delete_reference(env, it->second);
        }
        it->second = newRef.release();
        return makeUndefined(env);
    });
}

napi_value jsAdapterBuilderClear(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        if (argc < 1u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder")) {
            return nullptr;
        }
        const OgmrStatus st = ogmrAdapterBuilderClear(ab->ptr);
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrAdapterBuilderClear");
        ab->clearRefs(env);
        return makeUndefined(env);
    });
}

bool cloneWeakRef(napi_env env, napi_ref src, napi_ref& dst) noexcept {
    dst = nullptr;
    if (!src) return true;
    napi_value val = nullptr;
    if (napi_get_reference_value(env, src, &val) != napi_ok || !val) return false;
    return napi_create_reference(env, val, 0u, &dst) == napi_ok;
}

bool cloneInHandlerRefs(napi_env env, const JsInHandlerRefs& src, JsInHandlerRefs& dst) noexcept {
    if (!cloneWeakRef(env, src.openRef, dst.openRef) ||
        !cloneWeakRef(env, src.stepRef, dst.stepRef) ||
        !cloneWeakRef(env, src.closeRef, dst.closeRef)) {
        dst.deleteAll(env);
        return false;
    }
    return true;
}

bool cloneOutHandlerRefs(napi_env env, const JsOutHandlerRefs& src, JsOutHandlerRefs& dst) noexcept {
    if (!cloneWeakRef(env, src.openRef, dst.openRef) ||
        !cloneWeakRef(env, src.pulseRef, dst.pulseRef) ||
        !cloneWeakRef(env, src.streamRef, dst.streamRef) ||
        !cloneWeakRef(env, src.closeRef, dst.closeRef)) {
        dst.deleteAll(env);
        return false;
    }
    return true;
}

napi_value jsAdapterBuilderBuild(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        if (argc < 1u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder")) {
            return nullptr;
        }
        ScopedOgmrHandle<OgmrAdapter, ogmrAdapterRelease> adapter;
        const OgmrStatus st = ogmrAdapterBuilderBuild(ab->ptr, adapter.put());
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrAdapterBuilderBuild");

        ScopedCallbacksPtr cbs(env, new JsAdapterCallbacks());
        cbs->strictFlags = ab->strictFlags;
        if (!cloneInHandlerRefs(env, ab->globalIn, cbs->globalIn) ||
            !cloneOutHandlerRefs(env, ab->globalOut, cbs->globalOut) ||
            !cloneWeakRef(env, ab->mergeRef, cbs->mergeRef) ||
            !cloneWeakRef(env, ab->diagRef, cbs->diagRef) ||
            !cloneWeakRef(env, ab->cancelResidualRef, cbs->cancelResidualRef) ||
            !cloneWeakRef(env, ab->classifyLocusRef, cbs->classifyLocusRef)) {
            return throwOgmrError(env, OGMR_STATUS_OUT_OF_MEMORY, "ogmrAdapterBuilderBuild");
        }
        cbs->inHandlers.reserve(ab->inHandlers.size());
        for (const auto& kv : ab->inHandlers) {
            auto [it, inserted] = cbs->inHandlers.try_emplace(kv.first);
            (void)inserted;
            if (!cloneInHandlerRefs(env, kv.second, it->second)) {
                return throwOgmrError(env, OGMR_STATUS_OUT_OF_MEMORY, "ogmrAdapterBuilderBuild");
            }
        }
        cbs->outHandlers.reserve(ab->outHandlers.size());
        for (const auto& kv : ab->outHandlers) {
            auto [it, inserted] = cbs->outHandlers.try_emplace(kv.first);
            (void)inserted;
            if (!cloneOutHandlerRefs(env, kv.second, it->second)) {
                return throwOgmrError(env, OGMR_STATUS_OUT_OF_MEMORY, "ogmrAdapterBuilderBuild");
            }
        }
        cbs->mergeLociForLocus.reserve(ab->mergeLociForLocus.size());
        for (const auto& kv : ab->mergeLociForLocus) {
            auto [it, inserted] = cbs->mergeLociForLocus.try_emplace(kv.first, nullptr);
            (void)inserted;
            if (!cloneWeakRef(env, kv.second, it->second)) {
                return throwOgmrError(env, OGMR_STATUS_OUT_OF_MEMORY, "ogmrAdapterBuilderBuild");
            }
        }

        auto box = std::make_unique<AdapterBox>(nullptr, nullptr);
        napi_value ext = createTrackedExternal(env, box, &finalizeAdapterBox);
        if (!ext) {
            return nullptr;
        }
        box->ptr = adapter.release();
        box->ownedRefs = box->ptr ? 1u : 0u;
        box->cbs = cbs.release();
        box.release();
        return ext;
    });
}

napi_value jsAdapterBuilderRelease(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBuilderBox* ab = nullptr;
        if (argc < 1u ||
            !unwrapBox<AdapterBuilderBox, BoxKind::AdapterBuilder>(env, argv[0], ab, "AdapterBuilder")) {
            return nullptr;
        }
        ab->release(env);
        return makeUndefined(env);
    });
}

napi_value jsAdapterAddRef(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBox* a = nullptr;
        if (argc < 1u || !unwrapBox<AdapterBox, BoxKind::Adapter>(env, argv[0], a, "Adapter")) return nullptr;
        a->addRef();
        return makeUndefined(env);
    });
}

napi_value jsAdapterValidateGraph(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBox* a = nullptr;
        GraphBox* g = nullptr;
        if (argc < 2u ||
            !unwrapBox<AdapterBox, BoxKind::Adapter>(env, argv[0], a, "Adapter") ||
            !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[1], g, "Graph")) {
            return nullptr;
        }
        OgmrValidationError valErr{};
        const OgmrStatus st = ogmrAdapterValidateGraph(a->ptr, g->ptr, &valErr);
        if (st == OGMR_STATUS_OK) {
            return makeNull(env);
        }
        if (st == OGMR_STATUS_VALIDATION_FAILED) {
            return createValidationErrorObject(env, valErr);
        }
        return throwOgmrError(env, st, "ogmrAdapterValidateGraph");
    });
}

napi_value jsAdapterRelease(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        AdapterBox* a = nullptr;
        if (argc < 1u || !unwrapBox<AdapterBox, BoxKind::Adapter>(env, argv[0], a, "Adapter")) return nullptr;
        a->releaseOne(env);
        return makeUndefined(env);
    });
}

/* --- Execution (5) --- */

napi_value jsExecutionCreate(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 3u;
        napi_value argv[3]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        GraphBox* g = nullptr;
        AdapterBox* a = nullptr;
        if (argc < 2u ||
            !unwrapBox<GraphBox, BoxKind::Graph>(env, argv[0], g, "Graph") ||
            !unwrapBox<AdapterBox, BoxKind::Adapter>(env, argv[1], a, "Adapter")) {
            return nullptr;
        }

        OgmrExecutionDesc desc{};
        desc.stepMode = OGMR_STEP_MODE_FIXED;
        const OgmrExecutionDesc* descPtr = nullptr;
        std::vector<uint8_t> initialLocusCopy;

        if (argc >= 3u && !isNullOrUndefined(env, argv[2])) {
            napi_valuetype vt = napi_undefined;
            if (napi_typeof(env, argv[2], &vt) != napi_ok || vt != napi_object) {
                napi_throw_type_error(env, nullptr, "ExecutionDesc must be an object");
                return nullptr;
            }
            napi_value v = nullptr;
            bool present = false;
            if (!getNamedPropOpt(env, argv[2], "initialLocus", v, present)) return nullptr;
            if (present && !isNullOrUndefined(env, v)) {
                OgmrBytesView view{};
                if (!getBytesView(env, v, view, "initialLocus")) return nullptr;
                if (view.size > 0u && view.data != nullptr) {
                    const auto* bytes = static_cast<const uint8_t*>(view.data);
                    initialLocusCopy.assign(bytes, bytes + view.size);
                    desc.initialLocus.data = initialLocusCopy.data();
                    desc.initialLocus.size = initialLocusCopy.size();
                } else {
                    desc.initialLocus.data = nullptr;
                    desc.initialLocus.size = 0u;
                }
            }
            if (!getNamedPropOpt(env, argv[2], "sourceTag", v, present)) return nullptr;
            if (present && !isNullOrUndefined(env, v)) {
                if (!getU64(env, v, desc.sourceTag, "sourceTag")) return nullptr;
            }
            if (!getNamedPropOpt(env, argv[2], "stepMode", v, present)) return nullptr;
            if (present && !isNullOrUndefined(env, v)) {
                uint32_t rawMode = 0u;
                if (!getU32(env, v, rawMode, "stepMode")) return nullptr;
                if (rawMode != static_cast<uint32_t>(OGMR_STEP_MODE_FIXED) &&
                    rawMode != static_cast<uint32_t>(OGMR_STEP_MODE_EXACT_SUBSTEP)) {
                    return throwOgmrError(env, OGMR_STATUS_INVALID_ARGUMENT, "ogmrExecutionCreate");
                }
                desc.stepMode = static_cast<OgmrStepMode>(rawMode);
            }
            descPtr = &desc;
        }

        ScopedOgmrHandle<OgmrExecution, ogmrExecutionRelease> exec;
        const OgmrStatus st = ogmrExecutionCreate(g->ptr, a->ptr, descPtr, exec.put());
        if (st != OGMR_STATUS_OK) {
            if (st == OGMR_STATUS_VALIDATION_FAILED) {
                OgmrValidationError valErr{};
                if (ogmrAdapterValidateGraph(a->ptr, g->ptr, &valErr) == OGMR_STATUS_VALIDATION_FAILED &&
                    valErr.code != OGMR_VALIDATION_ERROR_NONE) {
                    return throwOgmrError(env, st, "ogmrExecutionCreate", nullptr, &valErr);
                }
            }
            return throwOgmrError(env, st, "ogmrExecutionCreate");
        }

        ScopedCallbacksPtr cbs(env, nullptr);
        if (a->cbs) {
            a->cbs->addRef();
            cbs.reset(a->cbs);
        }

        auto box = std::make_unique<ExecutionBox>(nullptr, nullptr);
        napi_value ext = createTrackedExternal(env, box, &finalizeExecutionBox);
        if (!ext) {
            return nullptr;
        }
        box->ptr = exec.release();
        box->cbs = cbs.release();
        box.release();
        return ext;
    });
}

struct ActiveCallDepthGuard {
    uint32_t& depth;
    explicit ActiveCallDepthGuard(uint32_t& d) noexcept : depth(d) { ++depth; }
    ~ActiveCallDepthGuard() noexcept { --depth; }
    ActiveCallDepthGuard(const ActiveCallDepthGuard&) = delete;
    ActiveCallDepthGuard& operator=(const ActiveCallDepthGuard&) = delete;
};

napi_value jsExecutionStep(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 3u;
        napi_value argv[3]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        ExecutionBox* ex = nullptr;
        double dTau = 0.0;
        if (argc < 2u ||
            !unwrapBox<ExecutionBox, BoxKind::Execution>(env, argv[0], ex, "Execution") ||
            !getDouble(env, argv[1], dTau, "dTau")) {
            return nullptr;
        }
        napi_value worldVal = (argc >= 3u) ? argv[2] : makeUndefined(env);

        ExecutionCallContext callCtx{};
        callCtx.env = env;
        callCtx.world = worldVal;
        callCtx.cbs = ex->cbs;
        callCtx.box = ex;

        OgmrStatus st = OGMR_STATUS_OK;
        {
            ActiveCallDepthGuard depthGuard(ex->activeCallDepth);
            st = ogmrExecutionStep(ex->ptr, dTau, &callCtx);
        }

        if (callCtx.rethrowIfPending()) return nullptr;
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrExecutionStep");
        return makeUndefined(env);
    });
}

napi_value jsExecutionCancel(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 2u;
        napi_value argv[2]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        ExecutionBox* ex = nullptr;
        if (argc < 1u ||
            !unwrapBox<ExecutionBox, BoxKind::Execution>(env, argv[0], ex, "Execution")) {
            return nullptr;
        }
        napi_value worldVal = (argc >= 2u) ? argv[1] : makeUndefined(env);

        ExecutionCallContext callCtx{};
        callCtx.env = env;
        callCtx.world = worldVal;
        callCtx.cbs = ex->cbs;
        callCtx.box = ex;

        OgmrStatus st = OGMR_STATUS_OK;
        {
            ActiveCallDepthGuard depthGuard(ex->activeCallDepth);
            st = ogmrExecutionCancel(ex->ptr, &callCtx);
        }

        if (callCtx.rethrowIfPending()) return nullptr;
        if (st != OGMR_STATUS_OK) return throwOgmrError(env, st, "ogmrExecutionCancel");
        return makeUndefined(env);
    });
}

napi_value jsExecutionGetState(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        ExecutionBox* ex = nullptr;
        if (argc < 1u ||
            !unwrapBox<ExecutionBox, BoxKind::Execution>(env, argv[0], ex, "Execution")) {
            return nullptr;
        }
        napi_value res = nullptr;
        napi_create_uint32(env, static_cast<uint32_t>(ogmrExecutionGetState(ex->ptr)), &res);
        return res;
    });
}

napi_value jsExecutionRelease(napi_env env, napi_callback_info info) {
    return runNapi(env, [&]() -> napi_value {
        size_t argc = 1u;
        napi_value argv[1]{};
        if (napi_get_cb_info(env, info, &argc, argv, nullptr, nullptr) != napi_ok) return nullptr;
        ExecutionBox* ex = nullptr;
        if (argc < 1u ||
            !unwrapBox<ExecutionBox, BoxKind::Execution>(env, argv[0], ex, "Execution")) {
            return nullptr;
        }
        const bool released = ex->release(env);
        napi_value res = nullptr;
        napi_get_boolean(env, released, &res);
        return res;
    });
}

/* ========================================================================= */
/* 6. Module Entrypoint & Property Table                                     */
/* ========================================================================= */

napi_value createVersionObject(napi_env env) {
    napi_value obj = nullptr, vMaj = nullptr, vMin = nullptr, vPat = nullptr, vPack = nullptr;
    if (napi_create_object(env, &obj) != napi_ok ||
        napi_create_uint32(env, OGMR_VERSION_MAJOR, &vMaj) != napi_ok ||
        napi_create_uint32(env, OGMR_VERSION_MINOR, &vMin) != napi_ok ||
        napi_create_uint32(env, OGMR_VERSION_PATCH, &vPat) != napi_ok ||
        napi_create_uint32(env, OGMR_VERSION, &vPack) != napi_ok ||
        !setProp(env, obj, "major", vMaj) ||
        !setProp(env, obj, "minor", vMin) ||
        !setProp(env, obj, "patch", vPat) ||
        !setProp(env, obj, "packed", vPack)) {
        return nullptr;
    }
    return obj;
}

napi_property_descriptor makeMethod(const char* name, napi_callback fn) noexcept {
    return napi_property_descriptor{name, nullptr, fn, nullptr, nullptr, nullptr, napi_default_method, nullptr};
}

} // namespace

extern "C" OGMR_NODE_EXPORT int32_t node_api_module_get_api_version_v1(void) {
    return NAPI_VERSION;
}

extern "C" OGMR_NODE_EXPORT napi_value napi_register_module_v1(napi_env env, napi_value exports) {
    if (!ogmr_napi_init()) {
        const char* missing = ogmr_napi_missing_symbol();
        if (ogmr_napi_has_throw_error()) {
            std::string msg = "Failed to initialize OGMR Node-API host symbols";
            if (missing != nullptr) {
                msg += ": missing '";
                msg += missing;
                msg += "'";
            }
            napi_throw_error(env, "OGMR_NAPI_INIT", msg.c_str());
        } else {
            std::fprintf(
                stderr,
                "OGMR Node-API initialization failed: missing host symbol '%s'\n",
                missing ? missing : "<unknown>"
            );
        }
        return nullptr;
    }

    try {
        auto inst = std::make_unique<AddonInstanceData>();
        if (napi_set_instance_data(env, inst.get(), &finalizeInstanceData, nullptr) != napi_ok) {
            return nullptr;
        }
        inst.release();

        napi_value versionObj = createVersionObject(env);
        if (!versionObj || !setProp(env, exports, "version", versionObj)) {
            return nullptr;
        }

        const napi_property_descriptor props[] = {
            makeMethod("_setErrorFactory", &jsSetErrorFactory),
            // Context (3)
            makeMethod("contextCreate", &jsContextCreate),
            makeMethod("contextAddRef", &jsContextAddRef),
            makeMethod("contextRelease", &jsContextRelease),
            // LexiconBuilder (10)
            makeMethod("lexiconBuilderCreate", &jsLexiconBuilderCreate),
            makeMethod("lexiconBuilderImport", &jsLexiconBuilderImport),
            makeMethod("lexiconBuilderAddMeasure", &jsLexiconBuilderAddMeasure),
            makeMethod("lexiconBuilderAddConversion", &jsLexiconBuilderAddConversion),
            makeMethod("lexiconBuilderAddConcept", &jsLexiconBuilderAddConcept),
            makeMethod("lexiconBuilderLoadJson", &jsLexiconBuilderLoadJson),
            makeMethod("lexiconBuilderClear", &jsLexiconBuilderClear),
            makeMethod("lexiconBuilderBuild", &jsLexiconBuilderBuild),
            makeMethod("lexiconBuilderGetLastError", &jsLexiconBuilderGetLastError),
            makeMethod("lexiconBuilderRelease", &jsLexiconBuilderRelease),
            // Lexicon (14)
            makeMethod("lexiconAddRef", &jsLexiconAddRef),
            makeMethod("lexiconRelease", &jsLexiconRelease),
            makeMethod("lexiconFindMeasure", &jsLexiconFindMeasure),
            makeMethod("lexiconFindConcept", &jsLexiconFindConcept),
            makeMethod("lexiconGetMeasureCount", &jsLexiconGetMeasureCount),
            makeMethod("lexiconGetMeasureAt", &jsLexiconGetMeasureAt),
            makeMethod("lexiconGetMeasureInfo", &jsLexiconGetMeasureInfo),
            makeMethod("lexiconGetConceptCount", &jsLexiconGetConceptCount),
            makeMethod("lexiconGetConceptAt", &jsLexiconGetConceptAt),
            makeMethod("lexiconGetConceptInfo", &jsLexiconGetConceptInfo),
            makeMethod("lexiconGetConversionCount", &jsLexiconGetConversionCount),
            makeMethod("lexiconGetConversionAt", &jsLexiconGetConversionAt),
            makeMethod("lexiconGetConversionRoute", &jsLexiconGetConversionRoute),
            makeMethod("lexiconDumpJson", &jsLexiconDumpJson),
            // GraphBuilder (10)
            makeMethod("graphBuilderCreate", &jsGraphBuilderCreate),
            makeMethod("graphBuilderAddNode", &jsGraphBuilderAddNode),
            makeMethod("graphBuilderAddInstance", &jsGraphBuilderAddInstance),
            makeMethod("graphBuilderGetInstanceNode", &jsGraphBuilderGetInstanceNode),
            makeMethod("graphBuilderAddChannel", &jsGraphBuilderAddChannel),
            makeMethod("graphBuilderLoadJson", &jsGraphBuilderLoadJson),
            makeMethod("graphBuilderClear", &jsGraphBuilderClear),
            makeMethod("graphBuilderBuild", &jsGraphBuilderBuild),
            makeMethod("graphBuilderGetLastError", &jsGraphBuilderGetLastError),
            makeMethod("graphBuilderRelease", &jsGraphBuilderRelease),
            // Graph (13)
            makeMethod("graphAddRef", &jsGraphAddRef),
            makeMethod("graphRelease", &jsGraphRelease),
            makeMethod("graphGetNodeCount", &jsGraphGetNodeCount),
            makeMethod("graphGetNodeAt", &jsGraphGetNodeAt),
            makeMethod("graphGetNodeInfo", &jsGraphGetNodeInfo),
            makeMethod("graphGetChannelCount", &jsGraphGetChannelCount),
            makeMethod("graphGetChannelAt", &jsGraphGetChannelAt),
            makeMethod("graphGetInstanceCount", &jsGraphGetInstanceCount),
            makeMethod("graphGetInstanceAt", &jsGraphGetInstanceAt),
            makeMethod("graphGetInstanceInfo", &jsGraphGetInstanceInfo),
            makeMethod("graphGetEntryCount", &jsGraphGetEntryCount),
            makeMethod("graphGetEntryAt", &jsGraphGetEntryAt),
            makeMethod("graphDumpJson", &jsGraphDumpJson),
            // AdapterBuilder (20)
            makeMethod("adapterBuilderCreate", &jsAdapterBuilderCreate),
            makeMethod("adapterBuilderSetInChannelOpen", &jsAdapterBuilderSetInChannelOpen),
            makeMethod("adapterBuilderSetInChannelStep", &jsAdapterBuilderSetInChannelStep),
            makeMethod("adapterBuilderSetInChannelClose", &jsAdapterBuilderSetInChannelClose),
            makeMethod("adapterBuilderSetOutChannelOpen", &jsAdapterBuilderSetOutChannelOpen),
            makeMethod("adapterBuilderSetOutChannelPulse", &jsAdapterBuilderSetOutChannelPulse),
            makeMethod("adapterBuilderSetOutChannelStream", &jsAdapterBuilderSetOutChannelStream),
            makeMethod("adapterBuilderSetOutChannelClose", &jsAdapterBuilderSetOutChannelClose),
            makeMethod("adapterBuilderSetMergeLoci", &jsAdapterBuilderSetMergeLoci),
            makeMethod("adapterBuilderSetDiagnostic", &jsAdapterBuilderSetDiagnostic),
            makeMethod("adapterBuilderSetCancelResidual", &jsAdapterBuilderSetCancelResidual),
            makeMethod("adapterBuilderSetStrictFlags", &jsAdapterBuilderSetStrictFlags),
            makeMethod("adapterBuilderSetUnhandledLocusPolicy", &jsAdapterBuilderSetUnhandledLocusPolicy),
            makeMethod("adapterBuilderSetClassifyLocus", &jsAdapterBuilderSetClassifyLocus),
            makeMethod("adapterBuilderSetInHandler", &jsAdapterBuilderSetInHandler),
            makeMethod("adapterBuilderSetOutHandler", &jsAdapterBuilderSetOutHandler),
            makeMethod("adapterBuilderSetMergeLociForLocus", &jsAdapterBuilderSetMergeLociForLocus),
            makeMethod("adapterBuilderClear", &jsAdapterBuilderClear),
            makeMethod("adapterBuilderBuild", &jsAdapterBuilderBuild),
            makeMethod("adapterBuilderRelease", &jsAdapterBuilderRelease),
            // Adapter (3)
            makeMethod("adapterAddRef", &jsAdapterAddRef),
            makeMethod("adapterValidateGraph", &jsAdapterValidateGraph),
            makeMethod("adapterRelease", &jsAdapterRelease),
            // Execution (5)
            makeMethod("executionCreate", &jsExecutionCreate),
            makeMethod("executionStep", &jsExecutionStep),
            makeMethod("executionCancel", &jsExecutionCancel),
            makeMethod("executionGetState", &jsExecutionGetState),
            makeMethod("executionRelease", &jsExecutionRelease),
        };

        if (napi_define_properties(env, exports, sizeof(props) / sizeof(props[0]), props) != napi_ok) {
            return nullptr;
        }

        return exports;
    } catch (const std::bad_alloc&) {
        napi_throw_error(env, "OGMR_OUT_OF_MEMORY", "Out of memory initializing OGMR addon");
        return nullptr;
    } catch (...) {
        napi_throw_error(env, "OGMR_INTERNAL", "Unexpected C++ exception initializing OGMR addon");
        return nullptr;
    }
}
