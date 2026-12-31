#include "json.hpp"

#if defined(_MSC_VER)
#  pragma warning(push, 3)
#endif
#include "../third_party/yyjson/yyjson.h"
#if defined(_MSC_VER)
#  pragma warning(pop)
#endif

#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <initializer_list>
#include <limits>
#include <new>
#include <optional>
#include <string_view>
#include <utility>

namespace ogmr::detail {

namespace {

constexpr double kInf = std::numeric_limits<double>::infinity();
constexpr size_t kYyjsonAlign = 16u;
constexpr uint32_t kMaxJsonGraphDepth = 64u;

struct YyjsonBlockHeader {
    size_t totalSize;
    uint8_t pad[kYyjsonAlign - sizeof(size_t)];
};
static_assert(sizeof(YyjsonBlockHeader) == kYyjsonAlign);

void* yyAllocMalloc(void* ctx, size_t size) noexcept {
    if (size > (std::numeric_limits<size_t>::max)() - sizeof(YyjsonBlockHeader)) {
        return nullptr;
    }
    const auto& alloc = *static_cast<const AllocState*>(ctx);
    const size_t total = sizeof(YyjsonBlockHeader) + size;
    void* raw = alloc.allocate(total, kYyjsonAlign);
    if (!raw) return nullptr;
    auto* hdr = static_cast<YyjsonBlockHeader*>(raw);
    hdr->totalSize = total;
    return static_cast<void*>(hdr + 1);
}

void* yyAllocRealloc(void* ctx, void* ptr, size_t /*oldSize*/, size_t size) noexcept {
    if (!ptr) return yyAllocMalloc(ctx, size);
    if (size > (std::numeric_limits<size_t>::max)() - sizeof(YyjsonBlockHeader)) {
        return nullptr;
    }
    const auto& alloc = *static_cast<const AllocState*>(ctx);
    auto* oldHdr = static_cast<YyjsonBlockHeader*>(ptr) - 1;
    const size_t oldTotal = oldHdr->totalSize;
    const size_t newTotal = sizeof(YyjsonBlockHeader) + size;
    void* raw = alloc.reallocate(oldHdr, oldTotal, newTotal, kYyjsonAlign);
    if (!raw) return nullptr;
    auto* newHdr = static_cast<YyjsonBlockHeader*>(raw);
    newHdr->totalSize = newTotal;
    return static_cast<void*>(newHdr + 1);
}

void yyAllocFree(void* ctx, void* ptr) noexcept {
    if (!ptr) return;
    const auto& alloc = *static_cast<const AllocState*>(ctx);
    auto* hdr = static_cast<YyjsonBlockHeader*>(ptr) - 1;
    const size_t total = hdr->totalSize;
    alloc.deallocate(hdr, total, kYyjsonAlign);
}

yyjson_alc makeYyjsonAlc(const AllocState& alloc) noexcept {
    yyjson_alc alc{};
    alc.malloc = &yyAllocMalloc;
    alc.realloc = &yyAllocRealloc;
    alc.free = &yyAllocFree;
    alc.ctx = const_cast<AllocState*>(&alloc);
    return alc;
}

struct YyjsonDocGuard {
    yyjson_doc* doc = nullptr;
    YyjsonDocGuard() noexcept = default;
    explicit YyjsonDocGuard(yyjson_doc* d) noexcept : doc(d) {}
    YyjsonDocGuard(const YyjsonDocGuard&) = delete;
    YyjsonDocGuard& operator=(const YyjsonDocGuard&) = delete;
    ~YyjsonDocGuard() noexcept {
        if (doc) yyjson_doc_free(doc);
    }
};

struct YyjsonMutDocGuard {
    yyjson_mut_doc* doc = nullptr;
    YyjsonMutDocGuard() noexcept = default;
    explicit YyjsonMutDocGuard(yyjson_mut_doc* d) noexcept : doc(d) {}
    YyjsonMutDocGuard(const YyjsonMutDocGuard&) = delete;
    YyjsonMutDocGuard& operator=(const YyjsonMutDocGuard&) = delete;
    ~YyjsonMutDocGuard() noexcept { reset(); }

    void reset() noexcept {
        if (doc) {
            yyjson_mut_doc_free(doc);
            doc = nullptr;
        }
    }
};

struct YyjsonBufGuard {
    const yyjson_alc* alc = nullptr;
    char* ptr = nullptr;
    YyjsonBufGuard(const yyjson_alc* a, char* p) noexcept : alc(a), ptr(p) {}
    YyjsonBufGuard(const YyjsonBufGuard&) = delete;
    YyjsonBufGuard& operator=(const YyjsonBufGuard&) = delete;
    ~YyjsonBufGuard() noexcept {
        if (ptr && alc) alc->free(alc->ctx, ptr);
    }
};

struct LexiconSpanRefGuard {
    const OgmrLexicon* items = nullptr;
    uint32_t count = 0u;

    LexiconSpanRefGuard(const OgmrLexicon* ptr, uint32_t n) noexcept
        : items(ptr), count(n) {
        for (uint32_t i = 0u; i < count; ++i) {
            items[i]->addRef();
        }
    }
    LexiconSpanRefGuard(const LexiconSpanRefGuard&) = delete;
    LexiconSpanRefGuard& operator=(const LexiconSpanRefGuard&) = delete;
    ~LexiconSpanRefGuard() noexcept {
        for (uint32_t i = count; i-- > 0u;) {
            items[i]->release();
        }
    }
};

struct NamedGraphSpanRefGuard {
    const OgmrNamedGraph* items = nullptr;
    uint32_t count = 0u;

    NamedGraphSpanRefGuard(const OgmrNamedGraph* ptr, uint32_t n) noexcept
        : items(ptr), count(n) {
        for (uint32_t i = 0u; i < count; ++i) {
            items[i].graph->addRef();
        }
    }
    NamedGraphSpanRefGuard(const NamedGraphSpanRefGuard&) = delete;
    NamedGraphSpanRefGuard& operator=(const NamedGraphSpanRefGuard&) = delete;
    ~NamedGraphSpanRefGuard() noexcept {
        for (uint32_t i = count; i-- > 0u;) {
            items[i].graph->release();
        }
    }
};

inline void clearJsonError(OgmrJsonError* outError) noexcept {
    if (outError) *outError = OgmrJsonError{};
}

inline OgmrStatus setJsonError(OgmrJsonError* outError,
                               OgmrJsonErrorCode code,
                               size_t byteOffset = 0u,
                               uint32_t line = 1u,
                               uint32_t column = 1u,
                               OgmrStatus status = OGMR_STATUS_VALIDATION_FAILED) noexcept {
    if (outError) {
        outError->byteOffset = byteOffset;
        outError->line = line;
        outError->column = column;
        outError->code = code;
    }
    return status;
}

void computeLineCol(const char* data, size_t len, size_t offset,
                    uint32_t& outLine, uint32_t& outCol) noexcept {
    const size_t clamped = (offset < len) ? offset : len;
    uint64_t line = 1u;
    uint64_t col = 1u;
    for (size_t i = 0u; i < clamped; ++i) {
        if (data[i] == '\n') {
            ++line;
            col = 1u;
        } else {
            ++col;
        }
    }
    outLine = (line > UINT32_MAX) ? UINT32_MAX : static_cast<uint32_t>(line);
    outCol  = (col > UINT32_MAX)  ? UINT32_MAX : static_cast<uint32_t>(col);
}

bool resolveJsonView(OgmrStringView v, const char*& outData, size_t& outLen) noexcept {
    if (v.length == OGMR_STRLEN) {
        if (!v.data) return false;
        outData = v.data;
        outLen = std::strlen(v.data);
        return true;
    }
    if (v.length > 0u && !v.data) return false;
    outData = v.data;
    outLen = v.length;
    return true;
}

OgmrStatus parseJsonDocument(const char* data,
                             size_t len,
                             const yyjson_alc& alc,
                             YyjsonDocGuard& outDoc,
                             OgmrJsonError* outError) noexcept {
    if (len == 0u) {
        return setJsonError(outError, OGMR_JSON_ERROR_SYNTAX, 0u, 1u, 1u);
    }
    yyjson_read_err err{};
    outDoc.doc = yyjson_read_opts(const_cast<char*>(data), len, YYJSON_READ_NOFLAG, &alc, &err);
    if (!outDoc.doc) {
        if (err.code == YYJSON_READ_ERROR_MEMORY_ALLOCATION) {
            return OGMR_STATUS_OUT_OF_MEMORY;
        }
        const size_t pos = (err.pos <= len) ? err.pos : len;
        uint32_t line = 1u;
        uint32_t col = 1u;
        computeLineCol(data, len, pos, line, col);
        return setJsonError(outError, OGMR_JSON_ERROR_SYNTAX, pos, line, col);
    }
    return OGMR_STATUS_OK;
}

inline std::string_view getStrView(yyjson_val* v) noexcept {
    return std::string_view{yyjson_get_str(v), yyjson_get_len(v)};
}

inline const char* safeData(std::string_view sv) noexcept {
    return sv.empty() ? "" : sv.data();
}

struct FieldSlot {
    std::string_view key;
    yyjson_val** dst;
};

OgmrStatus extractObjectFields(yyjson_val* obj,
                               std::initializer_list<FieldSlot> slots,
                               OgmrJsonError* outError) noexcept {
    if (!yyjson_is_obj(obj)) {
        return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
    }
    size_t idx = 0u, max = 0u;
    yyjson_val* key = nullptr;
    yyjson_val* val = nullptr;
    yyjson_obj_foreach(obj, idx, max, key, val) {
        const std::string_view k = getStrView(key);
        bool matched = false;
        for (const auto& s : slots) {
            if (s.key == k) {
                if (*s.dst != nullptr) {
                    return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                }
                *s.dst = val;
                matched = true;
                break;
            }
        }
        if (!matched) {
            return setJsonError(outError, OGMR_JSON_ERROR_UNKNOWN_FIELD);
        }
    }
    return OGMR_STATUS_OK;
}

OgmrStatus parseNonEmptyString(yyjson_val* v, std::string_view& out, OgmrJsonError* outError) noexcept {
    if (!yyjson_is_str(v)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
    out = getStrView(v);
    if (out.empty()) return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
    return OGMR_STATUS_OK;
}

OgmrStatus parseOptionalString(yyjson_val* v, OgmrJsonError* outError) noexcept {
    return (v && !yyjson_is_str(v)) ? setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE) : OGMR_STATUS_OK;
}

OgmrStatus parseOptionalNonEmptyString(yyjson_val* v, std::string_view& out, OgmrJsonError* outError) noexcept {
    if (!v) {
        out = {};
        return OGMR_STATUS_OK;
    }
    return parseNonEmptyString(v, out, outError);
}

OgmrStatus readFiniteDouble(yyjson_val* v, double& out, OgmrJsonError* outError) noexcept {
    if (!yyjson_is_num(v)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
    const double d = yyjson_get_num(v);
    if (!std::isfinite(d)) return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
    out = d;
    return OGMR_STATUS_OK;
}

OgmrStatus readNullableDouble(yyjson_val* v, double nullVal, double& out, OgmrJsonError* outError) noexcept {
    if (yyjson_is_null(v)) {
        out = nullVal;
        return OGMR_STATUS_OK;
    }
    return readFiniteDouble(v, out, outError);
}

OgmrStatus parseChannelProps(yyjson_val* vExit,
                             yyjson_val* vWeight,
                             yyjson_val* vBandwidth,
                             OgmrConceptId fromConceptId,
                             OgmrInstanceId fromInstanceId,
                             OgmrNodeId fromNodeId,
                             OgmrExitKind& outExit,
                             double& outWeight,
                             double& outBandwidth,
                             OgmrJsonError* outError,
                             OgmrValidationError* outValErr) noexcept {
    outExit = OGMR_EXIT_KIND_NONE;
    if (vExit) {
        if (!yyjson_is_str(vExit)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
        const std::string_view s = getStrView(vExit);
        if (s == "none") outExit = OGMR_EXIT_KIND_NONE;
        else if (s == "flow") outExit = OGMR_EXIT_KIND_FLOW;
        else if (s == "match") outExit = OGMR_EXIT_KIND_MATCH;
        else if (s == "rest") outExit = OGMR_EXIT_KIND_REST;
        else return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
    }

    outWeight = 1.0;
    if (vWeight) {
        if (OgmrStatus st = readFiniteDouble(vWeight, outWeight, outError); st != OGMR_STATUS_OK) return st;
    }
    if (!isValidChannelWeight(outWeight)) {
        return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
    }

    outBandwidth = kInf;
    if (vBandwidth) {
        if (OgmrStatus st = readNullableDouble(vBandwidth, kInf, outBandwidth, outError);
            st != OGMR_STATUS_OK) {
            return st;
        }
    }
    if (!isValidAuthoringBandwidth(outBandwidth)) {
        return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
    }
    outBandwidth = normalizeAuthoringBandwidth(outBandwidth);

    if (!isValidChannelExit(fromConceptId, outExit)) {
        if (outValErr) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND;
            err.instanceId = fromInstanceId;
            err.nodeId = fromNodeId;
            err.exitKind = outExit;
            *outValErr = err;
        }
        return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
    }
    return OGMR_STATUS_OK;
}

const char* exitKindToString(OgmrExitKind ex) noexcept {
    switch (ex) {
        case OGMR_EXIT_KIND_NONE:  return "none";
        case OGMR_EXIT_KIND_FLOW:  return "flow";
        case OGMR_EXIT_KIND_MATCH: return "match";
        case OGMR_EXIT_KIND_REST:  return "rest";
        default:                   return "none";
    }
}

template <typename NameVec>
OgmrStatus resolveLocalRef(yyjson_val* refVal,
                           size_t itemCount,
                           const NameVec& names,
                           uint32_t& outZeroIdx,
                           OgmrJsonError* outError) noexcept {
    if (yyjson_is_str(refVal)) {
        const std::string_view label = getStrView(refVal);
        if (label.empty()) return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
        for (size_t i = 0u; i < names.size(); ++i) {
            const std::string_view candidate = names[i];
            if (!candidate.empty() && candidate == label) {
                outZeroIdx = static_cast<uint32_t>(i);
                return OGMR_STATUS_OK;
            }
        }
        return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
    }
    if (yyjson_is_uint(refVal)) {
        const uint64_t u = yyjson_get_uint(refVal);
        if (u < 1u || u > itemCount) return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
        outZeroIdx = static_cast<uint32_t>(u - 1u);
        return OGMR_STATUS_OK;
    }
    if (yyjson_is_sint(refVal)) {
        const int64_t s = yyjson_get_sint(refVal);
        if (s < 0) return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
        if (s == 0 || static_cast<uint64_t>(s) > itemCount) {
            return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
        }
        outZeroIdx = static_cast<uint32_t>(s - 1);
        return OGMR_STATUS_OK;
    }
    if (yyjson_is_real(refVal)) {
        const double d = yyjson_get_real(refVal);
        if (!std::isfinite(d) || std::floor(d) != d) {
            return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
        }
        if (d < 0.0) return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
        if (d < 1.0 || d > static_cast<double>(UINT32_MAX)) {
            return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
        }
        const uint64_t u = static_cast<uint64_t>(d);
        if (u > itemCount) return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
        outZeroIdx = static_cast<uint32_t>(u - 1u);
        return OGMR_STATUS_OK;
    }
    return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
}

/* ========================================================================= */
/* Unified Recursive Graph Object Parser & Compiler (ogmr-graph/1.0.0)       */
/* ========================================================================= */

struct ExtGraphEntry {
    CoreString name;
    IntrusivePtr<OgmrGraphImpl> graph;

    explicit ExtGraphEntry(AllocState a) noexcept : name(a) {}
};

enum class SubgraphVisitState : uint8_t {
    Unvisited = 0,
    Visiting  = 1,
    Compiled  = 2
};

struct SubgraphEntry {
    std::string_view name;
    yyjson_val* jsonVal = nullptr;
    SubgraphVisitState state = SubgraphVisitState::Unvisited;
    IntrusivePtr<OgmrGraphImpl> compiled;
    uint32_t dagHeight = 0u;
};

struct ScopeFrame {
    ScopeFrame* parent = nullptr;
    CoreVec<SubgraphEntry> entries;

    ScopeFrame(AllocState a, ScopeFrame* p) noexcept : parent(p), entries(a) {}
};

OgmrStatus resolveEndpoint(yyjson_val* epVal,
                           size_t localNodeCount,
                           const CoreVec<std::string_view>& localDirectNodeNames,
                           const OgmrGraphBuilderImpl& staging,
                           const CoreVec<std::string_view>& instanceNames,
                           OgmrNodeId& outNodeId,
                           OgmrJsonError* outError) noexcept {
    outNodeId = OGMR_NODE_ID_NONE;
    if (yyjson_is_obj(epVal)) {
        yyjson_val *fInst = nullptr, *fNode = nullptr;
        if (OgmrStatus st = extractObjectFields(epVal, {
                {"instance", &fInst}, {"node", &fNode}
            }, outError); st != OGMR_STATUS_OK) {
            return st;
        }
        if (!fInst || !fNode) return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);

        uint32_t instIdx = 0u;
        if (OgmrStatus st = resolveLocalRef(fInst, staging.instances.size(),
                                            instanceNames, instIdx, outError);
            st != OGMR_STATUS_OK) {
            return st;
        }
        const auto& childGraph = *staging.instances[instIdx].graph;
        uint32_t childNodeIdx = 0u;
        if (OgmrStatus st = resolveLocalRef(fNode, childGraph.authoredNodes.size(),
                                            childGraph.localNodeNames, childNodeIdx, outError);
            st != OGMR_STATUS_OK) {
            return st;
        }
        const OgmrStatus mapSt = staging.getInstanceNode(
            static_cast<OgmrInstanceId>(instIdx + 1u),
            static_cast<OgmrNodeId>(childNodeIdx + 1u),
            outNodeId);
        if (mapSt != OGMR_STATUS_OK) {
            return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
        }
        return OGMR_STATUS_OK;
    }

    uint32_t localIdx = 0u;
    if (OgmrStatus st = resolveLocalRef(epVal, localNodeCount, localDirectNodeNames, localIdx, outError);
        st != OGMR_STATUS_OK) {
        return st;
    }
    outNodeId = static_cast<OgmrNodeId>(localIdx + 1u);
    return OGMR_STATUS_OK;
}

OgmrStatus compileGraphObject(yyjson_val* obj,
                              bool isRoot,
                              uint32_t depth,
                              ScopeFrame* parentScope,
                              const CoreVec<ExtGraphEntry>& extGraphs,
                              const IntrusivePtr<OgmrLexiconImpl>& lexiconPtr,
                              size_t rootEdgeLimit,
                              AllocState alloc,
                              OgmrGraphBuilderImpl& outStaging,
                              IntrusivePtr<OgmrGraphImpl>& outCompiled,
                              uint32_t& outDagHeight,
                              OgmrJsonError* outError,
                              OgmrValidationError* outValErr);

OgmrStatus compileGraphObjectImpl(yyjson_val* obj,
                                  bool isRoot,
                                  uint32_t depth,
                                  ScopeFrame* parentScope,
                                  const CoreVec<ExtGraphEntry>& extGraphs,
                                  const IntrusivePtr<OgmrLexiconImpl>& lexiconPtr,
                                  size_t rootEdgeLimit,
                                  AllocState alloc,
                                  OgmrGraphBuilderImpl& outStaging,
                                  IntrusivePtr<OgmrGraphImpl>& outCompiled,
                                  uint32_t& outDagHeight,
                                  OgmrJsonError* outError,
                                  OgmrValidationError* outValErr) {
    if (outValErr) *outValErr = OgmrValidationError{};
    outDagHeight = 0u;
    if (depth > kMaxJsonGraphDepth) {
        return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
    }

    yyjson_val *vFormat = nullptr, *vId = nullptr, *vDoc = nullptr, *vLexicon = nullptr;
    yyjson_val *vSubgraphs = nullptr, *vNodes = nullptr, *vInstances = nullptr, *vChannels = nullptr;
    if (OgmrStatus st = extractObjectFields(obj, {
            {"format", &vFormat}, {"id", &vId}, {"doc", &vDoc}, {"lexicon", &vLexicon},
            {"subgraphs", &vSubgraphs}, {"nodes", &vNodes},
            {"instances", &vInstances}, {"channels", &vChannels}
        }, outError); st != OGMR_STATUS_OK) {
        return st;
    }

    if (isRoot && !vFormat) {
        return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);
    }
    if (vFormat) {
        std::string_view fmtStr;
        if (OgmrStatus st = parseNonEmptyString(vFormat, fmtStr, outError); st != OGMR_STATUS_OK) return st;
        if (fmtStr != "ogmr-graph/1.0.0") return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
    }
    std::string_view idStr, lexStr;
    if (OgmrStatus st = parseOptionalNonEmptyString(vId, idStr, outError); st != OGMR_STATUS_OK) return st;
    if (OgmrStatus st = parseOptionalString(vDoc, outError); st != OGMR_STATUS_OK) return st;
    if (OgmrStatus st = parseOptionalNonEmptyString(vLexicon, lexStr, outError); st != OGMR_STATUS_OK) return st;

    if (vSubgraphs && !yyjson_is_obj(vSubgraphs)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
    if (vNodes && !yyjson_is_arr(vNodes)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
    if (vInstances && !yyjson_is_arr(vInstances)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
    if (vChannels && !yyjson_is_arr(vChannels)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);

    ScopeFrame myScope(alloc, parentScope);
    size_t idx = 0u, max = 0u;
    if (vSubgraphs) {
        myScope.entries.reserve(yyjson_obj_size(vSubgraphs));
        yyjson_val* key = nullptr;
        yyjson_val* val = nullptr;
        yyjson_obj_foreach(vSubgraphs, idx, max, key, val) {
            const std::string_view subName = getStrView(key);
            if (subName.empty()) return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
            if (isRoot) {
                for (const auto& ext : extGraphs) {
                    if (std::string_view{ext.name} == subName) {
                        return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                    }
                }
            }
            for (const auto& existing : myScope.entries) {
                if (existing.name == subName) {
                    return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                }
            }
            myScope.entries.push_back(SubgraphEntry{subName, val, SubgraphVisitState::Unvisited, {}, 0u});
        }
    }

    uint32_t myDagHeight = 0u;

    // Validate and compile ALL declared inline subgraphs in this scope (even if unreferenced here).
    for (size_t si = 0u; si < myScope.entries.size(); ++si) {
        auto& entry = myScope.entries[si];
        if (entry.state == SubgraphVisitState::Unvisited) {
            if (depth >= kMaxJsonGraphDepth) {
                return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
            }
            entry.state = SubgraphVisitState::Visiting;
            OgmrGraphBuilderImpl subStaging(alloc, lexiconPtr);
            IntrusivePtr<OgmrGraphImpl> compiledSub;
            uint32_t subHeight = 0u;
            OgmrStatus st = compileGraphObject(
                entry.jsonVal, /*isRoot=*/false, depth + 1u, &myScope,
                extGraphs, lexiconPtr, UINT32_MAX, alloc,
                subStaging, compiledSub, subHeight, outError, outValErr);
            if (st != OGMR_STATUS_OK) return st;
            entry.compiled = std::move(compiledSub);
            entry.dagHeight = subHeight;
            entry.state = SubgraphVisitState::Compiled;
        }
        if (entry.state == SubgraphVisitState::Compiled) {
            if (entry.dagHeight >= kMaxJsonGraphDepth ||
                depth + 1u + entry.dagHeight > kMaxJsonGraphDepth) {
                return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
            }
            if (1u + entry.dagHeight > myDagHeight) {
                myDagHeight = 1u + entry.dagHeight;
            }
        }
    }

    const auto& lexicon = *lexiconPtr;
    outStaging.clear();
    outStaging.edgeLimit = isRoot ? rootEdgeLimit : UINT32_MAX;

    // 1. Stage direct local nodes[0..L-1] -> unified IDs 1..L (instanceId == 0).
    CoreVec<std::string_view> localDirectNodeNames(alloc);
    if (vNodes) {
        const size_t nodeCount = yyjson_arr_size(vNodes);
        if (nodeCount > UINT32_MAX) return OGMR_STATUS_OUT_OF_MEMORY;
        localDirectNodeNames.reserve(nodeCount);
        CoreVec<double> paramBuf(alloc);

        yyjson_val* nv = nullptr;
        yyjson_arr_foreach(vNodes, idx, max, nv) {
            yyjson_val *fName = nullptr, *fMeasure = nullptr, *fConcept = nullptr;
            yyjson_val *fThreshold = nullptr, *fLeak = nullptr, *fParams = nullptr;
            if (OgmrStatus st = extractObjectFields(nv, {
                    {"name", &fName}, {"measure", &fMeasure}, {"concept", &fConcept},
                    {"threshold", &fThreshold}, {"leak", &fLeak}, {"params", &fParams}
                }, outError); st != OGMR_STATUS_OK) {
                return st;
            }

            std::string_view localName;
            if (OgmrStatus st = parseOptionalNonEmptyString(fName, localName, outError); st != OGMR_STATUS_OK) {
                return st;
            }
            if (!localName.empty()) {
                for (const std::string_view existing : localDirectNodeNames) {
                    if (!existing.empty() && existing == localName) {
                        return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                    }
                }
            }

            double threshold = 0.0;
            double leak = 0.0;
            if (fThreshold) {
                if (OgmrStatus st = readFiniteDouble(fThreshold, threshold, outError); st != OGMR_STATUS_OK) return st;
            }
            if (fLeak) {
                if (OgmrStatus st = readFiniteDouble(fLeak, leak, outError); st != OGMR_STATUS_OK) return st;
            }
            if (!isValidNodeBasic(threshold, leak)) {
                return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
            }

            OgmrConceptId conceptId = OGMR_CONCEPT_ID_NONE;
            const ConceptDef* conceptDef = nullptr;
            if (fConcept && !yyjson_is_null(fConcept)) {
                std::string_view cName;
                if (OgmrStatus st = parseNonEmptyString(fConcept, cName, outError); st != OGMR_STATUS_OK) return st;
                if (lexicon.findConcept(cName, conceptId) != OGMR_STATUS_OK) {
                    if (outValErr) {
                        OgmrValidationError err{};
                        err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT;
                        err.nodeId = static_cast<OgmrNodeId>(idx + 1u);
                        *outValErr = err;
                    }
                    return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
                }
                const auto cIdx = lexicon.findConceptIdx(conceptId);
                if (!cIdx) {
                    if (outValErr) {
                        OgmrValidationError err{};
                        err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT;
                        err.nodeId = static_cast<OgmrNodeId>(idx + 1u);
                        err.conceptId = conceptId;
                        *outValErr = err;
                    }
                    return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
                }
                conceptDef = &lexicon.concepts[*cIdx];
            }

            OgmrMeasureId measureId = OGMR_MEASURE_ID_NONE;
            if (fMeasure && !yyjson_is_null(fMeasure)) {
                std::string_view mName;
                if (OgmrStatus st = parseNonEmptyString(fMeasure, mName, outError); st != OGMR_STATUS_OK) return st;
                if (lexicon.findMeasure(mName, measureId) != OGMR_STATUS_OK) {
                    return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
                }
                if (conceptDef && !conceptDef->acceptsMeasure(measureId)) {
                    if (outValErr) {
                        OgmrValidationError err{};
                        err.code = OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE;
                        err.nodeId = static_cast<OgmrNodeId>(idx + 1u);
                        err.measureId = measureId;
                        err.conceptId = conceptId;
                        *outValErr = err;
                    }
                    return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
                }
            } else {
                measureId = conceptDef ? conceptDef->uniqueMeasure() : OGMR_MEASURE_ID_NONE;
                if (measureId == OGMR_MEASURE_ID_NONE) {
                    if (outValErr) {
                        OgmrValidationError err{};
                        err.code = OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
                        err.nodeId = static_cast<OgmrNodeId>(idx + 1u);
                        err.conceptId = conceptId;
                        *outValErr = err;
                    }
                    return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);
                }
            }

            paramBuf.clear();
            const size_t expectedParams = conceptDef ? conceptDef->params.size() : 0u;
            if (!fParams) {
                if (expectedParams != 0u) {
                    if (outValErr) {
                        OgmrValidationError err{};
                        err.code = OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT;
                        err.nodeId = static_cast<OgmrNodeId>(idx + 1u);
                        err.conceptId = conceptId;
                        err.value = 0.0;
                        *outValErr = err;
                    }
                    return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);
                }
            } else if (yyjson_is_arr(fParams)) {
                paramBuf.reserve(yyjson_arr_size(fParams));
                size_t pIdx = 0u, pMax = 0u;
                yyjson_val* pv = nullptr;
                yyjson_arr_foreach(fParams, pIdx, pMax, pv) {
                    double vNum = 0.0;
                    if (OgmrStatus st = readFiniteDouble(pv, vNum, outError); st != OGMR_STATUS_OK) return st;
                    paramBuf.push_back(vNum);
                }
                if (paramBuf.size() != expectedParams) {
                    if (outValErr) {
                        OgmrValidationError err{};
                        err.code = OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT;
                        err.nodeId = static_cast<OgmrNodeId>(idx + 1u);
                        err.conceptId = conceptId;
                        err.value = static_cast<double>(paramBuf.size());
                        *outValErr = err;
                    }
                    return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
                }
            } else if (yyjson_is_obj(fParams)) {
                if (!conceptDef) {
                    size_t pIdx = 0u, pMax = 0u;
                    yyjson_val* pk = nullptr;
                    yyjson_val* pv = nullptr;
                    yyjson_obj_foreach(fParams, pIdx, pMax, pk, pv) {
                        return setJsonError(outError, getStrView(pk).empty()
                                                          ? OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE
                                                          : OGMR_JSON_ERROR_UNKNOWN_FIELD);
                    }
                } else {
                    CoreVec<uint8_t> seen(expectedParams, 0u, alloc);
                    size_t seenCount = 0u;
                    paramBuf.assign(expectedParams, 0.0);
                    size_t pIdx = 0u, pMax = 0u;
                    yyjson_val* pk = nullptr;
                    yyjson_val* pv = nullptr;
                    yyjson_obj_foreach(fParams, pIdx, pMax, pk, pv) {
                        const std::string_view pKey = getStrView(pk);
                        if (pKey.empty()) return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
                        std::optional<size_t> slot;
                        for (size_t pi = 0u; pi < expectedParams; ++pi) {
                            const std::string_view defName = conceptDef->params[pi].name;
                            if (!defName.empty() && defName == pKey) {
                                slot = pi;
                                break;
                            }
                        }
                        if (!slot) return setJsonError(outError, OGMR_JSON_ERROR_UNKNOWN_FIELD);
                        if (seen[*slot] != 0u) return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                        double vNum = 0.0;
                        if (OgmrStatus st = readFiniteDouble(pv, vNum, outError); st != OGMR_STATUS_OK) return st;
                        seen[*slot] = 1u;
                        ++seenCount;
                        paramBuf[*slot] = vNum;
                    }
                    for (size_t pi = 0u; pi < expectedParams; ++pi) {
                        if (seen[pi] == 0u) {
                            if (outValErr) {
                                OgmrValidationError err{};
                                err.code = OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT;
                                err.nodeId = static_cast<OgmrNodeId>(idx + 1u);
                                err.conceptId = conceptId;
                                err.value = static_cast<double>(seenCount);
                                *outValErr = err;
                            }
                            return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);
                        }
                    }
                }
            } else {
                return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
            }

            OgmrNodeDesc ndDesc{};
            ndDesc.measureId  = measureId;
            ndDesc.conceptId  = conceptId;
            ndDesc.threshold  = threshold;
            ndDesc.leak       = leak;
            ndDesc.paramCount = static_cast<uint32_t>(paramBuf.size());
            ndDesc.params     = paramBuf.empty() ? nullptr : paramBuf.data();
            OgmrNodeId addedNodeId = OGMR_NODE_ID_NONE;
            const OgmrStatus addNodeSt = outStaging.addNode(ndDesc, addedNodeId);
            if (addNodeSt != OGMR_STATUS_OK) {
                if (outValErr && outStaging.lastError.code != OGMR_VALIDATION_ERROR_NONE) {
                    *outValErr = outStaging.lastError;
                }
                if (addNodeSt == OGMR_STATUS_OUT_OF_MEMORY) return OGMR_STATUS_OUT_OF_MEMORY;
                return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
            }
            if (!localName.empty()) {
                outStaging.localNodeNames.back().assign(localName);
            }
            localDirectNodeNames.push_back(localName);
        }
    }
    const size_t localNodeCount = localDirectNodeNames.size();

    // 2. Stage child graph instances[0..K-1] via lexical-scope + external graph lookup.
    CoreVec<std::string_view> instanceNames(alloc);
    if (vInstances) {
        const size_t instCount = yyjson_arr_size(vInstances);
        if (instCount > UINT32_MAX) return OGMR_STATUS_OUT_OF_MEMORY;
        instanceNames.reserve(instCount);

        yyjson_val* iv = nullptr;
        yyjson_arr_foreach(vInstances, idx, max, iv) {
            yyjson_val *fGraph = nullptr, *fName = nullptr;
            if (OgmrStatus st = extractObjectFields(iv, {{"graph", &fGraph}, {"name", &fName}}, outError);
                st != OGMR_STATUS_OK) {
                return st;
            }
            if (!fGraph) return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);
            std::string_view graphRef, instName;
            if (OgmrStatus st = parseNonEmptyString(fGraph, graphRef, outError); st != OGMR_STATUS_OK) return st;
            if (OgmrStatus st = parseOptionalNonEmptyString(fName, instName, outError); st != OGMR_STATUS_OK) {
                return st;
            }
            if (!instName.empty()) {
                for (const std::string_view existing : instanceNames) {
                    if (!existing.empty() && existing == instName) {
                        return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                    }
                }
            }

            // Search lexical scopes from innermost (&myScope) outward to rootScope, then external graphs.
            IntrusivePtr<OgmrGraphImpl> childGraph;
            ScopeFrame* foundScope = nullptr;
            SubgraphEntry* foundEntry = nullptr;
            for (ScopeFrame* sc = &myScope; sc != nullptr; sc = sc->parent) {
                for (auto& e : sc->entries) {
                    if (e.name == graphRef) {
                        foundScope = sc;
                        foundEntry = &e;
                        break;
                    }
                }
                if (foundEntry) break;
            }

            if (foundEntry) {
                if (foundEntry->state == SubgraphVisitState::Visiting) {
                    return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
                }
                if (foundScope == &myScope) {
                    // Own direct subgraph was already compiled at depth + 1 above.
                    childGraph = foundEntry->compiled;
                } else {
                    if (foundEntry->state == SubgraphVisitState::Unvisited) {
                        if (depth >= kMaxJsonGraphDepth) {
                            return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
                        }
                        foundEntry->state = SubgraphVisitState::Visiting;
                        OgmrGraphBuilderImpl subStaging(alloc, lexiconPtr);
                        IntrusivePtr<OgmrGraphImpl> compiledSub;
                        uint32_t subHeight = 0u;
                        OgmrStatus st = compileGraphObject(
                            foundEntry->jsonVal, /*isRoot=*/false, depth + 1u, foundScope,
                            extGraphs, lexiconPtr, UINT32_MAX, alloc,
                            subStaging, compiledSub, subHeight, outError, outValErr);
                        if (st != OGMR_STATUS_OK) return st;
                        foundEntry->compiled = std::move(compiledSub);
                        foundEntry->dagHeight = subHeight;
                        foundEntry->state = SubgraphVisitState::Compiled;
                    }
                    if (foundEntry->dagHeight >= kMaxJsonGraphDepth ||
                        depth + 1u + foundEntry->dagHeight > kMaxJsonGraphDepth) {
                        return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
                    }
                    if (1u + foundEntry->dagHeight > myDagHeight) {
                        myDagHeight = 1u + foundEntry->dagHeight;
                    }
                    childGraph = foundEntry->compiled;
                }
            } else {
                for (const auto& ext : extGraphs) {
                    if (std::string_view{ext.name} == graphRef) {
                        childGraph = ext.graph;
                        break;
                    }
                }
                if (!childGraph) {
                    return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
                }
            }

            OgmrInstanceId outInstId = OGMR_INSTANCE_ID_NONE;
            const OgmrStatus addSt = outStaging.addInstance(childGraph, outInstId);
            if (addSt != OGMR_STATUS_OK) {
                if (outValErr && outStaging.lastError.code != OGMR_VALIDATION_ERROR_NONE) {
                    *outValErr = outStaging.lastError;
                }
                if (addSt == OGMR_STATUS_NOT_FOUND) {
                    return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF, 0u, 1u, 1u,
                                        OGMR_STATUS_NOT_FOUND);
                }
                return addSt;
            }
            instanceNames.push_back(instName);
        }
    }

    // 3. Reject empty 0-node graphs.
    if (outStaging.nodes.empty()) {
        if (outValErr) {
            OgmrValidationError err{};
            err.code = OGMR_VALIDATION_ERROR_EMPTY_GRAPH;
            *outValErr = err;
        }
        return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
    }

    // 4. Parse symmetric channels connecting any local or child-instance endpoints.
    if (vChannels) {
        const size_t chCount = yyjson_arr_size(vChannels);
        if (chCount > outStaging.edgeLimit || outStaging.edges.size() > outStaging.edgeLimit - chCount) {
            return OGMR_STATUS_OUT_OF_MEMORY;
        }
        yyjson_val* cv = nullptr;
        yyjson_arr_foreach(vChannels, idx, max, cv) {
            yyjson_val *fFrom = nullptr, *fTo = nullptr, *fExit = nullptr;
            yyjson_val *fWeight = nullptr, *fBandwidth = nullptr;
            if (OgmrStatus st = extractObjectFields(cv, {
                    {"from", &fFrom}, {"to", &fTo}, {"exit", &fExit},
                    {"weight", &fWeight}, {"bandwidth", &fBandwidth}
                }, outError); st != OGMR_STATUS_OK) {
                return st;
            }
            if (!fFrom || !fTo) return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);

            OgmrNodeId fromNodeId = OGMR_NODE_ID_NONE;
            OgmrNodeId toNodeId = OGMR_NODE_ID_NONE;
            if (OgmrStatus st = resolveEndpoint(fFrom, localNodeCount, localDirectNodeNames,
                                                outStaging, instanceNames, fromNodeId, outError);
                st != OGMR_STATUS_OK) {
                return st;
            }
            if (OgmrStatus st = resolveEndpoint(fTo, localNodeCount, localDirectNodeNames,
                                                outStaging, instanceNames, toNodeId, outError);
                st != OGMR_STATUS_OK) {
                return st;
            }

            OgmrExitKind exitKind = OGMR_EXIT_KIND_NONE;
            double weight = 1.0, bandwidth = kInf;
            if (OgmrStatus st = parseChannelProps(
                    fExit, fWeight, fBandwidth,
                    outStaging.nodes[fromNodeId - 1u].conceptId,
                    outStaging.nodeOrigins[fromNodeId - 1u].instanceId,
                    fromNodeId,
                    exitKind, weight, bandwidth, outError, outValErr);
                st != OGMR_STATUS_OK) {
                return st;
            }

            const OgmrChannelDesc chDesc{fromNodeId, toNodeId, exitKind, weight, bandwidth};
            const OgmrStatus addChSt = outStaging.addChannel(chDesc);
            if (addChSt != OGMR_STATUS_OK) {
                if (outValErr && outStaging.lastError.code != OGMR_VALIDATION_ERROR_NONE) {
                    *outValErr = outStaging.lastError;
                }
                if (addChSt == OGMR_STATUS_OUT_OF_MEMORY) return OGMR_STATUS_OUT_OF_MEMORY;
                return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
            }
        }
    }

    // 5. Validate and compile graph (succeeds for both entryCount == 0 and entryCount >= 1).
    const OgmrStatus vst = outStaging.build(outCompiled);
    if (vst != OGMR_STATUS_OK) {
        if (vst == OGMR_STATUS_OUT_OF_MEMORY) return OGMR_STATUS_OUT_OF_MEMORY;
        if (outValErr) *outValErr = outStaging.lastError;
        return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
    }

    outDagHeight = myDagHeight;
    return OGMR_STATUS_OK;
}

OgmrStatus compileGraphObject(yyjson_val* obj,
                              bool isRoot,
                              uint32_t depth,
                              ScopeFrame* parentScope,
                              const CoreVec<ExtGraphEntry>& extGraphs,
                              const IntrusivePtr<OgmrLexiconImpl>& lexiconPtr,
                              size_t rootEdgeLimit,
                              AllocState alloc,
                              OgmrGraphBuilderImpl& outStaging,
                              IntrusivePtr<OgmrGraphImpl>& outCompiled,
                              uint32_t& outDagHeight,
                              OgmrJsonError* outError,
                              OgmrValidationError* outValErr) {
    const OgmrStatus st = compileGraphObjectImpl(
        obj, isRoot, depth, parentScope, extGraphs, lexiconPtr, rootEdgeLimit,
        alloc, outStaging, outCompiled, outDagHeight, outError, outValErr);
    // Inline nested subgraph errors (depth > 0) must not leak subgraph-local
    // instanceId/nodeId coordinates into root builder.lastError (which uses
    // root-graph 1-based numbering).
    if (st != OGMR_STATUS_OK && depth > 0u && outValErr &&
        outValErr->code != OGMR_VALIDATION_ERROR_NONE) {
        outValErr->instanceId = OGMR_INSTANCE_ID_NONE;
        outValErr->nodeId = OGMR_NODE_ID_NONE;
    }
    return st;
}

} // namespace

/* ========================================================================= */
/* 1. Lexicon LoadJson & DumpJson                                            */
/* ========================================================================= */

OgmrStatus lexiconBuilderLoadJson(OgmrLexiconBuilderImpl& builder,
                                  uint32_t importCount,
                                  const OgmrLexicon* imports,
                                  OgmrStringView json,
                                  OgmrJsonError* outError) {
    clearJsonError(outError);
    builder.lastError = OgmrValidationError{};
    if (importCount > 0u && !imports) return OGMR_STATUS_INVALID_ARGUMENT;
    for (uint32_t i = 0u; i < importCount; ++i) {
        if (!imports[i] || imports[i]->context.get() != builder.context.get()) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
    }
    const char* jsonData = nullptr;
    size_t jsonLen = 0u;
    if (!resolveJsonView(json, jsonData, jsonLen)) return OGMR_STATUS_INVALID_ARGUMENT;

    LexiconSpanRefGuard importGuard(imports, importCount);

    try {
        const AllocState alloc = builder.alloc;
        const yyjson_alc alc = makeYyjsonAlc(alloc);

        OgmrLexiconBuilderImpl staging(alloc, builder.context);
        for (uint32_t i = 0u; i < importCount; ++i) {
            const OgmrStatus st = staging.importFrom(*imports[i]);
            if (st != OGMR_STATUS_OK) {
                if (st == OGMR_STATUS_ALREADY_EXISTS) {
                    return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME, 0u, 1u, 1u,
                                        OGMR_STATUS_ALREADY_EXISTS);
                }
                return st;
            }
        }

        YyjsonDocGuard docGuard;
        if (OgmrStatus st = parseJsonDocument(jsonData, jsonLen, alc, docGuard, outError);
            st != OGMR_STATUS_OK) {
            return st;
        }

        yyjson_val *vFormat = nullptr, *vId = nullptr, *vDoc = nullptr, *vImports = nullptr;
        yyjson_val *vMeasures = nullptr, *vConversions = nullptr, *vConcepts = nullptr;
        if (OgmrStatus st = extractObjectFields(yyjson_doc_get_root(docGuard.doc), {
                {"format", &vFormat}, {"id", &vId}, {"doc", &vDoc}, {"imports", &vImports},
                {"measures", &vMeasures}, {"conversions", &vConversions}, {"concepts", &vConcepts}
            }, outError); st != OGMR_STATUS_OK) {
            return st;
        }

        if (!vFormat) return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);
        std::string_view fmtStr, idStr;
        if (OgmrStatus st = parseNonEmptyString(vFormat, fmtStr, outError); st != OGMR_STATUS_OK) return st;
        if (fmtStr != "ogmr-lexicon/1.0.0") return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
        if (OgmrStatus st = parseOptionalNonEmptyString(vId, idStr, outError); st != OGMR_STATUS_OK) return st;
        if (OgmrStatus st = parseOptionalString(vDoc, outError); st != OGMR_STATUS_OK) return st;

        size_t idx = 0u, max = 0u;
        if (vImports) {
            if (!yyjson_is_arr(vImports)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
            CoreVec<std::string_view> impIds(alloc);
            impIds.reserve(yyjson_arr_size(vImports));
            yyjson_val* iv = nullptr;
            yyjson_arr_foreach(vImports, idx, max, iv) {
                std::string_view impName;
                if (OgmrStatus st = parseNonEmptyString(iv, impName, outError); st != OGMR_STATUS_OK) return st;
                for (const std::string_view existing : impIds) {
                    if (existing == impName) return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                }
                impIds.push_back(impName);
            }
        }

        // Phase A: validate all JSON symbols, ranges, and refs BEFORE allocating Context IDs.
        CoreVec<std::string_view> newMeasureNames(alloc);
        if (vMeasures) {
            if (!yyjson_is_arr(vMeasures)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
            newMeasureNames.reserve(yyjson_arr_size(vMeasures));
            yyjson_val* mv = nullptr;
            yyjson_arr_foreach(vMeasures, idx, max, mv) {
                yyjson_val *fName = nullptr, *fDoc = nullptr;
                if (OgmrStatus st = extractObjectFields(mv, {{"name", &fName}, {"doc", &fDoc}}, outError);
                    st != OGMR_STATUS_OK) {
                    return st;
                }
                if (!fName) return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);
                std::string_view mName;
                if (OgmrStatus st = parseNonEmptyString(fName, mName, outError); st != OGMR_STATUS_OK) return st;
                if (OgmrStatus st = parseOptionalString(fDoc, outError); st != OGMR_STATUS_OK) return st;
                if (staging.hasMeasureName(mName)) return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                for (const std::string_view existing : newMeasureNames) {
                    if (existing == mName) return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                }
                newMeasureNames.push_back(mName);
            }
        }

        struct MeasureRef {
            bool isImported = false;
            size_t index = 0u;
            bool operator==(const MeasureRef& o) const noexcept {
                return isImported == o.isImported && index == o.index;
            }
        };
        auto resolveMeasureRef = [&](std::string_view name) noexcept -> std::optional<MeasureRef> {
            for (size_t i = 0u; i < staging.measures.size(); ++i) {
                if (std::string_view{staging.measures[i].name} == name) return MeasureRef{true, i};
            }
            for (size_t i = 0u; i < newMeasureNames.size(); ++i) {
                if (newMeasureNames[i] == name) return MeasureRef{false, i};
            }
            return std::nullopt;
        };

        struct ParsedConv {
            MeasureRef from, to;
            double rate = 0.0, loss = 0.0;
        };
        CoreVec<ParsedConv> parsedConvs(alloc);
        if (vConversions) {
            if (!yyjson_is_arr(vConversions)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
            parsedConvs.reserve(yyjson_arr_size(vConversions));
            yyjson_val* cv = nullptr;
            yyjson_arr_foreach(vConversions, idx, max, cv) {
                yyjson_val *fFrom = nullptr, *fTo = nullptr, *fRate = nullptr, *fLoss = nullptr, *fDoc = nullptr;
                if (OgmrStatus st = extractObjectFields(cv, {
                        {"from", &fFrom}, {"to", &fTo}, {"rate", &fRate}, {"loss", &fLoss}, {"doc", &fDoc}
                    }, outError); st != OGMR_STATUS_OK) {
                    return st;
                }
                if (!fFrom || !fTo || !fRate) return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);
                std::string_view fromName, toName;
                if (OgmrStatus st = parseNonEmptyString(fFrom, fromName, outError); st != OGMR_STATUS_OK) return st;
                if (OgmrStatus st = parseNonEmptyString(fTo, toName, outError); st != OGMR_STATUS_OK) return st;
                if (OgmrStatus st = parseOptionalString(fDoc, outError); st != OGMR_STATUS_OK) return st;

                double rate = 0.0, loss = 0.0;
                if (OgmrStatus st = readFiniteDouble(fRate, rate, outError); st != OGMR_STATUS_OK) return st;
                if (fLoss) {
                    if (OgmrStatus st = readFiniteDouble(fLoss, loss, outError); st != OGMR_STATUS_OK) return st;
                }
                const auto fromRef = resolveMeasureRef(fromName);
                const auto toRef = resolveMeasureRef(toName);
                if (!fromRef || !toRef) return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
                if (!isValidConvEdgeParams(rate, loss)) {
                    return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
                }
                parsedConvs.push_back(ParsedConv{*fromRef, *toRef, rate, loss});
            }
        }

        struct ParsedParam {
            std::string_view name;
            OgmrRange range{};
        };
        struct ParsedConcept {
            std::string_view name;
            CoreVec<MeasureRef> allowedMeasures;
            CoreVec<ParsedParam> params;
            explicit ParsedConcept(AllocState a) : allowedMeasures(a), params(a) {}
        };
        CoreVec<ParsedConcept> parsedConcepts(alloc);
        if (vConcepts) {
            if (!yyjson_is_arr(vConcepts)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
            parsedConcepts.reserve(yyjson_arr_size(vConcepts));
            yyjson_val* cv = nullptr;
            yyjson_arr_foreach(vConcepts, idx, max, cv) {
                yyjson_val *fName = nullptr, *fAllowed = nullptr, *fParams = nullptr, *fDoc = nullptr;
                if (OgmrStatus st = extractObjectFields(cv, {
                        {"name", &fName}, {"allowedMeasures", &fAllowed}, {"params", &fParams}, {"doc", &fDoc}
                    }, outError); st != OGMR_STATUS_OK) {
                    return st;
                }
                if (!fName) return setJsonError(outError, OGMR_JSON_ERROR_MISSING_FIELD);
                std::string_view cName;
                if (OgmrStatus st = parseNonEmptyString(fName, cName, outError); st != OGMR_STATUS_OK) return st;
                if (OgmrStatus st = parseOptionalString(fDoc, outError); st != OGMR_STATUS_OK) return st;
                if (staging.hasConceptName(cName)) return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                for (const auto& existing : parsedConcepts) {
                    if (existing.name == cName) return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                }

                ParsedConcept pc(alloc);
                pc.name = cName;
                if (fAllowed) {
                    if (!yyjson_is_arr(fAllowed)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
                    pc.allowedMeasures.reserve(yyjson_arr_size(fAllowed));
                    size_t aIdx = 0u, aMax = 0u;
                    yyjson_val* av = nullptr;
                    yyjson_arr_foreach(fAllowed, aIdx, aMax, av) {
                        std::string_view amName;
                        if (OgmrStatus st = parseNonEmptyString(av, amName, outError); st != OGMR_STATUS_OK) return st;
                        const auto mRef = resolveMeasureRef(amName);
                        if (!mRef) return setJsonError(outError, OGMR_JSON_ERROR_UNRESOLVED_REF);
                        for (const auto& prev : pc.allowedMeasures) {
                            if (prev == *mRef) return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                        }
                        pc.allowedMeasures.push_back(*mRef);
                    }
                }
                if (fParams) {
                    if (!yyjson_is_arr(fParams)) return setJsonError(outError, OGMR_JSON_ERROR_SCHEMA_TYPE);
                    pc.params.reserve(yyjson_arr_size(fParams));
                    size_t pIdx = 0u, pMax = 0u;
                    yyjson_val* pv = nullptr;
                    yyjson_arr_foreach(fParams, pIdx, pMax, pv) {
                        yyjson_val *pfName = nullptr, *pfMin = nullptr, *pfMax = nullptr, *pfDoc = nullptr;
                        if (OgmrStatus st = extractObjectFields(pv, {
                                {"name", &pfName}, {"min", &pfMin}, {"max", &pfMax}, {"doc", &pfDoc}
                            }, outError); st != OGMR_STATUS_OK) {
                            return st;
                        }
                        std::string_view pName;
                        if (OgmrStatus st = parseOptionalNonEmptyString(pfName, pName, outError);
                            st != OGMR_STATUS_OK) {
                            return st;
                        }
                        if (OgmrStatus st = parseOptionalString(pfDoc, outError); st != OGMR_STATUS_OK) return st;
                        if (!pName.empty()) {
                            for (const auto& prevP : pc.params) {
                                if (!prevP.name.empty() && prevP.name == pName) {
                                    return setJsonError(outError, OGMR_JSON_ERROR_DUPLICATE_NAME);
                                }
                            }
                        }
                        OgmrRange r{-kInf, kInf};
                        if (pfMin) {
                            if (OgmrStatus st = readNullableDouble(pfMin, -kInf, r.min, outError);
                                st != OGMR_STATUS_OK) {
                                return st;
                            }
                        }
                        if (pfMax) {
                            if (OgmrStatus st = readNullableDouble(pfMax, kInf, r.max, outError);
                                st != OGMR_STATUS_OK) {
                                return st;
                            }
                        }
                        if (!isValidRange(r)) return setJsonError(outError, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
                        pc.params.push_back(ParsedParam{pName, r});
                    }
                }
                parsedConcepts.push_back(std::move(pc));
            }
        }

        // Phase B: validate Theorem 2 no-arbitrage and full lexicon compilation using
        // dense provisional IDs (1..totalMeasures, 1..totalConcepts) BEFORE mutating
        // any Context-global symbol ID counter.
        const size_t importedMeasureCount = staging.measures.size();
        const size_t importedConceptCount = staging.concepts.size();
        const size_t totalMeasures = checkedAddSize(importedMeasureCount, newMeasureNames.size());
        const size_t totalConcepts = checkedAddSize(importedConceptCount, parsedConcepts.size());
        if (totalMeasures > static_cast<size_t>(UINT32_MAX) ||
            totalConcepts > static_cast<size_t>(UINT32_MAX)) {
            return OGMR_STATUS_OUT_OF_MEMORY;
        }
        {
            OgmrLexiconBuilderImpl checkStaging(alloc, builder.context);
            checkStaging.measures.reserve(totalMeasures);
            for (size_t i = 0u; i < totalMeasures; ++i) {
                MeasureDef md(alloc);
                md.id = static_cast<OgmrMeasureId>(i + 1u);
                checkStaging.measures.push_back(std::move(md));
            }

            auto findImportedProvId = [&](OgmrMeasureId realId) noexcept -> OgmrMeasureId {
                for (size_t i = 0u; i < importedMeasureCount; ++i) {
                    if (staging.measures[i].id == realId) {
                        return static_cast<OgmrMeasureId>(i + 1u);
                    }
                }
                return OGMR_MEASURE_ID_NONE;
            };
            auto provIdOfRef = [&](const MeasureRef& r) noexcept -> OgmrMeasureId {
                return r.isImported
                    ? static_cast<OgmrMeasureId>(r.index + 1u)
                    : static_cast<OgmrMeasureId>(importedMeasureCount + r.index + 1u);
            };

            checkStaging.conversions.reserve(checkedAddSize(staging.conversions.size(), parsedConvs.size()));
            for (const auto& e : staging.conversions) {
                checkStaging.conversions.push_back(RawConvEdge{
                    findImportedProvId(e.fromId),
                    findImportedProvId(e.toId),
                    e.rate,
                    e.loss
                });
            }
            for (const auto& pc : parsedConvs) {
                checkStaging.conversions.push_back(RawConvEdge{
                    provIdOfRef(pc.from),
                    provIdOfRef(pc.to),
                    pc.rate,
                    pc.loss
                });
            }

            checkStaging.concepts.reserve(totalConcepts);
            for (size_t i = 0u; i < importedConceptCount; ++i) {
                ConceptDef cd(alloc);
                cd.id = static_cast<OgmrConceptId>(i + 1u);
                cd.allowedMeasures.reserve(staging.concepts[i].allowedMeasures.size());
                for (const OgmrMeasureId mid : staging.concepts[i].allowedMeasures) {
                    cd.allowedMeasures.push_back(findImportedProvId(mid));
                }
                checkStaging.concepts.push_back(std::move(cd));
            }
            for (size_t i = 0u; i < parsedConcepts.size(); ++i) {
                ConceptDef cd(alloc);
                cd.id = static_cast<OgmrConceptId>(importedConceptCount + i + 1u);
                cd.allowedMeasures.reserve(parsedConcepts[i].allowedMeasures.size());
                for (const auto& am : parsedConcepts[i].allowedMeasures) {
                    cd.allowedMeasures.push_back(provIdOfRef(am));
                }
                checkStaging.concepts.push_back(std::move(cd));
            }

            IntrusivePtr<OgmrLexiconImpl> validated;
            const OgmrStatus vst = checkStaging.build(validated);
            if (vst != OGMR_STATUS_OK) {
                if (vst == OGMR_STATUS_OUT_OF_MEMORY) return OGMR_STATUS_OUT_OF_MEMORY;
                OgmrValidationError err = checkStaging.lastError;
                auto realIdOfProvMeasure = [&](OgmrMeasureId provId) noexcept -> OgmrMeasureId {
                    if (provId == OGMR_MEASURE_ID_NONE) return OGMR_MEASURE_ID_NONE;
                    const size_t pi = static_cast<size_t>(provId - 1u);
                    return (pi < importedMeasureCount) ? staging.measures[pi].id : OGMR_MEASURE_ID_NONE;
                };
                err.measureId = realIdOfProvMeasure(err.measureId);
                err.toMeasureId = realIdOfProvMeasure(err.toMeasureId);
                builder.lastError = err;
                return setJsonError(outError, OGMR_JSON_ERROR_VALIDATION_FAILED);
            }
        }

        // Phase C: semantic validation succeeded; pre-allocate all final staging
        // storage and verify Context ID headroom BEFORE allocating real IDs.
        CoreVec<MeasureDef> newMeasures(alloc);
        newMeasures.reserve(newMeasureNames.size());
        for (const std::string_view mName : newMeasureNames) {
            MeasureDef md(alloc);
            md.name.assign(mName);
            newMeasures.push_back(std::move(md));
        }

        CoreVec<ConceptDef> newConcepts(alloc);
        newConcepts.reserve(parsedConcepts.size());
        for (const auto& pc : parsedConcepts) {
            ConceptDef cd(alloc);
            cd.name.assign(pc.name);
            cd.allowedMeasures.reserve(pc.allowedMeasures.size());
            cd.params.reserve(pc.params.size());
            for (const auto& pp : pc.params) {
                ParamDef pd(alloc);
                if (!pp.name.empty()) pd.name.assign(pp.name);
                pd.range = pp.range;
                cd.params.push_back(std::move(pd));
            }
            newConcepts.push_back(std::move(cd));
        }

        staging.measures.reserve(totalMeasures);
        staging.concepts.reserve(totalConcepts);
        staging.conversions.reserve(checkedAddSize(staging.conversions.size(), parsedConvs.size()));

        uint32_t measureIdStart = OGMR_MEASURE_ID_NONE;
        uint32_t conceptIdStart = OGMR_CONCEPT_ID_NONE;
        if (!builder.context->tryAllocateSymbolIdRange(
                static_cast<uint64_t>(newMeasures.size()),
                static_cast<uint64_t>(newConcepts.size()),
                measureIdStart, conceptIdStart)) {
            return OGMR_STATUS_OUT_OF_MEMORY;
        }
        for (size_t i = 0u; i < newMeasures.size(); ++i) {
            newMeasures[i].id = static_cast<OgmrMeasureId>(static_cast<uint64_t>(measureIdStart) + i);
        }
        for (size_t i = 0u; i < newConcepts.size(); ++i) {
            newConcepts[i].id = static_cast<OgmrConceptId>(static_cast<uint64_t>(conceptIdStart) + i);
        }

        auto idOfRef = [&](const MeasureRef& r) noexcept -> OgmrMeasureId {
            return r.isImported ? staging.measures[r.index].id : newMeasures[r.index].id;
        };
        for (size_t i = 0u; i < parsedConcepts.size(); ++i) {
            for (const auto& am : parsedConcepts[i].allowedMeasures) {
                newConcepts[i].allowedMeasures.push_back(idOfRef(am));
            }
        }
        for (const auto& pc : parsedConvs) {
            staging.conversions.push_back(RawConvEdge{idOfRef(pc.from), idOfRef(pc.to), pc.rate, pc.loss});
        }
        for (auto& md : newMeasures) staging.measures.push_back(std::move(md));
        for (auto& cd : newConcepts) staging.concepts.push_back(std::move(cd));

        builder.swapStaging(staging.measures, staging.concepts, staging.conversions);
        builder.lastError = OgmrValidationError{};
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
}

OgmrStatus lexiconDumpJson(const OgmrLexiconImpl& lexicon,
                           OgmrStringSinkFn sink,
                           void* userdata) {
    if (!sink) return OGMR_STATUS_INVALID_ARGUMENT;

    try {
        const AllocState alloc = lexicon.alloc;
        const yyjson_alc alc = makeYyjsonAlc(alloc);
        YyjsonMutDocGuard docGuard(yyjson_mut_doc_new(&alc));
        if (!docGuard.doc) return OGMR_STATUS_OUT_OF_MEMORY;
        yyjson_mut_doc* doc = docGuard.doc;

        yyjson_mut_val* root = yyjson_mut_obj(doc);
        if (!root) return OGMR_STATUS_OUT_OF_MEMORY;
        yyjson_mut_doc_set_root(doc, root);

        if (!yyjson_mut_obj_add_str(doc, root, "format", "ogmr-lexicon/1.0.0")) {
            return OGMR_STATUS_OUT_OF_MEMORY;
        }

        yyjson_mut_val* measuresArr = yyjson_mut_obj_add_arr(doc, root, "measures");
        if (!measuresArr) return OGMR_STATUS_OUT_OF_MEMORY;
        for (const auto& m : lexicon.measures) {
            yyjson_mut_val* mObj = yyjson_mut_arr_add_obj(doc, measuresArr);
            const std::string_view mName = m.name;
            if (!mObj || !yyjson_mut_obj_add_strn(doc, mObj, "name", safeData(mName), mName.size())) {
                return OGMR_STATUS_OUT_OF_MEMORY;
            }
        }

        yyjson_mut_val* convsArr = yyjson_mut_obj_add_arr(doc, root, "conversions");
        if (!convsArr) return OGMR_STATUS_OUT_OF_MEMORY;
        for (const auto& e : lexicon.rawConversions) {
            const auto uIdx = lexicon.findMeasureIdx(e.fromId);
            const auto vIdx = lexicon.findMeasureIdx(e.toId);
            if (!uIdx || !vIdx) return OGMR_STATUS_OUT_OF_MEMORY;
            const std::string_view fromName = lexicon.measures[*uIdx].name;
            const std::string_view toName = lexicon.measures[*vIdx].name;
            yyjson_mut_val* cObj = yyjson_mut_arr_add_obj(doc, convsArr);
            if (!cObj ||
                !yyjson_mut_obj_add_strn(doc, cObj, "from", safeData(fromName), fromName.size()) ||
                !yyjson_mut_obj_add_strn(doc, cObj, "to", safeData(toName), toName.size()) ||
                !yyjson_mut_obj_add_real(doc, cObj, "rate", e.rate) ||
                !yyjson_mut_obj_add_real(doc, cObj, "loss", e.loss)) {
                return OGMR_STATUS_OUT_OF_MEMORY;
            }
        }

        yyjson_mut_val* conceptsArr = yyjson_mut_obj_add_arr(doc, root, "concepts");
        if (!conceptsArr) return OGMR_STATUS_OUT_OF_MEMORY;
        for (const auto& c : lexicon.concepts) {
            yyjson_mut_val* cObj = yyjson_mut_arr_add_obj(doc, conceptsArr);
            const std::string_view cName = c.name;
            if (!cObj || !yyjson_mut_obj_add_strn(doc, cObj, "name", safeData(cName), cName.size())) {
                return OGMR_STATUS_OUT_OF_MEMORY;
            }
            yyjson_mut_val* amArr = yyjson_mut_obj_add_arr(doc, cObj, "allowedMeasures");
            if (!amArr) return OGMR_STATUS_OUT_OF_MEMORY;
            for (const OgmrMeasureId mid : c.allowedMeasures) {
                const auto mIdx = lexicon.findMeasureIdx(mid);
                if (!mIdx) return OGMR_STATUS_OUT_OF_MEMORY;
                const std::string_view mName = lexicon.measures[*mIdx].name;
                if (!yyjson_mut_arr_add_strn(doc, amArr, safeData(mName), mName.size())) {
                    return OGMR_STATUS_OUT_OF_MEMORY;
                }
            }
            yyjson_mut_val* pArr = yyjson_mut_obj_add_arr(doc, cObj, "params");
            if (!pArr) return OGMR_STATUS_OUT_OF_MEMORY;
            for (const auto& p : c.params) {
                yyjson_mut_val* pObj = yyjson_mut_arr_add_obj(doc, pArr);
                if (!pObj) return OGMR_STATUS_OUT_OF_MEMORY;
                if (!p.name.empty()) {
                    const std::string_view pName = p.name;
                    if (!yyjson_mut_obj_add_strn(doc, pObj, "name", safeData(pName), pName.size())) {
                        return OGMR_STATUS_OUT_OF_MEMORY;
                    }
                }
                const bool okMin = std::isinf(p.range.min)
                    ? yyjson_mut_obj_add_null(doc, pObj, "min")
                    : yyjson_mut_obj_add_real(doc, pObj, "min", p.range.min);
                const bool okMax = std::isinf(p.range.max)
                    ? yyjson_mut_obj_add_null(doc, pObj, "max")
                    : yyjson_mut_obj_add_real(doc, pObj, "max", p.range.max);
                if (!okMin || !okMax) return OGMR_STATUS_OUT_OF_MEMORY;
            }
        }

        size_t outLen = 0u;
        yyjson_write_err werr{};
        YyjsonBufGuard bufGuard(&alc, yyjson_mut_write_opts(doc, YYJSON_WRITE_NOFLAG, &alc, &outLen, &werr));
        if (!bufGuard.ptr) return OGMR_STATUS_OUT_OF_MEMORY;
        docGuard.reset();

        ActiveCallbackContextGuard ctxGuard(lexicon.context.get());
        sink(userdata, OgmrStringView{bufGuard.ptr, outLen});
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
}

/* ========================================================================= */
/* 2. Unified Graph LoadJson & DumpJson                                      */
/* ========================================================================= */

OgmrStatus graphBuilderLoadJson(OgmrGraphBuilderImpl& builder,
                                uint32_t graphCount,
                                const OgmrNamedGraph* graphs,
                                OgmrStringView json,
                                OgmrJsonError* outError) {
    clearJsonError(outError);
    builder.lastError = OgmrValidationError{};
    if (graphCount > 0u && !graphs) return OGMR_STATUS_INVALID_ARGUMENT;
    const char* jsonData = nullptr;
    size_t jsonLen = 0u;
    if (!resolveJsonView(json, jsonData, jsonLen)) return OGMR_STATUS_INVALID_ARGUMENT;

    auto viewOfValidated = [](OgmrStringView v) noexcept -> std::string_view {
        return (v.length == OGMR_STRLEN) ? std::string_view{v.data, std::strlen(v.data)}
                                         : std::string_view{v.data, v.length};
    };

    for (uint32_t i = 0u; i < graphCount; ++i) {
        std::string_view gName;
        if (!resolveNonEmptyStringView(graphs[i].name, gName)) return OGMR_STATUS_INVALID_ARGUMENT;
        if (!graphs[i].graph ||
            graphs[i].graph->lexicon->context.get() != builder.lexicon->context.get()) {
            return OGMR_STATUS_INVALID_ARGUMENT;
        }
        for (uint32_t j = 0u; j < i; ++j) {
            if (viewOfValidated(graphs[j].name) == gName) return OGMR_STATUS_INVALID_ARGUMENT;
        }
    }

    NamedGraphSpanRefGuard graphGuard(graphs, graphCount);

    try {
        const AllocState alloc = builder.alloc;
        const yyjson_alc alc = makeYyjsonAlc(alloc);

        CoreVec<ExtGraphEntry> extGraphs(alloc);
        extGraphs.reserve(graphCount);
        for (uint32_t i = 0u; i < graphCount; ++i) {
            ExtGraphEntry entry(alloc);
            entry.name.assign(viewOfValidated(graphs[i].name));
            entry.graph = IntrusivePtr<OgmrGraphImpl>(graphs[i].graph, /*addRef=*/true);
            extGraphs.push_back(std::move(entry));
        }

        YyjsonDocGuard docGuard;
        if (OgmrStatus st = parseJsonDocument(jsonData, jsonLen, alc, docGuard, outError);
            st != OGMR_STATUS_OK) {
            return st;
        }

        OgmrGraphBuilderImpl rootStaging(alloc, builder.lexicon);
        IntrusivePtr<OgmrGraphImpl> validated;
        uint32_t rootDagHeight = 0u;
        OgmrValidationError valErr{};
        const OgmrStatus st = compileGraphObject(
            yyjson_doc_get_root(docGuard.doc), /*isRoot=*/true, /*depth=*/0u, /*parentScope=*/nullptr,
            extGraphs, builder.lexicon, builder.edgeLimit, alloc,
            rootStaging, validated, rootDagHeight, outError, &valErr);
        if (st != OGMR_STATUS_OK) {
            if (valErr.code != OGMR_VALIDATION_ERROR_NONE) {
                builder.lastError = valErr;
            }
            return st;
        }

        builder.swapStaging(rootStaging);
        builder.lastError = OgmrValidationError{};
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
}

OgmrStatus graphDumpJson(const OgmrGraphImpl& graph,
                         OgmrStringSinkFn sink,
                         void* userdata) {
    if (!sink) return OGMR_STATUS_INVALID_ARGUMENT;

    try {
        const AllocState alloc = graph.alloc;
        const yyjson_alc alc = makeYyjsonAlc(alloc);
        const auto& lex = *graph.lexicon;

        YyjsonMutDocGuard docGuard(yyjson_mut_doc_new(&alc));
        if (!docGuard.doc) return OGMR_STATUS_OUT_OF_MEMORY;
        yyjson_mut_doc* doc = docGuard.doc;

        yyjson_mut_val* root = yyjson_mut_obj(doc);
        if (!root) return OGMR_STATUS_OUT_OF_MEMORY;
        yyjson_mut_doc_set_root(doc, root);

        if (!yyjson_mut_obj_add_str(doc, root, "format", "ogmr-graph/1.0.0")) {
            return OGMR_STATUS_OUT_OF_MEMORY;
        }

        yyjson_mut_val* nodesArr = yyjson_mut_obj_add_arr(doc, root, "nodes");
        if (!nodesArr) return OGMR_STATUS_OUT_OF_MEMORY;
        for (size_t i = 0u; i < graph.authoredNodes.size(); ++i) {
            const auto& nd = graph.authoredNodes[i];
            const auto mIdx = lex.findMeasureIdx(nd.measureId);
            if (!mIdx) return OGMR_STATUS_OUT_OF_MEMORY;
            const std::string_view mName = lex.measures[*mIdx].name;

            yyjson_mut_val* nObj = yyjson_mut_arr_add_obj(doc, nodesArr);
            if (!nObj) return OGMR_STATUS_OUT_OF_MEMORY;
            if (i < graph.localNodeNames.size() && !graph.localNodeNames[i].empty()) {
                const std::string_view nName = graph.localNodeNames[i];
                if (!yyjson_mut_obj_add_strn(doc, nObj, "name", safeData(nName), nName.size())) {
                    return OGMR_STATUS_OUT_OF_MEMORY;
                }
            }
            if (!yyjson_mut_obj_add_strn(doc, nObj, "measure", safeData(mName), mName.size())) {
                return OGMR_STATUS_OUT_OF_MEMORY;
            }
            if (nd.conceptId == OGMR_CONCEPT_ID_NONE) {
                if (!yyjson_mut_obj_add_null(doc, nObj, "concept")) return OGMR_STATUS_OUT_OF_MEMORY;
            } else {
                const auto cIdx = lex.findConceptIdx(nd.conceptId);
                if (!cIdx) return OGMR_STATUS_OUT_OF_MEMORY;
                const std::string_view cName = lex.concepts[*cIdx].name;
                if (!yyjson_mut_obj_add_strn(doc, nObj, "concept", safeData(cName), cName.size())) {
                    return OGMR_STATUS_OUT_OF_MEMORY;
                }
            }
            if (!yyjson_mut_obj_add_real(doc, nObj, "threshold", nd.threshold) ||
                !yyjson_mut_obj_add_real(doc, nObj, "leak", nd.leak)) {
                return OGMR_STATUS_OUT_OF_MEMORY;
            }
            yyjson_mut_val* pArr = yyjson_mut_obj_add_arr(doc, nObj, "params");
            if (!pArr) return OGMR_STATUS_OUT_OF_MEMORY;
            for (const double pv : nd.params) {
                if (!yyjson_mut_arr_add_real(doc, pArr, pv)) return OGMR_STATUS_OUT_OF_MEMORY;
            }
        }

        yyjson_mut_val* chsArr = yyjson_mut_obj_add_arr(doc, root, "channels");
        if (!chsArr) return OGMR_STATUS_OUT_OF_MEMORY;
        for (const auto& e : graph.authoredEdges) {
            yyjson_mut_val* cObj = yyjson_mut_arr_add_obj(doc, chsArr);
            if (!cObj ||
                !yyjson_mut_obj_add_uint(doc, cObj, "from", static_cast<uint64_t>(e.fromNode) + 1u) ||
                !yyjson_mut_obj_add_uint(doc, cObj, "to", static_cast<uint64_t>(e.toNode) + 1u) ||
                !yyjson_mut_obj_add_str(doc, cObj, "exit", exitKindToString(e.exitKind)) ||
                !yyjson_mut_obj_add_real(doc, cObj, "weight", e.weight)) {
                return OGMR_STATUS_OUT_OF_MEMORY;
            }
            const bool okBw = isInfPositive(e.bandwidth)
                ? yyjson_mut_obj_add_null(doc, cObj, "bandwidth")
                : yyjson_mut_obj_add_real(doc, cObj, "bandwidth", e.bandwidth);
            if (!okBw) return OGMR_STATUS_OUT_OF_MEMORY;
        }

        size_t outLen = 0u;
        yyjson_write_err werr{};
        YyjsonBufGuard bufGuard(&alc, yyjson_mut_write_opts(doc, YYJSON_WRITE_NOFLAG, &alc, &outLen, &werr));
        if (!bufGuard.ptr) return OGMR_STATUS_OUT_OF_MEMORY;
        docGuard.reset();

        ActiveCallbackContextGuard ctxGuard(graph.lexicon->context.get());
        sink(userdata, OgmrStringView{bufGuard.ptr, outLen});
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    }
}

} // namespace ogmr::detail
