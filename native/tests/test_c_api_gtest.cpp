#include "ogmr/ogmr.h"
#include "../src/runtime.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <atomic>
#include <barrier>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <limits>
#include <map>
#include <memory>
#include <mutex>
#include <new>
#include <sstream>
#include <string>
#include <string_view>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

#if defined(OGMR_STATIC) && !defined(__SANITIZE_ADDRESS__)
#ifdef _MSC_VER
#include <malloc.h>
#endif

namespace {
thread_local bool g_forbidGlobalNew = false;
thread_local bool g_inTrackingAlloc = false;
thread_local size_t g_globalNewViolations = 0;

// Keep the interposer independent of C++ allocation, including in Debug builds.
void* trackedNew(size_t size, size_t alignment = 0) noexcept {
    if (g_forbidGlobalNew && !g_inTrackingAlloc) ++g_globalNewViolations;
    if (!size) size = 1;
    if (!alignment) return std::malloc(size);
#ifdef _MSC_VER
    return _aligned_malloc(size, alignment);
#else
    alignment = std::max(alignment, alignof(void*));
    const size_t mask = alignment - 1;
    if (size > std::numeric_limits<size_t>::max() - mask) return nullptr;
    return std::aligned_alloc(alignment, (size + mask) & ~mask);
#endif
}

void trackedAlignedFree(void* p) noexcept {
#ifdef _MSC_VER
    _aligned_free(p);
#else
    std::free(p);
#endif
}

void* requireAllocation(void* p) {
    if (!p) throw std::bad_alloc();
    return p;
}
} // namespace

void* operator new(size_t n) { return requireAllocation(trackedNew(n)); }
void* operator new[](size_t n) { return requireAllocation(trackedNew(n)); }
void* operator new(size_t n, const std::nothrow_t&) noexcept { return trackedNew(n); }
void* operator new[](size_t n, const std::nothrow_t&) noexcept { return trackedNew(n); }
void operator delete(void* p) noexcept { std::free(p); }
void operator delete[](void* p) noexcept { std::free(p); }
void operator delete(void* p, size_t) noexcept { std::free(p); }
void operator delete[](void* p, size_t) noexcept { std::free(p); }
void operator delete(void* p, const std::nothrow_t&) noexcept { std::free(p); }
void operator delete[](void* p, const std::nothrow_t&) noexcept { std::free(p); }

void* operator new(size_t n, std::align_val_t a) {
    return requireAllocation(trackedNew(n, static_cast<size_t>(a)));
}
void* operator new[](size_t n, std::align_val_t a) {
    return requireAllocation(trackedNew(n, static_cast<size_t>(a)));
}
void* operator new(size_t n, std::align_val_t a, const std::nothrow_t&) noexcept {
    return trackedNew(n, static_cast<size_t>(a));
}
void* operator new[](size_t n, std::align_val_t a, const std::nothrow_t&) noexcept {
    return trackedNew(n, static_cast<size_t>(a));
}
void operator delete(void* p, std::align_val_t) noexcept { trackedAlignedFree(p); }
void operator delete[](void* p, std::align_val_t) noexcept { trackedAlignedFree(p); }
void operator delete(void* p, size_t, std::align_val_t) noexcept { trackedAlignedFree(p); }
void operator delete[](void* p, size_t, std::align_val_t) noexcept { trackedAlignedFree(p); }
void operator delete(void* p, std::align_val_t, const std::nothrow_t&) noexcept { trackedAlignedFree(p); }
void operator delete[](void* p, std::align_val_t, const std::nothrow_t&) noexcept { trackedAlignedFree(p); }
#endif

extern "C" {
int ogmr_c11_smoke_test(void);
size_t ogmr_abi_verify_signatures_and_link(void);
}

namespace {

/* ========================================================================= */
/* Strict Custom Allocator Enforcing ALL OgmrAllocator TCB Contracts         */
/* ========================================================================= */

struct AllocRecord {
    size_t size = 0;
    size_t align = 0;
};

struct InTrackingAllocGuard {
#if defined(OGMR_STATIC) && !defined(__SANITIZE_ADDRESS__)
    bool prev;
    InTrackingAllocGuard() noexcept : prev(g_inTrackingAlloc) { g_inTrackingAlloc = true; }
    ~InTrackingAllocGuard() noexcept { g_inTrackingAlloc = prev; }
#endif
};

struct ForbidGlobalNewGuard {
#if defined(OGMR_STATIC) && !defined(__SANITIZE_ADDRESS__)
    bool prev;
    size_t startViolations;
    ForbidGlobalNewGuard() noexcept
        : prev(g_forbidGlobalNew), startViolations(g_globalNewViolations) {
        g_forbidGlobalNew = true;
    }
    ~ForbidGlobalNewGuard() noexcept { g_forbidGlobalNew = prev; }
    size_t violations() const noexcept { return g_globalNewViolations - startViolations; }
#else
    size_t violations() const noexcept { return 0u; }
#endif
};

struct TrackingAllocator {
    std::mutex mu;
    std::map<void*, AllocRecord> live;
    size_t allocCount = 0;
    size_t reallocCount = 0;
    size_t deallocCount = 0;
    size_t contractViolations = 0;
    size_t totalAllocOps = 0;
    size_t totalBytes = 0;
    size_t failAtCall = std::numeric_limits<size_t>::max();

    static void* alignedMalloc(size_t size, size_t align) {
        if (align < alignof(void*)) align = alignof(void*);
        return ::operator new(size, std::align_val_t{align}, std::nothrow);
    }

    static void alignedFree(void* ptr, size_t align) {
        if (align < alignof(void*)) align = alignof(void*);
        ::operator delete(ptr, std::align_val_t{align});
    }

    static void* OGMR_CALL doAlloc(void* ud, size_t size, size_t align) {
        [[maybe_unused]] InTrackingAllocGuard guard;
        auto* self = static_cast<TrackingAllocator*>(ud);
        std::lock_guard<std::mutex> lk(self->mu);
        if (size == 0 || align == 0 || !std::has_single_bit(align)) {
            ++self->contractViolations;
            return nullptr;
        }
        const size_t opIdx = self->totalAllocOps++;
        if (opIdx >= self->failAtCall) return nullptr;
        void* p = alignedMalloc(size, align);
        if (!p) return nullptr;
        if ((reinterpret_cast<uintptr_t>(p) % align) != 0) ++self->contractViolations;
        self->live[p] = AllocRecord{size, align};
        ++self->allocCount;
        self->totalBytes += size;
        return p;
    }

    static void* OGMR_CALL doRealloc(void* ud, void* ptr, size_t oldSize, size_t newSize, size_t align) {
        [[maybe_unused]] InTrackingAllocGuard guard;
        auto* self = static_cast<TrackingAllocator*>(ud);
        std::lock_guard<std::mutex> lk(self->mu);
        if (!ptr || oldSize == 0 || newSize == 0 || align == 0 || !std::has_single_bit(align)) {
            ++self->contractViolations;
            return nullptr;
        }
        auto it = self->live.find(ptr);
        if (it == self->live.end() || it->second.size != oldSize || it->second.align != align) {
            ++self->contractViolations;
            return nullptr;
        }
        const size_t opIdx = self->totalAllocOps++;
        if (opIdx >= self->failAtCall) return nullptr; // Contract: leave ptr untouched on NULL failure.
        void* next = alignedMalloc(newSize, align);
        if (!next) return nullptr;
        std::memcpy(next, ptr, oldSize < newSize ? oldSize : newSize);
        self->live.erase(it);
        alignedFree(ptr, align);
        self->live[next] = AllocRecord{newSize, align};
        ++self->reallocCount;
        self->totalBytes += newSize;
        return next;
    }

    static void OGMR_CALL doDealloc(void* ud, void* ptr, size_t size, size_t align) {
        [[maybe_unused]] InTrackingAllocGuard guard;
        auto* self = static_cast<TrackingAllocator*>(ud);
        std::lock_guard<std::mutex> lk(self->mu);
        if (!ptr || size == 0 || align == 0 || !std::has_single_bit(align)) {
            ++self->contractViolations;
            return;
        }
        auto it = self->live.find(ptr);
        if (it == self->live.end() || it->second.size != size || it->second.align != align) {
            ++self->contractViolations;
            return;
        }
        self->live.erase(it);
        alignedFree(ptr, align);
        ++self->deallocCount;
    }

    OgmrAllocator vtable() {
        return OgmrAllocator{this, doAlloc, doRealloc, doDealloc};
    }

    bool clean() {
        std::lock_guard<std::mutex> lk(mu);
        return live.empty() && contractViolations == 0;
    }
};

constexpr double kInf = std::numeric_limits<double>::infinity();

static OgmrStringView sv(const char* s) {
    return OgmrStringView{s, OGMR_STRLEN};
}

static OgmrStringView sv(std::string_view s) {
    return OgmrStringView{s.empty() ? "" : s.data(), s.size()};
}

static std::string_view fromSv(OgmrStringView v) {
    return (v.data && v.length > 0u) ? std::string_view{v.data, v.length} : std::string_view{};
}

struct AdapterHooks {
    OgmrInChannelOpenFn     inChannelOpen     = nullptr;
    OgmrInChannelStepFn     inChannelStep     = nullptr;
    OgmrInChannelCloseFn    inChannelClose    = nullptr;
    OgmrOutChannelOpenFn    outChannelOpen    = nullptr;
    OgmrOutChannelPulseFn  outChannelPulse  = nullptr;
    OgmrOutChannelStreamFn outChannelStream = nullptr;
    OgmrOutChannelCloseFn   outChannelClose   = nullptr;
    OgmrMergeLociFn  mergeLoci  = nullptr;
    OgmrDiagnosticFn diagnostic = nullptr;
};

static void OGMR_CALL noopOpenIn(void*, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext) {}
static void OGMR_CALL noopStepIn(void*, const OgmrInChannelStepInfo*, OgmrInChannelContext) {}
static void OGMR_CALL noopCloseIn(void*, const OgmrInChannelCloseInfo*) {}
static void OGMR_CALL noopOpenOut(void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {}
static void OGMR_CALL noopStepPulse(void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {}
static void OGMR_CALL noopStepStream(void*, const OgmrOutChannelStreamInfo*, OgmrOutChannelContext) {}
static void OGMR_CALL noopCloseOut(void*, const OgmrOutChannelCloseInfo*) {}

static OgmrStatus buildAdapter(OgmrContext ctx,
                               const AdapterHooks& h,
                               OgmrAdapter* outAdapter) {
    if (outAdapter) *outAdapter = nullptr;
    OgmrAdapterBuilder ab = nullptr;
    OgmrStatus st = ogmrAdapterBuilderCreate(ctx, &ab);
    if (st == OGMR_STATUS_OK && h.inChannelOpen)     st = ogmrAdapterBuilderSetInChannelOpen(ab, h.inChannelOpen);
    if (st == OGMR_STATUS_OK)                 st = ogmrAdapterBuilderSetInChannelStep(ab, h.inChannelStep ? h.inChannelStep : noopStepIn);
    if (st == OGMR_STATUS_OK && h.inChannelClose)    st = ogmrAdapterBuilderSetInChannelClose(ab, h.inChannelClose);
    if (st == OGMR_STATUS_OK)                 st = ogmrAdapterBuilderSetOutChannelOpen(ab, h.outChannelOpen ? h.outChannelOpen : noopOpenOut);
    if (st == OGMR_STATUS_OK)                 st = ogmrAdapterBuilderSetOutChannelPulse(ab, h.outChannelPulse ? h.outChannelPulse : noopStepPulse);
    if (st == OGMR_STATUS_OK)                 st = ogmrAdapterBuilderSetOutChannelStream(ab, h.outChannelStream ? h.outChannelStream : noopStepStream);
    if (st == OGMR_STATUS_OK)                 st = ogmrAdapterBuilderSetOutChannelClose(ab, h.outChannelClose ? h.outChannelClose : noopCloseOut);
    if (st == OGMR_STATUS_OK && h.mergeLoci)  st = ogmrAdapterBuilderSetMergeLoci(ab, h.mergeLoci);
    if (st == OGMR_STATUS_OK && h.diagnostic) st = ogmrAdapterBuilderSetDiagnostic(ab, h.diagnostic);
    if (st == OGMR_STATUS_OK)                 st = ogmrAdapterBuilderBuild(ab, outAdapter);
    ogmrAdapterBuilderRelease(ab);
    return st;
}

static OgmrStatus addSimpleConcept(OgmrLexiconBuilder lb,
                                   const char* name,
                                   OgmrMeasureId boundMeasure,
                                   OgmrConceptId* outId,
                                   uint32_t paramCount = 0u,
                                   const OgmrParamDesc* params = nullptr) {
    const uint32_t amCount = (boundMeasure != OGMR_MEASURE_ID_NONE) ? 1u : 0u;
    const OgmrMeasureId* amPtr = (boundMeasure != OGMR_MEASURE_ID_NONE) ? &boundMeasure : nullptr;
    OgmrConceptDesc cd{sv(name), amCount, paramCount, amPtr, params};
    return ogmrLexiconBuilderAddConcept(lb, &cd, outId);
}

static void OGMR_CALL collectStringSink(void* ud, OgmrStringView text) {
    auto* out = static_cast<std::string*>(ud);
    if (text.data && text.length > 0u) out->assign(text.data, text.length);
    else out->clear();
}

/* ========================================================================= */
/* Minimal Self-Contained RFC-8259 JSON Reader for Vector Files              */
/* (Zero dependency on internal yyjson so shared DLL tests link cleanly.)    */
/* ========================================================================= */

struct JsonVal {
    enum class Kind { Null, Bool, Number, String, Array, Object } kind = Kind::Null;
    bool bVal = false;
    double nVal = 0.0;
    std::string sVal;
    std::vector<JsonVal> arr;
    std::vector<std::pair<std::string, JsonVal>> obj;
    size_t rawBegin = 0u;
    size_t rawEnd = 0u;

    const JsonVal* field(std::string_view k) const {
        if (kind != Kind::Object) return nullptr;
        for (const auto& [fk, fv] : obj) {
            if (fk == k) return &fv;
        }
        return nullptr;
    }

    std::string_view rawSlice(std::string_view src) const {
        return src.substr(rawBegin, rawEnd - rawBegin);
    }
};

struct JsonParser {
    std::string_view src;
    size_t pos = 0u;

    void skipWs() {
        while (pos < src.size() &&
               (src[pos] == ' ' || src[pos] == '\t' || src[pos] == '\n' || src[pos] == '\r')) {
            ++pos;
        }
    }

    bool parseString(std::string& out) {
        if (pos >= src.size() || src[pos] != '"') return false;
        ++pos;
        out.clear();
        while (pos < src.size()) {
            const char c = src[pos++];
            if (c == '"') return true;
            if (c == '\\') {
                if (pos >= src.size()) return false;
                const char e = src[pos++];
                switch (e) {
                    case '"': case '\\': case '/': out.push_back(e); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    case 'u': {
                        if (pos + 4u > src.size()) return false;
                        unsigned cp = 0u;
                        for (int i = 0; i < 4; ++i) {
                            const char h = src[pos++];
                            cp <<= 4;
                            if (h >= '0' && h <= '9') cp |= static_cast<unsigned>(h - '0');
                            else if (h >= 'a' && h <= 'f') cp |= static_cast<unsigned>(h - 'a' + 10);
                            else if (h >= 'A' && h <= 'F') cp |= static_cast<unsigned>(h - 'A' + 10);
                            else return false;
                        }
                        if (cp < 0x80u) out.push_back(static_cast<char>(cp));
                        else if (cp < 0x800u) {
                            out.push_back(static_cast<char>(0xC0u | (cp >> 6)));
                            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
                        } else {
                            out.push_back(static_cast<char>(0xE0u | (cp >> 12)));
                            out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
                            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
                        }
                        break;
                    }
                    default: return false;
                }
            } else {
                out.push_back(c);
            }
        }
        return false;
    }

    bool parseValue(JsonVal& out) {
        skipWs();
        if (pos >= src.size()) return false;
        out = JsonVal{};
        out.rawBegin = pos;
        const char c = src[pos];
        if (c == 'n' && src.substr(pos, 4u) == "null") {
            out.kind = JsonVal::Kind::Null;
            pos += 4u;
            out.rawEnd = pos;
            return true;
        }
        if (c == 't' && src.substr(pos, 4u) == "true") {
            out.kind = JsonVal::Kind::Bool;
            out.bVal = true;
            pos += 4u;
            out.rawEnd = pos;
            return true;
        }
        if (c == 'f' && src.substr(pos, 5u) == "false") {
            out.kind = JsonVal::Kind::Bool;
            out.bVal = false;
            pos += 5u;
            out.rawEnd = pos;
            return true;
        }
        if (c == '"') {
            out.kind = JsonVal::Kind::String;
            if (!parseString(out.sVal)) return false;
            out.rawEnd = pos;
            return true;
        }
        if (c == '[') {
            out.kind = JsonVal::Kind::Array;
            ++pos;
            skipWs();
            if (pos < src.size() && src[pos] == ']') {
                ++pos;
                out.rawEnd = pos;
                return true;
            }
            for (;;) {
                JsonVal elem;
                if (!parseValue(elem)) return false;
                out.arr.push_back(std::move(elem));
                skipWs();
                if (pos >= src.size()) return false;
                if (src[pos] == ']') {
                    ++pos;
                    out.rawEnd = pos;
                    return true;
                }
                if (src[pos] != ',') return false;
                ++pos;
            }
        }
        if (c == '{') {
            out.kind = JsonVal::Kind::Object;
            ++pos;
            skipWs();
            if (pos < src.size() && src[pos] == '}') {
                ++pos;
                out.rawEnd = pos;
                return true;
            }
            for (;;) {
                skipWs();
                std::string k;
                if (!parseString(k)) return false;
                skipWs();
                if (pos >= src.size() || src[pos] != ':') return false;
                ++pos;
                JsonVal v;
                if (!parseValue(v)) return false;
                out.obj.emplace_back(std::move(k), std::move(v));
                skipWs();
                if (pos >= src.size()) return false;
                if (src[pos] == '}') {
                    ++pos;
                    out.rawEnd = pos;
                    return true;
                }
                if (src[pos] != ',') return false;
                ++pos;
            }
        }
        if (c == '-' || (c >= '0' && c <= '9')) {
            out.kind = JsonVal::Kind::Number;
            const size_t start = pos;
            if (src[pos] == '-') ++pos;
            while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
            if (pos < src.size() && src[pos] == '.') {
                ++pos;
                while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
            }
            if (pos < src.size() && (src[pos] == 'e' || src[pos] == 'E')) {
                ++pos;
                if (pos < src.size() && (src[pos] == '+' || src[pos] == '-')) ++pos;
                while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
            }
            std::string numStr(src.substr(start, pos - start));
            char* endp = nullptr;
            out.nVal = std::strtod(numStr.c_str(), &endp);
            if (endp != numStr.c_str() + numStr.size()) return false;
            out.rawEnd = pos;
            return true;
        }
        return false;
    }
};

static bool loadFileText(const std::filesystem::path& p, std::string& out) {
    std::ifstream in(p, std::ios::binary);
    if (!in) return false;
    std::ostringstream oss;
    oss << in.rdbuf();
    out = oss.str();
    return true;
}

} // namespace

/* ========================================================================= */
/* 1. Pure C11 Fixture Smoke Test (84 Exports + Full v1.0 C11 Pipeline)      */
/* ========================================================================= */

TEST(CApiAbi, PureC11FixtureSmoke) {
    EXPECT_EQ(ogmr_abi_verify_signatures_and_link(), 84u);
    EXPECT_EQ(ogmr_c11_smoke_test(), 0);
}

/* ========================================================================= */
/* 2. Custom Allocator TCB Contract, Reallocate Growth & Zero Leaks          */
/* ========================================================================= */

TEST(CApiTcb, CustomAllocatorContractAndReallocate) {
    TrackingAllocator ta;
    OgmrAllocator allocVt = ta.vtable();
    OgmrContextDesc cdesc{&allocVt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("energy"), &m), OGMR_STATUS_OK);
    OgmrConceptId c = 0;
    ASSERT_EQ(addSimpleConcept(lb, "beam", m, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeDesc n0{m, 0, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc n1{0, c, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId id0 = 0, id1 = 0;
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &n0, &id0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &n1, &id1), OGMR_STATUS_OK);
    OgmrChannelDesc chd{id0, id1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &chd), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    // Exercise large heap locus (48 -> 128 bytes) to trigger OgmrAllocator::reallocate!
    struct LocusGrowWorld {
        std::vector<uint8_t> big48 = std::vector<uint8_t>(48, 0xAB);
        std::vector<uint8_t> big128 = std::vector<uint8_t>(128, 0xCD);
        size_t seenSizeOnOut = 0;
        bool allAligned = true;
    } world;

    OgmrAdapter adp = nullptr;
    AdapterHooks hooks{};
    hooks.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->inLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->inLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{w->big48.data(), w->big48.size()}),
                  OGMR_STATUS_OK);
        EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{w->big128.data(), w->big128.size()}),
                  OGMR_STATUS_OK);
    };
    hooks.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->inLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->inLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        if (info->outLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->outLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        EXPECT_EQ(ogmrInChannelContextSupply(ictx, 10.0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
    };
    hooks.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->inLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->inLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        if (info->outLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->outLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
    };
    hooks.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->inLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->inLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        w->seenSizeOnOut = info->inLocus.size;
    };
    hooks.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->inLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->inLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        if (info->outLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->outLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        }
    };
    hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->inLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->inLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        if (info->outLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->outLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        }
    };
    hooks.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->inLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->inLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        if (info->outLocus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->outLocus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
    };
    ASSERT_EQ(buildAdapter(ctx, hooks, &adp), OGMR_STATUS_OK);

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
    // Arbitrary release order: release Context, Lexicon, Graph, Adapter BEFORE Execution!
    ogmrContextRelease(ctx);
    ogmrLexiconRelease(lex);
    ogmrGraphRelease(g);
    ogmrAdapterRelease(adp);

    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &world), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_EQ(world.seenSizeOnOut, 128u);
    EXPECT_TRUE(world.allAligned);
    ogmrExecutionRelease(exec);

    EXPECT_GT(ta.allocCount, 0u);
    EXPECT_GT(ta.reallocCount, 0u);
    EXPECT_TRUE(ta.clean()) << "contractViolations=" << ta.contractViolations
                            << " live=" << ta.live.size();
}

/* ========================================================================= */
/* 3. OOM Fault Injection at Every Allocation Site (Zero Leaks, Rollback)    */
/* ========================================================================= */

TEST(CApiTcb, OomFaultInjectionZeroLeaksAndAtomicRollback) {
    auto runFullPipeline = [](size_t failAt, size_t& outOps, size_t& outReallocs,
                              size_t& outSinkWriteOk, bool& outOpenSinkOom, bool& outMergeSinkOom) -> OgmrStatus {
        outSinkWriteOk = 0;
        outOpenSinkOom = false;
        outMergeSinkOom = false;
        TrackingAllocator ta;
        ta.failAtCall = failAt;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cdesc{&vt, 0u, 0.0};

        OgmrContext ctx = nullptr;
        OgmrStatus st = ogmrContextCreate(&cdesc, &ctx);
        if (st != OGMR_STATUS_OK) {
            EXPECT_EQ(ctx, nullptr);
            EXPECT_TRUE(ta.clean());
            outOps = ta.totalAllocOps;
            outReallocs = ta.reallocCount;
            return st;
        }

        OgmrLexiconBuilder lb1 = nullptr;
        st = ogmrLexiconBuilderCreate(ctx, &lb1);
        OgmrMeasureId mA = 0, mB = 0;
        OgmrConceptId cAct = 0;
        OgmrLexicon lex1 = nullptr;
        OgmrLexiconBuilder lb2 = nullptr;
        OgmrLexicon lex2 = nullptr;
        OgmrPatternBuilder pbSrc = nullptr;
        OgmrPattern patSrc = nullptr;
        OgmrPatternBuilder pbDst = nullptr;
        OgmrPattern patDst = nullptr;
        OgmrGraphBuilder gb = nullptr;
        OgmrGraph graph = nullptr;
        OgmrAdapter adp = nullptr;
        OgmrExecution exec = nullptr;

        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderAddMeasure(lb1, sv("m_alpha_long_name_for_heap"), &mA);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderAddMeasure(lb1, sv("m_beta_long_name_for_heap"), &mB);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderAddConversion(lb1, mA, mB, 1.0, 0.1);
        if (st == OGMR_STATUS_OK) {
            OgmrParamDesc pDesc{sv("param_long_heap_name"), OgmrRange{0.0, 10.0}};
            st = addSimpleConcept(lb1, "concept_act_long_heap_str", mB, &cAct, 1u, &pDesc);
        }
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderBuild(lb1, &lex1);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderCreate(ctx, &lb2);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderImport(lb2, lex1);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderBuild(lb2, &lex2);

        OgmrNodeId s0 = 0, s1 = 0, dLif = 0, dOut = 0;
        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderCreate(lex2, &pbSrc);
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc nd0{mA, 0, 0.0, 0.0, 0u, nullptr};
            st = ogmrPatternBuilderAddNode(pbSrc, &nd0, &s0);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc nd1{mA, 0, 0.0, 0.0, 0u, nullptr};
            st = ogmrPatternBuilderAddNode(pbSrc, &nd1, &s1);
        }
        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderBuild(pbSrc, &patSrc);

        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderCreate(lex2, &pbDst);
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc ndLif{mB, 0, 10.0, 0.0, 0u, nullptr};
            st = ogmrPatternBuilderAddNode(pbDst, &ndLif, &dLif);
        }
        if (st == OGMR_STATUS_OK) {
            double p = 5.0;
            OgmrNodeDesc ndOut{0, cAct, 0.0, 0.0, 1u, &p};
            st = ogmrPatternBuilderAddNode(pbDst, &ndOut, &dOut);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrChannelDesc ch{dLif, dOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            st = ogmrPatternBuilderAddChannel(pbDst, &ch);
        }
        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderBuild(pbDst, &patDst);

        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderCreate(lex2, &gb);
        OgmrInstanceId instSrc = 0, instDst = 0;
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderAddInstance(gb, patSrc, &instSrc);
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderAddInstance(gb, patDst, &instDst);
        if (st == OGMR_STATUS_OK) {
            OgmrGraphChannelDesc w0{instSrc, s0, OGMR_EXIT_KIND_NONE, instDst, dLif, 1.0, kInf};
            st = ogmrGraphBuilderAddChannel(gb, &w0);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrGraphChannelDesc w1{instSrc, s1, OGMR_EXIT_KIND_NONE, instDst, dLif, 1.0, kInf};
            st = ogmrGraphBuilderAddChannel(gb, &w1);
        }
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderBuild(gb, &graph);

        struct SweepWorld {
            std::vector<uint8_t> loc48 = std::vector<uint8_t>(48, 0x41u);
            std::vector<uint8_t> loc128 = std::vector<uint8_t>(128, 0x42u);
            std::vector<uint8_t> merged96 = std::vector<uint8_t>(96, 0x43u);
            OgmrStatus openSinkSt = OGMR_STATUS_OK;
            OgmrStatus mergeSinkSt = OGMR_STATUS_OK;
            size_t sinkWriteOkCount = 0;
        } sw;

        if (st == OGMR_STATUS_OK) {
            AdapterHooks hooks{};
            hooks.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext octx) {
                auto* w = static_cast<SweepWorld*>(ud);
                OgmrStatus s1 = ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{w->loc48.data(), w->loc48.size()});
                if (s1 == OGMR_STATUS_OK) {
                    OgmrStatus s2 = ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{w->loc128.data(), w->loc128.size()});
                    if (s2 != OGMR_STATUS_OK) w->openSinkSt = s2;
                } else {
                    w->openSinkSt = s1;
                }
            };
            hooks.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 8.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            hooks.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                }
            };
            hooks.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                }
            };
            hooks.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink sink) -> OgmrBool {
                auto* w = static_cast<SweepWorld*>(ud);
                OgmrStatus ws = ogmrLocusSinkWrite(sink, OgmrBytesView{w->merged96.data(), w->merged96.size()});
                if (ws != OGMR_STATUS_OK) {
                    w->mergeSinkSt = ws;
                    return OGMR_FALSE;
                }
                ++w->sinkWriteOkCount;
                return OGMR_TRUE;
            };
            st = buildAdapter(ctx, hooks, &adp);
        }

        std::vector<uint8_t> initLoc(48, 0x77);
        OgmrExecutionDesc edesc{OgmrBytesView{initLoc.data(), initLoc.size()}, 1u, OGMR_STEP_MODE_FIXED};
        if (st == OGMR_STATUS_OK) st = ogmrExecutionCreate(graph, adp, &edesc, &exec);
        if (st == OGMR_STATUS_OK) st = ogmrExecutionStep(exec, 1.0, &sw);
        outOpenSinkOom  = (sw.openSinkSt == OGMR_STATUS_OUT_OF_MEMORY);
        outMergeSinkOom = (sw.mergeSinkSt == OGMR_STATUS_OUT_OF_MEMORY);
        outSinkWriteOk  = sw.sinkWriteOkCount;
        if (st == OGMR_STATUS_OK && outOpenSinkOom) st = OGMR_STATUS_OUT_OF_MEMORY;
        if (st == OGMR_STATUS_OK && outMergeSinkOom) st = OGMR_STATUS_OUT_OF_MEMORY;

        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
        ogmrGraphRelease(graph);
        ogmrGraphBuilderRelease(gb);
        ogmrPatternRelease(patDst);
        ogmrPatternBuilderRelease(pbDst);
        ogmrPatternRelease(patSrc);
        ogmrPatternBuilderRelease(pbSrc);
        ogmrLexiconRelease(lex2);
        ogmrLexiconBuilderRelease(lb2);
        ogmrLexiconRelease(lex1);
        ogmrLexiconBuilderRelease(lb1);
        ogmrContextRelease(ctx);

        EXPECT_TRUE(ta.clean()) << "Leak or violation at failAt=" << failAt
                                << " live=" << ta.live.size()
                                << " violations=" << ta.contractViolations;
        outOps = ta.totalAllocOps;
        outReallocs = ta.reallocCount;
        return st;
    };

    size_t totalOps = 0, totalReallocs = 0, baseSinkWriteOk = 0;
    bool baseOpenSinkOom = false, baseMergeSinkOom = false;
    ASSERT_EQ(runFullPipeline(std::numeric_limits<size_t>::max(), totalOps, totalReallocs,
                              baseSinkWriteOk, baseOpenSinkOom, baseMergeSinkOom),
              OGMR_STATUS_OK);
    ASSERT_GT(totalOps, 10u);
    ASSERT_GT(totalReallocs, 0u);
    ASSERT_GT(baseSinkWriteOk, 0u);

    bool sawOpenSinkOom = false;
    bool sawMergeSinkOom = false;
    for (size_t k = 0; k < totalOps; ++k) {
        size_t ignoredOps = 0, ignoredReallocs = 0, ignoredSinkOk = 0;
        bool stepOpenOom = false, stepMergeOom = false;
        OgmrStatus st = runFullPipeline(k, ignoredOps, ignoredReallocs,
                                        ignoredSinkOk, stepOpenOom, stepMergeOom);
        EXPECT_EQ(st, OGMR_STATUS_OUT_OF_MEMORY) << "Expected OOM at allocation index k=" << k;
        if (stepOpenOom) sawOpenSinkOom = true;
        if (stepMergeOom) sawMergeSinkOom = true;
    }
    EXPECT_TRUE(sawOpenSinkOom);
    EXPECT_TRUE(sawMergeSinkOom);
}

/* ========================================================================= */
/* 4. Unconditional *out* Clearing, Null-Safe AddRef/Release, UTF-8 & Spans  */
/* ========================================================================= */

TEST(CApiTcb, OutputClearingNullSafeReleaseAndSpans) {
    // All 5 AddRef(NULL), all 10 Release(NULL), Execution NULL guards
    ogmrContextAddRef(nullptr);
    ogmrLexiconAddRef(nullptr);
    ogmrPatternAddRef(nullptr);
    ogmrGraphAddRef(nullptr);
    ogmrAdapterAddRef(nullptr);
    ogmrContextRelease(nullptr);
    ogmrLexiconBuilderRelease(nullptr);
    ogmrLexiconRelease(nullptr);
    ogmrPatternBuilderRelease(nullptr);
    ogmrPatternRelease(nullptr);
    ogmrGraphBuilderRelease(nullptr);
    ogmrGraphRelease(nullptr);
    ogmrAdapterBuilderRelease(nullptr);
    ogmrAdapterRelease(nullptr);
    ogmrExecutionRelease(nullptr);
    EXPECT_EQ(ogmrExecutionGetState(nullptr), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_EQ(ogmrExecutionStep(nullptr, 1.0, nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrExecutionCancel(nullptr, nullptr), OGMR_STATUS_INVALID_ARGUMENT);

    // Output pointer clearing on failure
    OgmrContext poisonCtx = reinterpret_cast<OgmrContext>(0x1234);
    OgmrContextDesc badCtxDesc{nullptr, 0u, -1.0};
    EXPECT_EQ(ogmrContextCreate(&badCtxDesc, &poisonCtx), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(poisonCtx, nullptr);

    OgmrContextDesc nanEpsDesc{nullptr, 0u, std::numeric_limits<double>::quiet_NaN()};
    poisonCtx = reinterpret_cast<OgmrContext>(0x1234);
    EXPECT_EQ(ogmrContextCreate(&nanEpsDesc, &poisonCtx), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(poisonCtx, nullptr);

    TrackingAllocator dummyTa;
    OgmrAllocator fullVt = dummyTa.vtable();
    OgmrAllocator incompleteAllocs[4] = {
        {nullptr, nullptr, nullptr, nullptr},
        {fullVt.userdata, nullptr, fullVt.reallocate, fullVt.deallocate},
        {fullVt.userdata, fullVt.allocate, nullptr, fullVt.deallocate},
        {fullVt.userdata, fullVt.allocate, fullVt.reallocate, nullptr}
    };
    for (int i = 0; i < 4; ++i) {
        OgmrContextDesc badAllocDesc{&incompleteAllocs[i], 0u, 0.0};
        poisonCtx = reinterpret_cast<OgmrContext>(0x1234);
        EXPECT_EQ(ogmrContextCreate(&badAllocDesc, &poisonCtx), OGMR_STATUS_INVALID_ARGUMENT) << "perm=" << i;
        EXPECT_EQ(poisonCtx, nullptr);
    }

    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = reinterpret_cast<OgmrLexiconBuilder>(0x5678);
    EXPECT_EQ(ogmrLexiconBuilderCreate(nullptr, &lb), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(lb, nullptr);
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);

    OgmrAdapterBuilder abPoison = reinterpret_cast<OgmrAdapterBuilder>(0x5678);
    EXPECT_EQ(ogmrAdapterBuilderCreate(nullptr, &abPoison), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(abPoison, nullptr);

    // Invalid OgmrStringView cases
    OgmrMeasureId mid = 999u;
    EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, OgmrStringView{nullptr, OGMR_STRLEN}, &mid),
              OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(mid, OGMR_MEASURE_ID_NONE);

    mid = 999u;
    EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, OgmrStringView{"", OGMR_STRLEN}, &mid),
              OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(mid, OGMR_MEASURE_ID_NONE);

    mid = 999u;
    EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, OgmrStringView{nullptr, 4u}, &mid),
              OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(mid, OGMR_MEASURE_ID_NONE);

    // Explicit non-NUL-terminated slice
    const char rawBuf[4] = {'m', 'a', 'n', 'a'};
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, OgmrStringView{rawBuf, 4u}, &mid), OGMR_STATUS_OK);
    EXPECT_NE(mid, OGMR_MEASURE_ID_NONE);

    // Malformed UTF-8 rejected on AddMeasure, AddConcept name, AND OgmrParamDesc::name
    const std::vector<std::vector<uint8_t>> badUtf8 = {
        {0xFFu},
        {0xC0u, 0xAFu},
        {0xE0u, 0x80u, 0xAFu},
        {0xEDu, 0xA0u, 0x80u},
        {0xC3u},
        {0xE2u, 0x82u},
        {0xF4u, 0x90u, 0x80u, 0x80u},
        {0x80u, 'a'}
    };
    for (size_t i = 0; i < badUtf8.size(); ++i) {
        OgmrStringView badSv{reinterpret_cast<const char*>(badUtf8[i].data()), badUtf8[i].size()};
        OgmrMeasureId badMid = 555u;
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, badSv, &badMid), OGMR_STATUS_INVALID_ARGUMENT) << "utf8_m=" << i;
        EXPECT_EQ(badMid, OGMR_MEASURE_ID_NONE);

        OgmrConceptDesc badCd{badSv, 1u, 0u, &mid, nullptr};
        OgmrConceptId badCid = 555u;
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &badCd, &badCid), OGMR_STATUS_INVALID_ARGUMENT) << "utf8_c=" << i;
        EXPECT_EQ(badCid, OGMR_CONCEPT_ID_NONE);

        OgmrParamDesc badParam{badSv, OgmrRange{0.0, 1.0}};
        OgmrConceptDesc badParamCd{sv("ok_name"), 1u, 1u, &mid, &badParam};
        badCid = 555u;
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &badParamCd, &badCid), OGMR_STATUS_INVALID_ARGUMENT) << "utf8_p=" << i;
        EXPECT_EQ(badCid, OGMR_CONCEPT_ID_NONE);
    }

    // Valid multi-byte UTF-8 (Greek alpha + fire emoji)
    const uint8_t validUtf8Bytes[] = {0xCEu, 0xB1u, 0xF0u, 0x9Fu, 0x94u, 0xA5u};
    OgmrMeasureId midUtf8 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(
                  lb, OgmrStringView{reinterpret_cast<const char*>(validUtf8Bytes), sizeof(validUtf8Bytes)}, &midUtf8),
              OGMR_STATUS_OK);
    EXPECT_NE(midUtf8, OGMR_MEASURE_ID_NONE);

    // Duplicate measure name with OGMR_STRLEN collides with explicit slice
    OgmrMeasureId midDup = 777u;
    EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &midDup), OGMR_STATUS_ALREADY_EXISTS);
    EXPECT_EQ(midDup, OGMR_MEASURE_ID_NONE);

    // Concept name empty / non-NUL-terminated slice / duplicate
    {
        OgmrConceptId cidCheck = 888u;
        OgmrConceptDesc emptyC1{OgmrStringView{"", OGMR_STRLEN}, 1u, 0u, &mid, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &emptyC1, &cidCheck), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(cidCheck, OGMR_CONCEPT_ID_NONE);

        cidCheck = 888u;
        OgmrConceptDesc emptyC2{OgmrStringView{nullptr, 0u}, 1u, 0u, &mid, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &emptyC2, &cidCheck), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(cidCheck, OGMR_CONCEPT_ID_NONE);

        cidCheck = 888u;
        OgmrConceptDesc badNullC{OgmrStringView{nullptr, 4u}, 1u, 0u, &mid, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &badNullC, &cidCheck), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(cidCheck, OGMR_CONCEPT_ID_NONE);

        const char rawConcept[4] = {'b', 'o', 'l', 't'};
        OgmrConceptDesc explC{OgmrStringView{rawConcept, 4u}, 1u, 0u, &mid, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &explC, &cidCheck), OGMR_STATUS_OK);
        EXPECT_NE(cidCheck, OGMR_CONCEPT_ID_NONE);
        OgmrConceptId cidDup = 999u;
        EXPECT_EQ(addSimpleConcept(lb, "bolt", mid, &cidDup), OGMR_STATUS_ALREADY_EXISTS);
        EXPECT_EQ(cidDup, OGMR_CONCEPT_ID_NONE);
    }

    // Count-before-pointer span validation: allowedMeasures & params
    OgmrConceptId cid = 888u;
    OgmrConceptDesc badAmSpan{sv("c_am"), 1u, 0u, nullptr, nullptr};
    EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &badAmSpan, &cid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(cid, OGMR_CONCEPT_ID_NONE);

    cid = 888u;
    OgmrConceptDesc badParamSpan{sv("c_p"), 1u, 2u, &mid, nullptr};
    EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &badParamSpan, &cid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(cid, OGMR_CONCEPT_ID_NONE);

    // Invalid OgmrRange: NaN, min == +inf, max == -inf, min > max
    OgmrRange badRanges[4] = {
        {std::numeric_limits<double>::quiet_NaN(), 1.0},
        {kInf, kInf},
        {-kInf, -kInf},
        {5.0, 2.0}
    };
    for (int i = 0; i < 4; ++i) {
        OgmrParamDesc pd{sv("p"), badRanges[i]};
        OgmrConceptDesc cd{sv("bad_rng"), 1u, 1u, &mid, &pd};
        cid = 123u;
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cid), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(cid, OGMR_CONCEPT_ID_NONE);
    }

    // Valid unbounded ranges + separate Measure/Concept namespaces ("mana")
    OgmrParamDesc okParams[3] = {
        {sv("free"), OgmrRange{-kInf, kInf}},
        {OgmrStringView{nullptr, 0u}, OgmrRange{-kInf, 10.0}},
        {sv("nonneg"), OgmrRange{0.0, kInf}}
    };
    ASSERT_EQ(addSimpleConcept(lb, "mana", mid, &cid, 3u, okParams), OGMR_STATUS_OK);
    EXPECT_NE(cid, OGMR_CONCEPT_ID_NONE);

    // Precedence in AddConcept: unknown non-zero measureId -> NOT_FOUND BEFORE duplicate name ALREADY_EXISTS
    OgmrMeasureId unknownMid = 99999u;
    OgmrConceptDesc precConcept{sv("mana"), 1u, 0u, &unknownMid, nullptr};
    OgmrConceptId cid2 = 55u;
    EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &precConcept, &cid2), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(cid2, OGMR_CONCEPT_ID_NONE);

    // Precedence in AddConversion
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, 0u, mid, 1.0, 0.0), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, mid, 99999u, 1.0, 0.0), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, mid, 99999u, 0.0, 0.0), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, mid, mid, 1.0, 1.0), OGMR_STATUS_INVALID_ARGUMENT);

    // Node parameter span, negative finite params, and non-finite rejection
    OgmrLexicon lexTmp = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lexTmp), OGMR_STATUS_OK);
    OgmrPatternBuilder pbTmp = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lexTmp, &pbTmp), OGMR_STATUS_OK);
    OgmrNodeId tmpNode = 999u;
    OgmrNodeDesc nullParamsDesc{mid, cid, 0.0, 0.0, 3u, nullptr};
    EXPECT_EQ(ogmrPatternBuilderAddNode(pbTmp, &nullParamsDesc, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(tmpNode, OGMR_NODE_ID_NONE);

    double negFinParams[3] = {-100.0, -50.0, -25.0};
    OgmrNodeDesc negParamsDesc{0u, cid, 0.0, 0.0, 3u, negFinParams};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pbTmp, &negParamsDesc, &tmpNode), OGMR_STATUS_OK);
    EXPECT_NE(tmpNode, OGMR_NODE_ID_NONE);

    double badNonFinParams[3] = {0.0, std::numeric_limits<double>::quiet_NaN(), 1.0};
    OgmrNodeDesc nanParamsDesc{0u, cid, 0.0, 0.0, 3u, badNonFinParams};
    tmpNode = 999u;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pbTmp, &nanParamsDesc, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(tmpNode, OGMR_NODE_ID_NONE);

    badNonFinParams[1] = -kInf;
    tmpNode = 999u;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pbTmp, &nanParamsDesc, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(tmpNode, OGMR_NODE_ID_NONE);

    ogmrPatternBuilderRelease(pbTmp);
    ogmrLexiconRelease(lexTmp);
    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 5. Lexicon Import Isolation, Atomic Collision & Composition Errors        */
/* ========================================================================= */

TEST(CApiTcb, ImportIsolationAndCompositionErrorMatrix) {
    OgmrContext ctx1 = nullptr, ctx2 = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx2), OGMR_STATUS_OK);

    // LexA in ctx1: "mana", "fire", concept "burn"
    OgmrLexiconBuilder lbA = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx1, &lbA), OGMR_STATUS_OK);
    OgmrMeasureId mManaA = 0, mFireA = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbA, sv("mana"), &mManaA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbA, sv("fire"), &mFireA), OGMR_STATUS_OK);
    OgmrConceptId cBurn = 0;
    ASSERT_EQ(addSimpleConcept(lbA, "burn", mFireA, &cBurn), OGMR_STATUS_OK);
    OgmrLexicon lexA = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbA, &lexA), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbA);

    // LexB in ctx1: distinct "mana" ID + "ice"
    OgmrLexiconBuilder lbB = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx1, &lbB), OGMR_STATUS_OK);
    OgmrMeasureId mManaB = 0, mIceB = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbB, sv("mana"), &mManaB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbB, sv("ice"), &mIceB), OGMR_STATUS_OK);
    EXPECT_NE(mManaA, mManaB);
    OgmrLexicon lexB = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbB, &lexB), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbB);

    // LexOther in ctx2
    OgmrLexiconBuilder lbO = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx2, &lbO), OGMR_STATUS_OK);
    OgmrMeasureId mOther = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbO, sv("other"), &mOther), OGMR_STATUS_OK);
    OgmrLexicon lexOther = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbO, &lexOther), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbO);

    // Import tests on merged builder
    OgmrLexiconBuilder lbM = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx1, &lbM), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrLexiconBuilderImport(lbM, lexOther), OGMR_STATUS_INVALID_ARGUMENT);
    ASSERT_EQ(ogmrLexiconBuilderImport(lbM, lexA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderImport(lbM, lexA), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrLexiconBuilderImport(lbM, lexB), OGMR_STATUS_ALREADY_EXISTS);
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lbM, mManaA, mIceB, 1.0, 0.0), OGMR_STATUS_NOT_FOUND);
    OgmrLexicon lexM = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbM, &lexM), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbM);

    // Pattern in lexA (0 auto-IN OK for Pattern, fails for Direct Graph)
    OgmrPatternBuilder pbA = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lexA, &pbA), OGMR_STATUS_OK);
    OgmrNodeDesc badMismatch{mManaA, cBurn, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId nid = 99u;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pbA, &badMismatch, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
    OgmrNodeDesc okBurn{0u, cBurn, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pbA, &okBurn, &nid), OGMR_STATUS_OK);
    OgmrPattern patBurn = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pbA, &patBurn), OGMR_STATUS_OK);
    OgmrGraph badGraph = reinterpret_cast<OgmrGraph>(0x1);
    EXPECT_EQ(ogmrPatternBuilderBuildGraph(pbA, &badGraph), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(badGraph, nullptr);
    ogmrPatternBuilderRelease(pbA);

    OgmrPatternBuilder pbO = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lexOther, &pbO), OGMR_STATUS_OK);
    OgmrNodeDesc nOther{mOther, 0u, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pbO, &nOther, &nid), OGMR_STATUS_OK);
    OgmrPattern patOther = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pbO, &patOther), OGMR_STATUS_OK);
    OgmrGraph gOther = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pbO, &gOther), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pbO);

    // GraphBuilder under lexB: cross-Context -> INVALID_ARGUMENT; missing symbols -> NOT_FOUND
    OgmrGraphBuilder gbB = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lexB, &gbB), OGMR_STATUS_OK);
    OgmrInstanceId iid = 77u;
    EXPECT_EQ(ogmrGraphBuilderAddInstance(gbB, patOther, &iid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(iid, OGMR_INSTANCE_ID_NONE);
    iid = 77u;
    EXPECT_EQ(ogmrGraphBuilderAddInstance(gbB, patBurn, &iid), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(iid, OGMR_INSTANCE_ID_NONE);

    // Cross-Context rejection in ogmrExecutionCreate (graph from ctx2, adapter from ctx1)
    OgmrAdapter adp1 = nullptr;
    ASSERT_EQ(buildAdapter(ctx1, AdapterHooks{}, &adp1), OGMR_STATUS_OK);
    OgmrExecution poisonExec = reinterpret_cast<OgmrExecution>(0x1);
    EXPECT_EQ(ogmrExecutionCreate(gOther, adp1, nullptr, &poisonExec), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(poisonExec, nullptr);

    ogmrAdapterRelease(adp1);
    ogmrGraphRelease(gOther);
    ogmrGraphBuilderRelease(gbB);
    ogmrPatternRelease(patOther);
    ogmrPatternRelease(patBurn);
    ogmrLexiconRelease(lexM);
    ogmrLexiconRelease(lexOther);
    ogmrLexiconRelease(lexB);
    ogmrLexiconRelease(lexA);
    ogmrContextRelease(ctx2);
    ogmrContextRelease(ctx1);
}

/* ========================================================================= */
/* 6. Scoped Callback Token Firewall Matrix + Post-Return Token Expiration   */
/* ========================================================================= */

TEST(CApiTcb, ScopedTokenFirewallMatrixAndExpiration) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "act", m, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 2 auto-IN -> LIF(theta=10) -> OUT(act) (triggers IN, OUT(concept), OUT(NONE), and mergeLoci!)
    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dLif{m, 0u, 10.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct FirewallWorld {
        OgmrChannelOpenContext savedOpen = nullptr;
        OgmrInChannelContext   savedIn = nullptr;
        OgmrOutChannelContext  savedOut = nullptr;
        OgmrLocusSink   savedMergeSink = nullptr;
        bool checkedInOpen = false;
        bool checkedInStep = false;
        bool checkedOutOpen = false;
        bool checkedOutStep = false;
        bool checkedOutNoneStep = false;
        bool checkedMerge = false;
        int  outNoneOpens = 0;
        int  outNoneCloses = 0;
    } fw;

    OgmrAdapter adp = nullptr;
    AdapterHooks hooks{};
    hooks.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext octx) {
        auto* w = static_cast<FirewallWorld*>(ud);
        ASSERT_NE(octx, nullptr);
        w->savedOpen = octx;
        const uint8_t b = 1;
        OgmrBytesView okView{&b, 1};
        OgmrBytesView badView{nullptr, 4};
        EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, badView), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, okView), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, kInf), OGMR_STATUS_OK);
        w->checkedInOpen = true;
    };
    hooks.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        auto* w = static_cast<FirewallWorld*>(ud);
        ASSERT_NE(ictx, nullptr);
        w->savedIn = ictx;
        const uint8_t b = 2;
        OgmrBytesView okView{&b, 1};
        OgmrBytesView badView{nullptr, 4};
        EXPECT_EQ(ogmrInChannelContextSetOutLocus(ictx, badView), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrInChannelContextSetOutLocus(ictx, okView), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextSupply(ictx, 6.0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        w->checkedInStep = true;
    };
    hooks.inChannelClose = noopCloseIn;
    hooks.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        auto* w = static_cast<FirewallWorld*>(ud);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            ++w->outNoneOpens;
            return;
        }
        ASSERT_NE(octx, nullptr);
        const uint8_t b = 1;
        OgmrBytesView okView{&b, 1};
        OgmrBytesView badView{nullptr, 4};
        EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, badView), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, okView), OGMR_STATUS_OK);
        w->checkedOutOpen = true;
    };
    hooks.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto* w = static_cast<FirewallWorld*>(ud);
        const uint8_t b = 2;
        OgmrBytesView okView{&b, 1};
        OgmrBytesView badView{nullptr, 4};
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            ASSERT_NE(octx, nullptr);
            w->savedOut = octx;
            EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, okView, -0.1), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, okView, std::numeric_limits<double>::quiet_NaN()),
                      OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, okView, kInf), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, okView, -kInf), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, badView, 0.5), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, okView, 0.5), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, badView), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, okView), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, 4.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
            w->checkedOutStep = true;
            return;
        }
        // Read-only OUT(NONE): receives NULL OgmrOutChannelContext; all 4 actions return INVALID_ARGUMENT!
        EXPECT_EQ(octx, nullptr);
        EXPECT_EQ(ogmrOutChannelContextConsume(octx, 1.0), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, okView, 0.5), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, okView), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_INVALID_ARGUMENT);
        w->checkedOutNoneStep = true;
    };
    hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto* w = static_cast<FirewallWorld*>(ud);
        const uint8_t b = 2;
        OgmrBytesView okView{&b, 1};
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            EXPECT_EQ(octx, nullptr);
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, 1.0), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, okView, 0.5), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, okView), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_INVALID_ARGUMENT);
            w->checkedOutNoneStep = true;
            return;
        }
        EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
    };
    hooks.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
        auto* w = static_cast<FirewallWorld*>(ud);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) ++w->outNoneCloses;
    };
    hooks.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
        auto* w = static_cast<FirewallWorld*>(ud);
        w->savedMergeSink = sink;
        EXPECT_GE(count, 2u);
        EXPECT_NE(entries, nullptr);
        constexpr size_t kMinLocusAlign = std::max<size_t>(16u, alignof(std::max_align_t));
        for (uint32_t i = 0; i < count; ++i) {
            if (entries[i].locus.size > 0u) {
                EXPECT_EQ(reinterpret_cast<uintptr_t>(entries[i].locus.data) % kMinLocusAlign, 0u);
            } else {
                EXPECT_EQ(entries[i].locus.data, nullptr);
            }
        }
        OgmrBytesView badView{nullptr, 2};
        EXPECT_EQ(ogmrLocusSinkWrite(sink, badView), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrLocusSinkWrite(sink, entries[0].locus), OGMR_STATUS_OK);
        w->checkedMerge = true;
        return OGMR_TRUE;
    };
    ASSERT_EQ(buildAdapter(ctx, hooks, &adp), OGMR_STATUS_OK);

    // NULL tokens return INVALID_ARGUMENT for all 11 scoped functions
    const uint8_t dummy = 0;
    OgmrBytesView dv{&dummy, 1};
    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(nullptr, 1.0), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(nullptr, dv), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrChannelOpenContextClose(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrInChannelContextSupply(nullptr, 1.0), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrInChannelContextSetOutLocus(nullptr, dv), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrInChannelContextClose(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrOutChannelContextConsume(nullptr, 1.0), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrOutChannelContextAddMatch(nullptr, dv, 0.5), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrOutChannelContextSetOutLocus(nullptr, dv), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrOutChannelContextClose(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLocusSinkWrite(nullptr, dv), OGMR_STATUS_INVALID_ARGUMENT);

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);

    // Non-finite / negative dTau on live Execution rejected without mutating state
    EXPECT_EQ(ogmrExecutionStep(exec, -0.5, &fw), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrExecutionStep(exec, std::numeric_limits<double>::quiet_NaN(), &fw), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrExecutionStep(exec, kInf, &fw), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrExecutionStep(exec, -kInf, &fw), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
    EXPECT_FALSE(fw.checkedInOpen);

    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &fw), OGMR_STATUS_OK);

    EXPECT_TRUE(fw.checkedInOpen);
    EXPECT_TRUE(fw.checkedInStep);
    EXPECT_TRUE(fw.checkedOutOpen);
    EXPECT_TRUE(fw.checkedOutStep);
    EXPECT_TRUE(fw.checkedOutNoneStep);
    EXPECT_TRUE(fw.checkedMerge);
    EXPECT_EQ(fw.outNoneOpens, 0);
    EXPECT_EQ(fw.outNoneCloses, 0);

    // Expired post-return tokens return INVALID_STATE across all 11 scoped functions (even with bad args!)
    OgmrBytesView badView{nullptr, 9};
    ASSERT_NE(fw.savedOpen, nullptr);
    ASSERT_NE(fw.savedIn, nullptr);
    ASSERT_NE(fw.savedOut, nullptr);
    ASSERT_NE(fw.savedMergeSink, nullptr);
    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(fw.savedOpen, -1.0), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(fw.savedOpen, badView), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrChannelOpenContextClose(fw.savedOpen), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrInChannelContextSupply(fw.savedIn, -1.0), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrInChannelContextSetOutLocus(fw.savedIn, badView), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrInChannelContextClose(fw.savedIn), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrOutChannelContextConsume(fw.savedOut, -1.0), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrOutChannelContextAddMatch(fw.savedOut, badView, -9.0), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrOutChannelContextSetOutLocus(fw.savedOut, badView), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrOutChannelContextClose(fw.savedOut), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrLocusSinkWrite(fw.savedMergeSink, badView), OGMR_STATUS_INVALID_STATE);

    ogmrExecutionRelease(exec);
    ogmrAdapterRelease(adp);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 7. Zero-Callback Create/Release + Nested A -> B -> A Reentrancy           */
/* ========================================================================= */

TEST(CApiTcb, ZeroCallbackCreateReleaseAndNestedReentrancyABA) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "act", m, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    // 7a. Zero-callback Create / Release
    int cbCount = 0;
    OgmrAdapter countingAdp = nullptr;
    {
        AdapterHooks h{};
        h.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext) { ++(*static_cast<int*>(ud)); };
        h.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext) { ++(*static_cast<int*>(ud)); };
        h.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo*) { ++(*static_cast<int*>(ud)); };
        h.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) { ++(*static_cast<int*>(ud)); };
        h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) { ++(*static_cast<int*>(ud)); };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo*, OgmrOutChannelContext) { ++(*static_cast<int*>(ud)); };
        h.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo*) { ++(*static_cast<int*>(ud)); };
        ASSERT_EQ(buildAdapter(ctx, h, &countingAdp), OGMR_STATUS_OK);
    }

    OgmrExecution untouched = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, countingAdp, nullptr, &untouched), OGMR_STATUS_OK);
    EXPECT_EQ(cbCount, 0);
    ogmrExecutionRelease(untouched);
    EXPECT_EQ(cbCount, 0);
    ogmrAdapterRelease(countingAdp);

    // 7b. Nested cross-Execution A -> B -> A reentrancy + independent C
    struct NestedState {
        OgmrExecution execA = nullptr;
        OgmrExecution execB = nullptr;
        OgmrExecution execC = nullptr;
        bool bEntered = false;
        bool cStepped = false;
    } ns;

    OgmrAdapter adpC = nullptr, adpB = nullptr, adpA = nullptr;
    {
        AdapterHooks hC{};
        hC.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            static_cast<NestedState*>(ud)->cStepped = true;
            (void)ogmrInChannelContextSupply(ictx, 1.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        hC.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
        };
        hC.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
        };
        ASSERT_EQ(buildAdapter(ctx, hC, &adpC), OGMR_STATUS_OK);
    }
    {
        AdapterHooks hB{};
        hB.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext) {
            auto* s = static_cast<NestedState*>(ud);
            s->bEntered = true;
            EXPECT_EQ(ogmrExecutionStep(s->execA, -1.0, s), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionCancel(s->execA, s), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionStep(s->execB, -1.0, s), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionCancel(s->execB, s), OGMR_STATUS_REENTRANT_CALL);
            // Defensive no-op on self/ancestor release inside callback stack
            ogmrExecutionRelease(s->execA);
            // Distinct Execution C is unblocked!
            EXPECT_EQ(ogmrExecutionStep(s->execC, 1.0, s), OGMR_STATUS_OK);
        };
        hB.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 1.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        hB.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
        };
        hB.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
        };
        ASSERT_EQ(buildAdapter(ctx, hB, &adpB), OGMR_STATUS_OK);
    }
    {
        AdapterHooks hA{};
        hA.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext) {
            auto* s = static_cast<NestedState*>(ud);
            EXPECT_EQ(ogmrExecutionStep(s->execB, 1.0, s), OGMR_STATUS_OK);
        };
        hA.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 1.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        hA.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
        };
        hA.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
        };
        ASSERT_EQ(buildAdapter(ctx, hA, &adpA), OGMR_STATUS_OK);
    }

    ASSERT_EQ(ogmrExecutionCreate(g, adpA, nullptr, &ns.execA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionCreate(g, adpB, nullptr, &ns.execB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionCreate(g, adpC, nullptr, &ns.execC), OGMR_STATUS_OK);

    ASSERT_EQ(ogmrExecutionStep(ns.execA, 1.0, &ns), OGMR_STATUS_OK);
    EXPECT_TRUE(ns.bEntered);
    EXPECT_TRUE(ns.cStepped);
    EXPECT_EQ(ogmrExecutionGetState(ns.execA), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_EQ(ogmrExecutionGetState(ns.execB), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_EQ(ogmrExecutionGetState(ns.execC), OGMR_EXECUTION_STATE_FINISHED);

    ogmrExecutionRelease(ns.execA);
    ogmrExecutionRelease(ns.execB);
    ogmrExecutionRelease(ns.execC);
    ogmrAdapterRelease(adpA);
    ogmrAdapterRelease(adpB);
    ogmrAdapterRelease(adpC);

    // 7c. Reentrancy firewall inside closeIn, closeOut, AND diagnostic
    {
        struct CloseDiagReent {
            OgmrExecution exec = nullptr;
            OgmrChannelId inId = OGMR_CHANNEL_ID_NONE;
            bool checkedDiag = false;
            bool checkedCloseIn = false;
            bool checkedCloseOut = false;
        } cdr;

        OgmrAdapter adpCD = nullptr;
        AdapterHooks hCD{};
        hCD.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext) {
            static_cast<CloseDiagReent*>(ud)->inId = info->channelId;
        };
        hCD.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            // Triggers SUPPLIED_CLAMPED diagnostic + closeIn(BY_WORLD)
            (void)ogmrInChannelContextSupply(ictx, -5.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        hCD.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
            auto* s = static_cast<CloseDiagReent*>(ud);
            EXPECT_EQ(info->channelId, s->inId);
            EXPECT_EQ(ogmrExecutionStep(s->exec, 1.0, s), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionCancel(s->exec, s), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionGetState(s->exec), OGMR_EXECUTION_STATE_ACTIVE);
            s->checkedCloseIn = true;
        };
        hCD.diagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            auto* s = static_cast<CloseDiagReent*>(ud);
            EXPECT_EQ(diag->code, OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED);
            EXPECT_EQ(diag->channelId, s->inId);
            EXPECT_EQ(ogmrExecutionStep(s->exec, 1.0, s), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionCancel(s->exec, s), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionGetState(s->exec), OGMR_EXECUTION_STATE_ACTIVE);
            s->checkedDiag = true;
        };
        ASSERT_EQ(buildAdapter(ctx, hCD, &adpCD), OGMR_STATUS_OK);

        ASSERT_EQ(ogmrExecutionCreate(g, adpCD, nullptr, &cdr.exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(cdr.exec, 1.0, &cdr), OGMR_STATUS_OK);
        EXPECT_TRUE(cdr.checkedDiag);
        EXPECT_TRUE(cdr.checkedCloseIn);
        EXPECT_EQ(ogmrExecutionGetState(cdr.exec), OGMR_EXECUTION_STATE_FINISHED);
        ogmrExecutionRelease(cdr.exec);
        ogmrAdapterRelease(adpCD);

        // Also check closeOut reentrancy
        cdr = CloseDiagReent{};
        AdapterHooks hOut{};
        hOut.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 5.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        hOut.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        hOut.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo*) {
            auto* s = static_cast<CloseDiagReent*>(ud);
            EXPECT_EQ(ogmrExecutionStep(s->exec, 1.0, s), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionCancel(s->exec, s), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionGetState(s->exec), OGMR_EXECUTION_STATE_ACTIVE);
            s->checkedCloseOut = true;
        };
        ASSERT_EQ(buildAdapter(ctx, hOut, &adpCD), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionCreate(g, adpCD, nullptr, &cdr.exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(cdr.exec, 1.0, &cdr), OGMR_STATUS_OK);
        EXPECT_TRUE(cdr.checkedCloseOut);
        EXPECT_EQ(ogmrExecutionGetState(cdr.exec), OGMR_EXECUTION_STATE_FINISHED);
        ogmrExecutionRelease(cdr.exec);
        ogmrAdapterRelease(adpCD);
    }

    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 8. Multithreaded Lock-Free Concurrent Sharing (All 5 Immutable Handles)   */
/* ========================================================================= */

TEST(CApiTcb, MultithreadedImmutableAssetSharing) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m1 = 0, m2 = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m1"), &m1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m2"), &m2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m2, 0.8, 0.1), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "strike", m2, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m1, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
    OgmrPattern pat = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    // ONE stateless OgmrAdapter shared lock-free across all 8 threads & 512 Executions!
    OgmrAdapter sharedAdp = nullptr;
    {
        AdapterHooks h{};
        h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 100.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        ASSERT_EQ(buildAdapter(ctx, h, &sharedAdp), OGMR_STATUS_OK);
    }

    constexpr int kThreads = 8;
    constexpr int kRunsPerThread = 64;
    std::atomic<int> passed{0};
    std::barrier startBarrier(kThreads);
    std::vector<std::thread> workers;
    workers.reserve(kThreads);

    for (int t = 0; t < kThreads; ++t) {
        workers.emplace_back([&, t]() {
            startBarrier.arrive_and_wait();
            for (int r = 0; r < kRunsPerThread; ++r) {
                // Exercise concurrent AddRef / Release on all 5 shared handles
                ogmrContextAddRef(ctx);
                ogmrLexiconAddRef(lex);
                ogmrPatternAddRef(pat);
                ogmrGraphAddRef(graph);
                ogmrAdapterAddRef(sharedAdp);

                // Concurrent read-only queries & JSON dump
                OgmrMeasureId qm = 0;
                OgmrConversionRoute qroute{};
                OgmrNodeInfo qni{};
                OgmrGraphEntryInfo qei{};
                bool queryOk = (ogmrLexiconFindMeasure(lex, sv("m2"), &qm) == OGMR_STATUS_OK && qm == m2 &&
                                ogmrLexiconGetConversionRoute(lex, m1, m2, &qroute) == OGMR_STATUS_OK &&
                                qroute.reachable == OGMR_TRUE && std::fabs(qroute.rate - 0.8) < 1e-12 &&
                                ogmrPatternGetNodeInfo(pat, 2u, &qni) == OGMR_STATUS_OK && qni.conceptId == c &&
                                ogmrGraphGetEntryAt(graph, 0u, &qei) == OGMR_STATUS_OK && qei.measureId == m1);
                if ((r % 16) == 0) {
                    std::string dumped;
                    queryOk = queryOk && (ogmrLexiconDumpJson(lex, collectStringSink, &dumped) == OGMR_STATUS_OK) &&
                              !dumped.empty();
                }

                OgmrGraph localGraph = nullptr;
                OgmrGraph useGraph = graph;
                if ((r % 8) == 0) {
                    OgmrGraphBuilder gb = nullptr;
                    OgmrInstanceId iid = 0;
                    if (ogmrGraphBuilderCreate(lex, &gb) == OGMR_STATUS_OK &&
                        ogmrGraphBuilderAddInstance(gb, pat, &iid) == OGMR_STATUS_OK &&
                        ogmrGraphBuilderBuild(gb, &localGraph) == OGMR_STATUS_OK) {
                        useGraph = localGraph;
                    } else {
                        useGraph = nullptr;
                    }
                    ogmrGraphBuilderRelease(gb);
                }

                double absorbed = 0.0;
                OgmrExecutionDesc edesc{{nullptr, 0}, static_cast<uint64_t>(t * 1000 + r), OGMR_STEP_MODE_FIXED};
                OgmrExecution exec = nullptr;
                if (queryOk && useGraph &&
                    ogmrExecutionCreate(useGraph, sharedAdp, &edesc, &exec) == OGMR_STATUS_OK &&
                    ogmrExecutionStep(exec, 1.0, &absorbed) == OGMR_STATUS_OK &&
                    ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_FINISHED &&
                    std::fabs(absorbed - 80.0) < 1e-12) {
                    passed.fetch_add(1, std::memory_order_relaxed);
                }
                ogmrExecutionRelease(exec);
                ogmrGraphRelease(localGraph);

                ogmrAdapterRelease(sharedAdp);
                ogmrGraphRelease(graph);
                ogmrPatternRelease(pat);
                ogmrLexiconRelease(lex);
                ogmrContextRelease(ctx);
            }
        });
    }
    for (auto& th : workers) th.join();
    EXPECT_EQ(passed.load(), kThreads * kRunsPerThread);

    ogmrAdapterRelease(sharedAdp);
    ogmrGraphRelease(graph);
    ogmrPatternRelease(pat);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 9. Adversarial Regression Suite (Tokens, Allocator Reentry, OOM, Enums)   */
/* ========================================================================= */

TEST(CApiTcb, ScopedTokensNeverAliasAcrossConsecutiveCallbacksOrAfterRelease) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId cAct = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "act", m, &cAct), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 2 auto-IN -> shared LIF (triggers 2 openIn, 2 stepIn, 2 mergeLoci) + finite pipe -> OUT(act) (2 stepStream)!
    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dLif{m, 0u, 100.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, cAct, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 0.5, kInf};
    OgmrChannelDesc e1Out{nIn1, nOut, OGMR_EXIT_KIND_NONE, 0.5, 5.0};
    OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1Out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct AliasState {
        OgmrChannelOpenContext savedOpen1 = nullptr;
        OgmrInChannelContext   savedIn1 = nullptr;
        OgmrOutChannelContext  savedOut1 = nullptr;
        OgmrLocusSink   savedSink1 = nullptr;
        int openCalls = 0;
        int inCalls = 0;
        int outCalls = 0;
        int mergeCalls = 0;
        OgmrStatus openAliasBw = OGMR_STATUS_OK;
        OgmrStatus openAliasLocus = OGMR_STATUS_OK;
        OgmrStatus openAliasClose = OGMR_STATUS_OK;
        OgmrStatus inAliasSupply = OGMR_STATUS_OK;
        OgmrStatus inAliasLocus = OGMR_STATUS_OK;
        OgmrStatus inAliasClose = OGMR_STATUS_OK;
        OgmrStatus outAliasConsume = OGMR_STATUS_OK;
        OgmrStatus outAliasMatch = OGMR_STATUS_OK;
        OgmrStatus outAliasLocus = OGMR_STATUS_OK;
        OgmrStatus outAliasClose = OGMR_STATUS_OK;
        OgmrStatus sinkAliasWrite = OGMR_STATUS_OK;
    } st;

    OgmrAdapter adp = nullptr;
    AdapterHooks hooks{};
    hooks.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext octx) {
        auto* s = static_cast<AliasState*>(ud);
        ++s->openCalls;
        if (s->openCalls == 1) {
            s->savedOpen1 = octx;
        } else if (s->openCalls == 2) {
            const uint64_t dummy = 42u;
            s->openAliasBw = ogmrChannelOpenContextSetBandwidth(s->savedOpen1, 5.0);
            s->openAliasLocus = ogmrChannelOpenContextSetOutLocus(s->savedOpen1, OgmrBytesView{&dummy, sizeof(dummy)});
            s->openAliasClose = ogmrChannelOpenContextClose(s->savedOpen1);
        }
    };
    hooks.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        auto* s = static_cast<AliasState*>(ud);
        ++s->inCalls;
        if (s->inCalls == 1) {
            s->savedIn1 = ictx;
        } else if (s->inCalls == 2) {
            const uint64_t dummy = 99u;
            s->inAliasSupply = ogmrInChannelContextSupply(s->savedIn1, 1.0);
            s->inAliasLocus = ogmrInChannelContextSetOutLocus(s->savedIn1, OgmrBytesView{&dummy, sizeof(dummy)});
            s->inAliasClose = ogmrInChannelContextClose(s->savedIn1);
        }
        (void)ogmrInChannelContextSupply(ictx, 20.0);
    };
    hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto* s = static_cast<AliasState*>(ud);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) return;
        ++s->outCalls;
        if (s->outCalls == 1) {
            s->savedOut1 = octx;
        } else if (s->outCalls == 2) {
            const uint64_t dummy = 77u;
            s->outAliasConsume = ogmrOutChannelContextConsume(s->savedOut1, 1.0);
            s->outAliasMatch = ogmrOutChannelContextAddMatch(s->savedOut1, OgmrBytesView{&dummy, sizeof(dummy)}, 0.5);
            s->outAliasLocus = ogmrOutChannelContextSetOutLocus(s->savedOut1, OgmrBytesView{&dummy, sizeof(dummy)});
            s->outAliasClose = ogmrOutChannelContextClose(s->savedOut1);
        }
        (void)ogmrOutChannelContextConsume(octx, info->budget);
    };
    hooks.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink sink) -> OgmrBool {
        auto* s = static_cast<AliasState*>(ud);
        ++s->mergeCalls;
        const uint64_t dummy = 7u;
        if (s->mergeCalls == 1) {
            s->savedSink1 = sink;
            EXPECT_EQ(ogmrLocusSinkWrite(sink, OgmrBytesView{&dummy, sizeof(dummy)}), OGMR_STATUS_OK);
            return OGMR_TRUE;
        }
        if (s->mergeCalls == 2) {
            s->sinkAliasWrite = ogmrLocusSinkWrite(s->savedSink1, OgmrBytesView{&dummy, sizeof(dummy)});
            return OGMR_FALSE;
        }
        return OGMR_FALSE;
    };
    ASSERT_EQ(buildAdapter(ctx, hooks, &adp), OGMR_STATUS_OK);

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &st), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &st), OGMR_STATUS_OK);

    EXPECT_GE(st.openCalls, 2);
    EXPECT_GE(st.inCalls, 2);
    EXPECT_GE(st.outCalls, 2);
    EXPECT_GE(st.mergeCalls, 2);
    EXPECT_EQ(st.openAliasBw, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.openAliasLocus, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.openAliasClose, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.inAliasSupply, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.inAliasLocus, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.inAliasClose, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.outAliasConsume, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.outAliasMatch, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.outAliasLocus, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.outAliasClose, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.sinkAliasWrite, OGMR_STATUS_INVALID_STATE);

    ogmrExecutionRelease(exec);

    // Even AFTER ogmrExecutionRelease, stale tokens safely return INVALID_STATE without dereference!
    const uint64_t postDummy = 123u;
    EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(st.savedOpen1, OgmrBytesView{&postDummy, sizeof(postDummy)}), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrInChannelContextClose(st.savedIn1), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrOutChannelContextClose(st.savedOut1), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrLocusSinkWrite(st.savedSink1, OgmrBytesView{&postDummy, sizeof(postDummy)}), OGMR_STATUS_INVALID_STATE);

    ogmrAdapterRelease(adp);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiTcb, CustomAllocatorReentrancyAndOutOfRangeEnumsAndOomChannelPublication) {
    // 1. Custom allocator reentry during ogmrExecutionStep
    {
        struct ReentAlloc {
            TrackingAllocator base;
            OgmrExecution targetExec = nullptr;
            OgmrExecution otherExec = nullptr;
            bool armed = false;
            bool triggered = false;
            OgmrStatus cancelStatus = OGMR_STATUS_OK;
            OgmrStatus stepStatus = OGMR_STATUS_OK;
            OgmrStatus otherStatus = OGMR_STATUS_INVALID_STATE;

            static void* OGMR_CALL allocFn(void* ud, size_t sz, size_t align) {
                auto* self = static_cast<ReentAlloc*>(ud);
                if (self->armed && !self->triggered && self->targetExec) {
                    self->triggered = true;
                    ogmrExecutionRelease(self->targetExec); // defensive no-op
                    self->cancelStatus = ogmrExecutionCancel(self->targetExec, nullptr);
                    self->stepStatus = ogmrExecutionStep(self->targetExec, 0.0, nullptr);
                    if (self->otherExec) {
                        self->otherStatus = ogmrExecutionStep(self->otherExec, 1.0, nullptr);
                    }
                }
                return TrackingAllocator::doAlloc(&self->base, sz, align);
            }
            static void* OGMR_CALL reallocFn(void* ud, void* ptr, size_t o, size_t n, size_t a) {
                return TrackingAllocator::doRealloc(&static_cast<ReentAlloc*>(ud)->base, ptr, o, n, a);
            }
            static void OGMR_CALL freeFn(void* ud, void* ptr, size_t sz, size_t a) {
                TrackingAllocator::doDealloc(&static_cast<ReentAlloc*>(ud)->base, ptr, sz, a);
            }
        } ra;

        OgmrAllocator alloc{&ra, ReentAlloc::allocFn, ReentAlloc::reallocFn, ReentAlloc::freeFn};
        OgmrContextDesc cdesc{&alloc, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "act", m, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        OgmrAdapter adp = nullptr;
        {
            AdapterHooks h{};
            h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 10.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            h.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            h.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        }

        OgmrExecution execA = nullptr, execB = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &execA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &execB), OGMR_STATUS_OK);
        ra.targetExec = execA;
        ra.otherExec = execB;
        ra.armed = true;

        EXPECT_EQ(ogmrExecutionStep(execA, 1.0, nullptr), OGMR_STATUS_OK);
        EXPECT_TRUE(ra.triggered);
        EXPECT_EQ(ra.cancelStatus, OGMR_STATUS_REENTRANT_CALL);
        EXPECT_EQ(ra.stepStatus, OGMR_STATUS_REENTRANT_CALL);
        EXPECT_EQ(ra.otherStatus, OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(execA), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(ogmrExecutionGetState(execB), OGMR_EXECUTION_STATE_FINISHED);

        ogmrExecutionRelease(execB);
        ogmrExecutionRelease(execA);
        ogmrAdapterRelease(adp);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ra.base.clean());
    }

    // 2. OOM during step + retry + cancel with zero leaks
    {
        TrackingAllocator ta;
        OgmrAllocator alloc = ta.vtable();
        OgmrContextDesc cdesc{&alloc, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "act", m, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 5.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct OomSt {
            std::vector<OgmrChannelId> opened;
            double absorbed = 0.0;
        };
        OgmrAdapter adp = nullptr;
        {
            AdapterHooks h{};
            h.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext) {
                static_cast<OomSt*>(ud)->opened.push_back(info->channelId);
            };
            h.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
                static_cast<OomSt*>(ud)->opened.push_back(info->channelId);
            };
            h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 10.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    static_cast<OomSt*>(ud)->absorbed += info->budget;
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                }
            };
            h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    static_cast<OomSt*>(ud)->absorbed += info->budget;
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                }
            };
            ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        }

        for (size_t faultDelta = 0; faultDelta < 25; ++faultDelta) {
            OomSt ost;
            ta.failAtCall = std::numeric_limits<size_t>::max();
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);

            ta.failAtCall = ta.totalAllocOps + faultDelta;
            OgmrStatus st1 = ogmrExecutionStep(exec, 1.0, &ost);
            ta.failAtCall = std::numeric_limits<size_t>::max();

            if (st1 == OGMR_STATUS_OUT_OF_MEMORY) {
                if (faultDelta == 0) {
                    EXPECT_TRUE(ost.opened.empty());
                    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &ost), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &ost), OGMR_STATUS_OK);
                    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
                    EXPECT_NEAR(ost.absorbed, 10.0, 1e-9);
                } else if (ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE) {
                    EXPECT_EQ(ogmrExecutionCancel(exec, &ost), OGMR_STATUS_OK);
                    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);
                }
            }
            ogmrExecutionRelease(exec);
        }

        ogmrAdapterRelease(adp);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean());
    }

    // 3. Out-of-range raw enum values cleanly rejected without UB
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "act", m, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);

        const uint32_t badVal1 = 0xFFFFFFFFu;
        const uint32_t badVal2 = 0x80000000u;
        OgmrChannelDesc badCh{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        std::memcpy(&badCh.exitKind, &badVal1, sizeof(uint32_t));
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &badCh), OGMR_STATUS_INVALID_ARGUMENT);
        std::memcpy(&badCh.exitKind, &badVal2, sizeof(uint32_t));
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &badCh), OGMR_STATUS_INVALID_ARGUMENT);

        OgmrChannelDesc goodCh{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &goodCh), OGMR_STATUS_OK);
        OgmrPattern pat = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrInstanceId i1 = 0, i2 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, pat, &i1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, pat, &i2), OGMR_STATUS_OK);
        OgmrGraphChannelDesc badGch{i1, n0, OGMR_EXIT_KIND_NONE, i2, n1, 1.0, 1.0};
        std::memcpy(&badGch.exitKind, &badVal1, sizeof(uint32_t));
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badGch), OGMR_STATUS_INVALID_ARGUMENT);
        ogmrGraphBuilderRelease(gb);
        ogmrPatternRelease(pat);

        OgmrAdapter adp = nullptr;
        ASSERT_EQ(buildAdapter(ctx, AdapterHooks{}, &adp), OGMR_STATUS_OK);

        OgmrExecutionDesc badExecDesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_FIXED};
        std::memcpy(&badExecDesc.stepMode, &badVal1, sizeof(uint32_t));
        OgmrExecution exec = reinterpret_cast<OgmrExecution>(0xCAFE);
        EXPECT_EQ(ogmrExecutionCreate(g, adp, &badExecDesc, &exec), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(exec, nullptr);
        std::memcpy(&badExecDesc.stepMode, &badVal2, sizeof(uint32_t));
        exec = reinterpret_cast<OgmrExecution>(0xBEEF);
        EXPECT_EQ(ogmrExecutionCreate(g, adp, &badExecDesc, &exec), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(exec, nullptr);

        ogmrAdapterRelease(adp);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }
}

/* ========================================================================= */
/* 10. Order-B Zero-Global-Alloc & Allocator Reentrancy                      */
/* ========================================================================= */

TEST(CApiTcb, OrderBZeroGlobalAllocAndAllocatorReentryOnReleaseAndScopedMutators) {
    // 1. Order-B with 2049 isolated auto-IN nodes: ZERO global operator new!
    {
        TrackingAllocator ta;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cd{&vt, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc nd{m, 0u, 0.0, 0.0, 0u, nullptr};
        for (int i = 0; i < 2049; ++i) {
            OgmrNodeId nid = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &nid), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        OgmrStatus buildSt = OGMR_STATUS_INVALID_STATE;
        {
            ForbidGlobalNewGuard noGlobalNew;
            buildSt = ogmrPatternBuilderBuildGraph(pb, &g);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        ASSERT_EQ(buildSt, OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_GT(ta.allocCount, 0u);
        EXPECT_TRUE(ta.clean());
    }

    // 2. Allocator reentry during ogmrExecutionRelease deallocate() AND scoped mutators!
    {
        struct ReentryAlloc {
            TrackingAllocator inner;
            OgmrExecution targetExec = nullptr;
            OgmrChannelOpenContext activeOpen = nullptr;
            OgmrInChannelContext activeIn = nullptr;
            OgmrOutChannelContext activeOut = nullptr;
            bool inReleaseProbe = false;
            bool inScopedProbe = false;
            bool releaseReentrantBlocked = false;
            bool openScopedReentrantBlocked = false;
            bool inScopedReentrantBlocked = false;
            bool outScopedReentrantBlocked = false;

            static void* OGMR_CALL doAlloc(void* ud, size_t sz, size_t al) {
                auto* self = static_cast<ReentryAlloc*>(ud);
                if (self->inScopedProbe) {
                    const char x[4] = {'b', 'a', 'd', '!'};
                    if (self->activeOpen &&
                        ogmrChannelOpenContextSetOutLocus(self->activeOpen, OgmrBytesView{x, 4}) == OGMR_STATUS_INVALID_STATE) {
                        self->openScopedReentrantBlocked = true;
                    }
                    if (self->activeIn &&
                        ogmrInChannelContextSetOutLocus(self->activeIn, OgmrBytesView{x, 4}) == OGMR_STATUS_INVALID_STATE) {
                        self->inScopedReentrantBlocked = true;
                    }
                    if (self->activeOut &&
                        ogmrOutChannelContextSetOutLocus(self->activeOut, OgmrBytesView{x, 4}) == OGMR_STATUS_INVALID_STATE &&
                        ogmrOutChannelContextAddMatch(self->activeOut, OgmrBytesView{x, 4}, 0.5) == OGMR_STATUS_INVALID_STATE) {
                        self->outScopedReentrantBlocked = true;
                    }
                }
                return TrackingAllocator::doAlloc(&self->inner, sz, al);
            }

            static void* OGMR_CALL doRealloc(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t al) {
                auto* self = static_cast<ReentryAlloc*>(ud);
                if (self->inScopedProbe && self->activeOpen) {
                    const char x[4] = {'r', 'e', 'a', 'l'};
                    if (ogmrChannelOpenContextSetOutLocus(self->activeOpen, OgmrBytesView{x, 4}) == OGMR_STATUS_INVALID_STATE) {
                        self->openScopedReentrantBlocked = true;
                    }
                }
                return TrackingAllocator::doRealloc(&self->inner, ptr, oldSz, newSz, al);
            }

            static void OGMR_CALL doDealloc(void* ud, void* ptr, size_t sz, size_t al) {
                auto* self = static_cast<ReentryAlloc*>(ud);
                if (self->inReleaseProbe && self->targetExec) {
                    ogmrExecutionRelease(self->targetExec); // defensive no-op (zero double-free!)
                    const OgmrStatus stStep = ogmrExecutionStep(self->targetExec, 1.0, nullptr);
                    const OgmrStatus stCan  = ogmrExecutionCancel(self->targetExec, nullptr);
                    if (stStep == OGMR_STATUS_REENTRANT_CALL && stCan == OGMR_STATUS_REENTRANT_CALL) {
                        self->releaseReentrantBlocked = true;
                    }
                }
                TrackingAllocator::doDealloc(&self->inner, ptr, sz, al);
            }
        } ra;

        OgmrAllocator vt{&ra, ReentryAlloc::doAlloc, ReentryAlloc::doRealloc, ReentryAlloc::doDealloc};
        OgmrContextDesc cd{&vt, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "c", m, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc ch0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        OgmrAdapter adp = nullptr;
        AdapterHooks hooks{};
        hooks.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext octx) {
            auto* r = static_cast<ReentryAlloc*>(ud);
            r->activeOpen = octx;
            r->inScopedProbe = true;
            std::vector<uint8_t> big1(64, 0x11u);
            std::vector<uint8_t> big2(128, 0x22u);
            (void)ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{big1.data(), big1.size()});
            (void)ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{big2.data(), big2.size()});
            r->inScopedProbe = false;
            r->activeOpen = nullptr;
        };
        hooks.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto* r = static_cast<ReentryAlloc*>(ud);
            r->activeIn = ictx;
            r->inScopedProbe = true;
            std::vector<uint8_t> big(96, 0x2Au);
            (void)ogmrInChannelContextSetOutLocus(ictx, OgmrBytesView{big.data(), big.size()});
            r->inScopedProbe = false;
            r->activeIn = nullptr;
            (void)ogmrInChannelContextSupply(ictx, 5.0);
        };
        hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto* r = static_cast<ReentryAlloc*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) return;
            r->activeOut = octx;
            r->inScopedProbe = true;
            std::vector<uint8_t> big(96, 0x33u);
            (void)ogmrOutChannelContextSetOutLocus(octx, OgmrBytesView{big.data(), big.size()});
            (void)ogmrOutChannelContextAddMatch(octx, OgmrBytesView{big.data(), big.size()}, 0.25);
            r->inScopedProbe = false;
            r->activeOut = nullptr;
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        };
        ASSERT_EQ(buildAdapter(ctx, hooks, &adp), OGMR_STATUS_OK);

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ra.targetExec = exec;
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &ra), OGMR_STATUS_OK);
        EXPECT_TRUE(ra.openScopedReentrantBlocked);
        EXPECT_TRUE(ra.inScopedReentrantBlocked);
        EXPECT_TRUE(ra.outScopedReentrantBlocked);

        ra.inReleaseProbe = true;
        ogmrExecutionRelease(exec);
        ra.inReleaseProbe = false;
        ra.targetExec = nullptr;
        EXPECT_TRUE(ra.releaseReentrantBlocked);

        ogmrAdapterRelease(adp);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ra.inner.clean());
    }
}

/* ========================================================================= */
/* 11. OOM Callback-to-Commit & Pre-Reservation Boundaries                   */
/* ========================================================================= */

TEST(CApiTcb, OomCallbackCommitBoundariesAndPersistentNotifications) {
    // 1. settleOutChAt callback-to-commit OOM boundary (FLOW + MATCH + REST + AddMatch + Close)
    bool sawMatchAccepted = false;
    bool sawMatchOom = false;
    for (size_t faultDelta = 0; faultDelta < 40; ++faultDelta) {
        TrackingAllocator ta;
        OgmrAllocator ca = ta.vtable();
        OgmrContextDesc cdesc{&ca, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId cAct = 0, cFlow = 0, cMatch = 0, cRest = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("M"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "Act", m, &cAct), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "Flow", m, &cFlow), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "Match", m, &cMatch), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "Rest", m, &cRest), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dAct{m, cAct, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dFlow{m, cFlow, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dMatch{m, cMatch, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dRest{m, cRest, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn = 0, nAct = 0, nFlow = 0, nMatch = 0, nRest = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dAct, &nAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dFlow, &nFlow), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dMatch, &nMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dRest, &nRest), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nAct, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eF{nAct, nFlow, OGMR_EXIT_KIND_FLOW, 0.2, kInf};
        OgmrChannelDesc eM{nAct, nMatch, OGMR_EXIT_KIND_MATCH, 0.5, kInf};
        OgmrChannelDesc eR{nAct, nRest, OGMR_EXIT_KIND_REST, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eF), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eM), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eR), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct SettleSt {
            OgmrConceptId cAct = 0, cFlow = 0, cMatch = 0, cRest = 0;
            int actStepCalls = 0;
            bool actClosed = false;
            bool matchAccepted = false;
            bool matchOom = false;
            double flowAbs = 0.0;
            double matchAbs = 0.0;
            double restAbs = 0.0;
            double unhAbs = 0.0;

            static void handleOut(SettleSt* s, OgmrConceptId cid, double budget, bool isStream, OgmrOutChannelContext octx) {
                if (cid == s->cAct) {
                    ++s->actStepCalls;
                    const uint64_t hit = 0xDEADBEEFull;
                    OgmrStatus mst = ogmrOutChannelContextAddMatch(octx, OgmrBytesView{&hit, sizeof(hit)}, 0.4);
                    EXPECT_TRUE(mst == OGMR_STATUS_OK || mst == OGMR_STATUS_OUT_OF_MEMORY);
                    if (mst == OGMR_STATUS_OK) s->matchAccepted = true;
                    else if (mst == OGMR_STATUS_OUT_OF_MEMORY) s->matchOom = true;
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, 2.0), OGMR_STATUS_OK);
                    if (isStream) EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                    return;
                }
                if (cid == s->cFlow) {
                    s->flowAbs += budget;
                    (void)ogmrOutChannelContextConsume(octx, budget);
                } else if (cid == s->cMatch) {
                    s->matchAbs += budget;
                    (void)ogmrOutChannelContextConsume(octx, budget);
                } else if (cid == s->cRest) {
                    s->restAbs += budget;
                    (void)ogmrOutChannelContextConsume(octx, budget);
                } else if (cid == OGMR_CONCEPT_ID_NONE) {
                    EXPECT_EQ(octx, nullptr);
                    s->unhAbs += budget;
                }
            }
        } ss{cAct, cFlow, cMatch, cRest};

        OgmrAdapter adp = nullptr;
        {
            AdapterHooks h{};
            h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 10.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                SettleSt::handleOut(static_cast<SettleSt*>(ud), info->conceptId, info->budget, false, octx);
            };
            h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                SettleSt::handleOut(static_cast<SettleSt*>(ud), info->conceptId, info->budget, true, octx);
            };
            h.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
                auto* s = static_cast<SettleSt*>(ud);
                if (info->conceptId == s->cAct) s->actClosed = true;
            };
            ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        }

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ta.failAtCall = ta.totalAllocOps + faultDelta;
        const OgmrStatus st1 = ogmrExecutionStep(exec, 1.0, &ss);
        ta.failAtCall = std::numeric_limits<size_t>::max();
        ASSERT_TRUE(st1 == OGMR_STATUS_OK || st1 == OGMR_STATUS_OUT_OF_MEMORY);
        if (ss.actStepCalls > 0) {
            EXPECT_TRUE(ss.actClosed) << "Lost close after stepChannel at faultDelta=" << faultDelta;
        }
        if (st1 == OGMR_STATUS_OUT_OF_MEMORY && ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &ss), OGMR_STATUS_OK);
        }
        EXPECT_EQ(ss.actStepCalls, 1) << "Duplicate stepChannel call at faultDelta=" << faultDelta;
        EXPECT_TRUE(ss.actClosed);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        // 10.0 = 2.0 (consumed) + 2.0 (FLOW) + 6.0 (MATCH+REST+unhandled)
        EXPECT_NEAR(ss.flowAbs, 2.0, 1e-9);
        if (ss.matchAccepted) {
            EXPECT_NEAR(ss.matchAbs, 1.2, 1e-9);
            EXPECT_NEAR(ss.restAbs, 1.8, 1e-9);
            EXPECT_NEAR(ss.unhAbs, 3.0, 1e-9);
        } else {
            EXPECT_NEAR(ss.matchAbs, 0.0, 1e-9);
            EXPECT_NEAR(ss.restAbs, 3.0, 1e-9);
            EXPECT_NEAR(ss.unhAbs, 3.0, 1e-9);
        }
        if (ss.matchAccepted) sawMatchAccepted = true;
        if (ss.matchOom) sawMatchOom = true;

        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean()) << "Leak at settle faultDelta=" << faultDelta;
    }
    EXPECT_TRUE(sawMatchAccepted);
    EXPECT_TRUE(sawMatchOom);

    // 2. Persistent OUT(NONE) notification preserved on retry; zero stepChannel during cancel
    for (int testCancel = 0; testCancel < 2; ++testCancel) {
        for (size_t faultDelta = 0; faultDelta < 28; ++faultDelta) {
            TrackingAllocator ta;
            OgmrAllocator ca = ta.vtable();
            OgmrContextDesc cdesc{&ca, 0u, 0.0};
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m = 0;
            OgmrConceptId cSink = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("M"), &m), OGMR_STATUS_OK);
            ASSERT_EQ(addSimpleConcept(lb, "Sink", m, &cSink), OGMR_STATUS_OK);
            OgmrLexicon lex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
            OgmrNodeDesc dLif{m, OGMR_CONCEPT_ID_NONE, 100.0, 1.0, 0, nullptr};
            OgmrNodeDesc dOut{m, cSink, 0.0, 0.0, 0, nullptr};
            OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 0.4, kInf};
            OgmrChannelDesc e1{nIn, nOut, OGMR_EXIT_KIND_NONE, 0.5, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            struct PersistSt {
                int inSteps = 0;
                int unhOpens = 0;
                int unhCloses = 0;
                bool inClosedCancelled = false;
                bool inCancel = false;
                int stepCallsDuringCancel = 0;
                double unhNotified = 0.0;
            } ps;
            OgmrAdapter adp = nullptr;
            {
                AdapterHooks h{};
                h.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                    auto* s = static_cast<PersistSt*>(ud);
                    if (s->inCancel) ++s->stepCallsDuringCancel;
                    ++s->inSteps;
                    (void)ogmrInChannelContextSupply(ictx, (s->inSteps == 1) ? 10.0 : 0.0);
                };
                h.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
                    auto* s = static_cast<PersistSt*>(ud);
                    if (info->reason == OGMR_CLOSE_REASON_CANCELLED) s->inClosedCancelled = true;
                };
                h.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
                    if (info->conceptId == OGMR_CONCEPT_ID_NONE) ++static_cast<PersistSt*>(ud)->unhOpens;
                };
                h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                    auto* s = static_cast<PersistSt*>(ud);
                    if (s->inCancel) ++s->stepCallsDuringCancel;
                    if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                        EXPECT_EQ(octx, nullptr);
                        s->unhNotified += info->budget;
                        return;
                    }
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                };
                h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                    auto* s = static_cast<PersistSt*>(ud);
                    if (s->inCancel) ++s->stepCallsDuringCancel;
                    if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                        EXPECT_EQ(octx, nullptr);
                        s->unhNotified += info->budget;
                        return;
                    }
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                };
                h.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
                    if (info->conceptId == OGMR_CONCEPT_ID_NONE) ++static_cast<PersistSt*>(ud)->unhCloses;
                };
                ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
            }

            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
            ta.failAtCall = ta.totalAllocOps + faultDelta;
            const OgmrStatus st1 = ogmrExecutionStep(exec, 1.0, &ps);
            ta.failAtCall = std::numeric_limits<size_t>::max();
            ASSERT_TRUE(st1 == OGMR_STATUS_OK || st1 == OGMR_STATUS_OUT_OF_MEMORY);
            if (st1 == OGMR_STATUS_OUT_OF_MEMORY) {
                if (testCancel) {
                    ps.inCancel = true;
                    ASSERT_EQ(ogmrExecutionCancel(exec, &ps), OGMR_STATUS_OK);
                    ps.inCancel = false;
                    EXPECT_EQ(ps.stepCallsDuringCancel, 0);
                    if (ps.inSteps > 0) EXPECT_TRUE(ps.inClosedCancelled);
                } else {
                    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &ps), OGMR_STATUS_OK);
                }
            }
            EXPECT_EQ(ps.unhOpens, 0);
            EXPECT_EQ(ps.unhCloses, 0);
            if (!testCancel) {
                EXPECT_GT(ps.unhNotified, 0.0)
                    << "Lost persistent OUT(NONE) notification on retry at faultDelta=" << faultDelta;
            }
            ogmrExecutionRelease(exec);
            ogmrAdapterRelease(adp);
            ogmrGraphRelease(g);
            ogmrLexiconRelease(lex);
            ogmrContextRelease(ctx);
            EXPECT_TRUE(ta.clean()) << "Leak at persist faultDelta=" << faultDelta;
        }
    }

    // 3. Multi-IN Stage-1 pre-reservation OOM boundary
    {
        TrackingAllocator ta;
        OgmrAllocator ca = ta.vtable();
        OgmrContextDesc cdesc{&ca, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId cSink = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("M"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "Sink", m, &cSink), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dOut{m, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn1 = 0, nIn2 = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn1, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nIn2, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct TwoInSt {
            int inOpens = 0;
            int inSteps = 0;
            double outAbs = 0.0;
        };
        OgmrAdapter adp = nullptr;
        {
            AdapterHooks h{};
            h.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext) {
                ++static_cast<TwoInSt*>(ud)->inOpens;
            };
            h.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                ++static_cast<TwoInSt*>(ud)->inSteps;
                (void)ogmrInChannelContextSupply(ictx, 7.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    static_cast<TwoInSt*>(ud)->outAbs += info->budget;
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                }
            };
            h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    static_cast<TwoInSt*>(ud)->outAbs += info->budget;
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                }
            };
            ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        }

        bool hitPreReserveOom = false;
        for (size_t faultDelta = 0; faultDelta < 16; ++faultDelta) {
            TwoInSt ts{};
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
            ta.failAtCall = ta.totalAllocOps + faultDelta;
            const OgmrStatus st1 = ogmrExecutionStep(exec, 1.0, &ts);
            ta.failAtCall = std::numeric_limits<size_t>::max();
            ASSERT_TRUE(st1 == OGMR_STATUS_OK || st1 == OGMR_STATUS_OUT_OF_MEMORY);
            if (st1 == OGMR_STATUS_OUT_OF_MEMORY) {
                EXPECT_TRUE(ts.inSteps == 0 || ts.inSteps == 2)
                    << "Partial Stage-1 IN commit at faultDelta=" << faultDelta << " inSteps=" << ts.inSteps;
                if (ts.inOpens == 2 && ts.inSteps == 0) hitPreReserveOom = true;
                EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
                ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &ts), OGMR_STATUS_OK);
            }
            EXPECT_EQ(ts.inSteps, 2);
            EXPECT_NEAR(ts.outAbs, 14.0, 1e-9);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
            ogmrExecutionRelease(exec);
        }
        EXPECT_TRUE(hitPreReserveOom);

        ogmrAdapterRelease(adp);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean());
    }
}

/* ========================================================================= */
/* 12. 256-SCC Cyclic Solver Zero-Global-New & Merge Locus Alignment         */
/* ========================================================================= */

TEST(CApiTcb, Cyclic256SccZeroGlobalNewAndEmptyMergeLocusAlignment) {
    // 1. 260 independent finitely fed router SCCs + cyclic 0.5 router loop -> ZERO global ::operator new!
    {
        TrackingAllocator ta;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cd{&vt, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "act", m, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);

        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m, c, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId in0 = 0, r0 = 0, w0 = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &in0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &r0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &w0), OGMR_STATUS_OK);
        OgmrChannelDesc eInR0{in0, r0, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        OgmrChannelDesc eLoop{r0, r0, OGMR_EXIT_KIND_NONE, 0.5, 100.0};
        OgmrChannelDesc eR0W0{r0, w0, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eInR0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eLoop), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eR0W0), OGMR_STATUS_OK);

        for (int i = 0; i < 260; ++i) {
            OgmrNodeId ri = 0, wi = 0, ini = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &ri), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &wi), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &ini), OGMR_STATUS_OK);
            OgmrChannelDesc e1{ini, ri, OGMR_EXIT_KIND_NONE, 1.0, 2.0};
            OgmrChannelDesc e2{ri, wi, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        }

        OgmrGraph g = nullptr;
        OgmrStatus buildSt = OGMR_STATUS_INVALID_STATE;
        {
            ForbidGlobalNewGuard noGlobalNew;
            buildSt = ogmrPatternBuilderBuildGraph(pb, &g);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        ASSERT_EQ(buildSt, OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        bool sawCyclicTopoB1 = false;
        OgmrAdapter adp = nullptr;
        {
            AdapterHooks h{};
            h.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
                if (std::fabs(info->topologyBandwidth - 1.0) < 1e-12) {
                    *static_cast<bool*>(ud) = true;
                }
            };
            h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 1.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            h.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            h.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        }

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &sawCyclicTopoB1), OGMR_STATUS_OK);
        EXPECT_TRUE(sawCyclicTopoB1);

        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_GT(ta.allocCount, 0u);
        EXPECT_TRUE(ta.clean());
    }

    // 2. mergeLoci with empty (size == 0 -> data == NULL) AND non-empty locus alignment
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "act", m, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, 5.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m, c, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId in0 = 0, in1 = 0, lif = 0, out = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &in0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &in1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &lif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &out), OGMR_STATUS_OK);
        OgmrChannelDesc e0{in0, lif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{in1, lif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{lif, out, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct AlignSt {
            int openIdx = 0;
            bool sawEmptyNull = false;
            bool sawNonEmptyAligned = false;
        } as;
        OgmrAdapter adp = nullptr;
        {
            AdapterHooks h{};
            h.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext octx) {
                auto* s = static_cast<AlignSt*>(ud);
                if (s->openIdx++ == 0) {
                    EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{nullptr, 0u}), OGMR_STATUS_OK);
                } else {
                    const uint8_t payload[19] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19};
                    EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{payload, sizeof(payload)}), OGMR_STATUS_OK);
                }
            };
            h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 3.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            h.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            h.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            h.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
                auto* s = static_cast<AlignSt*>(ud);
                constexpr size_t kMinAlign = std::max<size_t>(16u, alignof(std::max_align_t));
                EXPECT_EQ(count, 2u);
                for (uint32_t i = 0; i < count; ++i) {
                    if (entries[i].locus.size == 0u) {
                        EXPECT_EQ(entries[i].locus.data, nullptr);
                        s->sawEmptyNull = true;
                    } else {
                        EXPECT_EQ(reinterpret_cast<uintptr_t>(entries[i].locus.data) % kMinAlign, 0u);
                        s->sawNonEmptyAligned = true;
                    }
                }
                (void)ogmrLocusSinkWrite(sink, entries[0].locus);
                return OGMR_TRUE;
            };
            ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        }

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &as), OGMR_STATUS_OK);
        EXPECT_TRUE(as.sawEmptyNull);
        EXPECT_TRUE(as.sawNonEmptyAligned);
        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }
}

/* ========================================================================= */
/* 13. Allocator Interposition, Builder Reentrancy, Recycling & Last-Owner   */
/* ========================================================================= */

#if defined(OGMR_STATIC) && !defined(__SANITIZE_ADDRESS__)
TEST(CApiTcb, GlobalNewInterpositionGuard) {
    constexpr std::align_val_t a{64};
    g_globalNewViolations = 0;
    g_forbidGlobalNew = true;
    void* p = ::operator new(3);
    void* q = ::operator new[](3);
    void* r = ::operator new(3, std::nothrow);
    void* s = ::operator new[](3, std::nothrow);
    void* ap = ::operator new(3, a);
    void* aq = ::operator new[](3, a);
    void* ar = ::operator new(3, a, std::nothrow);
    void* as = ::operator new[](3, a, std::nothrow);
    g_forbidGlobalNew = false;
    EXPECT_EQ(g_globalNewViolations, 8u);
    EXPECT_NE(r, nullptr);
    EXPECT_NE(s, nullptr);
    for (void* ptr : {ap, aq, ar, as}) {
        EXPECT_NE(ptr, nullptr);
        EXPECT_EQ(reinterpret_cast<uintptr_t>(ptr) % 64u, 0u);
    }
    ::operator delete(p, size_t{3});
    ::operator delete[](q, size_t{3});
    ::operator delete(r, std::nothrow);
    ::operator delete[](s, std::nothrow);
    ::operator delete(ap, size_t{3}, a);
    ::operator delete[](aq, size_t{3}, a);
    ::operator delete(ar, a, std::nothrow);
    ::operator delete[](as, a, std::nothrow);
}
#endif

struct ConversionCosts { size_t calls, bytes; };

static void runConversionAllocationCase(bool direct, bool extended, size_t failSite, ConversionCosts& costs) {
    TrackingAllocator ta;
    OgmrAllocator vt = ta.vtable();
    OgmrContextDesc cd{&vt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId measures[7]{};
    const char names[] = "abcdefg";
    for (size_t i = 0; i < 7; ++i) {
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, {names + i, 1}, &measures[i]), OGMR_STATUS_OK);
        if (i > 0) {
            const double rate = extended ? std::ldexp(1.0, i <= 3 ? 200 : -200) : 1.0;
            ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, measures[i - 1], measures[i], rate, 0.0), OGMR_STATUS_OK);
        }
    }
    OgmrConceptId sink = 0;
    ASSERT_EQ(addSimpleConcept(lb, "out", measures[6], &sink), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId prev = 0;
    for (size_t i = 0; i < 7; i += direct ? 6 : 1) {
        OgmrNodeId id = 0;
        OgmrNodeDesc nd{measures[i], i == 6 ? sink : 0u, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &id), OGMR_STATUS_OK);
        if (i > 0) {
            OgmrChannelDesc edge{prev, id, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &edge), OGMR_STATUS_OK);
        }
        prev = id;
    }
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct Delivery { double amount = 0.0; int inputs = 0, outputs = 0; } received;
    OgmrAdapter adp = nullptr;
    {
        AdapterHooks h{};
        h.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            ++static_cast<Delivery*>(ud)->inputs;
            (void)ogmrInChannelContextSupply(ictx, 0x1p200);
            (void)ogmrInChannelContextClose(ictx);
        };
        h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                auto& delivery = *static_cast<Delivery*>(ud);
                ++delivery.outputs;
                delivery.amount += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                auto& delivery = *static_cast<Delivery*>(ud);
                ++delivery.outputs;
                delivery.amount += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
    }

    OgmrExecution exec = nullptr;
    OgmrStatus createStatus{}, stepStatus{}, finalStatus{};
    OgmrExecutionState state = OGMR_EXECUTION_STATE_ACTIVE;
    bool balanced = false;
    {
        ForbidGlobalNewGuard noGlobalNew;
        createStatus = ogmrExecutionCreate(graph, adp, nullptr, &exec);
        const size_t before = ta.totalAllocOps;
        const size_t bytesBefore = ta.totalBytes;
        if (failSite) ta.failAtCall = before + failSite - 1;
        stepStatus = exec ? ogmrExecutionStep(exec, 1.0, &received) : OGMR_STATUS_INVALID_STATE;
        costs = {ta.totalAllocOps - before, ta.totalBytes - bytesBefore};
        ta.failAtCall = std::numeric_limits<size_t>::max();
        finalStatus = stepStatus == OGMR_STATUS_OUT_OF_MEMORY ? ogmrExecutionStep(exec, 1.0, &received) : stepStatus;
        state = exec ? ogmrExecutionGetState(exec) : OGMR_EXECUTION_STATE_ACTIVE;
        balanced = exec && exec->isLedgerBalanced(1e-9);
        ogmrExecutionRelease(exec);
        EXPECT_EQ(noGlobalNew.violations(), 0u);
    }
    EXPECT_TRUE(balanced);
    EXPECT_EQ(createStatus, OGMR_STATUS_OK);
    EXPECT_EQ(stepStatus, failSite ? OGMR_STATUS_OUT_OF_MEMORY : OGMR_STATUS_OK);
    EXPECT_EQ(finalStatus, OGMR_STATUS_OK);
    EXPECT_EQ(state, OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_EQ(received.inputs, 1);
    EXPECT_EQ(received.outputs, 1);
    EXPECT_EQ(received.amount, 0x1p200);
    ogmrAdapterRelease(adp);
    ogmrGraphRelease(graph);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

TEST(CApiTcb, ExtendedConversionUsesCustomAllocator) {
    ConversionCosts chain{}, control{}, extended{};
    ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(false, true, 0, chain));
    ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(true, false, 0, control));
    ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(true, true, 0, extended));
    ASSERT_GT(control.calls, 0u);
    ASSERT_GT(chain.calls, 0u);
    for (size_t site = 1; site <= chain.calls; ++site) {
        SCOPED_TRACE(site);
        ConversionCosts interrupted{};
        ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(false, true, site, interrupted));
    }
    for (size_t site = 1; site <= extended.calls; ++site) {
        SCOPED_TRACE(site);
        ConversionCosts interrupted{};
        ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(true, true, site, interrupted));
    }
}

TEST(CApiTcb, BoundMeasurePrecedence) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m1 = 0, m2 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m1"), &m1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m2"), &m2), OGMR_STATUS_OK);
    OgmrConceptId b = 0, u = 0, wl = 0;
    ASSERT_EQ(addSimpleConcept(lb, "bound", m1, &b), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "unbound", OGMR_MEASURE_ID_NONE, &u), OGMR_STATUS_OK);
    OgmrMeasureId wlArr[2] = {m1, m2};
    OgmrConceptDesc wlDesc{sv("wl"), 2u, 0u, wlArr, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &wlDesc, &wl), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    // Bound / whitelist concepts reject disallowed measure IDs with INVALID_ARGUMENT before lookup
    OgmrNodeDesc nd{99999u, b, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId id = 42;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &id), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);

    nd.conceptId = wl;
    id = 42;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &id), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);

    // Unbound concept falls through to lexicon lookup -> NOT_FOUND
    nd.conceptId = u;
    id = 42;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &id), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);

    ogmrPatternBuilderRelease(pb);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

namespace {

struct BuilderHooks {
    TrackingAllocator ta;
    OgmrContext ctx = nullptr;
    OgmrLexiconBuilder lb = nullptr;
    OgmrPatternBuilder pb = nullptr;
    OgmrGraphBuilder gb = nullptr;
    OgmrAdapterBuilder ab = nullptr;
    OgmrLexicon lex = nullptr;
    OgmrPattern pattern = nullptr;
    OgmrNodeDesc node{1, 0, 0.0, 0.0, 0, nullptr};
    OgmrChannelDesc edge{1, 2, OGMR_EXIT_KIND_NONE, 0.5, 1.0};
    OgmrGraphChannelDesc wire{1, 1, OGMR_EXIT_KIND_NONE, 2, 2, 0.5, 1.0};
    enum Kind { Lex = 0, Pattern = 1, Graph = 2, Adapter = 3, Idle = 4 } active = Idle;
    bool inside = false, releasing = false;
    size_t probes[4][3]{};
    size_t finalProbes[4]{};

    void probe(size_t hook, const void* freed = nullptr) {
        if (active == Idle || inside) return;
        inside = true;
        ++probes[active][hook];
        const auto busy = OGMR_STATUS_REENTRANT_CALL;
        OgmrGraph graph = nullptr;
        OgmrJsonError jerr{};
        if (active == Lex) {
            if (releasing && freed == lb) ++finalProbes[Lex];
            OgmrMeasureId m = 77;
            OgmrConceptId c = 88;
            OgmrMeasureId m1 = 1u;
            OgmrConceptDesc desc{sv("nested"), 1u, 0u, &m1, nullptr};
            OgmrLexicon result = lex;
            EXPECT_EQ(ogmrLexiconBuilderImport(lb, lex), busy);
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("nested"), &m), busy);
            EXPECT_EQ(m, OGMR_MEASURE_ID_NONE);
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, 1, 2, 1.0, 0.0), busy);
            EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &desc, &c), busy);
            EXPECT_EQ(c, OGMR_CONCEPT_ID_NONE);
            EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv("{}"), &jerr), busy);
            EXPECT_EQ(ogmrLexiconBuilderClear(lb), busy);
            EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &result), busy);
            EXPECT_EQ(result, nullptr);
            ogmrLexiconBuilderRelease(lb);
        } else if (active == Pattern) {
            if (releasing && freed == pb) ++finalProbes[Pattern];
            OgmrPattern result = reinterpret_cast<OgmrPattern>(this);
            OgmrNodeId id = 42;
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &node, &id), busy);
            EXPECT_EQ(id, OGMR_NODE_ID_NONE);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &edge), busy);
            EXPECT_EQ(ogmrPatternBuilderLoadJson(pb, sv("{}"), &jerr), busy);
            EXPECT_EQ(ogmrPatternBuilderClear(pb), busy);
            EXPECT_EQ(ogmrPatternBuilderBuild(pb, &result), busy);
            EXPECT_EQ(result, nullptr);
            graph = reinterpret_cast<OgmrGraph>(this);
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), busy);
            EXPECT_EQ(graph, nullptr);
            ogmrPatternBuilderRelease(pb);
        } else if (active == Graph) {
            if (releasing && freed == gb) ++finalProbes[Graph];
            OgmrInstanceId id = 42;
            EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, pattern, &id), busy);
            EXPECT_EQ(id, OGMR_INSTANCE_ID_NONE);
            EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &wire), busy);
            EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv("{}"), &jerr), busy);
            EXPECT_EQ(ogmrGraphBuilderClear(gb), busy);
            graph = reinterpret_cast<OgmrGraph>(this);
            EXPECT_EQ(ogmrGraphBuilderBuild(gb, &graph), busy);
            EXPECT_EQ(graph, nullptr);
            ogmrGraphBuilderRelease(gb);
        } else if (active == Adapter) {
            if (releasing && freed == ab) ++finalProbes[Adapter];
            OgmrAdapter adpRes = reinterpret_cast<OgmrAdapter>(this);
            EXPECT_EQ(ogmrAdapterBuilderSetInChannelOpen(ab, noopOpenIn), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetInChannelStep(ab, noopStepIn), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetInChannelClose(ab, noopCloseIn), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetOutChannelOpen(ab, noopOpenOut), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetOutChannelPulse(ab, noopStepPulse), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetOutChannelStream(ab, noopStepStream), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetOutChannelClose(ab, noopCloseOut), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetMergeLoci(ab, nullptr), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetDiagnostic(ab, nullptr), busy);
            EXPECT_EQ(ogmrAdapterBuilderClear(ab), busy);
            EXPECT_EQ(ogmrAdapterBuilderBuild(ab, &adpRes), busy);
            EXPECT_EQ(adpRes, nullptr);
            ogmrAdapterBuilderRelease(ab);
        }

        // Independent builders on the same context remain completely unblocked!
        OgmrLexiconBuilder independent = nullptr;
        OgmrLexicon own = nullptr;
        OgmrMeasureId id = 0;
        EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &independent), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(independent, sv("own"), &id), OGMR_STATUS_OK);
        EXPECT_NE(id, OGMR_MEASURE_ID_NONE);
        EXPECT_EQ(ogmrLexiconBuilderBuild(independent, &own), OGMR_STATUS_OK);
        OgmrPatternBuilder otherPattern = nullptr;
        OgmrPattern built = nullptr;
        OgmrNodeDesc nd{id, 0, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nodeId = 0;
        EXPECT_EQ(ogmrPatternBuilderCreate(own, &otherPattern), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(otherPattern, &nd, &nodeId), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderBuild(otherPattern, &built), OGMR_STATUS_OK);
        OgmrGraphBuilder otherGraph = nullptr;
        OgmrInstanceId instance = 0;
        EXPECT_EQ(ogmrGraphBuilderCreate(own, &otherGraph), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddInstance(otherGraph, built, &instance), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderBuild(otherGraph, &graph), OGMR_STATUS_OK);
        EXPECT_NE(graph, nullptr);
        OgmrAdapter otherAdp = nullptr;
        EXPECT_EQ(buildAdapter(ctx, AdapterHooks{}, &otherAdp), OGMR_STATUS_OK);
        EXPECT_NE(otherAdp, nullptr);
        ogmrAdapterRelease(otherAdp);
        ogmrGraphRelease(graph);
        ogmrGraphBuilderRelease(otherGraph);
        ogmrPatternRelease(built);
        ogmrPatternBuilderRelease(otherPattern);
        ogmrLexiconRelease(own);
        ogmrLexiconBuilderRelease(independent);
        inside = false;
    }

    static void* OGMR_CALL resize(void* ud, void* p, size_t oldSize, size_t size, size_t align) {
        auto& self = *static_cast<BuilderHooks*>(ud);
        self.probe(1);
        return TrackingAllocator::doRealloc(&self.ta, p, oldSize, size, align);
    }
    static void OGMR_CALL freeBlock(void* ud, void* p, size_t size, size_t align) {
        auto& self = *static_cast<BuilderHooks*>(ud);
        self.probe(2, p);
        TrackingAllocator::doDealloc(&self.ta, p, size, align);
    }
    static void* OGMR_CALL allocate(void* ud, size_t size, size_t align) {
        auto& self = *static_cast<BuilderHooks*>(ud);
        self.probe(0);
        if (self.active != Idle && !self.inside && size > 1) {
            void* p = TrackingAllocator::doAlloc(&self.ta, 1, align);
            if (!p) return nullptr;
            void* grown = resize(ud, p, 1, size, align);
            if (!grown) freeBlock(ud, p, 1, align);
            return grown;
        }
        return TrackingAllocator::doAlloc(&self.ta, size, align);
    }
};

} // namespace

TEST(CApiTcb, BuilderAllocatorReentrancy) {
    BuilderHooks h;
    OgmrAllocator hooks{&h, h.allocate, h.resize, h.freeBlock};
    OgmrContextDesc desc{&hooks, 128u, 0.0};
    ASSERT_EQ(ogmrContextCreate(&desc, &h.ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder seed = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(h.ctx, &seed), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(seed, sv("base"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderBuild(seed, &h.lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(seed);

    ASSERT_EQ(ogmrLexiconBuilderCreate(h.ctx, &h.lb), OGMR_STATUS_OK);
    h.active = BuilderHooks::Lex;
    ASSERT_EQ(ogmrLexiconBuilderImport(h.lb, h.lex), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(h.lb, sv("second"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(h.lb, 1, m, 1.0, 0.0), OGMR_STATUS_OK);
    OgmrConceptId sink = 0;
    ASSERT_EQ(addSimpleConcept(h.lb, "sink", 1u, &sink), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(h.lb, &lex), OGMR_STATUS_OK);
    h.active = BuilderHooks::Idle;

    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &h.pb), OGMR_STATUS_OK);
    h.active = BuilderHooks::Pattern;
    for (uint32_t i = 1; i <= 2; ++i) {
        OgmrNodeId id = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(h.pb, &h.node, &id), OGMR_STATUS_OK);
        EXPECT_EQ(id, i);
    }
    ASSERT_EQ(ogmrPatternBuilderAddChannel(h.pb, &h.edge), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderBuild(h.pb, &h.pattern), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(h.pb, &g), OGMR_STATUS_OK);
    h.active = BuilderHooks::Idle;
    ogmrGraphRelease(g);

    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &h.gb), OGMR_STATUS_OK);
    h.active = BuilderHooks::Graph;
    for (uint32_t i = 1; i <= 2; ++i) {
        OgmrInstanceId id = 0;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(h.gb, h.pattern, &id), OGMR_STATUS_OK);
        EXPECT_EQ(id, i);
    }
    ASSERT_EQ(ogmrGraphBuilderAddChannel(h.gb, &h.wire), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderBuild(h.gb, &g), OGMR_STATUS_OK);
    h.active = BuilderHooks::Idle;
    ogmrGraphRelease(g);

    ASSERT_EQ(ogmrAdapterBuilderCreate(h.ctx, &h.ab), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(h.ab, noopStepIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(h.ab, noopOpenOut), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(h.ab, noopStepPulse), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(h.ab, noopStepStream), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(h.ab, noopCloseOut), OGMR_STATUS_OK);
    h.active = BuilderHooks::Adapter;
    OgmrAdapter builtAdp = nullptr;
    ASSERT_EQ(ogmrAdapterBuilderBuild(h.ab, &builtAdp), OGMR_STATUS_OK);
    h.active = BuilderHooks::Idle;
    ogmrAdapterRelease(builtAdp);

    h.releasing = true;
    h.active = BuilderHooks::Adapter;
    ogmrAdapterBuilderRelease(h.ab);
    h.active = BuilderHooks::Graph;
    ogmrGraphBuilderRelease(h.gb);
    h.active = BuilderHooks::Pattern;
    ogmrPatternBuilderRelease(h.pb);
    h.active = BuilderHooks::Lex;
    ogmrLexiconBuilderRelease(h.lb);
    h.active = BuilderHooks::Idle;

    for (size_t b = 0; b < 4; ++b) {
        for (size_t hook = 0; hook < 3; ++hook) EXPECT_GT(h.probes[b][hook], 0u) << "b=" << b << " hook=" << hook;
        EXPECT_EQ(h.finalProbes[b], 1u) << "b=" << b;
    }

    ogmrPatternRelease(h.pattern);
    ogmrLexiconRelease(lex);
    ogmrLexiconRelease(h.lex);
    ogmrContextRelease(h.ctx);
    EXPECT_TRUE(h.ta.clean());
}

namespace {

struct RecyclingAllocator {
    bool reuse = true;
    std::map<std::pair<size_t, size_t>, std::vector<void*>> freeLists;
    std::map<void*, AllocRecord> live;
    size_t outstandingAllocs = 0, outstandingBytes = 0;
    void* watched = nullptr;
    size_t releases = 0;
    std::function<void()> hook;

    ~RecyclingAllocator() {
        for (auto& [key, blocks] : freeLists)
            for (void* ptr : blocks) TrackingAllocator::alignedFree(ptr, key.second);
        for (auto [ptr, block] : live) TrackingAllocator::alignedFree(ptr, block.align);
    }

    static void* OGMR_CALL allocate(void* ud, size_t size, size_t align) {
        auto& self = *static_cast<RecyclingAllocator*>(ud);
        auto& stack = self.freeLists[{size, align}];
        const bool recycle = self.reuse && !stack.empty();
        void* p = recycle ? stack.back() : TrackingAllocator::alignedMalloc(size, align);
        if (!p) return nullptr;
        if (recycle) stack.pop_back();
        EXPECT_TRUE(self.live.emplace(p, AllocRecord{size, align}).second);
        ++self.outstandingAllocs;
        self.outstandingBytes += size;
        return p;
    }

    static void OGMR_CALL deallocate(void* ud, void* p, size_t size, size_t align) {
        auto& self = *static_cast<RecyclingAllocator*>(ud);
        auto it = self.live.find(p);
        ASSERT_NE(it, self.live.end());
        ASSERT_EQ(it->second.size, size);
        ASSERT_EQ(it->second.align, align);
        self.live.erase(it);
        --self.outstandingAllocs;
        self.outstandingBytes -= size;
        self.freeLists[{size, align}].push_back(p);
        if (p == self.watched && ++self.releases == 1) self.hook();
    }

    static void* OGMR_CALL resize(void* ud, void* p, size_t oldSize, size_t size, size_t align) {
        void* next = allocate(ud, size, align);
        if (next) {
            std::memcpy(next, p, std::min(oldSize, size));
            deallocate(ud, p, oldSize, align);
        }
        return next;
    }

    template<class Handle, class Create, class Exercise>
    void recycle(Create create, Exercise exercise, void (OGMR_CALL *release)(Handle)) {
        const auto count = outstandingAllocs, bytes = outstandingBytes;
        Handle a = nullptr;
        ASSERT_EQ(create(&a), OGMR_STATUS_OK);
        ASSERT_NE(a, nullptr);
        releases = 0;
        watched = a;
        hook = [&] {
            Handle b = nullptr;
            ASSERT_EQ(create(&b), OGMR_STATUS_OK);
            ASSERT_EQ(static_cast<void*>(b), static_cast<void*>(a));
            exercise(b);
            release(b);
            EXPECT_EQ(releases, 2u);
            EXPECT_EQ(live.count(b), 0u);
        };
        release(a);
        watched = nullptr;
        hook = {};
        EXPECT_EQ(releases, 2u);
        EXPECT_EQ(outstandingAllocs, count);
        EXPECT_EQ(outstandingBytes, bytes);
    }
};

struct LastOwnerPool : RecyclingAllocator {
    explicit LastOwnerPool(bool recycle) { reuse = recycle; }
    bool dropping = false;
    bool constructingExec = false;
    std::function<void()> dropOwner;
    size_t calls = 0, failAt = SIZE_MAX;
    void* first = nullptr;
    void* replacement = nullptr;
    AllocRecord record{};

    static void* OGMR_CALL request(void* ud, size_t size, size_t align) {
        auto& self = *static_cast<LastOwnerPool*>(ud);
        if (!self.watched) return allocate(&self, size, align);
        const auto index = self.calls++;
        if (index == 0) {
            self.dropping = true;
            self.dropOwner();
            self.dropping = false;
            if (self.releases || !self.live.count(self.watched)) return nullptr;
        }
        if (index == self.failAt) return nullptr;
        void* p = allocate(&self, size, align);
        if (index == 0) self.first = p;
        return p;
    }

    static void* OGMR_CALL grow(void* ud, void* p, size_t oldSize, size_t size, size_t align) {
        void* next = request(ud, size, align);
        if (next) {
            std::memcpy(next, p, std::min(size, oldSize));
            deallocate(static_cast<LastOwnerPool*>(ud), p, oldSize, align);
        }
        return next;
    }

    OgmrAllocator vtable() {
        return {this, request, grow, [](void* ud, void* p, size_t size, size_t align) {
            deallocate(static_cast<LastOwnerPool*>(ud), p, size, align);
        }};
    }

    template<class Handle>
    void arm(Handle& owner, void (OGMR_CALL *release)(Handle), size_t failure = SIZE_MAX) {
        watched = owner;
        record = live.at(watched);
        failAt = failure;
        dropOwner = [&owner, release] {
            Handle last = owner;
            owner = nullptr;
            release(last);
        };
        hook = [this] {
            ASSERT_FALSE(dropping) << "Owner reclaimed inside the first allocation";
            if (constructingExec) {
                ASSERT_NE(failAt, SIZE_MAX) << "Graph reclaimed before execution release";
                ASSERT_NE(first, nullptr);
                ASSERT_EQ(live.count(first), 0u) << "Graph reclaimed before execution storage";
            }
            if (!reuse) return;
            replacement = allocate(this, record.size, record.align);
            ASSERT_EQ(replacement, watched);
            std::memset(replacement, 0xa5, record.size);
        };
    }

    void checkReleased() {
        ASSERT_EQ(releases, 1u);
        if (!reuse) {
            ASSERT_EQ(live.count(watched), 0u);
            watched = nullptr;
            return;
        }
        ASSERT_NE(replacement, nullptr);
        ASSERT_EQ(replacement, watched);
        const auto* bytes = static_cast<const unsigned char*>(replacement);
        ASSERT_TRUE(std::all_of(bytes, bytes + record.size, [](unsigned char c) { return c == 0xa5; }));
        watched = nullptr;
        deallocate(this, replacement, record.size, record.align);
    }

    void checkEmpty() const {
        EXPECT_TRUE(live.empty());
        EXPECT_EQ(outstandingAllocs, 0u);
        EXPECT_EQ(outstandingBytes, 0u);
    }
};

} // namespace

TEST(CApiTcb, RecyclingAllocatorBuilderAndExecutionReuse) {
    RecyclingAllocator pool;
    OgmrAllocator vt{&pool, pool.allocate, pool.resize, pool.deallocate};
    OgmrContextDesc cd{&vt, 128u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    OgmrMeasureId m = 0;
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("base"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    OgmrNodeDesc node{m, 0, 1.0, 0.0, 0, nullptr};
    OgmrNodeId id = 0;
    OgmrPattern pattern = nullptr;
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &node, &id), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pattern), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    pool.recycle([&](OgmrLexiconBuilder* b) { return ogmrLexiconBuilderCreate(ctx, b); },
                 [](OgmrLexiconBuilder b) {
                     OgmrMeasureId measure = 0;
                     EXPECT_EQ(ogmrLexiconBuilderAddMeasure(b, sv("fresh"), &measure), OGMR_STATUS_OK);
                 }, ogmrLexiconBuilderRelease);
    pool.recycle([&](OgmrPatternBuilder* b) { return ogmrPatternBuilderCreate(lex, b); },
                 [&](OgmrPatternBuilder b) {
                     OgmrNodeId added = 0;
                     EXPECT_EQ(ogmrPatternBuilderAddNode(b, &node, &added), OGMR_STATUS_OK);
                 }, ogmrPatternBuilderRelease);
    pool.recycle([&](OgmrGraphBuilder* b) { return ogmrGraphBuilderCreate(lex, b); },
                 [&](OgmrGraphBuilder b) {
                     OgmrInstanceId instance = 0;
                     EXPECT_EQ(ogmrGraphBuilderAddInstance(b, pattern, &instance), OGMR_STATUS_OK);
                 }, ogmrGraphBuilderRelease);
    pool.recycle([&](OgmrAdapterBuilder* b) { return ogmrAdapterBuilderCreate(ctx, b); },
                 [](OgmrAdapterBuilder b) {
                     EXPECT_EQ(ogmrAdapterBuilderSetInChannelStep(b, noopStepIn), OGMR_STATUS_OK);
                 }, ogmrAdapterBuilderRelease);

    OgmrAdapter adapter = nullptr;
    ASSERT_EQ(buildAdapter(ctx, AdapterHooks{}, &adapter), OGMR_STATUS_OK);
    pool.recycle([&](OgmrExecution* b) { return ogmrExecutionCreate(graph, adapter, nullptr, b); },
                 [](OgmrExecution b) {
                     EXPECT_EQ(ogmrExecutionGetState(b), OGMR_EXECUTION_STATE_ACTIVE);
                     EXPECT_EQ(ogmrExecutionStep(b, 1.0, nullptr), OGMR_STATUS_OK);
                     EXPECT_TRUE(b->isLedgerBalanced(1e-9));
                 }, ogmrExecutionRelease);

    ogmrAdapterRelease(adapter);
    ogmrGraphRelease(graph);
    ogmrPatternRelease(pattern);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(pool.live.empty());
    EXPECT_EQ(pool.outstandingAllocs, 0u);
    EXPECT_EQ(pool.outstandingBytes, 0u);
}

static void checkLastOwnerOrder(bool recycle) {
    SCOPED_TRACE(recycle ? "recycle and poison" : "quarantine");
    // 13A. Last caller reference of source lexicon dropped during Import
    {
        LastOwnerPool pool(recycle);
        auto vt = pool.vtable();
        OgmrContextDesc cd{&vt, 128u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder src = nullptr, dst = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &src), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &dst), OGMR_STATUS_OK);
        OgmrMeasureId a = 0, b = 0, local = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(src, sv("source"), &a), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(src, sv("target"), &b), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(src, a, b, 2.0, 0.25), OGMR_STATUS_OK);
        OgmrParamDesc pDesc{sv("p"), OgmrRange{-3.0, 7.0}};
        OgmrConceptId receive = 0;
        ASSERT_EQ(addSimpleConcept(src, "receive", b, &receive, 1u, &pDesc), OGMR_STATUS_OK);
        OgmrLexicon source = nullptr, imported = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(src, &source), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(src);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(dst, sv("local"), &local), OGMR_STATUS_OK);

        pool.arm(source, ogmrLexiconRelease);
        OgmrStatus status{};
        ASSERT_NO_FATAL_FAILURE(status = ogmrLexiconBuilderImport(dst, source));
        ASSERT_EQ(status, OGMR_STATUS_OK);
        ASSERT_EQ(source, nullptr);
        ASSERT_NO_FATAL_FAILURE(pool.checkReleased());
        ASSERT_EQ(ogmrLexiconBuilderBuild(dst, &imported), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(dst);

        EXPECT_EQ(ogmrLexiconGetMeasureCount(imported), 3u);
        OgmrMeasureInfo mi{};
        ASSERT_EQ(ogmrLexiconGetMeasureAt(imported, 0u, &mi), OGMR_STATUS_OK);
        EXPECT_EQ(mi.id, a);
        EXPECT_EQ(fromSv(mi.name), "source");
        ASSERT_EQ(ogmrLexiconGetMeasureAt(imported, 1u, &mi), OGMR_STATUS_OK);
        EXPECT_EQ(mi.id, b);
        EXPECT_EQ(fromSv(mi.name), "target");
        ASSERT_EQ(ogmrLexiconGetMeasureAt(imported, 2u, &mi), OGMR_STATUS_OK);
        EXPECT_EQ(mi.id, local);
        EXPECT_EQ(fromSv(mi.name), "local");
        OgmrConversionRoute route{};
        ASSERT_EQ(ogmrLexiconGetConversionRoute(imported, a, b, &route), OGMR_STATUS_OK);
        EXPECT_EQ(route.reachable, OGMR_TRUE);
        EXPECT_EQ(route.rate, 2.0);
        EXPECT_EQ(route.retention, 0.75);
        OgmrConceptInfo ci{};
        ASSERT_EQ(ogmrLexiconGetConceptInfo(imported, receive, &ci), OGMR_STATUS_OK);
        EXPECT_EQ(fromSv(ci.name), "receive");
        ASSERT_EQ(ci.allowedMeasureCount, 1u);
        EXPECT_EQ(ci.allowedMeasures[0], b);
        ASSERT_EQ(ci.paramCount, 1u);
        EXPECT_EQ(ci.params[0].range.min, -3.0);
        EXPECT_EQ(ci.params[0].range.max, 7.0);

        ogmrLexiconRelease(imported);
        ogmrContextRelease(ctx);
        pool.checkEmpty();
    }

    // 13B. Last caller reference of graph dropped during ogmrExecutionCreate (full OOM sweep)
    size_t sites = 0;
    for (size_t pass = 0; pass == 0 || pass < sites; ++pass) {
        SCOPED_TRACE(pass);
        LastOwnerPool pool(recycle);
        auto vt = pool.vtable();
        OgmrContextDesc cd{&vt, 128u, 0.0};
        OgmrContext ctx = nullptr;
        OgmrLexiconBuilder lb = nullptr;
        OgmrMeasureId m = 0;
        OgmrLexicon lex = nullptr;
        OgmrPatternBuilder pb = nullptr;
        OgmrGraph graph = nullptr;
        OgmrAdapter adapter = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("base"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc lif{m, 0, 1.0, 0.0, 0, nullptr};
        OgmrNodeId id = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &lif, &id), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
        ASSERT_EQ(buildAdapter(ctx, AdapterHooks{}, &adapter), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        ogmrLexiconRelease(lex);
        ogmrLexiconBuilderRelease(lb);
        ogmrContextRelease(ctx);

        const char locus[64] = "initial locus";
        OgmrExecutionDesc desc{{locus, sizeof(locus)}, 0u, OGMR_STEP_MODE_FIXED};
        OgmrExecution outExec = reinterpret_cast<OgmrExecution>(&pool);
        pool.arm(graph, ogmrGraphRelease, pass ? pass : SIZE_MAX);
        pool.constructingExec = true;
        OgmrStatus status{};
        ASSERT_NO_FATAL_FAILURE(status = ogmrExecutionCreate(graph, adapter, &desc, &outExec));
        pool.constructingExec = false;
        ASSERT_EQ(graph, nullptr);
        if (!pass) {
            ASSERT_EQ(status, OGMR_STATUS_OK);
            ASSERT_EQ(static_cast<void*>(outExec), pool.first);
            sites = pool.calls;
            ASSERT_GT(sites, 1u);
            ASSERT_EQ(pool.releases, 0u);
            ASSERT_NO_FATAL_FAILURE(ogmrExecutionRelease(outExec));
        } else {
            ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
            ASSERT_EQ(outExec, nullptr);
            ASSERT_EQ(pool.calls, pass + 1);
        }
        ASSERT_NO_FATAL_FAILURE(pool.checkReleased());
        ogmrAdapterRelease(adapter);
        pool.checkEmpty();
    }
}

TEST(CApiTcb, LastOwnerLifecycleReleaseCounterexamples) {
    ASSERT_NO_FATAL_FAILURE(checkLastOwnerOrder(false));
    ASSERT_NO_FATAL_FAILURE(checkLastOwnerOrder(true));
}

/* ========================================================================= */
/* 14. OGMR v1.0.0 Feature Suite (AddRef, Clear, Whitelist, Queries, JSON)   */
/* ========================================================================= */

TEST(CApiV1, AddRefReleaseLifecycleAndOrderIndependentTeardown) {
    TrackingAllocator ta;
    OgmrAllocator vt = ta.vtable();
    OgmrContextDesc cd{&vt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "cast", m, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
    OgmrPattern pat = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    OgmrAdapter adp = nullptr;
    {
        AdapterHooks h{};
        h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 12.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
    }

    // Acquire secondary references on all 5 shared handles
    ogmrContextAddRef(ctx);
    ogmrLexiconAddRef(lex);
    ogmrPatternAddRef(pat);
    ogmrGraphAddRef(graph);
    ogmrAdapterAddRef(adp);

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(graph, adp, nullptr, &exec), OGMR_STATUS_OK);

    // Release all primary handles in forward order (upstream before downstream)
    ogmrContextRelease(ctx);
    ogmrLexiconRelease(lex);
    ogmrPatternRelease(pat);
    ogmrGraphRelease(graph);
    ogmrAdapterRelease(adp);

    // Secondary refs and Execution remain completely valid!
    EXPECT_EQ(ogmrLexiconGetMeasureCount(lex), 1u);
    EXPECT_EQ(ogmrPatternGetNodeCount(pat), 2u);
    EXPECT_EQ(ogmrGraphGetEntryCount(graph), 1u);
    double absorbed = 0.0;
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &absorbed), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_NEAR(absorbed, 12.0, 1e-12);
    ogmrExecutionRelease(exec);

    // Release secondary handles in scrambled order
    ogmrPatternRelease(pat);
    ogmrContextRelease(ctx);
    ogmrGraphRelease(graph);
    ogmrAdapterRelease(adp);
    ogmrLexiconRelease(lex);

    EXPECT_TRUE(ta.clean()) << "live=" << ta.live.size() << " violations=" << ta.contractViolations;
}

TEST(CApiV1, BuilderClearReuseAllFourBuilders) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    // 1. LexiconBuilder Clear: monotonic non-recycled IDs, lex1 untouched
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m1 = 0, m2 = 0;
    OgmrConceptId c1 = 0, c2 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &m1), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "zap", m1, &c1), OGMR_STATUS_OK);
    OgmrLexicon lex1 = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex1), OGMR_STATUS_OK);

    ASSERT_EQ(ogmrLexiconBuilderClear(lb), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrLexiconBuilderClear(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &m2), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "zap", m2, &c2), OGMR_STATUS_OK);
    EXPECT_GT(m2, m1);
    EXPECT_GT(c2, c1);
    OgmrLexicon lex2 = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex2), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Previously built lex1 still holds m1/c1; lex2 holds m2/c2
    OgmrMeasureId qm1 = 0, qm2 = 0;
    OgmrConceptId qc1 = 0, qc2 = 0;
    ASSERT_EQ(ogmrLexiconFindMeasure(lex1, sv("mana"), &qm1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconFindMeasure(lex2, sv("mana"), &qm2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconFindConcept(lex1, sv("zap"), &qc1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconFindConcept(lex2, sv("zap"), &qc2), OGMR_STATUS_OK);
    EXPECT_EQ(qm1, m1);
    EXPECT_EQ(qm2, m2);
    EXPECT_EQ(qc1, c1);
    EXPECT_EQ(qc2, c2);

    // 2. PatternBuilder Clear: 1-based OgmrNodeId restarts at 1, pat1 untouched
    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex1, &pb), OGMR_STATUS_OK);
    OgmrNodeDesc dIn{m1, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, c1, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId id1 = 0, id2 = 0;
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &id1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &id2), OGMR_STATUS_OK);
    EXPECT_EQ(id1, 1u);
    EXPECT_EQ(id2, 2u);
    OgmrChannelDesc ch{id1, id2, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
    OgmrPattern pat1 = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat1), OGMR_STATUS_OK);

    ASSERT_EQ(ogmrPatternBuilderClear(pb), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrPatternBuilderClear(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    OgmrNodeId idRestart = 0;
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &idRestart), OGMR_STATUS_OK);
    EXPECT_EQ(idRestart, 1u);
    OgmrPattern pat2 = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat2), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    EXPECT_EQ(ogmrPatternGetNodeCount(pat1), 2u);
    EXPECT_EQ(ogmrPatternGetChannelCount(pat1), 1u);
    EXPECT_EQ(ogmrPatternGetNodeCount(pat2), 1u);
    EXPECT_EQ(ogmrPatternGetChannelCount(pat2), 0u);

    // 3. GraphBuilder Clear: 1-based OgmrInstanceId restarts at 1, g1 untouched
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex1, &gb), OGMR_STATUS_OK);
    OgmrInstanceId inst1 = 0, inst2 = 0;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, pat1, &inst1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, pat1, &inst2), OGMR_STATUS_OK);
    EXPECT_EQ(inst1, 1u);
    EXPECT_EQ(inst2, 2u);
    OgmrGraph g1 = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g1), OGMR_STATUS_OK);

    ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrGraphBuilderClear(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    OgmrInstanceId instRestart = 0;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, pat2, &instRestart), OGMR_STATUS_OK);
    EXPECT_EQ(instRestart, 1u);
    OgmrGraph g2 = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g2), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

    EXPECT_EQ(ogmrGraphGetEntryCount(g1), 2u);
    EXPECT_EQ(ogmrGraphGetEntryCount(g2), 1u);

    // 4. AdapterBuilder Clear: resets callbacks to NULL, adp1 still works
    OgmrAdapterBuilder ab = nullptr;
    ASSERT_EQ(ogmrAdapterBuilderCreate(ctx, &ab), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(ab, [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        ++(*static_cast<int*>(ud));
        (void)ogmrInChannelContextClose(ictx);
    }), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(ab, noopOpenOut), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(ab, noopStepPulse), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(ab, noopStepStream), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(ab, noopCloseOut), OGMR_STATUS_OK);
    OgmrAdapter adp1 = nullptr;
    ASSERT_EQ(ogmrAdapterBuilderBuild(ab, &adp1), OGMR_STATUS_OK);

    ASSERT_EQ(ogmrAdapterBuilderClear(ab), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrAdapterBuilderClear(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    OgmrAdapter badAdp = reinterpret_cast<OgmrAdapter>(0x1);
    EXPECT_EQ(ogmrAdapterBuilderBuild(ab, &badAdp), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(badAdp, nullptr);

    ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(ab, noopStepIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(ab, noopOpenOut), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(ab, noopStepPulse), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(ab, noopStepStream), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(ab, noopCloseOut), OGMR_STATUS_OK);
    OgmrAdapter adp2 = nullptr;
    ASSERT_EQ(ogmrAdapterBuilderBuild(ab, &adp2), OGMR_STATUS_OK);
    ogmrAdapterBuilderRelease(ab);

    int steps = 0;
    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g2, adp1, nullptr, &exec), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &steps), OGMR_STATUS_OK);
    EXPECT_EQ(steps, 1);
    ogmrExecutionRelease(exec);

    ogmrAdapterRelease(adp2);
    ogmrAdapterRelease(adp1);
    ogmrGraphRelease(g2);
    ogmrGraphRelease(g1);
    ogmrPatternRelease(pat2);
    ogmrPatternRelease(pat1);
    ogmrLexiconRelease(lex2);
    ogmrLexiconRelease(lex1);
    ogmrContextRelease(ctx);
}

TEST(CApiV1, AllowedMeasuresModesAndNamedParamDesc) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);

    OgmrMeasureId mFire = 0, mIce = 0, mEarth = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("ice"), &mIce), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("earth"), &mEarth), OGMR_STATUS_OK);

    // Reject duplicate measure IDs in allowedMeasures
    OgmrMeasureId dupAm[2] = {mFire, mFire};
    OgmrConceptDesc dupAmDesc{sv("bad_dup_am"), 2u, 0u, dupAm, nullptr};
    OgmrConceptId badCid = 99u;
    EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &dupAmDesc, &badCid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(badCid, OGMR_CONCEPT_ID_NONE);

    // Reject sentinel 0 in allowedMeasures
    OgmrMeasureId zeroAm[2] = {mFire, OGMR_MEASURE_ID_NONE};
    OgmrConceptDesc zeroAmDesc{sv("bad_zero_am"), 2u, 0u, zeroAm, nullptr};
    badCid = 99u;
    EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &zeroAmDesc, &badCid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(badCid, OGMR_CONCEPT_ID_NONE);

    // Reject duplicate non-empty param names
    OgmrParamDesc dupParams[2] = {
        {sv("radius"), OgmrRange{0.0, 10.0}},
        {sv("radius"), OgmrRange{1.0, 5.0}}
    };
    OgmrConceptDesc dupParamDesc{sv("bad_dup_param"), 1u, 2u, &mFire, dupParams};
    badCid = 99u;
    EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &dupParamDesc, &badCid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(badCid, OGMR_CONCEPT_ID_NONE);

    // Mode 0: allowedMeasureCount == 0 (any measure) + multiple unnamed params allowed
    OgmrParamDesc multiUnnamed[3] = {
        {OgmrStringView{nullptr, 0u}, OgmrRange{0.0, 1.0}},
        {OgmrStringView{"", OGMR_STRLEN}, OgmrRange{-10.0, 10.0}},
        {sv("scale"), OgmrRange{0.5, 2.0}}
    };
    OgmrConceptDesc anyDesc{sv("any_act"), 0u, 3u, nullptr, multiUnnamed};
    OgmrConceptId cAny = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &anyDesc, &cAny), OGMR_STATUS_OK);

    // Mode 1: allowedMeasureCount == 1 (auto-inherit on 0)
    OgmrConceptDesc oneDesc{sv("fire_only"), 1u, 0u, &mFire, nullptr};
    OgmrConceptId cOne = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &oneDesc, &cOne), OGMR_STATUS_OK);

    // Mode >= 2: allowedMeasureCount == 2 (explicit whitelist [fire, ice])
    OgmrMeasureId wl[2] = {mFire, mIce};
    OgmrParamDesc wlParam{sv("radius"), OgmrRange{0.0, 10.0}};
    OgmrConceptDesc wlDesc{sv("elem_burst"), 2u, 1u, wl, &wlParam};
    OgmrConceptId cWl = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &wlDesc, &cWl), OGMR_STATUS_OK);

    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);

    // Verify Mode 0 (cAny): rejects 0, accepts any registered measure, rejects unknown
    const double p3[3] = {0.5, 0.0, 1.0};
    OgmrNodeId nid = 99u;
    OgmrNodeDesc nAnyZero{OGMR_MEASURE_ID_NONE, cAny, 0.0, 0.0, 3u, p3};
    EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nAnyZero, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
    OgmrNodeDesc nAnyEarth{mEarth, cAny, 0.0, 0.0, 3u, p3};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &nAnyEarth, &nid), OGMR_STATUS_OK);

    // Verify Mode 1 (cOne): auto-inherits on 0, accepts mFire, rejects mIce
    OgmrNodeDesc nOneAuto{OGMR_MEASURE_ID_NONE, cOne, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &nOneAuto, &nid), OGMR_STATUS_OK);
    OgmrNodeDesc nOneFire{mFire, cOne, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &nOneFire, &nid), OGMR_STATUS_OK);
    OgmrNodeDesc nOneIce{mIce, cOne, 0.0, 0.0, 0u, nullptr};
    nid = 99u;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nOneIce, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);

    // Verify Mode >= 2 (cWl): rejects 0 (ambiguous!), accepts mFire and mIce, rejects mEarth
    const double p1 = 4.0;
    OgmrNodeDesc nWlZero{OGMR_MEASURE_ID_NONE, cWl, 0.0, 0.0, 1u, &p1};
    nid = 99u;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nWlZero, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
    OgmrNodeDesc nWlEarth{mEarth, cWl, 0.0, 0.0, 1u, &p1};
    nid = 99u;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nWlEarth, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
    OgmrNodeDesc nWlFire{mFire, cWl, 0.0, 0.0, 1u, &p1};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &nWlFire, &nid), OGMR_STATUS_OK);
    OgmrNodeDesc nWlIce{mIce, cWl, 0.0, 0.0, 1u, &p1};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &nWlIce, &nid), OGMR_STATUS_OK);

    // Verify auto-inherited measure materialized to mFire in Pattern queries
    OgmrPattern pat = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
    OgmrNodeInfo ni{};
    ASSERT_EQ(ogmrPatternGetNodeInfo(pat, 2u, &ni), OGMR_STATUS_OK);
    EXPECT_EQ(ni.measureId, mFire);
    EXPECT_EQ(ni.conceptId, cOne);

    ogmrPatternRelease(pat);
    ogmrPatternBuilderRelease(pb);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiV1, StatelessAdapterAndMovingUserdata) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "act", m, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 5.0};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct MovingWorld {
        uint64_t magic = 0x51A7E1E550000001ull;
        double supplyAmount = 0.0;
        double absorbed = 0.0;
        std::vector<void*> seenPtrs;
        int closes = 0;
    };

    OgmrAdapter sharedAdp = nullptr;
    {
        AdapterHooks h{};
        h.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext) {
            auto* w = static_cast<MovingWorld*>(ud);
            ASSERT_EQ(w->magic, 0x51A7E1E550000001ull);
            w->seenPtrs.push_back(ud);
        };
        h.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto* w = static_cast<MovingWorld*>(ud);
            ASSERT_EQ(w->magic, 0x51A7E1E550000001ull);
            w->seenPtrs.push_back(ud);
            (void)ogmrInChannelContextSupply(ictx, w->supplyAmount);
        };
        h.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo*) {
            auto* w = static_cast<MovingWorld*>(ud);
            ASSERT_EQ(w->magic, 0x51A7E1E550000001ull);
            w->seenPtrs.push_back(ud);
            ++w->closes;
        };
        h.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {
            auto* w = static_cast<MovingWorld*>(ud);
            ASSERT_EQ(w->magic, 0x51A7E1E550000001ull);
            w->seenPtrs.push_back(ud);
        };
        h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto* w = static_cast<MovingWorld*>(ud);
            ASSERT_EQ(w->magic, 0x51A7E1E550000001ull);
            w->seenPtrs.push_back(ud);
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                w->absorbed += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto* w = static_cast<MovingWorld*>(ud);
            ASSERT_EQ(w->magic, 0x51A7E1E550000001ull);
            w->seenPtrs.push_back(ud);
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                w->absorbed += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        h.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo*) {
            auto* w = static_cast<MovingWorld*>(ud);
            ASSERT_EQ(w->magic, 0x51A7E1E550000001ull);
            w->seenPtrs.push_back(ud);
            ++w->closes;
        };
        ASSERT_EQ(buildAdapter(ctx, h, &sharedAdp), OGMR_STATUS_OK);
    }

    // 1. Single Execution stepped with a relocated World object on each Step/Cancel call
    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(graph, sharedAdp, nullptr, &exec), OGMR_STATUS_OK);

    MovingWorld w1;
    w1.supplyAmount = 10.0;
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w1), OGMR_STATUS_OK);
    ASSERT_FALSE(w1.seenPtrs.empty());
    for (void* p : w1.seenPtrs) EXPECT_EQ(p, &w1);
    EXPECT_NEAR(w1.absorbed, 5.0, 1e-12);

    // Move w1 into heap object at a distinct address and poison w1!
    auto w2 = std::make_unique<MovingWorld>(std::move(w1));
    w1.magic = 0xDEADDEADDEADDEADull;
    ASSERT_NE(static_cast<void*>(w2.get()), static_cast<void*>(&w1));
    w2->seenPtrs.clear();
    w2->supplyAmount = 0.0;
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, w2.get()), OGMR_STATUS_OK);
    ASSERT_FALSE(w2->seenPtrs.empty());
    for (void* p : w2->seenPtrs) EXPECT_EQ(p, w2.get());
    EXPECT_NEAR(w2->absorbed, 10.0, 1e-12);

    // Move w2 into stack object w3 at a third distinct address, destroy w2, and Cancel!
    MovingWorld w3 = std::move(*w2);
    w2->magic = 0xBAD0BAD0BAD0BAD0ull;
    void* oldW2Addr = w2.get();
    w2.reset();
    ASSERT_NE(static_cast<void*>(&w3), oldW2Addr);
    w3.seenPtrs.clear();
    ASSERT_EQ(ogmrExecutionCancel(exec, &w3), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);
    ASSERT_FALSE(w3.seenPtrs.empty());
    for (void* p : w3.seenPtrs) EXPECT_EQ(p, &w3);
    EXPECT_GE(w3.closes, 1);
    ogmrExecutionRelease(exec);

    // 2. Concurrent Executions sharing the same stateless adapter with independent worlds
    OgmrExecution eA = nullptr, eB = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(graph, sharedAdp, nullptr, &eA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionCreate(graph, sharedAdp, nullptr, &eB), OGMR_STATUS_OK);
    MovingWorld worldA, worldB;
    worldA.supplyAmount = 3.0;
    worldB.supplyAmount = 4.0;
    ASSERT_EQ(ogmrExecutionStep(eA, 1.0, &worldA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionStep(eB, 1.0, &worldB), OGMR_STATUS_OK);
    EXPECT_NEAR(worldA.absorbed, 3.0, 1e-12);
    EXPECT_NEAR(worldB.absorbed, 4.0, 1e-12);
    ogmrExecutionRelease(eB);
    ogmrExecutionRelease(eA);

    ogmrAdapterRelease(sharedAdp);
    ogmrGraphRelease(graph);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiV1, CompleteReadOnlyQueriesAndErrorMatrix) {
    // NULL handle behavior for all read-only queries
    EXPECT_EQ(ogmrLexiconGetMeasureCount(nullptr), 0u);
    EXPECT_EQ(ogmrLexiconGetConceptCount(nullptr), 0u);
    EXPECT_EQ(ogmrLexiconGetConversionCount(nullptr), 0u);
    EXPECT_EQ(ogmrPatternGetNodeCount(nullptr), 0u);
    EXPECT_EQ(ogmrPatternGetChannelCount(nullptr), 0u);
    EXPECT_EQ(ogmrGraphGetEntryCount(nullptr), 0u);

    OgmrMeasureId outM = 99u;
    EXPECT_EQ(ogmrLexiconFindMeasure(nullptr, sv("x"), &outM), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(outM, OGMR_MEASURE_ID_NONE);
    OgmrConceptId outC = 99u;
    EXPECT_EQ(ogmrLexiconFindConcept(nullptr, sv("x"), &outC), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(outC, OGMR_CONCEPT_ID_NONE);
    OgmrMeasureInfo mi{77u, sv("poison")};
    EXPECT_EQ(ogmrLexiconGetMeasureAt(nullptr, 0u, &mi), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(mi.id, 0u);
    EXPECT_EQ(mi.name.data, nullptr);
    OgmrConceptInfo ci{77u, 1u, sv("poison"), nullptr, 1u, nullptr};
    EXPECT_EQ(ogmrLexiconGetConceptAt(nullptr, 0u, &ci), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ci.id, 0u);
    OgmrConversionInfo cvi{1u, 2u, 3.0, 0.5};
    EXPECT_EQ(ogmrLexiconGetConversionAt(nullptr, 0u, &cvi), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(cvi.fromMeasureId, 0u);
    OgmrConversionRoute cr{OGMR_TRUE, 9u, 2.0, 0.5};
    EXPECT_EQ(ogmrLexiconGetConversionRoute(nullptr, 1u, 2u, &cr), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(cr.reachable, OGMR_FALSE);
    OgmrNodeInfo ni{1u, 2u, 3u, 4u, 5.0, 6.0, nullptr};
    EXPECT_EQ(ogmrPatternGetNodeAt(nullptr, 0u, &ni), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ni.id, 0u);
    OgmrChannelInfo chi{1u, 2u, OGMR_EXIT_KIND_FLOW, 0.5, 1.0};
    EXPECT_EQ(ogmrPatternGetChannelAt(nullptr, 0u, &chi), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(chi.fromNodeId, 0u);
    OgmrGraphEntryInfo gei{5u, 10.0};
    EXPECT_EQ(ogmrGraphGetEntryAt(nullptr, 0u, &gei), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(gei.measureId, 0u);

    // Build non-trivial Lexicon, Pattern, and Graph
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0, mFire = 0, mIce = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("ice"), &mIce), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mMana, mFire, 0.8, 0.1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mFire, mIce, 0.5, 0.2), OGMR_STATUS_OK);

    OgmrMeasureId wl[2] = {mFire, mIce};
    OgmrParamDesc pDescs[2] = {
        {sv("radius"), OgmrRange{0.0, 10.0}},
        {OgmrStringView{nullptr, 0u}, OgmrRange{-kInf, kInf}}
    };
    OgmrConceptDesc cDesc{sv("burst"), 2u, 2u, wl, pDescs};
    OgmrConceptId cBurst = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cDesc, &cBurst), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Lexicon queries + borrowed view persistence
    EXPECT_EQ(ogmrLexiconGetMeasureCount(lex), 3u);
    EXPECT_EQ(ogmrLexiconGetConceptCount(lex), 1u);
    EXPECT_EQ(ogmrLexiconGetConversionCount(lex), 2u);

    ASSERT_EQ(ogmrLexiconFindMeasure(lex, sv("ice"), &outM), OGMR_STATUS_OK);
    EXPECT_EQ(outM, mIce);
    EXPECT_EQ(ogmrLexiconFindMeasure(lex, sv("missing"), &outM), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(outM, OGMR_MEASURE_ID_NONE);
    EXPECT_EQ(ogmrLexiconFindMeasure(lex, sv(""), &outM), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconFindMeasure(lex, sv("ice"), nullptr), OGMR_STATUS_INVALID_ARGUMENT);

    ASSERT_EQ(ogmrLexiconFindConcept(lex, sv("burst"), &outC), OGMR_STATUS_OK);
    EXPECT_EQ(outC, cBurst);
    EXPECT_EQ(ogmrLexiconFindConcept(lex, sv("missing"), &outC), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(ogmrLexiconFindConcept(lex, sv(""), &outC), OGMR_STATUS_INVALID_ARGUMENT);

    OgmrMeasureInfo mi0{}, mi1{}, mi2{};
    ASSERT_EQ(ogmrLexiconGetMeasureAt(lex, 0u, &mi0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconGetMeasureAt(lex, 1u, &mi1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconGetMeasureAt(lex, 2u, &mi2), OGMR_STATUS_OK);
    EXPECT_LT(mi0.id, mi1.id);
    EXPECT_LT(mi1.id, mi2.id);
    // Borrowed view mi0.name remains valid after subsequent queries
    EXPECT_EQ(fromSv(mi0.name), "mana");
    EXPECT_EQ(fromSv(mi1.name), "fire");
    EXPECT_EQ(fromSv(mi2.name), "ice");
    EXPECT_EQ(ogmrLexiconGetMeasureAt(lex, 3u, &mi), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconGetMeasureInfo(lex, OGMR_MEASURE_ID_NONE, &mi), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconGetMeasureInfo(lex, 9999u, &mi), OGMR_STATUS_NOT_FOUND);

    OgmrConceptInfo cInfo{};
    ASSERT_EQ(ogmrLexiconGetConceptInfo(lex, cBurst, &cInfo), OGMR_STATUS_OK);
    EXPECT_EQ(cInfo.id, cBurst);
    EXPECT_EQ(fromSv(cInfo.name), "burst");
    ASSERT_EQ(cInfo.allowedMeasureCount, 2u);
    EXPECT_EQ(cInfo.allowedMeasures[0], mFire);
    EXPECT_EQ(cInfo.allowedMeasures[1], mIce);
    ASSERT_EQ(cInfo.paramCount, 2u);
    EXPECT_EQ(fromSv(cInfo.params[0].name), "radius");
    EXPECT_EQ(cInfo.params[0].range.min, 0.0);
    EXPECT_EQ(cInfo.params[0].range.max, 10.0);
    EXPECT_EQ(cInfo.params[1].name.length, 0u);
    EXPECT_TRUE(std::isinf(cInfo.params[1].range.min) && cInfo.params[1].range.min < 0.0);
    EXPECT_TRUE(std::isinf(cInfo.params[1].range.max) && cInfo.params[1].range.max > 0.0);
    EXPECT_EQ(ogmrLexiconGetConceptAt(lex, 1u, &ci), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconGetConceptInfo(lex, OGMR_CONCEPT_ID_NONE, &ci), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconGetConceptInfo(lex, 9999u, &ci), OGMR_STATUS_NOT_FOUND);

    // Raw conversions & APSP conversion routes (self, 2-hop, unreachable, errors)
    ASSERT_EQ(ogmrLexiconGetConversionAt(lex, 0u, &cvi), OGMR_STATUS_OK);
    EXPECT_EQ(cvi.fromMeasureId, mMana);
    EXPECT_EQ(cvi.toMeasureId, mFire);
    EXPECT_EQ(ogmrLexiconGetConversionAt(lex, 2u, &cvi), OGMR_STATUS_INVALID_ARGUMENT);

    ASSERT_EQ(ogmrLexiconGetConversionRoute(lex, mMana, mMana, &cr), OGMR_STATUS_OK);
    EXPECT_EQ(cr.reachable, OGMR_TRUE);
    EXPECT_EQ(cr.hops, 0u);
    EXPECT_DOUBLE_EQ(cr.rate, 1.0);
    EXPECT_DOUBLE_EQ(cr.retention, 1.0);

    ASSERT_EQ(ogmrLexiconGetConversionRoute(lex, mMana, mIce, &cr), OGMR_STATUS_OK);
    EXPECT_EQ(cr.reachable, OGMR_TRUE);
    EXPECT_EQ(cr.hops, 2u);
    EXPECT_NEAR(cr.rate, 0.4, 1e-12);
    EXPECT_NEAR(cr.retention, 0.72, 1e-12);

    ASSERT_EQ(ogmrLexiconGetConversionRoute(lex, mIce, mMana, &cr), OGMR_STATUS_OK);
    EXPECT_EQ(cr.reachable, OGMR_FALSE);
    EXPECT_EQ(cr.hops, 0u);
    EXPECT_DOUBLE_EQ(cr.rate, 0.0);
    EXPECT_DOUBLE_EQ(cr.retention, 0.0);

    EXPECT_EQ(ogmrLexiconGetConversionRoute(lex, OGMR_MEASURE_ID_NONE, mFire, &cr), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconGetConversionRoute(lex, mMana, 9999u, &cr), OGMR_STATUS_NOT_FOUND);

    // Pattern & Graph queries (2 auto-IN entries with finite and +INFINITY bandwidth)
    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nInFin = 0, nInInf = 0, nOut = 0;
    const double pVals[2] = {4.5, -2.0};
    OgmrNodeDesc dInM{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dInF{mFire, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{mIce, cBurst, 1.5, 0.25, 2u, pVals};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dInM, &nInFin), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dInF, &nInInf), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc ch1{nInFin, nOut, OGMR_EXIT_KIND_NONE, 1.0, 12.5};
    OgmrChannelDesc ch2{nInInf, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch2), OGMR_STATUS_OK);

    OgmrPattern pat = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    EXPECT_EQ(ogmrPatternGetNodeCount(pat), 3u);
    EXPECT_EQ(ogmrPatternGetChannelCount(pat), 2u);
    ASSERT_EQ(ogmrPatternGetNodeInfo(pat, nOut, &ni), OGMR_STATUS_OK);
    EXPECT_EQ(ni.id, nOut);
    EXPECT_EQ(ni.measureId, mIce);
    EXPECT_EQ(ni.conceptId, cBurst);
    EXPECT_DOUBLE_EQ(ni.threshold, 1.5);
    EXPECT_DOUBLE_EQ(ni.leak, 0.25);
    ASSERT_EQ(ni.paramCount, 2u);
    EXPECT_DOUBLE_EQ(ni.params[0], 4.5);
    EXPECT_DOUBLE_EQ(ni.params[1], -2.0);
    EXPECT_EQ(ogmrPatternGetNodeAt(pat, 3u, &ni), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrPatternGetNodeInfo(pat, OGMR_NODE_ID_NONE, &ni), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrPatternGetNodeInfo(pat, 4u, &ni), OGMR_STATUS_NOT_FOUND);

    ASSERT_EQ(ogmrPatternGetChannelAt(pat, 0u, &chi), OGMR_STATUS_OK);
    EXPECT_EQ(chi.fromNodeId, nInFin);
    EXPECT_EQ(chi.toNodeId, nOut);
    EXPECT_EQ(chi.exitKind, OGMR_EXIT_KIND_NONE);
    EXPECT_DOUBLE_EQ(chi.weight, 1.0);
    EXPECT_DOUBLE_EQ(chi.bandwidth, 12.5);
    EXPECT_EQ(ogmrPatternGetChannelAt(pat, 2u, &chi), OGMR_STATUS_INVALID_ARGUMENT);

    // Graph entry queries (canonical order: mMana before mFire)
    EXPECT_EQ(ogmrGraphGetEntryCount(graph), 2u);
    OgmrGraphEntryInfo e0{}, e1{};
    ASSERT_EQ(ogmrGraphGetEntryAt(graph, 0u, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphGetEntryAt(graph, 1u, &e1), OGMR_STATUS_OK);
    EXPECT_EQ(e0.measureId, mMana);
    EXPECT_DOUBLE_EQ(e0.topologyBandwidth, 12.5);
    EXPECT_EQ(e1.measureId, mFire);
    EXPECT_TRUE(std::isinf(e1.topologyBandwidth) && e1.topologyBandwidth > 0.0);
    EXPECT_EQ(ogmrGraphGetEntryAt(graph, 2u, &gei), OGMR_STATUS_INVALID_ARGUMENT);

    ogmrGraphRelease(graph);
    ogmrPatternRelease(pat);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiV1, JsonRoundTripNamedRefsAtomicRollbackAndAllocatorOom) {
    // 1. Lossless DumpJson -> LoadJson -> Build round-trip for Lexicon & Pattern + External NamedPattern Graph LoadJson
    {
        TrackingAllocator ta;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cd{&vt, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0, mC = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("alpha"), &mA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("beta"), &mB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("gamma"), &mC), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 0.8, 0.1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mC, 0.5, 0.25), OGMR_STATUS_OK);

        OgmrParamDesc pList[3] = {
            {sv("radius"), OgmrRange{0.0, 10.0}},
            {OgmrStringView{nullptr, 0u}, OgmrRange{-kInf, 5.0}},
            {sv("open"), OgmrRange{-kInf, kInf}}
        };
        OgmrMeasureId wl[2] = {mB, mC};
        OgmrConceptDesc c0{sv("any_c"), 0u, 0u, nullptr, nullptr};
        OgmrConceptDesc c1{sv("one_c"), 1u, 0u, &mA, nullptr};
        OgmrConceptDesc c2{sv("wl_c"), 2u, 3u, wl, pList};
        OgmrConceptId cid0 = 0, cid1 = 0, cid2 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &c0, &cid0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &c1, &cid1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &c2, &cid2), OGMR_STATUS_OK);

        OgmrLexicon lex1 = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex1), OGMR_STATUS_OK);

        // Lexicon DumpJson -> LoadJson under ForbidGlobalNewGuard
        std::string dumpedLex;
        dumpedLex.reserve(4096);
        {
            ForbidGlobalNewGuard noGlobalNew;
            ASSERT_EQ(ogmrLexiconDumpJson(lex1, collectStringSink, &dumpedLex), OGMR_STATUS_OK);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        OgmrJsonError jErr{99u, 99u, 99u, OGMR_JSON_ERROR_SYNTAX};
        {
            ForbidGlobalNewGuard noGlobalNew;
            ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(dumpedLex), &jErr), OGMR_STATUS_OK);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_NONE);
        OgmrLexicon lex2 = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex2), OGMR_STATUS_OK);

        // Verify lossless Lexicon round-trip (counts, whitelists, named/unnamed params, +/-inf bounds, routes)
        EXPECT_EQ(ogmrLexiconGetMeasureCount(lex2), 3u);
        EXPECT_EQ(ogmrLexiconGetConceptCount(lex2), 3u);
        EXPECT_EQ(ogmrLexiconGetConversionCount(lex2), 2u);
        OgmrMeasureId mA2 = 0, mB2 = 0, mC2 = 0;
        ASSERT_EQ(ogmrLexiconFindMeasure(lex2, sv("alpha"), &mA2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconFindMeasure(lex2, sv("beta"), &mB2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconFindMeasure(lex2, sv("gamma"), &mC2), OGMR_STATUS_OK);
        OgmrConversionRoute r1{}, r2{};
        ASSERT_EQ(ogmrLexiconGetConversionRoute(lex1, mA, mC, &r1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconGetConversionRoute(lex2, mA2, mC2, &r2), OGMR_STATUS_OK);
        EXPECT_EQ(r2.reachable, OGMR_TRUE);
        EXPECT_EQ(r2.hops, r1.hops);
        EXPECT_DOUBLE_EQ(r2.rate, r1.rate);
        EXPECT_DOUBLE_EQ(r2.retention, r1.retention);

        OgmrConceptId cid2Rt = 0;
        ASSERT_EQ(ogmrLexiconFindConcept(lex2, sv("wl_c"), &cid2Rt), OGMR_STATUS_OK);
        OgmrConceptInfo ci2{};
        ASSERT_EQ(ogmrLexiconGetConceptInfo(lex2, cid2Rt, &ci2), OGMR_STATUS_OK);
        ASSERT_EQ(ci2.allowedMeasureCount, 2u);
        EXPECT_EQ(ci2.allowedMeasures[0], mB2);
        EXPECT_EQ(ci2.allowedMeasures[1], mC2);
        ASSERT_EQ(ci2.paramCount, 3u);
        EXPECT_EQ(fromSv(ci2.params[0].name), "radius");
        EXPECT_EQ(ci2.params[1].name.length, 0u);
        EXPECT_TRUE(std::isinf(ci2.params[1].range.min) && ci2.params[1].range.min < 0.0);
        EXPECT_DOUBLE_EQ(ci2.params[1].range.max, 5.0);
        EXPECT_EQ(fromSv(ci2.params[2].name), "open");
        EXPECT_TRUE(std::isinf(ci2.params[2].range.min) && ci2.params[2].range.min < 0.0);
        EXPECT_TRUE(std::isinf(ci2.params[2].range.max) && ci2.params[2].range.max > 0.0);

        // Pattern DumpJson -> LoadJson lossless round-trip (all exit kinds, finite & +inf bandwidth)
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex1, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nAct = 0, nFlow = 0, nMatch = 0, nRest = 0;
        const double pVals[3] = {3.0, 2.0, -4.0};
        OgmrNodeDesc dnIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dnAct{mB, cid2, 2.0, 0.5, 3u, pVals};
        OgmrNodeDesc dnEnd{mC, cid0, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dnIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dnAct, &nAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dnEnd, &nFlow), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dnEnd, &nMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dnEnd, &nRest), OGMR_STATUS_OK);
        OgmrChannelDesc cNone{nIn, nAct, OGMR_EXIT_KIND_NONE, 1.0, 15.0};
        OgmrChannelDesc cFlow{nAct, nFlow, OGMR_EXIT_KIND_FLOW, 0.3, kInf};
        OgmrChannelDesc cMatch{nAct, nMatch, OGMR_EXIT_KIND_MATCH, 0.6, 8.0};
        OgmrChannelDesc cRest{nAct, nRest, OGMR_EXIT_KIND_REST, 0.4, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &cNone), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &cFlow), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &cMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &cRest), OGMR_STATUS_OK);

        OgmrPattern pat1 = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat1), OGMR_STATUS_OK);

        std::string dumpedPat;
        dumpedPat.reserve(4096);
        {
            ForbidGlobalNewGuard noGlobalNew;
            ASSERT_EQ(ogmrPatternDumpJson(pat1, collectStringSink, &dumpedPat), OGMR_STATUS_OK);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        {
            ForbidGlobalNewGuard noGlobalNew;
            ASSERT_EQ(ogmrPatternBuilderLoadJson(pb, sv(dumpedPat), &jErr), OGMR_STATUS_OK);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        OgmrPattern pat2 = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternGetNodeCount(pat2), 5u);
        EXPECT_EQ(ogmrPatternGetChannelCount(pat2), 4u);
        OgmrChannelInfo ch0{}, ch1{};
        ASSERT_EQ(ogmrPatternGetChannelAt(pat2, 0u, &ch0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternGetChannelAt(pat2, 1u, &ch1), OGMR_STATUS_OK);
        EXPECT_DOUBLE_EQ(ch0.bandwidth, 15.0);
        EXPECT_EQ(ch1.exitKind, OGMR_EXIT_KIND_FLOW);
        EXPECT_TRUE(std::isinf(ch1.bandwidth) && ch1.bandwidth > 0.0);

        // External OgmrNamedPattern + named instance refs in GraphBuilderLoadJson
        OgmrPatternBuilder pbExt = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex1, &pbExt), OGMR_STATUS_OK);
        const char* patNamedJson = R"({
            "format": "ogmr-pattern/1.0.0",
            "lexicon": "test.lex",
            "nodes": [
                { "name": "in_a", "measure": "alpha" },
                { "name": "act_b", "concept": "one_c" }
            ],
            "channels": [
                { "from": "in_a", "to": "act_b", "weight": 1.0, "bandwidth": 20.0 }
            ]
        })";
        ASSERT_EQ(ogmrPatternBuilderLoadJson(pbExt, sv(patNamedJson), &jErr), OGMR_STATUS_OK);
        OgmrPattern patExt = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuild(pbExt, &patExt), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pbExt);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex1, &gb), OGMR_STATUS_OK);
        OgmrNamedPattern extTable[1] = { { sv("ext.src"), patExt } };
        const char* graphNamedJson = R"({
            "format": "ogmr-graph/1.0.0",
            "lexicon": "test.lex",
            "patterns": {
                "inline.sink": {
                    "format": "ogmr-pattern/1.0.0",
                    "lexicon": "test.lex",
                    "nodes": [
                        { "name": "leaf", "measure": "gamma", "concept": "any_c" }
                    ]
                }
            },
            "instances": [
                { "pattern": "ext.src", "name": "head" },
                { "pattern": "inline.sink", "name": "tail" }
            ],
            "channels": [
                { "fromInstance": "head", "fromNode": 2, "exit": "flow",
                  "toInstance": "tail", "toNode": "leaf", "weight": 0.5, "bandwidth": 5.0 }
            ]
        })";
        {
            ForbidGlobalNewGuard noGlobalNew;
            ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 1u, extTable, sv(graphNamedJson), &jErr), OGMR_STATUS_OK);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        OgmrGraph composed = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &composed), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetEntryCount(composed), 1u);
        OgmrGraphEntryInfo ge{};
        ASSERT_EQ(ogmrGraphGetEntryAt(composed, 0u, &ge), OGMR_STATUS_OK);
        EXPECT_EQ(ge.measureId, mA);
        EXPECT_DOUBLE_EQ(ge.topologyBandwidth, 20.0);

        ogmrGraphRelease(composed);
        ogmrGraphBuilderRelease(gb);
        ogmrPatternRelease(patExt);
        ogmrPatternRelease(pat2);
        ogmrPatternRelease(pat1);
        ogmrPatternBuilderRelease(pb);
        ogmrLexiconRelease(lex2);
        ogmrLexiconRelease(lex1);
        ogmrLexiconBuilderRelease(lb);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean());
    }

    // 2. Atomic rollback & exact OgmrJsonError codes (including byteOffset/line/column on SYNTAX)
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mKeep = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("keep_me"), &mKeep), OGMR_STATUS_OK);

        // Multi-line syntax error: verify byteOffset, line == 2, column == 10, code == SYNTAX
        const char* badSyntax = "{\n  \"id\": @\n}";
        OgmrJsonError err{};
        EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(badSyntax), &err), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_SYNTAX);
        EXPECT_EQ(err.line, 2u);
        EXPECT_EQ(err.column, 9u);
        EXPECT_EQ(err.byteOffset, 10u);

        struct BadLexCase {
            const char* json;
            OgmrJsonErrorCode code;
        };
        const BadLexCase badLexCases[] = {
            {"[]", OGMR_JSON_ERROR_SCHEMA_TYPE},
            {R"({"format":"ogmr-lexicon/1.0.0"})", OGMR_JSON_ERROR_MISSING_FIELD},
            {R"({"format":"ogmr-lexicon/1.0.0","id":"x","bogus":1})", OGMR_JSON_ERROR_UNKNOWN_FIELD},
            {R"({"format":"ogmr-lexicon/1.0.0","id":"x","concepts":[{"name":"c","allowedMeasures":["nope"]}]})", OGMR_JSON_ERROR_UNRESOLVED_REF},
            {R"({"format":"ogmr-lexicon/1.0.0","id":"x","measures":[{"name":"a"},{"name":"a"}]})", OGMR_JSON_ERROR_DUPLICATE_NAME},
            {R"({"format":"ogmr-lexicon/1.0.0","id":"x","measures":[{"name":""}]})", OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE},
            {R"({"format":"ogmr-lexicon/9.9.9","id":"x"})", OGMR_JSON_ERROR_VALIDATION_FAILED},
        };
        for (size_t i = 0; i < std::size(badLexCases); ++i) {
            err = OgmrJsonError{};
            EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(badLexCases[i].json), &err),
                      OGMR_STATUS_VALIDATION_FAILED) << "case=" << i;
            EXPECT_EQ(err.code, badLexCases[i].code) << "case=" << i;
        }

        // Pre-populated LexiconBuilder must remain 100% intact!
        OgmrLexicon lexKept = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lexKept), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconGetMeasureCount(lexKept), 1u);
        OgmrMeasureId foundKeep = 0;
        ASSERT_EQ(ogmrLexiconFindMeasure(lexKept, sv("keep_me"), &foundKeep), OGMR_STATUS_OK);
        EXPECT_EQ(foundKeep, mKeep);

        // Pre-populated PatternBuilder & GraphBuilder rollback checks
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lexKept, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dKeep{mKeep, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nidKeep = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dKeep, &nidKeep), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderLoadJson(pb, sv(R"({"format":"ogmr-pattern/1.0.0","lexicon":"x","nodes":[]})"), &err),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        OgmrPattern patKept = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuild(pb, &patKept), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternGetNodeCount(patKept), 1u);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexKept, &gb), OGMR_STATUS_OK);
        OgmrInstanceId iidKeep = 0;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, patKept, &iidKeep), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr,
                  sv(R"({"format":"ogmr-graph/1.0.0","lexicon":"x","instances":[{"pattern":"missing"}]})"), &err),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_UNRESOLVED_REF);
        OgmrGraph graphKept = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graphKept), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetEntryCount(graphKept), 1u);

        ogmrGraphRelease(graphKept);
        ogmrGraphBuilderRelease(gb);
        ogmrPatternRelease(patKept);
        ogmrPatternBuilderRelease(pb);
        ogmrLexiconRelease(lexKept);
        ogmrLexiconBuilderRelease(lb);
        ogmrContextRelease(ctx);
    }

    // 3. OOM fault injection sweep during JSON LoadJson and DumpJson (zero global new, zero leaks!)
    {
        const char* lexDoc = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "oom.lex",
            "measures": [{"name":"fire"},{"name":"frost"}],
            "conversions": [{"from":"fire","to":"frost","rate":0.8,"loss":0.1}],
            "concepts": [{"name":"burst","allowedMeasures":["fire","frost"],"params":[{"name":"radius","min":0,"max":10}]}]
        })";
        const char* patDoc = R"({
            "format": "ogmr-pattern/1.0.0",
            "lexicon": "oom.lex",
            "nodes": [
                {"name":"src","measure":"fire"},
                {"name":"dst","measure":"frost","concept":"burst","params":{"radius":4}}
            ],
            "channels": [{"from":"src","to":"dst","weight":1.0,"bandwidth":10.0}]
        })";
        const char* graphDoc = R"({
            "format": "ogmr-graph/1.0.0",
            "lexicon": "oom.lex",
            "patterns": {
                "p1": {
                    "format": "ogmr-pattern/1.0.0",
                    "lexicon": "oom.lex",
                    "nodes": [{"name":"in_f","measure":"fire"}]
                },
                "p2": {
                    "format": "ogmr-pattern/1.0.0",
                    "lexicon": "oom.lex",
                    "nodes": [{"name":"out_b","measure":"frost","concept":"burst","params":{"radius":5}}]
                }
            },
            "instances": [{"pattern":"p1","name":"a"},{"pattern":"p2","name":"b"}],
            "channels": [{"fromInstance":"a","fromNode":"in_f","toInstance":"b","toNode":"out_b","weight":1.0,"bandwidth":8.0}]
        })";

        auto runJsonOomPass = [&](size_t failAt, size_t& outOps) -> OgmrStatus {
            TrackingAllocator ta;
            ta.failAtCall = failAt;
            OgmrAllocator vt = ta.vtable();
            OgmrContextDesc cd{&vt, 0u, 0.0};
            OgmrContext ctx = nullptr;
            OgmrStatus st = ogmrContextCreate(&cd, &ctx);
            OgmrLexiconBuilder lb = nullptr;
            OgmrLexicon lex = nullptr;
            OgmrPatternBuilder pb = nullptr;
            OgmrPattern pat = nullptr;
            OgmrGraphBuilder gb = nullptr;
            OgmrGraph g = nullptr;
            std::string sinkBuf;
            sinkBuf.reserve(2048);

            {
                ForbidGlobalNewGuard noGlobalNew;
                if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderCreate(ctx, &lb);
                if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(lexDoc), nullptr);
                if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderBuild(lb, &lex);
                if (st == OGMR_STATUS_OK) st = ogmrLexiconDumpJson(lex, collectStringSink, &sinkBuf);
                if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderCreate(lex, &pb);
                if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderLoadJson(pb, sv(patDoc), nullptr);
                if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderBuild(pb, &pat);
                if (st == OGMR_STATUS_OK) st = ogmrPatternDumpJson(pat, collectStringSink, &sinkBuf);
                if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderCreate(lex, &gb);
                if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(graphDoc), nullptr);
                if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderBuild(gb, &g);
                EXPECT_EQ(noGlobalNew.violations(), 0u);
            }

            ogmrGraphRelease(g);
            ogmrGraphBuilderRelease(gb);
            ogmrPatternRelease(pat);
            ogmrPatternBuilderRelease(pb);
            ogmrLexiconRelease(lex);
            ogmrLexiconBuilderRelease(lb);
            ogmrContextRelease(ctx);

            EXPECT_TRUE(ta.clean()) << "JSON OOM leak/violation at failAt=" << failAt
                                    << " live=" << ta.live.size()
                                    << " violations=" << ta.contractViolations;
            outOps = ta.totalAllocOps;
            return st;
        };

        size_t totalOps = 0;
        ASSERT_EQ(runJsonOomPass(std::numeric_limits<size_t>::max(), totalOps), OGMR_STATUS_OK);
        ASSERT_GT(totalOps, 10u);
        for (size_t k = 0; k < totalOps; ++k) {
            size_t ignored = 0;
            EXPECT_EQ(runJsonOomPass(k, ignored), OGMR_STATUS_OUT_OF_MEMORY) << "k=" << k;
        }
    }
}

TEST(CApiV1, ConformanceVectorsLexiconAndGraph) {
    const std::filesystem::path vecDir =
        std::filesystem::path(__FILE__).parent_path().parent_path().parent_path() / "spec" / "vectors";

    // =====================================================================
    // Part A: All 17 Lexicon Conformance Vectors (spec/vectors/lexicon.json)
    // =====================================================================
    {
        std::string text;
        ASSERT_TRUE(loadFileText(vecDir / "lexicon.json", text)) << "Failed to open lexicon.json in " << vecDir;
        JsonParser parser{text};
        JsonVal root;
        ASSERT_TRUE(parser.parseValue(root));

        const JsonVal* validArr = root.field("valid");
        const JsonVal* invalidArr = root.field("invalid");
        ASSERT_NE(validArr, nullptr);
        ASSERT_NE(invalidArr, nullptr);
        EXPECT_EQ(validArr->arr.size(), 7u);
        EXPECT_EQ(invalidArr->arr.size(), 10u);

        auto loadLexiconFromNode = [&](OgmrContext ctx,
                                       const JsonVal& lexNode,
                                       const std::unordered_map<std::string, OgmrLexicon>& env,
                                       OgmrLexicon* outLex,
                                       OgmrJsonError* outErr,
                                       OgmrStatus& outLoadStatus,
                                       OgmrStatus& outBuildStatus) {
            if (outLex) *outLex = nullptr;
            outLoadStatus = OGMR_STATUS_OK;
            outBuildStatus = OGMR_STATUS_OK;
            std::vector<OgmrLexicon> imports;
            if (const JsonVal* impArr = lexNode.field("imports")) {
                for (const auto& iv : impArr->arr) {
                    auto it = env.find(iv.sVal);
                    ASSERT_NE(it, env.end()) << "Missing prereq lexicon id: " << iv.sVal;
                    imports.push_back(it->second);
                }
            }
            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            outLoadStatus = ogmrLexiconBuilderLoadJson(
                lb, static_cast<uint32_t>(imports.size()),
                imports.empty() ? nullptr : imports.data(),
                sv(lexNode.rawSlice(text)), outErr);
            if (outLoadStatus == OGMR_STATUS_OK) {
                outBuildStatus = ogmrLexiconBuilderBuild(lb, outLex);
            }
            ogmrLexiconBuilderRelease(lb);
        };

        // 7 Valid Lexicon Vectors
        for (const auto& vec : validArr->arr) {
            const std::string& vName = vec.field("name")->sVal;
            SCOPED_TRACE("LexiconValid:" + vName);
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
            std::unordered_map<std::string, OgmrLexicon> env;

            if (const JsonVal* prereqs = vec.field("prereqLexicons")) {
                for (const auto& p : prereqs->arr) {
                    OgmrLexicon pLex = nullptr;
                    OgmrJsonError err{};
                    OgmrStatus loadSt{}, buildSt{};
                    ASSERT_NO_FATAL_FAILURE(loadLexiconFromNode(ctx, p, env, &pLex, &err, loadSt, buildSt));
                    ASSERT_EQ(loadSt, OGMR_STATUS_OK) << "prereq error code=" << err.code;
                    ASSERT_EQ(buildSt, OGMR_STATUS_OK);
                    env[p.field("id")->sVal] = pLex;
                }
            }

            OgmrLexicon lex = nullptr;
            OgmrJsonError err{};
            OgmrStatus loadSt{}, buildSt{};
            ASSERT_NO_FATAL_FAILURE(loadLexiconFromNode(ctx, *vec.field("lexicon"), env, &lex, &err, loadSt, buildSt));
            ASSERT_EQ(loadSt, OGMR_STATUS_OK) << "json error code=" << err.code;
            ASSERT_EQ(buildSt, OGMR_STATUS_OK);

            if (const JsonVal* expM = vec.field("expectedMeasures")) {
                EXPECT_EQ(ogmrLexiconGetMeasureCount(lex), static_cast<uint32_t>(expM->arr.size()));
                for (const auto& m : expM->arr) {
                    OgmrMeasureId mid = 0;
                    EXPECT_EQ(ogmrLexiconFindMeasure(lex, sv(m.sVal), &mid), OGMR_STATUS_OK) << m.sVal;
                }
            }
            if (const JsonVal* expC = vec.field("expectedConcepts")) {
                EXPECT_EQ(ogmrLexiconGetConceptCount(lex), static_cast<uint32_t>(expC->arr.size()));
                for (const auto& c : expC->arr) {
                    OgmrConceptId cid = 0;
                    EXPECT_EQ(ogmrLexiconFindConcept(lex, sv(c.sVal), &cid), OGMR_STATUS_OK) << c.sVal;
                }
            }
            if (const JsonVal* expR = vec.field("expectedRoutes")) {
                for (const auto& r : expR->arr) {
                    OgmrMeasureId fm = 0, tm = 0;
                    ASSERT_EQ(ogmrLexiconFindMeasure(lex, sv(r.field("from")->sVal), &fm), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrLexiconFindMeasure(lex, sv(r.field("to")->sVal), &tm), OGMR_STATUS_OK);
                    OgmrConversionRoute route{};
                    ASSERT_EQ(ogmrLexiconGetConversionRoute(lex, fm, tm, &route), OGMR_STATUS_OK);
                    const bool wantReach = r.field("reachable")->bVal;
                    EXPECT_EQ(route.reachable == OGMR_TRUE, wantReach);
                    if (wantReach) {
                        EXPECT_EQ(route.hops, static_cast<uint32_t>(r.field("hops")->nVal));
                        EXPECT_NEAR(route.rate, r.field("rate")->nVal, 1e-12);
                        EXPECT_NEAR(route.retention, 1.0 - r.field("totalLoss")->nVal, 1e-12);
                    }
                }
            }

            ogmrLexiconRelease(lex);
            for (auto& [_, handle] : env) ogmrLexiconRelease(handle);
            ogmrContextRelease(ctx);
        }

        // 10 Invalid Lexicon Vectors
        for (const auto& vec : invalidArr->arr) {
            const std::string& vName = vec.field("name")->sVal;
            SCOPED_TRACE("LexiconInvalid:" + vName);
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
            std::unordered_map<std::string, OgmrLexicon> env;

            if (const JsonVal* prereqs = vec.field("prereqLexicons")) {
                for (const auto& p : prereqs->arr) {
                    OgmrLexicon pLex = nullptr;
                    OgmrJsonError err{};
                    OgmrStatus loadSt{}, buildSt{};
                    ASSERT_NO_FATAL_FAILURE(loadLexiconFromNode(ctx, p, env, &pLex, &err, loadSt, buildSt));
                    ASSERT_EQ(loadSt, OGMR_STATUS_OK);
                    ASSERT_EQ(buildSt, OGMR_STATUS_OK);
                    env[p.field("id")->sVal] = pLex;
                }
            }

            OgmrLexicon lex = nullptr;
            OgmrJsonError err{};
            OgmrStatus loadSt{}, buildSt{};
            ASSERT_NO_FATAL_FAILURE(loadLexiconFromNode(ctx, *vec.field("lexicon"), env, &lex, &err, loadSt, buildSt));
            EXPECT_EQ(lex, nullptr);

            if (vName == "arbitrage_direct_rate_cycle" || vName == "arbitrage_byproduct_loss_amplified_cycle") {
                EXPECT_EQ(loadSt, OGMR_STATUS_VALIDATION_FAILED);
                EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
            } else if (vName == "import_distinct_id_same_measure_name_collision") {
                EXPECT_EQ(loadSt, OGMR_STATUS_ALREADY_EXISTS);
                EXPECT_EQ(err.code, OGMR_JSON_ERROR_DUPLICATE_NAME);
            } else if (vName == "duplicate_measure_name" || vName == "duplicate_concept_name" ||
                       vName == "duplicate_concept_param_name") {
                EXPECT_EQ(loadSt, OGMR_STATUS_VALIDATION_FAILED);
                EXPECT_EQ(err.code, OGMR_JSON_ERROR_DUPLICATE_NAME);
            } else if (vName == "concept_references_unknown_measure") {
                EXPECT_EQ(loadSt, OGMR_STATUS_VALIDATION_FAILED);
                EXPECT_EQ(err.code, OGMR_JSON_ERROR_UNRESOLVED_REF);
            } else {
                EXPECT_EQ(loadSt, OGMR_STATUS_VALIDATION_FAILED);
                EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
            }

            for (auto& [_, handle] : env) ogmrLexiconRelease(handle);
            ogmrContextRelease(ctx);
        }
    }

    // =====================================================================
    // Part B: All 21 Graph Conformance Vectors (spec/vectors/graph.json)
    // =====================================================================
    {
        std::string text;
        ASSERT_TRUE(loadFileText(vecDir / "graph.json", text)) << "Failed to open graph.json in " << vecDir;
        JsonParser parser{text};
        JsonVal root;
        ASSERT_TRUE(parser.parseValue(root));

        const JsonVal* lexArr = root.field("lexicons");
        const JsonVal* validArr = root.field("valid");
        const JsonVal* invalidArr = root.field("invalid");
        ASSERT_NE(lexArr, nullptr);
        ASSERT_NE(validArr, nullptr);
        ASSERT_NE(invalidArr, nullptr);
        EXPECT_EQ(validArr->arr.size(), 8u);
        EXPECT_EQ(invalidArr->arr.size(), 13u);

        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        std::unordered_map<std::string, OgmrLexicon> lexMap;
        for (const auto& lNode : lexArr->arr) {
            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrJsonError err{};
            ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(lNode.rawSlice(text)), &err), OGMR_STATUS_OK);
            OgmrLexicon lex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);
            lexMap[lNode.field("id")->sVal] = lex;
        }

        auto checkTopoBw = [](double actual, const JsonVal& expectedVal) {
            if (expectedVal.kind == JsonVal::Kind::Null) {
                EXPECT_TRUE(std::isinf(actual) && actual > 0.0) << "expected +INFINITY, got " << actual;
            } else {
                EXPECT_NEAR(actual, expectedVal.nVal, 1e-12);
            }
        };

        auto checkGraphExpectations = [&](OgmrLexicon lex, OgmrGraph g, const JsonVal& vec) {
            const JsonVal* expIn = vec.field("expectedInEntries");
            ASSERT_NE(expIn, nullptr);
            ASSERT_EQ(ogmrGraphGetEntryCount(g), static_cast<uint32_t>(expIn->arr.size()));
            for (uint32_t i = 0u; i < expIn->arr.size(); ++i) {
                OgmrGraphEntryInfo ei{};
                ASSERT_EQ(ogmrGraphGetEntryAt(g, i, &ei), OGMR_STATUS_OK);
                OgmrMeasureId wantM = 0;
                ASSERT_EQ(ogmrLexiconFindMeasure(lex, sv(expIn->arr[i].field("measure")->sVal), &wantM), OGMR_STATUS_OK);
                EXPECT_EQ(ei.measureId, wantM);
                checkTopoBw(ei.topologyBandwidth, *expIn->arr[i].field("topologyBandwidth"));
            }

            const JsonVal* expOut = vec.field("expectedOutNodes");
            ASSERT_NE(expOut, nullptr);
            std::vector<const ogmr::detail::CoreNode*> outs;
            for (const auto& cn : g->nodes) {
                if (cn.kind == ogmr::detail::CoreNodeKind::WorldOut) outs.push_back(&cn);
            }
            ASSERT_EQ(outs.size(), expOut->arr.size());
            for (size_t i = 0u; i < expOut->arr.size(); ++i) {
                const auto& want = expOut->arr[i];
                OgmrMeasureId wantM = 0;
                OgmrConceptId wantC = 0;
                ASSERT_EQ(ogmrLexiconFindMeasure(lex, sv(want.field("measure")->sVal), &wantM), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrLexiconFindConcept(lex, sv(want.field("concept")->sVal), &wantC), OGMR_STATUS_OK);
                EXPECT_EQ(outs[i]->measureId, wantM);
                EXPECT_EQ(outs[i]->conceptId, wantC);
                checkTopoBw(outs[i]->topoB, *want.field("topologyBandwidth"));
                const auto& wantParams = want.field("clampedParams")->arr;
                ASSERT_EQ(outs[i]->clampedParams.size(), wantParams.size());
                for (size_t pi = 0u; pi < wantParams.size(); ++pi) {
                    EXPECT_NEAR(outs[i]->clampedParams[pi], wantParams[pi].nVal, 1e-12);
                }
            }
        };

        // 8 Valid Graph Vectors
        for (const auto& vec : validArr->arr) {
            const std::string& vName = vec.field("name")->sVal;
            const std::string& target = vec.field("target")->sVal;
            SCOPED_TRACE("GraphValid:" + vName);

            if (target == "PATTERN_ONLY") {
                const JsonVal& patNode = *vec.field("pattern");
                OgmrLexicon lex = lexMap.at(patNode.field("lexicon")->sVal);
                OgmrPatternBuilder pb = nullptr;
                ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
                OgmrJsonError err{};
                ASSERT_EQ(ogmrPatternBuilderLoadJson(pb, sv(patNode.rawSlice(text)), &err), OGMR_STATUS_OK);
                OgmrPattern pat = nullptr;
                ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrPatternGetNodeCount(pat), 1u);
                OgmrNodeInfo ni{};
                ASSERT_EQ(ogmrPatternGetNodeAt(pat, 0u, &ni), OGMR_STATUS_OK);
                OgmrConceptInfo ci{};
                ASSERT_EQ(ogmrLexiconGetConceptInfo(lex, ni.conceptId, &ci), OGMR_STATUS_OK);
                ASSERT_EQ(ni.paramCount, 1u);
                const double clamped = std::clamp(ni.params[0], ci.params[0].range.min, ci.params[0].range.max);
                EXPECT_NEAR(clamped, 25.0, 1e-12);
                // Direct build must reject 0 auto-IN
                OgmrGraph noGraph = nullptr;
                EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &noGraph), OGMR_STATUS_VALIDATION_FAILED);
                ogmrPatternRelease(pat);
                ogmrPatternBuilderRelease(pb);
            } else if (target == "DIRECT_GRAPH") {
                const JsonVal& patNode = *vec.field("pattern");
                OgmrLexicon lex = lexMap.at(patNode.field("lexicon")->sVal);
                OgmrPatternBuilder pb = nullptr;
                ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
                OgmrJsonError err{};
                ASSERT_EQ(ogmrPatternBuilderLoadJson(pb, sv(patNode.rawSlice(text)), &err), OGMR_STATUS_OK);
                OgmrGraph g = nullptr;
                ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
                checkGraphExpectations(lex, g, vec);
                ogmrGraphRelease(g);
                ogmrPatternBuilderRelease(pb);
            } else {
                ASSERT_EQ(target, "GRAPH");
                const JsonVal& gNode = *vec.field("graph");
                OgmrLexicon lex = lexMap.at(gNode.field("lexicon")->sVal);
                OgmrGraphBuilder gb = nullptr;
                ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
                OgmrJsonError err{};
                ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(gNode.rawSlice(text)), &err), OGMR_STATUS_OK);
                OgmrGraph g = nullptr;
                ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
                checkGraphExpectations(lex, g, vec);
                ogmrGraphRelease(g);
                ogmrGraphBuilderRelease(gb);
            }
        }

        // 13 Invalid Graph Vectors
        for (const auto& vec : invalidArr->arr) {
            const std::string& vName = vec.field("name")->sVal;
            SCOPED_TRACE("GraphInvalid:" + vName);
            const JsonVal& patNode = *vec.field("pattern");
            OgmrLexicon lex = lexMap.at(patNode.field("lexicon")->sVal);

            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrJsonError err{};
            const OgmrStatus loadSt = ogmrPatternBuilderLoadJson(pb, sv(patNode.rawSlice(text)), &err);
            OgmrGraph g = nullptr;
            OgmrStatus buildSt = OGMR_STATUS_OK;
            if (loadSt == OGMR_STATUS_OK) {
                buildSt = ogmrPatternBuilderBuildGraph(pb, &g);
            }
            EXPECT_EQ(g, nullptr);

            if (vName == "direct_graph_zero_auto_in_rejected") {
                EXPECT_EQ(loadSt, OGMR_STATUS_OK);
                EXPECT_EQ(buildSt, OGMR_STATUS_VALIDATION_FAILED);
            } else if (vName == "non_positive_internal_bandwidth") {
                EXPECT_EQ(loadSt, OGMR_STATUS_VALIDATION_FAILED);
                EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);
            } else {
                EXPECT_EQ(loadSt, OGMR_STATUS_VALIDATION_FAILED);
                EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
            }
            ogmrPatternBuilderRelease(pb);
        }

        for (auto& [_, handle] : lexMap) ogmrLexiconRelease(handle);
        ogmrContextRelease(ctx);
    }
}

TEST(CApiV1, LoadJsonLastOwnerDropAllocatorSafety) {
    struct LastOwnerDropAlloc {
        TrackingAllocator base;
        std::function<void()> onFirstAlloc;
        bool armed = false;
        bool fired = false;

        static void* OGMR_CALL doAlloc(void* ud, size_t size, size_t align) {
            auto* self = static_cast<LastOwnerDropAlloc*>(ud);
            if (self->armed) {
                self->armed = false;
                self->fired = true;
                if (self->onFirstAlloc) self->onFirstAlloc();
            }
            return TrackingAllocator::doAlloc(&self->base, size, align);
        }

        static void* OGMR_CALL doRealloc(void* ud, void* ptr, size_t oldSize, size_t newSize, size_t align) {
            return TrackingAllocator::doRealloc(&static_cast<LastOwnerDropAlloc*>(ud)->base,
                                                ptr, oldSize, newSize, align);
        }

        static void OGMR_CALL doDealloc(void* ud, void* ptr, size_t size, size_t align) {
            TrackingAllocator::doDealloc(&static_cast<LastOwnerDropAlloc*>(ud)->base, ptr, size, align);
        }

        OgmrAllocator vtable() { return OgmrAllocator{this, doAlloc, doRealloc, doDealloc}; }
    };

    LastOwnerDropAlloc hostile;
    OgmrAllocator vt = hostile.vtable();
    OgmrContextDesc cd{&vt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    // 1. ogmrLexiconBuilderLoadJson: hostile allocator drops caller's last ref to imports[0] on first alloc.
    OgmrLexicon baseLex = nullptr;
    {
        const char* baseJson = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "hostile.base",
            "measures": [{"name": "mana"}],
            "concepts": [{"name": "spark", "allowedMeasures": ["mana"]}]
        })";
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrJsonError err{};
        ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(baseJson), &err), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &baseLex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
    }

    OgmrLexicon childLex = nullptr;
    {
        const char* childJson = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "hostile.child",
            "imports": ["hostile.base"],
            "measures": [{"name": "fire"}],
            "conversions": [{"from": "mana", "to": "fire", "rate": 0.5, "loss": 0.1}],
            "concepts": [{"name": "flare", "allowedMeasures": ["fire"]}]
        })";
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);

        const OgmrLexicon importSpan[1] = {baseLex};
        hostile.fired = false;
        hostile.onFirstAlloc = [&]() {
            OgmrLexicon dropMe = baseLex;
            baseLex = nullptr;
            ogmrLexiconRelease(dropMe);
        };
        hostile.armed = true;

        OgmrJsonError err{};
        EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb, 1u, importSpan, sv(childJson), &err), OGMR_STATUS_OK);
        EXPECT_TRUE(hostile.fired);
        EXPECT_EQ(baseLex, nullptr);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &childLex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrMeasureId mMana = 0, mFire = 0;
        OgmrConceptId cSpark = 0, cFlare = 0;
        EXPECT_EQ(ogmrLexiconFindMeasure(childLex, sv("mana"), &mMana), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconFindMeasure(childLex, sv("fire"), &mFire), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconFindConcept(childLex, sv("spark"), &cSpark), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconFindConcept(childLex, sv("flare"), &cFlare), OGMR_STATUS_OK);
        OgmrConversionRoute rt{};
        ASSERT_EQ(ogmrLexiconGetConversionRoute(childLex, mMana, mFire, &rt), OGMR_STATUS_OK);
        EXPECT_EQ(rt.reachable, OGMR_TRUE);
        EXPECT_NEAR(rt.rate, 0.5, 1e-12);
        EXPECT_NEAR(rt.retention, 0.9, 1e-12);
    }

    // 2. ogmrGraphBuilderLoadJson: hostile allocator drops caller's last ref to patterns[0].pattern on first alloc.
    OgmrPattern extPat = nullptr;
    {
        const char* patJson = R"({
            "format": "ogmr-pattern/1.0.0",
            "lexicon": "hostile.child",
            "nodes": [
                {"name": "entry", "measure": "mana"},
                {"name": "act", "measure": "fire", "concept": "flare"}
            ],
            "channels": [{"from": "entry", "to": "act", "weight": 1.0, "bandwidth": 12.0}]
        })";
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(childLex, &pb), OGMR_STATUS_OK);
        OgmrJsonError err{};
        ASSERT_EQ(ogmrPatternBuilderLoadJson(pb, sv(patJson), &err), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderBuild(pb, &extPat), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
    }

    {
        const char* graphJson = R"({
            "format": "ogmr-graph/1.0.0",
            "lexicon": "hostile.child",
            "instances": [{"pattern": "ext", "name": "inst0"}]
        })";
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(childLex, &gb), OGMR_STATUS_OK);

        const OgmrNamedPattern patSpan[1] = {{sv("ext"), extPat}};
        hostile.fired = false;
        hostile.onFirstAlloc = [&]() {
            OgmrPattern dropMe = extPat;
            extPat = nullptr;
            ogmrPatternRelease(dropMe);
        };
        hostile.armed = true;

        OgmrJsonError err{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 1u, patSpan, sv(graphJson), &err), OGMR_STATUS_OK);
        EXPECT_TRUE(hostile.fired);
        EXPECT_EQ(extPat, nullptr);

        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphGetEntryCount(g), 1u);
        OgmrGraphEntryInfo ei{};
        ASSERT_EQ(ogmrGraphGetEntryAt(g, 0u, &ei), OGMR_STATUS_OK);
        OgmrMeasureId mMana = 0;
        ASSERT_EQ(ogmrLexiconFindMeasure(childLex, sv("mana"), &mMana), OGMR_STATUS_OK);
        EXPECT_EQ(ei.measureId, mMana);
        EXPECT_NEAR(ei.topologyBandwidth, 12.0, 1e-12);

        ogmrGraphRelease(g);
        ogmrGraphBuilderRelease(gb);
    }

    ogmrLexiconRelease(childLex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(hostile.base.clean()) << "live=" << hostile.base.live.size()
                                      << " violations=" << hostile.base.contractViolations;
}

TEST(CApiV1, LoadJsonSemanticValidationAtomicRollback) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    // 1. LexiconBuilder: pre-populate valid lexicon, reject arbitrage JSON atomically, rebuild original intact.
    OgmrLexicon validLex = nullptr;
    {
        const char* goodLexJson = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "atomic.good",
            "measures": [{"name": "mana"}, {"name": "fire"}, {"name": "ice"}],
            "conversions": [{"from": "mana", "to": "fire", "rate": 0.8, "loss": 0.1}],
            "concepts": [{"name": "bolt", "allowedMeasures": ["fire"]}]
        })";
        const char* badArbJson = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "atomic.bad_arb",
            "measures": [{"name": "a"}, {"name": "b"}],
            "conversions": [
                {"from": "a", "to": "b", "rate": 2.0, "loss": 0.0},
                {"from": "b", "to": "a", "rate": 1.0, "loss": 0.0}
            ]
        })";
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrJsonError err{};
        ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(goodLexJson), &err), OGMR_STATUS_OK);

        err = OgmrJsonError{};
        EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(badArbJson), &err),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);

        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &validLex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        EXPECT_EQ(ogmrLexiconGetMeasureCount(validLex), 3u);
        EXPECT_EQ(ogmrLexiconGetConceptCount(validLex), 1u);
        OgmrMeasureId mMana = 0, mFire = 0;
        ASSERT_EQ(ogmrLexiconFindMeasure(validLex, sv("mana"), &mMana), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconFindMeasure(validLex, sv("fire"), &mFire), OGMR_STATUS_OK);
        OgmrConversionRoute rt{};
        ASSERT_EQ(ogmrLexiconGetConversionRoute(validLex, mMana, mFire, &rt), OGMR_STATUS_OK);
        EXPECT_EQ(rt.reachable, OGMR_TRUE);
        EXPECT_NEAR(rt.rate, 0.8, 1e-12);
        EXPECT_NEAR(rt.retention, 0.9, 1e-12);
    }

    // 2. PatternBuilder: pre-populate valid pattern, reject semantic-invalid JSONs atomically, rebuild original intact.
    {
        const char* goodPatJson = R"({
            "format": "ogmr-pattern/1.0.0",
            "lexicon": "atomic.good",
            "nodes": [
                {"name": "src", "measure": "mana"},
                {"name": "dst", "measure": "fire", "concept": "bolt"}
            ],
            "channels": [{"from": "src", "to": "dst", "weight": 1.0, "bandwidth": 7.0}]
        })";
        const char* badWeightSumJson = R"({
            "format": "ogmr-pattern/1.0.0",
            "lexicon": "atomic.good",
            "nodes": [
                {"measure": "mana"},
                {"measure": "fire", "concept": "bolt"},
                {"measure": "fire", "concept": "bolt"}
            ],
            "channels": [
                {"from": 1, "to": 2, "weight": 0.6},
                {"from": 1, "to": 3, "weight": 0.6}
            ]
        })";
        const char* badUnreachableJson = R"({
            "format": "ogmr-pattern/1.0.0",
            "lexicon": "atomic.good",
            "nodes": [{"measure": "mana"}, {"measure": "ice"}],
            "channels": [{"from": 1, "to": 2, "weight": 1.0}]
        })";

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(validLex, &pb), OGMR_STATUS_OK);
        OgmrJsonError err{};
        ASSERT_EQ(ogmrPatternBuilderLoadJson(pb, sv(goodPatJson), &err), OGMR_STATUS_OK);

        for (const char* badDoc : {badWeightSumJson, badUnreachableJson}) {
            err = OgmrJsonError{};
            EXPECT_EQ(ogmrPatternBuilderLoadJson(pb, sv(badDoc), &err), OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        }

        OgmrPattern pat = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternGetNodeCount(pat), 2u);
        EXPECT_EQ(ogmrPatternGetChannelCount(pat), 1u);
        ogmrPatternRelease(pat);

        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphGetEntryCount(g), 1u);
        OgmrGraphEntryInfo ei{};
        ASSERT_EQ(ogmrGraphGetEntryAt(g, 0u, &ei), OGMR_STATUS_OK);
        EXPECT_NEAR(ei.topologyBandwidth, 7.0, 1e-12);
        ogmrGraphRelease(g);
        ogmrPatternBuilderRelease(pb);
    }

    // 3. GraphBuilder: pre-populate valid graph, reject 0-auto-IN and weight-sum>1 graphs atomically, rebuild original intact.
    {
        const char* goodGraphJson = R"({
            "format": "ogmr-graph/1.0.0",
            "lexicon": "atomic.good",
            "patterns": {
                "p_in": {"format": "ogmr-pattern/1.0.0", "lexicon": "atomic.good", "nodes": [{"name": "i", "measure": "mana"}]},
                "p_out": {"format": "ogmr-pattern/1.0.0", "lexicon": "atomic.good", "nodes": [{"name": "o", "measure": "fire", "concept": "bolt"}]}
            },
            "instances": [{"pattern": "p_in", "name": "a"}, {"pattern": "p_out", "name": "b"}],
            "channels": [{"fromInstance": "a", "fromNode": "i", "toInstance": "b", "toNode": "o", "weight": 1.0, "bandwidth": 9.0}]
        })";
        const char* badZeroAutoInGraphJson = R"({
            "format": "ogmr-graph/1.0.0",
            "lexicon": "atomic.good",
            "patterns": {
                "p_only_out": {"format": "ogmr-pattern/1.0.0", "lexicon": "atomic.good", "nodes": [{"name": "o", "measure": "fire", "concept": "bolt"}]}
            },
            "instances": [{"pattern": "p_only_out", "name": "only"}]
        })";
        const char* badWeightGraphJson = R"({
            "format": "ogmr-graph/1.0.0",
            "lexicon": "atomic.good",
            "patterns": {
                "p_in": {"format": "ogmr-pattern/1.0.0", "lexicon": "atomic.good", "nodes": [{"name": "i", "measure": "mana"}]},
                "p_out": {"format": "ogmr-pattern/1.0.0", "lexicon": "atomic.good", "nodes": [{"name": "o", "measure": "fire", "concept": "bolt"}]}
            },
            "instances": [
                {"pattern": "p_in", "name": "a"},
                {"pattern": "p_out", "name": "b"},
                {"pattern": "p_out", "name": "c"}
            ],
            "channels": [
                {"fromInstance": "a", "fromNode": "i", "toInstance": "b", "toNode": "o", "weight": 0.7},
                {"fromInstance": "a", "fromNode": "i", "toInstance": "c", "toNode": "o", "weight": 0.7}
            ]
        })";

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(validLex, &gb), OGMR_STATUS_OK);
        OgmrJsonError err{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(goodGraphJson), &err), OGMR_STATUS_OK);

        for (const char* badDoc : {badZeroAutoInGraphJson, badWeightGraphJson}) {
            err = OgmrJsonError{};
            EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(badDoc), &err), OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        }

        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphGetEntryCount(g), 1u);
        OgmrGraphEntryInfo ei{};
        ASSERT_EQ(ogmrGraphGetEntryAt(g, 0u, &ei), OGMR_STATUS_OK);
        EXPECT_NEAR(ei.topologyBandwidth, 9.0, 1e-12);
        ogmrGraphRelease(g);
        ogmrGraphBuilderRelease(gb);
    }

    ogmrLexiconRelease(validLex);
    ogmrContextRelease(ctx);
}

TEST(CApiV1, LoadJsonRejectedLexiconPreservesContextSymbolIds) {
    // 1. Fresh Context vs untouched control Context: rejecting an arbitrage JSON
    //    (with new measures + new concept) must burn ZERO Context symbol IDs.
    OgmrContext ctx = nullptr, ctrlCtx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctrlCtx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr, ctrlLb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctrlCtx, &ctrlLb), OGMR_STATUS_OK);

    OgmrMeasureId m1 = 0, ctrlM1 = 0;
    OgmrConceptId c1 = 0, ctrlC1 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m_init"), &m1), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "c_init", m1, &c1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(ctrlLb, sv("m_init"), &ctrlM1), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(ctrlLb, "c_init", ctrlM1, &ctrlC1), OGMR_STATUS_OK);
    EXPECT_EQ(m1, 1u);
    EXPECT_EQ(c1, 1u);

    const char* badArbJson = R"({
        "format": "ogmr-lexicon/1.0.0",
        "id": "p1.bad_arb",
        "measures": [{"name": "a"}, {"name": "b"}],
        "conversions": [
            {"from": "a", "to": "b", "rate": 2.0, "loss": 0.0},
            {"from": "b", "to": "a", "rate": 1.0, "loss": 0.0}
        ],
        "concepts": [{"name": "c_bad", "allowedMeasures": ["a", "b"]}]
    })";
    OgmrJsonError err{};
    EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(badArbJson), &err),
              OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);

    OgmrMeasureId m2 = 0, ctrlM2 = 0;
    OgmrConceptId c2 = 0, ctrlC2 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m_next"), &m2), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "c_next", m2, &c2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(ctrlLb, sv("m_next"), &ctrlM2), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(ctrlLb, "c_next", ctrlM2, &ctrlC2), OGMR_STATUS_OK);
    EXPECT_EQ(m2, 2u);
    EXPECT_EQ(c2, 2u);
    EXPECT_EQ(m2, ctrlM2);
    EXPECT_EQ(c2, ctrlC2);

    // 2. Imported measures + new JSON measures + cross-boundary arbitrage conversion
    //    must reject cleanly with ZERO Context IDs burned and preserve builder staging.
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m2, 2.0, 0.0), OGMR_STATUS_OK);
    OgmrLexicon baseLex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &baseLex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrLexiconBuilder lb2 = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb2), OGMR_STATUS_OK);
    OgmrMeasureId m3 = 0, ctrlM3 = 0;
    OgmrConceptId c3 = 0, ctrlC3 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb2, sv("existing_m"), &m3), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb2, "existing_c", m3, &c3), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(ctrlLb, sv("existing_m"), &ctrlM3), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(ctrlLb, "existing_c", ctrlM3, &ctrlC3), OGMR_STATUS_OK);
    EXPECT_EQ(m3, 3u);
    EXPECT_EQ(c3, 3u);

    const char* crossArbJson = R"({
        "format": "ogmr-lexicon/1.0.0",
        "id": "p1.cross_arb",
        "imports": ["p1.base"],
        "measures": [{"name": "bridge_m"}, {"name": "extra_m"}],
        "conversions": [
            {"from": "m_next", "to": "bridge_m", "rate": 1.0, "loss": 0.0},
            {"from": "bridge_m", "to": "m_init", "rate": 1.0, "loss": 0.0}
        ],
        "concepts": [{"name": "bridge_c", "allowedMeasures": ["m_init", "bridge_m"]}]
    })";
    const OgmrLexicon importSpan[1] = {baseLex};
    err = OgmrJsonError{};
    EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb2, 1u, importSpan, sv(crossArbJson), &err),
              OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);

    OgmrMeasureId m4 = 0, ctrlM4 = 0;
    OgmrConceptId c4 = 0, ctrlC4 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb2, sv("m_after"), &m4), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb2, "c_after", m4, &c4), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(ctrlLb, sv("m_after"), &ctrlM4), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(ctrlLb, "c_after", ctrlM4, &ctrlC4), OGMR_STATUS_OK);
    EXPECT_EQ(m4, 4u);
    EXPECT_EQ(c4, 4u);
    EXPECT_EQ(m4, ctrlM4);
    EXPECT_EQ(c4, ctrlC4);

    // Verify lb2 staging remained untouched (only existing_m/m_after and existing_c/c_after).
    OgmrLexicon intactLex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb2, &intactLex), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrLexiconGetMeasureCount(intactLex), 2u);
    EXPECT_EQ(ogmrLexiconGetConceptCount(intactLex), 2u);
    ogmrLexiconRelease(intactLex);

    // 3. Follow-up valid child JSON importing baseLex + non-arbitrage cycle (gain == 1.0)
    //    succeeds, preserves imported IDs, and allocates exact next Context IDs (5, 5).
    const char* validChildJson = R"({
        "format": "ogmr-lexicon/1.0.0",
        "id": "p1.valid_child",
        "imports": ["p1.base"],
        "measures": [{"name": "bridge_m"}],
        "conversions": [
            {"from": "m_next", "to": "bridge_m", "rate": 0.5, "loss": 0.0},
            {"from": "bridge_m", "to": "m_init", "rate": 1.0, "loss": 0.0}
        ],
        "concepts": [{"name": "bridge_c", "allowedMeasures": ["m_init", "bridge_m"]}]
    })";
    err = OgmrJsonError{};
    ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb2, 1u, importSpan, sv(validChildJson), &err), OGMR_STATUS_OK);
    OgmrLexicon childLex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb2, &childLex), OGMR_STATUS_OK);
    OgmrMeasureId foundInit = 0, foundNext = 0, foundBridge = 0;
    OgmrConceptId foundBridgeC = 0;
    ASSERT_EQ(ogmrLexiconFindMeasure(childLex, sv("m_init"), &foundInit), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconFindMeasure(childLex, sv("m_next"), &foundNext), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconFindMeasure(childLex, sv("bridge_m"), &foundBridge), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconFindConcept(childLex, sv("bridge_c"), &foundBridgeC), OGMR_STATUS_OK);
    EXPECT_EQ(foundInit, 1u);
    EXPECT_EQ(foundNext, 2u);
    EXPECT_EQ(foundBridge, 5u);
    EXPECT_EQ(foundBridgeC, 5u);
    OgmrConversionRoute rt{};
    ASSERT_EQ(ogmrLexiconGetConversionRoute(childLex, foundInit, foundBridge, &rt), OGMR_STATUS_OK);
    EXPECT_EQ(rt.reachable, OGMR_TRUE);
    EXPECT_NEAR(rt.rate, 1.0, 1e-12);
    EXPECT_NEAR(rt.retention, 1.0, 1e-12);

    ogmrLexiconRelease(childLex);
    ogmrLexiconBuilderRelease(lb2);
    ogmrLexiconRelease(baseLex);
    ogmrLexiconBuilderRelease(ctrlLb);
    ogmrContextRelease(ctrlCtx);
    ogmrContextRelease(ctx);

    // 4. OOM atomicity: every allocation failure during ogmrLexiconBuilderLoadJson
    //    preserves both builder staging AND Context symbol IDs without burning any ID.
    {
        const char* validDoc = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "p1.oom_id_atomicity",
            "measures": [{"name": "a"}, {"name": "b"}],
            "conversions": [{"from": "a", "to": "b", "rate": 0.75, "loss": 0.1}],
            "concepts": [{"name": "act", "allowedMeasures": ["a", "b"], "params": [{"name": "p", "min": 0, "max": 1}]}]
        })";
        auto runOomIdCheck = [&](size_t failAt, size_t& outLoadOps) -> OgmrStatus {
            TrackingAllocator ta;
            OgmrAllocator vt = ta.vtable();
            OgmrContextDesc cd{&vt, 0u, 0.0};
            OgmrContext oCtx = nullptr;
            OgmrLexiconBuilder oLb = nullptr;
            EXPECT_EQ(ogmrContextCreate(&cd, &oCtx), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderCreate(oCtx, &oLb), OGMR_STATUS_OK);
            OgmrMeasureId seedM = 0;
            OgmrConceptId seedC = 0;
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(oLb, sv("seed_m"), &seedM), OGMR_STATUS_OK);
            EXPECT_EQ(addSimpleConcept(oLb, "seed_c", seedM, &seedC), OGMR_STATUS_OK);
            EXPECT_EQ(seedM, 1u);
            EXPECT_EQ(seedC, 1u);

            const size_t baseOps = ta.totalAllocOps;
            if (failAt != std::numeric_limits<size_t>::max()) {
                ta.failAtCall = baseOps + failAt;
            }
            OgmrJsonError jErr{99u, 99u, 99u, OGMR_JSON_ERROR_SYNTAX};
            OgmrStatus st = OGMR_STATUS_OK;
            {
                ForbidGlobalNewGuard noGlobalNew;
                st = ogmrLexiconBuilderLoadJson(oLb, 0u, nullptr, sv(validDoc), &jErr);
                EXPECT_EQ(noGlobalNew.violations(), 0u);
            }
            outLoadOps = ta.totalAllocOps - baseOps;
            ta.failAtCall = std::numeric_limits<size_t>::max();

            if (st == OGMR_STATUS_OUT_OF_MEMORY) {
                EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_NONE);
                OgmrMeasureId afterM = 0;
                OgmrConceptId afterC = 0;
                EXPECT_EQ(ogmrLexiconBuilderAddMeasure(oLb, sv("after_m"), &afterM), OGMR_STATUS_OK);
                EXPECT_EQ(addSimpleConcept(oLb, "after_c", afterM, &afterC), OGMR_STATUS_OK);
                EXPECT_EQ(afterM, 2u) << "OOM burned measure ID at failAt=" << failAt;
                EXPECT_EQ(afterC, 2u) << "OOM burned concept ID at failAt=" << failAt;
            }

            ogmrLexiconBuilderRelease(oLb);
            ogmrContextRelease(oCtx);
            EXPECT_TRUE(ta.clean()) << "live=" << ta.live.size() << " violations=" << ta.contractViolations;
            return st;
        };

        size_t loadOps = 0u;
        ASSERT_EQ(runOomIdCheck(std::numeric_limits<size_t>::max(), loadOps), OGMR_STATUS_OK);
        ASSERT_GT(loadOps, 5u);
        for (size_t k = 0u; k < loadOps; ++k) {
            size_t ignored = 0u;
            EXPECT_EQ(runOomIdCheck(k, ignored), OGMR_STATUS_OUT_OF_MEMORY) << "k=" << k;
        }
    }
}

TEST(CApiV1, GraphLoadJsonExternalNamedPatternLocalNodeNamesAndIntegralRefs) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    const char* lexJson = R"({
        "format": "ogmr-lexicon/1.0.0",
        "id": "p1.refs",
        "measures": [{"name": "mana"}, {"name": "fire"}],
        "conversions": [{"from": "mana", "to": "fire", "rate": 1.0, "loss": 0.0}],
        "concepts": [{"name": "beam", "allowedMeasures": ["fire"]}]
    })";
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrJsonError err{};
    ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(lexJson), &err), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Non-ASCII UTF-8 node names (Greek alpha \xCE\xB1 and Latin e-acute \xC3\xA9; zero CJK).
    const std::string srcPatJson =
        "{\"format\":\"ogmr-pattern/1.0.0\",\"lexicon\":\"p1.refs\","
        "\"nodes\":[{\"name\":\"src_\xCE\xB1\",\"measure\":\"mana\"}]}";
    const std::string dstPatJson =
        "{\"format\":\"ogmr-pattern/1.0.0\",\"lexicon\":\"p1.refs\","
        "\"nodes\":[{\"name\":\"dst_\xC3\xA9\",\"measure\":\"fire\",\"concept\":\"beam\"}]}";

    OgmrPattern extSrc = nullptr, extDst = nullptr;
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderLoadJson(pb, sv(srcPatJson), &err), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderBuild(pb, &extSrc), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderLoadJson(pb, sv(dstPatJson), &err), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderBuild(pb, &extDst), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
    }

    // 1. External OgmrNamedPattern[] resolves symbolic UTF-8 fromNode/toNode identically to inline patterns.
    const std::string extGraphJson =
        "{\"format\":\"ogmr-graph/1.0.0\",\"lexicon\":\"p1.refs\","
        "\"instances\":[{\"pattern\":\"ext_src\",\"name\":\"i_src\"},"
        "{\"pattern\":\"ext_dst\",\"name\":\"i_dst\"}],"
        "\"channels\":[{\"fromInstance\":\"i_src\",\"fromNode\":\"src_\xCE\xB1\","
        "\"toInstance\":\"i_dst\",\"toNode\":\"dst_\xC3\xA9\",\"weight\":1.0,\"bandwidth\":12.0}]}";
    const std::string inlineGraphJson =
        "{\"format\":\"ogmr-graph/1.0.0\",\"lexicon\":\"p1.refs\","
        "\"patterns\":{\"ext_src\":" + srcPatJson + ",\"ext_dst\":" + dstPatJson + "},"
        "\"instances\":[{\"pattern\":\"ext_src\",\"name\":\"i_src\"},"
        "{\"pattern\":\"ext_dst\",\"name\":\"i_dst\"}],"
        "\"channels\":[{\"fromInstance\":\"i_src\",\"fromNode\":\"src_\xCE\xB1\","
        "\"toInstance\":\"i_dst\",\"toNode\":\"dst_\xC3\xA9\",\"weight\":1.0,\"bandwidth\":12.0}]}";

    const OgmrNamedPattern namedPats[2] = {{sv("ext_src"), extSrc}, {sv("ext_dst"), extDst}};
    OgmrGraph gExt = nullptr, gInline = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 2u, namedPats, sv(extGraphJson), &err), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gExt), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(inlineGraphJson), &err), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gInline), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    ASSERT_EQ(ogmrGraphGetEntryCount(gExt), 1u);
    ASSERT_EQ(ogmrGraphGetEntryCount(gInline), 1u);
    OgmrGraphEntryInfo eiExt{}, eiInline{};
    ASSERT_EQ(ogmrGraphGetEntryAt(gExt, 0u, &eiExt), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphGetEntryAt(gInline, 0u, &eiInline), OGMR_STATUS_OK);
    EXPECT_EQ(eiExt.measureId, eiInline.measureId);
    EXPECT_NEAR(eiExt.topologyBandwidth, 12.0, 1e-12);
    EXPECT_NEAR(eiInline.topologyBandwidth, 12.0, 1e-12);

    // 2. Integral float refs (1.0 / 2.0) load cleanly; fractional float refs (1.5) fail with SCHEMA_TYPE.
    {
        const char* patIntegralFloat = R"({
            "format": "ogmr-pattern/1.0.0",
            "lexicon": "p1.refs",
            "nodes": [{"measure": "mana"}, {"measure": "fire", "concept": "beam"}],
            "channels": [{"from": 1.0, "to": 2.0, "weight": 1.0}]
        })";
        const char* patFracFloat = R"({
            "format": "ogmr-pattern/1.0.0",
            "lexicon": "p1.refs",
            "nodes": [{"measure": "mana"}, {"measure": "fire", "concept": "beam"}],
            "channels": [{"from": 1.5, "to": 2.0, "weight": 1.0}]
        })";
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderLoadJson(pb, sv(patIntegralFloat), &err), OGMR_STATUS_OK);
        err = OgmrJsonError{};
        EXPECT_EQ(ogmrPatternBuilderLoadJson(pb, sv(patFracFloat), &err), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_SCHEMA_TYPE);
        ogmrPatternBuilderRelease(pb);
    }
    {
        const char* graphIntegralFloat = R"({
            "format": "ogmr-graph/1.0.0",
            "lexicon": "p1.refs",
            "instances": [{"pattern": "ext_src"}, {"pattern": "ext_dst"}],
            "channels": [{"fromInstance": 1.0, "fromNode": 1.0, "toInstance": 2.0, "toNode": 1.0, "weight": 1.0}]
        })";
        const char* graphFracInst = R"({
            "format": "ogmr-graph/1.0.0",
            "lexicon": "p1.refs",
            "instances": [{"pattern": "ext_src"}, {"pattern": "ext_dst"}],
            "channels": [{"fromInstance": 1.5, "fromNode": 1.0, "toInstance": 2.0, "toNode": 1.0, "weight": 1.0}]
        })";
        const char* graphFracNode = R"({
            "format": "ogmr-graph/1.0.0",
            "lexicon": "p1.refs",
            "instances": [{"pattern": "ext_src"}, {"pattern": "ext_dst"}],
            "channels": [{"fromInstance": 1.0, "fromNode": 1.0, "toInstance": 2.0, "toNode": 1.5, "weight": 1.0}]
        })";
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 2u, namedPats, sv(graphIntegralFloat), &err), OGMR_STATUS_OK);
        OgmrGraph gFloat = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gFloat), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetEntryCount(gFloat), 1u);
        ogmrGraphRelease(gFloat);

        for (const char* badDoc : {graphFracInst, graphFracNode}) {
            err = OgmrJsonError{};
            EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 2u, namedPats, sv(badDoc), &err),
                      OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(err.code, OGMR_JSON_ERROR_SCHEMA_TYPE);
        }
        ogmrGraphBuilderRelease(gb);
    }

    ogmrGraphRelease(gInline);
    ogmrGraphRelease(gExt);
    ogmrPatternRelease(extDst);
    ogmrPatternRelease(extSrc);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 15. OGMR v1.0.0 Split Bandwidth-Sliced Model & Cross-Context Token Tests  */
/* ========================================================================= */

TEST(CApiV1, InternalBandwidthZeroLowersToInfinityAcrossBuildersAndJson) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "cast", m, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 1. PatternBuilder: bandwidth == 0.0 -> +INFINITY; < 0.0, -Inf, NaN -> INVALID_ARGUMENT
    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);

    for (double badBw : {-0.001, -1.0, -kInf, std::numeric_limits<double>::quiet_NaN()}) {
        OgmrChannelDesc badCh{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, badBw};
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &badCh), OGMR_STATUS_INVALID_ARGUMENT);
    }
    OgmrChannelDesc zeroCh{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &zeroCh), OGMR_STATUS_OK);

    OgmrPattern pat = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
    OgmrChannelInfo ci{};
    ASSERT_EQ(ogmrPatternGetChannelAt(pat, 0u, &ci), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ci.bandwidth) && ci.bandwidth > 0.0);

    OgmrGraph directG = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &directG), OGMR_STATUS_OK);
    OgmrGraphEntryInfo ge{};
    ASSERT_EQ(ogmrGraphGetEntryAt(directG, 0u, &ge), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ge.topologyBandwidth) && ge.topologyBandwidth > 0.0);

    // DumpJson -> LoadJson round-trip preserves +INFINITY lowering
    std::string dumpedPat;
    ASSERT_EQ(ogmrPatternDumpJson(pat, collectStringSink, &dumpedPat), OGMR_STATUS_OK);
    OgmrJsonError jErr{};
    ASSERT_EQ(ogmrPatternBuilderLoadJson(pb, sv(dumpedPat), &jErr), OGMR_STATUS_OK);
    OgmrPattern patRt = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &patRt), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternGetChannelAt(patRt, 0u, &ci), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ci.bandwidth) && ci.bandwidth > 0.0);
    ogmrPatternRelease(patRt);

    // 2. GraphBuilder: inter-instance bandwidth == 0.0 -> +INFINITY; < 0.0, -Inf, NaN -> INVALID_ARGUMENT
    OgmrPattern patSrc = nullptr, patDst = nullptr;
    ASSERT_EQ(ogmrPatternBuilderClear(pb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &patSrc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderClear(pb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &patDst), OGMR_STATUS_OK);

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrInstanceId iSrc = 0, iDst = 0;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, patSrc, &iSrc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, patDst, &iDst), OGMR_STATUS_OK);
    for (double badBw : {-0.001, -5.0, -kInf, std::numeric_limits<double>::quiet_NaN()}) {
        OgmrGraphChannelDesc badGch{iSrc, 1u, OGMR_EXIT_KIND_NONE, iDst, 1u, 1.0, badBw};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badGch), OGMR_STATUS_INVALID_ARGUMENT);
    }
    OgmrGraphChannelDesc zeroGch{iSrc, 1u, OGMR_EXIT_KIND_NONE, iDst, 1u, 1.0, 0.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &zeroGch), OGMR_STATUS_OK);
    OgmrGraph compG = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &compG), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphGetEntryAt(compG, 0u, &ge), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ge.topologyBandwidth) && ge.topologyBandwidth > 0.0);

    // 3. JSON LoadJson: bandwidth == 0 -> +INFINITY; bandwidth < 0 -> VALUE_OUT_OF_RANGE
    const char* patZeroJson = R"({
        "format": "ogmr-pattern/1.0.0",
        "lexicon": "bw.test",
        "nodes": [{"measure": "mana"}, {"concept": "cast"}],
        "channels": [{"from": 1, "to": 2, "weight": 1.0, "bandwidth": 0}]
    })";
    const char* patNegJson = R"({
        "format": "ogmr-pattern/1.0.0",
        "lexicon": "bw.test",
        "nodes": [{"measure": "mana"}, {"concept": "cast"}],
        "channels": [{"from": 1, "to": 2, "weight": 1.0, "bandwidth": -0.5}]
    })";
    ASSERT_EQ(ogmrPatternBuilderLoadJson(pb, sv(patZeroJson), &jErr), OGMR_STATUS_OK);
    OgmrPattern patJsonZero = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &patJsonZero), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternGetChannelAt(patJsonZero, 0u, &ci), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ci.bandwidth) && ci.bandwidth > 0.0);
    ogmrPatternRelease(patJsonZero);

    jErr = OgmrJsonError{};
    EXPECT_EQ(ogmrPatternBuilderLoadJson(pb, sv(patNegJson), &jErr), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);

    const char* graphZeroJson = R"({
        "format": "ogmr-graph/1.0.0",
        "lexicon": "bw.test",
        "patterns": {
            "s": {"format": "ogmr-pattern/1.0.0", "lexicon": "bw.test", "nodes": [{"measure": "mana"}]},
            "d": {"format": "ogmr-pattern/1.0.0", "lexicon": "bw.test", "nodes": [{"concept": "cast"}]}
        },
        "instances": [{"pattern": "s"}, {"pattern": "d"}],
        "channels": [{"fromInstance": 1, "fromNode": 1, "toInstance": 2, "toNode": 1, "weight": 1.0, "bandwidth": 0}]
    })";
    const char* graphNegJson = R"({
        "format": "ogmr-graph/1.0.0",
        "lexicon": "bw.test",
        "patterns": {
            "s": {"format": "ogmr-pattern/1.0.0", "lexicon": "bw.test", "nodes": [{"measure": "mana"}]},
            "d": {"format": "ogmr-pattern/1.0.0", "lexicon": "bw.test", "nodes": [{"concept": "cast"}]}
        },
        "instances": [{"pattern": "s"}, {"pattern": "d"}],
        "channels": [{"fromInstance": 1, "fromNode": 1, "toInstance": 2, "toNode": 1, "weight": 1.0, "bandwidth": -2}]
    })";
    ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(graphZeroJson), &jErr), OGMR_STATUS_OK);
    OgmrGraph gJsonZero = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gJsonZero), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphGetEntryAt(gJsonZero, 0u, &ge), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ge.topologyBandwidth) && ge.topologyBandwidth > 0.0);
    ogmrGraphRelease(gJsonZero);

    jErr = OgmrJsonError{};
    EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(graphNegJson), &jErr), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);

    ogmrGraphRelease(compG);
    ogmrGraphBuilderRelease(gb);
    ogmrPatternRelease(patDst);
    ogmrPatternRelease(patSrc);
    ogmrGraphRelease(directG);
    ogmrPatternRelease(pat);
    ogmrPatternBuilderRelease(pb);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiV1, AdapterBuilderRequiredVsOptionalCallbacksAndClearReuse) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    // Omitting each of the 5 required callbacks individually must fail with VALIDATION_FAILED
    for (int omit = 0; omit < 5; ++omit) {
        OgmrAdapterBuilder ab = nullptr;
        ASSERT_EQ(ogmrAdapterBuilderCreate(ctx, &ab), OGMR_STATUS_OK);
        if (omit != 0) ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(ab, noopStepIn), OGMR_STATUS_OK);
        if (omit != 1) ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(ab, noopOpenOut), OGMR_STATUS_OK);
        if (omit != 2) ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(ab, noopStepPulse), OGMR_STATUS_OK);
        if (omit != 3) ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(ab, noopStepStream), OGMR_STATUS_OK);
        if (omit != 4) ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(ab, noopCloseOut), OGMR_STATUS_OK);
        OgmrAdapter out = reinterpret_cast<OgmrAdapter>(0x1234);
        EXPECT_EQ(ogmrAdapterBuilderBuild(ab, &out), OGMR_STATUS_VALIDATION_FAILED) << "omit=" << omit;
        EXPECT_EQ(out, nullptr) << "omit=" << omit;
        ogmrAdapterBuilderRelease(ab);
    }

    // Setting ONLY the 5 required callbacks (all 4 optional callbacks NULL) builds and runs cleanly!
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "act", m, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc ch{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct MinimalWorld {
        bool sawInfBudget = false;
        std::string seenInLocus;
        std::string seenOutLocus;
        double absorbed = 0.0;
        int outCloses = 0;
    } mw;

    OgmrAdapterBuilder ab = nullptr;
    ASSERT_EQ(ogmrAdapterBuilderCreate(ctx, &ab), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(ab, [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
        auto* w = static_cast<MinimalWorld*>(ud);
        w->sawInfBudget = std::isinf(info->budget) && info->budget > 0.0;
        if (info->inLocus.data) w->seenInLocus.assign(static_cast<const char*>(info->inLocus.data), info->inLocus.size);
        if (info->outLocus.data) w->seenOutLocus.assign(static_cast<const char*>(info->outLocus.data), info->outLocus.size);
        (void)ogmrInChannelContextSupply(ictx, 7.0);
        (void)ogmrInChannelContextClose(ictx);
    }), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(ab, noopOpenOut), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(ab, noopStepPulse), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(ab, [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            static_cast<MinimalWorld*>(ud)->absorbed += info->budget;
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        }
    }), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(ab, [](void* ud, const OgmrOutChannelCloseInfo*) {
        ++static_cast<MinimalWorld*>(ud)->outCloses;
    }), OGMR_STATUS_OK);

    OgmrAdapter adpMin = nullptr;
    ASSERT_EQ(ogmrAdapterBuilderBuild(ab, &adpMin), OGMR_STATUS_OK);

    // Clear resets all callbacks; builder is reusable after re-populating
    ASSERT_EQ(ogmrAdapterBuilderClear(ab), OGMR_STATUS_OK);
    OgmrAdapter badOut = reinterpret_cast<OgmrAdapter>(0x1);
    EXPECT_EQ(ogmrAdapterBuilderBuild(ab, &badOut), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(badOut, nullptr);

    ASSERT_EQ(ogmrAdapterBuilderSetInChannelOpen(ab, noopOpenIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelOpen(ab, nullptr), OGMR_STATUS_OK); // clearing optional back to NULL is OK
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(ab, noopStepIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(ab, noopOpenOut), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(ab, noopStepPulse), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(ab, noopStepStream), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(ab, noopCloseOut), OGMR_STATUS_OK);
    OgmrAdapter adpReuse = nullptr;
    ASSERT_EQ(ogmrAdapterBuilderBuild(ab, &adpReuse), OGMR_STATUS_OK);
    ogmrAdapterBuilderRelease(ab);

    const char initLoc[] = "origin";
    OgmrExecutionDesc edesc{{initLoc, 6u}, 0u, OGMR_STEP_MODE_FIXED};
    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adpMin, &edesc, &exec), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &mw), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_TRUE(mw.sawInfBudget);
    EXPECT_EQ(mw.seenInLocus, "origin");
    EXPECT_EQ(mw.seenOutLocus, "origin");
    EXPECT_NEAR(mw.absorbed, 7.0, 1e-12);
    EXPECT_EQ(mw.outCloses, 1);

    ogmrExecutionRelease(exec);
    ogmrAdapterRelease(adpReuse);
    ogmrAdapterRelease(adpMin);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiV1, OpenContextBandwidthSealedHoldClampingAndCloseOnOpen) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId cA = 0, cB = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "A", m, &cA), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "B", m, &cB), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Helper graph builders:
    // G_cont: IN -> A ->(REST) B
    // G_pulse: IN -> LIF(10) -> A ->(REST) B
    auto buildGraph = [&](bool withLif) -> OgmrGraph {
        OgmrPatternBuilder pb = nullptr;
        EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nLif = 0, nA = 0, nB = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, 10.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cA, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dB{0u, cB, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        if (withLif) EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
        if (withLif) {
            OgmrChannelDesc e1{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e2{nLif, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        } else {
            OgmrChannelDesc e1{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        }
        OgmrChannelDesc eRest{nA, nB, OGMR_EXIT_KIND_REST, 1.0, kInf};
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &eRest), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        return g;
    };

    OgmrGraph gCont = buildGraph(false);
    OgmrGraph gPulse = buildGraph(true);
    ASSERT_NE(gCont, nullptr);
    ASSERT_NE(gPulse, nullptr);

    // 1. IN at dTau == 0.0: budget == 0.0 even when B_eff == +INF -> positive supply clamps with SUPPLIED_CLAMPED
    {
        struct ZeroDtWorld {
            double seenBudgetDt0 = -1.0;
            double seenBudgetDt1 = -1.0;
            double absorbed = 0.0;
            std::vector<OgmrDiagnosticCode> diags;
        } zw;
        OgmrAdapter adp = nullptr;
        AdapterHooks h{};
        h.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
            auto* w = static_cast<ZeroDtWorld*>(ud);
            if (info->dTau == 0.0) {
                w->seenBudgetDt0 = info->budget;
                EXPECT_EQ(ogmrInChannelContextSupply(ictx, 5.0), OGMR_STATUS_OK);
            } else {
                w->seenBudgetDt1 = info->budget;
                EXPECT_EQ(ogmrInChannelContextSupply(ictx, 5.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
            }
        };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                static_cast<ZeroDtWorld*>(ud)->absorbed += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        h.diagnostic = [](void* ud, const OgmrDiagnostic* d) {
            static_cast<ZeroDtWorld*>(ud)->diags.push_back(d->code);
        };
        ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gCont, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 0.0, &zw), OGMR_STATUS_OK);
        EXPECT_DOUBLE_EQ(zw.seenBudgetDt0, 0.0);
        ASSERT_EQ(zw.diags.size(), 1u);
        EXPECT_EQ(zw.diags[0], OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED);
        EXPECT_DOUBLE_EQ(zw.absorbed, 0.0);

        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &zw), OGMR_STATUS_OK);
        EXPECT_TRUE(std::isinf(zw.seenBudgetDt1) && zw.seenBudgetDt1 > 0.0);
        EXPECT_NEAR(zw.absorbed, 5.0, 1e-12);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
    }

    // 2. openIn bandwidth: explicit 0.0 (sealed hold, no diag) vs negative / -INF / NaN (BANDWIDTH_CLAMPED)
    {
        const double bwCases[4] = {0.0, -3.5, -kInf, std::numeric_limits<double>::quiet_NaN()};
        for (int i = 0; i < 4; ++i) {
            struct BwInWorld {
                double bwToSet = 0.0;
                double seenBudget = -1.0;
                std::vector<OgmrDiagnosticCode> diags;
            } bw{bwCases[i]};
            OgmrAdapter adp = nullptr;
            AdapterHooks h{};
            h.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext octx) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, static_cast<BwInWorld*>(ud)->bwToSet), OGMR_STATUS_OK);
            };
            h.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
                static_cast<BwInWorld*>(ud)->seenBudget = info->budget;
                EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
            };
            h.diagnostic = [](void* ud, const OgmrDiagnostic* d) {
                static_cast<BwInWorld*>(ud)->diags.push_back(d->code);
            };
            ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(gCont, adp, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &bw), OGMR_STATUS_OK);
            EXPECT_DOUBLE_EQ(bw.seenBudget, 0.0) << "case=" << i;
            if (i == 0) {
                EXPECT_TRUE(bw.diags.empty()) << "Explicit 0.0 must not emit BANDWIDTH_CLAMPED";
            } else {
                ASSERT_EQ(bw.diags.size(), 1u) << "case=" << i;
                EXPECT_EQ(bw.diags[0], OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED) << "case=" << i;
            }
            ogmrExecutionRelease(exec);
            ogmrAdapterRelease(adp);
        }
    }

    // 3. openIn SetOutLocus + Close: skips stepIn, delivers closeIn(BY_WORLD) with updated outLocus & intact inLocus
    {
        struct CloseOpenInWorld {
            int inSteps = 0;
            int inCloses = 0;
            OgmrCloseReason reason = OGMR_CLOSE_REASON_DEPLETED;
            std::string closeInLoc;
            std::string closeOutLoc;
        } cw;
        OgmrAdapter adp = nullptr;
        AdapterHooks h{};
        h.inChannelOpen = [](void*, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext octx) {
            const char outLoc[] = "closed_early";
            EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{outLoc, 12u}), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrChannelOpenContextClose(octx), OGMR_STATUS_OK);
        };
        h.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext) {
            ++static_cast<CloseOpenInWorld*>(ud)->inSteps;
        };
        h.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
            auto* w = static_cast<CloseOpenInWorld*>(ud);
            ++w->inCloses;
            w->reason = info->reason;
            if (info->inLocus.data) w->closeInLoc.assign(static_cast<const char*>(info->inLocus.data), info->inLocus.size);
            if (info->outLocus.data) w->closeOutLoc.assign(static_cast<const char*>(info->outLocus.data), info->outLocus.size);
        };
        ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        const char initLoc[] = "init_in";
        OgmrExecutionDesc edesc{{initLoc, 7u}, 0u, OGMR_STEP_MODE_FIXED};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gCont, adp, &edesc, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &cw), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(cw.inSteps, 0);
        EXPECT_EQ(cw.inCloses, 1);
        EXPECT_EQ(cw.reason, OGMR_CLOSE_REASON_BY_WORLD);
        EXPECT_EQ(cw.closeInLoc, "init_in");
        EXPECT_EQ(cw.closeOutLoc, "closed_early");
        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
    }

    // 4. openOut bandwidth: explicit 0.0 sealed hold vs negative/-Inf/NaN clamping (BANDWIDTH_CLAMPED)
    {
        const double bwCases[4] = {0.0, -2.0, -kInf, std::numeric_limits<double>::quiet_NaN()};
        for (int i = 0; i < 4; ++i) {
            struct BwOutWorld {
                OgmrConceptId cA = 0, cB = 0;
                double bwToSet = 0.0;
                double aBudgetTick1 = -1.0;
                double bAbsorbed = 0.0;
                OgmrFlowKind bFlowKind = OGMR_FLOW_KIND_CONTINUOUS;
                std::vector<OgmrDiagnosticCode> diags;
            } bw{cA, cB, bwCases[i]};
            OgmrAdapter adp = nullptr;
            AdapterHooks h{};
            h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 10.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            h.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
                auto* w = static_cast<BwOutWorld*>(ud);
                if (info->conceptId == w->cA) {
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, w->bwToSet), OGMR_STATUS_OK);
                } else if (info->conceptId == w->cB) {
                    w->bFlowKind = info->flowKind;
                }
            };
            h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                auto* w = static_cast<BwOutWorld*>(ud);
                if (info->conceptId == w->cB) {
                    w->bAbsorbed += info->budget;
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                }
            };
            h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                auto* w = static_cast<BwOutWorld*>(ud);
                if (info->conceptId == w->cA) {
                    if (w->aBudgetTick1 < 0.0) {
                        w->aBudgetTick1 = info->budget;
                    } else {
                        EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                    }
                } else if (info->conceptId == w->cB) {
                    w->bAbsorbed += info->budget;
                    (void)ogmrOutChannelContextConsume(octx, info->budget);
                }
            };
            h.diagnostic = [](void* ud, const OgmrDiagnostic* d) {
                static_cast<BwOutWorld*>(ud)->diags.push_back(d->code);
            };
            ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(gCont, adp, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &bw), OGMR_STATUS_OK);
            EXPECT_DOUBLE_EQ(bw.aBudgetTick1, 0.0) << "case=" << i;
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE) << "case=" << i;
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &bw), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED) << "case=" << i;
            EXPECT_NEAR(bw.bAbsorbed, 10.0, 1e-12) << "case=" << i;
            EXPECT_EQ(bw.bFlowKind, OGMR_FLOW_KIND_PULSE) << "case=" << i;
            if (i == 0) {
                EXPECT_TRUE(bw.diags.empty());
            } else {
                ASSERT_EQ(bw.diags.size(), 1u) << "case=" << i;
                EXPECT_EQ(bw.diags[0], OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED) << "case=" << i;
            }
            ogmrExecutionRelease(exec);
            ogmrAdapterRelease(adp);
        }
    }

    // 5. openOut Close skips step, closes A with BY_WORLD, routes directly to REST (B) PRESERVING flowKind!
    for (int regime = 0; regime < 2; ++regime) {
        const bool isPulse = (regime == 1);
        struct CloseOpenOutWorld {
            OgmrConceptId cA = 0, cB = 0;
            int aSteps = 0;
            int aCloses = 0;
            OgmrCloseReason aCloseReason = OGMR_CLOSE_REASON_DEPLETED;
            std::string aCloseOutLoc;
            OgmrFlowKind bFlowKind = OGMR_FLOW_KIND_CONTINUOUS;
            int bPulseSteps = 0;
            int bStreamSteps = 0;
            double bAbsorbed = 0.0;
            std::string bInLoc;
        } cw{cA, cB};

        OgmrAdapter adp = nullptr;
        AdapterHooks h{};
        h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 10.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        h.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
            auto* w = static_cast<CloseOpenOutWorld*>(ud);
            if (info->conceptId == w->cA) {
                const char loc[] = "rejected_A";
                EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{loc, 10u}), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrChannelOpenContextClose(octx), OGMR_STATUS_OK);
            } else if (info->conceptId == w->cB) {
                w->bFlowKind = info->flowKind;
                if (info->inLocus.data) w->bInLoc.assign(static_cast<const char*>(info->inLocus.data), info->inLocus.size);
            }
        };
        h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto* w = static_cast<CloseOpenOutWorld*>(ud);
            if (info->conceptId == w->cA) ++w->aSteps;
            else if (info->conceptId == w->cB) {
                ++w->bPulseSteps;
                w->bAbsorbed += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto* w = static_cast<CloseOpenOutWorld*>(ud);
            if (info->conceptId == w->cA) ++w->aSteps;
            else if (info->conceptId == w->cB) {
                ++w->bStreamSteps;
                w->bAbsorbed += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        h.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
            auto* w = static_cast<CloseOpenOutWorld*>(ud);
            if (info->conceptId == w->cA) {
                ++w->aCloses;
                w->aCloseReason = info->reason;
                if (info->outLocus.data) w->aCloseOutLoc.assign(static_cast<const char*>(info->outLocus.data), info->outLocus.size);
            }
        };
        ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(isPulse ? gPulse : gCont, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &cw), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(cw.aSteps, 0);
        EXPECT_EQ(cw.aCloses, 1);
        EXPECT_EQ(cw.aCloseReason, OGMR_CLOSE_REASON_BY_WORLD);
        EXPECT_EQ(cw.aCloseOutLoc, "rejected_A");
        EXPECT_EQ(cw.bInLoc, "rejected_A");
        EXPECT_NEAR(cw.bAbsorbed, 10.0, 1e-12);
        EXPECT_EQ(cw.bFlowKind, isPulse ? OGMR_FLOW_KIND_PULSE : OGMR_FLOW_KIND_CONTINUOUS);
        EXPECT_EQ(cw.bPulseSteps, isPulse ? 1 : 0);
        EXPECT_EQ(cw.bStreamSteps, isPulse ? 0 : 1);
        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
    }

    ogmrGraphRelease(gPulse);
    ogmrGraphRelease(gCont);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiV1, OutContextPulseCloseNoOpVsStreamCloseUnsealAndOutNoneCancel) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId cA = 0, cB = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "A", m, &cA), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "B", m, &cB), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 1. IN -> LIF(10) -> A ->(REST) B
    OgmrGraph gPulse = nullptr;
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nLif = 0, nA = 0, nB = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, 10.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cA, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dB{0u, cB, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
        OgmrChannelDesc e1{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{nLif, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{nA, nB, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &gPulse), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
    }

    // 1a. Pulse with B_eff = +INF: ogmrOutChannelContextClose in stepPulse is a pure no-op returning OK; closeOut is DEPLETED!
    {
        struct PulseCloseSt {
            OgmrConceptId cA = 0;
            int pulseSteps = 0;
            int streamSteps = 0;
            OgmrCloseReason aReason = OGMR_CLOSE_REASON_CANCELLED;
        } ps{cA};
        OgmrAdapter adp = nullptr;
        AdapterHooks h{};
        h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 10.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto* s = static_cast<PulseCloseSt*>(ud);
            if (info->conceptId == s->cA) {
                ++s->pulseSteps;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK); // pure no-op!
            }
        };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext) {
            if (info->conceptId == static_cast<PulseCloseSt*>(ud)->cA) ++static_cast<PulseCloseSt*>(ud)->streamSteps;
        };
        h.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
            auto* s = static_cast<PulseCloseSt*>(ud);
            if (info->conceptId == s->cA) s->aReason = info->reason;
        };
        ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gPulse, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &ps), OGMR_STATUS_OK);
        EXPECT_EQ(ps.pulseSteps, 1);
        EXPECT_EQ(ps.streamSteps, 0);
        EXPECT_EQ(ps.aReason, OGMR_CLOSE_REASON_DEPLETED);
        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
    }

    // 1b. Pulse with finite B_eff = 4.0: runs stepStream, ogmrOutChannelContextClose closes BY_WORLD & unseals 6.0 as PULSE to B!
    {
        struct StreamUnsealSt {
            OgmrConceptId cA = 0, cB = 0;
            OgmrFlowKind aFlowKind = OGMR_FLOW_KIND_CONTINUOUS;
            OgmrFlowKind bFlowKind = OGMR_FLOW_KIND_CONTINUOUS;
            OgmrCloseReason aReason = OGMR_CLOSE_REASON_DEPLETED;
            OgmrCloseReason bReason = OGMR_CLOSE_REASON_CANCELLED;
            double aAbsorbed = 0.0;
            double bAbsorbed = 0.0;
        } su{cA, cB};
        OgmrAdapter adp = nullptr;
        AdapterHooks h{};
        h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 10.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        h.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
            auto* s = static_cast<StreamUnsealSt*>(ud);
            if (info->conceptId == s->cA) {
                s->aFlowKind = info->flowKind;
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 4.0), OGMR_STATUS_OK);
            } else if (info->conceptId == s->cB) {
                s->bFlowKind = info->flowKind;
            }
        };
        h.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto* s = static_cast<StreamUnsealSt*>(ud);
            if (info->conceptId == s->cB) {
                s->bAbsorbed += info->budget;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            }
        };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto* s = static_cast<StreamUnsealSt*>(ud);
            if (info->conceptId == s->cA) {
                EXPECT_NEAR(info->budget, 4.0, 1e-12);
                s->aAbsorbed += info->budget;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
            }
        };
        h.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
            auto* s = static_cast<StreamUnsealSt*>(ud);
            if (info->conceptId == s->cA) s->aReason = info->reason;
            if (info->conceptId == s->cB) s->bReason = info->reason;
        };
        ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gPulse, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &su), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(su.aFlowKind, OGMR_FLOW_KIND_PULSE);
        EXPECT_EQ(su.bFlowKind, OGMR_FLOW_KIND_PULSE);
        EXPECT_EQ(su.aReason, OGMR_CLOSE_REASON_BY_WORLD);
        EXPECT_EQ(su.bReason, OGMR_CLOSE_REASON_DEPLETED);
        EXPECT_NEAR(su.aAbsorbed, 4.0, 1e-12);
        EXPECT_NEAR(su.bAbsorbed, 6.0, 1e-12);
        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
    }

    // 2. Cancel delivers closeIn/closeOut(CANCELLED) ONLY for open IN and OUT(concept), NEVER for OUT(NONE)!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nA = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cA, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
        // Weight 0.5 routes 50% to A and 50% to continuous OUT(NONE)
        OgmrChannelDesc e1{nIn, nA, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph gCancel = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &gCancel), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct CancelSt {
            int outNoneOpens = 0;
            int outNoneStreamSteps = 0;
            int outNoneCloses = 0;
            int inCancelled = 0;
            int outACancelled = 0;
            OgmrConceptId cA = 0;
        } cs{0, 0, 0, 0, 0, cA};

        OgmrAdapter adp = nullptr;
        AdapterHooks h{};
        h.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 10.0); // keep IN open
        };
        h.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
            if (info->reason == OGMR_CLOSE_REASON_CANCELLED) ++static_cast<CancelSt*>(ud)->inCancelled;
        };
        h.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
            auto* s = static_cast<CancelSt*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++s->outNoneOpens;
                return;
            }
            if (info->conceptId == s->cA) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 2.0), OGMR_STATUS_OK); // holds 3.0 after tick 1
            }
        };
        h.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto* s = static_cast<CancelSt*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                ++s->outNoneStreamSteps;
                return;
            }
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        };
        h.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
            auto* s = static_cast<CancelSt*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) ++s->outNoneCloses;
            else if (info->conceptId == s->cA && info->reason == OGMR_CLOSE_REASON_CANCELLED) ++s->outACancelled;
        };
        ASSERT_EQ(buildAdapter(ctx, h, &adp), OGMR_STATUS_OK);

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gCancel, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &cs), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
        EXPECT_GE(cs.outNoneStreamSteps, 1);

        ASSERT_EQ(ogmrExecutionCancel(exec, &cs), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);
        EXPECT_EQ(cs.inCancelled, 1);
        EXPECT_EQ(cs.outACancelled, 1);
        EXPECT_EQ(cs.outNoneOpens, 0);
        EXPECT_EQ(cs.outNoneCloses, 0);

        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adp);
        ogmrGraphRelease(gCancel);
    }

    ogmrGraphRelease(gPulse);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiTcb, CrossContextScopedTokenIsolation) {
    // Verify ApiContract.lean api_cross_context_token_isolation:
    // Calling any of the 11 scoped functions with a STILL-LIVE token owned by ctx1 while inside
    // a nested callback belonging to a distinct ctx2 MUST return OGMR_STATUS_INVALID_ARGUMENT,
    // leaving ctx1's token valid and usable when control returns to ctx1!
    OgmrContext ctx1 = nullptr, ctx2 = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx2), OGMR_STATUS_OK);

    auto makeTwoInGraph = [](OgmrContext c, OgmrLexicon& outLex, OgmrGraph& outGraph) {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(c, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId cid = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "act", m, &cid), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &outLex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(outLex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, 10.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{0u, cid, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &outGraph), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
    };

    OgmrLexicon lex1 = nullptr, lex2 = nullptr;
    OgmrGraph g1 = nullptr, g2 = nullptr;
    ASSERT_NO_FATAL_FAILURE(makeTwoInGraph(ctx1, lex1, g1));
    ASSERT_NO_FATAL_FAILURE(makeTwoInGraph(ctx2, lex2, g2));

    struct CrossWorld {
        OgmrGraph g2 = nullptr;
        OgmrAdapter adp2 = nullptr;
        OgmrChannelOpenContext liveOpen1 = nullptr;
        OgmrInChannelContext liveIn1 = nullptr;
        OgmrOutChannelContext liveOut1 = nullptr;
        OgmrLocusSink liveSink1 = nullptr;
        bool probedOpen = false;
        bool probedIn = false;
        bool probedOut = false;
        bool probedSink = false;
        double absorbed1 = 0.0;

        void runProbeInCtx2() {
            OgmrExecution exec2 = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g2, adp2, nullptr, &exec2), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec2, 1.0, this), OGMR_STATUS_OK);
            ogmrExecutionRelease(exec2);
        }
    } cw;
    cw.g2 = g2;

    // Adapter in ctx2 probes whichever ctx1 token is currently live on the outer call stack!
    {
        AdapterHooks h2{};
        h2.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext) {
            auto* w = static_cast<CrossWorld*>(ud);
            const uint8_t b = 0xAAu;
            OgmrBytesView bv{&b, 1u};
            if (w->liveOpen1) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(w->liveOpen1, 3.0), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(w->liveOpen1, bv), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrChannelOpenContextClose(w->liveOpen1), OGMR_STATUS_INVALID_ARGUMENT);
                w->probedOpen = true;
            }
            if (w->liveIn1) {
                EXPECT_EQ(ogmrInChannelContextSupply(w->liveIn1, 99.0), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrInChannelContextSetOutLocus(w->liveIn1, bv), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrInChannelContextClose(w->liveIn1), OGMR_STATUS_INVALID_ARGUMENT);
                w->probedIn = true;
            }
            if (w->liveOut1) {
                EXPECT_EQ(ogmrOutChannelContextConsume(w->liveOut1, 1.0), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrOutChannelContextAddMatch(w->liveOut1, bv, 0.5), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(w->liveOut1, bv), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrOutChannelContextClose(w->liveOut1), OGMR_STATUS_INVALID_ARGUMENT);
                w->probedOut = true;
            }
            if (w->liveSink1) {
                EXPECT_EQ(ogmrLocusSinkWrite(w->liveSink1, bv), OGMR_STATUS_INVALID_ARGUMENT);
                w->probedSink = true;
            }
        };
        h2.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextClose(ictx);
        };
        ASSERT_EQ(buildAdapter(ctx2, h2, &cw.adp2), OGMR_STATUS_OK);
    }

    // Adapter in ctx1 nests ctx2 execution inside openIn, stepIn, stepStream, and mergeLoci!
    OgmrAdapter adp1 = nullptr;
    {
        AdapterHooks h1{};
        h1.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext octx) {
            auto* w = static_cast<CrossWorld*>(ud);
            if (!w->probedOpen) {
                w->liveOpen1 = octx;
                w->runProbeInCtx2();
                w->liveOpen1 = nullptr;
            }
            // ctx1 token MUST remain intact and usable after ctx2 returns!
            const char loc[] = "c1_open";
            EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{loc, 7u}), OGMR_STATUS_OK);
        };
        h1.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto* w = static_cast<CrossWorld*>(ud);
            if (!w->probedIn) {
                w->liveIn1 = ictx;
                w->runProbeInCtx2();
                w->liveIn1 = nullptr;
            }
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, 5.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        };
        h1.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto* w = static_cast<CrossWorld*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) return;
            if (!w->probedOut) {
                w->liveOut1 = octx;
                w->runProbeInCtx2();
                w->liveOut1 = nullptr;
            }
            w->absorbed1 += info->budget;
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        };
        h1.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto* w = static_cast<CrossWorld*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) return;
            if (!w->probedOut) {
                w->liveOut1 = octx;
                w->runProbeInCtx2();
                w->liveOut1 = nullptr;
            }
            w->absorbed1 += info->budget;
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        };
        h1.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
            auto* w = static_cast<CrossWorld*>(ud);
            if (!w->probedSink) {
                w->liveSink1 = sink;
                w->runProbeInCtx2();
                w->liveSink1 = nullptr;
            }
            EXPECT_EQ(ogmrLocusSinkWrite(sink, entries[0].locus), OGMR_STATUS_OK);
            return OGMR_TRUE;
        };
        ASSERT_EQ(buildAdapter(ctx1, h1, &adp1), OGMR_STATUS_OK);
    }

    OgmrExecution exec1 = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g1, adp1, nullptr, &exec1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionStep(exec1, 1.0, &cw), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrExecutionGetState(exec1), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_TRUE(cw.probedOpen);
    EXPECT_TRUE(cw.probedIn);
    EXPECT_TRUE(cw.probedOut);
    EXPECT_TRUE(cw.probedSink);
    EXPECT_NEAR(cw.absorbed1, 10.0, 1e-12);

    ogmrExecutionRelease(exec1);
    ogmrAdapterRelease(adp1);
    ogmrAdapterRelease(cw.adp2);
    ogmrGraphRelease(g2);
    ogmrGraphRelease(g1);
    ogmrLexiconRelease(lex2);
    ogmrLexiconRelease(lex1);
    ogmrContextRelease(ctx2);
    ogmrContextRelease(ctx1);
}

TEST(CApiTcb, CrossContextJsonSinkIsolationAndExpiredTokenPrecedence) {
    // Part A: Cross-Context JSON string-sink isolation (LexiconDumpJson & PatternDumpJson)
    {
        TrackingAllocator taA, taB;
        OgmrAllocator vtA = taA.vtable(), vtB = taB.vtable();
        OgmrContextDesc cdA{&vtA, 128u, 0.0}, cdB{&vtB, 128u, 0.0};
        OgmrContext ctxA = nullptr, ctxB = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdA, &ctxA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrContextCreate(&cdB, &ctxB), OGMR_STATUS_OK);

        auto buildSimple = [](OgmrContext ctx, OgmrLexicon* outLex, OgmrPattern* outPat, OgmrGraph* outGraph) {
            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m = 0;
            OgmrConceptId c = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
            OgmrConceptDesc cdesc{sv("c"), 1u, 0u, &m, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &c), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, outLex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(*outLex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, nOut = 0;
            OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc ch{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
            if (outPat)  ASSERT_EQ(ogmrPatternBuilderBuild(pb, outPat), OGMR_STATUS_OK);
            if (outGraph) ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, outGraph), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);
        };

        OgmrLexicon lexA = nullptr, lexB = nullptr;
        OgmrPattern patB = nullptr;
        OgmrGraph gA = nullptr;
        buildSimple(ctxA, &lexA, nullptr, &gA);
        buildSimple(ctxB, &lexB, &patB, nullptr);

        struct SinkProbe {
            OgmrLexicon lexB = nullptr;
            OgmrPattern patB = nullptr;
            OgmrInChannelContext liveTokenA = nullptr;
            uint32_t lexSinkCalls = 0u;
            uint32_t patSinkCalls = 0u;
            double outBudget = 0.0;
            std::string outSeenInLocus;
            uint32_t diagCount = 0u;
        } probe{lexB, patB};

        AdapterHooks hA{};
        hA.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto* p = static_cast<SinkProbe*>(ud);
            p->liveTokenA = ictx;
            auto lexSink = [](void* sud, OgmrStringView) {
                auto* sp = static_cast<SinkProbe*>(sud);
                ++sp->lexSinkCalls;
                const char bad[] = "tampered";
                EXPECT_EQ(ogmrInChannelContextSupply(sp->liveTokenA, 2.0), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrInChannelContextSetOutLocus(sp->liveTokenA, OgmrBytesView{bad, sizeof(bad) - 1u}),
                          OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrInChannelContextClose(sp->liveTokenA), OGMR_STATUS_INVALID_ARGUMENT);
            };
            auto patSink = [](void* sud, OgmrStringView) {
                auto* sp = static_cast<SinkProbe*>(sud);
                ++sp->patSinkCalls;
                const char bad[] = "tampered2";
                EXPECT_EQ(ogmrInChannelContextSupply(sp->liveTokenA, 3.0), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrInChannelContextSetOutLocus(sp->liveTokenA, OgmrBytesView{bad, sizeof(bad) - 1u}),
                          OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrInChannelContextClose(sp->liveTokenA), OGMR_STATUS_INVALID_ARGUMENT);
            };
            EXPECT_EQ(ogmrLexiconDumpJson(p->lexB, lexSink, p), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternDumpJson(p->patB, patSink, p), OGMR_STATUS_OK);
            p->liveTokenA = nullptr;

            // Outer tokenA must remain completely valid and unmutated.
            const char good[] = "goodA";
            EXPECT_EQ(ogmrInChannelContextSetOutLocus(ictx, OgmrBytesView{good, sizeof(good) - 1u}), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, 10.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        };
        hA.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto* p = static_cast<SinkProbe*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) return;
            p->outBudget += info->budget;
            if (info->inLocus.data && info->inLocus.size > 0u) {
                p->outSeenInLocus.assign(static_cast<const char*>(info->inLocus.data), info->inLocus.size);
            }
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        };
        hA.diagnostic = [](void* ud, const OgmrDiagnostic*) {
            ++static_cast<SinkProbe*>(ud)->diagCount;
        };

        OgmrAdapter adpA = nullptr;
        ASSERT_EQ(buildAdapter(ctxA, hA, &adpA), OGMR_STATUS_OK);
        OgmrExecution execA = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gA, adpA, nullptr, &execA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(execA, 1.0, &probe), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(execA), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_GT(probe.lexSinkCalls, 0u);
        EXPECT_GT(probe.patSinkCalls, 0u);
        EXPECT_DOUBLE_EQ(probe.outBudget, 10.0);
        EXPECT_EQ(probe.outSeenInLocus, "goodA");
        EXPECT_EQ(probe.diagCount, 0u);

        ogmrExecutionRelease(execA);
        ogmrAdapterRelease(adpA);
        ogmrGraphRelease(gA);
        ogmrPatternRelease(patB);
        ogmrLexiconRelease(lexB);
        ogmrLexiconRelease(lexA);
        ogmrContextRelease(ctxB);
        ogmrContextRelease(ctxA);
        EXPECT_TRUE(taA.clean());
        EXPECT_TRUE(taB.clean());
    }

    // Part B: Expired foreign token precedence (INVALID_STATE) vs live foreign token (INVALID_ARGUMENT).
    {
        TrackingAllocator taA, taB;
        OgmrAllocator vtA = taA.vtable(), vtB = taB.vtable();
        OgmrContextDesc cdA{&vtA, 128u, 0.0}, cdB{&vtB, 128u, 0.0};
        OgmrContext ctxA = nullptr, ctxB = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdA, &ctxA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrContextCreate(&cdB, &ctxB), OGMR_STATUS_OK);

        auto buildMergeGraph = [](OgmrContext ctx, OgmrLexicon* outLex, OgmrGraph* outGraph) {
            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m = 0;
            OgmrConceptId c = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
            OgmrConceptDesc cdesc{sv("c"), 1u, 0u, &m, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &c), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, outLex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(*outLex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
            OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dLif{m, OGMR_CONCEPT_ID_NONE, 10.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn2), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
            OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
            OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, outGraph), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);
        };

        OgmrLexicon lexA = nullptr, lexB = nullptr;
        OgmrGraph gA = nullptr, gB = nullptr;
        buildMergeGraph(ctxA, &lexA, &gA);
        buildMergeGraph(ctxB, &lexB, &gB);

        struct StaleTokens {
            OgmrChannelOpenContext expiredOpen = nullptr;
            OgmrInChannelContext   expiredIn   = nullptr;
            OgmrOutChannelContext  expiredOut  = nullptr;
            OgmrLocusSink   expiredSink = nullptr;
            OgmrInChannelContext   liveForeignIn = nullptr;
            int inIdx = 0;
            bool checkedExpiredInB = false;
            bool checkedLiveForeignInB = false;
            OgmrGraph gB = nullptr;
            OgmrAdapter adpB = nullptr;
        } st{};
        st.gB = gB;

        AdapterHooks hA{};
        hA.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext octx) {
            auto* s = static_cast<StaleTokens*>(ud);
            if (!s->expiredOpen) s->expiredOpen = octx;
        };
        hA.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto* s = static_cast<StaleTokens*>(ud);
            if (!s->expiredIn) s->expiredIn = ictx;
            const char loc0[] = "a0", loc1[] = "a1";
            const int idx = s->inIdx++;
            EXPECT_EQ(ogmrInChannelContextSetOutLocus(ictx, OgmrBytesView{idx == 0 ? loc0 : loc1, 2u}), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, 5.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        };
        hA.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto* s = static_cast<StaleTokens*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) return;
            if (!s->expiredOut) s->expiredOut = octx;
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        };
        hA.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
            auto* s = static_cast<StaleTokens*>(ud);
            if (!s->expiredSink) s->expiredSink = sink;
            EXPECT_EQ(ogmrLocusSinkWrite(sink, entries[0].locus), OGMR_STATUS_OK);
            return OGMR_TRUE;
        };

        OgmrAdapter adpA = nullptr;
        ASSERT_EQ(buildAdapter(ctxA, hA, &adpA), OGMR_STATUS_OK);
        OgmrExecution execA = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gA, adpA, nullptr, &execA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(execA, 1.0, &st), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(execA), OGMR_EXECUTION_STATE_FINISHED);
        ASSERT_NE(st.expiredOpen, nullptr);
        ASSERT_NE(st.expiredIn, nullptr);
        ASSERT_NE(st.expiredOut, nullptr);
        ASSERT_NE(st.expiredSink, nullptr);

        // Now run Context B and verify every EXPIRED Context A token returns INVALID_STATE
        // while a LIVE foreign Context A token returns INVALID_ARGUMENT.
        AdapterHooks hB{};
        hB.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto* s = static_cast<StaleTokens*>(ud);
            const char tag[] = "x";
            OgmrBytesView bv{tag, 1u};
            if (!s->liveForeignIn && !s->checkedExpiredInB) {
                s->checkedExpiredInB = true;
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(s->expiredOpen, 1.0), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(s->expiredOpen, bv), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrChannelOpenContextClose(s->expiredOpen), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrInChannelContextSupply(s->expiredIn, 1.0), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrInChannelContextSetOutLocus(s->expiredIn, bv), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrInChannelContextClose(s->expiredIn), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrOutChannelContextConsume(s->expiredOut, 1.0), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrOutChannelContextAddMatch(s->expiredOut, bv, 0.5), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(s->expiredOut, bv), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrOutChannelContextClose(s->expiredOut), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrLocusSinkWrite(s->expiredSink, bv), OGMR_STATUS_INVALID_STATE);
            }
            if (s->liveForeignIn && !s->checkedLiveForeignInB) {
                s->checkedLiveForeignInB = true;
                EXPECT_EQ(ogmrInChannelContextSupply(s->liveForeignIn, 1.0), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrInChannelContextSupply(s->expiredIn, 1.0), OGMR_STATUS_INVALID_STATE);
            }
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, 5.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        };
        hB.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            }
        };
        ASSERT_EQ(buildAdapter(ctxB, hB, &st.adpB), OGMR_STATUS_OK);

        OgmrExecution execB1 = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gB, st.adpB, nullptr, &execB1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(execB1, 1.0, &st), OGMR_STATUS_OK);
        EXPECT_TRUE(st.checkedExpiredInB);
        ogmrExecutionRelease(execB1);

        // Nested live Context A -> Context B probe comparing live vs expired precedence side by side.
        AdapterHooks hA2{};
        hA2.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto* s = static_cast<StaleTokens*>(ud);
            if (!s->checkedLiveForeignInB) {
                s->liveForeignIn = ictx;
                OgmrExecution execB2 = nullptr;
                EXPECT_EQ(ogmrExecutionCreate(s->gB, s->adpB, nullptr, &execB2), OGMR_STATUS_OK);
                if (execB2) {
                    EXPECT_EQ(ogmrExecutionStep(execB2, 1.0, s), OGMR_STATUS_OK);
                    ogmrExecutionRelease(execB2);
                }
                s->liveForeignIn = nullptr;
            }
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, 5.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        };
        hA2.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            }
        };
        OgmrAdapter adpA2 = nullptr;
        ASSERT_EQ(buildAdapter(ctxA, hA2, &adpA2), OGMR_STATUS_OK);
        OgmrExecution execA2 = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gA, adpA2, nullptr, &execA2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(execA2, 1.0, &st), OGMR_STATUS_OK);
        EXPECT_TRUE(st.checkedLiveForeignInB);

        ogmrExecutionRelease(execA2);
        ogmrExecutionRelease(execA);
        ogmrAdapterRelease(adpA2);
        ogmrAdapterRelease(adpA);
        ogmrAdapterRelease(st.adpB);
        ogmrGraphRelease(gB);
        ogmrGraphRelease(gA);
        ogmrLexiconRelease(lexB);
        ogmrLexiconRelease(lexA);
        ogmrContextRelease(ctxB);
        ogmrContextRelease(ctxA);
        EXPECT_TRUE(taA.clean());
        EXPECT_TRUE(taB.clean());
    }
}

TEST(CApiTcb, AtomicLexiconJsonIdRollbackAndConcurrentBuilders) {
    // Part A: Failed LexiconBuilderLoadJson preserves builder state and Context ID allocators cleanly.
    {
        TrackingAllocator ta;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cd{&vt, 128u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb1 = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb1), OGMR_STATUS_OK);
        OgmrMeasureId m0 = 0;
        OgmrConceptId c0 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb1, sv("m0"), &m0), OGMR_STATUS_OK);
        OgmrConceptDesc cdesc{sv("c0"), 1u, 0u, &m0, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb1, &cdesc, &c0), OGMR_STATUS_OK);
        EXPECT_EQ(m0, 1u);
        EXPECT_EQ(c0, 1u);

        // 1) Out-of-range conversion loss failure (after parsing 3 new measures + 2 new concepts)
        const char* badRange = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "bad_range",
            "measures": [{"name":"tmpA"}, {"name":"tmpB"}, {"name":"tmpC"}],
            "concepts": [{"name":"tmpC0","allowedMeasures":["tmpA"]}, {"name":"tmpC1"}],
            "conversions": [{"from":"tmpA","to":"tmpB","rate":1.0,"loss":-0.5}]
        })";
        OgmrJsonError err{};
        EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb1, 0u, nullptr, sv(badRange), &err), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);

        // 2) Duplicate concept name failure (after parsing 2 new measures + 1 valid concept)
        const char* badDup = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "bad_dup",
            "measures": [{"name":"tmpD"}, {"name":"tmpE"}],
            "concepts": [{"name":"tmpDup"}, {"name":"tmpDup"}]
        })";
        err = {};
        EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb1, 0u, nullptr, sv(badDup), &err), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_DUPLICATE_NAME);

        // 3) Unresolved measure reference failure
        const char* badRef = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "bad_ref",
            "measures": [{"name":"tmpF"}],
            "concepts": [{"name":"tmpC3","allowedMeasures":["missing_measure"]}]
        })";
        err = {};
        EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb1, 0u, nullptr, sv(badRef), &err), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_UNRESOLVED_REF);

        // Builder lb1 must still build ONLY (m0=1, c0=1).
        OgmrLexicon lex1 = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb1, &lex1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconGetMeasureCount(lex1), 1u);
        EXPECT_EQ(ogmrLexiconGetConceptCount(lex1), 1u);
        OgmrMeasureId foundM = 0;
        OgmrConceptId foundC = 0;
        EXPECT_EQ(ogmrLexiconFindMeasure(lex1, sv("m0"), &foundM), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconFindConcept(lex1, sv("c0"), &foundC), OGMR_STATUS_OK);
        EXPECT_EQ(foundM, 1u);
        EXPECT_EQ(foundC, 1u);

        // Subsequent allocations on ctx must NOT have leaked IDs from the 3 failed LoadJson calls.
        OgmrLexiconBuilder lb2 = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb2), OGMR_STATUS_OK);
        OgmrMeasureId m1 = 0;
        OgmrConceptId c1 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb2, sv("m1"), &m1), OGMR_STATUS_OK);
        OgmrConceptDesc cdesc1{sv("c1"), 1u, 0u, &m1, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb2, &cdesc1, &c1), OGMR_STATUS_OK);
        EXPECT_EQ(m1, 2u);
        EXPECT_EQ(c1, 2u);

        ogmrLexiconBuilderRelease(lb2);
        ogmrLexiconRelease(lex1);
        ogmrLexiconBuilderRelease(lb1);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean());
    }

    // Part B: Concurrent builders sharing one OgmrContext alternating valid & failing LoadJson.
    {
        struct TsAlloc {
            std::mutex mtx;
            size_t live = 0u;
            size_t violations = 0u;
            std::unordered_map<void*, std::pair<size_t, size_t>> blocks;

            static void* OGMR_CALL allocFn(void* ud, size_t sz, size_t al) {
                auto* a = static_cast<TsAlloc*>(ud);
                void* p = ::operator new(sz, std::align_val_t{std::max(al, alignof(void*))}, std::nothrow);
                if (p) {
                    std::lock_guard<std::mutex> lk(a->mtx);
                    ++a->live;
                    if (!a->blocks.emplace(p, std::make_pair(sz, al)).second) ++a->violations;
                }
                return p;
            }
            static void OGMR_CALL freeFn(void* ud, void* ptr, size_t sz, size_t al) {
                auto* a = static_cast<TsAlloc*>(ud);
                {
                    std::lock_guard<std::mutex> lk(a->mtx);
                    auto it = a->blocks.find(ptr);
                    if (it == a->blocks.end() || it->second.first != sz || it->second.second != al) {
                        ++a->violations;
                        return;
                    }
                    a->blocks.erase(it);
                    --a->live;
                }
                ::operator delete(ptr, std::align_val_t{std::max(al, alignof(void*))});
            }
            static void* OGMR_CALL reallocFn(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t al) {
                void* next = allocFn(ud, newSz, al);
                if (!next) return nullptr;
                std::memcpy(next, ptr, std::min(oldSz, newSz));
                freeFn(ud, ptr, oldSz, al);
                return next;
            }
        } tsa;

        OgmrAllocator vt{&tsa, TsAlloc::allocFn, TsAlloc::reallocFn, TsAlloc::freeFn};
        OgmrContextDesc cd{&vt, 128u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        constexpr int kThreads = 2;
        constexpr int kIters = 64;
        std::vector<OgmrMeasureId> seenMeasures[kThreads];
        std::vector<OgmrConceptId> seenConcepts[kThreads];
        std::barrier startSync(kThreads);

        auto worker = [&](int tid) {
            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            startSync.arrive_and_wait();
            for (int i = 0; i < kIters; ++i) {
                const std::string mA = "t" + std::to_string(tid) + "_mA_" + std::to_string(i);
                const std::string mB = "t" + std::to_string(tid) + "_mB_" + std::to_string(i);
                const std::string cN = "t" + std::to_string(tid) + "_c_" + std::to_string(i);
                const std::string goodJson =
                    "{\"format\":\"ogmr-lexicon/1.0.0\",\"id\":\"t" + std::to_string(tid) + "_" + std::to_string(i) +
                    "\",\"measures\":[{\"name\":\"" + mA + "\"},{\"name\":\"" + mB +
                    "\"}],\"concepts\":[{\"name\":\"" + cN + "\",\"allowedMeasures\":[\"" + mA + "\"]}],"
                    "\"conversions\":[{\"from\":\"" + mA + "\",\"to\":\"" + mB + "\",\"rate\":1.0,\"loss\":0.0}]}";
                OgmrJsonError err{};
                ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(goodJson.c_str()), &err), OGMR_STATUS_OK);

                // Interleave a failing LoadJson; builder must retain goodJson intact.
                const std::string badJson =
                    "{\"format\":\"ogmr-lexicon/1.0.0\",\"id\":\"bad\",\"measures\":[{\"name\":\"badA\"},{\"name\":\"badB\"}],"
                    "\"conversions\":[{\"from\":\"badA\",\"to\":\"badB\",\"rate\":1.0,\"loss\":-0.5}]}";
                EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(badJson.c_str()), &err),
                          OGMR_STATUS_VALIDATION_FAILED);
                EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);

                OgmrLexicon lex = nullptr;
                ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
                OgmrMeasureId idA = 0, idB = 0;
                OgmrConceptId idC = 0;
                EXPECT_EQ(ogmrLexiconFindMeasure(lex, sv(mA.c_str()), &idA), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrLexiconFindMeasure(lex, sv(mB.c_str()), &idB), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrLexiconFindConcept(lex, sv(cN.c_str()), &idC), OGMR_STATUS_OK);
                seenMeasures[tid].push_back(idA);
                seenMeasures[tid].push_back(idB);
                seenConcepts[tid].push_back(idC);
                ogmrLexiconRelease(lex);
            }
            ogmrLexiconBuilderRelease(lb);
        };

        std::thread t0(worker, 0), t1(worker, 1);
        t0.join();
        t1.join();

        std::vector<OgmrMeasureId> allM;
        std::vector<OgmrConceptId> allC;
        for (int tid = 0; tid < kThreads; ++tid) {
            allM.insert(allM.end(), seenMeasures[tid].begin(), seenMeasures[tid].end());
            allC.insert(allC.end(), seenConcepts[tid].begin(), seenConcepts[tid].end());
        }
        std::sort(allM.begin(), allM.end());
        std::sort(allC.begin(), allC.end());
        EXPECT_EQ(std::unique(allM.begin(), allM.end()), allM.end());
        EXPECT_EQ(std::unique(allC.begin(), allC.end()), allC.end());
        EXPECT_EQ(allM.size(), static_cast<size_t>(kThreads * kIters * 2));
        EXPECT_EQ(allC.size(), static_cast<size_t>(kThreads * kIters));

        ogmrContextRelease(ctx);
        EXPECT_EQ(tsa.live, 0u);
        EXPECT_EQ(tsa.violations, 0u);
    }
}
