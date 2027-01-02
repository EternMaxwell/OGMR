#include "ogmr/ogmr.h"
#include "../src/runtime.hpp"
#include "support/test_paths.hpp"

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
#include <iterator>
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

#if defined(__SANITIZE_ADDRESS__)
#define OGMR_TEST_ASAN_ACTIVE 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define OGMR_TEST_ASAN_ACTIVE 1
#else
#define OGMR_TEST_ASAN_ACTIVE 0
#endif
#else
#define OGMR_TEST_ASAN_ACTIVE 0
#endif

#if defined(OGMR_STATIC) && !OGMR_TEST_ASAN_ACTIVE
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
#if defined(OGMR_STATIC) && !OGMR_TEST_ASAN_ACTIVE
    bool prev;
    InTrackingAllocGuard() noexcept : prev(g_inTrackingAlloc) { g_inTrackingAlloc = true; }
    ~InTrackingAllocGuard() noexcept { g_inTrackingAlloc = prev; }
#endif
};

struct ForbidGlobalNewGuard {
#if defined(OGMR_STATIC) && !OGMR_TEST_ASAN_ACTIVE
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
    OgmrMergeLociFn      mergeLoci      = nullptr;
    OgmrDiagnosticFn     diagnostic     = nullptr;
    OgmrCancelResidualFn cancelResidual = nullptr;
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
    if (st == OGMR_STATUS_OK && h.mergeLoci)      st = ogmrAdapterBuilderSetMergeLoci(ab, h.mergeLoci);
    if (st == OGMR_STATUS_OK && h.diagnostic)     st = ogmrAdapterBuilderSetDiagnostic(ab, h.diagnostic);
    if (st == OGMR_STATUS_OK && h.cancelResidual) st = ogmrAdapterBuilderSetCancelResidual(ab, h.cancelResidual);
    if (st == OGMR_STATUS_OK)                     st = ogmrAdapterBuilderBuild(ab, outAdapter);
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
    struct Field;
    enum class Kind { Null, Bool, Number, String, Array, Object } kind = Kind::Null;
    bool bVal = false;
    double nVal = 0.0;
    std::string sVal;
    std::vector<JsonVal> arr;
    std::vector<Field> obj;
    size_t rawBegin = 0u;
    size_t rawEnd = 0u;

    JsonVal();
    ~JsonVal();
    JsonVal(const JsonVal&);
    JsonVal& operator=(const JsonVal&);
    JsonVal(JsonVal&&) noexcept;
    JsonVal& operator=(JsonVal&&) noexcept;

    const JsonVal* field(std::string_view k) const;

    std::string_view rawSlice(std::string_view src) const {
        return src.substr(rawBegin, rawEnd - rawBegin);
    }
};

struct JsonVal::Field {
    std::string first;
    JsonVal second;
};

inline JsonVal::JsonVal() = default;
inline JsonVal::~JsonVal() = default;
inline JsonVal::JsonVal(const JsonVal&) = default;
inline JsonVal& JsonVal::operator=(const JsonVal&) = default;
inline JsonVal::JsonVal(JsonVal&&) noexcept = default;
inline JsonVal& JsonVal::operator=(JsonVal&&) noexcept = default;

inline const JsonVal* JsonVal::field(std::string_view k) const {
    if (kind != Kind::Object) return nullptr;
    for (const auto& [fk, fv] : obj) {
        if (fk == k) return &fv;
    }
    return nullptr;
}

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
                out.obj.push_back(JsonVal::Field{std::move(k), std::move(v)});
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
/* 1. Pure C11 Fixture Smoke Test (89 Exports + Full v1.0 C11 Pipeline)      */
/* ========================================================================= */

TEST(CApiAbi, PureC11FixtureSmoke) {
    EXPECT_EQ(ogmr_abi_verify_signatures_and_link(), 89u);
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

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeDesc n0{m, 0, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc n1{0, c, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId id0 = 0, id1 = 0;
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &n0, &id0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &n1, &id1), OGMR_STATUS_OK);
    OgmrChannelDesc chd{id0, id1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &chd), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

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
        OgmrGraphBuilder gbSrc = nullptr;
        OgmrGraph gSrc = nullptr;
        OgmrGraphBuilder gbDst = nullptr;
        OgmrGraph gDst = nullptr;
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
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderCreate(lex2, &gbSrc);
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc nd0{mA, 0, 0.0, 0.0, 0u, nullptr};
            st = ogmrGraphBuilderAddNode(gbSrc, &nd0, &s0);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc nd1{mA, 0, 0.0, 0.0, 0u, nullptr};
            st = ogmrGraphBuilderAddNode(gbSrc, &nd1, &s1);
        }
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderBuild(gbSrc, &gSrc);

        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderCreate(lex2, &gbDst);
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc ndLif{mB, 0, 10.0, 0.0, 0u, nullptr};
            st = ogmrGraphBuilderAddNode(gbDst, &ndLif, &dLif);
        }
        if (st == OGMR_STATUS_OK) {
            double p = 5.0;
            OgmrNodeDesc ndOut{0, cAct, 0.0, 0.0, 1u, &p};
            st = ogmrGraphBuilderAddNode(gbDst, &ndOut, &dOut);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrChannelDesc ch{dLif, dOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            st = ogmrGraphBuilderAddChannel(gbDst, &ch);
        }
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderBuild(gbDst, &gDst);

        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderCreate(lex2, &gb);
        OgmrInstanceId instSrc = 0, instDst = 0;
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderAddInstance(gb, gSrc, &instSrc);
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderAddInstance(gb, gDst, &instDst);
        OgmrNodeId uS0 = 0, uS1 = 0, uDLif = 0;
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderGetInstanceNode(gb, instSrc, s0, &uS0);
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderGetInstanceNode(gb, instSrc, s1, &uS1);
        if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderGetInstanceNode(gb, instDst, dLif, &uDLif);
        if (st == OGMR_STATUS_OK) {
            OgmrChannelDesc w0{uS0, uDLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            st = ogmrGraphBuilderAddChannel(gb, &w0);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrChannelDesc w1{uS1, uDLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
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
        ogmrGraphRelease(gDst);
        ogmrGraphBuilderRelease(gbDst);
        ogmrGraphRelease(gSrc);
        ogmrGraphBuilderRelease(gbSrc);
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
    // All 4 AddRef(NULL), all 8 Release(NULL), Execution NULL guards
    ogmrContextAddRef(nullptr);
    ogmrLexiconAddRef(nullptr);
    ogmrGraphAddRef(nullptr);
    ogmrAdapterAddRef(nullptr);
    ogmrContextRelease(nullptr);
    ogmrLexiconBuilderRelease(nullptr);
    ogmrLexiconRelease(nullptr);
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
    OgmrGraphBuilder gbTmp = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lexTmp, &gbTmp), OGMR_STATUS_OK);
    OgmrNodeId tmpNode = 999u;
    OgmrNodeDesc nullParamsDesc{mid, cid, 0.0, 0.0, 3u, nullptr};
    EXPECT_EQ(ogmrGraphBuilderAddNode(gbTmp, &nullParamsDesc, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(tmpNode, OGMR_NODE_ID_NONE);

    double negFinParams[3] = {-100.0, -50.0, -25.0};
    OgmrNodeDesc negParamsDesc{0u, cid, 0.0, 0.0, 3u, negFinParams};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gbTmp, &negParamsDesc, &tmpNode), OGMR_STATUS_OK);
    EXPECT_NE(tmpNode, OGMR_NODE_ID_NONE);

    double badNonFinParams[3] = {0.0, std::numeric_limits<double>::quiet_NaN(), 1.0};
    OgmrNodeDesc nanParamsDesc{0u, cid, 0.0, 0.0, 3u, badNonFinParams};
    tmpNode = 999u;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gbTmp, &nanParamsDesc, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(tmpNode, OGMR_NODE_ID_NONE);

    badNonFinParams[1] = -kInf;
    tmpNode = 999u;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gbTmp, &nanParamsDesc, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(tmpNode, OGMR_NODE_ID_NONE);

    ogmrGraphBuilderRelease(gbTmp);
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

    // 0-entry reusable OgmrGraph in lexA compiles cleanly, rejected only at Execution creation
    OgmrGraphBuilder gbA = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lexA, &gbA), OGMR_STATUS_OK);
    OgmrNodeDesc badMismatch{mManaA, cBurn, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId nid = 99u;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gbA, &badMismatch, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
    OgmrNodeDesc okBurn{0u, cBurn, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gbA, &okBurn, &nid), OGMR_STATUS_OK);
    OgmrGraph gBurn = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gbA, &gBurn), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrGraphGetEntryCount(gBurn), 0u);
    ogmrGraphBuilderRelease(gbA);

    OgmrGraphBuilder gbO = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lexOther, &gbO), OGMR_STATUS_OK);
    OgmrNodeDesc nOther{mOther, 0u, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gbO, &nOther, &nid), OGMR_STATUS_OK);
    OgmrGraph gOther = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gbO, &gOther), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gbO);

    // GraphBuilder under lexB: cross-Context -> INVALID_ARGUMENT; missing symbols -> NOT_FOUND
    OgmrGraphBuilder gbB = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lexB, &gbB), OGMR_STATUS_OK);
    OgmrInstanceId iid = 77u;
    EXPECT_EQ(ogmrGraphBuilderAddInstance(gbB, gOther, &iid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(iid, OGMR_INSTANCE_ID_NONE);
    iid = 77u;
    EXPECT_EQ(ogmrGraphBuilderAddInstance(gbB, gBurn, &iid), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(iid, OGMR_INSTANCE_ID_NONE);

    // Execution creation: 0-entry reusable graph -> VALIDATION_FAILED; cross-Context -> INVALID_ARGUMENT
    OgmrAdapter adp1 = nullptr;
    ASSERT_EQ(buildAdapter(ctx1, AdapterHooks{}, &adp1), OGMR_STATUS_OK);
    OgmrExecution poisonExec = reinterpret_cast<OgmrExecution>(0x1);
    EXPECT_EQ(ogmrExecutionCreate(gBurn, adp1, nullptr, &poisonExec), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(poisonExec, nullptr);
    poisonExec = reinterpret_cast<OgmrExecution>(0x1);
    EXPECT_EQ(ogmrExecutionCreate(gOther, adp1, nullptr, &poisonExec), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(poisonExec, nullptr);

    ogmrAdapterRelease(adp1);
    ogmrGraphRelease(gOther);
    ogmrGraphBuilderRelease(gbB);
    ogmrGraphRelease(gBurn);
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
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dLif{m, 0u, 10.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dLif, &nLif), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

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

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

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
/* 8. Multithreaded Lock-Free Concurrent Sharing (All 4 Immutable Handles)   */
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

    OgmrGraphBuilder gbBase = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbBase), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m1, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gbBase, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gbBase, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gbBase, &ch), OGMR_STATUS_OK);
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gbBase, &graph), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gbBase);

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
                // Exercise concurrent AddRef / Release on all 4 shared immutable handles
                ogmrContextAddRef(ctx);
                ogmrLexiconAddRef(lex);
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
                                ogmrGraphGetNodeInfo(graph, 2u, &qni) == OGMR_STATUS_OK && qni.conceptId == c &&
                                ogmrGraphGetEntryAt(graph, 0u, &qei) == OGMR_STATUS_OK && qei.measureId == m1);
                if ((r % 16) == 0) {
                    std::string dumped;
                    queryOk = queryOk && (ogmrLexiconDumpJson(lex, collectStringSink, &dumped) == OGMR_STATUS_OK) &&
                              !dumped.empty();
                    std::string dumpedG;
                    queryOk = queryOk && (ogmrGraphDumpJson(graph, collectStringSink, &dumpedG) == OGMR_STATUS_OK) &&
                              !dumpedG.empty();
                }

                OgmrGraph localGraph = nullptr;
                OgmrGraph useGraph = graph;
                if ((r % 8) == 0) {
                    OgmrGraphBuilder gb = nullptr;
                    OgmrInstanceId iid = 0;
                    if (ogmrGraphBuilderCreate(lex, &gb) == OGMR_STATUS_OK &&
                        ogmrGraphBuilderAddInstance(gb, graph, &iid) == OGMR_STATUS_OK &&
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
                ogmrLexiconRelease(lex);
                ogmrContextRelease(ctx);
            }
        });
    }
    for (auto& th : workers) th.join();
    EXPECT_EQ(passed.load(), kThreads * kRunsPerThread);

    ogmrAdapterRelease(sharedAdp);
    ogmrGraphRelease(graph);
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
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dLif{m, 0u, 100.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, cAct, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dLif, &nLif), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 0.5, kInf};
    OgmrChannelDesc e1Out{nIn1, nOut, OGMR_EXIT_KIND_NONE, 0.5, 5.0};
    OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1Out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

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

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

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

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 5.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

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

        OgmrGraphBuilder gbSub = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbSub), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbSub, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbSub, &d1, &n1), OGMR_STATUS_OK);

        const uint32_t badVal1 = 0xFFFFFFFFu;
        const uint32_t badVal2 = 0x80000000u;
        OgmrChannelDesc badCh{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        std::memcpy(&badCh.exitKind, &badVal1, sizeof(uint32_t));
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gbSub, &badCh), OGMR_STATUS_INVALID_ARGUMENT);
        std::memcpy(&badCh.exitKind, &badVal2, sizeof(uint32_t));
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gbSub, &badCh), OGMR_STATUS_INVALID_ARGUMENT);

        OgmrChannelDesc goodCh{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbSub, &goodCh), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbSub, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gbSub);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrInstanceId i1 = 0, i2 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, g, &i1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, g, &i2), OGMR_STATUS_OK);
        OgmrNodeId uFrom = 0, uTo = 0;
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i1, n0, &uFrom), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i2, n1, &uTo), OGMR_STATUS_OK);
        OgmrChannelDesc badGch{uFrom, uTo, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        std::memcpy(&badGch.exitKind, &badVal1, sizeof(uint32_t));
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badGch), OGMR_STATUS_INVALID_ARGUMENT);
        ogmrGraphBuilderRelease(gb);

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

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc nd{m, 0u, 0.0, 0.0, 0u, nullptr};
        for (int i = 0; i < 2049; ++i) {
            OgmrNodeId nid = 0;
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &nd, &nid), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        OgmrStatus buildSt = OGMR_STATUS_INVALID_STATE;
        {
            ForbidGlobalNewGuard noGlobalNew;
            buildSt = ogmrGraphBuilderBuild(gb, &g);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        ASSERT_EQ(buildSt, OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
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

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc ch0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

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

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dAct{m, cAct, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dFlow{m, cFlow, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dMatch{m, cMatch, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dRest{m, cRest, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn = 0, nAct = 0, nFlow = 0, nMatch = 0, nRest = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dAct, &nAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dFlow, &nFlow), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dMatch, &nMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dRest, &nRest), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nAct, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eF{nAct, nFlow, OGMR_EXIT_KIND_FLOW, 0.2, kInf};
        OgmrChannelDesc eM{nAct, nMatch, OGMR_EXIT_KIND_MATCH, 0.5, kInf};
        OgmrChannelDesc eR{nAct, nRest, OGMR_EXIT_KIND_REST, 0.5, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eF), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eM), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eR), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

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
                    if (isStream) { EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK); }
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

            OgmrGraphBuilder gb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
            OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
            OgmrNodeDesc dLif{m, OGMR_CONCEPT_ID_NONE, 100.0, 1.0, 0, nullptr};
            OgmrNodeDesc dOut{m, cSink, 0.0, 0.0, 0, nullptr};
            OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 0.4, kInf};
            OgmrChannelDesc e1{nIn, nOut, OGMR_EXIT_KIND_NONE, 0.5, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gb);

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
                    if (ps.inSteps > 0) { EXPECT_TRUE(ps.inClosedCancelled); }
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

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dOut{m, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn1 = 0, nIn2 = 0, nOut = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn1, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nIn2, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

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

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);

        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m, c, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId in0 = 0, r0 = 0, w0 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &in0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dR, &r0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &w0), OGMR_STATUS_OK);
        OgmrChannelDesc eInR0{in0, r0, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        OgmrChannelDesc eLoop{r0, r0, OGMR_EXIT_KIND_NONE, 0.5, 100.0};
        OgmrChannelDesc eR0W0{r0, w0, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eInR0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eLoop), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eR0W0), OGMR_STATUS_OK);

        for (int i = 0; i < 260; ++i) {
            OgmrNodeId ri = 0, wi = 0, ini = 0;
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dR, &ri), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &wi), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &ini), OGMR_STATUS_OK);
            OgmrChannelDesc e1{ini, ri, OGMR_EXIT_KIND_NONE, 1.0, 2.0};
            OgmrChannelDesc e2{ri, wi, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
        }

        OgmrGraph g = nullptr;
        OgmrStatus buildSt = OGMR_STATUS_INVALID_STATE;
        {
            ForbidGlobalNewGuard noGlobalNew;
            buildSt = ogmrGraphBuilderBuild(gb, &g);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        ASSERT_EQ(buildSt, OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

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

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, 5.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m, c, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId in0 = 0, in1 = 0, lif = 0, out = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &in0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &in1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dLif, &lif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &out), OGMR_STATUS_OK);
        OgmrChannelDesc e0{in0, lif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{in1, lif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{lif, out, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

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

#if defined(OGMR_STATIC) && !OGMR_TEST_ASAN_ACTIVE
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

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId prev = 0;
    for (size_t i = 0; i < 7; i += direct ? 6 : 1) {
        OgmrNodeId id = 0;
        OgmrNodeDesc nd{measures[i], i == 6 ? sink : 0u, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &nd, &id), OGMR_STATUS_OK);
        if (i > 0) {
            OgmrChannelDesc edge{prev, id, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &edge), OGMR_STATUS_OK);
        }
        prev = id;
    }
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graph), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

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
    OgmrMeasureId m1 = 0, m2 = 0, m3 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m1"), &m1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m2"), &m2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m3"), &m3), OGMR_STATUS_OK);
    OgmrConceptId b = 0, u = 0, wl = 0;
    ASSERT_EQ(addSimpleConcept(lb, "bound", m1, &b), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "unbound", OGMR_MEASURE_ID_NONE, &u), OGMR_STATUS_OK);
    OgmrMeasureId wlArr[2] = {m1, m2};
    OgmrConceptDesc wlDesc{sv("wl"), 2u, 0u, wlArr, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &wlDesc, &wl), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrValidationError verr{};

    // Unknown measureId checks lexicon existence first -> NOT_FOUND / UNRESOLVED_MEASURE
    // consistently across bound, whitelist, and unbound concepts.
    OgmrNodeDesc nd{99999u, b, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId id = 42;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nd, &id), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);
    ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &verr), OGMR_STATUS_OK);
    EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
    EXPECT_EQ(verr.measureId, 99999u);
    EXPECT_EQ(verr.conceptId, b);

    nd.conceptId = wl;
    id = 42;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nd, &id), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);
    ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &verr), OGMR_STATUS_OK);
    EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
    EXPECT_EQ(verr.measureId, 99999u);
    EXPECT_EQ(verr.conceptId, wl);

    nd.conceptId = u;
    id = 42;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nd, &id), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);
    ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &verr), OGMR_STATUS_OK);
    EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
    EXPECT_EQ(verr.measureId, 99999u);
    EXPECT_EQ(verr.conceptId, u);

    // Valid-but-disallowed lexicon measure IDs still reject with INVALID_ARGUMENT / UNALLOWED_MEASURE.
    nd = OgmrNodeDesc{m2, b, 0.0, 0.0, 0u, nullptr};
    id = 42;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nd, &id), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);
    ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &verr), OGMR_STATUS_OK);
    EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE);
    EXPECT_EQ(verr.measureId, m2);
    EXPECT_EQ(verr.conceptId, b);

    nd = OgmrNodeDesc{m3, wl, 0.0, 0.0, 0u, nullptr};
    id = 42;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nd, &id), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);
    ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &verr), OGMR_STATUS_OK);
    EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE);
    EXPECT_EQ(verr.measureId, m3);
    EXPECT_EQ(verr.conceptId, wl);

    ogmrGraphBuilderRelease(gb);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

namespace {

struct BuilderHooks {
    TrackingAllocator ta;
    OgmrContext ctx = nullptr;
    OgmrLexiconBuilder lb = nullptr;
    OgmrGraphBuilder gb = nullptr;
    OgmrAdapterBuilder ab = nullptr;
    OgmrLexicon lex = nullptr;
    OgmrGraph subGraph = nullptr;
    OgmrNodeDesc node{1, 0, 0.0, 0.0, 0, nullptr};
    OgmrChannelDesc edge{1, 2, OGMR_EXIT_KIND_NONE, 0.5, 1.0};
    enum Kind { Lex = 0, Graph = 1, Adapter = 2, Idle = 3 } active = Idle;
    bool inside = false, releasing = false;
    size_t probes[3][3]{};
    size_t finalProbes[3]{};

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
        } else if (active == Graph) {
            if (releasing && freed == gb) ++finalProbes[Graph];
            OgmrNodeId nid = 42;
            EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &node, &nid), busy);
            EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
            OgmrInstanceId iid = 42;
            EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, subGraph, &iid), busy);
            EXPECT_EQ(iid, OGMR_INSTANCE_ID_NONE);
            nid = 42;
            EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gb, 1u, 1u, &nid), busy);
            EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
            EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &edge), busy);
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
            EXPECT_EQ(ogmrAdapterBuilderSetStrictFlags(ab, 0), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetUnhandledLocusPolicy(ab, OGMR_UNHANDLED_LOCUS_POLICY_REST), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetClassifyLocus(ab, nullptr), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetInHandler(ab, 0, 1, nullptr), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetOutHandler(ab, 0, 1, 0, nullptr), busy);
            EXPECT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(ab, 1, nullptr), busy);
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
        OgmrGraphBuilder otherSub = nullptr;
        OgmrGraph built = nullptr;
        OgmrNodeDesc nd{id, 0, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nodeId = 0;
        EXPECT_EQ(ogmrGraphBuilderCreate(own, &otherSub), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(otherSub, &nd, &nodeId), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderBuild(otherSub, &built), OGMR_STATUS_OK);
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
        ogmrGraphRelease(built);
        ogmrGraphBuilderRelease(otherSub);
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

    // Build reusable child graph while Idle so h.subGraph is ready for Graph reentrancy probes
    {
        OgmrGraphBuilder gbSub = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbSub), OGMR_STATUS_OK);
        OgmrNodeId s1 = 0, s2 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbSub, &h.node, &s1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbSub, &h.node, &s2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbSub, &h.edge), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gbSub, &h.subGraph), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gbSub);
    }

    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &h.gb), OGMR_STATUS_OK);
    h.active = BuilderHooks::Graph;
    OgmrNodeId n1 = 0, n2 = 0;
    ASSERT_EQ(ogmrGraphBuilderAddNode(h.gb, &h.node, &n1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(h.gb, &h.node, &n2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(h.gb, &h.edge), OGMR_STATUS_OK);
    OgmrInstanceId i1 = 0, i2 = 0;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(h.gb, h.subGraph, &i1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddInstance(h.gb, h.subGraph, &i2), OGMR_STATUS_OK);
    OgmrNodeId uFrom = 0, uTo = 0;
    ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(h.gb, i1, 1u, &uFrom), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(h.gb, i2, 2u, &uTo), OGMR_STATUS_OK);
    OgmrChannelDesc wire{uFrom, uTo, OGMR_EXIT_KIND_NONE, 0.5, 1.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(h.gb, &wire), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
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
    const OgmrInHandler in{nullptr, noopStepIn, nullptr};
    const OgmrOutHandler none{nullptr, noopStepPulse, noopStepStream, nullptr};
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(h.ab, 1, m, &in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(h.ab, 1, m, 0, &none), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(h.ab, 1,
        [](void*, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink) -> OgmrBool { return OGMR_FALSE; }),
        OGMR_STATUS_OK);
    OgmrAdapter builtAdp = nullptr;
    ASSERT_EQ(ogmrAdapterBuilderBuild(h.ab, &builtAdp), OGMR_STATUS_OK);
    h.active = BuilderHooks::Idle;
    ogmrAdapterRelease(builtAdp);

    h.releasing = true;
    h.active = BuilderHooks::Adapter;
    ogmrAdapterBuilderRelease(h.ab);
    h.active = BuilderHooks::Graph;
    ogmrGraphBuilderRelease(h.gb);
    h.active = BuilderHooks::Lex;
    ogmrLexiconBuilderRelease(h.lb);
    h.active = BuilderHooks::Idle;

    for (size_t b = 0; b < 3; ++b) {
        for (size_t hook = 0; hook < 3; ++hook) EXPECT_GT(h.probes[b][hook], 0u) << "b=" << b << " hook=" << hook;
        EXPECT_EQ(h.finalProbes[b], 1u) << "b=" << b;
    }

    ogmrGraphRelease(h.subGraph);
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

    OgmrGraphBuilder gb = nullptr;
    OgmrNodeDesc node{m, 0, 1.0, 0.0, 0, nullptr};
    OgmrNodeId id = 0;
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &node, &id), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graph), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

    pool.recycle([&](OgmrLexiconBuilder* b) { return ogmrLexiconBuilderCreate(ctx, b); },
                 [](OgmrLexiconBuilder b) {
                     OgmrMeasureId measure = 0;
                     EXPECT_EQ(ogmrLexiconBuilderAddMeasure(b, sv("fresh"), &measure), OGMR_STATUS_OK);
                 }, ogmrLexiconBuilderRelease);
    pool.recycle([&](OgmrGraphBuilder* b) { return ogmrGraphBuilderCreate(lex, b); },
                 [&](OgmrGraphBuilder b) {
                     OgmrNodeId added = 0;
                     OgmrInstanceId instance = 0;
                     EXPECT_EQ(ogmrGraphBuilderAddNode(b, &node, &added), OGMR_STATUS_OK);
                     EXPECT_EQ(ogmrGraphBuilderAddInstance(b, graph, &instance), OGMR_STATUS_OK);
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
        OgmrGraphBuilder gb = nullptr;
        OgmrGraph graph = nullptr;
        OgmrAdapter adapter = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("base"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc lif{m, 0, 1.0, 0.0, 0, nullptr};
        OgmrNodeId id = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &lif, &id), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graph), OGMR_STATUS_OK);
        ASSERT_EQ(buildAdapter(ctx, AdapterHooks{}, &adapter), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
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

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graph), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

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

    // Acquire secondary references on all 4 shared handles
    ogmrContextAddRef(ctx);
    ogmrLexiconAddRef(lex);
    ogmrGraphAddRef(graph);
    ogmrAdapterAddRef(adp);

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(graph, adp, nullptr, &exec), OGMR_STATUS_OK);

    // Release all primary handles in forward order (upstream before downstream)
    ogmrContextRelease(ctx);
    ogmrLexiconRelease(lex);
    ogmrGraphRelease(graph);
    ogmrAdapterRelease(adp);

    // Secondary refs and Execution remain completely valid!
    EXPECT_EQ(ogmrLexiconGetMeasureCount(lex), 1u);
    EXPECT_EQ(ogmrGraphGetNodeCount(graph), 2u);
    EXPECT_EQ(ogmrGraphGetEntryCount(graph), 1u);
    double absorbed = 0.0;
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &absorbed), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_NEAR(absorbed, 12.0, 1e-12);
    ogmrExecutionRelease(exec);

    // Release secondary handles in scrambled order
    ogmrContextRelease(ctx);
    ogmrGraphRelease(graph);
    ogmrAdapterRelease(adp);
    ogmrLexiconRelease(lex);

    EXPECT_TRUE(ta.clean()) << "live=" << ta.live.size() << " violations=" << ta.contractViolations;
}

TEST(CApiV1, BuilderClearReuseAllThreeBuilders) {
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

    // 2. Unified GraphBuilder Clear: both 1-based OgmrNodeId and OgmrInstanceId restart at 1, built graphs untouched
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex1, &gb), OGMR_STATUS_OK);
    OgmrNodeDesc dIn{m1, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, c1, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId id1 = 0, id2 = 0;
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &id1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &id2), OGMR_STATUS_OK);
    EXPECT_EQ(id1, 1u);
    EXPECT_EQ(id2, 2u);
    OgmrChannelDesc ch{id1, id2, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
    OgmrGraph sub1 = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &sub1), OGMR_STATUS_OK);

    ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrGraphBuilderClear(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    OgmrNodeId idRestart = 0;
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &idRestart), OGMR_STATUS_OK);
    EXPECT_EQ(idRestart, 1u);
    OgmrGraph sub2 = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &sub2), OGMR_STATUS_OK);

    EXPECT_EQ(ogmrGraphGetNodeCount(sub1), 2u);
    EXPECT_EQ(ogmrGraphGetChannelCount(sub1), 1u);
    EXPECT_EQ(ogmrGraphGetNodeCount(sub2), 1u);
    EXPECT_EQ(ogmrGraphGetChannelCount(sub2), 0u);

    ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
    OgmrInstanceId inst1 = 0, inst2 = 0;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, sub1, &inst1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, sub1, &inst2), OGMR_STATUS_OK);
    EXPECT_EQ(inst1, 1u);
    EXPECT_EQ(inst2, 2u);
    OgmrGraph g1 = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g1), OGMR_STATUS_OK);

    ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
    OgmrInstanceId instRestart = 0;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, sub2, &instRestart), OGMR_STATUS_OK);
    EXPECT_EQ(instRestart, 1u);
    OgmrGraph g2 = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g2), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

    EXPECT_EQ(ogmrGraphGetEntryCount(g1), 2u);
    EXPECT_EQ(ogmrGraphGetInstanceCount(g1), 2u);
    EXPECT_EQ(ogmrGraphGetEntryCount(g2), 1u);
    EXPECT_EQ(ogmrGraphGetInstanceCount(g2), 1u);

    // 3. AdapterBuilder Clear: resets callbacks to NULL, adp1 still works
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
    ogmrGraphRelease(sub2);
    ogmrGraphRelease(sub1);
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

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);

    // Verify Mode 0 (cAny): rejects 0, accepts any registered measure, rejects unknown
    const double p3[3] = {0.5, 0.0, 1.0};
    OgmrNodeId nid = 99u;
    OgmrNodeDesc nAnyZero{OGMR_MEASURE_ID_NONE, cAny, 0.0, 0.0, 3u, p3};
    EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nAnyZero, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
    OgmrNodeDesc nAnyEarth{mEarth, cAny, 0.0, 0.0, 3u, p3};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &nAnyEarth, &nid), OGMR_STATUS_OK);

    // Verify Mode 1 (cOne): auto-inherits on 0, accepts mFire, rejects mIce
    OgmrNodeDesc nOneAuto{OGMR_MEASURE_ID_NONE, cOne, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &nOneAuto, &nid), OGMR_STATUS_OK);
    OgmrNodeDesc nOneFire{mFire, cOne, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &nOneFire, &nid), OGMR_STATUS_OK);
    OgmrNodeDesc nOneIce{mIce, cOne, 0.0, 0.0, 0u, nullptr};
    nid = 99u;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nOneIce, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);

    // Verify Mode >= 2 (cWl): rejects 0 (ambiguous!), accepts mFire and mIce, rejects mEarth
    const double p1 = 4.0;
    OgmrNodeDesc nWlZero{OGMR_MEASURE_ID_NONE, cWl, 0.0, 0.0, 1u, &p1};
    nid = 99u;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nWlZero, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
    OgmrNodeDesc nWlEarth{mEarth, cWl, 0.0, 0.0, 1u, &p1};
    nid = 99u;
    EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nWlEarth, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
    OgmrNodeDesc nWlFire{mFire, cWl, 0.0, 0.0, 1u, &p1};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &nWlFire, &nid), OGMR_STATUS_OK);
    OgmrNodeDesc nWlIce{mIce, cWl, 0.0, 0.0, 1u, &p1};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &nWlIce, &nid), OGMR_STATUS_OK);

    // Verify auto-inherited measure materialized to mFire in reusable 0-entry Graph queries
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrGraphGetEntryCount(g), 0u);
    OgmrNodeInfo ni{};
    ASSERT_EQ(ogmrGraphGetNodeInfo(g, 2u, &ni), OGMR_STATUS_OK);
    EXPECT_EQ(ni.measureId, mFire);
    EXPECT_EQ(ni.conceptId, cOne);
    EXPECT_EQ(ni.instanceId, OGMR_INSTANCE_ID_NONE);
    EXPECT_EQ(ni.sourceNodeId, OGMR_NODE_ID_NONE);

    ogmrGraphRelease(g);
    ogmrGraphBuilderRelease(gb);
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

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 5.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graph), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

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
    EXPECT_EQ(ogmrGraphGetNodeCount(nullptr), 0u);
    EXPECT_EQ(ogmrGraphGetChannelCount(nullptr), 0u);
    EXPECT_EQ(ogmrGraphGetInstanceCount(nullptr), 0u);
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
    OgmrNodeInfo ni{1u, 1u, 1u, 2u, 3u, 4u, 5.0, 6.0, nullptr};
    EXPECT_EQ(ogmrGraphGetNodeAt(nullptr, 0u, &ni), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ni.id, 0u);
    ni = OgmrNodeInfo{1u, 1u, 1u, 2u, 3u, 4u, 5.0, 6.0, nullptr};
    EXPECT_EQ(ogmrGraphGetNodeInfo(nullptr, 1u, &ni), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ni.id, 0u);
    OgmrChannelInfo chi{1u, 2u, OGMR_EXIT_KIND_FLOW, 1u, 0.5, 1.0};
    EXPECT_EQ(ogmrGraphGetChannelAt(nullptr, 0u, &chi), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(chi.fromNodeId, 0u);
    OgmrInstanceInfo ii{1u, 1u, 1u, reinterpret_cast<OgmrGraph>(0x1)};
    EXPECT_EQ(ogmrGraphGetInstanceAt(nullptr, 0u, &ii), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ii.id, 0u);
    EXPECT_EQ(ii.graph, nullptr);
    ii = OgmrInstanceInfo{1u, 1u, 1u, reinterpret_cast<OgmrGraph>(0x1)};
    EXPECT_EQ(ogmrGraphGetInstanceInfo(nullptr, 1u, &ii), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ii.id, 0u);
    EXPECT_EQ(ii.graph, nullptr);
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

    // Unified Graph queries (2 auto-IN entries with finite and +INFINITY bandwidth + 0 instances)
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId nInFin = 0, nInInf = 0, nOut = 0;
    const double pVals[2] = {4.5, -2.0};
    OgmrNodeDesc dInM{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dInF{mFire, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{mIce, cBurst, 1.5, 0.25, 2u, pVals};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInM, &nInFin), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInF, &nInInf), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc ch1{nInFin, nOut, OGMR_EXIT_KIND_NONE, 1.0, 12.5};
    OgmrChannelDesc ch2{nInInf, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch2), OGMR_STATUS_OK);

    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graph), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

    EXPECT_EQ(ogmrGraphGetNodeCount(graph), 3u);
    EXPECT_EQ(ogmrGraphGetChannelCount(graph), 2u);
    EXPECT_EQ(ogmrGraphGetInstanceCount(graph), 0u);
    ASSERT_EQ(ogmrGraphGetNodeInfo(graph, nOut, &ni), OGMR_STATUS_OK);
    EXPECT_EQ(ni.id, nOut);
    EXPECT_EQ(ni.instanceId, OGMR_INSTANCE_ID_NONE);
    EXPECT_EQ(ni.sourceNodeId, OGMR_NODE_ID_NONE);
    EXPECT_EQ(ni.measureId, mIce);
    EXPECT_EQ(ni.conceptId, cBurst);
    EXPECT_DOUBLE_EQ(ni.threshold, 1.5);
    EXPECT_DOUBLE_EQ(ni.leak, 0.25);
    ASSERT_EQ(ni.paramCount, 2u);
    EXPECT_DOUBLE_EQ(ni.params[0], 4.5);
    EXPECT_DOUBLE_EQ(ni.params[1], -2.0);
    EXPECT_EQ(ogmrGraphGetNodeAt(graph, 3u, &ni), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrGraphGetNodeInfo(graph, OGMR_NODE_ID_NONE, &ni), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrGraphGetNodeInfo(graph, 4u, &ni), OGMR_STATUS_NOT_FOUND);

    ASSERT_EQ(ogmrGraphGetChannelAt(graph, 0u, &chi), OGMR_STATUS_OK);
    EXPECT_EQ(chi.fromNodeId, nInFin);
    EXPECT_EQ(chi.toNodeId, nOut);
    EXPECT_EQ(chi.exitKind, OGMR_EXIT_KIND_NONE);
    EXPECT_EQ(chi.instanceId, OGMR_INSTANCE_ID_NONE);
    EXPECT_DOUBLE_EQ(chi.weight, 1.0);
    EXPECT_DOUBLE_EQ(chi.bandwidth, 12.5);
    EXPECT_EQ(ogmrGraphGetChannelAt(graph, 2u, &chi), OGMR_STATUS_INVALID_ARGUMENT);

    EXPECT_EQ(ogmrGraphGetInstanceAt(graph, 0u, &ii), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrGraphGetInstanceInfo(graph, OGMR_INSTANCE_ID_NONE, &ii), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrGraphGetInstanceInfo(graph, 1u, &ii), OGMR_STATUS_NOT_FOUND);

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
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiV1, JsonRoundTripNamedRefsAtomicRollbackAndAllocatorOom) {
    // 1. Lossless DumpJson -> LoadJson -> Build round-trip for Lexicon & Graph + External NamedGraph Graph LoadJson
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

        // Lexicon DumpJson -> LoadJson under ForbidGlobalNewGuard (Choice 2A omits "id")
        std::string dumpedLex;
        dumpedLex.reserve(4096);
        {
            ForbidGlobalNewGuard noGlobalNew;
            ASSERT_EQ(ogmrLexiconDumpJson(lex1, collectStringSink, &dumpedLex), OGMR_STATUS_OK);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        EXPECT_EQ(dumpedLex.find("\"id\""), std::string::npos);
        EXPECT_EQ(dumpedLex.find("ogmr.lexicon"), std::string::npos);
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

        // Graph DumpJson -> LoadJson lossless round-trip (all exit kinds, finite & +inf bandwidth, Choice 2A omits "lexicon")
        OgmrGraphBuilder gbFlat = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex1, &gbFlat), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nAct = 0, nFlow = 0, nMatch = 0, nRest = 0;
        const double pVals[3] = {3.0, 2.0, -4.0};
        OgmrNodeDesc dnIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dnAct{mB, cid2, 2.0, 0.5, 3u, pVals};
        OgmrNodeDesc dnEnd{mC, cid0, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbFlat, &dnIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbFlat, &dnAct, &nAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbFlat, &dnEnd, &nFlow), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbFlat, &dnEnd, &nMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbFlat, &dnEnd, &nRest), OGMR_STATUS_OK);
        OgmrChannelDesc cNone{nIn, nAct, OGMR_EXIT_KIND_NONE, 1.0, 15.0};
        OgmrChannelDesc cFlow{nAct, nFlow, OGMR_EXIT_KIND_FLOW, 0.3, kInf};
        OgmrChannelDesc cMatch{nAct, nMatch, OGMR_EXIT_KIND_MATCH, 0.6, 8.0};
        OgmrChannelDesc cRest{nAct, nRest, OGMR_EXIT_KIND_REST, 0.4, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbFlat, &cNone), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbFlat, &cFlow), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbFlat, &cMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbFlat, &cRest), OGMR_STATUS_OK);

        OgmrGraph gFlat1 = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbFlat, &gFlat1), OGMR_STATUS_OK);

        std::string dumpedGraph;
        dumpedGraph.reserve(4096);
        {
            ForbidGlobalNewGuard noGlobalNew;
            ASSERT_EQ(ogmrGraphDumpJson(gFlat1, collectStringSink, &dumpedGraph), OGMR_STATUS_OK);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        EXPECT_EQ(dumpedGraph.find("\"lexicon\""), std::string::npos);
        EXPECT_EQ(dumpedGraph.find("ogmr.lexicon"), std::string::npos);
        {
            ForbidGlobalNewGuard noGlobalNew;
            ASSERT_EQ(ogmrGraphBuilderLoadJson(gbFlat, 0u, nullptr, sv(dumpedGraph), &jErr), OGMR_STATUS_OK);
            EXPECT_EQ(noGlobalNew.violations(), 0u);
        }
        OgmrGraph gFlat2 = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbFlat, &gFlat2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetNodeCount(gFlat2), 5u);
        EXPECT_EQ(ogmrGraphGetChannelCount(gFlat2), 4u);
        OgmrChannelInfo ch0{}, ch1{};
        ASSERT_EQ(ogmrGraphGetChannelAt(gFlat2, 0u, &ch0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphGetChannelAt(gFlat2, 1u, &ch1), OGMR_STATUS_OK);
        EXPECT_DOUBLE_EQ(ch0.bandwidth, 15.0);
        EXPECT_EQ(ch1.exitKind, OGMR_EXIT_KIND_FLOW);
        EXPECT_TRUE(std::isinf(ch1.bandwidth) && ch1.bandwidth > 0.0);

        // External OgmrNamedGraph + inline subgraphs + symmetric endpoints in GraphBuilderLoadJson
        OgmrGraphBuilder gbExt = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex1, &gbExt), OGMR_STATUS_OK);
        const char* extSubJson = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": [
                { "name": "in_a", "measure": "alpha" },
                { "name": "act_b", "concept": "one_c" }
            ],
            "channels": [
                { "from": "in_a", "to": "act_b", "weight": 1.0, "bandwidth": 20.0 }
            ]
        })";
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gbExt, 0u, nullptr, sv(extSubJson), &jErr), OGMR_STATUS_OK);
        OgmrGraph gExt = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbExt, &gExt), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gbExt);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex1, &gb), OGMR_STATUS_OK);
        OgmrNamedGraph extTable[1] = { { sv("ext.src"), gExt } };
        const char* graphNamedJson = R"({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "inline.sink": {
                    "nodes": [
                        { "name": "leaf", "measure": "gamma", "concept": "any_c" }
                    ]
                }
            },
            "instances": [
                { "graph": "ext.src", "name": "head" },
                { "graph": "inline.sink", "name": "tail" }
            ],
            "channels": [
                { "from": { "instance": "head", "node": 2 }, "exit": "flow",
                  "to": { "instance": "tail", "node": "leaf" }, "weight": 0.5, "bandwidth": 5.0 }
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
        EXPECT_EQ(ogmrGraphGetInstanceCount(composed), 2u);
        OgmrGraphEntryInfo ge{};
        ASSERT_EQ(ogmrGraphGetEntryAt(composed, 0u, &ge), OGMR_STATUS_OK);
        EXPECT_EQ(ge.measureId, mA);
        EXPECT_DOUBLE_EQ(ge.topologyBandwidth, 20.0);

        ogmrGraphRelease(composed);
        ogmrGraphBuilderRelease(gb);
        ogmrGraphRelease(gExt);
        ogmrGraphRelease(gFlat2);
        ogmrGraphRelease(gFlat1);
        ogmrGraphBuilderRelease(gbFlat);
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

        // Multi-line syntax error: verify byteOffset, line == 2, column == 9, code == SYNTAX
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
            {R"({"id":"x"})", OGMR_JSON_ERROR_MISSING_FIELD},
            {R"({"format":"ogmr-lexicon/1.0.0","bogus":1})", OGMR_JSON_ERROR_UNKNOWN_FIELD},
            {R"({"format":"ogmr-lexicon/1.0.0","concepts":[{"name":"c","allowedMeasures":["nope"]}]})", OGMR_JSON_ERROR_UNRESOLVED_REF},
            {R"({"format":"ogmr-lexicon/1.0.0","measures":[{"name":"a"},{"name":"a"}]})", OGMR_JSON_ERROR_DUPLICATE_NAME},
            {R"({"format":"ogmr-lexicon/1.0.0","measures":[{"name":""}]})", OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE},
            {R"({"format":"ogmr-lexicon/9.9.9"})", OGMR_JSON_ERROR_VALIDATION_FAILED},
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

        // Pre-populated unified GraphBuilder rollback checks (empty nodes + unresolved instance ref)
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexKept, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc dKeep{mKeep, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nidKeep = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dKeep, &nidKeep), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(R"({"format":"ogmr-graph/1.0.0","nodes":[]})"), &err),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        OgmrValidationError verr{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &verr), OGMR_STATUS_OK);
        EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);

        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr,
                  sv(R"({"format":"ogmr-graph/1.0.0","instances":[{"graph":"missing"}]})"), &err),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_UNRESOLVED_REF);

        OgmrGraph graphKept = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graphKept), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetNodeCount(graphKept), 1u);
        EXPECT_EQ(ogmrGraphGetEntryCount(graphKept), 1u);

        ogmrGraphRelease(graphKept);
        ogmrGraphBuilderRelease(gb);
        ogmrLexiconRelease(lexKept);
        ogmrLexiconBuilderRelease(lb);
        ogmrContextRelease(ctx);
    }

    // 3. OOM fault injection sweep during JSON LoadJson and DumpJson (zero global new, zero leaks!)
    {
        const char* lexDoc = R"({
            "format": "ogmr-lexicon/1.0.0",
            "measures": [{"name":"fire"},{"name":"frost"}],
            "conversions": [{"from":"fire","to":"frost","rate":0.8,"loss":0.1}],
            "concepts": [{"name":"burst","allowedMeasures":["fire","frost"],"params":[{"name":"radius","min":0,"max":10}]}]
        })";
        const char* flatGraphDoc = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": [
                {"name":"src","measure":"fire"},
                {"name":"dst","measure":"frost","concept":"burst","params":{"radius":4}}
            ],
            "channels": [{"from":"src","to":"dst","weight":1.0,"bandwidth":10.0}]
        })";
        const char* nestedGraphDoc = R"({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "sub_src": {
                    "nodes": [{"name":"in_f","measure":"fire"}]
                },
                "sub_dst": {
                    "nodes": [{"name":"out_b","measure":"frost","concept":"burst","params":{"radius":5}}]
                }
            },
            "instances": [{"graph":"sub_src","name":"a"},{"graph":"sub_dst","name":"b"}],
            "channels": [{"from":{"instance":"a","node":"in_f"},"to":{"instance":"b","node":"out_b"},"weight":1.0,"bandwidth":8.0}]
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
            OgmrGraphBuilder gbFlat = nullptr;
            OgmrGraph gFlat = nullptr;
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
                if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderCreate(lex, &gbFlat);
                if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderLoadJson(gbFlat, 0u, nullptr, sv(flatGraphDoc), nullptr);
                if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderBuild(gbFlat, &gFlat);
                if (st == OGMR_STATUS_OK) st = ogmrGraphDumpJson(gFlat, collectStringSink, &sinkBuf);
                if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderCreate(lex, &gb);
                if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(nestedGraphDoc), nullptr);
                if (st == OGMR_STATUS_OK) st = ogmrGraphBuilderBuild(gb, &g);
                EXPECT_EQ(noGlobalNew.violations(), 0u);
            }

            ogmrGraphRelease(g);
            ogmrGraphBuilderRelease(gb);
            ogmrGraphRelease(gFlat);
            ogmrGraphBuilderRelease(gbFlat);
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
    const auto vecDirOpt = ogmr_test::resolveVectorsDir();
    if (!vecDirOpt) {
        if (ogmr_test::isVectorsRequired()) {
            FAIL() << "OGMR_REQUIRE_VECTORS is set, but no vectors directory is configured "
                   << "(set OGMR_VECTORS_DIR, OGMR_SPEC_DIR, or pass -DOGMR_VECTORS_DIR=...).";
        }
        GTEST_SKIP() << "Conformance vectors directory not configured "
                     << "(set OGMR_VECTORS_DIR, OGMR_SPEC_DIR, or pass -DOGMR_VECTORS_DIR=...).";
    }
    const std::filesystem::path vecDir = *vecDirOpt;
    ASSERT_TRUE(std::filesystem::is_directory(vecDir))
        << "Conformance vectors directory does not exist: " << ogmr_test::pathToUtf8String(vecDir)
        << " (set OGMR_VECTORS_DIR or pass -DOGMR_VECTORS_DIR=...).";

    // =====================================================================
    // Part A: All 18 Lexicon Conformance Vectors (spec/vectors/lexicon.json)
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
        EXPECT_EQ(validArr->arr.size(), 8u);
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

        // 8 Valid Lexicon Vectors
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
    // Part B: All 27 Unified Graph Conformance Vectors (spec/vectors/graph.json)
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
        EXPECT_EQ(validArr->arr.size(), 12u);
        EXPECT_EQ(invalidArr->arr.size(), 15u);

        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrAdapter noopAdp = nullptr;
        ASSERT_EQ(buildAdapter(ctx, AdapterHooks{}, &noopAdp), OGMR_STATUS_OK);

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

        auto parseStatusName = [](std::string_view s) -> OgmrStatus {
            if (s == "OK") return OGMR_STATUS_OK;
            if (s == "INVALID_ARGUMENT") return OGMR_STATUS_INVALID_ARGUMENT;
            if (s == "INVALID_STATE") return OGMR_STATUS_INVALID_STATE;
            if (s == "VALIDATION_FAILED") return OGMR_STATUS_VALIDATION_FAILED;
            if (s == "ALREADY_EXISTS") return OGMR_STATUS_ALREADY_EXISTS;
            if (s == "REENTRANT_CALL") return OGMR_STATUS_REENTRANT_CALL;
            if (s == "NOT_FOUND") return OGMR_STATUS_NOT_FOUND;
            if (s == "OUT_OF_MEMORY") return OGMR_STATUS_OUT_OF_MEMORY;
            ADD_FAILURE() << "Unknown OgmrStatus name: " << s;
            return OGMR_STATUS_FORCE32;
        };

        auto parseJsonErrorName = [](std::string_view s) -> OgmrJsonErrorCode {
            if (s == "NONE") return OGMR_JSON_ERROR_NONE;
            if (s == "SYNTAX") return OGMR_JSON_ERROR_SYNTAX;
            if (s == "SCHEMA_TYPE") return OGMR_JSON_ERROR_SCHEMA_TYPE;
            if (s == "MISSING_FIELD") return OGMR_JSON_ERROR_MISSING_FIELD;
            if (s == "UNKNOWN_FIELD") return OGMR_JSON_ERROR_UNKNOWN_FIELD;
            if (s == "UNRESOLVED_REF") return OGMR_JSON_ERROR_UNRESOLVED_REF;
            if (s == "DUPLICATE_NAME") return OGMR_JSON_ERROR_DUPLICATE_NAME;
            if (s == "VALUE_OUT_OF_RANGE") return OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE;
            if (s == "VALIDATION_FAILED") return OGMR_JSON_ERROR_VALIDATION_FAILED;
            ADD_FAILURE() << "Unknown OgmrJsonErrorCode name: " << s;
            return OGMR_JSON_ERROR_FORCE32;
        };

        auto parseValidationErrorName = [](std::string_view s) -> OgmrValidationErrorCode {
            if (s == "NONE") return OGMR_VALIDATION_ERROR_NONE;
            if (s == "ARBITRAGE_CYCLE") return OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE;
            if (s == "EMPTY_GRAPH") return OGMR_VALIDATION_ERROR_EMPTY_GRAPH;
            if (s == "EXIT_WEIGHT_OVERFLOW") return OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW;
            if (s == "ZERO_LATENCY_CYCLE") return OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE;
            if (s == "UNREACHABLE_CONVERSION") return OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION;
            if (s == "UNALLOWED_MEASURE") return OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE;
            if (s == "UNRESOLVED_MEASURE") return OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE;
            if (s == "INVALID_PARAM_COUNT") return OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT;
            if (s == "INVALID_EXIT_KIND") return OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND;
            if (s == "UNRESOLVED_CONCEPT") return OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT;
            ADD_FAILURE() << "Unknown OgmrValidationErrorCode name: " << s;
            return OGMR_VALIDATION_ERROR_FORCE32;
        };

        // 12 Valid Unified Graph Vectors
        for (const auto& vec : validArr->arr) {
            const std::string& vName = vec.field("name")->sVal;
            SCOPED_TRACE("GraphValid:" + vName);

            const std::string& lexId = vec.field("lexiconId")->sVal;
            ASSERT_NE(lexMap.find(lexId), lexMap.end()) << "Unknown lexiconId: " << lexId;
            OgmrLexicon lex = lexMap.at(lexId);
            const JsonVal& gNode = *vec.field("graph");
            const JsonVal& exp = *vec.field("expected");

            OgmrGraphBuilder gb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
            OgmrJsonError err{};
            ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(gNode.rawSlice(text)), &err), OGMR_STATUS_OK)
                << "json err=" << err.code;
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gb);

            const bool wantExec = exp.field("executable")->bVal;
            EXPECT_EQ(ogmrGraphGetNodeCount(g), static_cast<uint32_t>(exp.field("nodeCount")->nVal));
            EXPECT_EQ(ogmrGraphGetChannelCount(g), static_cast<uint32_t>(exp.field("channelCount")->nVal));
            EXPECT_EQ(ogmrGraphGetEntryCount(g), static_cast<uint32_t>(exp.field("entryCount")->nVal));
            EXPECT_EQ(ogmrGraphGetInstanceCount(g), static_cast<uint32_t>(exp.field("instanceCount")->nVal));

            if (const JsonVal* expIn = vec.field("expectedInEntries")) {
                ASSERT_EQ(ogmrGraphGetEntryCount(g), static_cast<uint32_t>(expIn->arr.size()));
                for (uint32_t i = 0u; i < expIn->arr.size(); ++i) {
                    OgmrGraphEntryInfo ei{};
                    ASSERT_EQ(ogmrGraphGetEntryAt(g, i, &ei), OGMR_STATUS_OK);
                    OgmrMeasureId wantM = 0;
                    ASSERT_EQ(ogmrLexiconFindMeasure(lex, sv(expIn->arr[i].field("measure")->sVal), &wantM),
                              OGMR_STATUS_OK);
                    EXPECT_EQ(ei.measureId, wantM);
                    checkTopoBw(ei.topologyBandwidth, *expIn->arr[i].field("topologyBandwidth"));
                }
            }

            if (const JsonVal* expOut = vec.field("expectedOutNodes")) {
                if (wantExec) {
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
                } else {
                    // 0-entry reusable subgraph: Core IR is omitted; verify authored concept nodes & clamped params
                    std::vector<OgmrNodeInfo> outs;
                    const uint32_t nCnt = ogmrGraphGetNodeCount(g);
                    for (uint32_t i = 0u; i < nCnt; ++i) {
                        OgmrNodeInfo ni{};
                        ASSERT_EQ(ogmrGraphGetNodeAt(g, i, &ni), OGMR_STATUS_OK);
                        if (ni.conceptId != OGMR_CONCEPT_ID_NONE) outs.push_back(ni);
                    }
                    ASSERT_EQ(outs.size(), expOut->arr.size());
                    for (size_t i = 0u; i < expOut->arr.size(); ++i) {
                        const auto& want = expOut->arr[i];
                        OgmrMeasureId wantM = 0;
                        OgmrConceptId wantC = 0;
                        ASSERT_EQ(ogmrLexiconFindMeasure(lex, sv(want.field("measure")->sVal), &wantM), OGMR_STATUS_OK);
                        ASSERT_EQ(ogmrLexiconFindConcept(lex, sv(want.field("concept")->sVal), &wantC), OGMR_STATUS_OK);
                        EXPECT_EQ(outs[i].measureId, wantM);
                        EXPECT_EQ(outs[i].conceptId, wantC);
                        OgmrConceptInfo ci{};
                        ASSERT_EQ(ogmrLexiconGetConceptInfo(lex, wantC, &ci), OGMR_STATUS_OK);
                        const auto& wantParams = want.field("clampedParams")->arr;
                        ASSERT_EQ(outs[i].paramCount, static_cast<uint32_t>(wantParams.size()));
                        for (size_t pi = 0u; pi < wantParams.size(); ++pi) {
                            const double clamped = std::clamp(
                                outs[i].params[pi], ci.params[pi].range.min, ci.params[pi].range.max);
                            EXPECT_NEAR(clamped, wantParams[pi].nVal, 1e-12);
                        }
                    }
                }
            }

            // Verify ogmrExecutionCreate matches executable flag
            OgmrExecution exec = reinterpret_cast<OgmrExecution>(0x1);
            const OgmrStatus execSt = ogmrExecutionCreate(g, noopAdp, nullptr, &exec);
            if (wantExec) {
                EXPECT_EQ(execSt, OGMR_STATUS_OK);
                EXPECT_NE(exec, nullptr);
                ogmrExecutionRelease(exec);
            } else {
                EXPECT_EQ(execSt, OGMR_STATUS_VALIDATION_FAILED);
                EXPECT_EQ(exec, nullptr);
            }

            ogmrGraphRelease(g);
        }

        // 15 Invalid Unified Graph Vectors
        for (const auto& vec : invalidArr->arr) {
            const std::string& vName = vec.field("name")->sVal;
            SCOPED_TRACE("GraphInvalid:" + vName);

            const std::string& lexId = vec.field("lexiconId")->sVal;
            ASSERT_NE(lexMap.find(lexId), lexMap.end()) << "Unknown lexiconId: " << lexId;
            OgmrLexicon lex = lexMap.at(lexId);
            const JsonVal& gNode = *vec.field("graph");
            const std::string& expectStage = vec.field("expectStage")->sVal;
            const OgmrStatus expectStatus = parseStatusName(vec.field("expectStatus")->sVal);

            OgmrGraphBuilder gb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
            OgmrJsonError err{};
            const OgmrStatus loadSt = ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(gNode.rawSlice(text)), &err);

            if (expectStage == "LOAD") {
                EXPECT_EQ(loadSt, expectStatus);
                if (const JsonVal* jCodeVal = vec.field("expectJsonError")) {
                    EXPECT_EQ(err.code, parseJsonErrorName(jCodeVal->sVal));
                }
                if (const JsonVal* vCodeVal = vec.field("expectValidationError")) {
                    OgmrValidationError verr{};
                    ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &verr), OGMR_STATUS_OK);
                    EXPECT_EQ(verr.code, parseValidationErrorName(vCodeVal->sVal));
                }
            } else {
                ASSERT_EQ(expectStage, "EXECUTION_CREATE");
                ASSERT_EQ(loadSt, OGMR_STATUS_OK) << "json err=" << err.code;
                OgmrGraph g = nullptr;
                ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrGraphGetEntryCount(g), 0u);
                OgmrExecution exec = reinterpret_cast<OgmrExecution>(0x1);
                EXPECT_EQ(ogmrExecutionCreate(g, noopAdp, nullptr, &exec), expectStatus);
                EXPECT_EQ(exec, nullptr);
                ogmrGraphRelease(g);
            }

            ogmrGraphBuilderRelease(gb);
        }

        ogmrAdapterRelease(noopAdp);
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

    // 2. ogmrGraphBuilderLoadJson: hostile allocator drops caller's last ref to graphs[0].graph on first alloc.
    OgmrGraph extGraph = nullptr;
    {
        const char* subJson = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": [
                {"name": "entry", "measure": "mana"},
                {"name": "act", "measure": "fire", "concept": "flare"}
            ],
            "channels": [{"from": "entry", "to": "act", "weight": 1.0, "bandwidth": 12.0}]
        })";
        OgmrGraphBuilder gbSub = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(childLex, &gbSub), OGMR_STATUS_OK);
        OgmrJsonError err{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gbSub, 0u, nullptr, sv(subJson), &err), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gbSub, &extGraph), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gbSub);
    }

    {
        const char* graphJson = R"({
            "format": "ogmr-graph/1.0.0",
            "instances": [{"graph": "ext", "name": "inst0"}]
        })";
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(childLex, &gb), OGMR_STATUS_OK);

        const OgmrNamedGraph graphSpan[1] = {{sv("ext"), extGraph}};
        hostile.fired = false;
        hostile.onFirstAlloc = [&]() {
            OgmrGraph dropMe = extGraph;
            extGraph = nullptr;
            ogmrGraphRelease(dropMe);
        };
        hostile.armed = true;

        OgmrJsonError err{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 1u, graphSpan, sv(graphJson), &err), OGMR_STATUS_OK);
        EXPECT_TRUE(hostile.fired);
        EXPECT_EQ(extGraph, nullptr);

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

    // 2. Unified GraphBuilder (flat): pre-populate valid graph, reject semantic-invalid JSONs atomically, rebuild original intact.
    {
        const char* goodFlatJson = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": [
                {"name": "src", "measure": "mana"},
                {"name": "dst", "measure": "fire", "concept": "bolt"}
            ],
            "channels": [{"from": "src", "to": "dst", "weight": 1.0, "bandwidth": 7.0}]
        })";
        const char* badWeightSumJson = R"({
            "format": "ogmr-graph/1.0.0",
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
            "format": "ogmr-graph/1.0.0",
            "nodes": [{"measure": "mana"}, {"measure": "ice"}],
            "channels": [{"from": 1, "to": 2, "weight": 1.0}]
        })";
        const char* badEmptyJson = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": []
        })";

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(validLex, &gb), OGMR_STATUS_OK);
        OgmrJsonError err{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(goodFlatJson), &err), OGMR_STATUS_OK);

        for (const char* badDoc : {badWeightSumJson, badUnreachableJson, badEmptyJson}) {
            err = OgmrJsonError{};
            EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(badDoc), &err), OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(err.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        }

        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetNodeCount(g), 2u);
        EXPECT_EQ(ogmrGraphGetChannelCount(g), 1u);
        ASSERT_EQ(ogmrGraphGetEntryCount(g), 1u);
        OgmrGraphEntryInfo ei{};
        ASSERT_EQ(ogmrGraphGetEntryAt(g, 0u, &ei), OGMR_STATUS_OK);
        EXPECT_NEAR(ei.topologyBandwidth, 7.0, 1e-12);
        ogmrGraphRelease(g);
        ogmrGraphBuilderRelease(gb);
    }

    // 3. Unified GraphBuilder (composed): pre-populate valid graph, reject empty/cyclic/weight-sum>1 graphs atomically, rebuild original intact.
    {
        const char* goodGraphJson = R"({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "s_in": {"nodes": [{"name": "i", "measure": "mana"}]},
                "s_out": {"nodes": [{"name": "o", "measure": "fire", "concept": "bolt"}]}
            },
            "instances": [{"graph": "s_in", "name": "a"}, {"graph": "s_out", "name": "b"}],
            "channels": [{"from": {"instance": "a", "node": "i"}, "to": {"instance": "b", "node": "o"}, "weight": 1.0, "bandwidth": 9.0}]
        })";
        const char* badCyclicSubgraphJson = R"({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "a": {"nodes": [{"measure": "mana"}], "instances": [{"graph": "b"}]},
                "b": {"nodes": [{"measure": "mana"}], "instances": [{"graph": "a"}]}
            },
            "instances": [{"graph": "a"}]
        })";
        const char* badWeightGraphJson = R"({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "s_in": {"nodes": [{"name": "i", "measure": "mana"}]},
                "s_out": {"nodes": [{"name": "o", "measure": "fire", "concept": "bolt"}]}
            },
            "instances": [
                {"graph": "s_in", "name": "a"},
                {"graph": "s_out", "name": "b"},
                {"graph": "s_out", "name": "c"}
            ],
            "channels": [
                {"from": {"instance": "a", "node": "i"}, "to": {"instance": "b", "node": "o"}, "weight": 0.7},
                {"from": {"instance": "a", "node": "i"}, "to": {"instance": "c", "node": "o"}, "weight": 0.7}
            ]
        })";

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(validLex, &gb), OGMR_STATUS_OK);
        OgmrJsonError err{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(goodGraphJson), &err), OGMR_STATUS_OK);

        for (const char* badDoc : {badCyclicSubgraphJson, badWeightGraphJson}) {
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

TEST(CApiV1, GraphLoadJsonExternalNamedGraphLocalNodeNamesAndIntegralRefs) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    const char* lexJson = R"({
        "format": "ogmr-lexicon/1.0.0",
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
    const std::string srcSubJson =
        "{\"format\":\"ogmr-graph/1.0.0\","
        "\"nodes\":[{\"name\":\"src_\xCE\xB1\",\"measure\":\"mana\"}]}";
    const std::string dstSubJson =
        "{\"format\":\"ogmr-graph/1.0.0\","
        "\"nodes\":[{\"name\":\"dst_\xC3\xA9\",\"measure\":\"fire\",\"concept\":\"beam\"}]}";

    OgmrGraph extSrc = nullptr, extDst = nullptr;
    {
        OgmrGraphBuilder gbSub = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbSub), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gbSub, 0u, nullptr, sv(srcSubJson), &err), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gbSub, &extSrc), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gbSub, 0u, nullptr, sv(dstSubJson), &err), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gbSub, &extDst), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gbSub);
    }

    // 1. External OgmrNamedGraph[] resolves symbolic UTF-8 node names identically to inline subgraphs.
    const std::string extGraphJson =
        "{\"format\":\"ogmr-graph/1.0.0\","
        "\"instances\":[{\"graph\":\"ext_src\",\"name\":\"i_src\"},"
        "{\"graph\":\"ext_dst\",\"name\":\"i_dst\"}],"
        "\"channels\":[{\"from\":{\"instance\":\"i_src\",\"node\":\"src_\xCE\xB1\"},"
        "\"to\":{\"instance\":\"i_dst\",\"node\":\"dst_\xC3\xA9\"},\"weight\":1.0,\"bandwidth\":12.0}]}";
    const std::string inlineGraphJson =
        "{\"format\":\"ogmr-graph/1.0.0\","
        "\"subgraphs\":{\"ext_src\":" + srcSubJson + ",\"ext_dst\":" + dstSubJson + "},"
        "\"instances\":[{\"graph\":\"ext_src\",\"name\":\"i_src\"},"
        "{\"graph\":\"ext_dst\",\"name\":\"i_dst\"}],"
        "\"channels\":[{\"from\":{\"instance\":\"i_src\",\"node\":\"src_\xCE\xB1\"},"
        "\"to\":{\"instance\":\"i_dst\",\"node\":\"dst_\xC3\xA9\"},\"weight\":1.0,\"bandwidth\":12.0}]}";

    const OgmrNamedGraph namedGraphs[2] = {{sv("ext_src"), extSrc}, {sv("ext_dst"), extDst}};
    OgmrGraph gExt = nullptr, gInline = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 2u, namedGraphs, sv(extGraphJson), &err), OGMR_STATUS_OK);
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
        const char* flatIntegralFloat = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": [{"measure": "mana"}, {"measure": "fire", "concept": "beam"}],
            "channels": [{"from": 1.0, "to": 2.0, "weight": 1.0}]
        })";
        const char* flatFracFloat = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": [{"measure": "mana"}, {"measure": "fire", "concept": "beam"}],
            "channels": [{"from": 1.5, "to": 2.0, "weight": 1.0}]
        })";
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(flatIntegralFloat), &err), OGMR_STATUS_OK);
        err = OgmrJsonError{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(flatFracFloat), &err), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(err.code, OGMR_JSON_ERROR_SCHEMA_TYPE);
        ogmrGraphBuilderRelease(gb);
    }
    {
        const char* graphIntegralFloat = R"({
            "format": "ogmr-graph/1.0.0",
            "instances": [{"graph": "ext_src"}, {"graph": "ext_dst"}],
            "channels": [{"from": {"instance": 1.0, "node": 1.0}, "to": {"instance": 2.0, "node": 1.0}, "weight": 1.0}]
        })";
        const char* graphFracInst = R"({
            "format": "ogmr-graph/1.0.0",
            "instances": [{"graph": "ext_src"}, {"graph": "ext_dst"}],
            "channels": [{"from": {"instance": 1.5, "node": 1.0}, "to": {"instance": 2.0, "node": 1.0}, "weight": 1.0}]
        })";
        const char* graphFracNode = R"({
            "format": "ogmr-graph/1.0.0",
            "instances": [{"graph": "ext_src"}, {"graph": "ext_dst"}],
            "channels": [{"from": {"instance": 1.0, "node": 1.0}, "to": {"instance": 2.0, "node": 1.5}, "weight": 1.0}]
        })";
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 2u, namedGraphs, sv(graphIntegralFloat), &err), OGMR_STATUS_OK);
        OgmrGraph gFloat = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gFloat), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetEntryCount(gFloat), 1u);
        ogmrGraphRelease(gFloat);

        for (const char* badDoc : {graphFracInst, graphFracNode}) {
            err = OgmrJsonError{};
            EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 2u, namedGraphs, sv(badDoc), &err),
                      OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(err.code, OGMR_JSON_ERROR_SCHEMA_TYPE);
        }
        ogmrGraphBuilderRelease(gb);
    }

    ogmrGraphRelease(gInline);
    ogmrGraphRelease(gExt);
    ogmrGraphRelease(extDst);
    ogmrGraphRelease(extSrc);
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

    // 1. Direct GraphBuilder: bandwidth == 0.0 -> +INFINITY; < 0.0, -Inf, NaN -> INVALID_ARGUMENT
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);

    for (double badBw : {-0.001, -1.0, -kInf, std::numeric_limits<double>::quiet_NaN()}) {
        OgmrChannelDesc badCh{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, badBw};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badCh), OGMR_STATUS_INVALID_ARGUMENT);
    }
    OgmrChannelDesc zeroCh{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &zeroCh), OGMR_STATUS_OK);

    OgmrGraph directG = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &directG), OGMR_STATUS_OK);
    OgmrChannelInfo ci{};
    ASSERT_EQ(ogmrGraphGetChannelAt(directG, 0u, &ci), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ci.bandwidth) && ci.bandwidth > 0.0);

    OgmrGraphEntryInfo ge{};
    ASSERT_EQ(ogmrGraphGetEntryAt(directG, 0u, &ge), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ge.topologyBandwidth) && ge.topologyBandwidth > 0.0);

    // DumpJson -> LoadJson round-trip preserves +INFINITY lowering
    std::string dumpedGraph;
    ASSERT_EQ(ogmrGraphDumpJson(directG, collectStringSink, &dumpedGraph), OGMR_STATUS_OK);
    OgmrJsonError jErr{};
    ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(dumpedGraph), &jErr), OGMR_STATUS_OK);
    OgmrGraph graphRt = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graphRt), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphGetChannelAt(graphRt, 0u, &ci), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ci.bandwidth) && ci.bandwidth > 0.0);
    ogmrGraphRelease(graphRt);

    // 2. Composed GraphBuilder: inter-instance bandwidth == 0.0 -> +INFINITY; < 0.0, -Inf, NaN -> INVALID_ARGUMENT
    OgmrGraph subSrc = nullptr, subDst = nullptr;
    ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &subSrc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &subDst), OGMR_STATUS_OK);

    ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
    OgmrInstanceId iSrc = 0, iDst = 0;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subSrc, &iSrc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subDst, &iDst), OGMR_STATUS_OK);
    OgmrNodeId uSrc = 0, uDst = 0;
    ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, iSrc, 1u, &uSrc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, iDst, 1u, &uDst), OGMR_STATUS_OK);
    for (double badBw : {-0.001, -5.0, -kInf, std::numeric_limits<double>::quiet_NaN()}) {
        OgmrChannelDesc badGch{uSrc, uDst, OGMR_EXIT_KIND_NONE, 1.0, badBw};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badGch), OGMR_STATUS_INVALID_ARGUMENT);
    }
    OgmrChannelDesc zeroGch{uSrc, uDst, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &zeroGch), OGMR_STATUS_OK);
    OgmrGraph compG = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &compG), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphGetEntryAt(compG, 0u, &ge), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ge.topologyBandwidth) && ge.topologyBandwidth > 0.0);

    // 3. JSON LoadJson: bandwidth == 0 -> +INFINITY; bandwidth < 0 -> VALUE_OUT_OF_RANGE
    const char* flatZeroJson = R"({
        "format": "ogmr-graph/1.0.0",
        "nodes": [{"measure": "mana"}, {"concept": "cast"}],
        "channels": [{"from": 1, "to": 2, "weight": 1.0, "bandwidth": 0}]
    })";
    const char* flatNegJson = R"({
        "format": "ogmr-graph/1.0.0",
        "nodes": [{"measure": "mana"}, {"concept": "cast"}],
        "channels": [{"from": 1, "to": 2, "weight": 1.0, "bandwidth": -0.5}]
    })";
    ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(flatZeroJson), &jErr), OGMR_STATUS_OK);
    OgmrGraph gFlatJsonZero = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gFlatJsonZero), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphGetChannelAt(gFlatJsonZero, 0u, &ci), OGMR_STATUS_OK);
    EXPECT_TRUE(std::isinf(ci.bandwidth) && ci.bandwidth > 0.0);
    ogmrGraphRelease(gFlatJsonZero);

    jErr = OgmrJsonError{};
    EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(flatNegJson), &jErr), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE);

    const char* graphZeroJson = R"({
        "format": "ogmr-graph/1.0.0",
        "subgraphs": {
            "s": {"nodes": [{"measure": "mana"}]},
            "d": {"nodes": [{"concept": "cast"}]}
        },
        "instances": [{"graph": "s"}, {"graph": "d"}],
        "channels": [{"from": {"instance": 1, "node": 1}, "to": {"instance": 2, "node": 1}, "weight": 1.0, "bandwidth": 0}]
    })";
    const char* graphNegJson = R"({
        "format": "ogmr-graph/1.0.0",
        "subgraphs": {
            "s": {"nodes": [{"measure": "mana"}]},
            "d": {"nodes": [{"concept": "cast"}]}
        },
        "instances": [{"graph": "s"}, {"graph": "d"}],
        "channels": [{"from": {"instance": 1, "node": 1}, "to": {"instance": 2, "node": 1}, "weight": 1.0, "bandwidth": -2}]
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
    ogmrGraphRelease(subDst);
    ogmrGraphRelease(subSrc);
    ogmrGraphRelease(directG);
    ogmrGraphBuilderRelease(gb);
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
        if (omit != 0) { ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(ab, noopStepIn), OGMR_STATUS_OK); }
        if (omit != 1) { ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(ab, noopOpenOut), OGMR_STATUS_OK); }
        if (omit != 2) { ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(ab, noopStepPulse), OGMR_STATUS_OK); }
        if (omit != 3) { ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(ab, noopStepStream), OGMR_STATUS_OK); }
        if (omit != 4) { ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(ab, noopCloseOut), OGMR_STATUS_OK); }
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

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc ch{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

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
        OgmrGraphBuilder gb = nullptr;
        EXPECT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nLif = 0, nA = 0, nB = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, 10.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cA, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dB{0u, cB, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
        if (withLif) { EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dLif, &nLif), OGMR_STATUS_OK); }
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &nA), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dB, &nB), OGMR_STATUS_OK);
        if (withLif) {
            OgmrChannelDesc e1{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e2{nLif, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
        } else {
            OgmrChannelDesc e1{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
        }
        OgmrChannelDesc eRest{nA, nB, OGMR_EXIT_KIND_REST, 1.0, kInf};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &eRest), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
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
                std::vector<OgmrDiagnosticCode> diags{};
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
                std::vector<OgmrDiagnosticCode> diags{};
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
            std::string aCloseOutLoc{};
            OgmrFlowKind bFlowKind = OGMR_FLOW_KIND_CONTINUOUS;
            int bPulseSteps = 0;
            int bStreamSteps = 0;
            double bAbsorbed = 0.0;
            std::string bInLoc{};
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
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nLif = 0, nA = 0, nB = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, 10.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cA, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dB{0u, cB, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dLif, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &nA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dB, &nB), OGMR_STATUS_OK);
        OgmrChannelDesc e1{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{nLif, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{nA, nB, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gPulse), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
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
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nA = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cA, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &nA), OGMR_STATUS_OK);
        // Weight 0.5 routes 50% to A and 50% to continuous OUT(NONE)
        OgmrChannelDesc e1{nIn, nA, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
        OgmrGraph gCancel = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gCancel), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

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

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(outLex, &gb), OGMR_STATUS_OK);
        OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, 10.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{0u, cid, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dLif, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &outGraph), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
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
    // Part A: Cross-Context JSON string-sink isolation (LexiconDumpJson & GraphDumpJson)
    {
        TrackingAllocator taA, taB;
        OgmrAllocator vtA = taA.vtable(), vtB = taB.vtable();
        OgmrContextDesc cdA{&vtA, 128u, 0.0}, cdB{&vtB, 128u, 0.0};
        OgmrContext ctxA = nullptr, ctxB = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdA, &ctxA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrContextCreate(&cdB, &ctxB), OGMR_STATUS_OK);

        auto buildSimple = [](OgmrContext ctx, OgmrLexicon* outLex, OgmrGraph* outGraph) {
            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m = 0;
            OgmrConceptId c = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
            OgmrConceptDesc cdesc{sv("c"), 1u, 0u, &m, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &c), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, outLex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrGraphBuilder gb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(*outLex, &gb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, nOut = 0;
            OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc ch{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
            if (outGraph) { ASSERT_EQ(ogmrGraphBuilderBuild(gb, outGraph), OGMR_STATUS_OK); }
            ogmrGraphBuilderRelease(gb);
        };

        OgmrLexicon lexA = nullptr, lexB = nullptr;
        OgmrGraph gA = nullptr, gB = nullptr;
        buildSimple(ctxA, &lexA, &gA);
        buildSimple(ctxB, &lexB, &gB);

        struct SinkProbe {
            OgmrLexicon lexB = nullptr;
            OgmrGraph gB = nullptr;
            OgmrInChannelContext liveTokenA = nullptr;
            uint32_t lexSinkCalls = 0u;
            uint32_t graphSinkCalls = 0u;
            double outBudget = 0.0;
            std::string outSeenInLocus{};
            uint32_t diagCount = 0u;
        } probe{lexB, gB};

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
            auto graphSink = [](void* sud, OgmrStringView) {
                auto* sp = static_cast<SinkProbe*>(sud);
                ++sp->graphSinkCalls;
                const char bad[] = "tampered2";
                EXPECT_EQ(ogmrInChannelContextSupply(sp->liveTokenA, 3.0), OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrInChannelContextSetOutLocus(sp->liveTokenA, OgmrBytesView{bad, sizeof(bad) - 1u}),
                          OGMR_STATUS_INVALID_ARGUMENT);
                EXPECT_EQ(ogmrInChannelContextClose(sp->liveTokenA), OGMR_STATUS_INVALID_ARGUMENT);
            };
            EXPECT_EQ(ogmrLexiconDumpJson(p->lexB, lexSink, p), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphDumpJson(p->gB, graphSink, p), OGMR_STATUS_OK);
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
        EXPECT_GT(probe.graphSinkCalls, 0u);
        EXPECT_DOUBLE_EQ(probe.outBudget, 10.0);
        EXPECT_EQ(probe.outSeenInLocus, "goodA");
        EXPECT_EQ(probe.diagCount, 0u);

        ogmrExecutionRelease(execA);
        ogmrAdapterRelease(adpA);
        ogmrGraphRelease(gA);
        ogmrGraphRelease(gB);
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

            OgmrGraphBuilder gb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(*outLex, &gb), OGMR_STATUS_OK);
            OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
            OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dLif{m, OGMR_CONCEPT_ID_NONE, 10.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn2), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
            OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
            OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e3), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderBuild(gb, outGraph), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gb);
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

/* ========================================================================= */
/* OgmrDiagnostic.sourceTag & OgmrInChannelOpenInfo.{entryIndex,entryCount}  */
/* ========================================================================= */

TEST(CApiV1, DiagnosticSourceTagAndInChannelEntryIndices) {
    constexpr uint64_t kNonZeroTag = 0xCAFEBABE12345678ull;

    // Part A: 3-entry multi-entry graph verifying canonical entryIndex/entryCount
    // and sourceTag propagation across IN open + 4 channel-scoped diagnostics
    // (BANDWIDTH_CLAMPED, SUPPLIED_CLAMPED, CONSUMED_CLAMPED, MATCH_GAIN_CLAMPED),
    // plus zero sourceTag propagation.
    {
        TrackingAllocator ta;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cd{&vt, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0, mC = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mA"), &mA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mB"), &mB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mC"), &mC), OGMR_STATUS_OK);

        const OgmrMeasureId allMeasures[3] = {mA, mB, mC};
        OgmrConceptDesc cEmitDesc{sv("emit"), 3u, 0u, allMeasures, nullptr};
        OgmrConceptId cEmit = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cEmitDesc, &cEmit), OGMR_STATUS_OK);

        OgmrConceptId cMatchSink = 0;
        ASSERT_EQ(addSimpleConcept(lb, "match_sink", mA, &cMatchSink), OGMR_STATUS_OK);

        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc dInA{mA, 0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOutA{mA, cEmit, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dSinkA{mA, cMatchSink, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dInB{mB, 0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOutB{mB, cEmit, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dInC{mC, 0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOutC{mC, cEmit, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nInA = 0, nOutA = 0, nSinkA = 0, nInB = 0, nOutB = 0, nInC = 0, nOutC = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInA, &nInA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOutA, &nOutA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dSinkA, &nSinkA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInB, &nInB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOutB, &nOutB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInC, &nInC), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOutC, &nOutC), OGMR_STATUS_OK);

        OgmrChannelDesc chA{nInA, nOutA, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        OgmrChannelDesc chMatch{nOutA, nSinkA, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc chB{nInB, nOutB, OGMR_EXIT_KIND_NONE, 1.0, 20.0};
        OgmrChannelDesc chC{nInC, nOutC, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &chA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &chMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &chB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &chC), OGMR_STATUS_OK);

        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

        ASSERT_EQ(ogmrGraphGetEntryCount(g), 3u);
        std::vector<OgmrGraphEntryInfo> expectedEntries(3u);
        for (uint32_t i = 0u; i < 3u; ++i) {
            ASSERT_EQ(ogmrGraphGetEntryAt(g, i, &expectedEntries[i]), OGMR_STATUS_OK);
        }

        struct OpenRec {
            uint32_t entryIndex = 0u;
            uint32_t entryCount = 0u;
            OgmrMeasureId measureId = 0u;
            double topologyBandwidth = 0.0;
            uint64_t sourceTag = 0u;
        };
        struct World {
            OgmrMeasureId mA = 0u;
            OgmrMeasureId mB = 0u;
            OgmrMeasureId mC = 0u;
            OgmrConceptId cEmit = 0u;
            OgmrConceptId cMatchSink = 0u;
            std::vector<OpenRec> inOpens;
            std::vector<OgmrDiagnostic> diags;
        };

        AdapterHooks hooks{};
        hooks.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext oc) {
            auto* w = static_cast<World*>(ud);
            w->inOpens.push_back(OpenRec{
                info->entryIndex, info->entryCount, info->measureId,
                info->topologyBandwidth, info->sourceTag
            });
            if (info->measureId == w->mB) {
                // Trigger BANDWIDTH_CLAMPED (-3.0 -> 0.0), making budget 0.0 on step.
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, -3.0), OGMR_STATUS_OK);
            }
        };
        hooks.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
            auto* w = static_cast<World*>(ud);
            if (info->measureId == w->mA) {
                EXPECT_EQ(ogmrInChannelContextSupply(ic, 5.0), OGMR_STATUS_OK);
            } else if (info->measureId == w->mB) {
                // Budget is 0.0 -> triggers SUPPLIED_CLAMPED (4.0 -> 0.0).
                EXPECT_EQ(ogmrInChannelContextSupply(ic, 4.0), OGMR_STATUS_OK);
            } else if (info->measureId == w->mC) {
                EXPECT_EQ(ogmrInChannelContextSupply(ic, 1.0), OGMR_STATUS_OK);
            }
            EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
        };
        hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
            auto* w = static_cast<World*>(ud);
            if (info->conceptId == w->cEmit && info->measureId == w->mA && oc) {
                // Triggers CONSUMED_CLAMPED and MATCH_GAIN_CLAMPED.
                EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget + 10.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextAddMatch(oc, OgmrBytesView{nullptr, 0u}, 1.5), OGMR_STATUS_OK);
            } else if (oc) {
                EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
            }
        };
        hooks.diagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            auto* w = static_cast<World*>(ud);
            w->diags.push_back(*diag);
        };

        OgmrAdapter adapter = nullptr;
        ASSERT_EQ(buildAdapter(ctx, hooks, &adapter), OGMR_STATUS_OK);

        // Run with non-zero 64-bit sourceTag.
        {
            World w{mA, mB, mC, cEmit, cMatchSink, {}, {}};
            OgmrExecutionDesc ed{
                OgmrBytesView{nullptr, 0u},
                kNonZeroTag,
                OGMR_STEP_MODE_EXACT_SUBSTEP
            };
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adapter, &ed, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);

            ASSERT_EQ(w.inOpens.size(), 3u);
            for (uint32_t i = 0u; i < 3u; ++i) {
                EXPECT_EQ(w.inOpens[i].entryIndex, i);
                EXPECT_EQ(w.inOpens[i].entryCount, 3u);
                EXPECT_EQ(w.inOpens[i].measureId, expectedEntries[i].measureId);
                EXPECT_EQ(w.inOpens[i].topologyBandwidth, expectedEntries[i].topologyBandwidth);
                EXPECT_EQ(w.inOpens[i].sourceTag, kNonZeroTag);
            }

            bool sawBw = false, sawSup = false, sawCons = false, sawMatch = false;
            for (const auto& d : w.diags) {
                EXPECT_EQ(d.sourceTag, kNonZeroTag);
                EXPECT_NE(d.channelId, OGMR_CHANNEL_ID_NONE);
                if (d.code == OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED) sawBw = true;
                if (d.code == OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED) sawSup = true;
                if (d.code == OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED) sawCons = true;
                if (d.code == OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED) sawMatch = true;
            }
            EXPECT_TRUE(sawBw);
            EXPECT_TRUE(sawSup);
            EXPECT_TRUE(sawCons);
            EXPECT_TRUE(sawMatch);

            ogmrExecutionRelease(exec);
        }

        // Run with sourceTag == 0 and verify 0 propagates cleanly.
        {
            World w{mA, mB, mC, cEmit, cMatchSink, {}, {}};
            OgmrExecutionDesc ed{
                OgmrBytesView{nullptr, 0u},
                0ull,
                OGMR_STEP_MODE_EXACT_SUBSTEP
            };
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adapter, &ed, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            ASSERT_EQ(w.inOpens.size(), 3u);
            for (uint32_t i = 0u; i < 3u; ++i) {
                EXPECT_EQ(w.inOpens[i].entryIndex, i);
                EXPECT_EQ(w.inOpens[i].entryCount, 3u);
                EXPECT_EQ(w.inOpens[i].sourceTag, 0ull);
            }
            ASSERT_FALSE(w.diags.empty());
            for (const auto& d : w.diags) {
                EXPECT_EQ(d.sourceTag, 0ull);
            }
            ogmrExecutionRelease(exec);
        }

        ogmrAdapterRelease(adapter);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean());
    }

    // Part B: Verify OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT carries execution sourceTag
    // and channelId == OGMR_CHANNEL_ID_NONE.
    {
        TrackingAllocator ta;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cd{&vt, 2u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("e"), &m), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc dInt{m, 0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nA = 0, nB = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInt, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInt, &nA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInt, &nB), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nA, nB, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        OgmrChannelDesc e2{nB, nA, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);

        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

        struct ActWorld {
            std::vector<OgmrDiagnostic> diags;
        } aw;

        AdapterHooks hooks{};
        hooks.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ic) {
            EXPECT_EQ(ogmrInChannelContextSupply(ic, 1.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
        };
        hooks.diagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            static_cast<ActWorld*>(ud)->diags.push_back(*diag);
        };

        OgmrAdapter adapter = nullptr;
        ASSERT_EQ(buildAdapter(ctx, hooks, &adapter), OGMR_STATUS_OK);

        OgmrExecutionDesc ed{
            OgmrBytesView{nullptr, 0u},
            kNonZeroTag,
            OGMR_STEP_MODE_EXACT_SUBSTEP
        };
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adapter, &ed, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &aw), OGMR_STATUS_OK);

        bool sawActLimit = false;
        for (const auto& d : aw.diags) {
            EXPECT_EQ(d.sourceTag, kNonZeroTag);
            if (d.code == OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT) {
                sawActLimit = true;
                EXPECT_EQ(d.channelId, OGMR_CHANNEL_ID_NONE);
            }
        }
        EXPECT_TRUE(sawActLimit);

        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adapter);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean());
    }
}

/* ========================================================================= */
/* Tier-2 1-ULP Downward Weight Projection & Genuine Overflow Rejection      */
/* ========================================================================= */

TEST(CApiV1, ExitWeightOneUlpDownwardProjectionAndOverflow) {
    TrackingAllocator ta;
    OgmrAllocator vt = ta.vtable();
    OgmrContextDesc cd{&vt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("flux"), &m), OGMR_STATUS_OK);
    OgmrConceptId cSink = 0;
    ASSERT_EQ(addSimpleConcept(lb, "sink", m, &cSink), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    struct ExecWorld {
        double supply = 1.0;
        double consumed = 0.0;
        double unhandled = 0.0;
        size_t diagCount = 0u;
    };
    AdapterHooks hooks{};
    hooks.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ic) {
        auto* w = static_cast<ExecWorld*>(ud);
        EXPECT_EQ(ogmrInChannelContextSupply(ic, w->supply), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
    };
    hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
        auto* w = static_cast<ExecWorld*>(ud);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            w->unhandled += info->budget;
        } else if (oc) {
            EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
            w->consumed += info->budget;
        }
    };
    hooks.diagnostic = [](void* ud, const OgmrDiagnostic*) {
        ++static_cast<ExecWorld*>(ud)->diagCount;
    };
    OgmrAdapter adapter = nullptr;
    ASSERT_EQ(buildAdapter(ctx, hooks, &adapter), OGMR_STATUS_OK);

    auto runAndVerifyNonCreation = [&](OgmrGraph g, double supplyVal) {
        ExecWorld w{supplyVal, 0.0, 0.0, 0u};
        OgmrExecutionDesc ed{OgmrBytesView{nullptr, 0u}, 0ull, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adapter, &ed, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(w.diagCount, 0u);
        EXPECT_LE(w.consumed, supplyVal);
        EXPECT_GT(w.consumed, supplyVal * (1.0 - 1e-12));
        EXPECT_GE(w.unhandled, 0.0);
        EXPECT_LE(w.consumed + w.unhandled, supplyVal * (1.0 + 4e-15));
        EXPECT_NEAR(w.consumed + w.unhandled, supplyVal, 4e-15 * supplyVal);
        ogmrExecutionRelease(exec);
    };

    // Part A: 0.1 + 0.1 + 0.8 and 10 * 0.1 compile cleanly via unified GraphBuilder (direct, composed, LoadJson),
    // Graph.dumpJson preserves exact authored 0.1 losslessly, and execution strictly obeys non-creation.
    const std::vector<std::vector<double>> decimalCases = {
        {0.1, 0.1, 0.8},
        {0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1}
    };

    for (const auto& weights : decimalCases) {
        // 1) Direct GraphBuilder::Build + lossless Graph.dumpJson round-trip + execution
        OgmrGraphBuilder gbDirect = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbDirect), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, 0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dSink{m, cSink, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbDirect, &dIn, &nIn), OGMR_STATUS_OK);
        for (double w : weights) {
            OgmrNodeId nOut = 0;
            ASSERT_EQ(ogmrGraphBuilderAddNode(gbDirect, &dSink, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc ch{nIn, nOut, OGMR_EXIT_KIND_NONE, w, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gbDirect, &ch), OGMR_STATUS_OK);
        }

        OgmrGraph gDirect = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbDirect, &gDirect), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphGetChannelCount(gDirect), static_cast<uint32_t>(weights.size()));
        for (uint32_t i = 0u; i < static_cast<uint32_t>(weights.size()); ++i) {
            OgmrChannelInfo ci{};
            ASSERT_EQ(ogmrGraphGetChannelAt(gDirect, i, &ci), OGMR_STATUS_OK);
            EXPECT_EQ(std::bit_cast<uint64_t>(ci.weight), std::bit_cast<uint64_t>(weights[i]));
        }

        // Dump JSON and verify exact authored "0.1" survives round-trip bit-for-bit.
        std::string dumpedJson;
        ASSERT_EQ(ogmrGraphDumpJson(gDirect, collectStringSink, &dumpedJson), OGMR_STATUS_OK);
        EXPECT_NE(dumpedJson.find("0.1"), std::string::npos);

        OgmrGraphBuilder gbRt = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbRt), OGMR_STATUS_OK);
        OgmrJsonError jErr{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gbRt, 0u, nullptr, sv(dumpedJson), &jErr), OGMR_STATUS_OK);
        OgmrGraph gRt = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbRt, &gRt), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphGetChannelCount(gRt), static_cast<uint32_t>(weights.size()));
        for (uint32_t i = 0u; i < static_cast<uint32_t>(weights.size()); ++i) {
            OgmrChannelInfo ci{};
            ASSERT_EQ(ogmrGraphGetChannelAt(gRt, i, &ci), OGMR_STATUS_OK);
            EXPECT_EQ(std::bit_cast<uint64_t>(ci.weight), std::bit_cast<uint64_t>(weights[i]));
        }
        ogmrGraphRelease(gRt);
        ogmrGraphBuilderRelease(gbRt);

        runAndVerifyNonCreation(gDirect, 1.0);
        runAndVerifyNonCreation(gDirect, std::ldexp(1.0, 53));
        ogmrGraphRelease(gDirect);
        ogmrGraphBuilderRelease(gbDirect);

        // 2) Composed GraphBuilder::Build via instances + GetInstanceNode + AddChannel
        OgmrGraphBuilder gbSub = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbSub), OGMR_STATUS_OK);
        OgmrNodeId tmp = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbSub, &dIn, &tmp), OGMR_STATUS_OK);
        OgmrGraph subSrc = nullptr, subDst = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbSub, &subSrc), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderClear(gbSub), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbSub, &dSink, &tmp), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gbSub, &subDst), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gbSub);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrInstanceId srcInst = 0;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subSrc, &srcInst), OGMR_STATUS_OK);
        OgmrNodeId srcNode = 0;
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, srcInst, 1u, &srcNode), OGMR_STATUS_OK);
        for (double w : weights) {
            OgmrInstanceId dstInst = 0;
            OgmrNodeId dstNode = 0;
            ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subDst, &dstInst), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, dstInst, 1u, &dstNode), OGMR_STATUS_OK);
            OgmrChannelDesc gch{srcNode, dstNode, OGMR_EXIT_KIND_NONE, w, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &gch), OGMR_STATUS_OK);
        }
        OgmrGraph gComp = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gComp), OGMR_STATUS_OK);
        runAndVerifyNonCreation(gComp, 1.0);
        runAndVerifyNonCreation(gComp, std::ldexp(1.0, 53));
        ogmrGraphRelease(gComp);

        // 3) GraphBuilder::LoadJson with the exact same decimal weights
        std::ostringstream oss;
        oss << R"({"format":"ogmr-graph/1.0.0","subgraphs":{)"
            << R"("s":{"nodes":[{"measure":"flux"}]},)"
            << R"("d":{"nodes":[{"concept":"sink"}]})"
            << R"(},"instances":[{"graph":"s"})";
        for (size_t i = 0u; i < weights.size(); ++i) oss << R"(,{"graph":"d"})";
        oss << R"(],"channels":[)";
        for (size_t i = 0u; i < weights.size(); ++i) {
            if (i > 0u) oss << ",";
            oss << R"({"from":{"instance":1,"node":1},"to":{"instance":)" << (i + 2u)
                << R"(,"node":1},"weight":)" << (weights[i] == 0.8 ? "0.8" : "0.1") << "}";
        }
        oss << "]}";
        const std::string gJson = oss.str();

        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        jErr = OgmrJsonError{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(gJson), &jErr), OGMR_STATUS_OK);
        OgmrGraph gJsonCompiled = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gJsonCompiled), OGMR_STATUS_OK);
        runAndVerifyNonCreation(gJsonCompiled, 1.0);
        ogmrGraphRelease(gJsonCompiled);

        ogmrGraphBuilderRelease(gb);
        ogmrGraphRelease(subDst);
        ogmrGraphRelease(subSrc);
    }

    // Part B: Genuine overflows (1.0 + 1e-12 and 0.6 + 0.5) MUST be rejected with
    // OGMR_STATUS_VALIDATION_FAILED and OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW.
    struct OverflowPair {
        double w1;
        double w2;
        const char* w1Str;
        const char* w2Str;
    };
    const OverflowPair overflowCases[] = {
        {0.5, 0.5 + 1e-12, "0.5", "0.500000000001"},
        {0.6, 0.5,         "0.6", "0.5"}
    };

    OgmrNodeDesc dIn{m, 0, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dSink{m, cSink, 0.0, 0.0, 0u, nullptr};

    OgmrGraph subSrc = nullptr, subDst = nullptr;
    {
        OgmrGraphBuilder gbSub = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbSub), OGMR_STATUS_OK);
        OgmrNodeId tmp = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbSub, &dIn, &tmp), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gbSub, &subSrc), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderClear(gbSub), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbSub, &dSink, &tmp), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gbSub, &subDst), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gbSub);
    }

    for (const auto& ov : overflowCases) {
        // Direct GraphBuilder Build
        OgmrGraphBuilder gbDirect = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbDirect), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbDirect, &dIn, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbDirect, &dSink, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbDirect, &dSink, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc ch1{n0, n1, OGMR_EXIT_KIND_NONE, ov.w1, kInf};
        OgmrChannelDesc ch2{n0, n2, OGMR_EXIT_KIND_NONE, ov.w2, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbDirect, &ch1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbDirect, &ch2), OGMR_STATUS_OK);

        OgmrGraph badGraph = nullptr;
        EXPECT_EQ(ogmrGraphBuilderBuild(gbDirect, &badGraph), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(badGraph, nullptr);
        OgmrValidationError verr{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gbDirect, &verr), OGMR_STATUS_OK);
        EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW);
        EXPECT_EQ(verr.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(verr.nodeId, n0);
        EXPECT_EQ(verr.exitKind, OGMR_EXIT_KIND_NONE);
        EXPECT_GT(verr.value, 1.0);
        ogmrGraphBuilderRelease(gbDirect);

        // Composed GraphBuilder Build + LoadJson
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrInstanceId i0 = 0, i1 = 0, i2 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subSrc, &i0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subDst, &i1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subDst, &i2), OGMR_STATUS_OK);
        OgmrNodeId u0 = 0, u1 = 0, u2 = 0;
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i0, 1u, &u0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i1, 1u, &u1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i2, 1u, &u2), OGMR_STATUS_OK);
        OgmrChannelDesc gch1{u0, u1, OGMR_EXIT_KIND_NONE, ov.w1, kInf};
        OgmrChannelDesc gch2{u0, u2, OGMR_EXIT_KIND_NONE, ov.w2, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &gch1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &gch2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderBuild(gb, &badGraph), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(badGraph, nullptr);
        verr = {};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &verr), OGMR_STATUS_OK);
        EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW);
        EXPECT_EQ(verr.instanceId, i0);
        EXPECT_EQ(verr.nodeId, u0);
        EXPECT_GT(verr.value, 1.0);

        const std::string badGraphJson =
            std::string(R"({"format":"ogmr-graph/1.0.0","subgraphs":{)") +
            R"("s":{"nodes":[{"measure":"flux"}]},)" +
            R"("d":{"nodes":[{"concept":"sink"}]})" +
            R"(},"instances":[{"graph":"s"},{"graph":"d"},{"graph":"d"}],"channels":[)" +
            R"({"from":{"instance":1,"node":1},"to":{"instance":2,"node":1},"weight":)" + ov.w1Str + "}," +
            R"({"from":{"instance":1,"node":1},"to":{"instance":3,"node":1},"weight":)" + ov.w2Str + "}]}";
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrJsonError jErr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(badGraphJson), &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        verr = {};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &verr), OGMR_STATUS_OK);
        EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW);
        EXPECT_EQ(verr.instanceId, 1u);
        EXPECT_EQ(verr.nodeId, 1u);
        EXPECT_GT(verr.value, 1.0);
        ogmrGraphBuilderRelease(gb);
    }

    ogmrGraphRelease(subDst);
    ogmrGraphRelease(subSrc);
    ogmrAdapterRelease(adapter);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

/* ========================================================================= */
/* Structured Builder GetLastError Diagnostics Across All 9 Error Codes      */
/* ========================================================================= */

TEST(CApiV1, BuilderGetLastErrorStructuredDiagnostics) {
    TrackingAllocator ta;
    OgmrAllocator vt = ta.vtable();
    OgmrContextDesc cd{&vt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    auto expectErrorClear = [](const OgmrValidationError& e) {
        EXPECT_EQ(e.code, OGMR_VALIDATION_ERROR_NONE);
        EXPECT_EQ(e.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(e.nodeId, OGMR_NODE_ID_NONE);
        EXPECT_EQ(e.exitKind, OGMR_EXIT_KIND_NONE);
        EXPECT_EQ(e.measureId, OGMR_MEASURE_ID_NONE);
        EXPECT_EQ(e.toMeasureId, OGMR_MEASURE_ID_NONE);
        EXPECT_EQ(e.conceptId, OGMR_CONCEPT_ID_NONE);
        EXPECT_DOUBLE_EQ(e.value, 0.0);
    };

    auto makeSentinelError = []() -> OgmrValidationError {
        return OgmrValidationError{
            OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND,
            7u, 8u, OGMR_EXIT_KIND_REST, 9u, 10u, 11u, 42.0
        };
    };

    // ---------------------------------------------------------------------
    // 1. LexiconBuilder: NULL handling, ARBITRAGE_CYCLE (C + LoadJson),
    //    UNRESOLVED_MEASURE, Clear reset, and successful Build reset.
    // ---------------------------------------------------------------------
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    {
        OgmrValidationError err = makeSentinelError();
        EXPECT_EQ(ogmrLexiconBuilderGetLastError(nullptr, &err), OGMR_STATUS_INVALID_ARGUMENT);
        expectErrorClear(err);
        EXPECT_EQ(ogmrLexiconBuilderGetLastError(lb, nullptr), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrLexiconBuilderGetLastError(nullptr, nullptr), OGMR_STATUS_INVALID_ARGUMENT);

        err = makeSentinelError();
        ASSERT_EQ(ogmrLexiconBuilderGetLastError(lb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);

        // Code 1: ARBITRAGE_CYCLE via C API
        OgmrMeasureId m1 = 0, m2 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("arbA"), &m1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("arbB"), &m2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m2, 2.0, 0.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m2, m1, 1.0, 0.0), OGMR_STATUS_OK);
        OgmrLexicon badLex = nullptr;
        EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &badLex), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(badLex, nullptr);
        ASSERT_EQ(ogmrLexiconBuilderGetLastError(lb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE);
        EXPECT_GT(err.value, 1.0);

        // Clear resets lastError to NONE.
        ASSERT_EQ(ogmrLexiconBuilderClear(lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderGetLastError(lb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);

        // Code 1: ARBITRAGE_CYCLE via LexiconBuilderLoadJson
        const char* arbJson = R"({
            "format": "ogmr-lexicon/1.0.0",
            "id": "arb",
            "measures": [{"name":"ja"}, {"name":"jb"}],
            "conversions": [
                {"from":"ja", "to":"jb", "rate":2.0, "loss":0.0},
                {"from":"jb", "to":"ja", "rate":1.0, "loss":0.0}
            ]
        })";
        OgmrJsonError jErr{};
        EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(arbJson), &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        ASSERT_EQ(ogmrLexiconBuilderGetLastError(lb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE);
        EXPECT_GT(err.value, 1.0);

        // Successful Build resets lastError to NONE.
        OgmrMeasureId mOk = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("okM"), &mOk), OGMR_STATUS_OK);
        OgmrLexicon okLex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &okLex), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderGetLastError(lb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);
        ogmrLexiconRelease(okLex);

        // NOT_FOUND on LexiconBuilder AddConversion / AddConcept leaves lastError untouched (NONE).
        EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, 9999u, mOk, 1.0, 0.0), OGMR_STATUS_NOT_FOUND);
        ASSERT_EQ(ogmrLexiconBuilderGetLastError(lb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);

        const OgmrMeasureId badAm[1] = {8888u};
        OgmrConceptDesc badCd{sv("badC"), 1u, 0u, badAm, nullptr};
        OgmrConceptId badCid = 0;
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &badCd, &badCid), OGMR_STATUS_NOT_FOUND);
        ASSERT_EQ(ogmrLexiconBuilderGetLastError(lb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);
    }

    // Build a shared valid lexicon for PatternBuilder & GraphBuilder error tests.
    ASSERT_EQ(ogmrLexiconBuilderClear(lb), OGMR_STATUS_OK);
    OgmrMeasureId mA = 0, mB = 0, mUnreach = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mA"), &mA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mB"), &mB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mUnreach"), &mUnreach), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 1.0, 0.0), OGMR_STATUS_OK);

    OgmrConceptId cOnlyA = 0, cMulti = 0, cParam1 = 0;
    ASSERT_EQ(addSimpleConcept(lb, "cOnlyA", mA, &cOnlyA), OGMR_STATUS_OK);
    const OgmrMeasureId multiMeasures[2] = {mA, mB};
    OgmrConceptDesc multiCd{sv("cMulti"), 2u, 0u, multiMeasures, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &multiCd, &cMulti), OGMR_STATUS_OK);
    const OgmrParamDesc pDesc[1] = {{sv("p0"), OgmrRange{0.0, 10.0}}};
    ASSERT_EQ(addSimpleConcept(lb, "cParam1", mA, &cParam1, 1u, pDesc), OGMR_STATUS_OK);

    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);

    // Sibling lexicon on the same Context with a foreign measure (for GraphBuilder UNRESOLVED_MEASURE).
    ASSERT_EQ(ogmrLexiconBuilderClear(lb), OGMR_STATUS_OK);
    OgmrMeasureId mForeign = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mForeign"), &mForeign), OGMR_STATUS_OK);
    OgmrLexicon foreignLex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &foreignLex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // ---------------------------------------------------------------------
    // 2. Unified GraphBuilder (direct nodes): NULL handling + codes 2..9 + LoadJson + Clear/Build reset
    // ---------------------------------------------------------------------
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    {
        OgmrValidationError err = makeSentinelError();
        EXPECT_EQ(ogmrGraphBuilderGetLastError(nullptr, &err), OGMR_STATUS_INVALID_ARGUMENT);
        expectErrorClear(err);
        EXPECT_EQ(ogmrGraphBuilderGetLastError(gb, nullptr), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrGraphBuilderGetLastError(nullptr, nullptr), OGMR_STATUS_INVALID_ARGUMENT);

        // Code 2: EMPTY_GRAPH (empty Build, LoadJson nodes:[], LoadJson instances:[])
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);

        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);

        // Non-empty 0-entry pure contractive cycle compiles as reusable subgraph (entryCount == 0),
        // rejected only at ogmrExecutionCreate.
        OgmrNodeDesc dA{mA, 0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId n1 = 0, n2 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc cyc1{n1, n2, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        OgmrChannelDesc cyc2{n2, n1, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &cyc1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &cyc2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetEntryCount(g), 0u);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);
        ogmrGraphRelease(g);

        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrJsonError jErr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(
                      gb, 0u, nullptr, sv(R"({"format":"ogmr-graph/1.0.0","nodes":[]})"), &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);

        jErr = OgmrJsonError{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(
                      gb, 0u, nullptr, sv(R"({"format":"ogmr-graph/1.0.0","instances":[]})"), &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);

        // Code 3: EXIT_WEIGHT_OVERFLOW (C API + LoadJson)
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrNodeId n3 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc ov1{n1, n2, OGMR_EXIT_KIND_NONE, 0.6, kInf};
        OgmrChannelDesc ov2{n1, n3, OGMR_EXIT_KIND_NONE, 0.6, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ov1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ov2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW);
        EXPECT_EQ(err.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(err.nodeId, n1);
        EXPECT_EQ(err.exitKind, OGMR_EXIT_KIND_NONE);
        EXPECT_GT(err.value, 1.0);

        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        jErr = OgmrJsonError{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(
                      gb, 0u, nullptr,
                      sv(R"({"format":"ogmr-graph/1.0.0","nodes":[{"measure":"mA"},{"measure":"mA"},{"measure":"mA"}],"channels":[{"from":1,"to":2,"weight":0.7},{"from":1,"to":3,"weight":0.7}]})"),
                      &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW);
        EXPECT_GT(err.value, 1.0);

        // Code 4: ZERO_LATENCY_CYCLE
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc z1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc z2{n2, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &z1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &z2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE);
        EXPECT_EQ(err.nodeId, n2);
        EXPECT_GE(err.value, 1.0);

        // Code 5: UNREACHABLE_CONVERSION
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrNodeDesc dUnreach{mUnreach, 0, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dUnreach, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc ur{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ur), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION);
        EXPECT_EQ(err.nodeId, n1);
        EXPECT_EQ(err.measureId, mA);
        EXPECT_EQ(err.toMeasureId, mUnreach);

        // Code 6: UNALLOWED_MEASURE (C API + LoadJson)
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrNodeDesc dUnallowed{mB, cOnlyA, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dUnallowed, &n1), OGMR_STATUS_INVALID_ARGUMENT);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE);
        EXPECT_EQ(err.measureId, mB);
        EXPECT_EQ(err.conceptId, cOnlyA);

        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        jErr = OgmrJsonError{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(
                      gb, 0u, nullptr,
                      sv(R"({"format":"ogmr-graph/1.0.0","nodes":[{"concept":"cOnlyA","measure":"mB"}]})"),
                      &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE);
        EXPECT_EQ(err.measureId, mB);
        EXPECT_EQ(err.conceptId, cOnlyA);

        // Code 7: UNRESOLVED_MEASURE (C API + LoadJson)
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrNodeDesc dUnres{OGMR_MEASURE_ID_NONE, cMulti, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dUnres, &n1), OGMR_STATUS_INVALID_ARGUMENT);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
        EXPECT_EQ(err.conceptId, cMulti);

        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        jErr = OgmrJsonError{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(
                      gb, 0u, nullptr,
                      sv(R"({"format":"ogmr-graph/1.0.0","nodes":[{"concept":"cMulti"}]})"),
                      &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
        EXPECT_EQ(err.conceptId, cMulti);

        // Code 8: INVALID_PARAM_COUNT (concept missing param, internal extra param, LoadJson)
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrNodeDesc dMissingParam{mA, cParam1, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dMissingParam, &n1), OGMR_STATUS_INVALID_ARGUMENT);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT);
        EXPECT_EQ(err.conceptId, cParam1);
        EXPECT_DOUBLE_EQ(err.value, 0.0);

        const double extraParam[1] = {1.0};
        OgmrNodeDesc dExtraParam{mA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 1u, extraParam};
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dExtraParam, &n1), OGMR_STATUS_INVALID_ARGUMENT);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT);
        EXPECT_EQ(err.conceptId, OGMR_CONCEPT_ID_NONE);
        EXPECT_DOUBLE_EQ(err.value, 1.0);

        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        jErr = OgmrJsonError{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(
                      gb, 0u, nullptr,
                      sv(R"({"format":"ogmr-graph/1.0.0","nodes":[{"concept":"cParam1"}]})"),
                      &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT);
        EXPECT_EQ(err.conceptId, cParam1);

        // Code 9: INVALID_EXIT_KIND (C API internal+FLOW, concept+NONE, and LoadJson)
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrNodeDesc dConceptA{mA, cOnlyA, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dA, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dConceptA, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc badExit1{n1, n2, OGMR_EXIT_KIND_FLOW, 1.0, kInf};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badExit1), OGMR_STATUS_INVALID_ARGUMENT);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND);
        EXPECT_EQ(err.nodeId, n1);
        EXPECT_EQ(err.exitKind, OGMR_EXIT_KIND_FLOW);

        OgmrChannelDesc badExit2{n2, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badExit2), OGMR_STATUS_INVALID_ARGUMENT);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND);
        EXPECT_EQ(err.nodeId, n2);
        EXPECT_EQ(err.exitKind, OGMR_EXIT_KIND_NONE);

        // Successful Build resets lastError to NONE!
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);
        ogmrGraphRelease(g);

        jErr = OgmrJsonError{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(
                      gb, 0u, nullptr,
                      sv(R"({"format":"ogmr-graph/1.0.0","nodes":[{"measure":"mA"},{"concept":"cOnlyA"}],"channels":[{"from":1,"to":2,"exit":"flow","weight":1.0}]})"),
                      &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND);
        EXPECT_EQ(err.nodeId, 1u);
        EXPECT_EQ(err.exitKind, OGMR_EXIT_KIND_FLOW);
    }

    // Build reusable single-node subgraphs for instance-composition error diagnostics.
    auto makeSingleNodeGraph = [&](OgmrLexicon l, OgmrMeasureId mid, OgmrConceptId cid) -> OgmrGraph {
        OgmrGraphBuilder tmpGb = nullptr;
        EXPECT_EQ(ogmrGraphBuilderCreate(l, &tmpGb), OGMR_STATUS_OK);
        OgmrNodeDesc nd{mid, cid, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nid = 0;
        EXPECT_EQ(ogmrGraphBuilderAddNode(tmpGb, &nd, &nid), OGMR_STATUS_OK);
        OgmrGraph sub = nullptr;
        EXPECT_EQ(ogmrGraphBuilderBuild(tmpGb, &sub), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(tmpGb);
        return sub;
    };
    OgmrGraph subA = makeSingleNodeGraph(lex, mA, OGMR_CONCEPT_ID_NONE);
    OgmrGraph subUnreach = makeSingleNodeGraph(lex, mUnreach, OGMR_CONCEPT_ID_NONE);
    OgmrGraph subForeign = makeSingleNodeGraph(foreignLex, mForeign, OGMR_CONCEPT_ID_NONE);

    // ---------------------------------------------------------------------
    // 3. Unified GraphBuilder (composed instances): ZERO_LATENCY_CYCLE,
    //    UNREACHABLE_CONVERSION, UNRESOLVED_MEASURE, INVALID_EXIT_KIND,
    //    unified nodeId + owning instanceId provenance, and Build reset.
    // ---------------------------------------------------------------------
    {
        OgmrValidationError err{};
        OgmrGraph g = nullptr;

        // ZERO_LATENCY_CYCLE across instances (i2 owns unified nodeId 2)
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrInstanceId i1 = 0, i2 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subA, &i1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subA, &i2), OGMR_STATUS_OK);
        OgmrNodeId u1 = 0, u2 = 0;
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i1, 1u, &u1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i2, 1u, &u2), OGMR_STATUS_OK);
        OgmrChannelDesc gz1{u1, u2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc gz2{u2, u2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &gz1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &gz2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE);
        EXPECT_EQ(err.instanceId, i2);
        EXPECT_EQ(err.nodeId, u2);
        EXPECT_GE(err.value, 1.0);

        // UNREACHABLE_CONVERSION across instances
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subA, &i1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subUnreach, &i2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i1, 1u, &u1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i2, 1u, &u2), OGMR_STATUS_OK);
        OgmrChannelDesc gur{u1, u2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &gur), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION);
        EXPECT_EQ(err.instanceId, i1);
        EXPECT_EQ(err.nodeId, u1);
        EXPECT_EQ(err.measureId, mA);
        EXPECT_EQ(err.toMeasureId, mUnreach);

        // UNRESOLVED_MEASURE via AddInstance with foreign-lexicon graph
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrInstanceId badInst = 0;
        EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, subForeign, &badInst), OGMR_STATUS_NOT_FOUND);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
        EXPECT_EQ(err.measureId, mForeign);

        // INVALID_EXIT_KIND + reset on subsequent successful Build
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subA, &i1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, subA, &i2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i1, 1u, &u1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, i2, 1u, &u2), OGMR_STATUS_OK);
        OgmrChannelDesc gBadExit{u1, u2, OGMR_EXIT_KIND_REST, 1.0, kInf};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &gBadExit), OGMR_STATUS_INVALID_ARGUMENT);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND);
        EXPECT_EQ(err.instanceId, i1);
        EXPECT_EQ(err.nodeId, u1);
        EXPECT_EQ(err.exitKind, OGMR_EXIT_KIND_REST);

        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);
        ogmrGraphRelease(g);
    }

    ogmrGraphBuilderRelease(gb);
    ogmrGraphRelease(subForeign);
    ogmrGraphRelease(subUnreach);
    ogmrGraphRelease(subA);
    ogmrLexiconRelease(foreignLex);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

/* ========================================================================= */
/* MAJOR-01 & MAJOR-02: Builder Last-Error Clearing & Named-Param Validation */
/* ========================================================================= */

TEST(CApiV1, BuilderLastErrorResetAndNamedParamValidationRegressions) {
    TrackingAllocator ta;
    OgmrAllocator vt = ta.vtable();
    OgmrContextDesc cd{&vt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    auto expectErrorClear = [](const OgmrValidationError& e) {
        EXPECT_EQ(e.code, OGMR_VALIDATION_ERROR_NONE);
        EXPECT_EQ(e.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(e.nodeId, OGMR_NODE_ID_NONE);
        EXPECT_EQ(e.exitKind, OGMR_EXIT_KIND_NONE);
        EXPECT_EQ(e.measureId, OGMR_MEASURE_ID_NONE);
        EXPECT_EQ(e.toMeasureId, OGMR_MEASURE_ID_NONE);
        EXPECT_EQ(e.conceptId, OGMR_CONCEPT_ID_NONE);
        EXPECT_DOUBLE_EQ(e.value, 0.0);
    };

    // Base lexicon with mA, wildcard concept (0 allowedMeasures), and 2-param named concept.
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mA = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mA"), &mA), OGMR_STATUS_OK);
    OgmrConceptId cWild = 0;
    ASSERT_EQ(addSimpleConcept(lb, "wild", OGMR_MEASURE_ID_NONE, &cWild), OGMR_STATUS_OK);
    const OgmrParamDesc twoParams[2] = {
        {sv("mode"),  OgmrRange{0.0, 10.0}},
        {sv("scale"), OgmrRange{0.0, 10.0}}
    };
    OgmrConceptId cTwoParam = 0;
    ASSERT_EQ(addSimpleConcept(lb, "two_param", mA, &cTwoParam, 2u, twoParams), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);

    // ---------------------------------------------------------------------
    // MAJOR-01 Sequence 1:
    // Invalid exitKind -> INVALID_EXIT_KIND, followed by AddChannel(weight=2.0)
    // -> INVALID_ARGUMENT and GetLastError() cleared to NONE (no stale error).
    // ---------------------------------------------------------------------
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    {
        OgmrNodeDesc dInt{mA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId n1 = 0, n2 = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInt, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInt, &n2), OGMR_STATUS_OK);

        OgmrChannelDesc badExit{n1, n2, OGMR_EXIT_KIND_FLOW, 1.0, kInf};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badExit), OGMR_STATUS_INVALID_ARGUMENT);
        OgmrValidationError err{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND);

        OgmrChannelDesc badWeight{n1, n2, OGMR_EXIT_KIND_NONE, 2.0, kInf};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badWeight), OGMR_STATUS_INVALID_ARGUMENT);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);
    }

    // ---------------------------------------------------------------------
    // MAJOR-01 Sequence 2:
    // Empty GraphBuilder::Build -> EMPTY_GRAPH, followed by LoadJson("{")
    // -> OGMR_JSON_ERROR_SYNTAX and GetLastError() cleared to NONE.
    // ---------------------------------------------------------------------
    {
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_VALIDATION_FAILED);
        OgmrValidationError err{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);

        OgmrJsonError jErr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv("{"), &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_SYNTAX);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);
    }

    // ---------------------------------------------------------------------
    // MAJOR-01 Sequence 3:
    // Arbitrage LexiconBuilder::Build -> ARBITRAGE_CYCLE, followed by
    // LoadJson("{") -> OGMR_JSON_ERROR_SYNTAX and GetLastError() cleared to NONE.
    // ---------------------------------------------------------------------
    {
        ASSERT_EQ(ogmrLexiconBuilderClear(lb), OGMR_STATUS_OK);
        OgmrMeasureId m1 = 0, m2 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("x1"), &m1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("x2"), &m2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m2, 2.0, 0.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m2, m1, 1.0, 0.0), OGMR_STATUS_OK);

        OgmrLexicon badLex = nullptr;
        EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &badLex), OGMR_STATUS_VALIDATION_FAILED);
        OgmrValidationError err{};
        ASSERT_EQ(ogmrLexiconBuilderGetLastError(lb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE);

        OgmrJsonError jErr{};
        EXPECT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv("{"), &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_SYNTAX);
        ASSERT_EQ(ogmrLexiconBuilderGetLastError(lb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);
    }

    // ---------------------------------------------------------------------
    // MAJOR-01 Sequence 4:
    // Unknown measureId in ogmrGraphBuilderAddNode -> NOT_FOUND and
    // GetLastError().code == UNRESOLVED_MEASURE (both internal & concept nodes).
    // ---------------------------------------------------------------------
    {
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);
        OgmrNodeDesc badInternal{9999u, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nid = 0;
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &badInternal, &nid), OGMR_STATUS_NOT_FOUND);
        OgmrValidationError err{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
        EXPECT_EQ(err.measureId, 9999u);

        OgmrNodeDesc badConcept{9998u, cWild, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &badConcept, &nid), OGMR_STATUS_NOT_FOUND);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
        EXPECT_EQ(err.measureId, 9998u);
        EXPECT_EQ(err.conceptId, cWild);
    }

    // ---------------------------------------------------------------------
    // MAJOR-02:
    // 2-parameter concept loaded via JSON with named-parameter object:
    //   - {"mode": 1} (1 of 2 params) -> OGMR_JSON_ERROR_MISSING_FIELD +
    //     INVALID_PARAM_COUNT (nodeId=1, conceptId=cTwoParam, value=1.0)
    //   - {} (0 of 2 params) -> OGMR_JSON_ERROR_MISSING_FIELD +
    //     INVALID_PARAM_COUNT (nodeId=1, conceptId=cTwoParam, value=0.0)
    // ---------------------------------------------------------------------
    {
        ASSERT_EQ(ogmrGraphBuilderClear(gb), OGMR_STATUS_OK);

        const char* oneOfTwoJson = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": [{"concept": "two_param", "params": {"mode": 1}}]
        })";
        OgmrJsonError jErr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(oneOfTwoJson), &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_MISSING_FIELD);
        OgmrValidationError err{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT);
        EXPECT_EQ(err.nodeId, 1u);
        EXPECT_EQ(err.conceptId, cTwoParam);
        EXPECT_DOUBLE_EQ(err.value, 1.0);

        const char* zeroOfTwoJson = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": [{"concept": "two_param", "params": {}}]
        })";
        jErr = OgmrJsonError{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(zeroOfTwoJson), &jErr),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jErr.code, OGMR_JSON_ERROR_MISSING_FIELD);
        err = OgmrValidationError{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        EXPECT_EQ(err.code, OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT);
        EXPECT_EQ(err.nodeId, 1u);
        EXPECT_EQ(err.conceptId, cTwoParam);
        EXPECT_DOUBLE_EQ(err.value, 0.0);

        // Providing both named params succeeds and clears lastError to NONE.
        const char* bothParamsJson = R"({
            "format": "ogmr-graph/1.0.0",
            "nodes": [{"concept": "two_param", "params": {"mode": 1, "scale": 2}}]
        })";
        jErr = OgmrJsonError{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(bothParamsJson), &jErr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &err), OGMR_STATUS_OK);
        expectErrorClear(err);
    }

    ogmrGraphBuilderRelease(gb);
    ogmrLexiconRelease(lex);
    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

/* ========================================================================= */
/* Optional cancelResidual Callback, Firewalls, Alignment & Silent Cancel    */
/* ========================================================================= */

TEST(CApiV1, CancelResidualCallbackFirewallsAlignmentAndSilentCancel) {
    TrackingAllocator ta;
    OgmrAllocator vt = ta.vtable();
    OgmrContextDesc cd{&vt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &m), OGMR_STATUS_OK);
    OgmrConceptId cHold = 0;
    ASSERT_EQ(addSimpleConcept(lb, "hold", m, &cHold), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Graph with 3 parallel held buckets when cancelled after 1 tick of supply=40.0:
    //  - OUT(cHold) (w=0.5 -> 20.0; B_eff=5.0 -> consumes 5.0, holds 15.0 in Pass A)
    //  - LIF(theta=20, leak=0) (w=0.25 -> holds 10.0 in Pass B)
    //  - Pipe(B=2.0) -> OUT(cHold) (w=0.25 -> 10.0; delivers 2.0, holds 8.0 in Pass C)
    // Plus 2-branch merge into OUT(cHold) when needed, or direct single-entry graph:
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeDesc dInt{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dLif{m, OGMR_CONCEPT_ID_NONE, 20.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{m, cHold, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId nIn = 0, nOutA = 0, nLif = 0, nOutLif = 0, nPipeSrc = 0, nOutPipe = 0;
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInt, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOutA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dLif, &nLif), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOutLif), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dInt, &nPipeSrc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOutPipe), OGMR_STATUS_OK);

    OgmrChannelDesc eA{nIn, nOutA, OGMR_EXIT_KIND_NONE, 0.5, kInf};
    OgmrChannelDesc eB{nIn, nLif, OGMR_EXIT_KIND_NONE, 0.25, kInf};
    OgmrChannelDesc eBOut{nLif, nOutLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc eC{nIn, nPipeSrc, OGMR_EXIT_KIND_NONE, 0.25, kInf};
    OgmrChannelDesc eCPipe{nPipeSrc, nOutPipe, OGMR_EXIT_KIND_NONE, 1.0, 2.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eBOut), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eC), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eCPipe), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

    // 1) AdapterBuilder SetCancelResidual NULL-builder, set/clear(NULL), and Clear() reset.
    {
        auto dummyCr = [](void* ud, const OgmrCancelResidualInfo*) {
            if (ud) ++(*static_cast<uint32_t*>(ud));
        };
        EXPECT_EQ(ogmrAdapterBuilderSetCancelResidual(nullptr, dummyCr), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrAdapterBuilderSetCancelResidual(nullptr, nullptr), OGMR_STATUS_INVALID_ARGUMENT);

        OgmrAdapterBuilder ab = nullptr;
        ASSERT_EQ(ogmrAdapterBuilderCreate(ctx, &ab), OGMR_STATUS_OK);
        auto setRequired = [&]() {
            ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(ab, [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ic) {
                EXPECT_EQ(ogmrInChannelContextSupply(ic, 40.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
            }), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(ab, [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext oc) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, 5.0), OGMR_STATUS_OK);
            }), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(ab, noopStepPulse), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(ab, [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
                if (oc) { EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK); }
            }), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(ab, noopCloseOut), OGMR_STATUS_OK);
        };

        // Set then explicitly clear with NULL -> 0 cancelResidual calls, held==0, balanced ledger.
        setRequired();
        ASSERT_EQ(ogmrAdapterBuilderSetCancelResidual(ab, dummyCr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetCancelResidual(ab, nullptr), OGMR_STATUS_OK);
        OgmrAdapter adpNullCr = nullptr;
        ASSERT_EQ(ogmrAdapterBuilderBuild(ab, &adpNullCr), OGMR_STATUS_OK);
        {
            uint32_t crCalls = 0u;
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adpNullCr, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &crCalls), OGMR_STATUS_OK);
            EXPECT_GT(exec->physicalHeld(0u), 0.0);
            ASSERT_EQ(ogmrExecutionCancel(exec, &crCalls), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);
            EXPECT_EQ(crCalls, 0u);
            EXPECT_DOUBLE_EQ(exec->physicalHeld(0u), 0.0);
            EXPECT_DOUBLE_EQ(exec->ledger[0].cancelled.toDoubleNearest(), 33.0);
            EXPECT_TRUE(exec->isLedgerBalanced(1e-9));
            ogmrExecutionRelease(exec);
        }
        ogmrAdapterRelease(adpNullCr);

        // Set cancelResidual, then call Clear(), re-set only 5 required -> Clear reset cancelResidual to NULL!
        ASSERT_EQ(ogmrAdapterBuilderSetCancelResidual(ab, dummyCr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderClear(ab), OGMR_STATUS_OK);
        setRequired();
        OgmrAdapter adpAfterClear = nullptr;
        ASSERT_EQ(ogmrAdapterBuilderBuild(ab, &adpAfterClear), OGMR_STATUS_OK);
        {
            uint32_t crCalls = 0u;
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adpAfterClear, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &crCalls), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionCancel(exec, &crCalls), OGMR_STATUS_OK);
            EXPECT_EQ(crCalls, 0u);
            EXPECT_DOUBLE_EQ(exec->physicalHeld(0u), 0.0);
            EXPECT_TRUE(exec->isLedgerBalanced(1e-9));
            ogmrExecutionRelease(exec);
        }
        ogmrAdapterRelease(adpAfterClear);
        ogmrAdapterBuilderRelease(ab);
    }

    // 2) Reentrancy firewall, expired + foreign scoped token firewall, 16-byte locus alignment,
    //    sourceTag propagation (non-zero & zero), and Release 0-callback guarantee.
    {
        constexpr uint64_t kTag = 0xDEADBEEFCAFE1234ull;
        struct CrRec {
            OgmrMeasureId measureId = 0u;
            double amount = 0.0;
            std::string locus;
            bool aligned16 = false;
            uint64_t sourceTag = 0ull;
        };
        struct FirewallWorld {
            OgmrExecution exec = nullptr;
            OgmrChannelOpenContext expiredOpen = nullptr;
            OgmrInChannelContext expiredIn = nullptr;
            OgmrOutChannelContext expiredOut = nullptr;
            OgmrInChannelContext foreignLiveIn = nullptr;
            std::string customOutLocus;
            uint32_t inCloses = 0u;
            uint32_t outCloses = 0u;
            uint32_t reentrantChecks = 0u;
            uint32_t tokenChecks = 0u;
            std::vector<CrRec> residuals;
        };

        AdapterHooks hooks{};
        hooks.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext oc) {
            static_cast<FirewallWorld*>(ud)->expiredOpen = oc;
        };
        hooks.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ic) {
            auto* w = static_cast<FirewallWorld*>(ud);
            w->expiredIn = ic;
            EXPECT_EQ(ogmrInChannelContextSupply(ic, 40.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
        };
        hooks.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo*) {
            ++static_cast<FirewallWorld*>(ud)->inCloses;
        };
        hooks.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext oc) {
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, 5.0), OGMR_STATUS_OK);
        };
        hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
            auto* w = static_cast<FirewallWorld*>(ud);
            if (!oc) return;
            w->expiredOut = oc;
            if (!w->customOutLocus.empty()) {
                OgmrBytesView bv{w->customOutLocus.data(), w->customOutLocus.size()};
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(oc, bv), OGMR_STATUS_OK);
            }
            EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
        };
        hooks.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo*) {
            ++static_cast<FirewallWorld*>(ud)->outCloses;
        };
        hooks.cancelResidual = [](void* ud, const OgmrCancelResidualInfo* info) {
            auto* w = static_cast<FirewallWorld*>(ud);
            const bool aligned = (info->locus.size == 0u)
                ? (info->locus.data == nullptr)
                : (info->locus.data != nullptr && (reinterpret_cast<uintptr_t>(info->locus.data) % 16u) == 0u);
            std::string locStr;
            if (info->locus.data && info->locus.size > 0u) {
                locStr.assign(static_cast<const char*>(info->locus.data), info->locus.size);
            }
            w->residuals.push_back(CrRec{info->measureId, info->amount, std::move(locStr), aligned, info->sourceTag});

            // Reentrancy firewall: Step and Cancel on the same Execution must return REENTRANT_CALL.
            if (w->exec) {
                EXPECT_EQ(ogmrExecutionStep(w->exec, 1.0, ud), OGMR_STATUS_REENTRANT_CALL);
                EXPECT_EQ(ogmrExecutionCancel(w->exec, ud), OGMR_STATUS_REENTRANT_CALL);
                ++w->reentrantChecks;
            }
            // Scoped token firewall: expired same-Context tokens -> INVALID_STATE; NULL -> INVALID_ARGUMENT.
            if (w->expiredOpen) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(w->expiredOpen, 1.0), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrChannelOpenContextClose(w->expiredOpen), OGMR_STATUS_INVALID_STATE);
            }
            if (w->expiredIn) {
                EXPECT_EQ(ogmrInChannelContextSupply(w->expiredIn, 1.0), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrInChannelContextClose(w->expiredIn), OGMR_STATUS_INVALID_STATE);
            }
            if (w->expiredOut) {
                EXPECT_EQ(ogmrOutChannelContextConsume(w->expiredOut, 1.0), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrOutChannelContextClose(w->expiredOut), OGMR_STATUS_INVALID_STATE);
            }
            EXPECT_EQ(ogmrLocusSinkWrite(nullptr, OgmrBytesView{nullptr, 0u}), OGMR_STATUS_INVALID_ARGUMENT);
            // Cross-Context live foreign token -> INVALID_ARGUMENT.
            if (w->foreignLiveIn) {
                EXPECT_EQ(ogmrInChannelContextSupply(w->foreignLiveIn, 1.0), OGMR_STATUS_INVALID_ARGUMENT);
                ++w->tokenChecks;
            }
        };

        OgmrAdapter adp = nullptr;
        ASSERT_EQ(buildAdapter(ctx, hooks, &adp), OGMR_STATUS_OK);

        // Test 1-byte, 7-byte, and 64-byte heap loci + non-zero 64-bit sourceTag + foreign-live-token check.
        const std::vector<std::pair<std::string, std::string>> locusCases = {
            {"a", "x"},
            {"init_07", "custom7"},
            {std::string(64u, 'I'), std::string(64u, 'O')}
        };
        for (const auto& [initLoc, customOut] : locusCases) {
            FirewallWorld w{};
            w.customOutLocus = customOut;
            OgmrExecutionDesc ed{OgmrBytesView{initLoc.data(), initLoc.size()}, kTag, OGMR_STEP_MODE_EXACT_SUBSTEP};
            ASSERT_EQ(ogmrExecutionCreate(g, adp, &ed, &w.exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(w.exec, 1.0, &w), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionGetState(w.exec), OGMR_EXECUTION_STATE_ACTIVE);

            // Invoke cancel from inside a foreign Context's live inChannelStep to test live cross-Context token firewall!
            OgmrContext ctxB = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cd, &ctxB), OGMR_STATUS_OK);
            OgmrLexiconBuilder lbB = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctxB, &lbB), OGMR_STATUS_OK);
            OgmrMeasureId mB = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbB, sv("mB"), &mB), OGMR_STATUS_OK);
            OgmrLexicon lexB = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lbB, &lexB), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lbB);
            OgmrGraphBuilder gbB = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lexB, &gbB), OGMR_STATUS_OK);
            OgmrNodeDesc ndB{mB, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
            OgmrNodeId nB = 0;
            ASSERT_EQ(ogmrGraphBuilderAddNode(gbB, &ndB, &nB), OGMR_STATUS_OK);
            OgmrGraph gB = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(gbB, &gB), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gbB);

            AdapterHooks hooksB{};
            hooksB.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext liveForeign) {
                auto* targetW = static_cast<FirewallWorld*>(ud);
                targetW->foreignLiveIn = liveForeign;
                EXPECT_EQ(ogmrExecutionCancel(targetW->exec, targetW), OGMR_STATUS_OK);
                targetW->foreignLiveIn = nullptr;
                EXPECT_EQ(ogmrInChannelContextClose(liveForeign), OGMR_STATUS_OK);
            };
            OgmrAdapter adpB = nullptr;
            ASSERT_EQ(buildAdapter(ctxB, hooksB, &adpB), OGMR_STATUS_OK);
            OgmrExecution execB = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(gB, adpB, nullptr, &execB), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(execB, 1.0, &w), OGMR_STATUS_OK);
            ogmrExecutionRelease(execB);
            ogmrAdapterRelease(adpB);
            ogmrGraphRelease(gB);
            ogmrLexiconRelease(lexB);
            ogmrContextRelease(ctxB);

            EXPECT_EQ(ogmrExecutionGetState(w.exec), OGMR_EXECUTION_STATE_CANCELLED);
            EXPECT_DOUBLE_EQ(w.exec->physicalHeld(0u), 0.0);
            EXPECT_DOUBLE_EQ(w.exec->ledger[0].cancelled.toDoubleNearest(), 33.0);
            EXPECT_TRUE(w.exec->isLedgerBalanced(1e-9));

            // Expect Pass A (15.0, customOut), Pass B (10.0, initLoc), Pass C (8.0, initLoc).
            ASSERT_EQ(w.residuals.size(), 3u);
            EXPECT_EQ(w.reentrantChecks, 3u);
            EXPECT_EQ(w.tokenChecks, 3u);
            for (const auto& r : w.residuals) {
                EXPECT_EQ(r.measureId, m);
                EXPECT_TRUE(r.aligned16);
                EXPECT_EQ(r.sourceTag, kTag);
            }
            EXPECT_DOUBLE_EQ(w.residuals[0].amount, 15.0);
            EXPECT_EQ(w.residuals[0].locus, customOut);
            EXPECT_DOUBLE_EQ(w.residuals[1].amount, 10.0);
            EXPECT_EQ(w.residuals[1].locus, initLoc);
            EXPECT_DOUBLE_EQ(w.residuals[2].amount, 8.0);
            EXPECT_EQ(w.residuals[2].locus, initLoc);

            ogmrExecutionRelease(w.exec);
        }

        // Empty locus + sourceTag == 0 check.
        {
            FirewallWorld w{};
            OgmrExecutionDesc ed{OgmrBytesView{nullptr, 0u}, 0ull, OGMR_STEP_MODE_EXACT_SUBSTEP};
            ASSERT_EQ(ogmrExecutionCreate(g, adp, &ed, &w.exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(w.exec, 1.0, &w), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionCancel(w.exec, &w), OGMR_STATUS_OK);
            ASSERT_EQ(w.residuals.size(), 3u);
            for (const auto& r : w.residuals) {
                EXPECT_TRUE(r.aligned16);
                EXPECT_TRUE(r.locus.empty());
                EXPECT_EQ(r.sourceTag, 0ull);
            }
            ogmrExecutionRelease(w.exec);
        }

        // Release on ACTIVE execution with held mass and registered cancelResidual fires ZERO callbacks!
        {
            FirewallWorld w{};
            OgmrExecutionDesc ed{OgmrBytesView{"rel", 3u}, kTag, OGMR_STEP_MODE_EXACT_SUBSTEP};
            ASSERT_EQ(ogmrExecutionCreate(g, adp, &ed, &w.exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(w.exec, 1.0, &w), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionGetState(w.exec), OGMR_EXECUTION_STATE_ACTIVE);
            const uint32_t inClosesBefore = w.inCloses;
            const uint32_t outClosesBefore = w.outCloses;
            ogmrExecutionRelease(w.exec);
            EXPECT_EQ(w.inCloses, inClosesBefore);
            EXPECT_EQ(w.outCloses, outClosesBefore);
            EXPECT_TRUE(w.residuals.empty());
        }

        ogmrAdapterRelease(adp);
    }

    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

/* ========================================================================= */
/* Unified OgmrGraph / OgmrGraphBuilder Dedicated Unit Tests                 */
/* ========================================================================= */

TEST(CApiV1, UnifiedGraphDirectAddNodeAddChannelAndExecute) {
    TrackingAllocator ta;
    OgmrAllocator alloc = ta.vtable();
    OgmrContextDesc cd{&alloc, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0u, mFire = 0u;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mMana, mFire, 0.5, 0.0), OGMR_STATUS_OK);
    OgmrParamDesc beamParam{sv("range"), OgmrRange{1.0, 20.0}};
    OgmrConceptId cBeam = 0u;
    ASSERT_EQ(addSimpleConcept(lb, "beam", mFire, &cBeam, 1u, &beamParam), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Build directly with AddNode + AddChannel and ZERO instances.
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0u, nOut = 0u;
    OgmrNodeDesc dIn{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(nIn, 1u);
    const double pVal = 15.0;
    // Omit measureId (0) to exercise unique allowedMeasure inference directly on OgmrGraphBuilder.
    OgmrNodeDesc dOut{OGMR_MEASURE_ID_NONE, cBeam, 0.0, 0.0, 1u, &pVal};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);
    ASSERT_EQ(nOut, 2u);
    OgmrChannelDesc ch{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);

    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

    // Introspect unified read-only surface: 2 direct nodes, 1 direct channel, 0 instances, 1 entry.
    EXPECT_EQ(ogmrGraphGetNodeCount(g), 2u);
    EXPECT_EQ(ogmrGraphGetChannelCount(g), 1u);
    EXPECT_EQ(ogmrGraphGetInstanceCount(g), 0u);
    EXPECT_EQ(ogmrGraphGetEntryCount(g), 1u);

    OgmrNodeInfo ni{};
    ASSERT_EQ(ogmrGraphGetNodeAt(g, 0u, &ni), OGMR_STATUS_OK);
    EXPECT_EQ(ni.id, 1u);
    EXPECT_EQ(ni.instanceId, OGMR_INSTANCE_ID_NONE);
    EXPECT_EQ(ni.sourceNodeId, OGMR_NODE_ID_NONE);
    EXPECT_EQ(ni.measureId, mMana);
    EXPECT_EQ(ni.conceptId, OGMR_CONCEPT_ID_NONE);

    ASSERT_EQ(ogmrGraphGetNodeInfo(g, 2u, &ni), OGMR_STATUS_OK);
    EXPECT_EQ(ni.id, 2u);
    EXPECT_EQ(ni.instanceId, OGMR_INSTANCE_ID_NONE);
    EXPECT_EQ(ni.sourceNodeId, OGMR_NODE_ID_NONE);
    EXPECT_EQ(ni.measureId, mFire);
    EXPECT_EQ(ni.conceptId, cBeam);
    ASSERT_EQ(ni.paramCount, 1u);
    ASSERT_NE(ni.params, nullptr);
    EXPECT_DOUBLE_EQ(ni.params[0], 15.0);

    OgmrChannelInfo ci{};
    ASSERT_EQ(ogmrGraphGetChannelAt(g, 0u, &ci), OGMR_STATUS_OK);
    EXPECT_EQ(ci.fromNodeId, 1u);
    EXPECT_EQ(ci.toNodeId, 2u);
    EXPECT_EQ(ci.exitKind, OGMR_EXIT_KIND_NONE);
    EXPECT_EQ(ci.instanceId, OGMR_INSTANCE_ID_NONE);
    EXPECT_DOUBLE_EQ(ci.weight, 1.0);
    EXPECT_DOUBLE_EQ(ci.bandwidth, 10.0);

    OgmrInstanceInfo ii{};
    EXPECT_EQ(ogmrGraphGetInstanceAt(g, 0u, &ii), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrGraphGetInstanceInfo(g, OGMR_INSTANCE_ID_NONE, &ii), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrGraphGetInstanceInfo(g, 1u, &ii), OGMR_STATUS_NOT_FOUND);

    OgmrGraphEntryInfo ei{};
    ASSERT_EQ(ogmrGraphGetEntryAt(g, 0u, &ei), OGMR_STATUS_OK);
    EXPECT_EQ(ei.measureId, mMana);
    EXPECT_DOUBLE_EQ(ei.topologyBandwidth, 10.0);

    // Execute directly built graph.
    struct World {
        double absorbed = 0.0;
        double seenParam = 0.0;
        uint32_t streamCalls = 0u;
    } world{};

    AdapterHooks hooks{};
    hooks.inChannelOpen = [](void*, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext oc) {
        EXPECT_EQ(info->entryIndex, 0u);
        EXPECT_EQ(info->entryCount, 1u);
        EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, info->topologyBandwidth), OGMR_STATUS_OK);
    };
    hooks.inChannelStep = [](void*, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
        EXPECT_EQ(ogmrInChannelContextSupply(ic, info->budget), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
    };
    hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
        auto* w = static_cast<World*>(ud);
        if (oc) {
            ++w->streamCalls;
            if (info->paramCount == 1u && info->params) w->seenParam = info->params[0];
            w->absorbed += info->budget;
            EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrOutChannelContextClose(oc), OGMR_STATUS_OK);
        }
    };
    OgmrAdapter adp = nullptr;
    ASSERT_EQ(buildAdapter(ctx, hooks, &adp), OGMR_STATUS_OK);

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &world), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_EQ(world.streamCalls, 1u);
    EXPECT_DOUBLE_EQ(world.seenParam, 15.0);
    EXPECT_DOUBLE_EQ(world.absorbed, 5.0); // 10 mana * 0.5 conversion rate = 5 fire
    EXPECT_TRUE(exec->isLedgerBalanced(1e-9));

    ogmrExecutionRelease(exec);
    ogmrAdapterRelease(adp);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

TEST(CApiV1, UnifiedGraphMixedGlueNodesInstancesGetInstanceNodeAndOomRollback) {
    TrackingAllocator ta;
    OgmrAllocator alloc = ta.vtable();
    OgmrContextDesc cd{&alloc, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    // Base lexicon with mana, fire, conversion, and 2-param concept "beam".
    OgmrLexiconBuilder lbBase = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbBase), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0u, mFire = 0u;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbBase, sv("mana"), &mMana), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbBase, sv("fire"), &mFire), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lbBase, mMana, mFire, 0.5, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lbBase, mFire, mMana, 1.0, 0.0), OGMR_STATUS_OK);
    OgmrParamDesc beamParams[2] = {
        {sv("range"), OgmrRange{1.0, 20.0}},
        {sv("width"), OgmrRange{0.5, 5.0}}
    };
    OgmrConceptId cBeam = 0u;
    ASSERT_EQ(addSimpleConcept(lbBase, "beam", mFire, &cBeam, 2u, beamParams), OGMR_STATUS_OK);
    OgmrLexicon lexBase = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbBase, &lexBase), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbBase);

    // Build reusable 2-node child graph: node 1 = mana relay, node 2 = beam(params=[10, 2]).
    OgmrGraph child = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexBase, &gb), OGMR_STATUS_OK);
        OgmrNodeId c1 = 0u, c2 = 0u;
        OgmrNodeDesc d1{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        const double pVals[2] = {10.0, 2.0};
        OgmrNodeDesc d2{mFire, cBeam, 0.0, 0.0, 2u, pVals};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d1, &c1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d2, &c2), OGMR_STATUS_OK);
        OgmrChannelDesc ch{c1, c2, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &child), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    // 1) Mixed direct glue node + two instances + GetInstanceNode + error matrix.
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lexBase, &gb), OGMR_STATUS_OK);
    OgmrNodeId nGlue = 0u;
    OgmrNodeDesc dGlue{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dGlue, &nGlue), OGMR_STATUS_OK);
    ASSERT_EQ(nGlue, 1u);

    OgmrInstanceId inst1 = 0u, inst2 = 0u;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, child, &inst1), OGMR_STATUS_OK);
    ASSERT_EQ(inst1, 1u);
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, child, &inst2), OGMR_STATUS_OK);
    ASSERT_EQ(inst2, 2u);

    OgmrNodeId i1n1 = 0u, i1n2 = 0u, i2n1 = 0u, i2n2 = 0u;
    ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, inst1, 1u, &i1n1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, inst1, 2u, &i1n2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, inst2, 1u, &i2n1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, inst2, 2u, &i2n2), OGMR_STATUS_OK);
    EXPECT_EQ(i1n1, 2u);
    EXPECT_EQ(i1n2, 3u);
    EXPECT_EQ(i2n1, 4u);
    EXPECT_EQ(i2n2, 5u);

    // GetInstanceNode error matrix (verify output zeroing on every error).
    OgmrNodeId probeNode = 999u;
    EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(nullptr, inst1, 1u, &probeNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(probeNode, OGMR_NODE_ID_NONE);
    EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gb, inst1, 1u, nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    probeNode = 999u;
    EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gb, OGMR_INSTANCE_ID_NONE, 1u, &probeNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(probeNode, OGMR_NODE_ID_NONE);
    probeNode = 999u;
    EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gb, inst1, OGMR_NODE_ID_NONE, &probeNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(probeNode, OGMR_NODE_ID_NONE);
    probeNode = 999u;
    EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gb, inst2 + 1u, 1u, &probeNode), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(probeNode, OGMR_NODE_ID_NONE);
    probeNode = 999u;
    EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gb, inst1, 3u, &probeNode), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(probeNode, OGMR_NODE_ID_NONE);

    // AddInstance NULL & cross-Context errors.
    OgmrInstanceId badInst = 777u;
    EXPECT_EQ(ogmrGraphBuilderAddInstance(nullptr, child, &badInst), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(badInst, OGMR_INSTANCE_ID_NONE);
    badInst = 777u;
    EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, nullptr, &badInst), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(badInst, OGMR_INSTANCE_ID_NONE);
    EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, child, nullptr), OGMR_STATUS_INVALID_ARGUMENT);

    {
        OgmrContext ctxOther = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctxOther), OGMR_STATUS_OK);
        OgmrLexiconBuilder lbO = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctxOther, &lbO), OGMR_STATUS_OK);
        OgmrMeasureId mO = 0u;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbO, sv("mana"), &mO), OGMR_STATUS_OK);
        OgmrLexicon lexO = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbO, &lexO), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lbO);
        OgmrGraphBuilder gbO = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexO, &gbO), OGMR_STATUS_OK);
        OgmrNodeDesc dO{mO, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nO = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbO, &dO, &nO), OGMR_STATUS_OK);
        OgmrGraph gO = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbO, &gO), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gbO);

        badInst = 777u;
        EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, gO, &badInst), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(badInst, OGMR_INSTANCE_ID_NONE);

        ogmrGraphRelease(gO);
        ogmrLexiconRelease(lexO);
        ogmrContextRelease(ctxOther);
    }

    // AddInstance missing measure / missing concept in target lexicon (same Context!).
    {
        OgmrLexiconBuilder lbExt = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbExt), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderImport(lbExt, lexBase), OGMR_STATUS_OK);
        OgmrMeasureId mVoid = 0u;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbExt, sv("void"), &mVoid), OGMR_STATUS_OK);
        OgmrConceptId cExtraConcept = 0u;
        ASSERT_EQ(addSimpleConcept(lbExt, "extra_beam", mFire, &cExtraConcept), OGMR_STATUS_OK);
        OgmrLexicon lexExt = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbExt, &lexExt), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lbExt);

        // Child graph using mVoid (missing in lexBase).
        OgmrGraph gMissingMeasure = nullptr;
        {
            OgmrGraphBuilder gbM = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lexExt, &gbM), OGMR_STATUS_OK);
            OgmrNodeDesc dM{mVoid, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
            OgmrNodeId nM = 0u;
            ASSERT_EQ(ogmrGraphBuilderAddNode(gbM, &dM, &nM), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderBuild(gbM, &gMissingMeasure), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gbM);
        }
        // Child graph using mFire (present in lexBase) + cExtraConcept (missing in lexBase).
        OgmrGraph gMissingConcept = nullptr;
        {
            OgmrGraphBuilder gbC = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lexExt, &gbC), OGMR_STATUS_OK);
            OgmrNodeDesc dC{mFire, cExtraConcept, 0.0, 0.0, 0u, nullptr};
            OgmrNodeId nC = 0u;
            ASSERT_EQ(ogmrGraphBuilderAddNode(gbC, &dC, &nC), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderBuild(gbC, &gMissingConcept), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gbC);
        }

        badInst = 777u;
        EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, gMissingMeasure, &badInst), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(badInst, OGMR_INSTANCE_ID_NONE);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
        EXPECT_EQ(ve.instanceId, 3u);
        EXPECT_EQ(ve.nodeId, 6u);
        EXPECT_EQ(ve.measureId, mVoid);

        badInst = 777u;
        EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, gMissingConcept, &badInst), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(badInst, OGMR_INSTANCE_ID_NONE);

        ogmrGraphRelease(gMissingConcept);
        ogmrGraphRelease(gMissingMeasure);
        ogmrLexiconRelease(lexExt);
    }

    // Wire glue -> inst1, glue -> inst2, and inst1.beam[FLOW] -> inst2.relay; build and execute.
    OgmrChannelDesc ch1{nGlue, i1n1, OGMR_EXIT_KIND_NONE, 0.5, 20.0};
    OgmrChannelDesc ch2{nGlue, i2n1, OGMR_EXIT_KIND_NONE, 0.5, 20.0};
    OgmrChannelDesc ch3{i1n2, i2n1, OGMR_EXIT_KIND_FLOW, 0.25, 10.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch3), OGMR_STATUS_OK);

    OgmrGraph gMixed = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gMixed), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(gb);

    EXPECT_EQ(ogmrGraphGetNodeCount(gMixed), 5u);
    EXPECT_EQ(ogmrGraphGetChannelCount(gMixed), 5u); // 2 expanded + 3 direct
    EXPECT_EQ(ogmrGraphGetInstanceCount(gMixed), 2u);
    EXPECT_EQ(ogmrGraphGetEntryCount(gMixed), 1u);

    double totalAbsorbed = 0.0;
    AdapterHooks hooks{};
    hooks.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ic) {
        EXPECT_EQ(ogmrInChannelContextSupply(ic, 16.0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
    };
    hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
        if (!oc) return;
        *static_cast<double*>(ud) += info->budget;
        EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrOutChannelContextClose(oc), OGMR_STATUS_OK);
    };
    OgmrAdapter adp = nullptr;
    ASSERT_EQ(buildAdapter(ctx, hooks, &adp), OGMR_STATUS_OK);
    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(gMixed, adp, nullptr, &exec), OGMR_STATUS_OK);
    for (int step = 0; step < 4 && ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE; ++step) {
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &totalAbsorbed), OGMR_STATUS_OK);
    }
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    // 16 mana splits 8 -> inst1, 8 -> inst2.
    // inst1 converts 8 mana -> 4 fire: 0.75 (3.0 fire) absorbed, 0.25 FLOW (1.0 fire -> 1.0 mana) -> inst2.
    // inst2 receives 8 + 1 = 9 mana (<= B=10) -> 4.5 fire absorbed. Total absorbed = 7.5 fire.
    EXPECT_NEAR(totalAbsorbed, 7.5, 1e-9);
    EXPECT_TRUE(exec->isLedgerBalanced(1e-9));
    ogmrExecutionRelease(exec);
    ogmrGraphRelease(gMixed);

    // 2) OOM atomic rollback sweep on ogmrGraphBuilderAddInstance.
    {
        OgmrGraphBuilder gbOom = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexBase, &gbOom), OGMR_STATUS_OK);
        OgmrNodeId baseIn = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbOom, &dGlue, &baseIn), OGMR_STATUS_OK);
        OgmrInstanceId baseInst = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gbOom, child, &baseInst), OGMR_STATUS_OK);
        OgmrNodeId baseInstN1 = 0u;
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gbOom, baseInst, 1u, &baseInstN1), OGMR_STATUS_OK);
        OgmrChannelDesc baseCh{baseIn, baseInstN1, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbOom, &baseCh), OGMR_STATUS_OK);

        uint32_t oomHits = 0u;
        bool succeeded = false;
        for (size_t offset = 0u; offset < 128u; ++offset) {
            size_t startOps = 0u;
            {
                std::lock_guard<std::mutex> lk(ta.mu);
                startOps = ta.totalAllocOps;
                ta.failAtCall = startOps + offset;
            }
            OgmrInstanceId oomInst = 999u;
            const OgmrStatus st = ogmrGraphBuilderAddInstance(gbOom, child, &oomInst);
            {
                std::lock_guard<std::mutex> lk(ta.mu);
                ta.failAtCall = std::numeric_limits<size_t>::max();
            }
            if (st == OGMR_STATUS_OUT_OF_MEMORY) {
                ++oomHits;
                EXPECT_EQ(oomInst, OGMR_INSTANCE_ID_NONE);
                // Existing staged state must remain 100% intact and buildable.
                OgmrNodeId checkN1 = 0u;
                EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gbOom, baseInst, 1u, &checkN1), OGMR_STATUS_OK);
                EXPECT_EQ(checkN1, 2u);
                OgmrNodeId checkMissing = 999u;
                EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gbOom, baseInst + 1u, 1u, &checkMissing), OGMR_STATUS_NOT_FOUND);
                EXPECT_EQ(checkMissing, OGMR_NODE_ID_NONE);

                OgmrGraph probeG = nullptr;
                ASSERT_EQ(ogmrGraphBuilderBuild(gbOom, &probeG), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrGraphGetNodeCount(probeG), 3u);
                EXPECT_EQ(ogmrGraphGetChannelCount(probeG), 2u);
                EXPECT_EQ(ogmrGraphGetInstanceCount(probeG), 1u);
                ogmrGraphRelease(probeG);
            } else {
                ASSERT_EQ(st, OGMR_STATUS_OK);
                EXPECT_EQ(oomInst, 2u);
                succeeded = true;
                break;
            }
        }
        EXPECT_GE(oomHits, 1u);
        EXPECT_TRUE(succeeded);

        OgmrGraph finalG = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbOom, &finalG), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetNodeCount(finalG), 5u);
        EXPECT_EQ(ogmrGraphGetChannelCount(finalG), 3u);
        EXPECT_EQ(ogmrGraphGetInstanceCount(finalG), 2u);
        ogmrGraphRelease(finalG);
        ogmrGraphBuilderRelease(gbOom);
    }

    ogmrAdapterRelease(adp);
    ogmrGraphRelease(child);
    ogmrLexiconRelease(lexBase);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

TEST(CApiV1, UnifiedGraphThreeLevelNestedCompositionAndBidirectionalProvenance) {
    TrackingAllocator ta;
    OgmrAllocator alloc = ta.vtable();
    OgmrContextDesc cd{&alloc, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0u, mFire = 0u;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mMana, mFire, 0.5, 0.0), OGMR_STATUS_OK);
    OgmrParamDesc beamParam{sv("range"), OgmrRange{1.0, 30.0}};
    OgmrConceptId cBeam = 0u;
    ASSERT_EQ(addSimpleConcept(lb, "fire_beam", mFire, &cBeam, 1u, &beamParam), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Build 3-level nested composition via C API: rootC -> midC -> leafC.
    OgmrGraph leafC = nullptr, midC = nullptr, rootC = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId n1 = 0u, n2 = 0u;
        OgmrNodeDesc dIn{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        const double p = 15.0;
        OgmrNodeDesc dBeam{mFire, cBeam, 0.0, 0.0, 1u, &p};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dBeam, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc ch{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &leafC), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId nMid = 0u;
        OgmrNodeDesc dMid{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dMid, &nMid), OGMR_STATUS_OK);
        OgmrInstanceId instLeaf = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, leafC, &instLeaf), OGMR_STATUS_OK);
        OgmrNodeId leafEntry = 0u;
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, instLeaf, 1u, &leafEntry), OGMR_STATUS_OK);
        OgmrChannelDesc ch{nMid, leafEntry, OGMR_EXIT_KIND_NONE, 1.0, 12.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &midC), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId nRoot = 0u;
        OgmrNodeDesc dRoot{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dRoot, &nRoot), OGMR_STATUS_OK);
        OgmrInstanceId instMid = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, midC, &instMid), OGMR_STATUS_OK);
        OgmrNodeId midEntry = 0u;
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, instMid, 1u, &midEntry), OGMR_STATUS_OK);
        OgmrChannelDesc ch{nRoot, midEntry, OGMR_EXIT_KIND_NONE, 1.0, 18.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &rootC), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    // Build identical 3-level nested composition via JSON nested subgraphs (omitting inner format/lexicon AND root lexicon).
    const char* nestedJson = R"JSON({
        "format": "ogmr-graph/1.0.0",
        "subgraphs": {
            "sub.mid": {
                "subgraphs": {
                    "sub.leaf": {
                        "nodes": [
                            { "name": "leaf_in", "measure": "mana" },
                            { "name": "beam", "concept": "fire_beam", "params": [15.0] }
                        ],
                        "channels": [
                            { "from": "leaf_in", "to": "beam", "weight": 1.0, "bandwidth": 10.0 }
                        ]
                    }
                },
                "nodes": [
                    { "name": "mid_in", "measure": "mana" }
                ],
                "instances": [
                    { "graph": "sub.leaf", "name": "leaf_inst" }
                ],
                "channels": [
                    { "from": "mid_in", "to": { "instance": "leaf_inst", "node": "leaf_in" }, "weight": 1.0, "bandwidth": 12.0 }
                ]
            }
        },
        "nodes": [
            { "name": "root_in", "measure": "mana" }
        ],
        "instances": [
            { "graph": "sub.mid", "name": "mid_inst" }
        ],
        "channels": [
            { "from": "root_in", "to": { "instance": "mid_inst", "node": "mid_in" }, "weight": 1.0, "bandwidth": 18.0 }
        ]
    })JSON";
    OgmrGraph rootJson = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrJsonError jerr{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(nestedJson), &jerr), OGMR_STATUS_OK);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &rootJson), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    auto verifyBidirectionalProvenance = [&](OgmrGraph root, OgmrGraph expectedMid, OgmrGraph expectedLeaf) {
        EXPECT_EQ(ogmrGraphGetNodeCount(root), 4u);
        EXPECT_EQ(ogmrGraphGetChannelCount(root), 3u);
        EXPECT_EQ(ogmrGraphGetInstanceCount(root), 1u);
        EXPECT_EQ(ogmrGraphGetEntryCount(root), 1u);

        OgmrGraphEntryInfo ei{};
        ASSERT_EQ(ogmrGraphGetEntryAt(root, 0u, &ei), OGMR_STATUS_OK);
        EXPECT_EQ(ei.measureId, mMana);
        EXPECT_DOUBLE_EQ(ei.topologyBandwidth, 10.0);

        // Top-down traversal: root -> mid -> leaf.
        OgmrInstanceInfo rootInstAt{}, rootInstInfo{};
        ASSERT_EQ(ogmrGraphGetInstanceAt(root, 0u, &rootInstAt), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphGetInstanceInfo(root, 1u, &rootInstInfo), OGMR_STATUS_OK);
        EXPECT_EQ(rootInstAt.id, 1u);
        EXPECT_EQ(rootInstAt.firstNodeId, 2u);
        EXPECT_EQ(rootInstAt.nodeCount, 3u);
        EXPECT_EQ(rootInstAt.graph, rootInstInfo.graph);
        ASSERT_NE(rootInstInfo.graph, nullptr);
        if (expectedMid) { EXPECT_EQ(rootInstInfo.graph, expectedMid); }

        OgmrGraph mid = rootInstInfo.graph;
        EXPECT_EQ(ogmrGraphGetNodeCount(mid), 3u);
        EXPECT_EQ(ogmrGraphGetChannelCount(mid), 2u);
        EXPECT_EQ(ogmrGraphGetInstanceCount(mid), 1u);
        EXPECT_EQ(ogmrGraphGetEntryCount(mid), 1u);

        OgmrInstanceInfo midInstInfo{};
        ASSERT_EQ(ogmrGraphGetInstanceInfo(mid, 1u, &midInstInfo), OGMR_STATUS_OK);
        EXPECT_EQ(midInstInfo.id, 1u);
        EXPECT_EQ(midInstInfo.firstNodeId, 2u);
        EXPECT_EQ(midInstInfo.nodeCount, 2u);
        ASSERT_NE(midInstInfo.graph, nullptr);
        if (expectedLeaf) { EXPECT_EQ(midInstInfo.graph, expectedLeaf); }

        OgmrGraph leaf = midInstInfo.graph;
        EXPECT_EQ(ogmrGraphGetNodeCount(leaf), 2u);
        EXPECT_EQ(ogmrGraphGetChannelCount(leaf), 1u);
        EXPECT_EQ(ogmrGraphGetInstanceCount(leaf), 0u);
        EXPECT_EQ(ogmrGraphGetEntryCount(leaf), 1u);

        // Bottom-up node provenance: walk unified node 4 (root) -> node 3 (mid) -> node 2 (leaf, instanceId == 0).
        OgmrNodeInfo n1{}, n2{}, n3{}, n4{};
        ASSERT_EQ(ogmrGraphGetNodeInfo(root, 1u, &n1), OGMR_STATUS_OK);
        EXPECT_EQ(n1.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(n1.sourceNodeId, OGMR_NODE_ID_NONE);

        ASSERT_EQ(ogmrGraphGetNodeInfo(root, 2u, &n2), OGMR_STATUS_OK);
        EXPECT_EQ(n2.instanceId, 1u);
        EXPECT_EQ(n2.sourceNodeId, 1u);
        OgmrNodeInfo midN1{};
        ASSERT_EQ(ogmrGraphGetNodeInfo(mid, n2.sourceNodeId, &midN1), OGMR_STATUS_OK);
        EXPECT_EQ(midN1.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(midN1.sourceNodeId, OGMR_NODE_ID_NONE);

        ASSERT_EQ(ogmrGraphGetNodeInfo(root, 3u, &n3), OGMR_STATUS_OK);
        EXPECT_EQ(n3.instanceId, 1u);
        EXPECT_EQ(n3.sourceNodeId, 2u);
        OgmrNodeInfo midN2{};
        ASSERT_EQ(ogmrGraphGetNodeInfo(mid, n3.sourceNodeId, &midN2), OGMR_STATUS_OK);
        EXPECT_EQ(midN2.instanceId, 1u);
        EXPECT_EQ(midN2.sourceNodeId, 1u);
        OgmrNodeInfo leafN1{};
        ASSERT_EQ(ogmrGraphGetNodeInfo(leaf, midN2.sourceNodeId, &leafN1), OGMR_STATUS_OK);
        EXPECT_EQ(leafN1.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(leafN1.sourceNodeId, OGMR_NODE_ID_NONE);

        ASSERT_EQ(ogmrGraphGetNodeInfo(root, 4u, &n4), OGMR_STATUS_OK);
        EXPECT_EQ(n4.instanceId, 1u);
        EXPECT_EQ(n4.sourceNodeId, 3u);
        EXPECT_EQ(n4.conceptId, cBeam);
        ASSERT_EQ(n4.paramCount, 1u);
        EXPECT_DOUBLE_EQ(n4.params[0], 15.0);
        OgmrNodeInfo midN3{};
        ASSERT_EQ(ogmrGraphGetNodeInfo(mid, n4.sourceNodeId, &midN3), OGMR_STATUS_OK);
        EXPECT_EQ(midN3.instanceId, 1u);
        EXPECT_EQ(midN3.sourceNodeId, 2u);
        OgmrNodeInfo leafN2{};
        ASSERT_EQ(ogmrGraphGetNodeInfo(leaf, midN3.sourceNodeId, &leafN2), OGMR_STATUS_OK);
        EXPECT_EQ(leafN2.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(leafN2.sourceNodeId, OGMR_NODE_ID_NONE);
        EXPECT_EQ(leafN2.conceptId, cBeam);
        ASSERT_EQ(leafN2.paramCount, 1u);
        EXPECT_DOUBLE_EQ(leafN2.params[0], 15.0);

        // Channel provenance across all 3 levels: expanded channels carry instanceId == 1, direct channels carry 0.
        uint32_t rootDirectCh = 0u, rootExpandedCh = 0u;
        for (uint32_t i = 0u; i < ogmrGraphGetChannelCount(root); ++i) {
            OgmrChannelInfo ci{};
            ASSERT_EQ(ogmrGraphGetChannelAt(root, i, &ci), OGMR_STATUS_OK);
            if (ci.fromNodeId == 1u && ci.toNodeId == 2u) {
                EXPECT_EQ(ci.instanceId, OGMR_INSTANCE_ID_NONE);
                EXPECT_DOUBLE_EQ(ci.bandwidth, 18.0);
                ++rootDirectCh;
            } else {
                EXPECT_EQ(ci.instanceId, 1u);
                ++rootExpandedCh;
            }
        }
        EXPECT_EQ(rootDirectCh, 1u);
        EXPECT_EQ(rootExpandedCh, 2u);

        uint32_t midDirectCh = 0u, midExpandedCh = 0u;
        for (uint32_t i = 0u; i < ogmrGraphGetChannelCount(mid); ++i) {
            OgmrChannelInfo ci{};
            ASSERT_EQ(ogmrGraphGetChannelAt(mid, i, &ci), OGMR_STATUS_OK);
            if (ci.fromNodeId == 1u && ci.toNodeId == 2u) {
                EXPECT_EQ(ci.instanceId, OGMR_INSTANCE_ID_NONE);
                EXPECT_DOUBLE_EQ(ci.bandwidth, 12.0);
                ++midDirectCh;
            } else {
                EXPECT_EQ(ci.instanceId, 1u);
                EXPECT_DOUBLE_EQ(ci.bandwidth, 10.0);
                ++midExpandedCh;
            }
        }
        EXPECT_EQ(midDirectCh, 1u);
        EXPECT_EQ(midExpandedCh, 1u);

        OgmrChannelInfo leafCh{};
        ASSERT_EQ(ogmrGraphGetChannelAt(leaf, 0u, &leafCh), OGMR_STATUS_OK);
        EXPECT_EQ(leafCh.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_DOUBLE_EQ(leafCh.bandwidth, 10.0);
    };

    verifyBidirectionalProvenance(rootC, midC, leafC);
    verifyBidirectionalProvenance(rootJson, nullptr, nullptr);

    // Execute both rootC and rootJson and confirm identical runtime results.
    AdapterHooks hooks{};
    hooks.inChannelOpen = [](void*, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext oc) {
        EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, info->topologyBandwidth), OGMR_STATUS_OK);
    };
    hooks.inChannelStep = [](void*, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
        EXPECT_EQ(ogmrInChannelContextSupply(ic, info->budget), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
    };
    hooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
        if (!oc) return;
        *static_cast<double*>(ud) += info->budget;
        EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrOutChannelContextClose(oc), OGMR_STATUS_OK);
    };
    OgmrAdapter adp = nullptr;
    ASSERT_EQ(buildAdapter(ctx, hooks, &adp), OGMR_STATUS_OK);

    auto runGraph = [&](OgmrGraph g) -> double {
        double absorbed = 0.0;
        OgmrExecution exec = nullptr;
        EXPECT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        if (!exec) return -1.0;
        for (int step = 0; step < 4 && ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE; ++step) {
            EXPECT_EQ(ogmrExecutionStep(exec, 1.0, &absorbed), OGMR_STATUS_OK);
        }
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_TRUE(exec->isLedgerBalanced(1e-9));
        ogmrExecutionRelease(exec);
        return absorbed;
    };
    EXPECT_DOUBLE_EQ(runGraph(rootC), 5.0);
    EXPECT_DOUBLE_EQ(runGraph(rootJson), 5.0);

    // Borrowed child graph AddRef lifetime survival after releasing root parent (rootJson is sole owner!).
    OgmrInstanceInfo jMidInfo{}, jLeafInfo{};
    ASSERT_EQ(ogmrGraphGetInstanceInfo(rootJson, 1u, &jMidInfo), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphGetInstanceInfo(jMidInfo.graph, 1u, &jLeafInfo), OGMR_STATUS_OK);
    OgmrGraph retainedMid = jMidInfo.graph;
    OgmrGraph retainedLeaf = jLeafInfo.graph;
    ogmrGraphAddRef(retainedMid);
    ogmrGraphAddRef(retainedLeaf);

    // Release rootJson; retainedMid and retainedLeaf MUST stay alive, queryable, and executable.
    ogmrGraphRelease(rootJson);
    EXPECT_EQ(ogmrGraphGetNodeCount(retainedMid), 3u);
    EXPECT_EQ(ogmrGraphGetInstanceCount(retainedMid), 1u);
    EXPECT_DOUBLE_EQ(runGraph(retainedMid), 5.0);

    // Release retainedMid; retainedLeaf MUST STILL stay alive, queryable, and executable.
    ogmrGraphRelease(retainedMid);
    EXPECT_EQ(ogmrGraphGetNodeCount(retainedLeaf), 2u);
    EXPECT_EQ(ogmrGraphGetInstanceCount(retainedLeaf), 0u);
    OgmrNodeInfo survivingLeafBeam{};
    ASSERT_EQ(ogmrGraphGetNodeInfo(retainedLeaf, 2u, &survivingLeafBeam), OGMR_STATUS_OK);
    EXPECT_EQ(survivingLeafBeam.conceptId, cBeam);
    ASSERT_EQ(survivingLeafBeam.paramCount, 1u);
    EXPECT_DOUBLE_EQ(survivingLeafBeam.params[0], 15.0);
    EXPECT_DOUBLE_EQ(runGraph(retainedLeaf), 5.0);
    ogmrGraphRelease(retainedLeaf);

    ogmrAdapterRelease(adp);
    ogmrGraphRelease(rootC);
    ogmrGraphRelease(midC);
    ogmrGraphRelease(leafC);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

namespace {
std::atomic<uint32_t> gZeroEntryCallbackHits{0u};
} // namespace

TEST(CApiV1, UnifiedGraphZeroEntryReusableRoundTripAndExecutionRejection) {
    TrackingAllocator ta;
    OgmrAllocator alloc = ta.vtable();
    OgmrContextDesc cd{&alloc, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0u, mFire = 0u;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mMana, mFire, 0.5, 0.0), OGMR_STATUS_OK);
    OgmrParamDesc beamParam{sv("range"), OgmrRange{1.0, 25.0}};
    OgmrConceptId cSensor = 0u, cBeam = 0u;
    ASSERT_EQ(addSimpleConcept(lb, "sensor", mMana, &cSensor), OGMR_STATUS_OK);
    ASSERT_EQ(addSimpleConcept(lb, "beam", mFire, &cBeam, 1u, &beamParam), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Build a 2-node 0-entry reusable actuator chain: sensor ->[MATCH, w=0.75, B=6.0] beam(param=12.5, threshold=1.5, leak=0.5).
    OgmrGraph reusable = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId nSensor = 0u, nBeam = 0u;
        OgmrNodeDesc dSensor{mMana, cSensor, 0.0, 0.0, 0u, nullptr};
        const double pVal = 12.5;
        OgmrNodeDesc dBeam{mFire, cBeam, 1.5, 0.5, 1u, &pVal};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dSensor, &nSensor), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dBeam, &nBeam), OGMR_STATUS_OK);
        OgmrChannelDesc ch{nSensor, nBeam, OGMR_EXIT_KIND_MATCH, 0.75, 6.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &reusable), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    EXPECT_EQ(ogmrGraphGetNodeCount(reusable), 2u);
    EXPECT_EQ(ogmrGraphGetChannelCount(reusable), 1u);
    EXPECT_EQ(ogmrGraphGetInstanceCount(reusable), 0u);
    EXPECT_EQ(ogmrGraphGetEntryCount(reusable), 0u);
    OgmrGraphEntryInfo ei{};
    EXPECT_EQ(ogmrGraphGetEntryAt(reusable, 0u, &ei), OGMR_STATUS_INVALID_ARGUMENT);

    // ogmrExecutionCreate MUST check parameter validation precedence before 0-entry rejection,
    // zero outExecution on every failure, and fire ZERO callbacks across all 10 adapter hooks.
    AdapterHooks countingHooks{};
    countingHooks.inChannelOpen = [](void*, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext) {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
    };
    countingHooks.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext) {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
    };
    countingHooks.inChannelClose = [](void*, const OgmrInChannelCloseInfo*) {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
    };
    countingHooks.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
    };
    countingHooks.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
    };
    countingHooks.outChannelStream = [](void*, const OgmrOutChannelStreamInfo*, OgmrOutChannelContext) {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
    };
    countingHooks.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
    };
    countingHooks.mergeLoci = [](void*, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink) -> OgmrBool {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
        return OGMR_FALSE;
    };
    countingHooks.diagnostic = [](void*, const OgmrDiagnostic*) {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
    };
    countingHooks.cancelResidual = [](void*, const OgmrCancelResidualInfo*) {
        gZeroEntryCallbackHits.fetch_add(1u, std::memory_order_relaxed);
    };
    OgmrAdapter countingAdp = nullptr;
    ASSERT_EQ(buildAdapter(ctx, countingHooks, &countingAdp), OGMR_STATUS_OK);

    OgmrContext foreignCtx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &foreignCtx), OGMR_STATUS_OK);
    OgmrAdapter foreignAdp = nullptr;
    ASSERT_EQ(buildAdapter(foreignCtx, countingHooks, &foreignAdp), OGMR_STATUS_OK);

    // (a) Invalid stepMode takes precedence over 0-entry rejection -> INVALID_ARGUMENT, 0 callbacks.
    OgmrExecutionDesc badStepModeDesc{};
    badStepModeDesc.stepMode = static_cast<OgmrStepMode>(0xFFFFFFFFu);
    gZeroEntryCallbackHits.store(0u, std::memory_order_relaxed);
    OgmrExecution rejectedExec = reinterpret_cast<OgmrExecution>(static_cast<uintptr_t>(0x1234u));
    EXPECT_EQ(ogmrExecutionCreate(reusable, countingAdp, &badStepModeDesc, &rejectedExec), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(rejectedExec, nullptr);
    EXPECT_EQ(gZeroEntryCallbackHits.load(std::memory_order_relaxed), 0u);

    // (b) Foreign-Context Adapter takes precedence over 0-entry rejection -> INVALID_ARGUMENT, 0 callbacks.
    gZeroEntryCallbackHits.store(0u, std::memory_order_relaxed);
    rejectedExec = reinterpret_cast<OgmrExecution>(static_cast<uintptr_t>(0x2345u));
    EXPECT_EQ(ogmrExecutionCreate(reusable, foreignAdp, nullptr, &rejectedExec), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(rejectedExec, nullptr);
    EXPECT_EQ(gZeroEntryCallbackHits.load(std::memory_order_relaxed), 0u);

    // (c) Valid args on 0-entry graph -> VALIDATION_FAILED, 0 callbacks.
    gZeroEntryCallbackHits.store(0u, std::memory_order_relaxed);
    rejectedExec = reinterpret_cast<OgmrExecution>(static_cast<uintptr_t>(0x3456u));
    EXPECT_EQ(ogmrExecutionCreate(reusable, countingAdp, nullptr, &rejectedExec), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(rejectedExec, nullptr);
    EXPECT_EQ(gZeroEntryCallbackHits.load(std::memory_order_relaxed), 0u);

    // Lossless DumpJson -> LoadJson -> Build round-trip on 0-entry graph.
    std::string dumped;
    ASSERT_EQ(ogmrGraphDumpJson(reusable, collectStringSink, &dumped), OGMR_STATUS_OK);
    ASSERT_FALSE(dumped.empty());

    OgmrGraph roundTripped = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrJsonError jerr{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(dumped), &jerr), OGMR_STATUS_OK);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &roundTripped), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }
    EXPECT_EQ(ogmrGraphGetNodeCount(roundTripped), 2u);
    EXPECT_EQ(ogmrGraphGetChannelCount(roundTripped), 1u);
    EXPECT_EQ(ogmrGraphGetEntryCount(roundTripped), 0u);

    OgmrNodeInfo rtBeam{};
    ASSERT_EQ(ogmrGraphGetNodeInfo(roundTripped, 2u, &rtBeam), OGMR_STATUS_OK);
    EXPECT_EQ(rtBeam.measureId, mFire);
    EXPECT_EQ(rtBeam.conceptId, cBeam);
    EXPECT_DOUBLE_EQ(rtBeam.threshold, 1.5);
    EXPECT_DOUBLE_EQ(rtBeam.leak, 0.5);
    ASSERT_EQ(rtBeam.paramCount, 1u);
    EXPECT_DOUBLE_EQ(rtBeam.params[0], 12.5);

    OgmrChannelInfo rtCh{};
    ASSERT_EQ(ogmrGraphGetChannelAt(roundTripped, 0u, &rtCh), OGMR_STATUS_OK);
    EXPECT_EQ(rtCh.fromNodeId, 1u);
    EXPECT_EQ(rtCh.toNodeId, 2u);
    EXPECT_EQ(rtCh.exitKind, OGMR_EXIT_KIND_MATCH);
    EXPECT_DOUBLE_EQ(rtCh.weight, 0.75);
    EXPECT_DOUBLE_EQ(rtCh.bandwidth, 6.0);

    gZeroEntryCallbackHits.store(0u, std::memory_order_relaxed);
    rejectedExec = reinterpret_cast<OgmrExecution>(static_cast<uintptr_t>(0x5678u));
    EXPECT_EQ(ogmrExecutionCreate(roundTripped, countingAdp, nullptr, &rejectedExec), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(rejectedExec, nullptr);
    EXPECT_EQ(gZeroEntryCallbackHits.load(std::memory_order_relaxed), 0u);
    ogmrAdapterRelease(foreignAdp);
    ogmrContextRelease(foreignCtx);
    ogmrAdapterRelease(countingAdp);

    // Compose the round-tripped 0-entry reusable graph via AddInstance under an executable parent and execute!
    OgmrGraph parent = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0u;
        OgmrNodeDesc dIn{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dIn, &nIn), OGMR_STATUS_OK);
        OgmrInstanceId inst = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, roundTripped, &inst), OGMR_STATUS_OK);
        OgmrNodeId sensorNode = 0u;
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, inst, 1u, &sensorNode), OGMR_STATUS_OK);
        OgmrChannelDesc ch{nIn, sensorNode, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &parent), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }
    EXPECT_EQ(ogmrGraphGetEntryCount(parent), 1u);

    struct ExecOut {
        uint32_t sensorCalls = 0u;
        uint32_t beamPulses = 0u;
        double beamDelivered = 0.0;
    } out{};

    AdapterHooks runHooks{};
    runHooks.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ic) {
        EXPECT_EQ(ogmrInChannelContextSupply(ic, 6.0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
    };
    runHooks.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
        if (!oc) return;
        EXPECT_NE(info->conceptId, OGMR_CONCEPT_ID_NONE);
        auto* o = static_cast<ExecOut*>(ud);
        ++o->sensorCalls;
        const char hit[] = "hit";
        EXPECT_EQ(ogmrOutChannelContextAddMatch(oc, OgmrBytesView{hit, 3u}, 1.0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrOutChannelContextClose(oc), OGMR_STATUS_OK);
    };
    runHooks.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext oc) {
        if (!oc) return;
        EXPECT_NE(info->conceptId, OGMR_CONCEPT_ID_NONE);
        auto* o = static_cast<ExecOut*>(ud);
        ++o->beamPulses;
        o->beamDelivered += info->budget;
        EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
    };
    OgmrAdapter runAdp = nullptr;
    ASSERT_EQ(buildAdapter(ctx, runHooks, &runAdp), OGMR_STATUS_OK);

    OgmrExecutionDesc ed{OgmrBytesView{nullptr, 0u}, 0ull, OGMR_STEP_MODE_FIXED};
    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(parent, runAdp, &ed, &exec), OGMR_STATUS_OK);
    for (int step = 0; step < 128 && ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE; ++step) {
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &out), OGMR_STATUS_OK);
    }
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_EQ(out.sensorCalls, 1u);
    EXPECT_EQ(out.beamPulses, 1u);
    // 6 mana -> sensor MATCH(1.0) -> weight 0.75 (4.5 mana <= B=6) -> *0.5 rate = 2.25 fire;
    // continuous LIF kept gain 2.25 * (1 - exp(-0.5)) / 0.5 ~= 1.77 >= threshold 1.5 -> 1 pulse of 1.5 fire, remainder leaks out cleanly.
    EXPECT_NEAR(out.beamDelivered, 1.5, 1e-9);
    EXPECT_TRUE(exec->isLedgerBalanced(1e-9));

    ogmrExecutionRelease(exec);
    ogmrAdapterRelease(runAdp);
    ogmrGraphRelease(parent);
    ogmrGraphRelease(roundTripped);
    ogmrGraphRelease(reusable);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

TEST(CApiV1, UnifiedChoice2AJsonOmitsLexiconMetadataAndRoundTrips) {
    TrackingAllocator ta;
    OgmrAllocator alloc = ta.vtable();
    OgmrContextDesc cd{&alloc, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    // 1) Load anonymous lexicon JSON (no "id" field) and verify DumpJson omits "id" and "ogmr.lexicon".
    const char* anonLexJson = R"JSON({
        "format": "ogmr-lexicon/1.0.0",
        "measures": [
            { "name": "mana" },
            { "name": "fire" }
        ],
        "conversions": [
            { "from": "mana", "to": "fire", "rate": 0.5, "loss": 0.0 }
        ],
        "concepts": [
            {
                "name": "beam",
                "allowedMeasures": ["fire"],
                "params": [
                    { "name": "range", "min": 1.0, "max": 20.0 }
                ]
            }
        ]
    })JSON";
    OgmrLexicon lex1 = nullptr;
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrJsonError jerr{};
        ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(anonLexJson), &jerr), OGMR_STATUS_OK);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex1), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
    }

    std::string dumpedLex;
    ASSERT_EQ(ogmrLexiconDumpJson(lex1, collectStringSink, &dumpedLex), OGMR_STATUS_OK);
    EXPECT_NE(dumpedLex.find("\"ogmr-lexicon/1.0.0\""), std::string::npos);
    EXPECT_EQ(dumpedLex.find("\"id\""), std::string::npos);
    EXPECT_EQ(dumpedLex.find("ogmr.lexicon"), std::string::npos);

    // Round-trip dumped lexicon JSON cleanly.
    OgmrLexicon lex2 = nullptr;
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrJsonError jerr{};
        ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, sv(dumpedLex), &jerr), OGMR_STATUS_OK);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex2), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
    }
    EXPECT_EQ(ogmrLexiconGetMeasureCount(lex2), 2u);
    EXPECT_EQ(ogmrLexiconGetConversionCount(lex2), 1u);
    EXPECT_EQ(ogmrLexiconGetConceptCount(lex2), 1u);

    // 2) Load root graph JSON omitting both "lexicon" and "id" (Choice 2A), verify DumpJson omits them too.
    const char* anonGraphJson = R"JSON({
        "format": "ogmr-graph/1.0.0",
        "nodes": [
            { "name": "in_mana", "measure": "mana" },
            { "name": "out_beam", "concept": "beam", "params": { "range": 12.0 } }
        ],
        "channels": [
            { "from": "in_mana", "to": "out_beam", "weight": 1.0, "bandwidth": 8.0 }
        ]
    })JSON";
    OgmrGraph g1 = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex1, &gb), OGMR_STATUS_OK);
        OgmrJsonError jerr{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(anonGraphJson), &jerr), OGMR_STATUS_OK);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g1), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    std::string dumpedGraph;
    ASSERT_EQ(ogmrGraphDumpJson(g1, collectStringSink, &dumpedGraph), OGMR_STATUS_OK);
    EXPECT_NE(dumpedGraph.find("\"ogmr-graph/1.0.0\""), std::string::npos);
    EXPECT_EQ(dumpedGraph.find("\"lexicon\""), std::string::npos);
    EXPECT_EQ(dumpedGraph.find("\"id\""), std::string::npos);
    EXPECT_EQ(dumpedGraph.find("ogmr.lexicon"), std::string::npos);

    // Round-trip dumped graph JSON against lex2 cleanly.
    OgmrGraph g2 = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex2, &gb), OGMR_STATUS_OK);
        OgmrJsonError jerr{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(dumpedGraph), &jerr), OGMR_STATUS_OK);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g2), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }
    EXPECT_EQ(ogmrGraphGetNodeCount(g2), 2u);
    EXPECT_EQ(ogmrGraphGetChannelCount(g2), 1u);
    EXPECT_EQ(ogmrGraphGetEntryCount(g2), 1u);
    OgmrGraphEntryInfo ei{};
    ASSERT_EQ(ogmrGraphGetEntryAt(g2, 0u, &ei), OGMR_STATUS_OK);
    EXPECT_DOUBLE_EQ(ei.topologyBandwidth, 8.0);

    ogmrGraphRelease(g2);
    ogmrGraphRelease(g1);
    ogmrLexiconRelease(lex2);
    ogmrLexiconRelease(lex1);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

TEST(CApiV1, UnifiedGraphJsonNestedSubgraphsErrorMatrix) {
    TrackingAllocator ta;
    OgmrAllocator alloc = ta.vtable();
    OgmrContextDesc cd{&alloc, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0u;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // External reusable graph for duplicate-key collision testing.
    OgmrGraph extLeaf = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc d{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nid = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d, &nid), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &extLeaf), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    // Pre-populate a builder with a valid node so EVERY failing LoadJson also verifies atomic rollback.
    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeDesc dSentinel{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId sentinelId = 0u;
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dSentinel, &sentinelId), OGMR_STATUS_OK);
    ASSERT_EQ(sentinelId, 1u);

    auto assertRollbackIntact = [&]() {
        OgmrGraph probe = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &probe), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetNodeCount(probe), 1u);
        EXPECT_EQ(ogmrGraphGetChannelCount(probe), 0u);
        ogmrGraphRelease(probe);
    };

    // 1) Self-cycle: sub.self -> sub.self.
    {
        const char* js = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "sub.self": {
                    "nodes": [{ "measure": "mana" }],
                    "instances": [{ "graph": "sub.self" }]
                }
            },
            "instances": [{ "graph": "sub.self" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(js), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        assertRollbackIntact();
    }

    // 2) Mutual cycle: sub.a -> sub.b -> sub.a.
    {
        const char* js = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "sub.a": {
                    "nodes": [{ "measure": "mana" }],
                    "instances": [{ "graph": "sub.b" }]
                },
                "sub.b": {
                    "nodes": [{ "measure": "mana" }],
                    "instances": [{ "graph": "sub.a" }]
                }
            },
            "instances": [{ "graph": "sub.a" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(js), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        assertRollbackIntact();
    }

    // 3) Nesting depth cap = 64 (valid at depth 64, rejected at depth 65 — both nested and sibling DAG!).
    {
        auto buildNestedDepthJson = [](uint32_t depth) -> std::string {
            std::string s = R"({"format":"ogmr-graph/1.0.0",)";
            for (uint32_t d = 1u; d <= depth; ++d) {
                s += R"("subgraphs":{"s)" + std::to_string(d) + R"(":{)";
            }
            s += R"("nodes":[{"measure":"mana"}])";
            for (uint32_t d = depth; d >= 1u; --d) {
                s += R"(}},"instances":[{"graph":"s)" + std::to_string(d) + R"("}])";
            }
            s += "}";
            return s;
        };

        // Depth 64 must SUCCEED on a fresh builder (and exercise iterative deep DAG teardown).
        {
            const std::string ok64 = buildNestedDepthJson(64u);
            OgmrGraphBuilder gb64 = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb64), OGMR_STATUS_OK);
            OgmrJsonError jerr{};
            ASSERT_EQ(ogmrGraphBuilderLoadJson(gb64, 0u, nullptr, sv(ok64), &jerr), OGMR_STATUS_OK);
            EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);
            OgmrGraph g64 = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(gb64, &g64), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphGetNodeCount(g64), 1u);
            EXPECT_EQ(ogmrGraphGetInstanceCount(g64), 1u);
            ogmrGraphRelease(g64);
            ogmrGraphBuilderRelease(gb64);
        }
        // Depth 65 must FAIL with VALIDATION_FAILED.
        {
            const std::string bad65 = buildNestedDepthJson(65u);
            OgmrJsonError jerr{};
            EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(bad65), &jerr), OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
            assertRollbackIntact();
        }

        // Sibling DAG chain: s0..s63 (max depth 64) succeeds; s0..s64 (depth 65) fails.
        auto buildSiblingDagJson = [](uint32_t maxIdx) -> std::string {
            std::string s = R"({"format":"ogmr-graph/1.0.0","subgraphs":{"s0":{"nodes":[{"measure":"mana"}]})";
            for (uint32_t i = 1u; i <= maxIdx; ++i) {
                s += R"(,"s)" + std::to_string(i) + R"(":{"instances":[{"graph":"s)" + std::to_string(i - 1u) + R"("}]})";
            }
            s += R"(},"instances":[{"graph":"s)" + std::to_string(maxIdx) + R"("}]})";
            return s;
        };
        {
            const std::string okDag = buildSiblingDagJson(63u);
            OgmrGraphBuilder gbDag = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbDag), OGMR_STATUS_OK);
            OgmrJsonError jerr{};
            ASSERT_EQ(ogmrGraphBuilderLoadJson(gbDag, 0u, nullptr, sv(okDag), &jerr), OGMR_STATUS_OK);
            OgmrGraph gDag = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(gbDag, &gDag), OGMR_STATUS_OK);
            ogmrGraphRelease(gDag);
            ogmrGraphBuilderRelease(gbDag);
        }
        {
            const std::string badDag = buildSiblingDagJson(64u);
            OgmrJsonError jerr{};
            EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(badDag), &jerr), OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
            assertRollbackIntact();
        }
    }

    // 4) Duplicate inline subgraph key colliding with external OgmrNamedGraph.
    {
        const OgmrNamedGraph ext{sv("shared.key"), extLeaf};
        const char* js = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "shared.key": {
                    "nodes": [{ "measure": "mana" }]
                }
            },
            "instances": [{ "graph": "shared.key" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 1u, &ext, sv(js), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_DUPLICATE_NAME);
        assertRollbackIntact();
    }

    // 5) Unused invalid inline subgraph MUST still be rejected (both empty subgraph and weight overflow).
    {
        const char* jsUnusedEmpty = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "unused.empty": {
                    "nodes": []
                }
            },
            "nodes": [{ "measure": "mana" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsUnusedEmpty), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);
        assertRollbackIntact();
    }
    {
        const char* jsUnusedOverflow = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "unused.bad_weights": {
                    "nodes": [{ "measure": "mana" }, { "measure": "mana" }, { "measure": "mana" }],
                    "channels": [
                        { "from": 1, "to": 2, "weight": 0.7 },
                        { "from": 1, "to": 3, "weight": 0.5 }
                    ]
                }
            },
            "nodes": [{ "measure": "mana" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsUnusedOverflow), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, OGMR_NODE_ID_NONE);
        assertRollbackIntact();
    }

    // 6) Invalid inner "format" rejected (both unsupported format string and unknown version).
    {
        const char* jsBadInnerFmt1 = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "sub.legacy": {
                    "format": "ogmr-legacy-bad/1.0.0",
                    "nodes": [{ "measure": "mana" }]
                }
            },
            "instances": [{ "graph": "sub.legacy" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsBadInnerFmt1), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        assertRollbackIntact();

        const char* jsBadInnerFmt2 = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "sub.wrongver": {
                    "format": "ogmr-graph/2.0.0",
                    "nodes": [{ "measure": "mana" }]
                }
            },
            "instances": [{ "graph": "sub.wrongver" }]
        })JSON";
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsBadInnerFmt2), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        assertRollbackIntact();
    }

    // 7) Empty graph rejected with OGMR_VALIDATION_ERROR_EMPTY_GRAPH (JSON explicit [], JSON omitted, AND C API).
    {
        const char* jsEmptyArr = R"JSON({"format":"ogmr-graph/1.0.0","nodes":[]})JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsEmptyArr), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);
        assertRollbackIntact();

        const char* jsEmptyOmitted = R"JSON({"format":"ogmr-graph/1.0.0"})JSON";
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsEmptyOmitted), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);
        assertRollbackIntact();

        OgmrGraphBuilder gbEmpty = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gbEmpty), OGMR_STATUS_OK);
        OgmrGraph gEmpty = reinterpret_cast<OgmrGraph>(static_cast<uintptr_t>(0x1u));
        EXPECT_EQ(ogmrGraphBuilderBuild(gbEmpty, &gEmpty), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(gEmpty, nullptr);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gbEmpty, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);
        ogmrGraphBuilderRelease(gbEmpty);
    }

    ogmrGraphBuilderRelease(gb);
    ogmrGraphRelease(extLeaf);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

TEST(CApiV1, UnresolvedConceptDiagnosticsN03) {
    TrackingAllocator ta;
    OgmrAllocator alloc = ta.vtable();
    OgmrContextDesc cd{&alloc, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    // Parent lexicon has measure "mana" and concept "base_act".
    OgmrLexicon lexParent = nullptr;
    OgmrMeasureId mMana = 0u;
    OgmrConceptId cBase = 0u;
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "base_act", mMana, &cBase), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lexParent), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
    }

    // Sibling lexicon imports lexParent (sharing exact mMana) and adds concept "child_only_act".
    OgmrLexicon lexChild = nullptr;
    OgmrConceptId cChildOnly = 0u;
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderImport(lb, lexParent), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "child_only_act", mMana, &cChildOnly), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lexChild), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
    }

    // Valid 1-node parent-compatible leaf graph for non-trivial base offset.
    OgmrGraph gOkLeaf = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexParent, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc d{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nid = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d, &nid), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gOkLeaf), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    // 2-node child graph: node 1 = valid shared mMana internal node, node 2 = mMana + cChildOnly.
    OgmrGraph gChildUnknownConcept = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexChild, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc d1{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d2{mMana, cChildOnly, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId n1 = 0u, n2 = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d1, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d2, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc ch{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gChildUnknownConcept), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lexParent, &gb), OGMR_STATUS_OK);

    // Seed node #1 so candidate nodeId for AddNode is 2 (non-trivial).
    OgmrNodeDesc dValid{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId nSeed = 0u;
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dValid, &nSeed), OGMR_STATUS_OK);
    ASSERT_EQ(nSeed, 1u);

    // 1) ogmrGraphBuilderAddNode with synthetic unknown conceptId -> NOT_FOUND + UNRESOLVED_CONCEPT.
    {
        OgmrNodeDesc dBad{mMana, 99999u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId outId = 77u;
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dBad, &outId), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(outId, OGMR_NODE_ID_NONE);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, 2u);
        EXPECT_EQ(ve.conceptId, 99999u);
    }

    // 2) ogmrGraphBuilderAddNode with sibling-lexicon conceptId -> NOT_FOUND + UNRESOLVED_CONCEPT.
    {
        OgmrNodeDesc dBad{mMana, cChildOnly, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId outId = 77u;
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &dBad, &outId), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(outId, OGMR_NODE_ID_NONE);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, 2u);
        EXPECT_EQ(ve.conceptId, cChildOnly);
    }

    // Seed instance #1 (node #2) so candidate instanceId is 2 and offending unified nodeId is 4 (base 2 + idx 1 + 1).
    OgmrInstanceId okInst = 0u;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, gOkLeaf, &okInst), OGMR_STATUS_OK);
    ASSERT_EQ(okInst, 1u);

    // 3) ogmrGraphBuilderAddInstance with child graph using unregistered conceptId -> NOT_FOUND + UNRESOLVED_CONCEPT.
    {
        OgmrInstanceId badInst = 99u;
        EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, gChildUnknownConcept, &badInst), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(badInst, OGMR_INSTANCE_ID_NONE);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT);
        EXPECT_EQ(ve.instanceId, 2u);
        EXPECT_EQ(ve.nodeId, 4u);
        EXPECT_EQ(ve.measureId, mMana);
        EXPECT_EQ(ve.conceptId, cChildOnly);
    }

    // 4) JSON node with unknown "concept" name at root level -> UNRESOLVED_REF + UNRESOLVED_CONCEPT with exact nodeId.
    {
        const char* jsRootBadConcept = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "nodes": [
                { "name": "ok_in", "measure": "mana" },
                { "name": "bad_out", "measure": "mana", "concept": "nonexistent_concept" }
            ]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsRootBadConcept), &jerr),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_UNRESOLVED_REF);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, 2u);
        EXPECT_EQ(ve.conceptId, OGMR_CONCEPT_ID_NONE);
    }

    // 5) JSON node with unknown "concept" name inside inline nested subgraph -> UNRESOLVED_CONCEPT with zeroed IDs.
    {
        const char* jsSubBadConcept = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "nested": {
                    "nodes": [{ "measure": "mana", "concept": "nonexistent_concept" }]
                }
            },
            "nodes": [{ "measure": "mana" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsSubBadConcept), &jerr),
                  OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_UNRESOLVED_REF);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, OGMR_NODE_ID_NONE);
        EXPECT_EQ(ve.conceptId, OGMR_CONCEPT_ID_NONE);
    }

    // 6) External OgmrNamedGraph with unregistered conceptId at root vs inside inline subgraph.
    {
        const OgmrNamedGraph ext{sv("ext.child"), gChildUnknownConcept};
        const char* jsRootExt = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "nodes": [{ "measure": "mana" }],
            "instances": [{ "graph": "ext.child" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 1u, &ext, sv(jsRootExt), &jerr), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_UNRESOLVED_REF);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT);
        EXPECT_EQ(ve.instanceId, 1u);
        EXPECT_EQ(ve.nodeId, 3u);
        EXPECT_EQ(ve.conceptId, cChildOnly);

        const char* jsSubExt = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "wrap": {
                    "instances": [{ "graph": "ext.child" }]
                }
            },
            "nodes": [{ "measure": "mana" }]
        })JSON";
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 1u, &ext, sv(jsSubExt), &jerr), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_UNRESOLVED_REF);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, OGMR_NODE_ID_NONE);
        EXPECT_EQ(ve.conceptId, cChildOnly);
    }

    // Builder remains intact with original 2 staged nodes (1 local + 1 valid instance).
    OgmrGraph intact = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(gb, &intact), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrGraphGetNodeCount(intact), 2u);
    EXPECT_EQ(ogmrGraphGetInstanceCount(intact), 1u);
    ogmrGraphRelease(intact);

    ogmrGraphBuilderRelease(gb);
    ogmrGraphRelease(gChildUnknownConcept);
    ogmrGraphRelease(gOkLeaf);
    ogmrLexiconRelease(lexChild);
    ogmrLexiconRelease(lexParent);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

TEST(CApiV1, InlineSubgraphErrorZeroesRootCoordinatesM02) {
    TrackingAllocator ta;
    OgmrAllocator alloc = ta.vtable();
    OgmrContextDesc cd{&alloc, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexicon lex = nullptr;
    OgmrMeasureId mMana = 0u;
    OgmrConceptId cAct = 0u;
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
        ASSERT_EQ(addSimpleConcept(lb, "act", mMana, &cAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
    }

    OgmrGraphBuilder gb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    OgmrNodeDesc dSeed{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId seedId = 0u;
    ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dSeed, &seedId), OGMR_STATUS_OK);

    // 1) Exact Codex repro: valid-root + unused inline subgraph "unused" containing { "name": "bad-child" }.
    {
        const char* jsRepro = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "unused": {
                    "nodes": [{ "name": "bad-child" }]
                }
            },
            "nodes": [{ "name": "valid-root", "measure": "mana" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsRepro), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_MISSING_FIELD);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, OGMR_NODE_ID_NONE);
    }

    // 2) Unused inline subgraph with EXIT_WEIGHT_OVERFLOW -> preserves code & value, zeroes instanceId & nodeId.
    {
        const char* jsOverflow = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "unused_overflow": {
                    "nodes": [{ "measure": "mana" }, { "measure": "mana" }, { "measure": "mana" }],
                    "channels": [
                        { "from": 1, "to": 2, "weight": 0.8 },
                        { "from": 1, "to": 3, "weight": 0.6 }
                    ]
                }
            },
            "nodes": [{ "name": "valid-root", "measure": "mana" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsOverflow), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, OGMR_NODE_ID_NONE);
        EXPECT_GT(ve.value, 1.0);
    }

    // 3) Lazily-compiled sibling inline subgraph error (sub_a -> sub_b with invalid exitKind) -> zeroes IDs.
    {
        const char* jsLazySibling = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "sub_a": {
                    "instances": [{ "graph": "sub_b" }]
                },
                "sub_b": {
                    "nodes": [{ "measure": "mana", "concept": "act" }, { "measure": "mana" }],
                    "channels": [{ "from": 1, "to": 2, "exit": "none", "weight": 1.0 }]
                }
            },
            "nodes": [{ "name": "valid-root", "measure": "mana" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsLazySibling), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, OGMR_NODE_ID_NONE);
        EXPECT_EQ(ve.exitKind, OGMR_EXIT_KIND_NONE);
    }

    // 4) Root-level errors (depth == 0) MUST still report exact root instanceId and unified 1-based nodeId.
    {
        const char* jsRootMissing = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "nodes": [
                { "name": "ok-root", "measure": "mana" },
                { "name": "bad-root" }
            ]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsRootMissing), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_MISSING_FIELD);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
        EXPECT_EQ(ve.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ve.nodeId, 2u);

        const char* jsRootInstExit = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "subgraphs": {
                "ok_act": {
                    "nodes": [{ "name": "a", "measure": "mana", "concept": "act" }]
                }
            },
            "nodes": [{ "name": "root_dst", "measure": "mana" }],
            "instances": [{ "name": "inst1", "graph": "ok_act" }],
            "channels": [{ "from": { "instance": "inst1", "node": "a" }, "to": "root_dst", "exit": "none", "weight": 1.0 }]
        })JSON";
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, sv(jsRootInstExit), &jerr), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_VALIDATION_FAILED);
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gb, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND);
        EXPECT_EQ(ve.instanceId, 1u);
        EXPECT_EQ(ve.nodeId, 2u);
    }

    ogmrGraphBuilderRelease(gb);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

TEST(CApiV1, ExternalNamedGraphMatrixM01) {
    TrackingAllocator ta;
    OgmrAllocator alloc = ta.vtable();
    OgmrContextDesc cd{&alloc, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    // Lexicon with dense index 0 = "heat" (mHeat, lower Context ID).
    OgmrLexicon lexHeat = nullptr;
    OgmrMeasureId mHeat = 0u;
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("heat"), &mHeat), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lexHeat), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
    }

    // Separate same-Context lexicon with dense index 0 = "mana" (mMana > mHeat).
    OgmrLexicon lexMana = nullptr;
    OgmrMeasureId mMana = 0u;
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lexMana), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
    }
    ASSERT_LT(mHeat, mMana);

    // Merged parent lexicon importing [lexHeat, lexMana] -> dense index 0 = heat, dense index 1 = mana.
    OgmrLexicon lexMerged = nullptr;
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderImport(lb, lexHeat), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderImport(lb, lexMana), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lexMerged), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
    }
    {
        OgmrMeasureInfo mi0{}, mi1{};
        ASSERT_EQ(ogmrLexiconGetMeasureAt(lexHeat, 0u, &mi0), OGMR_STATUS_OK);
        EXPECT_EQ(mi0.id, mHeat);
        ASSERT_EQ(ogmrLexiconGetMeasureAt(lexMana, 0u, &mi0), OGMR_STATUS_OK);
        EXPECT_EQ(mi0.id, mMana);
        ASSERT_EQ(ogmrLexiconGetMeasureAt(lexMerged, 0u, &mi0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconGetMeasureAt(lexMerged, 1u, &mi1), OGMR_STATUS_OK);
        EXPECT_EQ(mi0.id, mHeat);
        EXPECT_EQ(mi1.id, mMana);
    }

    // Child graph under lexMana (dense index 0 = mana).
    OgmrGraph gChildMana = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexMana, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc d{mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nid = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d, &nid), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gChildMana), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    // Valid same-Context heat leaf graph for unused-external test.
    OgmrGraph gValidHeat = nullptr;
    {
        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexHeat, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc d{mHeat, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nid = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d, &nid), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gValidHeat), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    // Foreign-Context graph.
    OgmrContext foreignCtx = nullptr;
    OgmrLexicon foreignLex = nullptr;
    OgmrGraph gForeign = nullptr;
    {
        ASSERT_EQ(ogmrContextCreate(&cd, &foreignCtx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(foreignCtx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mForeignHeat = 0u;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("heat"), &mForeignHeat), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &foreignLex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(foreignLex, &gb), OGMR_STATUS_OK);
        OgmrNodeDesc d{mForeignHeat, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nid = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &d, &nid), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gForeign), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);
    }

    // Pre-populated parent builder bound to lexHeat (dense index 0 = heat, mana absent).
    OgmrGraphBuilder gbHeat = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lexHeat, &gbHeat), OGMR_STATUS_OK);
    {
        OgmrNodeDesc d{mHeat, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nid = 0u;
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbHeat, &d, &nid), OGMR_STATUS_OK);
    }

    // (1) Foreign-Context OgmrNamedGraph -> INVALID_ARGUMENT and builder untouched.
    {
        const OgmrNamedGraph ext{sv("ext.foreign"), gForeign};
        const char* js = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "instances": [{ "graph": "ext.foreign" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gbHeat, 1u, &ext, sv(js), &jerr), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);

        OgmrGraph probe = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbHeat, &probe), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetNodeCount(probe), 1u);
        OgmrNodeInfo ni{};
        ASSERT_EQ(ogmrGraphGetNodeInfo(probe, 1u, &ni), OGMR_STATUS_OK);
        EXPECT_EQ(ni.measureId, mHeat);
        ogmrGraphRelease(probe);
    }

    // (2) Same-Context different-Lexicon OgmrNamedGraph (child idx 0 = mana vs parent idx 0 = heat,
    //     mana absent in parent) -> NOT_FOUND, UNRESOLVED_REF, UNRESOLVED_MEASURE, builder untouched.
    {
        const OgmrNamedGraph ext{sv("ext.mana"), gChildMana};
        const char* js = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "instances": [{ "graph": "ext.mana" }]
        })JSON";
        OgmrJsonError jerr{};
        EXPECT_EQ(ogmrGraphBuilderLoadJson(gbHeat, 1u, &ext, sv(js), &jerr), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_UNRESOLVED_REF);
        OgmrValidationError ve{};
        ASSERT_EQ(ogmrGraphBuilderGetLastError(gbHeat, &ve), OGMR_STATUS_OK);
        EXPECT_EQ(ve.code, OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE);
        EXPECT_EQ(ve.instanceId, 1u);
        EXPECT_EQ(ve.nodeId, 1u);
        EXPECT_EQ(ve.measureId, mMana);

        OgmrGraph probe = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbHeat, &probe), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetNodeCount(probe), 1u);
        OgmrNodeInfo ni{};
        ASSERT_EQ(ogmrGraphGetNodeInfo(probe, 1u, &ni), OGMR_STATUS_OK);
        EXPECT_EQ(ni.measureId, mHeat);
        ogmrGraphRelease(probe);
    }

    // (3) Same-Context imported-subset Lexicon OgmrNamedGraph (child mana at dense idx 0 remapped
    //     into parent [heat, mana] at dense idx 1) -> succeeds and preserves exact measure ID mMana.
    {
        OgmrGraphBuilder gbMerged = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexMerged, &gbMerged), OGMR_STATUS_OK);
        const OgmrNamedGraph ext{sv("ext.mana"), gChildMana};
        const char* js = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "nodes": [{ "name": "local_heat", "measure": "heat" }],
            "instances": [{ "name": "inst_mana", "graph": "ext.mana" }]
        })JSON";
        OgmrJsonError jerr{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gbMerged, 1u, &ext, sv(js), &jerr), OGMR_STATUS_OK);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);

        OgmrGraph gMerged = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbMerged, &gMerged), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetNodeCount(gMerged), 2u);
        EXPECT_EQ(ogmrGraphGetInstanceCount(gMerged), 1u);
        EXPECT_EQ(ogmrGraphGetEntryCount(gMerged), 2u);

        OgmrNodeInfo ni1{}, ni2{};
        ASSERT_EQ(ogmrGraphGetNodeInfo(gMerged, 1u, &ni1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphGetNodeInfo(gMerged, 2u, &ni2), OGMR_STATUS_OK);
        EXPECT_EQ(ni1.measureId, mHeat);
        EXPECT_EQ(ni1.instanceId, OGMR_INSTANCE_ID_NONE);
        EXPECT_EQ(ni2.measureId, mMana);
        EXPECT_EQ(ni2.instanceId, 1u);
        EXPECT_EQ(ni2.sourceNodeId, 1u);

        OgmrGraphEntryInfo ei0{}, ei1{};
        ASSERT_EQ(ogmrGraphGetEntryAt(gMerged, 0u, &ei0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphGetEntryAt(gMerged, 1u, &ei1), OGMR_STATUS_OK);
        EXPECT_EQ(ei0.measureId, mHeat);
        EXPECT_EQ(ei1.measureId, mMana);

        ogmrGraphRelease(gMerged);
        ogmrGraphBuilderRelease(gbMerged);
    }

    // (4) Unused valid external OgmrNamedGraph -> succeeds cleanly.
    {
        const OgmrNamedGraph ext{sv("ext.unused_heat"), gValidHeat};
        const char* js = R"JSON({
            "format": "ogmr-graph/1.0.0",
            "nodes": [{ "name": "only_local", "measure": "heat" }]
        })JSON";
        OgmrJsonError jerr{};
        ASSERT_EQ(ogmrGraphBuilderLoadJson(gbHeat, 1u, &ext, sv(js), &jerr), OGMR_STATUS_OK);
        EXPECT_EQ(jerr.code, OGMR_JSON_ERROR_NONE);

        OgmrGraph gUnusedOk = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbHeat, &gUnusedOk), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetNodeCount(gUnusedOk), 1u);
        EXPECT_EQ(ogmrGraphGetInstanceCount(gUnusedOk), 0u);
        ogmrGraphRelease(gUnusedOk);
    }

    ogmrGraphBuilderRelease(gbHeat);
    ogmrGraphRelease(gForeign);
    ogmrLexiconRelease(foreignLex);
    ogmrContextRelease(foreignCtx);
    ogmrGraphRelease(gValidHeat);
    ogmrGraphRelease(gChildMana);
    ogmrLexiconRelease(lexMerged);
    ogmrLexiconRelease(lexMana);
    ogmrLexiconRelease(lexHeat);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}
