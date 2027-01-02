#pragma once

#include "ogmr/ogmr.h"
#include "runtime.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <initializer_list>
#include <ios>
#include <limits>
#include <map>
#include <new>
#include <ostream>
#include <string>
#include <utility>
#include <vector>

namespace ogmr::test {

inline constexpr double kInf = std::numeric_limits<double>::infinity();
inline constexpr double kTol = 1e-10;

inline OgmrStringView sv(const char* s) noexcept {
    return OgmrStringView{s, OGMR_STRLEN};
}

inline OgmrBytesView bvStr(const std::string& s) noexcept {
    return OgmrBytesView{s.empty() ? nullptr : static_cast<const void*>(s.data()), s.size()};
}

inline std::string strFromView(OgmrBytesView v) {
    if (!v.data || v.size == 0u) return {};
    return std::string(static_cast<const char*>(v.data), v.size);
}

inline void assertLedgerBalanced(OgmrExecution exec) {
    ASSERT_NE(exec, nullptr);
    EXPECT_TRUE(exec->isLedgerBalanced(1e-9));
}

inline void expectWithinOneUlp(double actual, double expected) {
    if (std::isnormal(expected)) {
        EXPECT_GE(actual, std::nextafter(expected, -kInf));
        EXPECT_LE(actual, std::nextafter(expected, kInf));
    } else {
        EXPECT_EQ(actual, expected);
    }
}

inline void expectWithinTwoUlps(double actual, double expected) {
    if (std::isnormal(expected)) {
        EXPECT_GE(actual, std::nextafter(std::nextafter(expected, -kInf), -kInf));
        EXPECT_LE(actual, std::nextafter(std::nextafter(expected, kInf), kInf));
    } else {
        EXPECT_EQ(actual, expected);
    }
}

inline OgmrParamDesc makeParamDesc(const char* name, double lo, double hi) noexcept {
    return OgmrParamDesc{name ? sv(name) : OgmrStringView{nullptr, 0u}, OgmrRange{lo, hi}};
}

inline OgmrConceptDesc makeConceptDesc(const char* name,
                                       const std::vector<OgmrMeasureId>& allowedMeasures,
                                       const std::vector<OgmrParamDesc>& params = {}) noexcept {
    return OgmrConceptDesc{
        sv(name),
        static_cast<uint32_t>(allowedMeasures.size()),
        static_cast<uint32_t>(params.size()),
        allowedMeasures.empty() ? nullptr : allowedMeasures.data(),
        params.empty() ? nullptr : params.data()
    };
}

inline OgmrConceptId addConceptDesc(OgmrLexiconBuilder lb,
                                    const char* name,
                                    std::initializer_list<OgmrMeasureId> allowedMeasures = {},
                                    std::initializer_list<OgmrParamDesc> params = {}) {
    OgmrConceptDesc desc{
        sv(name),
        static_cast<uint32_t>(allowedMeasures.size()),
        static_cast<uint32_t>(params.size()),
        allowedMeasures.size() == 0u ? nullptr : allowedMeasures.begin(),
        params.size() == 0u ? nullptr : params.begin()
    };
    OgmrConceptId id = OGMR_CONCEPT_ID_NONE;
    EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &desc, &id), OGMR_STATUS_OK);
    return id;
}

struct AdapterCallbacks {
    OgmrInChannelOpenFn     inChannelOpen     = nullptr;
    OgmrInChannelStepFn     inChannelStep     = nullptr;
    OgmrInChannelCloseFn    inChannelClose    = nullptr;
    OgmrOutChannelOpenFn    outChannelOpen    = nullptr;
    OgmrOutChannelPulseFn  outChannelPulse  = nullptr;
    OgmrOutChannelStreamFn outChannelStream = nullptr;
    OgmrOutChannelCloseFn   outChannelClose   = nullptr;
    OgmrMergeLociFn  mergeLoci  = nullptr;
    OgmrDiagnosticFn diagnostic = nullptr;
    OgmrCancelResidualFn cancelResidual = nullptr;
};

inline OgmrAdapter makeAdapter(OgmrContext ctx, const AdapterCallbacks& cbs) {
    struct BuilderGuard {
        OgmrAdapterBuilder b = nullptr;
        ~BuilderGuard() { ogmrAdapterBuilderRelease(b); }
    } bg;
    EXPECT_EQ(ogmrAdapterBuilderCreate(ctx, &bg.b), OGMR_STATUS_OK);
    if (!bg.b) return nullptr;
    if (cbs.inChannelOpen) { EXPECT_EQ(ogmrAdapterBuilderSetInChannelOpen(bg.b, cbs.inChannelOpen), OGMR_STATUS_OK); }
    EXPECT_EQ(ogmrAdapterBuilderSetInChannelStep(bg.b, cbs.inChannelStep), OGMR_STATUS_OK);
    if (cbs.inChannelClose) { EXPECT_EQ(ogmrAdapterBuilderSetInChannelClose(bg.b, cbs.inChannelClose), OGMR_STATUS_OK); }
    EXPECT_EQ(ogmrAdapterBuilderSetOutChannelOpen(bg.b, cbs.outChannelOpen), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrAdapterBuilderSetOutChannelPulse(bg.b, cbs.outChannelPulse), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrAdapterBuilderSetOutChannelStream(bg.b, cbs.outChannelStream), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrAdapterBuilderSetOutChannelClose(bg.b, cbs.outChannelClose), OGMR_STATUS_OK);
    if (cbs.mergeLoci) { EXPECT_EQ(ogmrAdapterBuilderSetMergeLoci(bg.b, cbs.mergeLoci), OGMR_STATUS_OK); }
    if (cbs.diagnostic) { EXPECT_EQ(ogmrAdapterBuilderSetDiagnostic(bg.b, cbs.diagnostic), OGMR_STATUS_OK); }
    if (cbs.cancelResidual) { EXPECT_EQ(ogmrAdapterBuilderSetCancelResidual(bg.b, cbs.cancelResidual), OGMR_STATUS_OK); }
    OgmrAdapter adapter = nullptr;
    EXPECT_EQ(ogmrAdapterBuilderBuild(bg.b, &adapter), OGMR_STATUS_OK);
    return adapter;
}

struct ScopedAdapter {
    OgmrAdapter handle = nullptr;
    ScopedAdapter() = default;
    explicit ScopedAdapter(OgmrAdapter a) noexcept : handle(a) {}
    ~ScopedAdapter() { ogmrAdapterRelease(handle); }
    ScopedAdapter(const ScopedAdapter&) = delete;
    ScopedAdapter& operator=(const ScopedAdapter&) = delete;
    ScopedAdapter(ScopedAdapter&& o) noexcept : handle(std::exchange(o.handle, nullptr)) {}
    ScopedAdapter& operator=(ScopedAdapter&& o) noexcept {
        if (this != &o) {
            ogmrAdapterRelease(handle);
            handle = std::exchange(o.handle, nullptr);
        }
        return *this;
    }
    operator OgmrAdapter() const noexcept { return handle; }
};

// Independent arbitrary-precision exact dyadic rational (M * 2^exp2) with ZERO dependency on production ScaledPos.
struct TestExactDyadic {
    std::vector<uint64_t> limbs;
    int64_t exp2 = 0;

    bool isZero() const noexcept { return limbs.empty(); }

    void normalize() {
        while (!limbs.empty() && limbs.back() == 0ull) limbs.pop_back();
        if (limbs.empty()) {
            exp2 = 0;
            return;
        }
        size_t zeroWords = 0;
        while (zeroWords < limbs.size() && limbs[zeroWords] == 0ull) ++zeroWords;
        if (zeroWords > 0) {
            limbs.erase(limbs.begin(), limbs.begin() + static_cast<ptrdiff_t>(zeroWords));
            exp2 += static_cast<int64_t>(zeroWords * 64u);
        }
        const int tz = std::countr_zero(limbs[0]);
        if (tz > 0) {
            for (size_t i = 0; i < limbs.size(); ++i) {
                limbs[i] >>= tz;
                if (i + 1u < limbs.size()) limbs[i] |= (limbs[i + 1u] << (64 - tz));
            }
            exp2 += tz;
            while (!limbs.empty() && limbs.back() == 0ull) limbs.pop_back();
        }
    }

    static TestExactDyadic zero() { return {}; }

    static TestExactDyadic fromDouble(double x) {
        EXPECT_TRUE(std::isfinite(x));
        EXPECT_GE(x, 0.0);
        if (!(x > 0.0)) return zero();
        const uint64_t bits = std::bit_cast<uint64_t>(x);
        const int rawExp = static_cast<int>((bits >> 52u) & 0x7ffu);
        uint64_t mant = bits & ((1ull << 52u) - 1ull);
        int64_t e = (rawExp == 0) ? -1074 : (rawExp - 1075);
        if (rawExp != 0) mant |= (1ull << 52u);
        TestExactDyadic r;
        r.limbs.push_back(mant);
        r.exp2 = e;
        r.normalize();
        return r;
    }

    static std::vector<uint64_t> shiftLeftWords(const std::vector<uint64_t>& src, uint64_t shiftBits) {
        if (src.empty()) return {};
        const size_t wShift = static_cast<size_t>(shiftBits / 64ull);
        const int bShift = static_cast<int>(shiftBits % 64ull);
        std::vector<uint64_t> out(src.size() + wShift + (bShift > 0 ? 1u : 0u), 0ull);
        if (bShift == 0) {
            for (size_t i = 0; i < src.size(); ++i) out[i + wShift] = src[i];
        } else {
            uint64_t carry = 0ull;
            for (size_t i = 0; i < src.size(); ++i) {
                out[i + wShift] = (src[i] << bShift) | carry;
                carry = src[i] >> (64 - bShift);
            }
            out[src.size() + wShift] = carry;
        }
        while (!out.empty() && out.back() == 0ull) out.pop_back();
        return out;
    }

    static TestExactDyadic add(const TestExactDyadic& a, const TestExactDyadic& b) {
        if (a.isZero()) return b;
        if (b.isZero()) return a;
        const int64_t minExp = std::min(a.exp2, b.exp2);
        const auto la = (a.exp2 > minExp) ? shiftLeftWords(a.limbs, static_cast<uint64_t>(a.exp2 - minExp)) : a.limbs;
        const auto lb = (b.exp2 > minExp) ? shiftLeftWords(b.limbs, static_cast<uint64_t>(b.exp2 - minExp)) : b.limbs;
        const size_t n = std::max(la.size(), lb.size());
        TestExactDyadic res;
        res.limbs.resize(n, 0ull);
        res.exp2 = minExp;
        uint64_t carry = 0ull;
        for (size_t i = 0; i < n; ++i) {
            const uint64_t va = (i < la.size()) ? la[i] : 0ull;
            const uint64_t vb = (i < lb.size()) ? lb[i] : 0ull;
            const uint64_t s1 = va + vb;
            const uint64_t c1 = (s1 < va) ? 1ull : 0ull;
            const uint64_t s2 = s1 + carry;
            const uint64_t c2 = (s2 < s1) ? 1ull : 0ull;
            res.limbs[i] = s2;
            carry = c1 + c2;
        }
        if (carry > 0ull) res.limbs.push_back(carry);
        res.normalize();
        return res;
    }

    static void mul64x64(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) noexcept {
        const uint64_t a0 = a & 0xFFFFFFFFull, a1 = a >> 32u;
        const uint64_t b0 = b & 0xFFFFFFFFull, b1 = b >> 32u;
        const uint64_t p00 = a0 * b0;
        const uint64_t p01 = a0 * b1;
        const uint64_t p10 = a1 * b0;
        const uint64_t p11 = a1 * b1;
        const uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFull) + (p10 & 0xFFFFFFFFull);
        lo = (p00 & 0xFFFFFFFFull) | (mid << 32u);
        hi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
    }

    static TestExactDyadic mul(const TestExactDyadic& a, const TestExactDyadic& b) {
        if (a.isZero() || b.isZero()) return zero();
        TestExactDyadic res;
        res.limbs.assign(a.limbs.size() + b.limbs.size(), 0ull);
        res.exp2 = a.exp2 + b.exp2;
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            uint64_t carry = 0ull;
            for (size_t j = 0; j < b.limbs.size(); ++j) {
                uint64_t plo = 0ull, phi = 0ull;
                mul64x64(a.limbs[i], b.limbs[j], plo, phi);
                const uint64_t s1 = res.limbs[i + j] + plo;
                const uint64_t c1 = (s1 < res.limbs[i + j]) ? 1ull : 0ull;
                const uint64_t s2 = s1 + carry;
                const uint64_t c2 = (s2 < s1) ? 1ull : 0ull;
                res.limbs[i + j] = s2;
                carry = phi + c1 + c2;
            }
            size_t k = i + b.limbs.size();
            while (carry > 0ull) {
                const uint64_t s = res.limbs[k] + carry;
                carry = (s < res.limbs[k]) ? 1ull : 0ull;
                res.limbs[k] = s;
                ++k;
            }
        }
        res.normalize();
        return res;
    }

    int64_t msbPos() const noexcept {
        return exp2 + static_cast<int64_t>((limbs.size() - 1u) * 64u) +
               static_cast<int64_t>(63 - std::countl_zero(limbs.back()));
    }

    static int cmp(const TestExactDyadic& a, const TestExactDyadic& b) {
        if (a.isZero() && b.isZero()) return 0;
        if (a.isZero()) return -1;
        if (b.isZero()) return 1;
        const int64_t ma = a.msbPos();
        const int64_t mb = b.msbPos();
        if (ma != mb) return (ma < mb) ? -1 : 1;
        const int64_t minExp = std::min(a.exp2, b.exp2);
        const auto la = (a.exp2 > minExp) ? shiftLeftWords(a.limbs, static_cast<uint64_t>(a.exp2 - minExp)) : a.limbs;
        const auto lb = (b.exp2 > minExp) ? shiftLeftWords(b.limbs, static_cast<uint64_t>(b.exp2 - minExp)) : b.limbs;
        if (la.size() != lb.size()) return (la.size() < lb.size()) ? -1 : 1;
        for (size_t i = la.size(); i-- > 0;) {
            if (la[i] != lb[i]) return (la[i] < lb[i]) ? -1 : 1;
        }
        return 0;
    }

    static TestExactDyadic sub(const TestExactDyadic& a, const TestExactDyadic& b) {
        EXPECT_GE(cmp(a, b), 0);
        if (b.isZero() || cmp(a, b) <= 0) return (cmp(a, b) <= 0) ? zero() : a;
        const int64_t minExp = std::min(a.exp2, b.exp2);
        const auto la = (a.exp2 > minExp) ? shiftLeftWords(a.limbs, static_cast<uint64_t>(a.exp2 - minExp)) : a.limbs;
        const auto lb = (b.exp2 > minExp) ? shiftLeftWords(b.limbs, static_cast<uint64_t>(b.exp2 - minExp)) : b.limbs;
        TestExactDyadic res;
        res.limbs.resize(la.size(), 0ull);
        res.exp2 = minExp;
        uint64_t borrow = 0ull;
        for (size_t i = 0; i < la.size(); ++i) {
            const uint64_t va = la[i];
            const uint64_t vb = (i < lb.size()) ? lb[i] : 0ull;
            const uint64_t d1 = va - vb;
            const uint64_t b1 = (va < vb) ? 1ull : 0ull;
            const uint64_t d2 = d1 - borrow;
            const uint64_t b2 = (d1 < borrow) ? 1ull : 0ull;
            res.limbs[i] = d2;
            borrow = b1 + b2;
        }
        EXPECT_EQ(borrow, 0ull);
        res.normalize();
        return res;
    }

    TestExactDyadic operator+(const TestExactDyadic& o) const { return add(*this, o); }
    TestExactDyadic operator-(const TestExactDyadic& o) const { return sub(*this, o); }
    TestExactDyadic operator*(const TestExactDyadic& o) const { return mul(*this, o); }
    bool operator==(const TestExactDyadic& o) const { return cmp(*this, o) == 0; }
    bool operator!=(const TestExactDyadic& o) const { return cmp(*this, o) != 0; }
    bool operator<(const TestExactDyadic& o) const  { return cmp(*this, o) < 0; }
    bool operator<=(const TestExactDyadic& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const TestExactDyadic& o) const  { return cmp(*this, o) > 0; }
    bool operator>=(const TestExactDyadic& o) const { return cmp(*this, o) >= 0; }
};

// Tracks all live allocations, alignment compliance, and zero-alloc commit probes.
struct AuditAllocator {
    size_t ops = 0;
    const uint32_t* watchFuel = nullptr;
    uint32_t dispatchFuel = 0;
    size_t commitAllocations = 0;
    size_t failAt = std::numeric_limits<size_t>::max();
    size_t live = 0;
    size_t liveBytes = 0;
    size_t peakBytes = 0;
    size_t totalBytes = 0;
    struct Block { size_t size, alignment; };
    std::map<void*, Block> blocks;
    size_t violations = 0;

    bool valid(void* p, size_t sz, size_t al) {
        const auto it = blocks.find(p);
        if (it != blocks.end() && it->second.size == sz && it->second.alignment == al) return true;
        ++violations;
        return false;
    }

    static void* OGMR_CALL allocFn(void* ud, size_t sz, size_t al) {
        auto& s = *static_cast<AuditAllocator*>(ud);
        if (s.watchFuel && *s.watchFuel == s.dispatchFuel) ++s.commitAllocations;
        if (s.ops++ >= s.failAt) return nullptr;
        if (!sz || !al || (al & (al - 1))) {
            ++s.violations;
            return nullptr;
        }
        void* p = ::operator new(sz, std::align_val_t{std::max(al, alignof(void*))}, std::nothrow);
        if (p) {
            ++s.live;
            if (reinterpret_cast<uintptr_t>(p) % al != 0 || !s.blocks.emplace(p, Block{sz, al}).second) {
                ++s.violations;
            }
            s.totalBytes += sz;
            s.liveBytes += sz;
            s.peakBytes = std::max(s.peakBytes, s.liveBytes);
        }
        return p;
    }

    static void OGMR_CALL freeFn(void* ud, void* ptr, size_t sz, size_t al) {
        auto& s = *static_cast<AuditAllocator*>(ud);
        if (!s.valid(ptr, sz, al)) return;
        s.blocks.erase(ptr);
        ::operator delete(ptr, std::align_val_t{std::max(al, alignof(void*))});
        --s.live;
        s.liveBytes -= sz;
    }

    static void* OGMR_CALL reallocFn(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t al) {
        if (!static_cast<AuditAllocator*>(ud)->valid(ptr, oldSz, al)) return nullptr;
        void* next = allocFn(ud, newSz, al);
        if (!next) return nullptr;
        std::memcpy(next, ptr, std::min(oldSz, newSz));
        freeFn(ud, ptr, oldSz, al);
        return next;
    }

    OgmrAllocator vtable() noexcept { return {this, allocFn, reallocFn, freeFn}; }
};

enum class ChannelEventKind {
    OpenIn,
    StepIn,
    CloseIn,
    OpenOut,
    StepPulse,
    StepStream,
    CloseOut
};

inline const char* eventKindTag(ChannelEventKind k) noexcept {
    switch (k) {
        case ChannelEventKind::OpenIn:     return "OI";
        case ChannelEventKind::StepIn:     return "SI";
        case ChannelEventKind::CloseIn:    return "CI";
        case ChannelEventKind::OpenOut:    return "OO";
        case ChannelEventKind::StepPulse:  return "SP";
        case ChannelEventKind::StepStream: return "SS";
        case ChannelEventKind::CloseOut:   return "CO";
    }
    return "?";
}

struct ChannelEvent {
    ChannelEventKind kind = ChannelEventKind::OpenIn;
    size_t ordinal = 0;
    OgmrMeasureId measure = OGMR_MEASURE_ID_NONE;
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_NONE;
    OgmrFlowKind flowKind = OGMR_FLOW_KIND_CONTINUOUS;
    double dt = 0.0;
    double value = 0.0;       // topologyBandwidth on Open*, budget on Step*, 0.0 on Close*
    int reason = 0;           // OgmrCloseReason on CloseIn / CloseOut
    std::string inLocus;
    std::string outLocus;

    bool isIn() const noexcept {
        return kind == ChannelEventKind::OpenIn ||
               kind == ChannelEventKind::StepIn ||
               kind == ChannelEventKind::CloseIn;
    }
    bool isOut() const noexcept { return !isIn(); }
    bool isOpen() const noexcept {
        return kind == ChannelEventKind::OpenIn || kind == ChannelEventKind::OpenOut;
    }
    bool isStep() const noexcept {
        return kind == ChannelEventKind::StepIn ||
               kind == ChannelEventKind::StepPulse ||
               kind == ChannelEventKind::StepStream;
    }
    bool isClose() const noexcept {
        return kind == ChannelEventKind::CloseIn || kind == ChannelEventKind::CloseOut;
    }

    bool operator==(const ChannelEvent&) const = default;
};

inline void PrintTo(const ChannelEvent& e, std::ostream* os) {
    *os << eventKindTag(e.kind) << e.ordinal << " m=" << e.measure << " c=" << e.conceptId
        << " fk=" << static_cast<int>(e.flowKind)
        << " dt=" << std::hexfloat << e.dt << " val=" << e.value << std::defaultfloat
        << " reason=" << e.reason
        << " in=" << ::testing::PrintToString(e.inLocus)
        << " out=" << ::testing::PrintToString(e.outLocus);
}

// Clean v1.0.0 split bandwidth-sliced conformance test rig owning Context/Lexicon/Graph/Adapter/Execution + AuditAllocator.
struct ConformanceGraph {
    AuditAllocator memory;
    OgmrContext ctx = nullptr;
    OgmrLexiconBuilder lb = nullptr;
    OgmrLexicon lex = nullptr;
    OgmrGraphBuilder gb = nullptr;
    OgmrGraph graph = nullptr;
    OgmrAdapter adapter = nullptr;
    OgmrExecution exec = nullptr;

    std::vector<OgmrMeasureId> m;
    OgmrConceptId out = OGMR_CONCEPT_ID_NONE;

    OgmrInChannelOpenFn     openInFn     = &ConformanceGraph::defaultOpenIn;
    OgmrInChannelStepFn     stepInFn     = &ConformanceGraph::defaultStepIn;
    OgmrInChannelCloseFn    closeInFn    = &ConformanceGraph::defaultCloseIn;
    OgmrOutChannelOpenFn    openOutFn    = &ConformanceGraph::defaultOpenOut;
    OgmrOutChannelPulseFn  stepPulseFn  = &ConformanceGraph::defaultStepPulse;
    OgmrOutChannelStreamFn stepStreamFn = &ConformanceGraph::defaultStepStream;
    OgmrOutChannelCloseFn   closeOutFn   = &ConformanceGraph::defaultCloseOut;
    OgmrMergeLociFn      mergeFn          = nullptr;
    OgmrDiagnosticFn     diagFn           = &ConformanceGraph::defaultDiag;
    OgmrCancelResidualFn cancelResidualFn = &ConformanceGraph::defaultCancelResidual;

    // Split bandwidth-sliced knobs:
    // - IN: openIn sets B_eff = inBw (when not +INF). stepIn supplies `inRate * dTau` if inRate is finite,
    //       otherwise fixed `amount`. If !keepInputs, calls ogmrInChannelContextClose(ic).
    // - OUT(out): openOut sets B_eff = outBw (when not +INF). stepPulse/stepStream consumes 0 when
    //             consumeZero or !matchPlan.empty(), else `info->budget`.
    double inBw = kInf;
    double inRate = kInf;
    double amount = 1.0;
    double outBw = kInf;
    bool keepInputs = false;
    bool closeOutOnStep = false;
    bool consumeZero = false;
    bool probeCommitOnOut = false;

    double topoB = -1.0;
    double outDt = -1.0;
    double delivered = 0.0;
    double spill = 0.0;
    int inOpens = 0, inSteps = 0, inCloses = 0;
    int outOpens = 0, outSteps = 0, outPulseSteps = 0, outStreamSteps = 0, outCloses = 0;
    int spillSteps = 0, diagnostics = 0, commitProbes = 0;
    OgmrFlowKind lastOutFlowKind = OGMR_FLOW_KIND_CONTINUOUS;

    struct CancelResidualEvent {
        OgmrMeasureId measureId = OGMR_MEASURE_ID_NONE;
        double amount = 0.0;
        std::string locus;
        uint64_t sourceTag = 0ull;
    };

    std::vector<std::pair<std::string, double>> matchPlan;
    std::vector<OgmrDiagnostic> diags;
    std::vector<CancelResidualEvent> cancelResiduals;
    std::vector<OgmrChannelId> channelIds;
    std::vector<ChannelEvent> trace;
    std::vector<std::pair<size_t, uint32_t>> merges;
    std::vector<std::pair<std::string, double>> merged;
    std::vector<TestExactDyadic> exactSupplied;
    std::vector<TestExactDyadic> exactConsumed;
    std::vector<TestExactDyadic> exactTerminal;

    size_t measureIndexOf(OgmrMeasureId mid) const {
        for (size_t i = 0; i < m.size(); ++i) {
            if (m[i] == mid) return i;
        }
        ADD_FAILURE() << "Unknown OgmrMeasureId " << mid;
        return m.size();
    }

    void recordInTransfer(const OgmrInChannelStepInfo& info, double supply) {
        const size_t mi = measureIndexOf(info.measureId);
        if (mi >= exactSupplied.size()) return;
        const double eff = (std::isfinite(supply) && supply > 0.0)
            ? std::min(supply, info.budget) : 0.0;
        exactSupplied[mi] = exactSupplied[mi] + TestExactDyadic::fromDouble(eff);
    }

    void recordOutTransfer(OgmrMeasureId measureId, double budget, double consumed) {
        const size_t mi = measureIndexOf(measureId);
        if (mi >= exactConsumed.size()) return;
        const double effCons = (std::isfinite(consumed) && consumed > 0.0)
            ? std::min(consumed, budget) : 0.0;
        exactConsumed[mi] = exactConsumed[mi] + TestExactDyadic::fromDouble(effCons);
    }

    void recordOutNoneTransfer(OgmrMeasureId measureId, double budget) {
        const size_t mi = measureIndexOf(measureId);
        if (mi >= exactTerminal.size()) return;
        exactTerminal[mi] = exactTerminal[mi] + TestExactDyadic::fromDouble(budget);
    }

    TestExactDyadic exactPaid(size_t measureIdx = 0u) const {
        return exactConsumed.at(measureIdx) + exactTerminal.at(measureIdx);
    }

    void armCommitProbe() noexcept {
        ++commitProbes;
        memory.watchFuel = &exec->activeTickFuel;
        memory.dispatchFuel = exec->activeTickFuel;
    }

    static void checkLocusView(OgmrBytesView v) {
        if (v.size == 0u) {
            EXPECT_EQ(v.data, nullptr);
        } else {
            EXPECT_NE(v.data, nullptr);
        }
    }

    size_t registerOpenOrdinal(OgmrChannelId cid) {
        EXPECT_EQ(std::find(channelIds.begin(), channelIds.end(), cid), channelIds.end());
        channelIds.push_back(cid);
        return channelIds.size() - 1u;
    }

    size_t lookupExistingOrdinal(OgmrChannelId cid) {
        const auto it = std::find(channelIds.begin(), channelIds.end(), cid);
        EXPECT_NE(it, channelIds.end());
        if (it == channelIds.end()) {
            channelIds.push_back(cid);
            return channelIds.size() - 1u;
        }
        return static_cast<size_t>(it - channelIds.begin());
    }

    size_t lookupOrAssignOrdinal(OgmrChannelId cid) {
        const auto it = std::find(channelIds.begin(), channelIds.end(), cid);
        if (it != channelIds.end()) return static_cast<size_t>(it - channelIds.begin());
        channelIds.push_back(cid);
        return channelIds.size() - 1u;
    }

    void recordOpenIn(const OgmrInChannelOpenInfo& info) {
        checkLocusView(info.inLocus);
        const size_t ord = registerOpenOrdinal(info.channelId);
        trace.push_back({ChannelEventKind::OpenIn, ord, info.measureId, OGMR_CONCEPT_ID_NONE,
                         OGMR_FLOW_KIND_CONTINUOUS, 0.0, info.topologyBandwidth, 0,
                         strFromView(info.inLocus), {}});
    }

    void recordStepIn(const OgmrInChannelStepInfo& info) {
        checkLocusView(info.inLocus);
        checkLocusView(info.outLocus);
        const size_t ord = openInFn ? lookupExistingOrdinal(info.channelId)
                                    : lookupOrAssignOrdinal(info.channelId);
        trace.push_back({ChannelEventKind::StepIn, ord, info.measureId, OGMR_CONCEPT_ID_NONE,
                         OGMR_FLOW_KIND_CONTINUOUS, info.dTau, info.budget, 0,
                         strFromView(info.inLocus), strFromView(info.outLocus)});
    }

    void recordCloseIn(const OgmrInChannelCloseInfo& info) {
        checkLocusView(info.inLocus);
        checkLocusView(info.outLocus);
        const size_t ord = openInFn ? lookupExistingOrdinal(info.channelId)
                                    : lookupOrAssignOrdinal(info.channelId);
        trace.push_back({ChannelEventKind::CloseIn, ord, info.measureId, OGMR_CONCEPT_ID_NONE,
                         OGMR_FLOW_KIND_CONTINUOUS, 0.0, 0.0, static_cast<int>(info.reason),
                         strFromView(info.inLocus), strFromView(info.outLocus)});
    }

    void recordOpenOut(const OgmrOutChannelOpenInfo& info) {
        EXPECT_NE(info.conceptId, OGMR_CONCEPT_ID_NONE);
        checkLocusView(info.inLocus);
        const size_t ord = registerOpenOrdinal(info.channelId);
        trace.push_back({ChannelEventKind::OpenOut, ord, info.measureId, info.conceptId,
                         info.flowKind, 0.0, info.topologyBandwidth, 0,
                         strFromView(info.inLocus), {}});
    }

    void recordStepPulse(const OgmrOutChannelPulseInfo& info) {
        checkLocusView(info.inLocus);
        checkLocusView(info.outLocus);
        const size_t ord = (info.conceptId == OGMR_CONCEPT_ID_NONE)
            ? lookupOrAssignOrdinal(info.channelId)
            : lookupExistingOrdinal(info.channelId);
        trace.push_back({ChannelEventKind::StepPulse, ord, info.measureId, info.conceptId,
                         OGMR_FLOW_KIND_PULSE, 0.0, info.budget, 0,
                         strFromView(info.inLocus), strFromView(info.outLocus)});
    }

    void recordStepStream(const OgmrOutChannelStreamInfo& info) {
        checkLocusView(info.inLocus);
        checkLocusView(info.outLocus);
        const size_t ord = (info.conceptId == OGMR_CONCEPT_ID_NONE)
            ? lookupOrAssignOrdinal(info.channelId)
            : lookupExistingOrdinal(info.channelId);
        trace.push_back({ChannelEventKind::StepStream, ord, info.measureId, info.conceptId,
                         OGMR_FLOW_KIND_CONTINUOUS, info.dTau, info.budget, 0,
                         strFromView(info.inLocus), strFromView(info.outLocus)});
    }

    void recordCloseOut(const OgmrOutChannelCloseInfo& info) {
        EXPECT_NE(info.conceptId, OGMR_CONCEPT_ID_NONE);
        checkLocusView(info.inLocus);
        checkLocusView(info.outLocus);
        const size_t ord = lookupExistingOrdinal(info.channelId);
        trace.push_back({ChannelEventKind::CloseOut, ord, info.measureId, info.conceptId,
                         OGMR_FLOW_KIND_CONTINUOUS, 0.0, 0.0, static_cast<int>(info.reason),
                         strFromView(info.inLocus), strFromView(info.outLocus)});
    }

    static void OGMR_CALL defaultOpenIn(void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext oc) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.recordOpenIn(*info);
        EXPECT_NE(oc, nullptr);
        ++w.inOpens;
        if (std::isnan(w.inBw) || w.inBw != kInf) {
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, w.inBw), OGMR_STATUS_OK);
        }
    }

    static void OGMR_CALL defaultStepIn(void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.recordStepIn(*info);
        EXPECT_NE(ic, nullptr);
        ++w.inSteps;
        const double sup = std::isfinite(w.inRate) ? (w.inRate * info->dTau) : w.amount;
        EXPECT_EQ(ogmrInChannelContextSupply(ic, sup), OGMR_STATUS_OK);
        if (!w.keepInputs) { EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK); }
        w.recordInTransfer(*info, sup);
    }

    static void OGMR_CALL defaultCloseIn(void* ud, const OgmrInChannelCloseInfo* info) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.recordCloseIn(*info);
        ++w.inCloses;
    }

    static void OGMR_CALL defaultOpenOut(void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext oc) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.recordOpenOut(*info);
        EXPECT_NE(oc, nullptr);
        if (info->conceptId == w.out) {
            ++w.outOpens;
            w.topoB = info->topologyBandwidth;
            w.lastOutFlowKind = info->flowKind;
            if (std::isnan(w.outBw) || w.outBw != kInf) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, w.outBw), OGMR_STATUS_OK);
            }
        }
    }

    void handleOutAction(OgmrMeasureId measureId, OgmrConceptId conceptId, double budget,
                         bool isStream, OgmrOutChannelContext oc) {
        if (conceptId == OGMR_CONCEPT_ID_NONE) {
            EXPECT_EQ(oc, nullptr);
            ++spillSteps;
            spill += budget;
            recordOutNoneTransfer(measureId, budget);
            return;
        }
        EXPECT_NE(oc, nullptr);
        if (conceptId == out) {
            ++outSteps;
            if (isStream) ++outStreamSteps;
            else ++outPulseSteps;
            double cons = 0.0;
            if (!matchPlan.empty()) {
                for (const auto& [loc, gain] : matchPlan) {
                    EXPECT_EQ(ogmrOutChannelContextAddMatch(oc, bvStr(loc), gain), OGMR_STATUS_OK);
                }
                if (probeCommitOnOut) armCommitProbe();
            } else {
                if (probeCommitOnOut) armCommitProbe();
                if (!consumeZero) {
                    cons = budget;
                    EXPECT_EQ(ogmrOutChannelContextConsume(oc, cons), OGMR_STATUS_OK);
                    delivered += cons;
                }
            }
            if (isStream && closeOutOnStep) {
                EXPECT_EQ(ogmrOutChannelContextClose(oc), OGMR_STATUS_OK);
            }
            recordOutTransfer(measureId, budget, cons);
            return;
        }
        const double cons = budget;
        EXPECT_EQ(ogmrOutChannelContextConsume(oc, cons), OGMR_STATUS_OK);
        recordOutTransfer(measureId, budget, cons);
    }

    static void OGMR_CALL defaultStepPulse(void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext oc) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.recordStepPulse(*info);
        w.handleOutAction(info->measureId, info->conceptId, info->budget, false, oc);
    }

    static void OGMR_CALL defaultStepStream(void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.recordStepStream(*info);
        if (info->conceptId == w.out) w.outDt = info->dTau;
        w.handleOutAction(info->measureId, info->conceptId, info->budget, true, oc);
    }

    static void OGMR_CALL defaultCloseOut(void* ud, const OgmrOutChannelCloseInfo* info) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.recordCloseOut(*info);
        ++w.outCloses;
    }

    static void OGMR_CALL defaultDiag(void* ud, const OgmrDiagnostic* diag) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.diags.push_back(*diag);
        ++w.diagnostics;
    }

    static void OGMR_CALL defaultCancelResidual(void* ud, const OgmrCancelResidualInfo* info) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        checkLocusView(info->locus);
        if (info->locus.size > 0u) {
            EXPECT_EQ(reinterpret_cast<uintptr_t>(info->locus.data) % 16u, 0u);
        }
        w.cancelResiduals.push_back(CancelResidualEvent{
            info->measureId, info->amount, strFromView(info->locus), info->sourceTag
        });
    }

    explicit ConformanceGraph(size_t measureCount = 1, uint32_t fuel = 128u, double epsilon = 0.0)
        : m(measureCount), exactSupplied(measureCount), exactConsumed(measureCount), exactTerminal(measureCount) {
        OgmrAllocator vt = memory.vtable();
        OgmrContextDesc cd{&vt, fuel, epsilon};
        EXPECT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        for (size_t i = 0; i < measureCount; ++i) {
            const auto name = std::to_string(i);
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv(name.c_str()), &m[i]), OGMR_STATUS_OK);
        }
        out = addConcept("out");
    }

    ~ConformanceGraph() {
        ogmrExecutionRelease(exec);
        ogmrAdapterRelease(adapter);
        ogmrGraphRelease(graph);
        ogmrGraphBuilderRelease(gb);
        ogmrLexiconRelease(lex);
        ogmrLexiconBuilderRelease(lb);
        ogmrContextRelease(ctx);
        EXPECT_EQ(memory.live, 0u);
        EXPECT_EQ(memory.violations, 0u);
        EXPECT_TRUE(memory.blocks.empty());
        EXPECT_EQ(memory.liveBytes, 0u);
    }

    ConformanceGraph(const ConformanceGraph&) = delete;
    ConformanceGraph& operator=(const ConformanceGraph&) = delete;

    OgmrConceptId addConcept(const char* name, std::initializer_list<OgmrMeasureId> allowed = {}) {
        return addConceptDesc(lb, name, allowed);
    }

    void convert(size_t from, size_t to, double rate, double loss = 0.0) {
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m[from], m[to], rate, loss), OGMR_STATUS_OK);
    }

    OgmrNodeId node(size_t measure = 0, double theta = 0.0, double gamma = 0.0, OgmrConceptId cid = 0) {
        if (!gb) {
            EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        }
        OgmrNodeDesc nd{m[measure], cid, theta, gamma, 0u, nullptr};
        OgmrNodeId id = OGMR_NODE_ID_NONE;
        EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nd, &id), OGMR_STATUS_OK);
        return id;
    }

    OgmrNodeId sink(size_t measure = 0) { return node(measure, 0.0, 0.0, out); }

    void edge(OgmrNodeId from, OgmrNodeId to, double weight = 1.0, double bw = kInf,
              OgmrExitKind kind = OGMR_EXIT_KIND_NONE) {
        OgmrChannelDesc channel{from, to, kind, weight, bw};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &channel), OGMR_STATUS_OK);
    }

    void observeMerges() {
        mergeFn = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries,
                     OgmrLocusSink sink) -> OgmrBool {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.merges.emplace_back(w.trace.size(), count);
            for (uint32_t i = 0; i < count; ++i) {
                w.merged.emplace_back(strFromView(entries[i].locus), entries[i].weight);
            }
            EXPECT_EQ(ogmrLocusSinkWrite(sink, bvStr("p")), OGMR_STATUS_OK);
            return OGMR_TRUE;
        };
    }

    void start(OgmrStepMode mode = OGMR_STEP_MODE_FIXED, OgmrBytesView initialLocus = {}) {
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graph), OGMR_STATUS_OK);
        AdapterCallbacks cbs{
            openInFn, stepInFn, closeInFn,
            openOutFn, stepPulseFn, stepStreamFn, closeOutFn,
            mergeFn, diagFn, cancelResidualFn
        };
        adapter = makeAdapter(ctx, cbs);
        ASSERT_NE(adapter, nullptr);
        OgmrExecutionDesc desc{initialLocus, 0u, mode};
        ASSERT_EQ(ogmrExecutionCreate(graph, adapter, &desc, &exec), OGMR_STATUS_OK);
    }

    void step(double dt = 1.0) {
        ASSERT_EQ(ogmrExecutionStep(exec, dt, this), OGMR_STATUS_OK);
        EXPECT_TRUE(exec->isLedgerBalanced(1e-9));
    }

    int stepUntilFinished(int maxTicks = 64, double dt = 1.0) {
        int ticks = 0;
        while (ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE && ticks < maxTicks) {
            step(dt);
            ++ticks;
        }
        return ticks;
    }

    std::vector<ChannelEvent> inEvents() const {
        std::vector<ChannelEvent> result;
        for (const auto& e : trace) {
            if (e.isIn()) result.push_back(e);
        }
        return result;
    }

    std::vector<ChannelEvent> outEvents(OgmrConceptId cid) const {
        std::vector<ChannelEvent> result;
        for (const auto& e : trace) {
            if (e.isOut() && e.conceptId == cid) result.push_back(e);
        }
        return result;
    }

    std::vector<ChannelEvent> outNoneEvents() const {
        return outEvents(OGMR_CONCEPT_ID_NONE);
    }

    void expectCommitProbeZero(int expectedProbes = 1) {
        memory.watchFuel = nullptr;
        EXPECT_EQ(commitProbes, expectedProbes);
        EXPECT_EQ(memory.commitAllocations, 0u);
    }
};

} // namespace ogmr::test
