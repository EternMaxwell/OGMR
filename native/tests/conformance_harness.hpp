#pragma once

#include "ogmr/ogmr.h"
#include "runtime.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <initializer_list>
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

inline OgmrStringView sv(const char* s) {
    return OgmrStringView{s, OGMR_STRLEN};
}

inline OgmrBytesView bvStr(const std::string& s) {
    return OgmrBytesView{s.empty() ? nullptr : static_cast<const void*>(s.data()), s.size()};
}

inline std::string strFromView(OgmrBytesView v) {
    if (!v.data || v.size == 0) return {};
    return std::string(static_cast<const char*>(v.data), v.size);
}

inline void assertLedgerBalanced(OgmrRun run) {
    ASSERT_NE(run, nullptr);
    EXPECT_TRUE(run->isLedgerBalanced(1e-9));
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

// Rule D1-Expanded (H4): Independent arbitrary-precision exact dyadic rational (M * 2^exp2)
// implemented strictly in test code with ZERO dependency on production ScaledPos or CompileRat.
// Resolves arbitrary binary64 exponent gaps (including 1 + 2^-113 and DBL_MAX + DBL_TRUE_MIN) exactly.
struct TestExactDyadic {
    std::vector<uint64_t> limbs; // little-endian base 2^64; normalized so empty == 0, else (limbs[0] & 1) == 1 && limbs.back() != 0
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

    static TestExactDyadic fromSignedLimb(double x, int64_t e, bool& outNeg) {
        outNeg = (x < 0.0);
        const double ax = outNeg ? -x : x;
        if (!(ax > 0.0)) { outNeg = false; return zero(); }
        TestExactDyadic d = fromDouble(ax);
        d.exp2 += e;
        return d;
    }

    static TestExactDyadic fromScaledPos(const ogmr::detail::ScaledPos& s) {
        EXPECT_FALSE(s.isInf);
        if (s.isZero()) return zero();
        TestExactDyadic pos = zero();
        TestExactDyadic neg = zero();
        for (double limb : {s.hi, s.lo, s.lo2}) {
            bool isNeg = false;
            const TestExactDyadic mag = fromSignedLimb(limb, s.exp2, isNeg);
            if (isNeg) neg = add(neg, mag);
            else       pos = add(pos, mag);
        }
        return sub(pos, neg);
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

// Track all live bytes, including transient overlap during a successful reallocation.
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

    OgmrAllocator vtable() { return {this, allocFn, reallocFn, freeFn}; }
};

// Compare channels by opening order since separate runs use different handles.
struct ChannelEvent {
    char event;
    size_t ordinal;
    OgmrChannelDirection direction;
    OgmrMeasureId measure;
    OgmrConceptId conceptId;
    double dt, budget;
    int reason;
    std::string locus;
    bool operator==(const ChannelEvent&) const = default;
};

inline void PrintTo(const ChannelEvent& e, std::ostream* os) {
    *os << e.event << e.ordinal << " measure=" << e.measure << " concept=" << e.conceptId
        << " dt=" << std::hexfloat << e.dt << " budget=" << e.budget << std::defaultfloat
        << " reason=" << e.reason << " locus=" << ::testing::PrintToString(e.locus);
}

// Unified flat conformance test harness (owning context/lexicon/graph/run + AuditAllocator).
struct ConformanceGraph {
    using Kind = ogmr::detail::UnhandledKeyKind;
    using Steps = std::initializer_list<std::pair<double, double>>;

    AuditAllocator memory;
    OgmrContext ctx = nullptr;
    OgmrLexiconBuilder lb = nullptr;
    OgmrLexicon lex = nullptr;
    OgmrPatternBuilder pb = nullptr;
    OgmrGraph graph = nullptr;
    OgmrRun run = nullptr;
    std::vector<OgmrMeasureId> m;
    OgmrConceptId out = 0, delay = 0, relay = 0;
    double relayB = kInf;
    OgmrAdapter adapter{};
    double inB = kInf, amount = 1.0, outB = kInf, delayB = kInf, otherConceptB = kInf;
    double otherInB = kInf, otherAmount = 1.0;
    double inBudget = -1.0, delayDt = -1.0, delayBudget = -1.0;
    double topoB = -1.0, outDt = -1.0, delivered = 0.0, spill = 0.0;
    int inSteps = 0, outSteps = 0, spillSteps = 0, diagnostics = 0;
    int outOpens = 0, delayOpens = 0, delaySteps = 0;
    int commitProbes = 0;
    bool supplyBudget = false, keepInputs = false;
    bool sawGridUnit = false;
    size_t contacts = 0;
    size_t accepted = 0;
    bool rejectOut = false, consumeZero = false;
    bool probeCommitOnOut = false;
    std::vector<std::pair<std::string, double>> matchPlan;
    std::vector<OgmrDiagnostic> diags;
    std::vector<std::pair<std::string, double>> merged;
    double matchSeconds = 0.0;
    std::vector<OgmrChannel> handles;
    std::vector<ChannelEvent> trace;
    std::vector<std::pair<size_t, uint32_t>> merges;
    bool rejectLargeMerge = false;
    std::vector<double> debits;
    decltype(adapter.stepChannel) originalStep = nullptr;
    // Rule D1-Expanded (H4): Independent per-measure exact dyadic accounting of actual clamped
    // IN supply, actual clamped OUT(concept) consumption, and OUT(NONE) terminal payments.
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

    void recordClampedTransfer(const OgmrChannelStep& info, double rawReturn) {
        const size_t mi = measureIndexOf(info.measureId);
        if (mi >= exactSupplied.size()) return;
        if (info.direction == OGMR_CHANNEL_DIRECTION_IN) {
            const double eff = (std::isfinite(rawReturn) && rawReturn > 0.0)
                ? std::min(rawReturn, info.budget) : 0.0;
            exactSupplied[mi] = exactSupplied[mi] + TestExactDyadic::fromDouble(eff);
        } else if (info.conceptId != OGMR_CONCEPT_ID_NONE) {
            const double eff = (std::isfinite(rawReturn) && rawReturn > 0.0)
                ? std::min(rawReturn, info.budget) : 0.0;
            exactConsumed[mi] = exactConsumed[mi] + TestExactDyadic::fromDouble(eff);
        } else {
            exactTerminal[mi] = exactTerminal[mi] + TestExactDyadic::fromDouble(info.budget);
        }
    }

    TestExactDyadic exactPaid(size_t measureIdx = 0u) const {
        return exactConsumed.at(measureIdx) + exactTerminal.at(measureIdx);
    }

    void armCommitProbe() {
        ++commitProbes;
        memory.watchFuel = &run->activeTickFuel;
        memory.dispatchFuel = run->activeTickFuel;
    }

    template <class Info>
    void record(char event, const Info& info, double dt, double budget, int reason = 0) {
        const auto v = info.locus;
        if (v.size == 0u) {
            EXPECT_EQ(v.data, nullptr);
        } else {
            EXPECT_NE(v.data, nullptr);
        }
        if (event == 'O') handles.push_back(info.channel);
        const auto it = std::find(handles.begin(), handles.end(), info.channel);
        EXPECT_NE(it, handles.end());
        trace.push_back({event, static_cast<size_t>(it - handles.begin()), info.direction,
                         info.measureId, info.conceptId, dt, budget, reason, strFromView(v)});
    }

    static double OGMR_CALL defaultOpen(void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.record('O', *info, 0.0, info->topologyBandwidth);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            return info->measureId == w.m[0] ? w.inB : w.otherInB;
        }
        if (info->conceptId == w.out) {
            ++w.outOpens;
            if (w.rejectOut) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            w.topoB = info->topologyBandwidth;
            return w.outB;
        }
        if (w.relay && info->conceptId == w.relay) return w.relayB;
        if (w.delay && info->conceptId == w.delay) {
            ++w.delayOpens;
            return w.delayB;
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) return w.otherConceptB;
        return kInf;
    }

    static double OGMR_CALL defaultStep(void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
        auto& w = *static_cast<ConformanceGraph*>(ud);
        w.record('S', *info, info->dTau, info->budget);
        double ret = info->budget;
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            ++w.inSteps;
            w.inBudget = info->budget;
            if (!w.keepInputs) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
            }
            ret = w.supplyBudget ? info->budget
                                 : (info->measureId == w.m[0] ? w.amount : w.otherAmount);
        } else if (w.delay && info->conceptId == w.delay) {
            ++w.delaySteps;
            w.delayDt = info->dTau;
            w.delayBudget = info->budget;
            ret = 0.0;
        } else if (w.relay && info->conceptId == w.relay) {
            ret = info->budget;
        } else if (info->conceptId == w.out) {
            ++w.outSteps;
            w.outDt = info->dTau;
            if (!w.matchPlan.empty()) {
                for (const auto& [loc, gain] : w.matchPlan) {
                    EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr(loc), gain), OGMR_STATUS_OK);
                }
                if (w.probeCommitOnOut) w.armCommitProbe();
                ret = 0.0;
            } else {
                if (w.probeCommitOnOut) w.armCommitProbe();
                if (w.consumeZero) {
                    ret = 0.0;
                } else {
                    w.delivered += info->budget;
                    ret = info->budget;
                }
            }
        } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            ++w.spillSteps;
            w.spill += info->budget;
            ret = info->budget;
        }
        w.recordClampedTransfer(*info, ret);
        return ret;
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
        adapter.userdata = this;
        adapter.openChannel = &ConformanceGraph::defaultOpen;
        adapter.stepChannel = &ConformanceGraph::defaultStep;
        originalStep = adapter.stepChannel;
        adapter.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            static_cast<ConformanceGraph*>(ud)->record('C', *info, 0.0, 0.0, info->reason);
        };
        adapter.onDiagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.diags.push_back(*diag);
            ++w.diagnostics;
        };
    }

    ~ConformanceGraph() {
        ogmrRunRelease(run);
        ogmrGraphRelease(graph);
        ogmrPatternBuilderRelease(pb);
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

    OgmrConceptId addConcept(const char* name) {
        OgmrConceptId id = 0;
        OgmrConceptDesc desc{sv(name), OGMR_MEASURE_ID_NONE, 0u, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &desc, &id), OGMR_STATUS_OK);
        return id;
    }

    void convert(size_t from, size_t to, double rate, double loss = 0.0) {
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m[from], m[to], rate, loss), OGMR_STATUS_OK);
    }

    OgmrNodeId node(size_t measure = 0, double theta = 0.0, double gamma = 0.0, OgmrConceptId cid = 0) {
        if (!pb) {
            EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        }
        OgmrNodeDesc nd{m[measure], cid, theta, gamma, 0u, nullptr};
        OgmrNodeId id = 0;
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &id), OGMR_STATUS_OK);
        return id;
    }

    OgmrNodeId sink(size_t measure = 0) { return node(measure, 0.0, 0.0, out); }

    void edge(OgmrNodeId from, OgmrNodeId to, double weight = 1.0, double bw = kInf,
              OgmrExitKind kind = OGMR_EXIT_KIND_NONE) {
        OgmrChannelDesc channel{from, to, kind, weight, bw};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &channel), OGMR_STATUS_OK);
    }

    void start(OgmrStepMode mode = OGMR_STEP_MODE_FIXED, OgmrBytesView initialLocus = {}) {
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
        OgmrRunDesc desc{initialLocus, 0u, mode};
        ASSERT_EQ(ogmrRunCreate(graph, &adapter, &desc, &run), OGMR_STATUS_OK);
    }

    void step(double dt = 1.0) {
        ASSERT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
        EXPECT_TRUE(run->isLedgerBalanced(1e-9));
    }

    int stepUntilFinished(int maxTicks = 64, double dt = 1.0) {
        int ticks = 0;
        while (ogmrRunGetState(run) == OGMR_RUN_STATE_ACTIVE && ticks < maxTicks) {
            step(dt);
            ++ticks;
        }
        return ticks;
    }

    std::vector<ChannelEvent> events(OgmrChannelDirection direction, OgmrConceptId cid) const {
        std::vector<ChannelEvent> result;
        for (const auto& e : trace) {
            if (e.direction == direction && e.conceptId == cid) result.push_back(e);
        }
        return result;
    }

    void collectConceptEvents(OgmrConceptId cid,
                              std::vector<std::pair<std::string, double>>& stepByLocus,
                              std::vector<std::string>& closeLoci,
                              int expectedCloseReason = OGMR_CLOSE_REASON_DEPLETED) const {
        for (const auto& ev : events(OGMR_CHANNEL_DIRECTION_OUT, cid)) {
            if (ev.event == 'S') stepByLocus.emplace_back(ev.locus, ev.budget);
            if (ev.event == 'C') {
                EXPECT_EQ(ev.reason, expectedCloseReason);
                closeLoci.push_back(ev.locus);
            }
        }
    }

    // Compare the complete lifetime, including the ordinal on every callback.
    void expectChannel(OgmrChannelDirection dir, OgmrMeasureId measure, OgmrConceptId cid,
                       size_t ordinal, Steps steps,
                       int closeReason, double openTopoB, std::string openLocus = {},
                       std::string stepLocus = {}, std::string closeLocus = {}) const {
        std::vector<ChannelEvent> actual;
        for (const auto& e : trace) {
            if (e.ordinal == ordinal) actual.push_back(e);
        }
        ASSERT_FALSE(actual.empty());
        std::vector<ChannelEvent> expected{{'O', ordinal, dir, measure, cid, 0.0, openTopoB, 0, openLocus}};
        for (auto [dt, budget] : steps)
            expected.push_back({'S', ordinal, dir, measure, cid, dt, budget, 0, stepLocus});
        if (closeReason >= 0)
            expected.push_back({'C', ordinal, dir, measure, cid, 0.0, 0.0, closeReason, closeLocus});
        EXPECT_EQ(actual, expected);
    }

    // Pin interleaving as well as the per-channel payloads, including nested spills.
    void expectOrder(const char* order) const {
        std::string actual;
        for (const auto& e : trace) {
            if (!actual.empty()) actual += ' ';
            actual += e.event;
            actual += std::to_string(e.ordinal);
        }
        EXPECT_EQ(actual, order) << ::testing::PrintToString(trace);
    }

    void expectSpill(OgmrMeasureId measure, double dt, double budget, bool closed = true) const {
        const auto spills = events(OGMR_CHANNEL_DIRECTION_OUT, OGMR_CONCEPT_ID_NONE);
        ASSERT_EQ(spills.size(), closed ? 3u : 2u);
        EXPECT_EQ(spillSteps, 1);
        expectChannel(OGMR_CHANNEL_DIRECTION_OUT, measure, OGMR_CONCEPT_ID_NONE, spills.front().ordinal,
                      {{dt, budget}}, closed ? OGMR_CLOSE_REASON_DEPLETED : -1, kInf);
    }

    void expectToken(size_t index, OgmrNodeId target, double amountExpected,
                     double rem, double span, bool continuous) const {
        ASSERT_LT(index, run->pendingTokens.size());
        const auto& tok = run->pendingTokens[index];
        EXPECT_EQ(tok.targetNode, target - 1);
        EXPECT_NEAR(tok.amount.toDoubleNearest(), amountExpected, kTol);
        EXPECT_EQ(tok.remDt.toDoubleNearest(), rem);
        EXPECT_EQ(tok.spanDt.toDoubleNearest(), span);
        EXPECT_EQ(tok.isContinuous, continuous);
    }

    void expectLimit(size_t count) const {
        ASSERT_EQ(diags.size(), count);
        for (const auto& diag : diags) EXPECT_EQ(diag.code, OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT);
    }

    void expectCommitProbeZero(int expectedProbes = 1) {
        memory.watchFuel = nullptr;
        EXPECT_EQ(commitProbes, expectedProbes);
        EXPECT_EQ(memory.commitAllocations, 0u);
    }

    void expectFinishedDrained() const {
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        for (const auto& b : run->intBufs) EXPECT_TRUE(b.isZero());
        EXPECT_TRUE(run->pendingTokens.empty());
        for (const auto& c : run->outChannels) EXPECT_TRUE(c.closed);
        EXPECT_EQ(run->physicalHeld(0), 0.0);
        EXPECT_TRUE(run->isLedgerBalanced(1e-9));
    }

    // Finish the idle decay and check the same persistent leak channel closes.
    void drainLeak(double dt, double budget, double tailBudget) {
        expectSpill(m[0], dt, budget, false);
        keepInputs = false;
        amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(step(2048.0));
        const auto leaks = events(OGMR_CHANNEL_DIRECTION_OUT, OGMR_CONCEPT_ID_NONE);
        ASSERT_EQ(leaks.size(), 4u);
        expectChannel(OGMR_CHANNEL_DIRECTION_OUT, m[0], 0, leaks.front().ordinal,
                      {{dt, budget}, {2048.0, tailBudget}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
    }

    // Round 14+ ledger & terminal channel assertions.
    void balance(uint32_t i, double input, double absorbed, double lost,
                 double held, double convertedIn, double convertedOut) const {
        SCOPED_TRACE(i);
        ASSERT_LT(i, run->ledger.size());
        const auto& l = run->ledger[i];
        EXPECT_NEAR(l.inflow.toDoubleNearest(), input, kTol * std::max(1.0, std::abs(input)));
        EXPECT_NEAR(l.absorbed.toDoubleNearest(), absorbed, kTol * std::max(1.0, std::abs(absorbed)));
        EXPECT_NEAR(l.unhandled.toDoubleNearest(), lost, kTol * std::max(1.0, std::abs(lost)));
        EXPECT_NEAR(run->physicalHeld(i), held, kTol * std::max(1.0, std::abs(held)));
        EXPECT_NEAR(l.convIn.toDoubleNearest(), convertedIn, kTol * std::max(1.0, std::abs(convertedIn)));
        EXPECT_NEAR(l.convOut.toDoubleNearest(), convertedOut, kTol * std::max(1.0, std::abs(convertedOut)));
        EXPECT_TRUE(run->isLedgerBalanced(1e-9));
    }

    void single(double input, double absorbed, double lost, double held) const {
        ASSERT_EQ(run->ledger.size(), 1u);
        balance(0, input, absorbed, lost, held, 0.0, 0.0);
    }

    void checkState(OgmrRunState state, size_t limits = 0) const {
        EXPECT_EQ(ogmrRunGetState(run), state);
        EXPECT_TRUE(run->pendingTokens.empty());
        expectLimit(limits);
    }

    void channel(size_t ordinal, OgmrConceptId id, Steps steps, int reason,
                 double topo = kInf, const char* locus = "L", size_t measure = 0) const {
        expectChannel(ordinal ? OGMR_CHANNEL_DIRECTION_OUT : OGMR_CHANNEL_DIRECTION_IN,
                      m.at(measure), id, ordinal, steps, reason, topo, locus, locus, locus);
    }

    void terminal(size_t index, size_t ordinal, Kind kind, OgmrNodeId nodeId, bool closed) const {
        ASSERT_LT(index, run->unhandledChs.size());
        const auto& u = run->unhandledChs[index];
        ASSERT_LT(ordinal, handles.size());
        ASSERT_NE(u.handle, nullptr);
        EXPECT_EQ(u.handle, handles[ordinal]);
        EXPECT_EQ(u.channelId, u.handle->channelId);
        EXPECT_EQ(u.closed, closed);
        EXPECT_TRUE(u.pendingAmt.isZero());
        ASSERT_LT(u.keyIdx, run->unhandledKeys.size());
        const auto& key = run->unhandledKeys[u.keyIdx];
        EXPECT_EQ(key.kind, kind);
        EXPECT_EQ(key.a, nodeId - 1);
    }

    void returnAll(bool match) {
        consumeZero = true;
        if (!match) return;
        adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (!w.keepInputs) EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                w.recordClampedTransfer(*info, w.amount);
                return w.amount;
            }
            if (info->conceptId == w.out) {
                ++w.outSteps;
                EXPECT_EQ(ogmrStepContextAddMatch(sc, info->locus, 1.0), OGMR_STATUS_OK);
                w.recordClampedTransfer(*info, 0.0);
                return 0.0;
            }
            w.recordClampedTransfer(*info, info->budget);
            return info->budget;
        };
    }

    // Round 16+ helpers.
    bool fired(OgmrNodeId nodeId) const {
        return std::any_of(run->streamKeys.begin(), run->streamKeys.end(), [&](const auto& key) {
            return key.kind == ogmr::detail::StreamKeyKind::LifPulse && key.id == nodeId - 1;
        });
    }

    void splitWeight(OgmrNodeId in, OgmrNodeId target) {
        edge(in, target, 0.5 - 0x1p-34);
        edge(in, target, 0x1p-34 - 0x1p-67);
    }

    void observe(bool rejectLarge) {
        rejectLargeMerge = rejectLarge;
        adapter.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries,
                               OgmrLocusSink sink) -> OgmrBool {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.merges.emplace_back(w.trace.size(), count);
            for (uint32_t i = 0; i < count; ++i)
                w.merged.emplace_back(strFromView(entries[i].locus), entries[i].weight);
            w.consumeZero = w.rejectLargeMerge && count > 5;
            EXPECT_EQ(ogmrLocusSinkWrite(sink, bvStr("p")), OGMR_STATUS_OK);
            return OGMR_TRUE;
        };
    }

    void traceDebits() {
        adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && !info->conceptId)
                w.debits.push_back(w.run->ledger[0].unhandled.toDoubleNearest());
            return w.originalStep(ud, info, sc);
        };
    }

    // Round 17+ helpers.
    void inject(OgmrNodeId lif, double rem, double span, double quantity, bool clean = true) {
        auto& token = run->pendingTokens.emplace_back(run->alloc);
        token.targetNode = lif - 1;
        token.remDt = ogmr::detail::ScaledPos::fromDouble(rem);
        token.spanDt = ogmr::detail::ScaledPos::fromDouble(span);
        token.isContinuous = span > 0.0;
        token.cleanCredit = clean;
        token.amount = ogmr::detail::ScaledPos::fromDouble(quantity);
        token.refScale = ogmr::detail::ScaledPos::fromDouble(quantity);
        token.locus.assign(bvStr("L"));
        run->ledger[0].inflow = run->ledger[0].inflow + ogmr::detail::ScaledPos::fromDouble(quantity);
    }

    void noOutput() const {
        EXPECT_EQ(outOpens, 0);
        EXPECT_EQ(outSteps, 0);
        EXPECT_TRUE(events(OGMR_CHANNEL_DIRECTION_OUT, out).empty());
        EXPECT_TRUE(run->ledger[0].absorbed.isZero());
    }

    void emptyLoop(OgmrNodeId router, double bandwidth) const {
        const auto& edges = graph->outEdgeIndices[router - 1];
        const auto loop = std::find_if(edges.begin(), edges.end(), [&](auto id) {
            return graph->edges[id].toNode == router - 1;
        });
        ASSERT_NE(loop, edges.end());
        EXPECT_EQ(graph->edges[*loop].bandwidth, bandwidth);
        EXPECT_NEAR(graph->edges[*loop].weight, 0.5, kTol);
        EXPECT_TRUE(run->tickSteppedEdges.empty());
        for (const auto& b : run->intBufs) {
            EXPECT_EQ(b.edgeId, *loop);
            EXPECT_TRUE(b.q.isZero());
        }
    }
};

} // namespace ogmr::test
