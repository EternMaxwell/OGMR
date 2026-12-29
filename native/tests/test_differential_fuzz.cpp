#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "conformance_harness.hpp"

#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <limits>
#include <memory>
#include <random>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

#ifdef _WIN32
#define NOMINMAX
#include <windows.h>
#else
#include <cerrno>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

namespace {

using namespace ogmr::test;

// Exact binary64 rational serialization and v1.0.0 Lean oracle fixture representation.
std::string mulPow2Decimal(uint64_t base, int shift) {
    constexpr uint32_t kBase = 1000000000u;
    std::vector<uint32_t> limbs;
    for (; base > 0ull; base /= kBase) limbs.push_back(static_cast<uint32_t>(base % kBase));
    if (limbs.empty()) return "0";
    for (int s = 0; s < shift; ++s) {
        uint64_t carry = 0;
        for (uint32_t& w : limbs) {
            const uint64_t cur = static_cast<uint64_t>(w) * 2ull + carry;
            w = static_cast<uint32_t>(cur % kBase);
            carry = cur / kBase;
        }
        if (carry > 0) limbs.push_back(static_cast<uint32_t>(carry));
    }
    std::ostringstream os;
    os << limbs.back();
    for (size_t i = limbs.size() - 1u; i-- > 0;) {
        char buf[16];
        std::snprintf(buf, sizeof(buf), "%09u", limbs[i]);
        os << buf;
    }
    return os.str();
}

std::string exactDoubleToRatPair(double x) {
    if (x == 0.0) return "0 1";
    const uint64_t bits = std::bit_cast<uint64_t>(x);
    const bool neg = (bits >> 63u) != 0ull;
    const int rawExp = static_cast<int>((bits >> 52u) & 0x7ffu);
    uint64_t mant = bits & ((1ull << 52u) - 1ull);
    int exp2 = (rawExp == 0) ? -1074 : (rawExp - 1075);
    if (rawExp != 0) mant |= (1ull << 52u);
    const int tz = std::countr_zero(mant);
    mant >>= tz;
    exp2 += tz;
    if (exp2 >= 0) return (neg ? "-" : "") + mulPow2Decimal(mant, exp2) + " 1";
    return (neg ? "-" : "") + std::to_string(mant) + " " + mulPow2Decimal(1ull, -exp2);
}

struct RatLit {
    int64_t num = 0;
    uint64_t den = 1;
    int exp2Shift = 0;
    double toDouble() const noexcept {
        const double q = static_cast<double>(num) / static_cast<double>(den);
        return (exp2Shift == 0) ? q : std::ldexp(q, exp2Shift);
    }
    std::string serializeBinary64() const { return exactDoubleToRatPair(toDouble()); }
};

struct BwLit {
    bool isInf = true;
    RatLit val{0, 1};
    static BwLit inf() noexcept { return {true, {0, 1}}; }
    static BwLit zeroInf() noexcept { return {false, {0, 1}}; }
    static BwLit finite(int64_t n, uint64_t d = 1) noexcept { return {false, {n, d}}; }
    double toDouble() const noexcept { return isInf ? kInf : val.toDouble(); }
    std::string serialize() const { return isInf ? std::string("INF") : val.serializeBinary64(); }
};

struct FuzzConcept {
    std::vector<uint32_t> allowedMeasures; // empty = wildcard, 1 = bound, >=2 = whitelist
    uint32_t nParams = 0;
};
struct FuzzConv { uint32_t u = 0, v = 0; RatLit rate{1, 1}, loss{0, 1}; };
struct FuzzNode { uint32_t m = 0; int32_t c = -1; RatLit theta{0, 1}, leak{0, 1}; };
struct FuzzEdge { uint32_t u = 0, v = 0; int32_t exitKind = -1; RatLit weight{1, 1}; BwLit bw = BwLit::inf(); };

struct FuzzInRule {
    RatLit supply{10, 1};
    uint32_t supplyMode = 0;  // 0 = fixed, 1 = rate_x_dt, 2 = frac_budget
    BwLit bw = BwLit::inf();
    bool closeOnOpen = false;
    uint32_t closeOnStep = 1;
    int32_t openLoc = -1;
    int32_t stepLoc = -1;
};

struct FuzzOutRule {
    int32_t conceptIdx = -1;
    BwLit bw = BwLit::inf();
    bool closeOnOpen = false;
    RatLit cons{1, 1};
    uint32_t consMode = 1;    // 0 = fixed, 1 = frac_budget
    uint32_t closeOnStep = 0;
    uint32_t matchCount = 0;
    RatLit matchGain{0, 1};
    int32_t openLoc = -1;
    int32_t stepLoc = -1;
};

struct FuzzAction {
    enum class Kind { Step, Cancel } kind = Kind::Step;
    RatLit dt{1, 1};
};

struct FuzzCase {
    std::string id;
    uint32_t nM = 1, nC = 1;
    std::vector<FuzzConcept> concepts;
    std::vector<FuzzConv> convs;
    std::vector<FuzzNode> nodes;
    std::vector<FuzzEdge> edges;
    bool exactSubstep = false;
    uint32_t maxAct = 256;
    RatLit qEps{1, 1000000000};
    FuzzInRule inRule;
    std::vector<FuzzOutRule> outRules;
    std::vector<FuzzAction> actions;
    bool hasPositiveLeak = false;
};

enum class TraceKind { OI, SI, CI, OO, SP, SS, CO, D, CR };

const char* traceKindStr(TraceKind k) noexcept {
    switch (k) {
        case TraceKind::OI: return "OI";
        case TraceKind::SI: return "SI";
        case TraceKind::CI: return "CI";
        case TraceKind::OO: return "OO";
        case TraceKind::SP: return "SP";
        case TraceKind::SS: return "SS";
        case TraceKind::CO: return "CO";
        case TraceKind::D:  return "D";
        case TraceKind::CR: return "CR";
    }
    return "?";
}

struct TraceEv {
    TraceKind kind = TraceKind::D;
    uint32_t ord = 0;
    char flowKind = 0; // 'C' or 'P' on OO; 0 otherwise
    char dir = 0;      // 'O' or 'U' on SP/SS; 0 otherwise
    uint32_t m = 0;
    int32_t c = -1;    // >= 0 on OO/CO/SP(O)/SS(O); -1 otherwise
    uint32_t code = 0; // close reason (0..2) on CI/CO, or diag code (1..5) on D
    double dt = 0.0;   // dTau on SI/SS
    double val = 0.0;  // topoB on OI/OO, budget on SI/SP/SS
    uint32_t inLoc = 0, outLoc = 0;
    std::string rawDt;
};

struct EvalResult {
    std::string kind, parseError;
    uint32_t status = 0, opens = 0, steps = 0, closes = 0, diags = 0;
    uint32_t d[5] = {0, 0, 0, 0, 0};
    double outBudgetSum = 0.0, dtSum = 0.0;
    bool sawNearThresholdUlp = false, sawPadeThreshold = false;
    std::vector<TraceEv> events;
    std::vector<uint64_t> actionEvBounds;
    struct MRow { double inflow = 0, convIn = 0, convOut = 0, absorbed = 0, unhandled = 0, held = 0, cancelled = 0; };
    std::vector<MRow> measures;
    std::vector<TestExactDyadic> exactSupplied, exactConsumed, exactTerminal;
};

uint32_t decodeLocU32(OgmrBytesView v) noexcept {
    if (!v.data || v.size != sizeof(uint32_t)) return 0u;
    uint32_t val = 0u;
    std::memcpy(&val, v.data, sizeof(val));
    return val;
}

// Strict arbitrary-precision rational and v1.0.0 Lean oracle response parsers.
TestExactDyadic dyadicFromDecUInt(const std::string& dec) {
    TestExactDyadic r = TestExactDyadic::zero();
    for (size_t pos = 0u; pos < dec.size();) {
        const size_t chunk = std::min<size_t>(9u, dec.size() - pos);
        uint64_t mul = 1ull, add = 0ull;
        for (size_t i = 0u; i < chunk; ++i) {
            mul *= 10ull;
            add = add * 10ull + static_cast<uint64_t>(dec[pos + i] - '0');
        }
        uint64_t carry = add;
        for (uint64_t& w : r.limbs) {
            const uint64_t p0 = (w & 0xFFFFFFFFull) * mul + (carry & 0xFFFFFFFFull);
            const uint64_t p1 = (w >> 32u) * mul + (carry >> 32u) + (p0 >> 32u);
            w = (p0 & 0xFFFFFFFFull) | (p1 << 32u);
            carry = p1 >> 32u;
        }
        if (carry > 0ull) r.limbs.push_back(carry);
        pos += chunk;
    }
    r.exp2 = 0;
    r.normalize();
    return r;
}

bool tryParseExactRatToDouble(const std::string& s, double& outVal, bool allowInf = false, bool allowNeg = false) {
    if (s.empty()) return false;
    if (s == "INF") { if (!allowInf) return false; outVal = kInf; return true; }
    const auto slash = s.find('/');
    if (slash != std::string::npos && s.find('/', slash + 1u) != std::string::npos) return false;
    std::string ns = (slash == std::string::npos) ? s : s.substr(0, slash);
    std::string ds = (slash == std::string::npos) ? std::string("1") : s.substr(slash + 1u);
    if (ns.empty() || ds.empty()) return false;
    bool neg = false;
    if (ns[0] == '-') { if (!allowNeg) return false; neg = true; ns.erase(0, 1); }
    auto allDigits = [](const std::string& x) {
        return !x.empty() && std::all_of(x.begin(), x.end(), [](char c) { return c >= '0' && c <= '9'; });
    };
    if (!allDigits(ns) || !allDigits(ds)) return false;
    auto stripZeros = [](std::string& x) { size_t i = 0; while (i + 1u < x.size() && x[i] == '0') ++i; x.erase(0, i); };
    stripZeros(ns);
    stripZeros(ds);
    if (ds == "0") return false;
    if (ns == "0") { outVal = 0.0; return true; }

    const TestExactDyadic num = dyadicFromDecUInt(ns), den = dyadicFromDecUInt(ds);
    if (den.isZero()) return false;
    if (num.isZero()) { outVal = 0.0; return true; }
    const int64_t approxE = num.msbPos() - den.msbPos();
    if (approxE > 1026) { if (!allowInf) return false; outVal = neg ? -kInf : kInf; return true; }
    if (approxE < -1077) { outVal = 0.0; return true; }

    TestExactDyadic dAlign = den;
    dAlign.exp2 += approxE;
    int64_t e = (num >= dAlign) ? approxE : (approxE - 1);
    if (e > 1023) { if (!allowInf) return false; outVal = neg ? -kInf : kInf; return true; }
    if (e < -1075) { outVal = 0.0; return true; }

    int64_t k = (e >= -1022) ? (52 - e) : 1074;
    TestExactDyadic rem = num;
    rem.exp2 += k;
    uint64_t Q = 0ull;
    for (int bit = (e >= -1022) ? 52 : static_cast<int>(e + 1074); bit >= 0; --bit) {
        TestExactDyadic shifted = den;
        shifted.exp2 += bit;
        if (shifted <= rem) { rem = rem - shifted; Q |= (1ull << static_cast<unsigned>(bit)); }
    }
    if (!rem.isZero()) {
        TestExactDyadic twoRem = rem;
        twoRem.exp2 += 1;
        const int c = TestExactDyadic::cmp(twoRem, den);
        if (c > 0 || (c == 0 && (Q & 1ull) != 0ull)) ++Q;
    }
    if (e >= -1022 && Q == (1ull << 53u)) {
        Q >>= 1u; ++e; --k;
        if (e > 1023) { if (!allowInf) return false; outVal = neg ? -kInf : kInf; return true; }
    }
    const double val = std::ldexp(static_cast<double>(Q), -static_cast<int>(k));
    outVal = neg ? -val : val;
    return true;
}

bool tryParseU32Strict(const std::string& s, uint32_t& out) {
    if (s.empty()) return false;
    uint64_t acc = 0;
    for (char c : s) {
        if (c < '0' || c > '9' || (acc = acc * 10ull + static_cast<uint64_t>(c - '0')) > UINT32_MAX) return false;
    }
    out = static_cast<uint32_t>(acc);
    return true;
}

bool tryParseI32Strict(const std::string& s, int32_t& out) {
    if (s.empty()) return false;
    const bool neg = (s[0] == '-');
    size_t i = neg ? 1u : 0u;
    if (i >= s.size()) return false;
    int64_t acc = 0;
    for (; i < s.size(); ++i) {
        if (s[i] < '0' || s[i] > '9' || (acc = acc * 10ll + static_cast<int64_t>(s[i] - '0')) > 2147483648ll) return false;
    }
    if (neg) acc = -acc;
    if (acc < INT32_MIN || acc > INT32_MAX) return false;
    out = static_cast<int32_t>(acc);
    return true;
}

std::vector<std::string> splitStr(const std::string& s, char delim) {
    std::vector<std::string> out;
    for (size_t start = 0; start <= s.size();) {
        const auto pos = s.find(delim, start);
        if (pos == std::string::npos) { out.push_back(s.substr(start)); break; }
        out.push_back(s.substr(start, pos - start));
        start = pos + 1u;
    }
    return out;
}

// Parse v1.0.0 Lean Main.lean split trace grammar:
//   D:<code>
//   OI:<ord>:<m>:<topoB>:<inLoc>
//   SI:<ord>:<m>:<dTau>:<budget>:<inLoc>:<outLoc>
//   CI:<ord>:<m>:<reason>:<inLoc>:<outLoc>
//   OO:<ord>:<C|P>:<m>:<c>:<topoB>:<inLoc>
//   SP:<ord>:<O|U>:<m>:<c|-1>:<budget>:<inLoc>:<outLoc>
//   SS:<ord>:<O|U>:<m>:<c|-1>:<dTau>:<budget>:<inLoc>:<outLoc>
//   CO:<ord>:<m>:<c>:<reason>:<inLoc>:<outLoc>
bool tryParseTraceEvents(const std::string& trStr, std::vector<TraceEv>& out) {
    out.clear();
    if (trStr.empty()) return false;
    if (trStr == "-") return true;
    auto validOutDirC = [](char dir, int32_t c) noexcept {
        return (dir == 'U') ? (c == -1) : (dir == 'O' && c >= 0);
    };
    for (const auto& item : splitStr(trStr, ';')) {
        const auto p = splitStr(item, ':');
        if (item.empty() || p.empty()) return false;
        TraceEv ev{};
        if (p[0] == "D") {
            ev.kind = TraceKind::D;
            if (p.size() != 2u || !tryParseU32Strict(p[1], ev.code) || ev.code < 1u || ev.code > 5u) return false;
        } else if (p[0] == "OI") {
            ev.kind = TraceKind::OI;
            if (p.size() != 5u || !tryParseU32Strict(p[1], ev.ord) || !tryParseU32Strict(p[2], ev.m) ||
                !tryParseExactRatToDouble(p[3], ev.val, true) || std::isnan(ev.val) || ev.val < 0.0 ||
                !tryParseU32Strict(p[4], ev.inLoc)) return false;
        } else if (p[0] == "SI") {
            ev.kind = TraceKind::SI;
            if (p.size() != 7u) return false;
            ev.rawDt = p[3];
            if (!tryParseU32Strict(p[1], ev.ord) || !tryParseU32Strict(p[2], ev.m) ||
                !tryParseExactRatToDouble(p[3], ev.dt, false) ||
                !tryParseExactRatToDouble(p[4], ev.val, true) ||
                !std::isfinite(ev.dt) || ev.dt < 0.0 || std::isnan(ev.val) || ev.val < 0.0 ||
                !tryParseU32Strict(p[5], ev.inLoc) || !tryParseU32Strict(p[6], ev.outLoc)) return false;
        } else if (p[0] == "CI") {
            ev.kind = TraceKind::CI;
            if (p.size() != 6u || !tryParseU32Strict(p[1], ev.ord) || !tryParseU32Strict(p[2], ev.m) ||
                !tryParseU32Strict(p[3], ev.code) || ev.code > 2u ||
                !tryParseU32Strict(p[4], ev.inLoc) || !tryParseU32Strict(p[5], ev.outLoc)) return false;
        } else if (p[0] == "OO") {
            ev.kind = TraceKind::OO;
            if (p.size() != 7u || p[2].size() != 1u) return false;
            ev.flowKind = p[2][0];
            if ((ev.flowKind != 'C' && ev.flowKind != 'P') ||
                !tryParseU32Strict(p[1], ev.ord) || !tryParseU32Strict(p[3], ev.m) ||
                !tryParseI32Strict(p[4], ev.c) || ev.c < 0 ||
                !tryParseExactRatToDouble(p[5], ev.val, true) || std::isnan(ev.val) || ev.val < 0.0 ||
                !tryParseU32Strict(p[6], ev.inLoc)) return false;
        } else if (p[0] == "SP") {
            ev.kind = TraceKind::SP;
            if (p.size() != 8u || p[2].size() != 1u) return false;
            ev.dir = p[2][0];
            if (!tryParseU32Strict(p[1], ev.ord) || !tryParseU32Strict(p[3], ev.m) ||
                !tryParseI32Strict(p[4], ev.c) || !validOutDirC(ev.dir, ev.c) ||
                !tryParseExactRatToDouble(p[5], ev.val, false) || !std::isfinite(ev.val) || ev.val < 0.0 ||
                !tryParseU32Strict(p[6], ev.inLoc) || !tryParseU32Strict(p[7], ev.outLoc)) return false;
        } else if (p[0] == "SS") {
            ev.kind = TraceKind::SS;
            if (p.size() != 9u || p[2].size() != 1u) return false;
            ev.dir = p[2][0];
            ev.rawDt = p[5];
            if (!tryParseU32Strict(p[1], ev.ord) || !tryParseU32Strict(p[3], ev.m) ||
                !tryParseI32Strict(p[4], ev.c) || !validOutDirC(ev.dir, ev.c) ||
                !tryParseExactRatToDouble(p[5], ev.dt, false) ||
                !tryParseExactRatToDouble(p[6], ev.val, false) ||
                !std::isfinite(ev.dt) || ev.dt < 0.0 || !std::isfinite(ev.val) || ev.val < 0.0 ||
                !tryParseU32Strict(p[7], ev.inLoc) || !tryParseU32Strict(p[8], ev.outLoc)) return false;
        } else if (p[0] == "CO") {
            ev.kind = TraceKind::CO;
            if (p.size() != 7u || !tryParseU32Strict(p[1], ev.ord) || !tryParseU32Strict(p[2], ev.m) ||
                !tryParseI32Strict(p[3], ev.c) || ev.c < 0 ||
                !tryParseU32Strict(p[4], ev.code) || ev.code > 2u ||
                !tryParseU32Strict(p[5], ev.inLoc) || !tryParseU32Strict(p[6], ev.outLoc)) return false;
        } else if (p[0] == "CR") {
            ev.kind = TraceKind::CR;
            if (p.size() != 3u || !tryParseU32Strict(p[1], ev.m) ||
                !tryParseExactRatToDouble(p[2], ev.val, false) || !std::isfinite(ev.val) || !(ev.val > 0.0)) return false;
        } else {
            return false;
        }
        out.push_back(ev);
    }
    return true;
}

bool isDoubleLeExactRat(double x, const std::string& ratStr) {
    if (!std::isfinite(x) || x < 0.0 || ratStr.empty() || ratStr == "INF") return false;
    const auto slash = ratStr.find('/');
    const std::string ns = (slash == std::string::npos) ? ratStr : ratStr.substr(0, slash);
    const std::string ds = (slash == std::string::npos) ? std::string("1") : ratStr.substr(slash + 1u);
    if (ns.empty() || ds.empty() || ns[0] == '-' || ds[0] == '-') return false;
    const TestExactDyadic dx = (x > 0.0) ? TestExactDyadic::fromDouble(x) : TestExactDyadic::zero();
    const TestExactDyadic denD = dyadicFromDecUInt(ds);
    return !denD.isZero() && (dx * denD) <= dyadicFromDecUInt(ns);
}

std::pair<TestExactDyadic, TestExactDyadic> spParts(const ogmr::detail::ScaledPos& x) {
    TestExactDyadic pos{}, neg{};
    auto addTerm = [&](double v) {
        if (v == 0.0) return;
        int sh = 0;
        const uint64_t sig = static_cast<uint64_t>(std::ldexp(std::frexp(std::abs(v), &sh), 53));
        if (sig == 0ull) return;
        TestExactDyadic d{{sig}, x.exp2 + static_cast<int64_t>(sh) - 53};
        d.normalize();
        if (v > 0.0) pos = pos + d; else neg = neg + d;
    };
    if (x.isFinitePos()) { addTerm(x.hi); addTerm(x.lo); addTerm(x.lo2); }
    return {pos, neg};
}

bool tracesMatchStructurally(const EvalResult& a, const EvalResult& b) {
    if (a.events.size() != b.events.size()) return false;
    for (size_t i = 0; i < a.events.size(); ++i) {
        const auto &x = a.events[i], &y = b.events[i];
        if (x.kind != y.kind || x.ord != y.ord || x.flowKind != y.flowKind ||
            x.dir != y.dir || x.m != y.m || x.c != y.c || x.code != y.code ||
            x.inLoc != y.inLoc || x.outLoc != y.outLoc) return false;
    }
    return true;
}

std::string formatTrace(const std::vector<TraceEv>& evs) {
    std::ostringstream os;
    for (size_t i = 0; i < evs.size(); ++i) {
        if (i > 0u) os << ';';
        const auto& e = evs[i];
        os << traceKindStr(e.kind) << ':';
        switch (e.kind) {
            case TraceKind::D:  os << e.code; break;
            case TraceKind::OI: os << e.ord << ':' << e.m << ':' << e.val << ':' << e.inLoc; break;
            case TraceKind::SI: os << e.ord << ':' << e.m << ':' << e.dt << ':' << e.val << ':' << e.inLoc << ':' << e.outLoc; break;
            case TraceKind::CI: os << e.ord << ':' << e.m << ':' << e.code << ':' << e.inLoc << ':' << e.outLoc; break;
            case TraceKind::OO: os << e.ord << ':' << e.flowKind << ':' << e.m << ':' << e.c << ':' << e.val << ':' << e.inLoc; break;
            case TraceKind::SP: os << e.ord << ':' << e.dir << ':' << e.m << ':' << e.c << ':' << e.val << ':' << e.inLoc << ':' << e.outLoc; break;
            case TraceKind::SS: os << e.ord << ':' << e.dir << ':' << e.m << ':' << e.c << ':' << e.dt << ':' << e.val << ':' << e.inLoc << ':' << e.outLoc; break;
            case TraceKind::CO: os << e.ord << ':' << e.m << ':' << e.c << ':' << e.code << ':' << e.inLoc << ':' << e.outLoc; break;
            case TraceKind::CR: os << e.m << ':' << e.val; break;
        }
    }
    return os.str();
}

void expectMeasureRowNear(const EvalResult::MRow& nm, const EvalResult::MRow& lm,
                          double tol, const std::string& tag) {
    EXPECT_NEAR(nm.inflow,    lm.inflow,    tol) << tag;
    EXPECT_NEAR(nm.convIn,    lm.convIn,    tol) << tag;
    EXPECT_NEAR(nm.convOut,   lm.convOut,   tol) << tag;
    EXPECT_NEAR(nm.absorbed,  lm.absorbed,  tol) << tag;
    EXPECT_NEAR(nm.unhandled, lm.unhandled, tol) << tag;
    EXPECT_NEAR(nm.held,      lm.held,      tol) << tag;
    EXPECT_NEAR(nm.cancelled, lm.cancelled, tol) << tag;
}

void expectTracesNear(const EvalResult& N, const EvalResult& L, double relTol, const std::string& label) {
    ASSERT_EQ(N.events.size(), L.events.size())
        << label << "\nN=" << formatTrace(N.events) << "\nL=" << formatTrace(L.events);
    for (size_t i = 0; i < N.events.size(); ++i) {
        const auto &ne = N.events[i], &le = L.events[i];
        EXPECT_EQ(ne.kind,     le.kind)     << label << " ev#" << i;
        EXPECT_EQ(ne.ord,      le.ord)      << label << " ev#" << i;
        EXPECT_EQ(ne.flowKind, le.flowKind) << label << " ev#" << i;
        EXPECT_EQ(ne.dir,      le.dir)      << label << " ev#" << i;
        EXPECT_EQ(ne.m,        le.m)        << label << " ev#" << i;
        EXPECT_EQ(ne.c,        le.c)        << label << " ev#" << i;
        EXPECT_EQ(ne.code,     le.code)     << label << " ev#" << i;
        EXPECT_EQ(ne.inLoc,    le.inLoc)    << label << " ev#" << i;
        EXPECT_EQ(ne.outLoc,   le.outLoc)   << label << " ev#" << i;
        if (ne.kind == TraceKind::OI || ne.kind == TraceKind::OO ||
            ne.kind == TraceKind::SI || ne.kind == TraceKind::SP || ne.kind == TraceKind::SS ||
            ne.kind == TraceKind::CR) {
            if (std::isinf(le.val) || std::isinf(ne.val)) {
                EXPECT_EQ(std::isinf(ne.val), std::isinf(le.val)) << label << " ev#" << i;
            } else {
                EXPECT_NEAR(ne.val, le.val, relTol * std::max(1e-12, std::max(std::abs(le.val), std::abs(ne.val)))) << label << " ev#" << i;
            }
        }
        if (ne.kind == TraceKind::SI || ne.kind == TraceKind::SS) {
            EXPECT_NEAR(ne.dt, le.dt, relTol * std::max(1e-12, std::max(std::abs(le.dt), std::abs(ne.dt)))) << label << " ev#" << i;
        }
    }
}

std::vector<TraceEv> normalizeEventOrdinals(std::vector<TraceEv> evs) {
    std::unordered_map<uint32_t, uint32_t> remap;
    uint32_t nextOrd = 0u;
    for (auto& e : evs) {
        if (e.kind == TraceKind::D || e.kind == TraceKind::CR) continue;
        auto it = remap.find(e.ord);
        if (it == remap.end()) {
            const uint32_t mapped = nextOrd++;
            remap.emplace(e.ord, mapped);
            e.ord = mapped;
        } else {
            e.ord = it->second;
        }
    }
    return evs;
}

void expectInChannelTraceExact(const EvalResult& N, const EvalResult& L, double relTol, const std::string& label) {
    auto isInEv = [](const TraceEv& e) noexcept {
        return e.kind == TraceKind::OI || e.kind == TraceKind::SI || e.kind == TraceKind::CI;
    };
    EvalResult nIn{}, lIn{};
    for (const auto& e : N.events) if (isInEv(e)) nIn.events.push_back(e);
    for (const auto& e : L.events) if (isInEv(e)) lIn.events.push_back(e);
    expectTracesNear(nIn, lIn, relTol, label + " [IN-channels]");
}

std::vector<bool> computeLifReachableConcepts(const FuzzCase& fc) {
    const size_t nV = fc.nodes.size();
    std::vector<bool> reach(nV, false);
    std::vector<size_t> q;
    for (size_t v = 0; v < nV; ++v) {
        if (fc.nodes[v].c < 0 && fc.nodes[v].theta.num > 0) {
            reach[v] = true;
            q.push_back(v);
        }
    }
    for (size_t head = 0; head < q.size(); ++head) {
        const size_t u = q[head];
        for (const auto& e : fc.edges) {
            if (e.u == u && e.v < nV && !reach[e.v]) {
                reach[e.v] = true;
                q.push_back(e.v);
            }
        }
    }
    std::vector<bool> cReach(fc.nC, false);
    for (size_t v = 0; v < nV; ++v) {
        if (reach[v] && fc.nodes[v].c >= 0 && static_cast<size_t>(fc.nodes[v].c) < fc.nC) {
            cReach[static_cast<size_t>(fc.nodes[v].c)] = true;
        }
    }
    return cReach;
}

void expectLifIndependentConceptsExact(const FuzzCase& fc, const EvalResult& N, const EvalResult& L,
                                       double relTol, const std::string& label) {
    const std::vector<bool> cReach = computeLifReachableConcepts(fc);
    auto keep = [&](const TraceEv& e) noexcept {
        if (e.kind == TraceKind::OI || e.kind == TraceKind::SI || e.kind == TraceKind::CI) return true;
        if (e.kind == TraceKind::OO || e.kind == TraceKind::CO ||
            ((e.kind == TraceKind::SP || e.kind == TraceKind::SS) && e.dir == 'O')) {
            return e.c >= 0 && static_cast<size_t>(e.c) < cReach.size() && !cReach[static_cast<size_t>(e.c)];
        }
        return false;
    };
    EvalResult nSub{}, lSub{};
    for (const auto& e : N.events) if (keep(e)) nSub.events.push_back(e);
    for (const auto& e : L.events) if (keep(e)) lSub.events.push_back(e);
    nSub.events = normalizeEventOrdinals(std::move(nSub.events));
    lSub.events = normalizeEventOrdinals(std::move(lSub.events));
    expectTracesNear(nSub, lSub, relTol, label + " [LIF-independent]");
}

EvalResult stripSubUlpOutDustEvents(const EvalResult& src, double dustThresh) {
    std::unordered_map<uint32_t, bool> ordHasNonDustStep;
    std::unordered_map<uint32_t, bool> ordHasDustStep;
    for (const auto& e : src.events) {
        if (e.kind == TraceKind::SP || e.kind == TraceKind::SS) {
            if (e.val > 0.0 && e.val < dustThresh) {
                ordHasDustStep[e.ord] = true;
            } else {
                ordHasNonDustStep[e.ord] = true;
            }
        }
    }
    EvalResult out{};
    for (const auto& e : src.events) {
        if ((e.kind == TraceKind::SP || e.kind == TraceKind::SS) && e.val > 0.0 && e.val < dustThresh) {
            continue;
        }
        if ((e.kind == TraceKind::OO || e.kind == TraceKind::CO) &&
            ordHasDustStep[e.ord] && !ordHasNonDustStep[e.ord]) {
            continue;
        }
        out.events.push_back(e);
    }
    out.events = normalizeEventOrdinals(std::move(out.events));
    return out;
}

std::string serializeCase(const FuzzCase& fc) {
    std::ostringstream os;
    os << "CASE " << fc.id << "\nLEX " << fc.nM << " " << fc.nC << "\n";
    for (uint32_t c = 0; c < fc.nC; ++c) {
        const auto& fcC = (c < fc.concepts.size()) ? fc.concepts[c] : FuzzConcept{};
        os << "CONCEPT " << fcC.allowedMeasures.size();
        for (uint32_t am : fcC.allowedMeasures) os << " " << am;
        os << " " << fcC.nParams << "\n";
    }
    for (const auto& cv : fc.convs) {
        os << "CONV " << cv.u << " " << cv.v << " " << cv.rate.serializeBinary64()
           << " " << cv.loss.serializeBinary64() << "\n";
    }
    os << "GRAPH " << fc.nodes.size() << "\n";
    for (const auto& nd : fc.nodes) {
        os << "NODE " << nd.m << " " << nd.c << " " << nd.theta.serializeBinary64()
           << " " << nd.leak.serializeBinary64() << "\n";
    }
    for (const auto& e : fc.edges) {
        os << "EDGE " << e.u << " " << e.v << " " << e.exitKind << " "
           << e.weight.serializeBinary64() << " " << e.bw.serialize() << "\n";
    }
    os << "CFG " << (fc.exactSubstep ? 1 : 0) << " " << fc.maxAct << " " << fc.qEps.serializeBinary64() << "\n";
    os << "IN_RULE " << fc.inRule.supply.serializeBinary64() << " " << fc.inRule.supplyMode
       << " " << fc.inRule.bw.serialize() << " " << (fc.inRule.closeOnOpen ? 1 : 0)
       << " " << fc.inRule.closeOnStep << " " << fc.inRule.openLoc << " " << fc.inRule.stepLoc << "\n";
    for (const auto& r : fc.outRules) {
        os << "OUT_RULE " << r.conceptIdx << " " << r.bw.serialize() << " " << (r.closeOnOpen ? 1 : 0)
           << " " << r.cons.serializeBinary64() << " " << r.consMode << " " << r.closeOnStep
           << " " << r.matchCount << " " << r.matchGain.serializeBinary64()
           << " " << r.openLoc << " " << r.stepLoc << "\n";
    }
    for (const auto& act : fc.actions) {
        if (act.kind == FuzzAction::Kind::Step) os << "STEP " << act.dt.serializeBinary64() << "\n";
        else os << "CANCEL\n";
    }
    os << "END\n";
    return os.str();
}

// Parse exact v1.0.0 Lean DiffOracle response lines:
//   RES <id> OK status=... opens=... steps=... closes=... diags=... d0=... d1=... d2=... d3=... d4=... asums=... dtsum=... trace=... | m0:...
bool tryParseLeanResults(const std::string& out, std::unordered_map<std::string, EvalResult>& res, std::string& errOut) {
    res.clear();
    errOut.clear();
    std::istringstream is(out);
    std::string line;
    while (std::getline(is, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.empty()) continue;
        std::istringstream ls(line);
        std::string tag, id, kind;
        if (!(ls >> tag >> id >> kind) || tag != "RES" || id.empty() || res.count(id) != 0u) {
            errOut = "Malformed or duplicate RES header: " + line;
            return false;
        }
        EvalResult er;
        er.kind = kind;
        if (kind == "ERR_PARSE") {
            std::string extra;
            if (!(ls >> er.parseError) || er.parseError.empty() || (ls >> extra)) { errOut = "Bad ERR_PARSE: " + id; return false; }
        } else if (kind == "ERR_LEX" || kind == "ERR_GRAPH") {
            std::string extra;
            if (ls >> extra) { errOut = "Trailing token on " + kind + ": " + id; return false; }
        } else if (kind == "OK") {
            std::string tok;
            bool inMeasures = false;
            uint32_t seenMask = 0u;
            const std::pair<const char*, uint32_t*> u32Keys[9] = {
                {"opens", &er.opens}, {"steps", &er.steps}, {"closes", &er.closes}, {"diags", &er.diags},
                {"d0", &er.d[0]}, {"d1", &er.d[1]}, {"d2", &er.d[2]}, {"d3", &er.d[3]}, {"d4", &er.d[4]}
            };
            while (ls >> tok) {
                if (tok == "|") { if (inMeasures) { errOut = "Dup '|' " + id; return false; } inMeasures = true; continue; }
                if (!inMeasures) {
                    const auto eq = tok.find('=');
                    if (eq == std::string::npos) { errOut = "Bad tok: " + tok; return false; }
                    const std::string k = tok.substr(0, eq), vStr = tok.substr(eq + 1u);
                    uint32_t bit = 99u;
                    bool ok = false;
                    if (k == "status")     { bit = 0u;  ok = tryParseU32Strict(vStr, er.status) && er.status <= 2u; }
                    else if (k == "asums") { bit = 10u; ok = tryParseExactRatToDouble(vStr, er.outBudgetSum, false) && er.outBudgetSum >= 0.0; }
                    else if (k == "dtsum") { bit = 11u; ok = tryParseExactRatToDouble(vStr, er.dtSum, false) && er.dtSum >= 0.0; }
                    else if (k == "trace") { bit = 12u; ok = tryParseTraceEvents(vStr, er.events); }
                    else {
                        for (uint32_t j = 0; j < 9u; ++j) {
                            if (k == u32Keys[j].first) { bit = 1u + j; ok = tryParseU32Strict(vStr, *u32Keys[j].second); break; }
                        }
                    }
                    if (!ok || bit >= 13u || (seenMask & (1u << bit)) != 0u) { errOut = "Bad key " + tok; return false; }
                    seenMask |= (1u << bit);
                } else {
                    const auto col = tok.find(':');
                    const auto cols = (col == std::string::npos) ? std::vector<std::string>{} : splitStr(tok.substr(col + 1u), ',');
                    EvalResult::MRow row{};
                    double* flds[7] = {&row.inflow, &row.convIn, &row.convOut, &row.absorbed, &row.unhandled, &row.held, &row.cancelled};
                    bool rowOk = (col != std::string::npos && tok.substr(0, col) == ("m" + std::to_string(er.measures.size())) && cols.size() == 7u);
                    for (int j = 0; rowOk && j < 7; ++j) {
                        rowOk = tryParseExactRatToDouble(cols[static_cast<size_t>(j)], *flds[j], false) && *flds[j] >= 0.0;
                    }
                    if (!rowOk) { errOut = "Bad measure row: " + tok; return false; }
                    er.measures.push_back(row);
                }
            }
            if (!inMeasures || seenMask != ((1u << 13u) - 1u)) { errOut = "Incomplete RES OK: " + id; return false; }
            uint32_t cntO = 0u, cntS = 0u, cntC = 0u, cntD = 0u;
            for (const auto& ev : er.events) {
                switch (ev.kind) {
                    case TraceKind::OI:
                    case TraceKind::OO: ++cntO; break;
                    case TraceKind::SI:
                    case TraceKind::SP:
                    case TraceKind::SS: ++cntS; break;
                    case TraceKind::CI:
                    case TraceKind::CO: ++cntC; break;
                    case TraceKind::D:  ++cntD; break;
                    case TraceKind::CR: break;
                }
            }
            if (cntO != er.opens || cntS != er.steps || cntC != er.closes || cntD != er.diags) {
                errOut = "Counter mismatch: " + id;
                return false;
            }
        } else {
            errOut = "Unknown RES kind: " + kind;
            return false;
        }
        res.emplace(std::move(id), std::move(er));
    }
    return true;
}

std::unordered_map<std::string, EvalResult> parseLeanResults(const std::string& out) {
    std::unordered_map<std::string, EvalResult> res;
    std::string err;
    if (!tryParseLeanResults(out, res, err)) ADD_FAILURE() << "Lean oracle parse error: " << err;
    return res;
}

// Fail-closed Lean batch oracle subprocess runners (Windows and POSIX).
constexpr size_t kMaxOracleOutputBytes = 64u * 1024u * 1024u;

#ifdef _WIN32
struct UniqueWinHandle {
    HANDLE h = nullptr;
    UniqueWinHandle() = default;
    explicit UniqueWinHandle(HANDLE v) noexcept : h(v) {}
    ~UniqueWinHandle() noexcept { reset(); }
    UniqueWinHandle(const UniqueWinHandle&) = delete;
    UniqueWinHandle& operator=(const UniqueWinHandle&) = delete;
    void reset(HANDLE v = nullptr) noexcept { if (h && h != INVALID_HANDLE_VALUE) CloseHandle(h); h = v; }
    HANDLE release() noexcept { HANDLE tmp = h; h = nullptr; return tmp; }
    HANDLE get() const noexcept { return h; }
    explicit operator bool() const noexcept { return h != nullptr && h != INVALID_HANDLE_VALUE; }
};

struct ProcThreadAttrGuard {
    std::vector<uint8_t> storage;
    LPPROC_THREAD_ATTRIBUTE_LIST list = nullptr;
    ~ProcThreadAttrGuard() noexcept { if (list) DeleteProcThreadAttributeList(list); }
    bool init(HANDLE* inheritHandles, DWORD count) {
        SIZE_T sz = 0;
        InitializeProcThreadAttributeList(nullptr, 1, 0, &sz);
        if (sz == 0) return false;
        storage.resize(sz);
        list = reinterpret_cast<LPPROC_THREAD_ATTRIBUTE_LIST>(storage.data());
        if (!InitializeProcThreadAttributeList(list, 1, 0, &sz)) { list = nullptr; return false; }
        return UpdateProcThreadAttribute(list, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
                                         inheritHandles, static_cast<SIZE_T>(count) * sizeof(HANDLE), nullptr, nullptr) != FALSE;
    }
};

bool runLeanBatchOracle(const std::string& exePath, const std::string& batchInput,
                        std::string& batchOutput, uint32_t timeoutMs = 60000u) {
    SECURITY_ATTRIBUTES sa{sizeof(SECURITY_ATTRIBUTES), nullptr, TRUE};
    HANDLE rIn = nullptr, wIn = nullptr, rOut = nullptr, wOut = nullptr;
    if (!CreatePipe(&rIn, &wIn, &sa, 0)) return false;
    UniqueWinHandle inRead(rIn), inWrite(wIn);
    if (!CreatePipe(&rOut, &wOut, &sa, 0)) return false;
    UniqueWinHandle outRead(rOut), outWrite(wOut);
    if (!SetHandleInformation(inWrite.get(), HANDLE_FLAG_INHERIT, 0) ||
        !SetHandleInformation(outRead.get(), HANDLE_FLAG_INHERIT, 0)) return false;

    UniqueWinHandle job(CreateJobObjectA(nullptr, nullptr));
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION jeli{};
    jeli.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    if (!job || !SetInformationJobObject(job.get(), JobObjectExtendedLimitInformation, &jeli, sizeof(jeli))) return false;

    HANDLE inheritList[2] = {inRead.get(), outWrite.get()};
    ProcThreadAttrGuard attrGuard;
    if (!attrGuard.init(inheritList, 2u)) return false;

    STARTUPINFOEXA siEx{};
    siEx.StartupInfo.cb = sizeof(siEx);
    siEx.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    siEx.StartupInfo.hStdInput = inRead.get();
    siEx.StartupInfo.hStdOutput = outWrite.get();
    siEx.StartupInfo.hStdError = outWrite.get();
    siEx.lpAttributeList = attrGuard.list;

    PROCESS_INFORMATION pi{};
    std::string cmd = "\"" + exePath + "\" --eval";
    std::vector<char> cmdBuf(cmd.begin(), cmd.end());
    cmdBuf.push_back('\0');
    const BOOL ok = CreateProcessA(nullptr, cmdBuf.data(), nullptr, nullptr, TRUE,
                                   CREATE_NO_WINDOW | CREATE_SUSPENDED | EXTENDED_STARTUPINFO_PRESENT,
                                   nullptr, nullptr, &siEx.StartupInfo, &pi);
    inRead.reset(); outWrite.reset();
    if (!ok) return false;

    UniqueWinHandle childProc(pi.hProcess), childThread(pi.hThread);
    auto killTree = [&]() -> bool {
        if (job) (void)TerminateJobObject(job.get(), 1u);
        (void)TerminateProcess(childProc.get(), 1u);
        return WaitForSingleObject(childProc.get(), 5000u) == WAIT_OBJECT_0;
    };
    if (!AssignProcessToJobObject(job.get(), childProc.get()) ||
        ResumeThread(childThread.get()) == static_cast<DWORD>(-1)) { (void)killTree(); return false; }

    struct WriterState {
        UniqueWinHandle h; std::string data;
        std::atomic<bool> stop{false}, writeFailed{false};
        std::atomic<size_t> bytesWritten{0u};
    };
    auto ws = std::make_shared<WriterState>();
    ws->h.reset(inWrite.release()); ws->data = batchInput;
    auto* threadArg = new std::shared_ptr<WriterState>(ws);
    UniqueWinHandle wt(CreateThread(nullptr, 0, [](LPVOID p) -> DWORD {
        std::unique_ptr<std::shared_ptr<WriterState>> holder(static_cast<std::shared_ptr<WriterState>*>(p));
        auto& s = **holder;
        for (size_t off = 0; off < s.data.size() && !s.stop.load(std::memory_order_acquire);) {
            DWORD written = 0;
            const DWORD chunk = static_cast<DWORD>(std::min<size_t>(s.data.size() - off, 32768u));
            if (!WriteFile(s.h.get(), s.data.data() + off, chunk, &written, nullptr) || written == 0) {
                s.writeFailed.store(true, std::memory_order_release);
                break;
            }
            off += written; s.bytesWritten.store(off, std::memory_order_release);
        }
        s.h.reset(); return 0;
    }, threadArg, 0, nullptr));
    if (!wt) { delete threadArg; ws->h.reset(); (void)killTree(); return false; }

    batchOutput.clear(); char buf[8192];
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(timeoutMs);
    bool timedOut = false, outputCapped = false, readFailed = false, cleanEof = false, childExited = false, killVerified = true;

    for (;;) {
        if (std::chrono::steady_clock::now() >= deadline) { timedOut = true; killVerified = killTree(); break; }
        DWORD avail = 0;
        if (!PeekNamedPipe(outRead.get(), nullptr, 0, nullptr, &avail, nullptr)) {
            if (GetLastError() == ERROR_BROKEN_PIPE) cleanEof = true; else readFailed = true;
            break;
        }
        if (avail > 0) {
            DWORD nRead = 0;
            if (!ReadFile(outRead.get(), buf, std::min<DWORD>(avail, sizeof(buf)), &nRead, nullptr)) {
                if (GetLastError() == ERROR_BROKEN_PIPE) cleanEof = true; else readFailed = true;
                break;
            }
            if (nRead == 0) { cleanEof = true; break; }
            if (batchOutput.size() + nRead > kMaxOracleOutputBytes) { outputCapped = true; killVerified = killTree(); break; }
            batchOutput.append(buf, nRead); continue;
        }
        if (childExited) { Sleep(5u); continue; }
        if (WaitForSingleObject(childProc.get(), 5u) == WAIT_OBJECT_0) childExited = true;
    }
    outRead.reset();

    if (!timedOut && !outputCapped && !childExited) {
        const auto now = std::chrono::steady_clock::now();
        const DWORD remMs = (now < deadline) ? static_cast<DWORD>(std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count()) : 0u;
        if (WaitForSingleObject(childProc.get(), remMs) == WAIT_OBJECT_0) childExited = true;
        else { timedOut = true; killVerified = killTree(); }
    }
    job.reset();
    ws->stop.store(true, std::memory_order_release);
    bool writerJoined = (WaitForSingleObject(wt.get(), 2000u) == WAIT_OBJECT_0);
    if (!writerJoined) { (void)CancelSynchronousIo(wt.get()); writerJoined = (WaitForSingleObject(wt.get(), 3000u) == WAIT_OBJECT_0); }
    wt.reset();
    DWORD exitCode = 1;
    if (!timedOut && !outputCapped && childExited && !GetExitCodeProcess(childProc.get(), &exitCode)) exitCode = 1;
    return !timedOut && !outputCapped && !readFailed && cleanEof && killVerified && childExited &&
           writerJoined && !ws->writeFailed.load(std::memory_order_acquire) &&
           ws->bytesWritten.load(std::memory_order_acquire) == batchInput.size() && exitCode == 0;
}
#else
struct UniqueFd {
    int fd = -1;
    UniqueFd() = default;
    explicit UniqueFd(int v) noexcept : fd(v) {}
    ~UniqueFd() noexcept { reset(); }
    UniqueFd(const UniqueFd&) = delete;
    UniqueFd& operator=(const UniqueFd&) = delete;
    void reset(int v = -1) noexcept { if (fd >= 0) close(fd); fd = v; }
    int get() const noexcept { return fd; }
    explicit operator bool() const noexcept { return fd >= 0; }
};

void consumePendingSigPipe(const sigset_t& pipeSet) noexcept {
#if defined(__APPLE__)
    sigset_t pend{};
    if (sigpending(&pend) == 0 && sigismember(&pend, SIGPIPE) == 1) { int sig = 0; (void)sigwait(&pipeSet, &sig); }
#else
    struct timespec zeroTs{0, 0};
    while (sigtimedwait(&pipeSet, nullptr, &zeroTs) < 0 && errno == EINTR) {}
#endif
}

struct ThreadSigPipeGuard {
    sigset_t oldMask{}, pipeSet{};
    bool active = false, wasPendingBefore = false, sawEpipe = false;
    bool init() noexcept {
        sigemptyset(&pipeSet); sigaddset(&pipeSet, SIGPIPE);
        if (pthread_sigmask(SIG_BLOCK, &pipeSet, &oldMask) != 0) return false;
        sigset_t prePend{};
        if (sigpending(&prePend) != 0 || sigismember(&prePend, SIGPIPE) != 0) wasPendingBefore = true;
        active = true;
        return true;
    }
    ~ThreadSigPipeGuard() noexcept {
        if (!active) return;
        if (sawEpipe && !wasPendingBefore) consumePendingSigPipe(pipeSet);
        (void)pthread_sigmask(SIG_SETMASK, &oldMask, nullptr);
    }
    ThreadSigPipeGuard() = default;
    ThreadSigPipeGuard(const ThreadSigPipeGuard&) = delete;
    ThreadSigPipeGuard& operator=(const ThreadSigPipeGuard&) = delete;
};

bool runLeanBatchOracle(const std::string& exePath, const std::string& batchInput,
                        std::string& batchOutput, uint32_t timeoutMs = 60000u) {
    auto createPipe = [](UniqueFd& r, UniqueFd& w) noexcept -> bool {
        int fds[2] = {-1, -1};
#if defined(__linux__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
        if (pipe2(fds, O_CLOEXEC) != 0) return false;
#else
        if (pipe(fds) != 0) return false;
        auto setClo = [](int fd) noexcept { const int fl = fcntl(fd, F_GETFD); return fl >= 0 && fcntl(fd, F_SETFD, fl | FD_CLOEXEC) == 0; };
        if (!setClo(fds[0]) || !setClo(fds[1])) { close(fds[0]); close(fds[1]); return false; }
#endif
        r.reset(fds[0]); w.reset(fds[1]); return true;
    };

    UniqueFd inReadFd, inWriteFd, outReadFd, outWriteFd;
    if (!createPipe(inReadFd, inWriteFd) || !createPipe(outReadFd, outWriteFd)) return false;
    ThreadSigPipeGuard sigPipeGuard;
    if (!sigPipeGuard.init()) return false;

    std::string arg0 = exePath;
    char flag[] = "--eval";
    char* argv[] = {arg0.data(), flag, nullptr};
    sigset_t childRestoreMask = sigPipeGuard.oldMask;
    struct sigaction dflPipe{};
    dflPipe.sa_handler = SIG_DFL;
    sigemptyset(&dflPipe.sa_mask);

    const pid_t pid = fork();
    if (pid < 0) return false;
    if (pid == 0) {
        if (setpgid(0, 0) != 0 || sigaction(SIGPIPE, &dflPipe, nullptr) != 0 ||
            sigprocmask(SIG_SETMASK, &childRestoreMask, nullptr) != 0) _exit(126);
        int inRead = inReadFd.get(), outWrite = outWriteFd.get();
        if (inRead <= STDERR_FILENO && (inRead = fcntl(inRead, F_DUPFD_CLOEXEC, STDERR_FILENO + 1)) < 0) _exit(126);
        if (outWrite <= STDERR_FILENO && (outWrite = fcntl(outWrite, F_DUPFD_CLOEXEC, STDERR_FILENO + 1)) < 0) _exit(126);
        auto dup2Retry = [](int src, int dst) noexcept { for (;;) { if (dup2(src, dst) >= 0) return true; if (errno != EINTR) return false; } };
        if (!dup2Retry(inRead, STDIN_FILENO) || !dup2Retry(outWrite, STDOUT_FILENO) || !dup2Retry(outWrite, STDERR_FILENO)) _exit(126);
        if (inRead > STDERR_FILENO) close(inRead);
        if (outWrite > STDERR_FILENO) close(outWrite);
        execv(argv[0], argv);
        _exit(127);
    }

    struct PosixChildGuard {
        pid_t pid = -1; bool owned = false;
        explicit PosixChildGuard(pid_t p) noexcept : pid(p), owned(p > 0) {}
        bool killAndReap() noexcept {
            if (!owned) return false;
            (void)kill(-pid, SIGKILL); (void)kill(pid, SIGKILL);
            const auto killDeadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(5000);
            int st = 0;
            for (;;) {
                const pid_t r = waitpid(pid, &st, WNOHANG);
                if (r == pid) { owned = false; return true; }
                if (r < 0 && errno != EINTR) { if (errno == ECHILD) owned = false; return false; }
                if (std::chrono::steady_clock::now() >= killDeadline) return false;
                poll(nullptr, 0, 5);
            }
        }
        ~PosixChildGuard() noexcept { if (owned) (void)killAndReap(); }
        PosixChildGuard(const PosixChildGuard&) = delete;
        PosixChildGuard& operator=(const PosixChildGuard&) = delete;
    } childGuard(pid);

    inReadFd.reset(); outWriteFd.reset();
    (void)setpgid(pid, pid);
    auto setNonBlock = [](int fd) noexcept { const int fl = fcntl(fd, F_GETFL); return fl >= 0 && fcntl(fd, F_SETFL, fl | O_NONBLOCK) == 0; };
    if (!setNonBlock(inWriteFd.get()) || !setNonBlock(outReadFd.get())) { inWriteFd.reset(); outReadFd.reset(); (void)childGuard.killAndReap(); return false; }

    batchOutput.clear();
    size_t inOff = 0;
    bool writeFailed = false, readFailed = false, cleanEof = false, outputCapped = false, timedOut = false, killVerified = true;
    if (batchInput.empty()) inWriteFd.reset();
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(timeoutMs);
    char buf[8192];

    while (inWriteFd || outReadFd) {
        const auto now = std::chrono::steady_clock::now();
        if (now >= deadline) { timedOut = true; break; }
        const int remMs = static_cast<int>(std::clamp<int64_t>(
            std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count(), 1, static_cast<int64_t>(INT_MAX)));
        struct pollfd fds[2]; nfds_t nfds = 0; int idxIn = -1, idxOut = -1;
        if (inWriteFd) { idxIn  = static_cast<int>(nfds); fds[nfds++] = {inWriteFd.get(), POLLOUT, 0}; }
        if (outReadFd) { idxOut = static_cast<int>(nfds); fds[nfds++] = {outReadFd.get(), POLLIN, 0}; }
        const int pr = poll(fds, nfds, remMs);
        if (pr < 0) { if (errno == EINTR) continue; timedOut = true; break; }
        if (pr == 0) { timedOut = true; break; }

        if (idxIn >= 0 && (fds[idxIn].revents & (POLLOUT | POLLERR | POLLHUP | POLLNVAL))) {
            if (fds[idxIn].revents & POLLNVAL) { writeFailed = true; inWriteFd.reset(); }
            else {
                const ssize_t nw = write(inWriteFd.get(), batchInput.data() + inOff, std::min<size_t>(batchInput.size() - inOff, 32768u));
                if (nw > 0) { inOff += static_cast<size_t>(nw); if (inOff >= batchInput.size()) inWriteFd.reset(); }
                else if (!(nw < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR))) {
                    if (nw < 0 && errno == EPIPE) sigPipeGuard.sawEpipe = true;
                    writeFailed = true; inWriteFd.reset();
                }
            }
        }
        if (idxOut >= 0 && (fds[idxOut].revents & (POLLIN | POLLERR | POLLHUP | POLLNVAL))) {
            if (fds[idxOut].revents & POLLNVAL) { readFailed = true; outReadFd.reset(); }
            else {
                for (int drainIter = 0; drainIter < 16; ++drainIter) {
                    if (std::chrono::steady_clock::now() >= deadline) { timedOut = true; break; }
                    const ssize_t nr = read(outReadFd.get(), buf, sizeof(buf));
                    if (nr > 0) {
                        if (batchOutput.size() + static_cast<size_t>(nr) > kMaxOracleOutputBytes) { outputCapped = true; outReadFd.reset(); break; }
                        batchOutput.append(buf, static_cast<size_t>(nr));
                    } else if (nr == 0) { cleanEof = true; outReadFd.reset(); break; }
                    else if (errno == EAGAIN || errno == EWOULDBLOCK) break;
                    else if (errno != EINTR) { readFailed = true; outReadFd.reset(); break; }
                }
                if (timedOut || outputCapped) break;
            }
        }
    }
    inWriteFd.reset(); outReadFd.reset();

    int status = 0;
    bool childExited = false, waitFailed = false;
    if (!timedOut && !outputCapped) {
        for (;;) {
            const pid_t r = waitpid(pid, &status, WNOHANG);
            if (r == pid) { childExited = true; childGuard.owned = false; break; }
            if (r < 0 && errno != EINTR) { waitFailed = true; if (errno == ECHILD) childGuard.owned = false; break; }
            if (std::chrono::steady_clock::now() >= deadline) { timedOut = true; break; }
            poll(nullptr, 0, 5);
        }
    }
    if (childGuard.owned && (timedOut || outputCapped || !childExited)) { killVerified = childGuard.killAndReap(); return false; }
    return !waitFailed && !timedOut && !outputCapped && childExited && killVerified && cleanEof &&
           !writeFailed && !readFailed && (inOff == batchInput.size()) && WIFEXITED(status) && WEXITSTATUS(status) == 0;
}
#endif

bool isEnvFlagOne(const char* name) {
#ifdef _WIN32
    char* val = nullptr; size_t len = 0;
    const bool isOne = (_dupenv_s(&val, &len, name) == 0) && (val != nullptr) && (val[0] == '1');
    if (val) std::free(val);
    return isOne;
#else
    const char* val = std::getenv(name);
    return val != nullptr && val[0] == '1';
#endif
}

bool requireOracleOrSkip(std::string& outPath) {
#ifndef OGMR_VERIFY_EXE_PATH
    (void)outPath;
    if (isEnvFlagOne("OGMR_REQUIRE_ORACLE")) ADD_FAILURE() << "OGMR_REQUIRE_ORACLE=1 but OGMR_VERIFY_EXE_PATH is undefined";
    return false;
#else
    outPath = OGMR_VERIFY_EXE_PATH;
    if (!std::filesystem::exists(outPath)) {
        if (isEnvFlagOne("OGMR_REQUIRE_ORACLE")) ADD_FAILURE() << "OGMR_REQUIRE_ORACLE=1 but oracle missing at " << outPath;
        return false;
    }
    return true;
#endif
}

// Native v1.0.0 Control-Volume runner (1:1 mirror of formal/Main.lean DiffOracle).
EvalResult runNativeCase(const FuzzCase& fc, AuditAllocator& mem) {
    EvalResult er;
    OgmrAllocator vt = mem.vtable();
    OgmrContextDesc cd{&vt, fc.maxAct, fc.qEps.toDouble()};
    OgmrContext ctx = nullptr;
    EXPECT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    std::vector<OgmrMeasureId> mIds(fc.nM);
    for (uint32_t m = 0; m < fc.nM; ++m) {
        const std::string nm = "m" + std::to_string(m);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv(nm.c_str()), &mIds[m]), OGMR_STATUS_OK);
    }
    std::vector<OgmrConceptId> cIds(fc.nC);
    bool lexErr = false;
    for (uint32_t c = 0; c < fc.nC; ++c) {
        const std::string nm = "c" + std::to_string(c);
        const auto& fcC = (c < fc.concepts.size()) ? fc.concepts[c] : FuzzConcept{};
        std::vector<OgmrMeasureId> allowed;
        allowed.reserve(fcC.allowedMeasures.size());
        for (uint32_t am : fcC.allowedMeasures) allowed.push_back(mIds[am]);
        std::vector<OgmrParamDesc> pdescs(fcC.nParams, OgmrParamDesc{{nullptr, 0u}, {-kInf, kInf}});
        const OgmrConceptDesc cdesc = makeConceptDesc(nm.c_str(), allowed, pdescs);
        if (ogmrLexiconBuilderAddConcept(lb, &cdesc, &cIds[c]) != OGMR_STATUS_OK) lexErr = true;
    }
    for (const auto& cv : fc.convs) {
        if (ogmrLexiconBuilderAddConversion(lb, mIds[cv.u], mIds[cv.v], cv.rate.toDouble(), cv.loss.toDouble()) != OGMR_STATUS_OK) lexErr = true;
    }
    OgmrLexicon lex = nullptr;
    if (lexErr || ogmrLexiconBuilderBuild(lb, &lex) != OGMR_STATUS_OK) {
        er.kind = "ERR_LEX"; ogmrLexiconBuilderRelease(lb); ogmrContextRelease(ctx); return er;
    }

    OgmrGraphBuilder gb = nullptr;
    EXPECT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
    std::vector<OgmrNodeId> nIds(fc.nodes.size());
    bool graphErr = false;
    for (size_t i = 0; i < fc.nodes.size(); ++i) {
        const auto& nd = fc.nodes[i];
        std::vector<double> params;
        if (nd.c >= 0 && static_cast<size_t>(nd.c) < fc.concepts.size()) {
            params.assign(fc.concepts[static_cast<size_t>(nd.c)].nParams, 0.0);
        }
        OgmrNodeDesc ndesc{
            mIds[nd.m],
            nd.c >= 0 ? cIds[static_cast<size_t>(nd.c)] : OGMR_CONCEPT_ID_NONE,
            nd.theta.toDouble(), nd.leak.toDouble(),
            static_cast<uint32_t>(params.size()),
            params.empty() ? nullptr : params.data()
        };
        if (ogmrGraphBuilderAddNode(gb, &ndesc, &nIds[i]) != OGMR_STATUS_OK) graphErr = true;
    }
    for (const auto& e : fc.edges) {
        const OgmrExitKind ex = (e.exitKind == 0) ? OGMR_EXIT_KIND_FLOW : (e.exitKind == 1) ? OGMR_EXIT_KIND_MATCH
                              : (e.exitKind == 2) ? OGMR_EXIT_KIND_REST : OGMR_EXIT_KIND_NONE;
        OgmrChannelDesc cdesc{nIds[e.u], nIds[e.v], ex, e.weight.toDouble(), e.bw.toDouble()};
        if (ogmrGraphBuilderAddChannel(gb, &cdesc) != OGMR_STATUS_OK) graphErr = true;
    }
    OgmrGraph graph = nullptr;
    if (graphErr || ogmrGraphBuilderBuild(gb, &graph) != OGMR_STATUS_OK ||
        ogmrGraphGetEntryCount(graph) == 0u) {
        er.kind = "ERR_GRAPH";
        ogmrGraphRelease(graph);
        ogmrGraphBuilderRelease(gb); ogmrLexiconRelease(lex); ogmrLexiconBuilderRelease(lb); ogmrContextRelease(ctx);
        return er;
    }

    struct NativeWorld {
        const FuzzCase* fc = nullptr;
        const std::vector<OgmrMeasureId>* mIds = nullptr;
        const std::vector<OgmrConceptId>* cIds = nullptr;
        EvalResult* er = nullptr;
        std::unordered_map<OgmrChannelId, uint32_t> chOrd, stepCounts;
        uint32_t nextOrd = 0;
        bool hasPendingSup = false;
        uint32_t pendingSupM = 0;
        double pendingSupVal = 0.0;
        bool hasPendingCons = false;
        uint32_t pendingConsM = 0;
        double pendingConsVal = 0.0;

        void commitPending() {
            if (hasPendingSup) {
                hasPendingSup = false;
                if (pendingSupM < er->exactSupplied.size() && std::isfinite(pendingSupVal) && pendingSupVal > 0.0) {
                    er->exactSupplied[pendingSupM] = er->exactSupplied[pendingSupM] + TestExactDyadic::fromDouble(pendingSupVal);
                }
            }
            if (hasPendingCons) {
                hasPendingCons = false;
                if (pendingConsM < er->exactConsumed.size() && std::isfinite(pendingConsVal) && pendingConsVal > 0.0) {
                    er->exactConsumed[pendingConsM] = er->exactConsumed[pendingConsM] + TestExactDyadic::fromDouble(pendingConsVal);
                }
            }
        }

        uint32_t getOrAssignOrd(OgmrChannelId cid) {
            const auto it = chOrd.find(cid);
            if (it != chOrd.end()) return it->second;
            const uint32_t ord = nextOrd++;
            chOrd.emplace(cid, ord);
            return ord;
        }

        uint32_t mIdxOf(OgmrMeasureId mid) const {
            for (size_t i = 0; i < mIds->size(); ++i) if ((*mIds)[i] == mid) return static_cast<uint32_t>(i);
            ADD_FAILURE() << "Unknown measure " << mid;
            return static_cast<uint32_t>(mIds->size());
        }
        int32_t cIdxOf(OgmrConceptId cid) const {
            if (cid == OGMR_CONCEPT_ID_NONE) return -1;
            for (size_t i = 0; i < cIds->size(); ++i) if ((*cIds)[i] == cid) return static_cast<int32_t>(i);
            ADD_FAILURE() << "Unknown concept " << cid;
            return -2;
        }
        const FuzzOutRule* findRule(OgmrConceptId cid) const {
            const int32_t idx = cIdxOf(cid);
            for (const auto& r : fc->outRules) if (r.conceptIdx == idx) return &r;
            for (const auto& r : fc->outRules) if (r.conceptIdx < 0) return &r;
            return nullptr;
        }
    } world{&fc, &mIds, &cIds, &er, {}, {}, 0u};
    er.exactSupplied.resize(fc.nM); er.exactConsumed.resize(fc.nM); er.exactTerminal.resize(fc.nM);

    AdapterCallbacks cbs{};
    cbs.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext oc) {
        auto& w = *static_cast<NativeWorld*>(ud);
        w.commitPending();
        EXPECT_NE(oc, nullptr);
        ++w.er->opens;
        const uint32_t ord = w.getOrAssignOrd(info->channelId);
        w.er->events.push_back(TraceEv{
            TraceKind::OI, ord, 0, 0, w.mIdxOf(info->measureId), -1, 0u,
            0.0, info->topologyBandwidth, decodeLocU32(info->inLocus), 0u, {}});
        const auto& r = w.fc->inRule;
        if (!r.bw.isInf) {
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, r.bw.toDouble()), OGMR_STATUS_OK);
        }
        if (r.openLoc >= 0) {
            const uint32_t loc = static_cast<uint32_t>(r.openLoc);
            EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(oc, OgmrBytesView{&loc, sizeof(loc)}), OGMR_STATUS_OK);
        }
        if (r.closeOnOpen) {
            EXPECT_EQ(ogmrChannelOpenContextClose(oc), OGMR_STATUS_OK);
        }
    };
    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
        auto& w = *static_cast<NativeWorld*>(ud);
        w.commitPending();
        EXPECT_NE(ic, nullptr);
        ++w.er->steps;
        const uint32_t ord = w.getOrAssignOrd(info->channelId);
        const uint32_t mIdx = w.mIdxOf(info->measureId);
        const uint32_t sn = ++w.stepCounts[info->channelId];
        w.er->dtSum += info->dTau;
        w.er->events.push_back(TraceEv{
            TraceKind::SI, ord, 0, 0, mIdx, -1, 0u,
            info->dTau, info->budget, decodeLocU32(info->inLocus), decodeLocU32(info->outLocus), {}});
        const auto& r = w.fc->inRule;
        double sup = 0.0;
        if (r.supplyMode == 1u) {
            sup = r.supply.toDouble() * info->dTau;
        } else if (r.supplyMode == 2u) {
            sup = std::isinf(info->budget) ? (r.supply.toDouble() * info->dTau)
                                           : (info->budget * r.supply.toDouble());
        } else {
            sup = r.supply.toDouble();
        }
        EXPECT_EQ(ogmrInChannelContextSupply(ic, sup), OGMR_STATUS_OK);
        if (r.stepLoc >= 0) {
            const uint32_t loc = static_cast<uint32_t>(r.stepLoc);
            EXPECT_EQ(ogmrInChannelContextSetOutLocus(ic, OgmrBytesView{&loc, sizeof(loc)}), OGMR_STATUS_OK);
        }
        if (r.closeOnStep > 0u && sn >= r.closeOnStep) {
            EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
        }
        if (mIdx < w.er->exactSupplied.size()) {
            w.hasPendingSup = true;
            w.pendingSupM = mIdx;
            w.pendingSupVal = (std::isfinite(sup) && sup > 0.0) ? std::min(sup, info->budget) : 0.0;
        }
    };
    cbs.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
        auto& w = *static_cast<NativeWorld*>(ud);
        w.commitPending();
        ++w.er->closes;
        const uint32_t ord = w.getOrAssignOrd(info->channelId);
        const uint32_t rNum = (info->reason == OGMR_CLOSE_REASON_DEPLETED) ? 0u
                            : (info->reason == OGMR_CLOSE_REASON_BY_WORLD ? 1u : 2u);
        w.er->events.push_back(TraceEv{
            TraceKind::CI, ord, 0, 0, w.mIdxOf(info->measureId), -1, rNum,
            0.0, 0.0, decodeLocU32(info->inLocus), decodeLocU32(info->outLocus), {}});
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext oc) {
        auto& w = *static_cast<NativeWorld*>(ud);
        w.commitPending();
        EXPECT_NE(oc, nullptr);
        EXPECT_NE(info->conceptId, OGMR_CONCEPT_ID_NONE);
        ++w.er->opens;
        const uint32_t ord = w.getOrAssignOrd(info->channelId);
        const char fk = (info->flowKind == OGMR_FLOW_KIND_PULSE) ? 'P' : 'C';
        w.er->events.push_back(TraceEv{
            TraceKind::OO, ord, fk, 0, w.mIdxOf(info->measureId), w.cIdxOf(info->conceptId), 0u,
            0.0, info->topologyBandwidth, decodeLocU32(info->inLocus), 0u, {}});
        if (const auto* r = w.findRule(info->conceptId)) {
            if (!r->bw.isInf) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, r->bw.toDouble()), OGMR_STATUS_OK);
            }
            if (r->openLoc >= 0) {
                const uint32_t loc = static_cast<uint32_t>(r->openLoc);
                EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(oc, OgmrBytesView{&loc, sizeof(loc)}), OGMR_STATUS_OK);
            }
            if (r->closeOnOpen) {
                EXPECT_EQ(ogmrChannelOpenContextClose(oc), OGMR_STATUS_OK);
            }
        }
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext oc) {
        auto& w = *static_cast<NativeWorld*>(ud);
        w.commitPending();
        ++w.er->steps;
        const uint32_t ord = w.getOrAssignOrd(info->channelId);
        const uint32_t mIdx = w.mIdxOf(info->measureId);
        const uint32_t sn = ++w.stepCounts[info->channelId];
        const bool isConcept = (info->conceptId != OGMR_CONCEPT_ID_NONE);
        const char dir = isConcept ? 'O' : 'U';
        w.er->outBudgetSum += info->budget;
        w.er->events.push_back(TraceEv{
            TraceKind::SP, ord, 0, dir, mIdx, w.cIdxOf(info->conceptId), 0u,
            0.0, info->budget, decodeLocU32(info->inLocus), decodeLocU32(info->outLocus), {}});
        if (!isConcept) {
            EXPECT_EQ(oc, nullptr);
            if (mIdx < w.er->exactTerminal.size()) {
                w.er->exactTerminal[mIdx] = w.er->exactTerminal[mIdx] + TestExactDyadic::fromDouble(info->budget);
            }
            return;
        }
        EXPECT_NE(oc, nullptr);
        double cons = 0.0;
        if (const auto* r = w.findRule(info->conceptId)) {
            cons = (r->consMode == 1u) ? (info->budget * r->cons.toDouble()) : r->cons.toDouble();
            EXPECT_EQ(ogmrOutChannelContextConsume(oc, cons), OGMR_STATUS_OK);
            if (r->stepLoc >= 0) {
                const uint32_t loc = static_cast<uint32_t>(r->stepLoc);
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(oc, OgmrBytesView{&loc, sizeof(loc)}), OGMR_STATUS_OK);
            }
            for (uint32_t k = 0; k < r->matchCount; ++k) {
                const uint32_t locVal = sn * 100u + k + 1u;
                EXPECT_EQ(ogmrOutChannelContextAddMatch(oc, OgmrBytesView{&locVal, sizeof(locVal)}, r->matchGain.toDouble()), OGMR_STATUS_OK);
            }
        }
        if (mIdx < w.er->exactConsumed.size()) {
            w.hasPendingCons = true;
            w.pendingConsM = mIdx;
            w.pendingConsVal = (std::isfinite(cons) && cons > 0.0) ? std::min(cons, info->budget) : 0.0;
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
        auto& w = *static_cast<NativeWorld*>(ud);
        w.commitPending();
        ++w.er->steps;
        const uint32_t ord = w.getOrAssignOrd(info->channelId);
        const uint32_t mIdx = w.mIdxOf(info->measureId);
        const uint32_t sn = ++w.stepCounts[info->channelId];
        const bool isConcept = (info->conceptId != OGMR_CONCEPT_ID_NONE);
        const char dir = isConcept ? 'O' : 'U';
        w.er->outBudgetSum += info->budget;
        w.er->dtSum += info->dTau;
        w.er->events.push_back(TraceEv{
            TraceKind::SS, ord, 0, dir, mIdx, w.cIdxOf(info->conceptId), 0u,
            info->dTau, info->budget, decodeLocU32(info->inLocus), decodeLocU32(info->outLocus), {}});
        if (!isConcept) {
            EXPECT_EQ(oc, nullptr);
            if (mIdx < w.er->exactTerminal.size()) {
                w.er->exactTerminal[mIdx] = w.er->exactTerminal[mIdx] + TestExactDyadic::fromDouble(info->budget);
            }
            return;
        }
        EXPECT_NE(oc, nullptr);
        double cons = 0.0;
        if (const auto* r = w.findRule(info->conceptId)) {
            cons = (r->consMode == 1u) ? (info->budget * r->cons.toDouble()) : r->cons.toDouble();
            EXPECT_EQ(ogmrOutChannelContextConsume(oc, cons), OGMR_STATUS_OK);
            if (r->stepLoc >= 0) {
                const uint32_t loc = static_cast<uint32_t>(r->stepLoc);
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(oc, OgmrBytesView{&loc, sizeof(loc)}), OGMR_STATUS_OK);
            }
            if (r->closeOnStep > 0u && sn >= r->closeOnStep) {
                EXPECT_EQ(ogmrOutChannelContextClose(oc), OGMR_STATUS_OK);
            }
            for (uint32_t k = 0; k < r->matchCount; ++k) {
                const uint32_t locVal = sn * 100u + k + 1u;
                EXPECT_EQ(ogmrOutChannelContextAddMatch(oc, OgmrBytesView{&locVal, sizeof(locVal)}, r->matchGain.toDouble()), OGMR_STATUS_OK);
            }
        }
        if (mIdx < w.er->exactConsumed.size()) {
            w.hasPendingCons = true;
            w.pendingConsM = mIdx;
            w.pendingConsVal = (std::isfinite(cons) && cons > 0.0) ? std::min(cons, info->budget) : 0.0;
        }
    };
    cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
        auto& w = *static_cast<NativeWorld*>(ud);
        w.commitPending();
        EXPECT_NE(info->conceptId, OGMR_CONCEPT_ID_NONE);
        ++w.er->closes;
        const uint32_t ord = w.getOrAssignOrd(info->channelId);
        const uint32_t rNum = (info->reason == OGMR_CLOSE_REASON_DEPLETED) ? 0u
                            : (info->reason == OGMR_CLOSE_REASON_BY_WORLD ? 1u : 2u);
        w.er->events.push_back(TraceEv{
            TraceKind::CO, ord, 0, 0, w.mIdxOf(info->measureId), w.cIdxOf(info->conceptId), rNum,
            0.0, 0.0, decodeLocU32(info->inLocus), decodeLocU32(info->outLocus), {}});
    };
    cbs.mergeLoci = nullptr; // Built-in maxWeightLocus matches Lean DiffOracle `maxWeightLocus 0 ps`
    cbs.diagnostic = [](void* ud, const OgmrDiagnostic* diag) {
        auto& w = *static_cast<NativeWorld*>(ud);
        if (diag->code == OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED && w.hasPendingSup) {
            w.pendingSupVal = diag->clamped;
        } else if (diag->code == OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED && w.hasPendingCons) {
            w.pendingConsVal = diag->clamped;
        }
        ++w.er->diags;
        const uint32_t code = static_cast<uint32_t>(diag->code);
        w.er->events.push_back(TraceEv{TraceKind::D, 0u, 0, 0, 0u, -1, code, 0.0, 0.0, 0u, 0u, {}});
        if (code >= 1u && code <= 5u) ++w.er->d[code - 1u];
    };
    cbs.cancelResidual = [](void* ud, const OgmrCancelResidualInfo* info) {
        auto& w = *static_cast<NativeWorld*>(ud);
        w.commitPending();
        const uint32_t mIdx = w.mIdxOf(info->measureId);
        EXPECT_GT(info->amount, 0.0);
        if (info->locus.size > 0u) {
            EXPECT_EQ(reinterpret_cast<uintptr_t>(info->locus.data) % 16u, 0u);
        }
        w.er->events.push_back(TraceEv{TraceKind::CR, 0u, 0, 0, mIdx, -1, 0u, 0.0, info->amount, 0u, 0u, {}});
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    const uint32_t initLoc = 0u;
    OgmrExecutionDesc edesc{OgmrBytesView{&initLoc, sizeof(initLoc)}, 0u,
                            fc.exactSubstep ? OGMR_STEP_MODE_EXACT_SUBSTEP : OGMR_STEP_MODE_FIXED};
    OgmrExecution exec = nullptr;
    EXPECT_EQ(ogmrExecutionCreate(graph, adp, &edesc, &exec), OGMR_STATUS_OK);

    er.actionEvBounds.push_back(0ull);
    for (const auto& act : fc.actions) {
        if (act.kind == FuzzAction::Kind::Step && ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE) {
            EXPECT_EQ(ogmrExecutionStep(exec, act.dt.toDouble(), &world), OGMR_STATUS_OK);
            EXPECT_TRUE(exec->isLedgerBalanced(1e-9)) << "case=" << fc.id;
        } else if (act.kind == FuzzAction::Kind::Cancel && ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE) {
            EXPECT_EQ(ogmrExecutionCancel(exec, &world), OGMR_STATUS_OK);
            EXPECT_TRUE(exec->isLedgerBalanced(1e-9)) << "case=" << fc.id;
            for (uint32_t m = 0; m < fc.nM; ++m) {
                EXPECT_DOUBLE_EQ(exec->physicalHeld(m), 0.0) << "case=" << fc.id << " m=" << m;
            }
        }
        er.actionEvBounds.push_back(static_cast<uint64_t>(er.events.size()));
    }
    world.commitPending();

    er.kind = "OK";
    const OgmrExecutionState st = ogmrExecutionGetState(exec);
    er.status = (st == OGMR_EXECUTION_STATE_FINISHED) ? 0u : (st == OGMR_EXECUTION_STATE_ACTIVE ? 1u : 2u);
    er.sawNearThresholdUlp = exec->sawNearThresholdUlp;
    er.sawPadeThreshold = exec->sawPadeThreshold;
    er.measures.resize(fc.nM);
    for (uint32_t m = 0; m < fc.nM; ++m) {
        const auto& L = exec->ledger[m];
        er.measures[m] = {L.inflow.toDoubleNearest(), L.convIn.toDoubleNearest(), L.convOut.toDoubleNearest(),
                          L.absorbed.toDoubleNearest(), L.unhandled.toDoubleNearest(),
                          exec->physicalHeld(m), L.cancelled.toDoubleNearest()};
    }
    ogmrExecutionRelease(exec); ogmrGraphRelease(graph); ogmrGraphBuilderRelease(gb);
    ogmrLexiconRelease(lex); ogmrLexiconBuilderRelease(lb); ogmrContextRelease(ctx);
    return er;
}

FuzzCase generateRandomCase(uint32_t seed) {
    std::mt19937 rng(seed * 2654435761u + 17u);
    auto pick = [&](int lo, int hi) { return std::uniform_int_distribution<int>(lo, hi)(rng); };
    auto pickRat = [&](const std::vector<RatLit>& o) { return o[static_cast<size_t>(pick(0, static_cast<int>(o.size()) - 1))]; };
    auto pickBw  = [&](const std::vector<BwLit>& o)  { return o[static_cast<size_t>(pick(0, static_cast<int>(o.size()) - 1))]; };

    FuzzCase fc;
    fc.id = "c" + std::to_string(seed);
    // 10%: invalid arbitrage lexicons (ERR_LEX)
    if (seed % 10u == 0u) {
        fc.nM = 2; fc.nC = 1; fc.concepts = {{{}, 0u}};
        fc.convs = {{0, 1, {3, 2}, {0, 1}}, {1, 0, {1, 1}, {0, 1}}};
        fc.nodes = {{0, -1, {0, 1}, {0, 1}}};
        return fc;
    }
    // 10%: invalid graphs (weight sum > 1, lossless cycle, or allowedMeasures violation -> ERR_GRAPH)
    if (seed % 10u == 1u) {
        const uint32_t variant = (seed / 10u) % 3u;
        if (variant == 2u) {
            fc.nM = 2; fc.nC = 1; fc.concepts = {{{0u}, 0u}};
            fc.nodes = {{0, -1, {0, 1}, {0, 1}}, {1, 0, {0, 1}, {0, 1}}}; // measure 1 violates allowed [0]
            fc.edges = {{0, 1, -1, {1, 1}, BwLit::inf()}};
            return fc;
        }
        fc.nM = 1; fc.nC = 1; fc.concepts = {{{}, 0u}};
        fc.nodes = {{0, -1, {0, 1}, {0, 1}}, {0, -1, {0, 1}, {0, 1}}};
        fc.edges = (variant == 0u)
            ? std::vector<FuzzEdge>{{0, 1, -1, {3, 4}, BwLit::inf()}, {0, 1, -1, {1, 2}, BwLit::inf()}}
            : std::vector<FuzzEdge>{{0, 1, -1, {1, 1}, BwLit::inf()}, {1, 1, -1, {1, 1}, BwLit::inf()}};
        return fc;
    }

    fc.nM = static_cast<uint32_t>(pick(1, 3));
    fc.nC = static_cast<uint32_t>(pick(1, 2));
    fc.concepts.resize(fc.nC);
    for (uint32_t c = 0; c < fc.nC; ++c) {
        const int wlMode = pick(0, 2); // 0=wildcard, 1=single bound, 2=multi whitelist (if nM >= 2)
        if (wlMode == 1) {
            fc.concepts[c].allowedMeasures = {static_cast<uint32_t>(pick(0, static_cast<int>(fc.nM) - 1))};
        } else if (wlMode == 2 && fc.nM >= 2u) {
            fc.concepts[c].allowedMeasures = {0u, fc.nM - 1u};
        }
    }

    const std::vector<RatLit> rates = {{1, 2}, {3, 4}, {1, 1}, {2, 1}}, losses = {{0, 1}, {1, 10}, {1, 4}};
    for (uint32_t u = 0; u < fc.nM; ++u) {
        for (uint32_t v = u + 1u; v < fc.nM; ++v) {
            fc.convs.push_back({u, v, pickRat(rates), pickRat(losses)});
            if (pick(0, 1) == 1) fc.convs.push_back({v, u, {1, 4}, {1, 10}});
        }
    }

    const uint32_t nV = static_cast<uint32_t>(pick(2, 5));
    fc.nodes.push_back({0, -1, {0, 1}, {0, 1}});
    const std::vector<RatLit> leaks = {{0, 1}, {0, 1}, {1, 4}, {1, 2}};
    for (uint32_t v = 1; v < nV; ++v) {
        const int kind = pick(0, 3);
        if (kind == 0) {
            const uint32_t m = static_cast<uint32_t>(pick(0, static_cast<int>(fc.nM) - 1));
            fc.nodes.push_back({m, -1, {0, 1}, {0, 1}});
        } else if (kind == 1) {
            const uint32_t m = static_cast<uint32_t>(pick(0, static_cast<int>(fc.nM) - 1));
            const RatLit th = pickRat({{4, 1}, {8, 1}, {12, 1}}), lk = (seed % 3u == 0u) ? pickRat(leaks) : RatLit{0, 1};
            if (lk.num > 0) fc.hasPositiveLeak = true;
            fc.nodes.push_back({m, -1, th, lk});
        } else {
            const uint32_t ci = static_cast<uint32_t>(pick(0, static_cast<int>(fc.nC) - 1));
            const auto& allowed = fc.concepts[ci].allowedMeasures;
            const uint32_t m = allowed.empty()
                ? static_cast<uint32_t>(pick(0, static_cast<int>(fc.nM) - 1))
                : allowed[static_cast<size_t>(pick(0, static_cast<int>(allowed.size()) - 1))];
            fc.nodes.push_back({m, static_cast<int32_t>(ci), (kind == 3) ? RatLit{5, 1} : RatLit{0, 1}, {0, 1}});
        }
    }

    const std::vector<BwLit> bws = {BwLit::inf(), BwLit::zeroInf(), BwLit::finite(4), BwLit::finite(10)};
    for (uint32_t u = 0; u + 1u < nV; ++u) {
        const bool isConcept = fc.nodes[u].c >= 0;
        const int fan = pick(1, std::min<int>(2, static_cast<int>(nV - 1u - u)));
        const RatLit w = (fan == 1) ? pickRat({{1, 1}, {4, 5}, {1, 2}}) : RatLit{1, 2};
        for (int k = 0; k < fan; ++k) {
            const uint32_t dst = u + 1u + static_cast<uint32_t>(k), mu = fc.nodes[u].m, mv = fc.nodes[dst].m;
            if (mu > mv && std::none_of(fc.convs.begin(), fc.convs.end(), [&](const FuzzConv& cv) { return cv.u == mu && cv.v == mv; })) continue;
            const int32_t ex = isConcept ? pick(0, 2) : -1;
            const BwLit bw = pickBw(bws);
            if ((bw.isInf || bw.val.num == 0) && fan == 1 && pick(0, 5) == 0 && w.num == 1 && w.den == 1) {
                fc.edges.push_back({u, dst, ex, {1, 2}, BwLit::inf()});
                fc.edges.push_back({u, dst, ex, {1, 2}, BwLit::zeroInf()});
            } else {
                fc.edges.push_back({u, dst, ex, w, bw});
            }
        }
    }
    if (nV >= 3u && pick(0, 3) == 0 && fc.nodes[1].c < 0 && fc.nodes[2].c < 0 && fc.nodes[2].m == fc.nodes[1].m) {
        fc.edges.push_back({2, 1, -1, {1, 4}, pickBw(bws)});
    }

    fc.exactSubstep = (pick(0, 1) == 1);
    fc.maxAct = (pick(0, 7) == 0) ? 4u : 256u;
    fc.qEps = {1, 1000000};
    fc.inRule.supplyMode = static_cast<uint32_t>(pick(0, 2));
    if (fc.inRule.supplyMode == 2u) {
        fc.inRule.supply = pickRat({{0, 1}, {1, 2}, {1, 1}, {3, 2}});
    } else {
        fc.inRule.supply = (pick(0, 15) == 0) ? RatLit{-4, 1} : pickRat({{8, 1}, {12, 1}, {20, 1}});
    }
    fc.inRule.bw = pickBw({BwLit::inf(), BwLit::inf(), BwLit::inf(), BwLit::finite(6), BwLit::finite(12), BwLit::zeroInf(), BwLit::finite(-2)});
    fc.inRule.closeOnOpen = (pick(0, 19) == 0);
    fc.inRule.closeOnStep = static_cast<uint32_t>(pick(0, 3));
    fc.inRule.openLoc = (pick(0, 2) == 0) ? pick(1, 5) : -1;
    fc.inRule.stepLoc = (pick(0, 2) == 0) ? pick(6, 12) : -1;

    for (uint32_t c = 0; c < fc.nC; ++c) {
        FuzzOutRule r;
        r.conceptIdx = static_cast<int32_t>(c);
        r.bw = pickBw({BwLit::inf(), BwLit::inf(), BwLit::finite(4), BwLit::finite(10), BwLit::zeroInf(), BwLit::finite(-2)});
        r.closeOnOpen = (pick(0, 11) == 0);
        r.consMode = static_cast<uint32_t>(pick(0, 1));
        r.cons = (r.consMode == 1u) ? pickRat({{0, 1}, {1, 2}, {1, 1}, {3, 2}}) : pickRat({{-1, 1}, {0, 1}, {3, 1}, {10, 1}});
        r.closeOnStep = static_cast<uint32_t>(pick(0, 3));
        r.matchCount = static_cast<uint32_t>(pick(0, 2));
        r.matchGain = r.matchCount > 0u ? pickRat({{1, 4}, {1, 2}, {3, 4}}) : RatLit{0, 1};
        r.openLoc = (pick(0, 2) == 0) ? (20 + static_cast<int32_t>(c) * 10 + pick(0, 4)) : -1;
        r.stepLoc = (pick(0, 2) == 0) ? (40 + static_cast<int32_t>(c) * 10 + pick(0, 4)) : -1;
        fc.outRules.push_back(r);
    }

    const int nSteps = pick(2, 5);
    for (int s = 0; s < nSteps; ++s) {
        fc.actions.push_back({FuzzAction::Kind::Step, pickRat({{0, 1}, {1, 2}, {1, 1}, {2, 1}})});
        if (s + 1 == nSteps && pick(0, 6) == 0) fc.actions.push_back({FuzzAction::Kind::Cancel, {0, 1}});
    }
    return fc;
}

} // namespace

// 1. Differential Oracle: 300 Randomized v1.0.0 Cases vs Lean Reference Evaluator
TEST(DifferentialOracle, LeanVsNativeRandomized300) {
    std::string exePath;
    if (!requireOracleOrSkip(exePath)) {
        if (!::testing::Test::HasFailure()) GTEST_SKIP() << "ogmr_verify not available";
        return;
    }

    constexpr uint32_t kNumCases = 300;
    std::vector<FuzzCase> cases;
    cases.reserve(kNumCases);
    std::ostringstream batch;
    for (uint32_t i = 0; i < kNumCases; ++i) {
        cases.push_back(generateRandomCase(i));
        batch << serializeCase(cases.back());
    }

    std::string leanOut;
    ASSERT_TRUE(runLeanBatchOracle(exePath, batch.str(), leanOut)) << "Lean oracle failed: " << exePath;
    const auto leanMap = parseLeanResults(leanOut);
    ASSERT_EQ(leanMap.size(), kNumCases);

    uint32_t okCount = 0, errLexCount = 0, errGraphCount = 0;
    uint32_t exactCallbackMatches = 0, witnessedUlpThresholdDivs = 0;
    uint32_t padeMatchedCount = 0, witnessedPadeThresholdDivs = 0;

    for (const auto& fc : cases) {
        const auto it = leanMap.find(fc.id);
        ASSERT_NE(it, leanMap.end()) << fc.id;
        const EvalResult& L = it->second;
        ASSERT_NE(L.kind, "ERR_PARSE") << fc.id << " err=" << L.parseError;

        AuditAllocator mem;
        const EvalResult N = runNativeCase(fc, mem);
        EXPECT_EQ(mem.live, 0u) << fc.id;
        EXPECT_EQ(mem.violations, 0u) << fc.id;
        ASSERT_EQ(N.kind, L.kind) << fc.id;
        if (L.kind == "ERR_LEX") { ++errLexCount; continue; }
        if (L.kind == "ERR_GRAPH") { ++errGraphCount; continue; }
        ++okCount;
        ASSERT_EQ(N.measures.size(), L.measures.size()) << fc.id;

        std::vector<bool> hasIncomingConv(fc.nM, false);
        for (const auto& cv : fc.convs) if (cv.v < fc.nM) hasIncomingConv[cv.v] = true;
        for (uint32_t m = 0; m < fc.nM; ++m) {
            if (!hasIncomingConv[m]) {
                EXPECT_LE(N.exactConsumed[m] + N.exactTerminal[m], N.exactSupplied[m]) << fc.id << " m" << m;
            }
        }

        const bool structMatch = tracesMatchStructurally(N, L);
        const bool hasLifNode = std::any_of(fc.nodes.begin(), fc.nodes.end(), [](const FuzzNode& nd) {
            return nd.c < 0 && nd.theta.num > 0;
        });
        const bool hasPosLeakLif = std::any_of(fc.nodes.begin(), fc.nodes.end(), [](const FuzzNode& nd) {
            return nd.c < 0 && nd.theta.num > 0 && nd.leak.num > 0;
        });
        double maxScale = 1.0;
        for (const auto& lm : L.measures) maxScale = std::max(maxScale, lm.inflow + lm.convIn);
        const double dustThresh = 1e-12 * maxScale;
        const bool hasSubUlpOutDust = std::any_of(L.events.begin(), L.events.end(), [&](const TraceEv& ev) {
            return (ev.kind == TraceKind::SP || ev.kind == TraceKind::SS) &&
                   ev.val > 0.0 && ev.val < dustThresh;
        }) || std::any_of(N.events.begin(), N.events.end(), [&](const TraceEv& ev) {
            return (ev.kind == TraceKind::SP || ev.kind == TraceKind::SS) &&
                   ev.val > 0.0 && ev.val < dustThresh;
        });

        // Stage-1 IN channels are strictly upstream of every LIF and rounding floor; always verify 1:1.
        expectInChannelTraceExact(N, L, 1e-6, fc.id);

        if (!fc.hasPositiveLeak) {
            if (structMatch) {
                EXPECT_EQ(N.status, L.status) << fc.id;
                EXPECT_EQ(N.opens,  L.opens)  << fc.id;
                EXPECT_EQ(N.steps,  L.steps)  << fc.id;
                EXPECT_EQ(N.closes, L.closes) << fc.id;
                EXPECT_EQ(N.diags,  L.diags)  << fc.id;
                for (int d = 0; d < 5; ++d) EXPECT_EQ(N.d[d], L.d[d]) << fc.id << " d" << d;
                EXPECT_NEAR(N.outBudgetSum, L.outBudgetSum, 1e-6 * std::max(1.0, L.outBudgetSum)) << fc.id;
                EXPECT_NEAR(N.dtSum,        L.dtSum,        1e-6 * std::max(1.0, L.dtSum))        << fc.id;
                expectTracesNear(N, L, 1e-6, fc.id);
                ++exactCallbackMatches;
                for (uint32_t m = 0; m < fc.nM; ++m) {
                    const auto &lm = L.measures[m], &nm = N.measures[m];
                    expectMeasureRowNear(nm, lm, 1e-6 * std::max(1.0, std::max(lm.inflow + lm.convIn, nm.inflow + nm.convIn)), fc.id);
                }
            } else if (hasSubUlpOutDust && !(hasLifNode && N.sawNearThresholdUlp)) {
                // Narrow sub-ULP dust exemption: strip ONLY dust steps (< 1e-12 * maxScale) and
                // dust-only channels; EVERY non-dust channel, locus, diagnostic, and lifecycle MUST match!
                ++witnessedUlpThresholdDivs;
                EXPECT_EQ(N.status, L.status) << fc.id;
                EXPECT_NEAR(N.outBudgetSum, L.outBudgetSum, 1e-6 * std::max(1.0, L.outBudgetSum)) << fc.id;
                EXPECT_NEAR(N.dtSum,        L.dtSum,        1e-6 * std::max(1.0, L.dtSum))        << fc.id;
                const EvalResult filtN = stripSubUlpOutDustEvents(N, dustThresh);
                const EvalResult filtL = stripSubUlpOutDustEvents(L, dustThresh);
                EXPECT_TRUE(tracesMatchStructurally(filtN, filtL))
                    << fc.id << " non-dust structural mismatch\nN=" << formatTrace(filtN.events)
                    << "\nL=" << formatTrace(filtL.events);
                expectTracesNear(filtN, filtL, 1e-6, fc.id + " [non-dust]");
                for (uint32_t m = 0; m < fc.nM; ++m) {
                    const auto &lm = L.measures[m], &nm = N.measures[m];
                    const double tol = 1e-6 * std::max(1.0, std::max(lm.inflow + lm.convIn, nm.inflow + nm.convIn));
                    expectMeasureRowNear(nm, lm, tol, fc.id);
                }
            } else if (hasLifNode && N.sawNearThresholdUlp) {
                // Narrow near-threshold LIF exemption: only valid when graph has a threshold > 0 LIF;
                // IN channels and LIF-independent concepts must still match 1:1.
                ++witnessedUlpThresholdDivs;
                EXPECT_EQ(N.status, L.status) << fc.id;
                if (N.d[4] == 0u && L.d[4] == 0u) {
                    expectLifIndependentConceptsExact(fc, N, L, 1e-6, fc.id);
                }
                for (uint32_t m = 0; m < fc.nM; ++m) {
                    const auto &lm = L.measures[m], &nm = N.measures[m];
                    const double tol = 1e-6 * std::max(1.0, std::max(lm.inflow + lm.convIn, nm.inflow + nm.convIn));
                    expectMeasureRowNear(nm, lm, tol, fc.id);
                }
            } else {
                // Unwitnessed structural divergence on zero-leak case: fail with full trace diff.
                EXPECT_EQ(N.status, L.status) << fc.id;
                EXPECT_EQ(N.opens,  L.opens)  << fc.id;
                EXPECT_EQ(N.steps,  L.steps)  << fc.id;
                EXPECT_EQ(N.closes, L.closes) << fc.id;
                EXPECT_EQ(N.diags,  L.diags)  << fc.id;
                for (int d = 0; d < 5; ++d) EXPECT_EQ(N.d[d], L.d[d]) << fc.id << " d" << d;
                expectTracesNear(N, L, 1e-6, fc.id);
            }
        } else {
            for (uint32_t m = 0; m < fc.nM; ++m) {
                const auto &lm = L.measures[m], &nm = N.measures[m];
                const double tol = 1e-6 * std::max(1.0, std::max(lm.inflow + lm.convIn, nm.inflow + nm.convIn));
                EXPECT_NEAR(nm.inflow, lm.inflow, tol) << fc.id;
                EXPECT_NEAR(nm.inflow + nm.convIn, nm.absorbed + nm.unhandled + nm.held + nm.cancelled + nm.convOut, tol) << fc.id;
                if (N.status == 2u) EXPECT_DOUBLE_EQ(nm.held, 0.0) << fc.id;
                if (L.status == 2u) EXPECT_DOUBLE_EQ(lm.held, 0.0) << fc.id;
            }
            if (N.d[4] == 0u && L.d[4] == 0u) {
                expectLifIndependentConceptsExact(fc, N, L, 1e-6, fc.id);
            }
            if (structMatch) {
                ++padeMatchedCount;
                EXPECT_EQ(N.status, L.status) << fc.id;
                for (int d = 0; d < 5; ++d) EXPECT_EQ(N.d[d], L.d[d]) << fc.id << " d" << d;
                for (uint32_t m = 0; m < fc.nM; ++m) {
                    const auto &lm = L.measures[m], &nm = N.measures[m];
                    expectMeasureRowNear(nm, lm, 0.05 * std::max(1.0, std::max(lm.inflow + lm.convIn, nm.inflow + nm.convIn)), fc.id);
                }
            } else {
                EXPECT_TRUE(hasPosLeakLif && N.sawPadeThreshold)
                    << "Unwitnessed positive-leak divergence on " << fc.id
                    << "\nN=" << formatTrace(N.events) << "\nL=" << formatTrace(L.events);
                ++witnessedPadeThresholdDivs;
            }
        }
    }

    EXPECT_GT(okCount, 200u); EXPECT_GT(errLexCount, 15u); EXPECT_GT(errGraphCount, 15u);
    EXPECT_GT(exactCallbackMatches, 150u); EXPECT_LE(witnessedUlpThresholdDivs, 1u);
    EXPECT_GE(padeMatchedCount, 15u); EXPECT_LT(witnessedPadeThresholdDivs, 25u);
}

// 2. Differential Oracle: Targeted v1.0.0 Semantic Corner Matrix
TEST(DifferentialOracle, SemanticCornerMatrix) {
    std::string exePath;
    if (!requireOracleOrSkip(exePath)) {
        if (!::testing::Test::HasFailure()) GTEST_SKIP() << "ogmr_verify not available";
        return;
    }

    std::vector<FuzzCase> cases;
    auto push = [&](FuzzCase fc) { cases.push_back(std::move(fc)); };

    // 1. x_in _|_ x_out locus fiber isolation across continuous refill, FLOW/MATCH/REST, and close.
    push({"v100_fiber_isolation", 1, 2, {{{0u}, 0u}, {{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}, {0,1,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}, {1,2,0,{1,4},BwLit::inf()}, {1,2,2,{1,2},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{10, 1}, 1u, BwLit::inf(), false, 3u, 11, 22},
          {{0, BwLit::finite(4), false, {0, 1}, 0u, 3u, 0u, {0, 1}, 77, 88},
           {1, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {1, 1}}}, false});

    // 2. Control-Volume creation cost -> held balance -> close unseal into MATCH + REST.
    push({"v100_creation_hold_unseal", 1, 2, {{{0u}, 0u}, {{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}, {0,1,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}, {1,2,1,{1,1},BwLit::inf()}, {1,2,2,{1,1},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{100, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::finite(20), false, {1, 1}, 1u, 3u, 1u, {1, 4}, 50, 60},
           {1, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {0, 1}}, {FuzzAction::Kind::Step, {1, 1}}}, false});

    // 3. Multi-measure whitelist allowedMeasures: valid (2 measures in whitelist) and invalid (rejected).
    push({"v100_whitelist_ok", 3, 1, {{{0u, 2u}, 0u}}, {{0, 2, {1, 1}, {0, 1}}},
          {{0,-1,{0,1},{0,1}}, {2,0,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{10, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}}, false});

    push({"v100_whitelist_err", 3, 1, {{{0u, 2u}, 0u}}, {{0, 1, {1, 1}, {0, 1}}},
          {{0,-1,{0,1},{0,1}}, {1,0,{0,1},{0,1}}}, // measure 1 NOT in [0, 2] -> ERR_GRAPH
          {{0,1,-1,{1,1},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{10, 1}, 0u, BwLit::inf(), false, 1u, -1, -1}, {}, {{FuzzAction::Kind::Step, {1, 1}}}, false});

    // 4. All 5 v1.0.0 diagnostic codes verified bit-for-bit against Lean oracle!
    push({"v100_diag_bw_consumed_match", 1, 1, {{{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{10, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::finite(-5), false, {3, 2}, 0u, 1u, 2u, {3, 4}, -1, -1}}, // bw=-5 (d0), cons=1.5>0 (d2), gains=1.5>1 on unseal (d3)
          {{FuzzAction::Kind::Step, {1, 1}}}, false});

    push({"v100_diag_supplied_and_actlimit", 1, 1, {{{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,-1,{0,1},{0,1}}, {0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}, {1,2,-1,{1,1},BwLit::inf()}, {2,3,-1,{1,1},BwLit::inf()}},
          false, 1u, {1, 1000000000},
          {{-5, 1}, 0u, BwLit::inf(), false, 0u, -1, -1}, // negative supply -> SUPPLIED_CLAMPED (d1)
          {{0, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}}, false});

    // 4b. Authoring edge bandwidth 0/1 -> +INFINITY lowering + parallel infinite merge.
    push({"v100_edge_zero_lowers_to_inf", 1, 1, {{{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}},
          {{0,1,-1,{1,2},BwLit::zeroInf()}, {0,1,-1,{1,2},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{10, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}}, false});

    // 4c. IN channel dTau=0 with finite B_eff clamps positive supply to budget=0 with SUPPLIED_CLAMPED (d1).
    push({"v100_in_dt0_budget0_clamp", 1, 1, {{{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{5, 1}, 0u, BwLit::finite(10), false, 0u, -1, -1},
          {{0, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {0, 1}}, {FuzzAction::Kind::Step, {1, 1}}}, false});

    // 4d. closeOnOpen on openIn and openOut (preserving PULSE vs CONTINUOUS flowKind onto REST).
    push({"v100_close_on_open_in", 1, 1, {{{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{10, 1}, 0u, BwLit::inf(), true, 0u, 5, -1},
          {{0, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}}, false});

    push({"v100_close_on_open_out_pulse", 1, 2, {{{0u}, 0u}, {{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,-1,{5,1},{0,1}}, {0,0,{0,1},{0,1}}, {0,1,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}, {1,2,-1,{1,1},BwLit::inf()}, {2,3,2,{1,1},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{5, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), true, {1, 1}, 1u, 0u, 0u, {0, 1}, 33, -1},
           {1, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}}, false});

    push({"v100_close_on_open_out_cont", 1, 2, {{{0u}, 0u}, {{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}, {0,1,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}, {1,2,2,{1,1},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{5, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), true, {1, 1}, 1u, 0u, 0u, {0, 1}, 44, -1},
           {1, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}}, false});

    // 4e. Same concept receiving both PULSE (stepPulse) and CONTINUOUS (stepStream) in one tick.
    push({"v100_pulse_vs_stream_same_concept", 1, 1, {{{0u}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,-1,{5,1},{0,1}}, {0,0,{0,1},{0,1}}, {0,0,{0,1},{0,1}}},
          {{0,1,-1,{1,2},BwLit::inf()}, {1,2,-1,{1,1},BwLit::inf()}, {0,3,-1,{1,2},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{10, 1}, 1u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}}, false});

    // 5. Prefix boundary across unequal finite pipes + FLOW exit under EXACT_SUBSTEP.
    push({"prefix_boundary", 1, 2, {{{}, 0u}, {{}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,-1,{2,1},{0,1}}, {0,0,{0,1},{0,1}}, {0,1,{0,1},{0,1}}},
          {{0,1,-1,{1,2},BwLit::finite(4)}, {0,1,-1,{1,2},BwLit::finite(1)},
           {1,2,-1,{1,1},BwLit::inf()}, {2,3,0,{1,2},BwLit::inf()}},
          true, 256, {1, 1000000000},
          {{6, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), false, {1, 2}, 1u, 0u, 0u, {0, 1}, -1, -1},
           {1, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {1, 1}}}, false});

    // 6. REST zero-consumption fractional retry (FIXED & EXACT_SUBSTEP).
    for (int mode = 0; mode < 2; ++mode) {
        push({std::string("rest_") + (mode ? "ex" : "fx"), 1, 2, {{{}, 0u}, {{}, 0u}}, {},
              {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}, {0,-1,{1,1},{0,1}}, {0,1,{0,1},{0,1}}},
              {{0,1,-1,{1,1},BwLit::inf()}, {1,2,2,{1,2},BwLit::inf()},
               {1,3,2,{1,2},BwLit::inf()}, {2,1,-1,{1,1},BwLit::inf()}},
              mode == 1, 256, {1, 1000000000},
              {{4, 1}, 1u, BwLit::inf(), false, 0u, -1, -1},
              {{0, BwLit::inf(), false, {0, 1}, 0u, 0u, 0u, {0, 1}, -1, -1},
               {1, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
              {{FuzzAction::Kind::Step, {1, 1}}}, false});
    }

    // 7. Piecewise pipe discharge & rate-capped Control Volume.
    push({"piecewise_pipe", 1, 1, {{{}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,-1,{3,1},{0,1}}, {0,0,{0,1},{0,1}}},
          {{0,1,-1,{1,2},BwLit::inf()}, {0,2,-1,{1,2},BwLit::finite(2)}, {1,2,-1,{1,1},BwLit::finite(4)}},
          true, 256, {1, 1000000000},
          {{12, 1}, 1u, BwLit::inf(), false, 0u, -1, -1},
          {{0, BwLit::finite(3), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {1, 1}}}, false});

    // 8. MATCH self-loop + fractional FLOW + REST exits.
    push({"match_cycle_flow_rest", 1, 2, {{{}, 0u}, {{}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}, {0,1,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}, {1,1,1,{1,2},BwLit::inf()},
           {1,2,0,{1,4},BwLit::inf()}, {1,2,2,{1,2},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{8, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), false, {0, 1}, 0u, 0u, 1u, {1, 2}, -1, -1},
           {1, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {1, 1}}}, false});

    // 9. Parallel infinite edges + contractive self-loop dust subdivision.
    push({"parallel_inf_cycle_dust", 1, 1, {{{}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}},
          {{0,1,-1,{1,2},BwLit::inf()}, {0,1,-1,{1,2},BwLit::inf()},
           {1,1,-1,{1,4},BwLit::inf()}, {1,1,-1,{1,4},BwLit::inf()}, {1,2,-1,{1,4},BwLit::inf()}},
          false, 256, {1, 64},
          {{8, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}}, false});

    // 10. Single-activation resumption across 5 ticks (maxAct = 1 -> d4 = ACTIVATION_LIMIT_HIT).
    push({"single_activation_resume", 1, 1, {{{}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,-1,{0,1},{0,1}}, {0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}, {1,2,-1,{1,1},BwLit::inf()}, {2,3,-1,{1,1},BwLit::inf()}},
          false, 1u, {1, 1000000000},
          {{8, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {1, 1}},
           {FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {1, 1}}}, false});

    // 11. 16-router chain (18 nodes) deep zero-latency propagation.
    {
        FuzzCase fc{"deep_router_chain", 1, 1, {{{}, 0u}}, {}, {}, {}, false, 256, {1, 1000000000},
                    {{16, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
                    {{0, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
                    {{FuzzAction::Kind::Step, {1, 1}}}, false};
        for (uint32_t i = 0; i < 17u; ++i) fc.nodes.push_back({0,-1,{0,1},{0,1}});
        fc.nodes.push_back({0,0,{0,1},{0,1}});
        for (uint32_t i = 0; i < 17u; ++i) fc.edges.push_back({i, i + 1u, -1, {1,1}, BwLit::inf()});
        push(std::move(fc));
    }

    // 12. Distinct-locus MATCH mirrors paired with REST routing.
    push({"distinct_locus_match_mirrors", 1, 2, {{{}, 0u}, {{}, 0u}}, {},
          {{0,-1,{0,1},{0,1}}, {0,0,{0,1},{0,1}}, {0,1,{0,1},{0,1}}},
          {{0,1,-1,{1,1},BwLit::inf()}, {1,2,1,{1,1},BwLit::inf()}, {1,2,2,{1,2},BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{8, 1}, 0u, BwLit::inf(), false, 1u, -1, -1},
          {{0, BwLit::inf(), false, {1, 4}, 1u, 0u, 2u, {1, 4}, -1, -1},
           {1, BwLit::inf(), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
          {{FuzzAction::Kind::Step, {1, 1}}, {FuzzAction::Kind::Step, {1, 1}}}, false});

    // 13. Conversion route + dt=0 hold + CANCEL.
    push({"zero_dt_hold_and_cancel_conv", 2, 1, {{{1u}, 0u}}, {{0, 1, {3, 2}, {1, 4}}},
          {{0, -1, {0, 1}, {0, 1}}, {1, 0, {0, 1}, {0, 1}}},
          {{0, 1, -1, {1, 1}, BwLit::inf()}},
          false, 256, {1, 1000000000},
          {{8, 1}, 1u, BwLit::inf(), false, 0u, 3, 5},
          {{0, BwLit::finite(4), false, {1, 2}, 1u, 0u, 0u, {0, 1}, 9, 10}},
          {{FuzzAction::Kind::Step, {1, 2}}, {FuzzAction::Kind::Step, {0, 1}},
           {FuzzAction::Kind::Step, {1, 2}}, {FuzzAction::Kind::Cancel, {0, 1}}}, false});

    // 14. Multi-piece 3-window OUT support (1-tick and 2-tick horizons).
    for (int ticks : {1, 2}) {
        FuzzCase fc{"three_win_tick" + std::to_string(ticks), 1, 2, {{{}, 0u}, {{}, 0u}}, {},
                    {{0,-1,{0,1},{0,1}}, {0,-1,{4,1},{0,1}}, {0,0,{0,1},{0,1}},
                     {0,1,{0,1},{0,1}}, {0,1,{0,1},{0,1}}, {0,1,{0,1},{0,1}}},
                    {{0,1,-1,{1,1},BwLit::inf()}, {1,2,-1,{1,1},BwLit::finite(20)},
                     {2,3,0,{1,2},BwLit::inf()}, {2,4,1,{1,1},BwLit::inf()}, {2,5,2,{1,1},BwLit::inf()}},
                    true, 256, {1, 1000000},
                    {{14, 1}, 1u, BwLit::inf(), false, 0u, -1, -1},
                    {{0, BwLit::finite(20), false, {0, 1}, 0u, 0u, 1u, {1, 2}, -1, -1},
                     {1, BwLit::finite(6),  false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}}, {}, false};
        for (int t = 0; t < ticks; ++t) fc.actions.push_back({FuzzAction::Kind::Step, {1, 1}});
        push(std::move(fc));
    }

    std::ostringstream batch;
    for (const auto& c : cases) batch << serializeCase(c);
    std::string leanOut;
    ASSERT_TRUE(runLeanBatchOracle(exePath, batch.str(), leanOut));
    const auto leanMap = parseLeanResults(leanOut);

    for (const auto& c : cases) {
        ASSERT_EQ(leanMap.count(c.id), 1u) << c.id;
        const EvalResult& L = leanMap.at(c.id);
        ASSERT_NE(L.kind, "ERR_PARSE") << c.id << " err=" << L.parseError;
        AuditAllocator mem;
        const EvalResult N = runNativeCase(c, mem);
        EXPECT_EQ(mem.live, 0u) << c.id;
        EXPECT_EQ(mem.violations, 0u) << c.id;
        ASSERT_EQ(N.kind, L.kind) << c.id;
        if (L.kind != "OK") continue;
        EXPECT_EQ(N.status, L.status) << c.id;
        for (int d = 0; d < 5; ++d) EXPECT_EQ(N.d[d], L.d[d]) << c.id << " d" << d;
        expectTracesNear(N, L, 1e-6, c.id);
        ASSERT_EQ(N.measures.size(), L.measures.size()) << c.id;
        for (size_t m = 0; m < L.measures.size(); ++m) {
            expectMeasureRowNear(N.measures[m], L.measures[m],
                                 1e-6 * std::max(1.0, L.measures[m].inflow + L.measures[m].convIn), c.id);
        }
    }

    // Parallel infinite edges merge preserving first-added edge ID without spurious mergeLoci calls.
    {
        ConformanceGraph g(1);
        const auto nIn = g.node(0), nR = g.node(0), nOut = g.sink(0);
        g.edge(nIn, nR, 0.25, kInf); g.edge(nIn, nR, 0.75, kInf); g.edge(nR, nOut, 1.0, 4.0);
        g.observeMerges(); g.amount = 8.0; g.start(OGMR_STEP_MODE_FIXED);
        ASSERT_EQ(g.graph->edges.size(), 2u);
        EXPECT_EQ(g.graph->edges[0].edgeId, 0u); EXPECT_EQ(g.graph->edges[0].weight, 1.0);
        EXPECT_EQ(g.graph->edges[1].edgeId, 1u);
        g.step(1.0); g.step(1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(g.delivered, 8.0); EXPECT_EQ(g.merges.size(), 0u);
    }
}

// 3. Differential Oracle: Scale Homogeneity & Zero-Alloc Commit Probes
TEST(DifferentialOracle, HomogeneityAndZeroAllocCommit) {
    constexpr double kLam = 7.5;
    for (OgmrStepMode mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
        auto runScaled = [&](double s) {
            ConformanceGraph g(2, 256u, 1e-9);
            g.convert(0, 1, 0.5, 0.1);
            const auto nIn = g.node(0), nLif = g.node(0, 6.0 * s, 0.3), nOut = g.sink(1);
            g.edge(nIn, nLif, 0.8, 12.0 * s); g.edge(nLif, nOut, 1.0, 10.0 * s);
            g.inRate = 15.0 * s; g.outBw = 8.0 * s; g.keepInputs = true;
            g.start(mode);
            g.step(1.0);
            g.keepInputs = false; g.inRate = 0.0; g.amount = 0.0;
            g.step(1.0);
            g.stepUntilFinished(32, 1.0);
            return std::tuple{
                g.exec->ledger[0].inflow.toDoubleNearest(), g.exec->ledger[0].unhandled.toDoubleNearest(),
                g.exec->ledger[1].absorbed.toDoubleNearest(), g.exec->ledger[1].unhandled.toDoubleNearest(),
                g.outOpens, g.outSteps, g.spillSteps
            };
        };
        const auto [in1, unh0_1, abs1, unh1_1, oo1, os1, ss1] = runScaled(1.0);
        const auto [inL, unh0_L, absL, unh1_L, ooL, osL, ssL] = runScaled(kLam);
        EXPECT_NEAR(inL,    in1    * kLam, 1e-9 * kLam);
        EXPECT_NEAR(unh0_L, unh0_1 * kLam, 1e-9 * kLam);
        EXPECT_NEAR(absL,   abs1   * kLam, 1e-9 * kLam);
        EXPECT_NEAR(unh1_L, unh1_1 * kLam, 1e-9 * kLam);
        EXPECT_EQ(ooL, oo1); EXPECT_EQ(osL, os1); EXPECT_EQ(ssL, ss1);
    }

    for (uint32_t seed = 0; seed < 30; ++seed) {
        std::mt19937 rng(seed + 1001u);
        const uint32_t nMatches = rng() % 13u;
        ConformanceGraph g(1, 256u, 1e-9);
        const auto cDest = g.addConcept("dest");
        const auto nIn = g.node(0), nAct = g.sink(0);
        g.edge(nIn, nAct, 1.0, kInf);
        g.edge(nAct, g.node(0, 0.0, 0.0, cDest), 0.25, 20.0, OGMR_EXIT_KIND_FLOW);
        g.edge(nAct, g.node(0, 0.0, 0.0, cDest), 0.4,  15.0, OGMR_EXIT_KIND_MATCH);
        g.edge(nAct, g.node(0, 0.0, 0.0, cDest), 0.3,  kInf, OGMR_EXIT_KIND_MATCH);
        g.edge(nAct, g.node(0, 0.0, 0.0, cDest), 0.5,  kInf, OGMR_EXIT_KIND_REST);
        g.amount = 40.0;
        g.outBw = (seed % 2u == 0u) ? kInf : 12.0;
        g.probeCommitOnOut = true;
        for (uint32_t k = 0; k < nMatches; ++k) {
            g.matchPlan.emplace_back("hit_" + std::to_string(k), 0.15 * static_cast<double>(1u + (k % 3u)));
        }
        g.start(seed % 2u == 0u ? OGMR_STEP_MODE_FIXED : OGMR_STEP_MODE_EXACT_SUBSTEP);
        g.step(1.0);
        g.expectCommitProbeZero(1);
        g.stepUntilFinished(32, 1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_TRUE(g.exec->isLedgerBalanced(1e-9));
    }
}

// 4. Runtime Invariants: Compile-Time Exactness & Topology Bandwidth Bounds
TEST(RuntimeInvariants, CompileTimeExactnessAndTopologyBandwidth) {
    // 1. No-arbitrage cycle rejection (tight 2^-41 & extreme 2^+-900 scales) and exact APSP routing.
    auto tryBuildLexCycle = [](size_t nM, double r01, double r10) -> OgmrStatus {
        OgmrContext ctx = nullptr; EXPECT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr; EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        std::vector<OgmrMeasureId> ms(nM);
        for (size_t i = 0; i < nM; ++i) {
            const std::string nm = "m" + std::to_string(i);
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv(nm.c_str()), &ms[i]), OGMR_STATUS_OK);
        }
        EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, ms[0], ms[1], r01, 0.0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, ms[1], ms[0], r10, 0.0), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        const OgmrStatus st = ogmrLexiconBuilderBuild(lb, &lex);
        if (lex) ogmrLexiconRelease(lex);
        ogmrLexiconBuilderRelease(lb); ogmrContextRelease(ctx);
        return st;
    };
    const double eps41 = std::ldexp(1.0, -41);
    EXPECT_EQ(tryBuildLexCycle(129, 1.0 + eps41, 1.0), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(tryBuildLexCycle(2, std::ldexp(1.0, 900), std::ldexp(1.0, -900) * (1.0 + eps41)), OGMR_STATUS_VALIDATION_FAILED);
    {
        ConformanceGraph g(3);
        g.convert(0, 2, 1.0, 0.0); g.convert(0, 1, 1.0, 0.0); g.convert(1, 2, 1.0 + std::ldexp(1.0, -52), 0.5);
        const auto nIn = g.node(0), nOut = g.sink(2);
        g.edge(nIn, nOut, 1.0, kInf);
        g.amount = 10.0; g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        EXPECT_NEAR(g.exec->ledger[1].unhandled.toDoubleNearest(), 5.0, 1e-9);
    }
    {
        ConformanceGraph g(4);
        g.convert(0, 3, 0.75 * std::ldexp(1.0, -74), 0.0);
        g.convert(0, 1, std::ldexp(1.0, -600), 0.0);
        g.convert(1, 2, 1.25 * std::ldexp(1.0, -475), 0.0);
        g.convert(2, 3, std::ldexp(1.0, 1000), 0.0);
        const auto nIn = g.node(0), nOut = g.sink(3);
        g.edge(nIn, nOut, 1.0, kInf);
        g.amount = std::ldexp(1.0, 74); g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        EXPECT_DOUBLE_EQ(g.exec->ledger[3].absorbed.toDoubleNearest(), 0.75);
    }

    // 2. Sub-Markov sum > 1 rejection & contractive vs non-contractive zero-latency cycles.
    auto tryBuildGraph = [](const std::vector<std::tuple<uint32_t, uint32_t, double>>& edges, uint32_t nNodes) -> OgmrStatus {
        OgmrContext ctx = nullptr; EXPECT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr; EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m0 = 0; EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr; EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        OgmrGraphBuilder gb = nullptr; EXPECT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
        std::vector<OgmrNodeId> ids(nNodes);
        for (uint32_t i = 0; i < nNodes; ++i) {
            OgmrNodeDesc nd{m0, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
            EXPECT_EQ(ogmrGraphBuilderAddNode(gb, &nd, &ids[i]), OGMR_STATUS_OK);
        }
        for (const auto& [u, v, w] : edges) {
            OgmrChannelDesc cd{ids[u], ids[v], OGMR_EXIT_KIND_NONE, w, kInf};
            EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &cd), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        const OgmrStatus st = ogmrGraphBuilderBuild(gb, &g);
        if (g) ogmrGraphRelease(g);
        ogmrGraphBuilderRelease(gb); ogmrLexiconRelease(lex); ogmrLexiconBuilderRelease(lb); ogmrContextRelease(ctx);
        return st;
    };
    EXPECT_EQ(tryBuildGraph({{0, 1, 0.5}, {0, 1, 0.5 + eps41}}, 2), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(tryBuildGraph({{0, 1, 1.0}, {1, 1, 1.0 - eps41}}, 2), OGMR_STATUS_OK);
    EXPECT_EQ(tryBuildGraph({{0, 1, 1.0}, {1, 1, 1.0}, {1, 2, eps41}, {2, 1, 0.5}}, 3), OGMR_STATUS_VALIDATION_FAILED);

    // 3. Parallel infinite edge merge summing exactly to 1 delivers full 2^53 with zero unhandled.
    {
        ConformanceGraph g(1);
        const auto nIn = g.node(0), nOut = g.sink(0);
        g.edge(nIn, nOut, 0.5, kInf);
        g.edge(nIn, nOut, std::ldexp(1.0, -54), kInf);
        g.edge(nIn, nOut, std::ldexp(1.0, -54), kInf);
        g.edge(nIn, nOut, 0.5 - std::ldexp(1.0, -53), kInf);
        g.amount = std::ldexp(1.0, 53); g.start(OGMR_STEP_MODE_FIXED);
        EXPECT_EQ(g.graph->edges.size(), 1u);
        g.step(1.0);
        EXPECT_EQ(g.exec->ledger[0].absorbed.toDoubleNearest(), std::ldexp(1.0, 53));
        EXPECT_EQ(g.exec->ledger[0].unhandled.toDoubleNearest(), 0.0);
        EXPECT_EQ(g.spillSteps, 0);
    }

    // 4. Topology bandwidth finite fixed-point, extreme-scale drain/supply, and infinite control.
    {
        const double delta = std::ldexp(1.0, -44);
        ConformanceGraph g(1);
        const auto nIn = g.node(0), nR = g.node(0), nOut = g.sink(0);
        g.edge(nIn, nR, 1.0, delta * 0.5); g.edge(nR, nR, 1.0 - delta, 1.0); g.edge(nR, nOut, delta, kInf);
        g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        EXPECT_TRUE(std::isfinite(g.topoB));
        EXPECT_NEAR(g.topoB, delta * 0.5, delta * 1e-12);
    }
    {
        ConformanceGraph g(2);
        g.convert(0, 1, std::ldexp(1.0, 600), 0.0);
        const auto nIn = g.node(0), nR1 = g.node(1), nOut = g.sink(1);
        g.edge(nIn, nR1, std::ldexp(1.0, -600), kInf); g.edge(nR1, nOut, 1.0, std::ldexp(1.0, -600));
        g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        double inTopoB = -1.0;
        for (const auto& ev : g.trace) if (ev.kind == ChannelEventKind::OpenIn) { inTopoB = ev.value; break; }
        EXPECT_NEAR(inTopoB, std::ldexp(1.0, -600), std::ldexp(1.0, -640));
    }
    {
        ConformanceGraph g(3);
        g.convert(0, 1, std::ldexp(1.0, -600), 0.0); g.convert(1, 2, std::ldexp(1.0, -600), 0.0);
        const auto nIn = g.node(0), nR1 = g.node(1), nOut = g.sink(2), nLoop = g.node(0);
        g.edge(nIn, nR1, 1.0, std::ldexp(1.0, 600)); g.edge(nR1, nOut, 1.0, kInf); g.edge(nLoop, nLoop, 0.5, 1.0);
        g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        EXPECT_NEAR(g.topoB, std::ldexp(1.0, -600), std::ldexp(1.0, -640));
    }
    {
        ConformanceGraph g(1);
        const auto nIn = g.node(0), nOut = g.sink(0);
        g.edge(nIn, nOut, 1.0, kInf);
        g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        EXPECT_TRUE(std::isinf(g.topoB));
    }
}

// 5. Runtime Invariants: Strict Non-Creation, Overflow Saturation & Carry
TEST(RuntimeInvariants, StrictNonCreationAndOverflowCarry) {
    const double big  = std::ldexp(1.0, 1023);
    const double dmax = std::numeric_limits<double>::max();
    const double m    = std::numeric_limits<double>::denorm_min();
    const double s113 = std::ldexp(1.0, -113);

    // 1. LIF overflow strict non-creation: two 2^1023 inputs into zero-leak LIF emit exactly 2 terminal payments.
    for (int variant = 0; variant < 2; ++variant) {
        ConformanceGraph g(1, 16u, 0.0);
        const auto nIn1 = g.node(0), nIn2 = g.node(0), nLif = g.node(0, (variant == 0) ? big : (1.5 * big), 0.0);
        g.edge(nIn1, nLif, 1.0, kInf); g.edge(nIn2, nLif, 1.0, kInf);
        g.amount = big; g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(g.diagnostics, 0);
        std::vector<double> payments;
        for (const auto& ev : g.outNoneEvents()) {
            if (ev.isStep()) payments.push_back(ev.value);
        }
        ASSERT_EQ(payments.size(), 2u);
        EXPECT_DOUBLE_EQ(payments[0], (variant == 0) ? big : 1.5 * big);
        EXPECT_DOUBLE_EQ(payments[1], (variant == 0) ? big : 0.5 * big);
        EXPECT_LE(g.exactPaid(0u), g.exactSupplied[0u]);
    }

    // 2. Tiny split (2^-113) non-creation across router, partial consumption, finite pipe, and throttled OUT.
    {
        ConformanceGraph g(1);
        const auto nIn = g.node(0), nOut = g.sink(0);
        g.edge(nIn, nOut, s113, kInf);
        g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        EXPECT_LE(g.exactPaid(0u), g.exactSupplied[0u]);
    }
    {
        ConformanceGraph g(1);
        const auto nIn = g.node(0), nOut = g.sink(0);
        g.edge(nIn, nOut, 1.0, kInf);
        g.stepInFn = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.recordStepIn(*info);
            ++w.inSteps;
            EXPECT_EQ(ogmrInChannelContextSupply(ic, 1.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
            w.recordInTransfer(*info, 1.0);
        };
        g.stepPulseFn = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext oc) {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.recordStepPulse(*info);
            if (info->conceptId == w.out) {
                ++w.outSteps; ++w.outPulseSteps;
                const double tiny = std::ldexp(1.0, -113);
                EXPECT_EQ(ogmrOutChannelContextConsume(oc, tiny), OGMR_STATUS_OK);
                w.recordOutTransfer(info->measureId, info->budget, tiny);
            } else {
                EXPECT_EQ(oc, nullptr);
                ++w.spillSteps; w.spill += info->budget;
                w.recordOutNoneTransfer(info->measureId, info->budget);
            }
        };
        g.stepStreamFn = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.recordStepStream(*info);
            if (info->conceptId == w.out) {
                ++w.outSteps; ++w.outStreamSteps;
                const double tiny = std::ldexp(1.0, -113);
                EXPECT_EQ(ogmrOutChannelContextConsume(oc, tiny), OGMR_STATUS_OK);
                w.recordOutTransfer(info->measureId, info->budget, tiny);
            } else {
                EXPECT_EQ(oc, nullptr);
                ++w.spillSteps; w.spill += info->budget;
                w.recordOutNoneTransfer(info->measureId, info->budget);
            }
        };
        g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        EXPECT_LE(g.exactPaid(0u), g.exactSupplied[0u]);
    }
    for (int kind = 0; kind < 2; ++kind) {
        ConformanceGraph g(1);
        const auto nIn = g.node(0), nOut = g.sink(0);
        g.edge(nIn, nOut, 1.0, (kind == 0) ? 1.0 : kInf);
        if (kind == 1) g.outBw = 1.0;
        g.start(OGMR_STEP_MODE_FIXED); g.step(s113); g.step(1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_LE(g.exactPaid(0u), g.exactSupplied[0u]);
    }

    // 3. DBL_MAX chunked saturation (<= 20 callbacks) and exact remainder preservation.
    for (double rate : {1.75, 15.75, 16.0, 16.5, 17.0}) {
        for (int isCont = 0; isCont < 2; ++isCont) {
            ConformanceGraph g(2);
            g.convert(0, 1, rate, 0.0);
            const auto nIn = g.node(0), nTerm = g.node(1);
            g.edge(nIn, nTerm, 1.0, kInf);
            g.amount = dmax;
            g.keepInputs = (isCont != 0);
            g.start(OGMR_STEP_MODE_FIXED);
            g.step(1.0);
            if (isCont != 0) {
                g.keepInputs = false;
                g.amount = 0.0;
                g.step(1.0);
            }
            EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED) << "rate=" << rate;
            EXPECT_LE(g.spillSteps, 20) << "rate=" << rate;
            if (rate < 16.0) EXPECT_EQ(g.exactTerminal[1u], TestExactDyadic::fromDouble(dmax) * TestExactDyadic::fromDouble(rate));
        }
    }
    {
        ConformanceGraph g(2);
        g.convert(0, 1, 2.0, 0.0);
        const auto nIn = g.node(0), nOut = g.sink(1);
        g.edge(nIn, nOut, 1.0, kInf);
        g.amount = big; g.outBw = dmax; g.start(OGMR_STEP_MODE_FIXED);
        // Tick 1: Q = 2^1024 = DBL_MAX + 2^971; finite B_eff = DBL_MAX slices budget = DBL_MAX and holds exact 2^971 sealed!
        g.step(1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_ACTIVE);
        EXPECT_EQ(g.delivered, dmax);
        // Tick 2: OutCh drains the exact remaining 2^971 and finishes with zero loss!
        g.step(1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(g.spill, 0.0);
        EXPECT_EQ(g.exactPaid(1u), TestExactDyadic::fromDouble(big) * TestExactDyadic::fromDouble(2.0));
    }
    {
        ConformanceGraph g(2);
        g.convert(0, 1, 2.0, 0.0);
        const auto nIn = g.node(0), nOut = g.sink(1);
        g.edge(nIn, nOut, 1.0, kInf);
        g.amount = big; g.outBw = kInf; g.start(OGMR_STEP_MODE_FIXED);
        // Unbounded B_eff = +INF caps budgetD at DBL_MAX and spills exact 2^971 remainder with zero loss!
        g.step(1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(g.delivered, dmax);
        EXPECT_EQ(g.spill, std::ldexp(1.0, 971));
        EXPECT_EQ(g.exactPaid(1u), TestExactDyadic::fromDouble(big) * TestExactDyadic::fromDouble(2.0));
    }

    // 4. Persistent OUT(NONE) carry: sub-denorm remainder never rounds up; overflow avoids dTau=0 close steps.
    for (OgmrStepMode mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
        ConformanceGraph g(2);
        g.convert(0, 1, std::ldexp(1.0, 80), 0.0); g.convert(1, 0, std::ldexp(1.0, -80), 0.0);
        const auto nIn = g.node(0), nOut = g.sink(1);
        g.edge(nIn, nOut, std::ldexp(1.0, -80), kInf);
        g.amount = m; g.keepInputs = true; g.start(mode); g.step(1.0);
        g.keepInputs = false; g.amount = 0.0; g.step(1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(g.delivered, m);
        EXPECT_EQ(g.spill, 0.0);
    }
    {
        ConformanceGraph g(2);
        g.convert(0, 1, 2.0, 0.0);
        const auto nIn = g.node(0), nAct = g.sink(0), nTerm = g.node(1);
        g.edge(nIn, nAct, 1.0, kInf); g.edge(nAct, nTerm, 1.0, kInf, OGMR_EXIT_KIND_REST);
        g.stepInFn = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.recordStepIn(*info);
            ++w.inSteps;
            const double sup = std::ldexp(1.0, 1023);
            EXPECT_EQ(ogmrInChannelContextSupply(ic, sup), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
            w.recordInTransfer(*info, sup);
        };
        g.stepStreamFn = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.recordStepStream(*info);
            if (info->conceptId == w.out) {
                ++w.outSteps; ++w.outStreamSteps;
                const double c = std::ldexp(1.0, 757);
                EXPECT_EQ(ogmrOutChannelContextConsume(oc, c), OGMR_STATUS_OK);
                w.recordOutTransfer(info->measureId, info->budget, c);
            } else {
                EXPECT_EQ(oc, nullptr);
                ++w.spillSteps; w.spill += info->budget;
                w.recordOutNoneTransfer(info->measureId, info->budget);
            }
        };
        g.stepPulseFn = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext oc) {
            auto& w = *static_cast<ConformanceGraph*>(ud);
            w.recordStepPulse(*info);
            if (info->conceptId == w.out) {
                ++w.outSteps; ++w.outPulseSteps;
                const double c = std::ldexp(1.0, 757);
                EXPECT_EQ(ogmrOutChannelContextConsume(oc, c), OGMR_STATUS_OK);
                w.recordOutTransfer(info->measureId, info->budget, c);
            } else {
                EXPECT_EQ(oc, nullptr);
                ++w.spillSteps; w.spill += info->budget;
                w.recordOutNoneTransfer(info->measureId, info->budget);
            }
        };
        g.start(OGMR_STEP_MODE_FIXED); g.step(1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_LE(g.spillSteps, 5);
        for (const auto& ev : g.outNoneEvents()) {
            EXPECT_EQ(ev.kind, ChannelEventKind::StepStream);
            EXPECT_GT(ev.dt, 0.0);
        }
    }

    // 5. Throttled Control-Volume OUT capacity: exact(dq) <= exact(outBw * dTau) with exact cross-tick conservation.
    struct CapCase { double inRate, theta, outRateNum, outRateDen; const char* label; };
    for (const auto& c : std::vector<CapCase>{
             {23.0, 14.0,  322.0,  9.0, "322/9"},  {17.0, 10.0,  170.0,  7.0, "170/7"},
             {29.0, 19.0,  551.0, 10.0, "551/10"}, {19.0, 13.0,  247.0,  6.0, "247/6"},
             {31.0, 20.0,  620.0, 11.0, "620/11"}, {13.0,  9.0,  117.0,  4.0, "117/4"},
             {37.0, 25.0,  925.0, 12.0, "925/12"}, {41.0, 28.0, 1148.0, 13.0, "1148/13"}}) {
        const double outRate = c.outRateNum / c.outRateDen;
        const TestExactDyadic thetaD = TestExactDyadic::fromDouble(c.theta);
        for (int swap = 0; swap < 2; ++swap) {
            ConformanceGraph g(1, 256u, 1e-9);
            const auto nIn = g.node(0), nP = g.node(0, c.theta, 0.0), nOut = g.sink(0);
            if (swap == 0) { g.edge(nIn, nP, 1.0, kInf); g.edge(nP, nOut, 1.0, kInf); }
            else           { g.edge(nP, nOut, 1.0, kInf); g.edge(nIn, nP, 1.0, kInf); }
            g.inRate = c.inRate; g.outBw = outRate; g.keepInputs = true;
            g.start(OGMR_STEP_MODE_EXACT_SUBSTEP);
            g.step(1.0);
            g.keepInputs = false; g.inRate = 0.0; g.amount = 0.0;
            g.step(1.0);
            EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED) << c.label;
            EXPECT_EQ(g.diagnostics, 0) << c.label;
            EXPECT_EQ(g.spillSteps, 1) << c.label;
            EXPECT_DOUBLE_EQ(g.spill, c.inRate - c.theta) << c.label;
            EXPECT_EQ(g.exactConsumed[0u], thetaD) << c.label;
        }
    }

    // 6. Carried pending token across shrinking tick dTau never violates finite-pipe causal bandwidth (dq <= B * dTau).
    {
        ConformanceGraph g(1, 4u, 1e-9);
        const auto nIn = g.node(0), nLif = g.node(0, 1.0, 0.0), nR1 = g.node(0), nR2 = g.node(0), nOut = g.sink(0);
        g.edge(nIn,  nLif, 1.0, kInf);
        g.edge(nLif, nR1,  1.0, kInf);
        g.edge(nR1,  nR2,  1.0, kInf);
        g.edge(nR2,  nOut, 1.0, 1.0);
        g.inRate = 1.5; g.outBw = kInf; g.keepInputs = true;
        g.start(OGMR_STEP_MODE_EXACT_SUBSTEP);
        g.step(1.0);
        EXPECT_GT(g.diagnostics, 0);
        EXPECT_EQ(g.outSteps, 0);
        const size_t t2Start = g.trace.size();
        g.keepInputs = false; g.inRate = 0.0; g.amount = 0.0;
        g.step(0.25);
        double t2Delivered = 0.0;
        for (size_t i = t2Start; i < g.trace.size(); ++i) {
            const auto& ev = g.trace[i];
            if (ev.isStep() && ev.isOut() && ev.conceptId != OGMR_CONCEPT_ID_NONE) {
                t2Delivered += ev.value;
            }
        }
        EXPECT_DOUBLE_EQ(t2Delivered, 0.25);
        g.stepUntilFinished(16, 1.0);
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_LE(g.exactPaid(0), g.exactSupplied[0]);
    }
}

// 6. Runtime Invariants: Exact-Boundary Finite-Pipe Reconvergence (Verified Against Live Lean 4 Oracle)
TEST(RuntimeInvariants, ExactBoundaryFinitePipeReconvergence) {
    std::string exePath;
    const bool haveOracle = requireOracleOrSkip(exePath);
    if (!haveOracle && ::testing::Test::HasFailure()) return;

    std::string batchInput;
    std::vector<FuzzCase> batchCases;
    auto enqueue = [&](FuzzCase fc) {
        if (haveOracle) { batchInput += serializeCase(fc); batchCases.push_back(std::move(fc)); }
    };

    auto makeDiamond = [](std::string id, RatLit thP, RatLit thQ, RatLit wP, BwLit bIP, BwLit bIQ,
                          BwLit bPQ, std::vector<RatLit> dts, const int perm[4],
                          RatLit outRate = {0, 1}, bool rateCappedOut = false) {
        FuzzCase fc{std::move(id), 1, 1, {{{0u}, 0u}}, {},
                    {{0,-1,{0,1},{0,1}}, {0,-1,thP,{0,1}}, {0,-1,thQ,{0,1}}, {0,0,{0,1},{0,1}}}, {},
                    true, 256u, {1, 1000000000},
                    {{1, 1}, 1u, BwLit::inf(), false, 0u, -1, -1}, // Continuous stream at exact rate 1/s
                    {{0, rateCappedOut ? BwLit::finite(outRate.num, outRate.den) : BwLit::inf(), false,
                      {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}},
                    {}, false};
        const RatLit wQ{static_cast<int64_t>(wP.den) - wP.num, wP.den};
        const FuzzEdge base[4] = {
            {0u, 1u, -1, wP, bIP}, {0u, 2u, -1, wQ, bIQ}, {1u, 2u, -1, {1, 1}, bPQ}, {2u, 3u, -1, {1, 1}, BwLit::inf()}
        };
        for (int i = 0; i < 4; ++i) fc.edges.push_back(base[perm[i]]);
        for (const auto& dt : dts) fc.actions.push_back({FuzzAction::Kind::Step, dt});
        return fc;
    };
    auto forEachPerm4 = [](auto&& fn) {
        int p[4] = {0, 1, 2, 3}, idx = 0;
        do { fn(p, idx++); } while (std::next_permutation(p, p + 4));
    };
    const int kIdPerm[4] = {0, 1, 2, 3};

    // 1. Scale invariance across 2^k exponents on exact boundary diamond.
    for (int kExp : {-900, -80, -1, 0, 1, 80, 900}) {
        const double s = std::ldexp(1.0, kExp);
        ConformanceGraph g(1, 256u, 1e-9);
        const auto nI = g.node(0), nP = g.node(0, 0.25 * s, 0.0), nQ = g.node(0, 0.5 * s, 0.0), nO = g.sink(0);
        g.edge(nI, nP, 0.625, 1.0 * s); g.edge(nI, nQ, 0.375, (1.0 / 32.0) * s);
        g.edge(nP, nQ, 1.0, (5.0 / 16.0) * s); g.edge(nQ, nO, 1.0, kInf);
        g.inRate = kInf; g.amount = 1.0 * s; g.keepInputs = true;
        g.start(OGMR_STEP_MODE_EXACT_SUBSTEP);
        g.step(1.5); EXPECT_EQ(g.outSteps, 0) << "2^" << kExp;
        g.keepInputs = false; g.amount = 0.0;
        g.step(0.5);
        EXPECT_EQ(g.outSteps, 1) << "2^" << kExp;
        EXPECT_EQ(g.outPulseSteps, 1) << "2^" << kExp;
        EXPECT_EQ(g.lastOutFlowKind, OGMR_FLOW_KIND_PULSE) << "2^" << kExp;
        g.step(1.0); EXPECT_EQ(g.outSteps, 1) << "2^" << kExp;
        EXPECT_EQ(g.diagnostics, 0) << "2^" << kExp;
    }

    // 2. Permutation invariance across all 24 edge orderings for exact tick-end reconvergence.
    forEachPerm4([&](const int p[4], int idx) {
        FuzzCase fc = makeDiamond("tickend_perm_" + std::to_string(idx), {1, 4}, {1, 16}, {3, 8},
                                  BwLit::inf(), BwLit::finite(3, 8), BwLit::finite(7, 8), {{1, 1}, {1, 1}}, p);
        AuditAllocator mem;
        const EvalResult N = runNativeCase(fc, mem);
        ASSERT_EQ(N.kind, "OK") << fc.id;
        EXPECT_EQ(N.diags, 0u) << fc.id;
        enqueue(std::move(fc));
    });

    // 3. Analytical exact-boundary generator: 20 first-tick + 20 second-tick cases verified against Lean 4 oracle.
    {
        auto gcdU = [](uint64_t a, uint64_t b) { while (b) { uint64_t t = a % b; a = b; b = t; } return a; };
        auto isPow2 = [](uint64_t x) { return x > 0ull && (x & (x - 1ull)) == 0ull; };
        auto addAnalytical = [&](bool secondTick) {
            std::vector<FuzzCase> cand;
            for (uint64_t wp : {8ull, 12ull, 16ull, 20ull, 21ull, 24ull})
            for (uint64_t bip : {0ull, 8ull, 12ull, 16ull, 24ull, 27ull, 32ull})
            for (uint64_t pN : {1ull, 2ull, 3ull, 4ull, 6ull, 8ull, 9ull, 12ull, 16ull})
            for (uint64_t qN : {1ull, 2ull, 3ull, 4ull, 6ull, 8ull, 9ull, 12ull, 16ull})
            for (uint64_t biq : {1ull, 2ull, 3ull, 4ull, 6ull, 8ull, 12ull})
            for (uint64_t bpq : {4ull, 6ull, 7ull, 8ull, 10ull, 12ull, 16ull}) {
                const uint64_t wq = 32ull - wp, rateP = (bip == 0ull) ? wp : std::min(wp, bip);
                if (pN > wp || biq > wq) continue;
                for (uint64_t iP = 1ull; iP <= 8ull; ++iP) {
                    const uint64_t num = iP * qN * rateP + pN * bpq, den = rateP * (biq + bpq);
                    const uint64_t g = gcdU(num, den), tn = num / g, td = den / g;
                    if (!isPow2(td) || td > 32ull || tn * rateP <= pN * td ||
                        tn * biq > wq * td || tn * rateP * bpq > pN * td * (bpq + rateP)) continue;
                    std::vector<RatLit> sched;
                    if (!secondTick) {
                        if (tn <= td || tn > 4ull * td) continue;
                        sched = {{static_cast<int64_t>(tn), td}, {1, 1}};
                    } else {
                        for (uint64_t dt1N : {9ull, 10ull, 12ull, 15ull}) {
                            if (tn * 8ull <= dt1N * td) continue;
                            const uint64_t d2nR = tn * 8ull - dt1N * td, d2dR = td * 8ull, g2 = gcdU(d2nR, d2dR);
                            if ((d2dR / g2) <= 32ull && (d2nR / g2) <= 4ull * (d2dR / g2)) {
                                sched = {{static_cast<int64_t>(dt1N), 8ull}, {static_cast<int64_t>(d2nR / g2), d2dR / g2}, {1, 1}};
                                break;
                            }
                        }
                        if (sched.empty()) continue;
                    }
                    const BwLit bIP = bip ? BwLit::finite(static_cast<int64_t>(bip), 32) : BwLit::inf();
                    cand.push_back(makeDiamond(
                        (secondTick ? "ana_t2_" : "ana_t1_") + std::to_string(cand.size()),
                        {static_cast<int64_t>(pN), 32}, {static_cast<int64_t>(qN), 32}, {static_cast<int64_t>(wp), 32},
                        bIP, BwLit::finite(static_cast<int64_t>(biq), 32), BwLit::finite(static_cast<int64_t>(bpq), 32),
                        std::move(sched), kIdPerm));
                }
            }
            ASSERT_GE(cand.size(), 20u);
            std::mt19937 rng(secondTick ? 42422u : 42421u);
            std::shuffle(cand.begin(), cand.end(), rng);
            for (size_t idx = 0; idx < 20u; ++idx) {
                cand[idx].id = std::string(secondTick ? "ana_t2_sel_" : "ana_t1_sel_") + std::to_string(idx);
                if (haveOracle) enqueue(std::move(cand[idx]));
                else { AuditAllocator mem; const EvalResult N = runNativeCase(cand[idx], mem); ASSERT_EQ(N.kind, "OK"); EXPECT_EQ(N.diags, 0u); }
            }
        };
        addAnalytical(false);
        addAnalytical(true);
    }

    if (haveOracle && !batchCases.empty()) {
        std::string leanOut;
        ASSERT_TRUE(runLeanBatchOracle(exePath, batchInput, leanOut));
        const auto lm = parseLeanResults(leanOut);
        for (const auto& fc : batchCases) {
            ASSERT_EQ(lm.count(fc.id), 1u) << fc.id;
            const EvalResult& L = lm.at(fc.id);
            AuditAllocator mem;
            const EvalResult N = runNativeCase(fc, mem);
            ASSERT_EQ(L.kind, "OK") << fc.id; ASSERT_EQ(N.kind, "OK") << fc.id;
            EXPECT_EQ(mem.live, 0u) << fc.id; EXPECT_EQ(N.status, L.status) << fc.id;
            EXPECT_EQ(N.diags, 0u) << fc.id;  EXPECT_EQ(L.diags, 0u) << fc.id;
            EXPECT_TRUE(tracesMatchStructurally(N, L)) << fc.id;
            expectTracesNear(N, L, 1e-12, fc.id);
            for (size_t i = 0; i < N.events.size() && i < L.events.size(); ++i) {
                if (N.events[i].dir == 'O' && N.events[i].kind == TraceKind::SS && !L.events[i].rawDt.empty()) {
                    EXPECT_TRUE(isDoubleLeExactRat(N.events[i].dt, L.events[i].rawDt)) << fc.id << " ev#" << i;
                    if (L.events[i].dt == 0.0) EXPECT_EQ(N.events[i].dt, 0.0) << fc.id;
                }
            }
        }
    }
}

// 7. Runtime Invariants: Zero-Leak 48-Limb Carry & Sparse Quotient Recovery
TEST(RuntimeInvariants, ZeroLeakPrecisionAndPersistentCarry) {
    using SP = ogmr::detail::ScaledPos;

    static_assert(sizeof(ogmr::detail::ScaledBal) >= sizeof(SP::ShewchukPosAcc),
                  "ScaledBal must be backed by the 48-limb ShewchukPosAcc accumulator");

    AuditAllocator mem;
    OgmrAllocator vt = mem.vtable();
    ogmr::detail::AllocState alloc{&vt};
    auto pushArr = [](ogmr::detail::IntBufState& ib, const SP& amt, const SP& denom) {
        ogmr::detail::IntArrival ar{};
        ar.remDt = SP::one(); ar.spanDt = SP::one(); ar.amount = amt; ar.amountDenom = denom;
        ib.arrivals.push_back(ar);
    };

    // 1. All 720 permutations of 6 unit-denominator arrivals folded into ScaledBal and debited to exact zero.
    {
        const SP arrivals[6] = {
            SP::fromDouble(1.0), SP::fromDouble(std::ldexp(1.0, -60)),
            SP::fromDouble(std::ldexp(1.0, -120)), SP::fromDouble(std::ldexp(1.0, -180)),
            SP::fromDouble(std::ldexp(1.0, -128) - std::ldexp(1.0, -180)),
            SP::fromDouble(std::ldexp(1.0, -120) - std::ldexp(1.0, -128))
        };
        const SP expectedT{0.5, std::ldexp(0.5, -60), std::ldexp(0.5, -119), 1, false};
        const SP rem1{0.5, std::ldexp(0.5, -59), 0.0, -59, false};

        int perm[6] = {0, 1, 2, 3, 4, 5}, permCount = 0;
        do {
            ogmr::detail::IntBufState ib(alloc);
            for (int idx : perm) pushArr(ib, arrivals[idx], SP::one());
            EXPECT_EQ(SP::cmpExact(ib.effectiveQ(), expectedT), 0);
            ib.foldArrivalsToCarry();
            EXPECT_TRUE(ib.arrivals.empty() && ib.qNum.isZero());
            EXPECT_EQ(SP::cmpExact(ib.effectiveQ(), expectedT), 0);

            ogmr::detail::IntBufState ib2(alloc);
            for (int k = 0; k < 3; ++k) pushArr(ib2, arrivals[perm[k]], SP::one());
            ib2.foldArrivalsToCarry();
            for (int k = 3; k < 6; ++k) pushArr(ib2, arrivals[perm[k]], SP::one());
            ib2.foldArrivalsToCarry();
            EXPECT_EQ(SP::cmpExact(ib2.effectiveQ(), expectedT), 0);

            ib2.q.sub(SP::fromDouble(1.0));
            EXPECT_EQ(SP::cmpExact(ib2.effectiveQ(), rem1), 0);
            ib2.q.sub(SP::fromDouble(std::ldexp(1.0, -60)));
            EXPECT_EQ(SP::cmpExact(ib2.effectiveQ(), SP::fromDouble(std::ldexp(1.0, -119))), 0);
            ib2.q.sub(SP::fromDouble(std::ldexp(1.0, -119)));
            EXPECT_TRUE(ib2.q.isZero() && ib2.effectiveQ().isZero());
            ++permCount;
        } while (std::next_permutation(perm, perm + 6));
        ASSERT_EQ(permCount, 720);
    }

    // 2. Scale-invariant sparse 3-limb quotient recovery across extreme int64_t exponent scales.
    for (int64_t E : {int64_t{0}, INT64_MIN + 1015, INT64_MIN + 256, INT64_MAX - 8})
    for (int s : {-1, 1})
    for (int t : {-1, 1}) {
        const SP b{0.75, 0.0, 0.0, E + 1, false};
        const SP q{0.75, s * std::ldexp(1.0, -300), t * std::ldexp(1.0, -1010), 0, false};
        const SP n{0.5625, s * std::ldexp(1.5, -301), t * std::ldexp(1.5, -1011), E + 1, false};
        const SP parts[3] = {
            SP{0.75, 0.0, 0.0, E - 1, false},
            SP{0.75, s * std::ldexp(1.5, -299), 0.0, E - 1, false},
            SP{0.75, t * std::ldexp(1.5, -1009), 0.0, E - 1, false}
        };
        EXPECT_EQ(SP::cmpExact(n.divDown(b), q), 0) << "E=" << E;
        EXPECT_EQ(SP::cmpExact(n.divUp(b),   q), 0) << "E=" << E;

        int perm[3] = {0, 1, 2};
        do {
            SP::ShewchukPosAcc acc{};
            for (int idx : perm) acc.add(parts[idx]);
            ASSERT_TRUE(acc.droppedPosUp.isZero() && acc.droppedNegUp.isZero());
            EXPECT_EQ(SP::cmpExact(acc.finishDivDown(b), q), 0) << "E=" << E;
            EXPECT_EQ(SP::cmpExact(acc.finishDivDirected(b, true), q), 0) << "E=" << E;

            ogmr::detail::IntBufState ib(alloc);
            for (int idx : perm) pushArr(ib, parts[idx], b);
            EXPECT_EQ(SP::cmpExact(ib.effectiveQ(), q), 0);
            ib.foldArrivalsToCarry();
            EXPECT_TRUE(ib.qNum.isZero());
            EXPECT_EQ(SP::cmpExact(ib.effectiveQ(), q), 0);
        } while (std::next_permutation(perm, perm + 3));
    }
    const SP maxExp{0.75, 0.0, 0.0, INT64_MAX, false};
    EXPECT_EQ(SP::cmpExact(maxExp, maxExp), 0);
    EXPECT_FALSE(maxExp.sub(maxExp).has_value());
    EXPECT_TRUE((maxExp + maxExp).isInf);
}

// 8. Runtime Invariants: Positive-Leak Analytical Decay & Crossing Boundaries
TEST(RuntimeInvariants, PositiveLeakAnalyticalDecay) {
    using SP = ogmr::detail::ScaledPos;

    // 1. Independent degree-36/37 rational alternating-series validation across small, medium, and large gamma*dTau.
    {
        auto bigUMulU32 = [](std::vector<uint64_t>& v, uint32_t m) {
            uint64_t carry = 0;
            for (uint64_t& w : v) {
                const uint64_t lo = (w & 0xFFFFFFFFull) * m + (carry & 0xFFFFFFFFull);
                const uint64_t hi = (w >> 32u) * m + (carry >> 32u) + (lo >> 32u);
                w = (hi << 32u) | (lo & 0xFFFFFFFFull);
                carry = hi >> 32u;
            }
            if (carry != 0ull) v.push_back(carry);
        };
        constexpr uint32_t kDeg = 37u;
        std::vector<TestExactDyadic> dOverFact(kDeg + 1u);
        std::vector<uint64_t> cur = {1ull};
        for (int k = static_cast<int>(kDeg); k >= 0; --k) {
            dOverFact[static_cast<size_t>(k)] = TestExactDyadic{cur, 0};
            dOverFact[static_cast<size_t>(k)].normalize();
            if (k > 0) bigUMulU32(cur, static_cast<uint32_t>(k));
        }
        const TestExactDyadic D = dOverFact[0], relTol = TestExactDyadic::fromDouble(std::ldexp(1.0, -120));

        std::vector<std::pair<uint32_t, int>> unitPts = {{1u, -24}, {1u, -17}, {1u, -16}, {1u, -15}, {1503u, -12}};
        for (uint32_t i = 1u; i <= 256u; ++i) unitPts.emplace_back(i, -8);

        int expDnF = 0, expUpF = 0, m1DnF = 0, m1UpF = 0, decF = 0;
        TestExactDyadic lo1 = TestExactDyadic::zero(), hi1 = TestExactDyadic::zero();
        for (const auto& [num, shift] : unitPts) {
            const double xd = std::ldexp(static_cast<double>(num), shift);
            const SP xS = SP::fromDouble(xd);
            TestExactDyadic pEven = dOverFact[0], pOdd{}, termLast{};
            std::vector<uint64_t> nPow = {1ull};
            for (uint32_t k = 1u; k <= kDeg; ++k) {
                bigUMulU32(nPow, num);
                TestExactDyadic xp{nPow, static_cast<int64_t>(shift) * static_cast<int64_t>(k)};
                xp.normalize();
                const TestExactDyadic term = dOverFact[k] * xp;
                if ((k & 1u) == 0u) pEven = pEven + term; else pOdd = pOdd + term;
                if (k == kDeg) termLast = term;
            }
            const TestExactDyadic s37 = pEven - pOdd, s36 = s37 + termLast;
            if (num == 256u && shift == -8) { lo1 = s37; hi1 = s36; }

            const auto [edp, edn] = spParts(SP::expNegDown(xS));
            const auto [eup, eun] = spParts(SP::expNegUp(xS));
            const auto [mdp, mdn] = spParts(SP::expm1NegDown(xS));
            const auto [mup, mun] = spParts(SP::expm1NegUp(xS));
            const auto [drp, drn] = spParts(ogmr::detail::computeDecayRetained(SP::one(), xd, SP::one()));

            if (!((edp * D) + pOdd <= pEven + (edn * D))) ++expDnF;
            if (!((eup * D) + pOdd >= pEven + termLast + (eun * D))) ++expUpF;
            if (!((mdp * D) + pEven + termLast <= D + pOdd + (mdn * D))) ++m1DnF;
            if (!((mup * D) + pEven >= D + pOdd + (mun * D))) ++m1UpF;
            if (!((drp * D) <= s36 + (drn * D)) || !((drp * D) + (s37 * relTol) >= s37 + (drn * D))) ++decF;
        }
        EXPECT_EQ(expDnF, 0); EXPECT_EQ(expUpF, 0); EXPECT_EQ(m1DnF, 0); EXPECT_EQ(m1UpF, 0); EXPECT_EQ(decF, 0);

        ASSERT_FALSE(lo1.isZero());
        for (int k : {2, 4, 8}) {
            TestExactDyadic loK = TestExactDyadic::fromDouble(1.0), hiK = loK, dk = loK;
            for (int j = 0; j < k; ++j) { loK = loK * lo1; hiK = hiK * hi1; dk = dk * D; }
            const auto [rp, rn] = spParts(ogmr::detail::computeDecayRetained(SP::one(), static_cast<double>(k), SP::one()));
            EXPECT_LE(rp * dk, hiK + rn * dk) << "x=" << k;
            EXPECT_GE(rp * dk + loK * relTol, loK + rn * dk) << "x=" << k;
        }

        SP prevRem = SP::one();
        for (double xLarge : {32.0, 100.0, 200.0, 1000.0}) {
            const auto ds = ogmr::detail::computeDecaySplit(SP::one(), xLarge, SP::one());
            EXPECT_TRUE(ds.rem.isFinitePos()) << "x=" << xLarge;
            EXPECT_LT(SP::cmpExact(ds.rem, prevRem), 0) << "x=" << xLarge;
            EXPECT_LE(SP::cmpExact(ds.rem, SP::expNegUp(SP::fromDouble(xLarge))), 0) << "x=" << xLarge;
            EXPECT_TRUE(SP::exactSumLe(ds.rem, ds.loss, SP::one())) << "x=" << xLarge;
            prevRem = ds.rem;
        }
        EXPECT_LT(SP::cmpExact(prevRem, SP::normalize(1.0, 0.0, -1442)), 0);
    }

    // 2. Analytical solveLifCrossing single-piece and two-piece near-asymptote reachability boundaries.
    {
        const double th = 1.0 - std::ldexp(1.0, -52), gm = 1.0 + std::ldexp(1.0, -52), exactTau = 72.087306778234296;
        EXPECT_FALSE(ogmr::detail::solveLifCrossing(
            SP::fromDouble(72.0), SP::fromDouble(th), gm, SP::zero(), SP::fromDouble(72.0),
            SP::fromDouble(72.0), SP::fromDouble(72.0), SP::fromDouble(72.0)).has_value());

        double prevDelivered = -1.0;
        for (const auto& [dt, expectedCap] : std::vector<std::pair<double, double>>{
                 {75.0, 0.022755415795044561}, {76.0, 0.030567915795044561},
                 {80.0, 0.061817915795044561}, {128.0, 0.436817915795044561}}) {
            const auto sol = ogmr::detail::solveLifCrossing(
                SP::fromDouble(dt), SP::fromDouble(th), gm, SP::zero(), SP::fromDouble(dt),
                SP::fromDouble(dt), SP::fromDouble(dt), SP::fromDouble(dt));
            ASSERT_TRUE(sol.has_value()) << "dt=" << dt;
            expectWithinOneUlp(sol->tau0.toDoubleNearest(), exactTau);

            ConformanceGraph g(1);
            const auto nIn = g.node(0), nLif = g.node(0, th, gm), nOut = g.sink(0);
            g.edge(nIn, nLif, 1.0, kInf); g.edge(nLif, nOut, 1.0, kInf);
            g.inRate = 1.0; g.outBw = 1.0 / 128.0; g.keepInputs = true;
            g.start(OGMR_STEP_MODE_EXACT_SUBSTEP); g.step(dt);
            ASSERT_GT(g.delivered, prevDelivered) << "dt=" << dt;
            expectWithinTwoUlps(g.delivered, expectedCap);
            EXPECT_LE(g.exactPaid(0u), g.exactSupplied[0u]);
            prevDelivered = g.delivered;
        }
    }
    {
        const SP cHalf = SP::fromDouble(0.5), c128 = SP::fromDouble(128.0);
        for (const auto& [availDec, th, expectedTau] : std::vector<std::tuple<double, double, double>>{
                 {0.25, 1.3894003915357023, 36.362537380412654},
                 {0.50, 1.3032653298563166, 36.73977429039054},
                 {475.0 / 1024.0, 1.314423533836176, 45.768458274689955}}) {
            const auto sol = ogmr::detail::solveLifCrossing(SP::fromDouble(availDec), SP::fromDouble(th), 1.0, cHalf, c128, c128, c128, c128);
            ASSERT_TRUE(sol.has_value());
            expectWithinOneUlp(sol->tau0.toDoubleNearest(), expectedTau);
        }
        int ulpFails = 0;
        for (int i = 16; i <= 1008; i += 16) {
            const double availDec = static_cast<double>(i) / 1024.0;
            const auto asymTD = SP::ScaledTD::add(
                SP::ScaledTD::fromDouble(1.0),
                SP::ScaledTD::mul(SP::ScaledTD::fromDouble(0.5), SP::ScaledTD::expNeg(SP::fromDouble(availDec))));
            double th = asymTD.toScaledPos().toDoubleDown();
            if (!SP::ScaledTD::sub(asymTD, SP::ScaledTD::fromDouble(th)).isPos()) th = std::nextafter(th, 0.0);
            const auto sol = ogmr::detail::solveLifCrossing(SP::fromDouble(availDec), SP::fromDouble(th), 1.0, cHalf, c128, c128, c128, c128);
            ASSERT_TRUE(sol.has_value()) << "i=" << i;
            const double tauD = sol->tau0.toDoubleNearest();
            const auto aLo = SP::ScaledTD::sub(asymTD, SP::ScaledTD::expNeg(SP::fromDouble(std::nextafter(tauD, 0.0))));
            const auto aHi = SP::ScaledTD::sub(asymTD, SP::ScaledTD::expNeg(SP::fromDouble(std::nextafter(tauD, kInf))));
            const auto thTD = SP::ScaledTD::fromDouble(th);
            if (SP::ScaledTD::sub(aLo, thTD).isPos() || SP::ScaledTD::sub(thTD, aHi).isPos()) ++ulpFails;
        }
        EXPECT_EQ(ulpFails, 0);
    }

    // 3. Certified two-sided reachability brackets across small/medium regimes + tiny-dt non-discard.
    struct ReachBracket { double gamma, reachAmt, unreachAmt; };
    for (const auto& b : std::vector<ReachBracket>{
             {std::ldexp(1.0, -17), 0x1.0000400005556p+0, 0x1.0000400005555p+0},
             {std::ldexp(1.0, -16), 0x1.0000800015556p+0, 0x1.0000800015555p+0},
             {std::ldexp(1.0, -15), 0x1.0001000055556p+0, 0x1.0001000055555p+0},
             {0.25,                 0x1.2154fa7243f6bp+0, 0x1.2154fa7243f6ap+0},
             {0.50,                 0x1.454fad97bc8dbp+0, 0x1.454fad97bc8dap+0}}) {
        for (OgmrStepMode mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
            for (bool reach : {true, false}) {
                ConformanceGraph g(1);
                const auto nIn = g.node(0), nLif = g.node(0, 1.0, b.gamma), nOut = g.sink(0);
                g.edge(nIn, nLif, 1.0, kInf); g.edge(nLif, nOut, 1.0, kInf);
                g.inRate = kInf; g.amount = reach ? b.reachAmt : b.unreachAmt; g.keepInputs = true;
                g.start(mode); g.step(1.0);
                EXPECT_EQ(g.outSteps, reach ? 1 : 0) << "gamma=" << b.gamma << " mode=" << mode;
                EXPECT_DOUBLE_EQ(g.delivered, reach ? 1.0 : 0.0);
            }
        }
    }
    for (double S : {1.0, std::ldexp(1.0, -1023), 2.0 * std::numeric_limits<double>::denorm_min()}) {
        const double dt = std::ldexp(1.0, -120);
        ConformanceGraph g(1);
        const auto nIn = g.node(0), nL1 = g.node(0, S * 0.5, 0.0), nL2 = g.node(0, S, 1.0), nOut = g.sink(0);
        g.edge(nIn, nL1, 1.0, kInf); g.edge(nL1, nL2, 1.0, kInf); g.edge(nL2, nOut, 1.0, kInf);
        g.inRate = kInf; g.amount = S; g.keepInputs = true;
        g.start(OGMR_STEP_MODE_EXACT_SUBSTEP); g.step(dt);
        EXPECT_EQ(g.outSteps, 0) << "S=" << S;
        EXPECT_EQ(g.delivered, 0.0) << "S=" << S;
        EXPECT_EQ(ogmrExecutionGetState(g.exec), OGMR_EXECUTION_STATE_ACTIVE) << "S=" << S;
        EXPECT_LE(g.exactPaid(0u), g.exactSupplied[0u]);
    }
}

// 9. Runtime Invariants: Bounded-Window Sparse-Tail Conservative Carry & Lean Parity (All 4 R1 Geometries)
TEST(RuntimeInvariants, SparseTailBoundedWindowCarryAndLeanParity) {
    // Fixed-width bounded relative-exponent window TCB (<= 1015 bits):
    //   - Within window (g = 1015): 1-tick exact parity with Lean 4 oracle across all 4 geometries.
    //   - Beyond window (g = 1016, 1020): dominant flow delivers exact timing/budget on Tick 1 with
    //     zero causal-capacity violation and zero synthetic extra same-tick mergeLoci calls
    //     (mergeCalls == 1 on pulse_b4/pulse_b5/cont_overlap_b4, 2 on cont_plus_pulse_b4; locus == "merge_1");
    //     ultra-sparse remainder drains losslessly on Tick 2 from the pipe's ShewchukPosAcc carry
    //     to FINISHED with exact ledger conservation.
    enum class R1Geom { PulseB4, PulseB5, ContOverlapB4, ContPlusPulseB4 };
    struct GeomSpec {
        R1Geom kind;
        const char* name;
        double pipeBw;
        double expectedDt;
        bool exactDt;
        int windowEdgeG; // g where true relative exponent gap in pipe equals 1015 bits
    };
    const GeomSpec geoms[4] = {
        {R1Geom::PulseB4,         "pulse_b4",           4.0, 0.25, true,  1015},
        {R1Geom::PulseB5,         "pulse_b5",           5.0, 0.4,  false, 1015},
        {R1Geom::ContOverlapB4,   "cont_overlap_b4",    4.0, 1.0,  true,  1015},
        // IN_1 supplies 4.0 (2^2) while LIF_2 fires 3*2^-g (1.5*2^(1-g)): true gap = g + 1,
        // so true gap == 1015 at g = 1014 and > 1015 at g = 1015, 1016, 1020.
        {R1Geom::ContPlusPulseB4, "cont_plus_pulse_b4", 4.0, 1.0,  true,  1014}
    };

    // Part A: Native verification with distinct-locus custom mergeLoci across all 4 geometries
    //         at the exact 1015-bit window boundary and beyond (1016, 1020).
    for (const auto& gs : geoms) {
        const std::vector<int> gaps = (gs.windowEdgeG == 1015)
            ? std::vector<int>{1015, 1016, 1020}
            : std::vector<int>{1014, 1015, 1016, 1020};
        for (int gExp : gaps) {
            SCOPED_TRACE(std::string(gs.name) + " g=" + std::to_string(gExp));

            AuditAllocator alloc;
            OgmrAllocator vt = alloc.vtable();
            OgmrContextDesc cd{&vt, 256u, 0.0};
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
            OgmrConceptId cOut = 0;
            OgmrConceptDesc cdesc{sv("out"), 1u, 0u, &m, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &cOut), OGMR_STATUS_OK);
            OgmrLexicon lex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrGraphBuilder gb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
            OgmrNodeId nIn1 = 0, nIn2 = 0, nLif1 = 0, nLif2 = 0, nRouter = 0, nLif3 = 0, nOut = 0;
            OgmrNodeDesc dR{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dL{m, OGMR_CONCEPT_ID_NONE, 3.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{0u, cOut, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dR, &nIn1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dR, &nIn2), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dR, &nRouter), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dL, &nLif3), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dOut, &nOut), OGMR_STATUS_OK);

            const double tailW = std::ldexp(1.0, -gExp);
            if (gs.kind == R1Geom::PulseB4 || gs.kind == R1Geom::PulseB5) {
                ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dL, &nLif1), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dL, &nLif2), OGMR_STATUS_OK);
                OgmrChannelDesc e0{nIn1,  nLif1,   OGMR_EXIT_KIND_NONE, 1.0,   0.0};
                OgmrChannelDesc e1{nIn2,  nLif2,   OGMR_EXIT_KIND_NONE, 1.0,   0.0};
                OgmrChannelDesc e2{nLif1, nRouter, OGMR_EXIT_KIND_NONE, 1.0,   0.0};
                OgmrChannelDesc e3{nLif2, nRouter, OGMR_EXIT_KIND_NONE, tailW, 0.0};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e3), OGMR_STATUS_OK);
            } else if (gs.kind == R1Geom::ContOverlapB4) {
                OgmrChannelDesc e0{nIn1, nRouter, OGMR_EXIT_KIND_NONE, 1.0,   0.0};
                OgmrChannelDesc e1{nIn2, nRouter, OGMR_EXIT_KIND_NONE, tailW, 0.0};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
            } else {
                ASSERT_EQ(ogmrGraphBuilderAddNode(gb, &dL, &nLif2), OGMR_STATUS_OK);
                OgmrChannelDesc e0{nIn1,  nRouter, OGMR_EXIT_KIND_NONE, 1.0,   0.0};
                OgmrChannelDesc e1{nIn2,  nLif2,   OGMR_EXIT_KIND_NONE, 1.0,   0.0};
                OgmrChannelDesc e2{nLif2, nRouter, OGMR_EXIT_KIND_NONE, tailW, 0.0};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e1), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &e2), OGMR_STATUS_OK);
            }
            OgmrChannelDesc ePipe{nRouter, nLif3, OGMR_EXIT_KIND_NONE, 1.0, gs.pipeBw};
            OgmrChannelDesc eOut{nLif3,    nOut,  OGMR_EXIT_KIND_NONE, 1.0, 0.0};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &ePipe), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &eOut), OGMR_STATUS_OK);

            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gb);

            struct SparseTailWorld {
                OgmrConceptId cOut;
                int inIdx = 0;
                uint32_t mergeCalls = 0u;
                uint32_t outSteps = 0u;
                uint32_t outPulseSteps = 0u;
                uint32_t diagCount = 0u;
                double outDt = -1.0;
                double outBudget = 0.0;
                double outConsumed = 0.0;
                std::string outInLocus;
            } w{cOut};

            AdapterCallbacks cbs{};
            cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                auto& sw = *static_cast<SparseTailWorld*>(ud);
                const std::string loc = (sw.inIdx++ == 0) ? "in1" : "in2";
                EXPECT_EQ(ogmrInChannelContextSetOutLocus(ictx, bvStr(loc)), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrInChannelContextSupply(ictx, 4.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
            };
            cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
                auto& sw = *static_cast<SparseTailWorld*>(ud);
                if (info->conceptId == sw.cOut) {
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 12.0), OGMR_STATUS_OK);
                }
            };
            cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                auto& sw = *static_cast<SparseTailWorld*>(ud);
                if (info->conceptId == sw.cOut) {
                    ++sw.outPulseSteps;
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                } else {
                    EXPECT_EQ(octx, nullptr);
                }
            };
            cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                auto& sw = *static_cast<SparseTailWorld*>(ud);
                if (info->conceptId == sw.cOut) {
                    ++sw.outSteps;
                    sw.outDt = info->dTau;
                    sw.outBudget = info->budget;
                    sw.outConsumed += info->budget;
                    sw.outInLocus = strFromView(info->inLocus);
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                } else {
                    EXPECT_EQ(octx, nullptr);
                }
            };
            cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            cbs.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink sink) -> OgmrBool {
                auto& sw = *static_cast<SparseTailWorld*>(ud);
                ++sw.mergeCalls;
                const std::string tag = "merge_" + std::to_string(sw.mergeCalls);
                EXPECT_EQ(ogmrLocusSinkWrite(sink, bvStr(tag)), OGMR_STATUS_OK);
                return OGMR_TRUE;
            };
            cbs.diagnostic = [](void* ud, const OgmrDiagnostic*) {
                ++static_cast<SparseTailWorld*>(ud)->diagCount;
            };
            ScopedAdapter adp(makeAdapter(ctx, cbs));

            OgmrExecutionDesc edesc{{nullptr, 0u}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);

            // Tick 1 (dt = 4.0): dominant flow always delivers exact timing/budget and locus "merge_1".
            ASSERT_EQ(ogmrExecutionStep(exec, 4.0, &w), OGMR_STATUS_OK);
            EXPECT_TRUE(exec->isLedgerBalanced(1e-12));
            EXPECT_EQ(w.outPulseSteps, 0u);
            EXPECT_EQ(w.outSteps, 1u);
            if (gs.exactDt) {
                EXPECT_DOUBLE_EQ(w.outDt, gs.expectedDt);
            } else {
                EXPECT_NEAR(w.outDt, gs.expectedDt, 1e-12);
            }
            EXPECT_DOUBLE_EQ(w.outBudget, 3.0);
            EXPECT_DOUBLE_EQ(w.outConsumed, 3.0);
            const uint32_t expectedTick1Merges = (gs.kind == R1Geom::ContPlusPulseB4) ? 2u : 1u;
            EXPECT_EQ(w.mergeCalls, expectedTick1Merges);
            EXPECT_EQ(w.outInLocus, "merge_1");
            EXPECT_EQ(w.diagCount, 0u);

            if (gExp <= gs.windowEdgeG) {
                // Within fixed-width token window (true gap <= 1015 bits): 1-tick exact completion!
                EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
                EXPECT_DOUBLE_EQ(exec->physicalHeld(0), 0.0);
            } else {
                // Beyond fixed-width token window (true gap > 1015 bits): conservative carry drains on Tick 2.
                EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
                EXPECT_GT(exec->physicalHeld(0), 0.0);
                ASSERT_EQ(ogmrExecutionStep(exec, 4.0, &w), OGMR_STATUS_OK);
                EXPECT_TRUE(exec->isLedgerBalanced(1e-12));
                EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
                EXPECT_DOUBLE_EQ(exec->physicalHeld(0), 0.0);
                EXPECT_EQ(w.outSteps, 1u);
                EXPECT_EQ(w.diagCount, 0u);
            }
            EXPECT_DOUBLE_EQ(exec->ledger[0].inflow.toDoubleNearest(), 8.0);
            EXPECT_DOUBLE_EQ(exec->ledger[0].absorbed.toDoubleNearest(), 3.0);
            EXPECT_NEAR(exec->ledger[0].unhandled.toDoubleNearest(), 5.0, 1e-12);

            ogmrExecutionRelease(exec);
            adp = ScopedAdapter{};
            ogmrGraphRelease(g);
            ogmrLexiconRelease(lex);
            ogmrContextRelease(ctx);
            EXPECT_EQ(alloc.live, 0u);
            EXPECT_EQ(alloc.violations, 0u);
        }
    }

    // Part B: Live Lean 4 differential oracle verification at the exact 1015-bit window boundary
    //         across all 4 R1 geometries (1-tick exact structural + numeric parity with Lean).
    std::string exePath;
    const bool haveOracle = requireOracleOrSkip(exePath);
    if (!haveOracle) return;

    std::string batchInput;
    std::vector<std::pair<FuzzCase, GeomSpec>> batchCases;
    for (const auto& gs : geoms) {
        FuzzCase fc{};
        fc.id = "r1_g" + std::to_string(gs.windowEdgeG) + "_" + gs.name;
        fc.nM = 1u; fc.nC = 1u;
        fc.concepts = {{{0u}, 0u}};
        fc.exactSubstep = true;
        fc.maxAct = 256u;
        fc.qEps = {0, 1};
        fc.inRule = {{4, 1}, 0u, BwLit::inf(), false, 1u, -1, -1};
        fc.outRules = {{0, BwLit::finite(12), false, {1, 1}, 1u, 0u, 0u, {0, 1}, -1, -1}};
        fc.actions = {{FuzzAction::Kind::Step, {4, 1}}};
        const BwLit pipeBw = BwLit::finite(static_cast<int64_t>(gs.pipeBw));

        if (gs.kind == R1Geom::PulseB4 || gs.kind == R1Geom::PulseB5) {
            fc.nodes = {
                {0u, -1, {0, 1}, {0, 1}}, // 0: IN_1
                {0u, -1, {0, 1}, {0, 1}}, // 1: IN_2
                {0u, -1, {3, 1}, {0, 1}}, // 2: LIF_1
                {0u, -1, {3, 1}, {0, 1}}, // 3: LIF_2
                {0u, -1, {0, 1}, {0, 1}}, // 4: Router
                {0u, -1, {3, 1}, {0, 1}}, // 5: LIF_3
                {0u,  0, {0, 1}, {0, 1}}  // 6: OUT
            };
            fc.edges = {
                {0u, 2u, -1, {1, 1},                  BwLit::zeroInf()},
                {1u, 3u, -1, {1, 1},                  BwLit::zeroInf()},
                {2u, 4u, -1, {1, 1},                  BwLit::zeroInf()},
                {3u, 4u, -1, {1, 1, -gs.windowEdgeG}, BwLit::zeroInf()},
                {4u, 5u, -1, {1, 1},                  pipeBw},
                {5u, 6u, -1, {1, 1},                  BwLit::zeroInf()}
            };
        } else if (gs.kind == R1Geom::ContOverlapB4) {
            fc.nodes = {
                {0u, -1, {0, 1}, {0, 1}}, // 0: IN_1
                {0u, -1, {0, 1}, {0, 1}}, // 1: IN_2
                {0u, -1, {0, 1}, {0, 1}}, // 2: Router
                {0u, -1, {3, 1}, {0, 1}}, // 3: LIF_3
                {0u,  0, {0, 1}, {0, 1}}  // 4: OUT
            };
            fc.edges = {
                {0u, 2u, -1, {1, 1},                  BwLit::zeroInf()},
                {1u, 2u, -1, {1, 1, -gs.windowEdgeG}, BwLit::zeroInf()},
                {2u, 3u, -1, {1, 1},                  pipeBw},
                {3u, 4u, -1, {1, 1},                  BwLit::zeroInf()}
            };
        } else {
            fc.nodes = {
                {0u, -1, {0, 1}, {0, 1}}, // 0: IN_1
                {0u, -1, {0, 1}, {0, 1}}, // 1: IN_2
                {0u, -1, {3, 1}, {0, 1}}, // 2: LIF_2
                {0u, -1, {0, 1}, {0, 1}}, // 3: Router
                {0u, -1, {3, 1}, {0, 1}}, // 4: LIF_3
                {0u,  0, {0, 1}, {0, 1}}  // 5: OUT
            };
            fc.edges = {
                {0u, 3u, -1, {1, 1},                  BwLit::zeroInf()},
                {1u, 2u, -1, {1, 1},                  BwLit::zeroInf()},
                {2u, 3u, -1, {1, 1, -gs.windowEdgeG}, BwLit::zeroInf()},
                {3u, 4u, -1, {1, 1},                  pipeBw},
                {4u, 5u, -1, {1, 1},                  BwLit::zeroInf()}
            };
        }
        batchInput += serializeCase(fc);
        batchCases.emplace_back(std::move(fc), gs);
    }

    std::string leanOut;
    ASSERT_TRUE(runLeanBatchOracle(exePath, batchInput, leanOut)) << "Lean oracle failed: " << exePath;
    const auto leanMap = parseLeanResults(leanOut);

    for (const auto& [fc, gs] : batchCases) {
        ASSERT_EQ(leanMap.count(fc.id), 1u) << fc.id;
        const EvalResult& L = leanMap.at(fc.id);
        ASSERT_EQ(L.kind, "OK") << fc.id << " err=" << L.parseError;

        AuditAllocator mem;
        const EvalResult N = runNativeCase(fc, mem);
        EXPECT_EQ(mem.live, 0u) << fc.id;
        EXPECT_EQ(mem.violations, 0u) << fc.id;
        ASSERT_EQ(N.kind, "OK") << fc.id;
        EXPECT_EQ(N.status, 0u) << fc.id;
        EXPECT_EQ(L.status, 0u) << fc.id;
        EXPECT_EQ(N.diags, 0u) << fc.id;
        EXPECT_EQ(L.diags, 0u) << fc.id;
        EXPECT_TRUE(tracesMatchStructurally(N, L))
            << fc.id << "\nN=" << formatTrace(N.events) << "\nL=" << formatTrace(L.events);
        expectTracesNear(N, L, 1e-12, fc.id);

        uint32_t outStreamCountN = 0u, outStreamCountL = 0u;
        for (const auto& ev : N.events) {
            if (ev.kind == TraceKind::SS && ev.dir == 'O') {
                ++outStreamCountN;
                if (gs.exactDt) EXPECT_DOUBLE_EQ(ev.dt, gs.expectedDt) << fc.id;
                else            EXPECT_NEAR(ev.dt, gs.expectedDt, 1e-12) << fc.id;
                EXPECT_DOUBLE_EQ(ev.val, 3.0) << fc.id;
            }
        }
        for (const auto& ev : L.events) {
            if (ev.kind == TraceKind::SS && ev.dir == 'O') {
                ++outStreamCountL;
                if (gs.kind == R1Geom::PulseB4) EXPECT_EQ(ev.rawDt, "1/4") << fc.id;
                EXPECT_DOUBLE_EQ(ev.val, 3.0) << fc.id;
            }
        }
        EXPECT_EQ(outStreamCountN, 1u) << fc.id;
        EXPECT_EQ(outStreamCountL, 1u) << fc.id;
        ASSERT_EQ(N.measures.size(), 1u) << fc.id;
        ASSERT_EQ(L.measures.size(), 1u) << fc.id;
        expectMeasureRowNear(N.measures[0], L.measures[0], 1e-12, fc.id);
    }
}

// 10. Runtime Invariants: POSIX Thread SIGPIPE Guard
#if !defined(_WIN32)
TEST(RuntimeInvariants, PosixSigPipeGuard) {
    sigset_t pipeSet{}, origMask{}, pend{};
    sigemptyset(&pipeSet); sigaddset(&pipeSet, SIGPIPE);
    ASSERT_EQ(pthread_sigmask(SIG_BLOCK, &pipeSet, &origMask), 0);
    consumePendingSigPipe(pipeSet);

    // 1. Unrelated SIGPIPE arriving during a clean scope (sawEpipe == false) remains pending.
    {
        ThreadSigPipeGuard guard;
        ASSERT_TRUE(guard.init());
        EXPECT_FALSE(guard.wasPendingBefore);
        ASSERT_EQ(pthread_kill(pthread_self(), SIGPIPE), 0);
    }
    ASSERT_EQ(sigpending(&pend), 0);
    EXPECT_EQ(sigismember(&pend, SIGPIPE), 1);

    // 2. Pre-existing pending SIGPIPE before guard init is preserved even when sawEpipe == true.
    {
        ThreadSigPipeGuard guard;
        ASSERT_TRUE(guard.init());
        EXPECT_TRUE(guard.wasPendingBefore);
        guard.sawEpipe = true;
    }
    ASSERT_EQ(sigpending(&pend), 0);
    EXPECT_EQ(sigismember(&pend, SIGPIPE), 1);
    consumePendingSigPipe(pipeSet);

    // 3. Clean entry plus real write() EPIPE consumes the generated SIGPIPE on destruction.
    {
        int fds[2] = {-1, -1};
        ASSERT_EQ(pipe(fds), 0);
        close(fds[0]);
        {
            ThreadSigPipeGuard guard;
            ASSERT_TRUE(guard.init());
            EXPECT_FALSE(guard.wasPendingBefore);
            const char b = 'x';
            const ssize_t nw = write(fds[1], &b, 1);
            EXPECT_EQ(nw, -1); EXPECT_EQ(errno, EPIPE);
            guard.sawEpipe = (nw < 0 && errno == EPIPE);
        }
        close(fds[1]);
        ASSERT_EQ(sigpending(&pend), 0);
        EXPECT_EQ(sigismember(&pend, SIGPIPE), 0);
    }
    consumePendingSigPipe(pipeSet);
    (void)pthread_sigmask(SIG_SETMASK, &origMask, nullptr);
}
#endif
