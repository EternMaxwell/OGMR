#pragma once

#include "alloc.hpp"
#include "ogmr/ogmr.h"

#include <algorithm>
#include <atomic>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <mutex>
#include <optional>
#include <string_view>
#include <utility>

namespace ogmr::detail {

static constexpr uint32_t kDefaultMaxActivationsPerStep = 65536u;
static constexpr double   kDefaultQuantumEpsilon        = 1e-9;

/* ========================================================================= */
/* Shared Tier 0 / Tier 1 / Tier 2 Scalar & Span Validation Predicates       */
/* ========================================================================= */

inline bool isValidBytesView(OgmrBytesView v) noexcept {
    return v.size == 0 || v.data != nullptr;
}

inline bool isValidUtf8(std::string_view s) noexcept {
    size_t i = 0;
    const size_t n = s.size();
    while (i < n) {
        const uint8_t b0 = static_cast<uint8_t>(s[i]);
        if (b0 <= 0x7Fu) {
            ++i;
            continue;
        }
        if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            if ((b1 & 0xC0u) != 0x80u) return false;
            i += 2u;
            continue;
        }
        if (b0 == 0xE0u) {
            if (i + 2u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            if (b1 < 0xA0u || b1 > 0xBFu || (b2 & 0xC0u) != 0x80u) return false;
            i += 3u;
            continue;
        }
        if ((b0 >= 0xE1u && b0 <= 0xECu) || (b0 >= 0xEEu && b0 <= 0xEFu)) {
            if (i + 2u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) return false;
            i += 3u;
            continue;
        }
        if (b0 == 0xEDu) {
            if (i + 2u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            if (b1 < 0x80u || b1 > 0x9Fu || (b2 & 0xC0u) != 0x80u) return false;
            i += 3u;
            continue;
        }
        if (b0 == 0xF0u) {
            if (i + 3u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            const uint8_t b3 = static_cast<uint8_t>(s[i + 3u]);
            if (b1 < 0x90u || b1 > 0xBFu || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return false;
            i += 4u;
            continue;
        }
        if (b0 >= 0xF1u && b0 <= 0xF3u) {
            if (i + 3u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            const uint8_t b3 = static_cast<uint8_t>(s[i + 3u]);
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return false;
            i += 4u;
            continue;
        }
        if (b0 == 0xF4u) {
            if (i + 3u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            const uint8_t b3 = static_cast<uint8_t>(s[i + 3u]);
            if (b1 < 0x80u || b1 > 0x8Fu || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return false;
            i += 4u;
            continue;
        }
        return false;
    }
    return true;
}

inline bool resolveNonEmptyStringView(OgmrStringView v, std::string_view& out) noexcept {
    if (v.length == OGMR_STRLEN) {
        if (!v.data) return false;
        const size_t n = std::strlen(v.data);
        if (n == 0) return false;
        const std::string_view sv{v.data, n};
        if (!isValidUtf8(sv)) return false;
        out = sv;
        return true;
    }
    if (v.length == 0 || !v.data) return false;
    const std::string_view sv{v.data, v.length};
    if (!isValidUtf8(sv)) return false;
    out = sv;
    return true;
}

inline bool resolveOptionalStringView(OgmrStringView v, std::string_view& out) noexcept {
    if (v.length == OGMR_STRLEN) {
        if (!v.data) return false;
        const size_t n = std::strlen(v.data);
        if (n == 0u) {
            out = {};
            return true;
        }
        const std::string_view sv{v.data, n};
        if (!isValidUtf8(sv)) return false;
        out = sv;
        return true;
    }
    if (v.length == 0u) {
        out = {};
        return true;
    }
    if (!v.data) return false;
    const std::string_view sv{v.data, v.length};
    if (!isValidUtf8(sv)) return false;
    out = sv;
    return true;
}

inline bool isValidRange(OgmrRange r) noexcept {
    if (std::isnan(r.min) || std::isnan(r.max)) return false;
    if (std::isinf(r.min) && r.min > 0.0) return false; // min == +inf
    if (std::isinf(r.max) && r.max < 0.0) return false; // max == -inf
    return r.min <= r.max;
}

inline double clampToRange(OgmrRange r, double v) noexcept {
    if (v < r.min) return r.min;
    if (v > r.max) return r.max;
    return v;
}

inline bool isValidConvEdgeParams(double rate, double loss) noexcept {
    return std::isfinite(rate) && rate > 0.0 &&
           std::isfinite(loss) && loss >= 0.0 && loss < 1.0;
}

inline bool isValidNodeBasic(double threshold, double leak) noexcept {
    return std::isfinite(threshold) && threshold >= 0.0 &&
           std::isfinite(leak) && leak >= 0.0;
}

inline bool isValidChannelWeight(double w) noexcept {
    return std::isfinite(w) && w >= 0.0 && w <= 1.0;
}

inline bool isValidInternalBandwidth(double b) noexcept {
    if (std::isnan(b)) return false;
    if (std::isinf(b)) return b > 0.0; // +INFINITY only
    return b > 0.0;
}

inline bool isValidAuthoringBandwidth(double b) noexcept {
    if (std::isnan(b)) return false;
    if (std::isinf(b)) return b > 0.0; // +INFINITY only
    return b >= 0.0;                   // 0.0 lowers to +INFINITY
}

inline double normalizeAuthoringBandwidth(double b) noexcept {
    return (b == 0.0) ? std::numeric_limits<double>::infinity() : b;
}

// UB-free raw 32-bit load for C ABI enums (avoids C++ -fsanitize=enum on out-of-range C values).
template <typename EnumT>
inline uint32_t loadRawEnumU32(const EnumT* ptr) noexcept {
    static_assert(sizeof(EnumT) == sizeof(uint32_t));
    uint32_t raw = 0;
    std::memcpy(&raw, ptr, sizeof(uint32_t));
    return raw;
}

inline bool isValidChannelExitRaw(OgmrConceptId fromConcept, uint32_t rawExitKind) noexcept {
    if (fromConcept == OGMR_CONCEPT_ID_NONE) {
        return rawExitKind == static_cast<uint32_t>(OGMR_EXIT_KIND_NONE);
    }
    return rawExitKind == static_cast<uint32_t>(OGMR_EXIT_KIND_FLOW) ||
           rawExitKind == static_cast<uint32_t>(OGMR_EXIT_KIND_MATCH) ||
           rawExitKind == static_cast<uint32_t>(OGMR_EXIT_KIND_REST);
}

inline bool isValidChannelExit(OgmrConceptId fromConcept, OgmrExitKind exitKind) noexcept {
    return isValidChannelExitRaw(fromConcept, loadRawEnumU32(&exitKind));
}

inline bool isValidStepModeRaw(uint32_t rawMode) noexcept {
    return rawMode == static_cast<uint32_t>(OGMR_STEP_MODE_FIXED) ||
           rawMode == static_cast<uint32_t>(OGMR_STEP_MODE_EXACT_SUBSTEP);
}

inline bool isInfPositive(double x) noexcept {
    return std::isinf(x) && x > 0.0;
}

inline double clampNonneg(double x) noexcept {
    return (x > 0.0) ? x : 0.0;
}

inline double clampFinite(double x, double lo, double hi) noexcept {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

// Normalized 159-bit (triple-double) significand + int64_t exponent for overflow-/underflow-free
// conversion arbitrage checks, canonical APSP comparison, topological bandwidth solving, and
// exact multi-hop reconvergent hot-path allocation.
// Invariant for finite positive values: hi in [0.5, 1.0), value == (hi + lo + lo2) * 2^exp2.
struct ScaledPos {
    double hi = 0.0;
    double lo = 0.0;
    double lo2 = 0.0;
    int64_t exp2 = 0;
    bool isInf = false;

    static constexpr ScaledPos zero() noexcept { return {0.0, 0.0, 0.0, 0, false}; }
    static constexpr ScaledPos one() noexcept { return {0.5, 0.0, 0.0, 1, false}; }
    static constexpr ScaledPos inf() noexcept { return {0.0, 0.0, 0.0, 0, true}; }

    bool isZero() const noexcept { return !isInf && !(hi > 0.0); }
    bool isFinitePos() const noexcept { return !isInf && (hi > 0.0); }

    // 128-bit two's-complement exact exponent helper: eliminates signed int64_t
    // exponent overflow/underflow UB across [INT64_MIN, INT64_MAX] in every arithmetic primitive.
    struct WideExp {
        int64_t hi = 0;
        uint64_t lo = 0;

        static constexpr WideExp fromI64(int64_t x) noexcept {
            return {x < 0 ? -1 : 0, static_cast<uint64_t>(x)};
        }
        static constexpr WideExp add(WideExp a, WideExp b) noexcept {
            const uint64_t newLo = a.lo + b.lo;
            const int64_t carry = (newLo < a.lo) ? 1 : 0;
            return {a.hi + b.hi + carry, newLo};
        }
        static constexpr WideExp sub(WideExp a, WideExp b) noexcept {
            const uint64_t newLo = a.lo - b.lo;
            const int64_t borrow = (a.lo < b.lo) ? 1 : 0;
            return {a.hi - b.hi - borrow, newLo};
        }
        static constexpr WideExp addI64(WideExp a, int64_t d) noexcept {
            return add(a, fromI64(d));
        }
        static constexpr int cmp(WideExp a, WideExp b) noexcept {
            if (a.hi != b.hi) return (a.hi < b.hi) ? -1 : 1;
            if (a.lo != b.lo) return (a.lo < b.lo) ? -1 : 1;
            return 0;
        }
        static constexpr uint64_t diffSat(WideExp a, WideExp b) noexcept {
            const uint64_t dLo = a.lo - b.lo;
            const int64_t borrow = (a.lo < b.lo) ? 1 : 0;
            const int64_t dHi = a.hi - b.hi - borrow;
            if (dHi < 0) return 0u;
            if (dHi > 0) return UINT64_MAX;
            return dLo;
        }
        static constexpr int toI64Range(WideExp w, int64_t& out) noexcept {
            constexpr uint64_t kMaxPos = static_cast<uint64_t>(INT64_MAX);
            constexpr uint64_t kMinNeg = 0x8000000000000000ull;
            if (w.hi > 0 || (w.hi == 0 && w.lo > kMaxPos)) return 1;
            if (w.hi < -1 || (w.hi == -1 && w.lo < kMinNeg)) return -1;
            out = static_cast<int64_t>(w.lo);
            return 0;
        }
    };

    static ScaledPos normalize3Wide(double h, double l, double l2, WideExp e, bool roundUp = false) noexcept {
        double buf[4];
        size_t len = 0u;
        if (h != 0.0) growExp8(buf, len, h);
        if (l != 0.0) growExp8(buf, len, l);
        if (l2 != 0.0) growExp8(buf, len, l2);
        compressExp8(buf, len);
        if (len == 0u || !(buf[len - 1u] > 0.0)) return zero();
        const double top = buf[len - 1u];
        if (!std::isfinite(top)) return inf();
        int sh = 0;
        const double mHi = std::frexp(top, &sh);
        auto scaleLimb = [&](double v) noexcept -> double {
            if (v == 0.0) return 0.0;
            double s = std::ldexp(v, -sh);
            if (!roundUp && std::ldexp(s, sh) > v) {
                s = std::nextafter(s, -std::numeric_limits<double>::infinity());
            } else if (roundUp && std::ldexp(s, sh) < v) {
                s = std::nextafter(s, std::numeric_limits<double>::infinity());
            }
            return s;
        };
        const double mLo  = (len >= 2u) ? scaleLimb(buf[len - 2u]) : 0.0;
        const double mLo2 = (len >= 3u) ? scaleLimb(buf[len - 3u]) : 0.0;
        int64_t finalE = 0;
        const int rc = WideExp::toI64Range(WideExp::addI64(e, sh), finalE);
        if (rc > 0) return inf();
        if (rc < 0) return roundUp ? ScaledPos{0.5, 0.0, 0.0, INT64_MIN, false} : zero();
        return ScaledPos{mHi, mLo, mLo2, finalE, false};
    }

    static ScaledPos normalizeWide(double h, double l, WideExp e, bool roundUp = false) noexcept {
        return normalize3Wide(h, l, 0.0, e, roundUp);
    }

    static ScaledPos normalize(double h, double l, int64_t e, bool roundUp = false) noexcept {
        return normalize3Wide(h, l, 0.0, WideExp::fromI64(e), roundUp);
    }

    static ScaledPos normalize3(double h, double l, double l2, int64_t e, bool roundUp = false) noexcept {
        return normalize3Wide(h, l, l2, WideExp::fromI64(e), roundUp);
    }

    // Exact Shewchuk non-overlapping stack-only expansion helpers (<= 8 doubles, zero heap).
    static void growExp8(double* e, size_t& len, double x) noexcept {
        if (x == 0.0) return;
        double q = x;
        size_t out = 0u;
        for (size_t i = 0u; i < len; ++i) {
            const double ei = e[i];
            const double s = q + ei;
            const double bv = s - q;
            const double h = (q - (s - bv)) + (ei - bv);
            q = s;
            if (h != 0.0) e[out++] = h;
        }
        if (q != 0.0) e[out++] = q;
        len = out;
    }

    static void compressExp8(double* e, size_t& len) noexcept {
        if (len <= 1u) return;
        size_t bottom = len - 1u;
        double q = e[bottom];
        for (size_t i = bottom; i-- > 0u;) {
            const double ei = e[i];
            const double s = q + ei;
            const double bv = s - q;
            const double h = (q - (s - bv)) + (ei - bv);
            if (h != 0.0) {
                e[bottom--] = s;
                q = h;
            } else {
                q = s;
            }
        }
        e[bottom] = q;
        size_t top = 0u;
        q = e[bottom];
        for (size_t i = bottom + 1u; i < len; ++i) {
            const double ei = e[i];
            const double s = q + ei;
            const double bv = s - q;
            const double h = (q - (s - bv)) + (ei - bv);
            if (h != 0.0) e[top++] = h;
            q = s;
        }
        if (q != 0.0) e[top++] = q;
        len = top;
    }

    // Materialize a compressed Shewchuk expansion into a strictly directed 159-bit (3-limb) ScaledPos:
    // roundUp == false -> guaranteed <= exact sum; roundUp == true -> guaranteed >= exact sum;
    // bit-exact whenever the exact sum fits in <= 3 non-overlapping doubles with zero extra tail
    // (including sparse two-limb values down to -1015 bits relative to hi).
    static ScaledPos fromCompressedExpWide(const double* e, size_t len, WideExp baseExp,
                                           int extraTailSign, bool roundUp) noexcept {
        if (len == 0u) {
            if (roundUp && extraTailSign > 0) {
                return normalize3Wide(0.5, 0.0, 0.0, WideExp::addI64(baseExp, -1010), true);
            }
            return zero();
        }
        const double h = e[len - 1u];
        if (!(h > 0.0)) return zero();
        const double l = (len >= 2u) ? e[len - 2u] : 0.0;
        double l2 = (len >= 3u) ? e[len - 3u] : 0.0;
        const bool hasTail4 = (len >= 4u);
        const double t4 = hasTail4 ? e[len - 4u] : 0.0;
        if (!roundUp) {
            if (hasTail4 && t4 < 0.0) {
                const double x2 = l2 + t4;
                l2 = std::nextafter(std::nextafter(x2, -std::numeric_limits<double>::infinity()),
                                    -std::numeric_limits<double>::infinity());
            }
            if (extraTailSign < 0) {
                const double epsTiny = std::ldexp(1.0, -1010);
                if (l2 == 0.0) {
                    l2 = -epsTiny;
                } else {
                    const double d = l2 - epsTiny;
                    l2 = (d == l2) ? std::nextafter(l2, -std::numeric_limits<double>::infinity())
                                   : std::nextafter(d, -std::numeric_limits<double>::infinity());
                }
            }
        } else {
            if (hasTail4 && t4 > 0.0) {
                const double x2 = l2 + t4;
                l2 = std::nextafter(std::nextafter(x2, std::numeric_limits<double>::infinity()),
                                    std::numeric_limits<double>::infinity());
            }
            if (extraTailSign > 0) {
                const double epsTiny = std::ldexp(1.0, -1010);
                if (l2 == 0.0) {
                    l2 = epsTiny;
                } else {
                    const double d = l2 + epsTiny;
                    l2 = (d == l2) ? std::nextafter(l2, std::numeric_limits<double>::infinity())
                                   : std::nextafter(d, std::numeric_limits<double>::infinity());
                }
            }
        }
        return normalize3Wide(h, l, l2, baseExp, roundUp);
    }

    struct ScaledTD;

    // Zero-heap 48-limb exact Shewchuk non-overlapping accumulator (1,400-bit active window)
    // with explicit scale-aware conservative upper bounds (`droppedPosUp`, `droppedNegUp`) for every discarded
    // signed term in the absolute exponent frame. For any nonnegative target V = W + E_+ - E_-:
    //   max(0, down(W) - droppedNegUp) <= V <= up(max(W, 0)) + droppedPosUp
    // unconditionally across arbitrary cancellation depths and exponent scales.
    struct ShewchukPosAcc {
        static constexpr size_t kCap = 48u;
        static constexpr size_t kKeep = 36u;
        static constexpr int kTopMargin = 500;
        static constexpr int kMinShift = -900;

        struct DroppedBound {
            double hi = 0.0;
            double lo = 0.0;
            double lo2 = 0.0;
            int64_t exp2 = 0;
            bool isInf = false;
            bool isZero() const noexcept { return !isInf && !(hi > 0.0); }
        };

        double buf[kCap]{};
        size_t len = 0u;
        bool initialized = false;
        bool isInf = false;
        WideExp baseE{};
        DroppedBound droppedPosUp{};
        DroppedBound droppedNegUp{};

        static ScaledPos toSP(const DroppedBound& d) noexcept {
            return ScaledPos{d.hi, d.lo, d.lo2, d.exp2, d.isInf};
        }
        static DroppedBound fromSP(const ScaledPos& s) noexcept {
            return DroppedBound{s.hi, s.lo, s.lo2, s.exp2, s.isInf};
        }

        void recordDroppedScaledPos(const ScaledPos& magUp, bool isNeg) noexcept {
            if (magUp.isZero()) return;
            if (!isNeg) {
                droppedPosUp = fromSP(toSP(droppedPosUp).addUp(magUp));
            } else {
                droppedNegUp = fromSP(toSP(droppedNegUp).addUp(magUp));
            }
        }

        void recordDroppedRawWide(double v, WideExp expOffset) noexcept {
            if (v == 0.0) return;
            const bool isNeg = (v < 0.0);
            const double absV = isNeg ? -v : v;
            int se = 0;
            const double fm = std::frexp(absV, &se);
            const ScaledPos magUp = normalizeWide(fm, 0.0, WideExp::addI64(expOffset, se), true);
            recordDroppedScaledPos(magUp, isNeg);
        }

        void initAtMaxExp(int64_t maxExp) noexcept {
            baseE = WideExp::addI64(WideExp::fromI64(maxExp), -kTopMargin);
            initialized = true;
        }

        void recenterUp(WideExp newBaseE) noexcept {
            const uint64_t shift = WideExp::diffSat(newBaseE, baseE);
            if (shift == 0u) return;
            compressExp8(buf, len);
            if (shift > static_cast<uint64_t>(kTopMargin - kMinShift)) {
                for (size_t i = 0u; i < len; ++i) {
                    recordDroppedRawWide(buf[i], baseE);
                }
                len = 0u;
                baseE = newBaseE;
                return;
            }
            const int negSh = -static_cast<int>(shift);
            size_t out = 0u;
            for (size_t i = 0u; i < len; ++i) {
                int se = 0;
                const double fm = std::frexp(buf[i], &se);
                const int newSe = se + negSh;
                if (newSe < kMinShift) {
                    recordDroppedRawWide(buf[i], baseE);
                } else {
                    buf[out++] = std::ldexp(fm, newSe);
                }
            }
            len = out;
            baseE = newBaseE;
        }

        void pushRawWide(double m, WideExp e) noexcept {
            if (m == 0.0 || isInf) return;
            int sm = 0;
            const double fm = std::frexp(m, &sm);
            const WideExp termE = WideExp::addI64(e, sm);
            if (!initialized) {
                baseE = WideExp::addI64(termE, -kTopMargin);
                initialized = true;
            } else {
                const WideExp topCap = WideExp::addI64(baseE, kTopMargin);
                if (WideExp::cmp(termE, topCap) > 0) {
                    recenterUp(WideExp::addI64(termE, -kTopMargin));
                }
            }
            const WideExp diff = WideExp::sub(termE, baseE);
            int64_t sh = 0;
            const int rc = WideExp::toI64Range(diff, sh);
            if (rc < 0 || sh < kMinShift) {
                recordDroppedRawWide(m, e);
                return;
            }
            const double scaled = std::ldexp(fm, static_cast<int>(sh));
            if (len + 1u >= kCap) {
                compressExp8(buf, len);
                if (len + 1u >= kCap) {
                    const size_t drop = len - kKeep;
                    if (drop > 0u) {
                        for (size_t i = 0u; i < drop; ++i) {
                            recordDroppedRawWide(buf[i], baseE);
                        }
                        for (size_t k = 0u; k < kKeep; ++k) buf[k] = buf[k + drop];
                        len = kKeep;
                    }
                }
            }
            growExp8(buf, len, scaled);
        }

        void pushRaw(double m, int64_t e) noexcept {
            pushRawWide(m, WideExp::fromI64(e));
        }

        void clear() noexcept {
            len = 0u;
            initialized = false;
            isInf = false;
            baseE = WideExp{};
            droppedPosUp = DroppedBound{};
            droppedNegUp = DroppedBound{};
        }

        void add(const ScaledPos& v) noexcept {
            if (v.isInf) { isInf = true; return; }
            if (v.isZero() || isInf) return;
            if (initialized && WideExp::cmp(WideExp::fromI64(v.exp2), WideExp::addI64(baseE, kMinShift)) < 0) {
                recordDroppedScaledPos(v, false);
                return;
            }
            pushRaw(v.hi, v.exp2);
            if (v.lo != 0.0) pushRaw(v.lo, v.exp2);
            if (v.lo2 != 0.0) pushRaw(v.lo2, v.exp2);
        }

        // Exact signed subtraction: subtracts v bit-for-bit within the active 1,400-bit window
        // and accumulates an absolute-frame conservative upper bound in `droppedNegUp` for any out-of-window term.
        void sub(const ScaledPos& v) noexcept {
            if (v.isInf) { clear(); return; }
            if (v.isZero() || isInf) return;
            if (initialized && WideExp::cmp(WideExp::fromI64(v.exp2), WideExp::addI64(baseE, kMinShift)) < 0) {
                recordDroppedScaledPos(v, true);
                return;
            }
            pushRaw(-v.hi, v.exp2);
            if (v.lo != 0.0) pushRaw(-v.lo, v.exp2);
            if (v.lo2 != 0.0) pushRaw(-v.lo2, v.exp2);
            compressExp8(buf, len);
            if (len == 0u && droppedPosUp.isZero() && droppedNegUp.isZero()) initialized = false;
        }

        // Exact 48-limb accumulator addition: adds `o` bit-for-bit within the
        // 1,400-bit active window while preserving `o`'s dropped-term bounds.
        void addAcc(const ShewchukPosAcc& o) noexcept {
            if (o.isInf) { isInf = true; return; }
            if (isInf) return;
            for (size_t i = 0u; i < o.len; ++i) {
                if (o.buf[i] != 0.0) pushRawWide(o.buf[i], o.baseE);
            }
            if (!o.droppedPosUp.isZero()) recordDroppedScaledPos(toSP(o.droppedPosUp), false);
            if (!o.droppedNegUp.isZero()) recordDroppedScaledPos(toSP(o.droppedNegUp), true);
        }

        bool hasAnyState() const noexcept {
            return isInf || len > 0u || !droppedPosUp.isZero() || !droppedNegUp.isZero();
        }

        // Exact 48-limb accumulator subtraction: subtracts `o` bit-for-bit within the
        // 1,400-bit active window while conservatively inverting `o`'s dropped-term bounds.
        void subAcc(const ShewchukPosAcc& o) noexcept {
            if (o.isInf) { clear(); return; }
            if (isInf) return;
            for (size_t i = 0u; i < o.len; ++i) {
                if (o.buf[i] != 0.0) pushRawWide(-o.buf[i], o.baseE);
            }
            if (!o.droppedPosUp.isZero()) recordDroppedScaledPos(toSP(o.droppedPosUp), true);
            if (!o.droppedNegUp.isZero()) recordDroppedScaledPos(toSP(o.droppedNegUp), false);
            compressExp8(buf, len);
            if (len == 0u && droppedPosUp.isZero() && droppedNegUp.isZero()) initialized = false;
        }

        // Exact underflow-/overflow-free 9-term TwoProd accumulation of +(a * b) or -(a * b).
        void pushExactTermProd(double u, double v, WideExp baseProdExp, bool negate) noexcept {
            if (u == 0.0 || v == 0.0 || isInf) return;
            int su = 0, sv = 0;
            const double fu = std::frexp(u, &su);
            const double fv = std::frexp(v, &sv);
            const double p = fu * fv;
            const double e = std::fma(fu, fv, -p);
            const WideExp termExp = WideExp::addI64(baseProdExp, static_cast<int64_t>(su) + static_cast<int64_t>(sv));
            pushRawWide(negate ? -p : p, termExp);
            if (e != 0.0) pushRawWide(negate ? -e : e, termExp);
        }

        void addExactProd(const ScaledPos& a, const ScaledPos& b) noexcept {
            if (a.isZero() || b.isZero() || isInf) return;
            if (a.isInf || b.isInf) { isInf = true; return; }
            const WideExp pe = WideExp::add(WideExp::fromI64(a.exp2), WideExp::fromI64(b.exp2));
            const double as[3] = {a.hi, a.lo, a.lo2};
            const double bs[3] = {b.hi, b.lo, b.lo2};
            for (int i = 0; i < 3; ++i) {
                if (as[i] == 0.0) continue;
                for (int j = 0; j < 3; ++j) {
                    if (bs[j] != 0.0) pushExactTermProd(as[i], bs[j], pe, false);
                }
            }
        }

        void subExactProd(const ScaledPos& a, const ScaledPos& b) noexcept {
            if (a.isZero() || b.isZero() || isInf) return;
            if (a.isInf || b.isInf) { clear(); return; }
            const WideExp pe = WideExp::add(WideExp::fromI64(a.exp2), WideExp::fromI64(b.exp2));
            const double as[3] = {a.hi, a.lo, a.lo2};
            const double bs[3] = {b.hi, b.lo, b.lo2};
            for (int i = 0; i < 3; ++i) {
                if (as[i] == 0.0) continue;
                for (int j = 0; j < 3; ++j) {
                    if (bs[j] != 0.0) pushExactTermProd(as[i], bs[j], pe, true);
                }
            }
        }

        // Exact 3-term committed-state transition accumulation: adds (aOld + qIn - aNew) bit-for-bit
        // within the 1,400-bit window so intermediate downward 159-bit state additions (aNew = down(aOld + K))
        // reconcile their positive rounding residual automatically into persistent unhandled conservation.
        void addTransitionDiff(const ScaledPos& aOld, const ScaledPos& qIn, const ScaledPos& aNew) noexcept {
            if (aOld.isInf || qIn.isInf) { isInf = true; return; }
            if (isInf) return;
            if (!aOld.isZero()) add(aOld);
            if (!qIn.isZero())  add(qIn);
            if (!aNew.isZero()) sub(aNew);
        }

        ScaledPos finishWindowDirected(bool roundUp) noexcept {
            if (len == 0u) return zero();
            const double top = buf[len - 1u];
            if (!(top > 0.0)) return zero();
            if (!std::isfinite(top)) return inf();
            int shTop = 0;
            (void)std::frexp(top, &shTop);
            const WideExp resE = WideExp::addI64(baseE, shTop);
            double norm4[4];
            size_t nLen = 0u;
            int windowTailSign = 0;
            // Retain up to 4 non-overlapping limbs down to -1015 bits relative to top (normal IEEE-754 doubles),
            // preserving sparse two-/three-limb representations.
            if (len >= 4u) {
                const double t4 = buf[len - 4u];
                int s4 = 0;
                const double f4 = std::frexp(t4, &s4);
                if (s4 - shTop >= -1015) norm4[nLen++] = std::ldexp(f4, s4 - shTop);
                else windowTailSign = (t4 < 0.0) ? -1 : 1;
            }
            if (len >= 3u) {
                const double t3 = buf[len - 3u];
                int s3 = 0;
                const double f3 = std::frexp(t3, &s3);
                if (s3 - shTop >= -1015) norm4[nLen++] = std::ldexp(f3, s3 - shTop);
                else windowTailSign = (t3 < 0.0) ? -1 : 1;
            }
            if (len >= 2u) {
                const double t2 = buf[len - 2u];
                int s2 = 0;
                const double f2 = std::frexp(t2, &s2);
                if (s2 - shTop >= -1015) norm4[nLen++] = std::ldexp(f2, s2 - shTop);
                else windowTailSign = (t2 < 0.0) ? -1 : 1;
            }
            norm4[nLen++] = std::ldexp(top, -shTop);
            return fromCompressedExpWide(norm4, nLen, resE, windowTailSign, roundUp);
        }

        ScaledPos finishDirected(bool roundUp) noexcept {
            if (isInf) return inf();
            if (!initialized && droppedPosUp.isZero() && droppedNegUp.isZero()) return zero();
            compressExp8(buf, len);
            if (!roundUp) {
                if (droppedNegUp.isInf) return zero();
                if (len == 0u || !(buf[len - 1u] > 0.0)) return zero();
                const ScaledPos wDown = finishWindowDirected(false);
                if (droppedNegUp.isZero()) return wDown;
                return wDown.sub(toSP(droppedNegUp)).value_or(zero());
            } else {
                if (droppedPosUp.isInf) return inf();
                if (len == 0u || !(buf[len - 1u] > 0.0)) return toSP(droppedPosUp);
                const ScaledPos wUp = finishWindowDirected(true);
                if (droppedPosUp.isZero()) return wUp;
                return wUp.addUp(toSP(droppedPosUp));
            }
        }

        // Certified exact-zero check: returns true ONLY when no limbs and zero dropped terms remain.
        bool isExactZero() noexcept {
            if (isInf) return false;
            compressExp8(buf, len);
            return len == 0u && droppedPosUp.isZero() && droppedNegUp.isZero();
        }

        // Certified non-negativity check: returns true ONLY when W - droppedNegUp >= 0 (guaranteeing exact_sum >= 0).
        bool isNonNegativeCertified() noexcept {
            if (isInf) return true;
            if (!initialized && droppedPosUp.isZero() && droppedNegUp.isZero()) return true;
            compressExp8(buf, len);
            if (droppedNegUp.isInf) return false;
            if (len == 0u) return droppedNegUp.isZero();
            if (buf[len - 1u] < 0.0) return false;
            if (droppedNegUp.isZero()) return true;
            const ScaledPos wDown = finishWindowDirected(false);
            return cmpExact(wDown, toSP(droppedNegUp)) >= 0;
        }

        // Extract 159-bit ScaledTD magnitude of the active window directly in 128-bit WideExp
        // WITHOUT narrowing to int64_t ScaledPos, so scale-cancelling residual divisions stay exact even
        // when intermediate residuals fall below INT64_MIN (e.g. common exponent E = INT64_MIN + 256).
        ScaledTD finishWindowTD(bool negate) const noexcept {
            if (len == 0u) return {0.0, 0.0, 0.0, {}};
            const double top = negate ? -buf[len - 1u] : buf[len - 1u];
            if (!(top > 0.0) || !std::isfinite(top)) return {0.0, 0.0, 0.0, {}};
            int shTop = 0;
            const double m0 = std::frexp(top, &shTop);
            const WideExp resE = WideExp::addI64(baseE, shTop);
            double m1 = 0.0, m2 = 0.0;
            if (len >= 2u) {
                const double v1 = negate ? -buf[len - 2u] : buf[len - 2u];
                int s1 = 0;
                const double f1 = std::frexp(v1, &s1);
                if (s1 - shTop >= -1015) m1 = std::ldexp(f1, s1 - shTop);
            }
            if (len >= 3u) {
                const double v2 = negate ? -buf[len - 3u] : buf[len - 3u];
                int s2 = 0;
                const double f2 = std::frexp(v2, &s2);
                if (s2 - shTop >= -1015) m2 = std::ldexp(f2, s2 - shTop);
            }
            return {m0, m1, m2, resE};
        }

        ScaledTD finishDirectedTD(bool roundUp) noexcept {
            if (isInf) return {0.0, 0.0, 0.0, {}};
            if (!initialized && droppedPosUp.isZero() && droppedNegUp.isZero()) return {0.0, 0.0, 0.0, {}};
            compressExp8(buf, len);
            if (!roundUp) {
                if (droppedNegUp.isInf) return {0.0, 0.0, 0.0, {}};
                if (len == 0u || !(buf[len - 1u] > 0.0)) return {0.0, 0.0, 0.0, {}};
                ScaledTD w = finishWindowTD(false);
                if (!droppedNegUp.isZero()) {
                    w = ScaledTD::sub(w, ScaledTD::fromScaledPos(toSP(droppedNegUp)));
                    if (!w.isPos()) return {0.0, 0.0, 0.0, {}};
                }
                return w;
            } else {
                if (droppedPosUp.isInf) return {0.0, 0.0, 0.0, {}};
                if (len == 0u || !(buf[len - 1u] > 0.0)) {
                    return droppedPosUp.isZero() ? ScaledTD{0.0, 0.0, 0.0, {}}
                                                 : ScaledTD::fromScaledPos(toSP(droppedPosUp));
                }
                ScaledTD w = finishWindowTD(false);
                if (!droppedPosUp.isZero()) {
                    w = ScaledTD::add(w, ScaledTD::fromScaledPos(toSP(droppedPosUp)));
                }
                return w;
            }
        }

        ScaledPos finishDown() noexcept { return finishDirected(false); }
        ScaledPos finishUp() noexcept { return finishDirected(true); }

        // Unified certified directed division of an unrounded multi-limb
        // Shewchuk accumulator by `den` (shared by both `ScaledPos::divDirected` and `ShewchukPosAcc::finishDivDown`).
        // Keeps all intermediate residuals and quotient corrections in 128-bit `WideExp` (`ScaledTD`) until
        // after scale-cancelling division by `den`, recovering exact representable 159-bit (3-limb) quotients
        // across the ENTIRE internal `int64_t` exponent range (including E = INT64_MIN + 256 and sparse offset -1015).
        static ScaledPos applySignedDelta3TD(const ScaledPos& q, bool isPos, const ScaledTD& dqTD) noexcept {
            if (!q.isFinitePos() || !dqTD.isPos()) return q;
            const WideExp qE = WideExp::fromI64(q.exp2);
            // Case 1: dqTD directly refines a sparse 3rd limb q.lo2 (even when dqTD.exp2 < INT64_MIN or
            // dqTD.exp2 < q.exp2 - 1015, e.g. a 2^-1062 residual correcting lo2 at 2^-1010 inside lo2's local frame).
            if (q.lo2 != 0.0) {
                int lo2Sh = 0;
                const double lo2M = std::frexp(q.lo2, &lo2Sh);
                const WideExp e2 = WideExp::addI64(qE, lo2Sh);
                int64_t rel = 0;
                if (WideExp::toI64Range(WideExp::sub(dqTD.exp2, e2), rel) == 0 && rel >= -60 && rel <= 53) {
                    const double dqNear = dqTD.a + dqTD.b;
                    const double deltaM = std::ldexp(isPos ? dqNear : -dqNear, static_cast<int>(rel));
                    const double newLo2 = std::ldexp(lo2M + deltaM, lo2Sh);
                    if (std::isfinite(newLo2)) {
                        return normalize3(q.hi, q.lo, newLo2, q.exp2, false);
                    }
                }
            }
            // Case 2: Sparse placement into lo / lo2 across [-1015, -107] without directed extraTailSign loss
            // and without requiring dqTD itself to fit in int64_t ScaledPos!
            if (WideExp::cmp(qE, dqTD.exp2) >= 0) {
                const uint64_t gap = WideExp::diffSat(qE, dqTD.exp2);
                if (gap >= 107u && gap <= 1015u) {
                    const double dqNear = dqTD.a + dqTD.b;
                    const double shifted = std::ldexp(isPos ? dqNear : -dqNear, -static_cast<int>(gap));
                    if (shifted != 0.0 && std::isfinite(shifted)) {
                        if (q.lo2 == 0.0) {
                            return normalize3(q.hi, q.lo, shifted, q.exp2, false);
                        }
                        double e[8];
                        size_t nLen = 0u;
                        growExp8(e, nLen, q.hi);
                        if (q.lo != 0.0) growExp8(e, nLen, q.lo);
                        growExp8(e, nLen, q.lo2);
                        growExp8(e, nLen, shifted);
                        compressExp8(e, nLen);
                        if (nLen > 0u && e[nLen - 1u] > 0.0) {
                            return normalize3(e[nLen - 1u], (nLen >= 2u) ? e[nLen - 2u] : 0.0,
                                              (nLen >= 3u) ? e[nLen - 3u] : 0.0, q.exp2, false);
                        }
                    }
                }
            }
            const ScaledPos dq = dqTD.toScaledPos();
            if (dq.isFinitePos()) {
                return isPos ? (q + dq) : q.sub(dq).value_or(zero());
            }
            const ScaledTD qTD = ScaledTD::fromScaledPos(q);
            const ScaledTD nextTD = isPos ? ScaledTD::add(qTD, dqTD) : ScaledTD::sub(qTD, dqTD);
            return nextTD.isPos() ? nextTD.toScaledPos() : zero();
        }

        ScaledPos finishDivDirected(const ScaledPos& den, bool roundUp) noexcept {
            if (isInf) return den.isInf ? zero() : inf();
            if (den.isZero()) return inf();
            if (den.isInf) return zero();
            if (den.isOneExact()) return finishDirected(roundUp);
            if (roundUp && droppedPosUp.isInf) return inf();
            if (!roundUp && droppedNegUp.isInf) return zero();

            compressExp8(buf, len);
            const ScaledTD numTD = finishDirectedTD(roundUp);
            if (!numTD.isPos()) return zero();

            const ScaledTD denTD = ScaledTD::fromScaledPos(den);
            ScaledPos q = ScaledTD::div(numTD, denTD).toScaledPosDirected(roundUp);
            if (q.isInf) return inf();

            auto certifyLe = [&](const ScaledPos& cand) noexcept -> bool {
                ShewchukPosAcc chk = *this;
                chk.subExactProd(cand, den);
                return chk.isNonNegativeCertified();
            };
            auto certifyGe = [&](const ScaledPos& cand) noexcept -> bool {
                if (isInf || droppedPosUp.isInf) return cand.isInf;
                ShewchukPosAcc chk{};
                chk.addExactProd(cand, den);
                for (size_t i = 0u; i < len; ++i) chk.pushRawWide(-buf[i], baseE);
                if (!droppedPosUp.isZero()) chk.sub(toSP(droppedPosUp));
                return chk.isNonNegativeCertified();
            };

            // 6-step signed-residual Newton refinement on `qEst` in 128-bit WideExp (`ScaledTD`)
            // so intermediate residuals cancel common exponent scaling cleanly across all int64_t exponents!
            ScaledPos qEst = q;
            bool exactZeroHit = false;
            for (int iter = 0; iter < 6 && qEst.isFinitePos(); ++iter) {
                ShewchukPosAcc res = *this;
                res.subExactProd(qEst, den);
                compressExp8(res.buf, res.len);
                if (res.len == 0u && res.droppedPosUp.isZero() && res.droppedNegUp.isZero()) {
                    exactZeroHit = true;
                    break;
                }
                if (res.len == 0u) break;
                const bool isPos = (res.buf[res.len - 1u] > 0.0);
                const ScaledTD magTD = res.finishWindowTD(!isPos);
                if (!magTD.isPos()) break;
                const ScaledTD dqTD = ScaledTD::div(magTD, denTD);
                if (!dqTD.isPos()) break;
                const ScaledPos qNext = applySignedDelta3TD(qEst, isPos, dqTD);
                if (!qNext.isFinitePos() || cmpExact(qNext, qEst) == 0) break;
                qEst = qNext;
            }
            if (exactZeroHit && qEst.isFinitePos()) {
                return qEst;
            }
            if (qEst.isFinitePos() && droppedPosUp.isZero() && droppedNegUp.isZero()) {
                q = qEst;
            } else if (qEst.isFinitePos()) {
                if (!roundUp && cmpExact(qEst, q) > 0 && certifyLe(qEst)) q = qEst;
                else if (roundUp && cmpExact(qEst, q) < 0 && certifyGe(qEst)) q = qEst;
            }

            if (!roundUp) {
                if (!certifyLe(q)) {
                    for (int iter = 0; iter < 4 && !certifyLe(q); ++iter) {
                        ShewchukPosAcc over{};
                        over.addExactProd(q, den);
                        for (size_t i = 0u; i < len; ++i) over.pushRawWide(-buf[i], baseE);
                        if (!droppedNegUp.isZero()) over.add(toSP(droppedNegUp));
                        const ScaledTD overTD = over.finishDirectedTD(true);
                        if (overTD.isPos()) {
                            const ScaledTD dqTD = ScaledTD::div(overTD, denTD);
                            const ScaledPos qNext = applySignedDelta3TD(q, false, dqTD);
                            if (qNext.isZero()) return zero();
                            if (cmpExact(qNext, q) < 0) { q = qNext; continue; }
                            const ScaledPos dqUp = dqTD.toScaledPosUp();
                            if (dqUp.isFinitePos()) {
                                const ScaledPos qNextSub = q.sub(dqUp).value_or(zero());
                                if (qNextSub.isZero()) return zero();
                                if (cmpExact(qNextSub, q) < 0) { q = qNextSub; continue; }
                            }
                        }
                        if (q.lo2 != 0.0) {
                            const ScaledPos qStep = normalize3(
                                q.hi, q.lo, std::nextafter(q.lo2, -std::numeric_limits<double>::infinity()), q.exp2, false);
                            if (qStep.isFinitePos() && cmpExact(qStep, q) < 0) { q = qStep; continue; }
                        }
                        q = normalize3(q.hi, q.lo, q.lo2 - std::ldexp(1.0, -156), q.exp2, false);
                        if (q.isZero()) return zero();
                    }
                    for (int shift : {-154, -148, -106, -90, -52}) {
                        if (certifyLe(q)) break;
                        q = normalize3(q.hi, q.lo, q.lo2 - std::ldexp(1.0, shift), q.exp2, false);
                        if (q.isZero()) return zero();
                    }
                }
                if (q.isFinitePos() && certifyLe(q)) {
                    for (int iter = 0; iter < 3; ++iter) {
                        ShewchukPosAcc remAcc = *this;
                        remAcc.subExactProd(q, den);
                        const ScaledTD remTD = remAcc.finishDirectedTD(false);
                        if (!remTD.isPos()) break;
                        const ScaledTD dqTD = ScaledTD::div(remTD, denTD);
                        const ScaledPos qCandS = applySignedDelta3TD(q, true, dqTD);
                        if (qCandS.isFinitePos() && cmpExact(qCandS, q) > 0 && certifyLe(qCandS)) { q = qCandS; continue; }
                        const ScaledPos qCandUp = q.addUp(dqTD.toScaledPosUp());
                        if (cmpExact(qCandUp, q) > 0 && certifyLe(qCandUp)) { q = qCandUp; continue; }
                        const ScaledPos qCandDn = q + dqTD.toScaledPosDown();
                        if (cmpExact(qCandDn, q) > 0 && certifyLe(qCandDn)) { q = qCandDn; continue; }
                        break;
                    }
                    if (q.lo2 != 0.0) {
                        for (int step = 0; step < 2; ++step) {
                            const ScaledPos nextLo2 = normalize3(
                                q.hi, q.lo, std::nextafter(q.lo2, std::numeric_limits<double>::infinity()), q.exp2, false);
                            if (cmpExact(nextLo2, q) > 0 && certifyLe(nextLo2)) q = nextLo2;
                            else break;
                        }
                    }
                    if (q.lo2 < 0.0) {
                        const ScaledPos snap2{q.hi, q.lo, 0.0, q.exp2, false};
                        if (cmpExact(snap2, q) > 0 && certifyLe(snap2)) q = snap2;
                    }
                    if (q.lo < 0.0 && q.lo2 == 0.0) {
                        const ScaledPos snap1{q.hi, 0.0, 0.0, q.exp2, false};
                        if (cmpExact(snap1, q) > 0 && certifyLe(snap1)) q = snap1;
                    }
                    for (int sh : {-157, -158, -105, -106}) {
                        const ScaledPos step = normalize3(q.hi, q.lo, q.lo2 + std::ldexp(1.0, sh), q.exp2, false);
                        if (cmpExact(step, q) > 0 && certifyLe(step)) q = step;
                    }
                }
                return q;
            }

            if (!certifyGe(q)) {
                for (int iter = 0; iter < 4 && !certifyGe(q); ++iter) {
                    ShewchukPosAcc def = *this;
                    def.subExactProd(q, den);
                    const ScaledTD defTD = def.finishDirectedTD(true);
                    if (defTD.isPos()) {
                        const ScaledTD dqTD = ScaledTD::div(defTD, denTD);
                        const ScaledPos qNext = applySignedDelta3TD(q, true, dqTD);
                        if (qNext.isFinitePos() && cmpExact(qNext, q) > 0) { q = qNext; continue; }
                        const ScaledPos dqUp = dqTD.toScaledPosUp();
                        if (dqUp.isFinitePos()) {
                            const ScaledPos qNextUp = q.addUp(dqUp);
                            if (cmpExact(qNextUp, q) > 0) { q = qNextUp; continue; }
                        }
                    }
                    if (q.lo2 != 0.0) {
                        const ScaledPos qStep = normalize3(
                            q.hi, q.lo, std::nextafter(q.lo2, std::numeric_limits<double>::infinity()), q.exp2, true);
                        if (qStep.isFinitePos() && cmpExact(qStep, q) > 0) { q = qStep; continue; }
                    }
                    q = normalize3(q.hi, q.lo, q.lo2 + std::ldexp(1.0, -156), q.exp2, true);
                }
                for (int shift : {-154, -148, -106, -90, -52}) {
                    if (certifyGe(q)) break;
                    q = normalize3(q.hi, q.lo, q.lo2 + std::ldexp(1.0, shift), q.exp2, true);
                }
            }
            if (q.isFinitePos() && certifyGe(q)) {
                for (int iter = 0; iter < 3; ++iter) {
                    ShewchukPosAcc surpAcc{};
                    surpAcc.addExactProd(q, den);
                    for (size_t i = 0u; i < len; ++i) surpAcc.pushRawWide(-buf[i], baseE);
                    if (!droppedPosUp.isZero()) surpAcc.sub(toSP(droppedPosUp));
                    const ScaledTD surpTD = surpAcc.finishDirectedTD(false);
                    if (!surpTD.isPos()) break;
                    const ScaledTD dqTD = ScaledTD::div(surpTD, denTD);
                    const ScaledPos qCandS = applySignedDelta3TD(q, false, dqTD);
                    if (qCandS.isFinitePos() && cmpExact(qCandS, q) < 0 && certifyGe(qCandS)) { q = qCandS; continue; }
                    const ScaledPos qCandUp = q.sub(dqTD.toScaledPosUp()).value_or(zero());
                    if (qCandUp.isFinitePos() && cmpExact(qCandUp, q) < 0 && certifyGe(qCandUp)) { q = qCandUp; continue; }
                    const ScaledPos qCandDn = q.sub(dqTD.toScaledPosDown()).value_or(zero());
                    if (qCandDn.isFinitePos() && cmpExact(qCandDn, q) < 0 && certifyGe(qCandDn)) { q = qCandDn; continue; }
                    break;
                }
                if (q.lo2 != 0.0) {
                    for (int step = 0; step < 2; ++step) {
                        const ScaledPos prevLo2 = normalize3(
                            q.hi, q.lo, std::nextafter(q.lo2, -std::numeric_limits<double>::infinity()), q.exp2, false);
                        if (prevLo2.isFinitePos() && cmpExact(prevLo2, q) < 0 && certifyGe(prevLo2)) q = prevLo2;
                        else break;
                    }
                }
                if (q.lo2 > 0.0) {
                    const ScaledPos snap2{q.hi, q.lo, 0.0, q.exp2, false};
                    if (cmpExact(snap2, q) < 0 && certifyGe(snap2)) q = snap2;
                }
                if (q.lo > 0.0 && q.lo2 == 0.0) {
                    const ScaledPos snap1{q.hi, 0.0, 0.0, q.exp2, false};
                    if (cmpExact(snap1, q) < 0 && certifyGe(snap1)) q = snap1;
                }
                for (int sh : {-157, -158, -105, -106}) {
                    const ScaledPos step = normalize3(q.hi, q.lo, q.lo2 - std::ldexp(1.0, sh), q.exp2, true);
                    if (step.isFinitePos() && cmpExact(step, q) < 0 && certifyGe(step)) q = step;
                }
            }
            return q;
        }

        ScaledPos finishDivDown(const ScaledPos& den) noexcept {
            return finishDivDirected(den, false);
        }
    };

    // Exact sign of (a1 * b1 - a2 * b2) in {-1, 0, +1} via zero-heap Shewchuk expansion.
    static int exactProdDiffSign(const ScaledPos& a1, const ScaledPos& b1,
                                 const ScaledPos& a2, const ScaledPos& b2) noexcept {
        const bool z1 = a1.isZero() || b1.isZero();
        const bool z2 = a2.isZero() || b2.isZero();
        if (z1 || z2) return (z1 == z2) ? 0 : (z1 ? -1 : 1);
        const WideExp e1 = WideExp::add(WideExp::fromI64(a1.exp2), WideExp::fromI64(b1.exp2));
        const WideExp e2 = WideExp::add(WideExp::fromI64(a2.exp2), WideExp::fromI64(b2.exp2));
        if (WideExp::cmp(e1, e2) > 0 && WideExp::diffSat(e1, e2) >= 3u) return 1;
        if (WideExp::cmp(e2, e1) > 0 && WideExp::diffSat(e2, e1) >= 3u) return -1;
        ShewchukPosAcc acc{};
        acc.addExactProd(a1, b1);
        acc.subExactProd(a2, b2);
        compressExp8(acc.buf, acc.len);
        if (acc.droppedPosUp.isZero() && acc.droppedNegUp.isZero()) {
            if (acc.len == 0u) return 0;
            return (acc.buf[acc.len - 1u] > 0.0) ? 1 : -1;
        }
        if (acc.len > 0u && acc.buf[acc.len - 1u] > 0.0) {
            const ScaledPos wDown = acc.finishWindowDirected(false);
            if (cmpExact(wDown, ShewchukPosAcc::toSP(acc.droppedNegUp)) > 0) return 1;
        } else if (acc.len > 0u && acc.buf[acc.len - 1u] < 0.0) {
            for (size_t i = 0u; i < acc.len; ++i) acc.buf[i] = -acc.buf[i];
            const ScaledPos absWDown = acc.finishWindowDirected(false);
            if (cmpExact(absWDown, ShewchukPosAcc::toSP(acc.droppedPosUp)) > 0) return -1;
        }
        return 0;
    }

    // Zero-heap, strictly permutation-invariant exact ordered summation into ShewchukPosAcc.
    // Uses a 64-element stack buffer fast path; for count > 64 uses caller-provided pre-reserved
    // scratch (`scratchCap >= count`) for guaranteed O(n log n) ascending sort with zero heap allocations.
    template <typename GetVal>
    static ShewchukPosAcc sumExactOrderedAcc(size_t count, GetVal&& getVal,
                                             ScaledPos* scratch = nullptr,
                                             size_t scratchCap = 0u) noexcept {
        ShewchukPosAcc acc{};
        if (count == 0u) return acc;
        constexpr size_t kStackCap = 64u;
        ScaledPos stackBuf[kStackCap];
        ScaledPos* buf = (count <= kStackCap) ? stackBuf
                       : ((scratch != nullptr && scratchCap >= count) ? scratch : nullptr);

        if (buf != nullptr) {
            size_t nPos = 0u;
            int64_t maxExp = INT64_MIN;
            for (size_t i = 0u; i < count; ++i) {
                const ScaledPos v = getVal(i);
                if (v.isInf) { acc.isInf = true; return acc; }
                if (v.isZero()) continue;
                if (nPos == 0u || v.exp2 > maxExp) maxExp = v.exp2;
                buf[nPos++] = v;
            }
            if (nPos == 0u) return acc;
            std::sort(buf, buf + nPos, [](const ScaledPos& a, const ScaledPos& b) noexcept {
                return cmpExact(a, b) < 0;
            });
            acc.initAtMaxExp(maxExp);
            for (size_t i = 0u; i < nPos; ++i) {
                acc.add(buf[i]);
            }
            return acc;
        }

        // Batched ascending fallback (only if an internal caller exceeds kStackCap without scratch).
        bool anyPos = false;
        int64_t maxExp = INT64_MIN;
        for (size_t i = 0u; i < count; ++i) {
            const ScaledPos v = getVal(i);
            if (v.isInf) { acc.isInf = true; return acc; }
            if (v.isZero()) continue;
            if (!anyPos || v.exp2 > maxExp) maxExp = v.exp2;
            anyPos = true;
        }
        if (!anyPos) return acc;

        acc.initAtMaxExp(maxExp);
        bool hasFloor = false;
        ScaledPos floorVal = zero();
        for (;;) {
            size_t batchLen = 0u;
            for (size_t i = 0u; i < count; ++i) {
                const ScaledPos v = getVal(i);
                if (v.isZero()) continue;
                if (hasFloor && cmpExact(v, floorVal) <= 0) continue;
                if (batchLen == kStackCap && cmpExact(v, stackBuf[kStackCap - 1u]) >= 0) continue;
                size_t pos = batchLen;
                while (pos > 0u && cmpExact(v, stackBuf[pos - 1u]) < 0) --pos;
                if (pos < batchLen && cmpExact(v, stackBuf[pos]) == 0) continue;
                const size_t shiftEnd = (batchLen < kStackCap) ? batchLen : (kStackCap - 1u);
                for (size_t k = shiftEnd; k > pos; --k) stackBuf[k] = stackBuf[k - 1u];
                stackBuf[pos] = v;
                if (batchLen < kStackCap) ++batchLen;
            }
            if (batchLen == 0u) break;
            size_t counts[kStackCap]{};
            for (size_t i = 0u; i < count; ++i) {
                const ScaledPos v = getVal(i);
                if (v.isZero()) continue;
                if (hasFloor && cmpExact(v, floorVal) <= 0) continue;
                if (cmpExact(v, stackBuf[batchLen - 1u]) > 0) continue;
                auto* it = std::lower_bound(stackBuf, stackBuf + batchLen, v,
                    [](const ScaledPos& a, const ScaledPos& b) noexcept { return cmpExact(a, b) < 0; });
                if (it != stackBuf + batchLen && cmpExact(*it, v) == 0) {
                    ++counts[static_cast<size_t>(it - stackBuf)];
                }
            }
            for (size_t b = 0u; b < batchLen; ++b) {
                for (size_t r = 0u; r < counts[b]; ++r) acc.add(stackBuf[b]);
            }
            floorVal = stackBuf[batchLen - 1u];
            hasFloor = true;
        }
        return acc;
    }

    template <typename GetVal>
    static ScaledPos sumExactOrderedDirected(size_t count, GetVal&& getVal, bool roundUp,
                                             ScaledPos* scratch = nullptr,
                                             size_t scratchCap = 0u) noexcept {
        return sumExactOrderedAcc(count, getVal, scratch, scratchCap).finishDirected(roundUp);
    }

    template <typename GetVal>
    static ScaledPos sumExactOrdered(size_t count, GetVal&& getVal,
                                     ScaledPos* scratch = nullptr,
                                     size_t scratchCap = 0u) noexcept {
        return sumExactOrderedDirected(count, getVal, false, scratch, scratchCap);
    }

    template <typename GetVal>
    static ScaledPos sumExactOrderedUp(size_t count, GetVal&& getVal,
                                       ScaledPos* scratch = nullptr,
                                       size_t scratchCap = 0u) noexcept {
        return sumExactOrderedDirected(count, getVal, true, scratch, scratchCap);
    }

    // Zero-heap, strictly permutation-invariant unrounded complement `pool - sum_i val_i`
    // in a 48-limb ShewchukPosAcc with scale-aware conservative dropped bounds (`droppedNegUp`), followed by
    // ONE single final downward materialization to 159-bit 3-limb ScaledPos.
    // Guarantees unconditionally across arbitrary cancellation depths: result <= pool - sum_i val_i.
    // Uses a 64-element stack buffer fast path; for count > 64 uses caller-provided scratch for O(n log n).
    template <typename GetVal>
    static ScaledPos subSumExactOrderedDown(const ScaledPos& pool, size_t count, GetVal&& getVal,
                                            ScaledPos* scratch = nullptr,
                                            size_t scratchCap = 0u) noexcept {
        if (pool.isZero()) return zero();
        if (pool.isInf) return inf();
        if (count == 0u) return pool;
        constexpr size_t kStackCap = 64u;
        ScaledPos stackBuf[kStackCap];
        ScaledPos* buf = (count <= kStackCap) ? stackBuf
                       : ((scratch != nullptr && scratchCap >= count) ? scratch : nullptr);

        if (buf != nullptr) {
            size_t nPos = 0u;
            int64_t maxExp = pool.exp2;
            for (size_t i = 0u; i < count; ++i) {
                const ScaledPos v = getVal(i);
                if (v.isInf) return zero();
                if (v.isZero()) continue;
                if (v.exp2 > maxExp) maxExp = v.exp2;
                buf[nPos++] = v;
            }
            if (nPos == 0u) return pool;
            std::sort(buf, buf + nPos, [](const ScaledPos& a, const ScaledPos& b) noexcept {
                return cmpExact(a, b) < 0;
            });
            ShewchukPosAcc acc{};
            acc.initAtMaxExp(maxExp);
            acc.add(pool);
            for (size_t i = 0u; i < nPos; ++i) {
                acc.sub(buf[i]);
            }
            return acc.finishDown();
        }

        // Batched ascending fallback (only if an internal caller exceeds kStackCap without scratch).
        int64_t maxExp = pool.exp2;
        for (size_t i = 0u; i < count; ++i) {
            const ScaledPos v = getVal(i);
            if (v.isInf) return zero();
            if (!v.isZero() && v.exp2 > maxExp) maxExp = v.exp2;
        }
        ShewchukPosAcc acc{};
        acc.initAtMaxExp(maxExp);
        acc.add(pool);
        bool hasFloor = false;
        ScaledPos floorVal = zero();
        for (;;) {
            size_t batchLen = 0u;
            for (size_t i = 0u; i < count; ++i) {
                const ScaledPos v = getVal(i);
                if (v.isZero()) continue;
                if (hasFloor && cmpExact(v, floorVal) <= 0) continue;
                if (batchLen == kStackCap && cmpExact(v, stackBuf[kStackCap - 1u]) >= 0) continue;
                size_t pos = batchLen;
                while (pos > 0u && cmpExact(v, stackBuf[pos - 1u]) < 0) --pos;
                if (pos < batchLen && cmpExact(v, stackBuf[pos]) == 0) continue;
                const size_t shiftEnd = (batchLen < kStackCap) ? batchLen : (kStackCap - 1u);
                for (size_t k = shiftEnd; k > pos; --k) stackBuf[k] = stackBuf[k - 1u];
                stackBuf[pos] = v;
                if (batchLen < kStackCap) ++batchLen;
            }
            if (batchLen == 0u) break;
            size_t counts[kStackCap]{};
            for (size_t i = 0u; i < count; ++i) {
                const ScaledPos v = getVal(i);
                if (v.isZero()) continue;
                if (hasFloor && cmpExact(v, floorVal) <= 0) continue;
                if (cmpExact(v, stackBuf[batchLen - 1u]) > 0) continue;
                auto* it = std::lower_bound(stackBuf, stackBuf + batchLen, v,
                    [](const ScaledPos& a, const ScaledPos& b) noexcept { return cmpExact(a, b) < 0; });
                if (it != stackBuf + batchLen && cmpExact(*it, v) == 0) {
                    ++counts[static_cast<size_t>(it - stackBuf)];
                }
            }
            for (size_t b = 0u; b < batchLen; ++b) {
                for (size_t r = 0u; r < counts[b]; ++r) acc.sub(stackBuf[b]);
            }
            floorVal = stackBuf[batchLen - 1u];
            hasFloor = true;
        }
        return acc.finishDown();
    }

    bool isOneExact() const noexcept {
        return !isInf && hi == 0.5 && lo == 0.0 && lo2 == 0.0 && exp2 == 1;
    }

    ScaledPos mulDirected(const ScaledPos& b, bool roundUp) const noexcept {
        if (isZero() || b.isZero()) return zero();
        if (isInf || b.isInf) return inf();
        // Exact multiplicative identity across arbitrary sparse multi-limb inputs.
        if (isOneExact()) return b;
        if (b.isOneExact()) return *this;
        ShewchukPosAcc acc{};
        acc.addExactProd(*this, b);
        return acc.finishDirected(roundUp);
    }

    static ScaledPos fromDouble(double x) noexcept {
        if (!(x > 0.0)) return zero();
        if (!std::isfinite(x)) return inf();
        int e = 0;
        const double m = std::frexp(x, &e);
        return ScaledPos{m, 0.0, 0.0, static_cast<int64_t>(e), false};
    }

    static ScaledPos oneMinusDouble(double x) noexcept {
        if (!(x > 0.0)) return one();
        if (x >= 1.0) return zero();
        const ScaledPos ax = fromDouble(x);
        const auto res = one().sub(ax);
        return res ? *res : zero();
    }

    ScaledPos operator*(const ScaledPos& b) const noexcept {
        return mulDirected(b, false);
    }

    // Strictly downward 159-bit product: NEVER exceeds exact (*this * b); exact for identity (* 1)
    // and for <= 3-double products within the 1,400-bit active Shewchuk window (sparse gaps down to -1015).
    ScaledPos mulDown(const ScaledPos& b) const noexcept { return mulDirected(b, false); }

    // Strictly upward 159-bit product: NEVER less than exact (*this * b); exact for identity (* 1)
    // and for <= 3-double products within the 1,400-bit active Shewchuk window (sparse gaps down to -1015).
    ScaledPos mulUp(const ScaledPos& b) const noexcept { return mulDirected(b, true); }

    // Exact multi-cluster dyadic sign & reduction engine:
    // Represents any sum of <= 12 exact binary64 terms m_i * 2^{e_i} (|m_i| in [0.5, 1.0)) across
    // the FULL [INT64_MIN, INT64_MAX] exponent domain with ZERO signed overflow, ZERO discarded magnitude,
    // and ZERO subnormal underflow.
    struct DyadicTerm {
        double m = 0.0;
        WideExp e{};
    };

    static void pushDyadicTermWide(DyadicTerm* terms, size_t& n, double v, WideExp baseE) noexcept {
        if (v == 0.0) return;
        int sh = 0;
        const double m = std::frexp(v, &sh);
        terms[n++] = {m, WideExp::addI64(baseE, sh)};
    }

    static void pushDyadicTerm(DyadicTerm* terms, size_t& n, double v, int64_t baseE) noexcept {
        pushDyadicTermWide(terms, n, v, WideExp::fromI64(baseE));
    }

    static int exactDyadicSign(DyadicTerm* terms, size_t n) noexcept {
        for (int iter = 0; iter < 16 && n > 0u; ++iter) {
            WideExp maxE = terms[0].e;
            for (size_t i = 1u; i < n; ++i) {
                if (WideExp::cmp(terms[i].e, maxE) > 0) maxE = terms[i].e;
            }
            double expBuf[24];
            size_t len = 0u;
            DyadicTerm tail[12];
            size_t tailN = 0u;
            WideExp maxTailE{};
            for (size_t i = 0u; i < n; ++i) {
                const uint64_t gap = WideExp::diffSat(maxE, terms[i].e);
                if (gap <= 1015u) {
                    growExp8(expBuf, len, std::ldexp(terms[i].m, -static_cast<int>(gap)));
                } else {
                    if (tailN == 0u || WideExp::cmp(terms[i].e, maxTailE) > 0) maxTailE = terms[i].e;
                    tail[tailN++] = terms[i];
                }
            }
            compressExp8(expBuf, len);
            if (len == 0u) {
                if (tailN == 0u) return 0;
                for (size_t i = 0u; i < tailN; ++i) terms[i] = tail[i];
                n = tailN;
                continue;
            }
            const double top = expBuf[len - 1u];
            if (tailN == 0u) return (top > 0.0) ? 1 : -1;
            int shTop = 0;
            (void)std::frexp(top, &shTop);
            const WideExp topE = WideExp::addI64(maxE, shTop);
            if (WideExp::cmp(topE, maxTailE) > 0 && WideExp::diffSat(topE, maxTailE) >= 8u) {
                return (top > 0.0) ? 1 : -1;
            }
            size_t nextN = 0u;
            for (size_t i = 0u; i < len && nextN < 12u; ++i) {
                pushDyadicTermWide(terms, nextN, expBuf[i], maxE);
            }
            for (size_t i = 0u; i < tailN && nextN < 12u; ++i) terms[nextN++] = tail[i];
            n = nextN;
        }
        return 0;
    }

    static ScaledPos fromDyadicTermsDirected(DyadicTerm* terms, size_t n, bool roundUp) noexcept {
        for (int iter = 0; iter < 16 && n > 0u; ++iter) {
            WideExp maxE = terms[0].e;
            for (size_t i = 1u; i < n; ++i) {
                if (WideExp::cmp(terms[i].e, maxE) > 0) maxE = terms[i].e;
            }
            double expBuf[24];
            size_t len = 0u;
            DyadicTerm tail[12];
            size_t tailN = 0u;
            WideExp maxTailE{};
            for (size_t i = 0u; i < n; ++i) {
                const uint64_t gap = WideExp::diffSat(maxE, terms[i].e);
                if (gap <= 1015u) {
                    growExp8(expBuf, len, std::ldexp(terms[i].m, -static_cast<int>(gap)));
                } else {
                    if (tailN == 0u || WideExp::cmp(terms[i].e, maxTailE) > 0) maxTailE = terms[i].e;
                    tail[tailN++] = terms[i];
                }
            }
            compressExp8(expBuf, len);
            if (len == 0u) {
                if (tailN == 0u) return zero();
                for (size_t i = 0u; i < tailN; ++i) terms[i] = tail[i];
                n = tailN;
                continue;
            }
            const double top = expBuf[len - 1u];
            int shTop = 0;
            (void)std::frexp(top, &shTop);
            const WideExp resE = WideExp::addI64(maxE, shTop);
            const bool tailDominated = (tailN == 0u) ||
                (WideExp::cmp(resE, maxTailE) > 0 && WideExp::diffSat(resE, maxTailE) >= 8u);
            const bool tailFitsAfterCancel = (tailN > 0u) && (shTop < 0) &&
                (WideExp::cmp(resE, maxTailE) > 0 && WideExp::diffSat(resE, maxTailE) <= 1015u);
            if (!tailDominated || tailFitsAfterCancel) {
                size_t nextN = 0u;
                for (size_t i = 0u; i < len && nextN < 12u; ++i) {
                    pushDyadicTermWide(terms, nextN, expBuf[i], maxE);
                }
                for (size_t i = 0u; i < tailN && nextN < 12u; ++i) terms[nextN++] = tail[i];
                n = nextN;
                continue;
            }
            if (!(top > 0.0)) return zero();
            for (size_t i = 0u; i < len; ++i) {
                expBuf[i] = std::ldexp(expBuf[i], -shTop);
            }
            const int tailSign = (tailN > 0u) ? exactDyadicSign(tail, tailN) : 0;
            return fromCompressedExpWide(expBuf, len, resE, tailSign, roundUp);
        }
        return zero();
    }

    // Exact 3-operand comparison: sign of exact(a - (r + b)) in {-1, 0, +1} across ALL exponent gaps.
    // Returns +1 iff r + b < a, 0 iff r + b == a, -1 iff r + b > a. Zero heap, zero rounding slack.
    static int cmpExactSumVs(const ScaledPos& r, const ScaledPos& b, const ScaledPos& a) noexcept {
        if (a.isInf) return (r.isInf || b.isInf) ? 0 : 1;
        if (r.isInf || b.isInf) return -1;
        if (r.isZero()) return cmpExact(a, b);
        if (b.isZero()) return cmpExact(a, r);
        if (a.isZero()) return -1;
        DyadicTerm terms[12];
        size_t n = 0u;
        pushDyadicTerm(terms, n,  a.hi,  a.exp2);
        pushDyadicTerm(terms, n,  a.lo,  a.exp2);
        pushDyadicTerm(terms, n,  a.lo2, a.exp2);
        pushDyadicTerm(terms, n, -r.hi,  r.exp2);
        pushDyadicTerm(terms, n, -r.lo,  r.exp2);
        pushDyadicTerm(terms, n, -r.lo2, r.exp2);
        pushDyadicTerm(terms, n, -b.hi,  b.exp2);
        pushDyadicTerm(terms, n, -b.lo,  b.exp2);
        pushDyadicTerm(terms, n, -b.lo2, b.exp2);
        return exactDyadicSign(terms, n);
    }

    static bool exactSumLe(const ScaledPos& r, const ScaledPos& b, const ScaledPos& a) noexcept {
        return cmpExactSumVs(r, b, a) >= 0;
    }

    static bool exactSumGe(const ScaledPos& r, const ScaledPos& b, const ScaledPos& a) noexcept {
        return cmpExactSumVs(r, b, a) <= 0;
    }

    ScaledPos addDirected(const ScaledPos& b, bool roundUp) const noexcept {
        if (isInf || b.isInf) return inf();
        if (isZero()) return b;
        if (b.isZero()) return *this;
        DyadicTerm terms[12];
        size_t n = 0u;
        pushDyadicTerm(terms, n, hi,    exp2);
        pushDyadicTerm(terms, n, lo,    exp2);
        pushDyadicTerm(terms, n, lo2,   exp2);
        pushDyadicTerm(terms, n, b.hi,  b.exp2);
        pushDyadicTerm(terms, n, b.lo,  b.exp2);
        pushDyadicTerm(terms, n, b.lo2, b.exp2);
        ScaledPos r = fromDyadicTermsDirected(terms, n, roundUp);
        if (r.isInf) return inf();
        if (!roundUp) {
            const ScaledPos floorBound = maxVal(*this, b);
            if (r.isZero() || cmpExact(r, floorBound) < 0) r = floorBound;
            if (cmpExactSumVs(*this, b, r) <= 0) return r;
            for (int iter = 0; iter < 4; ++iter) {
                const double step = (r.lo2 == 0.0)
                    ? -std::ldexp(1.0, -1010)
                    : std::nextafter(r.lo2, -std::numeric_limits<double>::infinity());
                ScaledPos nextR = normalize3(r.hi, r.lo, step, r.exp2, false);
                if (cmpExactSumVs(*this, b, nextR) <= 0) return maxVal(nextR, floorBound);
                r = nextR;
            }
            for (int sh : {-1000, -900, -500, -158, -106, -90, -53}) {
                ScaledPos nextR = normalize3(r.hi, r.lo, r.lo2 - std::ldexp(1.0, sh), r.exp2, false);
                if (cmpExactSumVs(*this, b, nextR) <= 0) return maxVal(nextR, floorBound);
            }
            return floorBound;
        }
        if (cmpExactSumVs(*this, b, r) >= 0) return r;
        for (int iter = 0; iter < 4; ++iter) {
            const double step = (r.lo2 == 0.0)
                ? std::ldexp(1.0, -1010)
                : std::nextafter(r.lo2, std::numeric_limits<double>::infinity());
            ScaledPos nextR = normalize3(r.hi, r.lo, step, r.exp2, true);
            if (cmpExactSumVs(*this, b, nextR) >= 0) return nextR;
            r = nextR;
        }
        for (int sh : {-1000, -900, -500, -158, -106, -90, -53}) {
            ScaledPos nextR = normalize3(r.hi, r.lo, r.lo2 + std::ldexp(1.0, sh), r.exp2, true);
            if (cmpExactSumVs(*this, b, nextR) >= 0) return nextR;
        }
        return normalize3Wide(0.5, 0.0, 0.0, WideExp::addI64(WideExp::fromI64(r.exp2), 1), true);
    }

    // Strictly downward 159-bit addition: NEVER exceeds exact (*this + b).
    ScaledPos operator+(const ScaledPos& b) const noexcept { return addDirected(b, false); }

    // Strictly upward 159-bit addition: NEVER less than exact (*this + b).
    ScaledPos addUp(const ScaledPos& b) const noexcept { return addDirected(b, true); }

    // Strictly downward subtraction: for ALL *this > b across ALL exponent gaps,
    // ALWAYS returns a strictly positive r > 0 with CERTIFIED exactSumLe(r, b, *this); std::nullopt iff *this <= b.
    std::optional<ScaledPos> sub(const ScaledPos& b) const noexcept {
        if (isInf) return b.isInf ? std::nullopt : std::optional<ScaledPos>(inf());
        if (b.isInf || isZero()) return std::nullopt;
        if (b.isZero()) return *this;
        if (cmpExact(*this, b) <= 0) return std::nullopt;

        DyadicTerm terms[12];
        size_t n = 0u;
        pushDyadicTerm(terms, n,   hi,    exp2);
        pushDyadicTerm(terms, n,   lo,    exp2);
        pushDyadicTerm(terms, n,   lo2,   exp2);
        pushDyadicTerm(terms, n, -b.hi,  b.exp2);
        pushDyadicTerm(terms, n, -b.lo,  b.exp2);
        pushDyadicTerm(terms, n, -b.lo2, b.exp2);
        ScaledPos r = fromDyadicTermsDirected(terms, n, false);
        if (r.isFinitePos() && exactSumLe(r, b, *this)) return r;

        if (!r.isFinitePos()) r = fromDyadicTermsDirected(terms, n, true);
        if (!r.isFinitePos()) return std::nullopt;
        for (int iter = 0; iter < 4; ++iter) {
            const double step = (r.lo2 == 0.0)
                ? -std::ldexp(1.0, -1010)
                : std::nextafter(r.lo2, -std::numeric_limits<double>::infinity());
            ScaledPos nextR = normalize3(r.hi, r.lo, step, r.exp2, false);
            if (nextR.isFinitePos() && exactSumLe(nextR, b, *this)) return nextR;
            if (nextR.isFinitePos()) r = nextR;
        }
        for (int sh : {-1000, -900, -500, -158, -106, -90, -53}) {
            ScaledPos nextR = normalize3(r.hi, r.lo, r.lo2 - std::ldexp(1.0, sh), r.exp2, false);
            if (nextR.isFinitePos() && exactSumLe(nextR, b, *this)) return nextR;
        }
        const ScaledPos halfR = normalize3Wide(0.5, 0.0, 0.0, WideExp::addI64(WideExp::fromI64(r.exp2), -1), false);
        if (halfR.isFinitePos() && exactSumLe(halfR, b, *this)) return halfR;
        return std::nullopt;
    }

    // Strictly upward subtraction: for ALL *this > b across ALL exponent gaps,
    // ALWAYS returns a strictly positive r > 0 with CERTIFIED exactSumGe(r, b, *this); std::nullopt iff *this <= b.
    std::optional<ScaledPos> subUp(const ScaledPos& b) const noexcept {
        if (isInf) return b.isInf ? std::nullopt : std::optional<ScaledPos>(inf());
        if (b.isInf || isZero()) return std::nullopt;
        if (b.isZero()) return *this;
        if (cmpExact(*this, b) <= 0) return std::nullopt;

        DyadicTerm terms[12];
        size_t n = 0u;
        pushDyadicTerm(terms, n,   hi,    exp2);
        pushDyadicTerm(terms, n,   lo,    exp2);
        pushDyadicTerm(terms, n,   lo2,   exp2);
        pushDyadicTerm(terms, n, -b.hi,  b.exp2);
        pushDyadicTerm(terms, n, -b.lo,  b.exp2);
        pushDyadicTerm(terms, n, -b.lo2, b.exp2);
        ScaledPos r = fromDyadicTermsDirected(terms, n, true);
        if (r.isFinitePos() && exactSumGe(r, b, *this)) return r;

        if (!r.isFinitePos()) return *this;
        for (int iter = 0; iter < 4; ++iter) {
            const double step = (r.lo2 == 0.0)
                ? std::ldexp(1.0, -1010)
                : std::nextafter(r.lo2, std::numeric_limits<double>::infinity());
            ScaledPos nextR = normalize3(r.hi, r.lo, step, r.exp2, true);
            if (exactSumGe(nextR, b, *this)) return nextR;
            r = nextR;
        }
        for (int sh : {-1000, -900, -500, -158, -106, -90, -53}) {
            ScaledPos nextR = normalize3(r.hi, r.lo, r.lo2 + std::ldexp(1.0, sh), r.exp2, true);
            if (exactSumGe(nextR, b, *this)) return nextR;
        }
        return *this;
    }

    static int cmpExact(const ScaledPos& a, const ScaledPos& b) noexcept {
        if (a.isInf || b.isInf) return (a.isInf == b.isInf) ? 0 : (a.isInf ? 1 : -1);
        if (a.isZero() || b.isZero()) return (a.isZero() == b.isZero()) ? 0 : (a.isZero() ? -1 : 1);
        if (a.exp2 > b.exp2 && (static_cast<uint64_t>(a.exp2) - static_cast<uint64_t>(b.exp2)) > 1u) return 1;
        if (b.exp2 > a.exp2 && (static_cast<uint64_t>(b.exp2) - static_cast<uint64_t>(a.exp2)) > 1u) return -1;
        DyadicTerm terms[12];
        size_t n = 0u;
        pushDyadicTerm(terms, n,  a.hi,  a.exp2);
        pushDyadicTerm(terms, n,  a.lo,  a.exp2);
        pushDyadicTerm(terms, n,  a.lo2, a.exp2);
        pushDyadicTerm(terms, n, -b.hi,  b.exp2);
        pushDyadicTerm(terms, n, -b.lo,  b.exp2);
        pushDyadicTerm(terms, n, -b.lo2, b.exp2);
        return exactDyadicSign(terms, n);
    }

    // Compare with relative tolerance (e.g. 2^-90 for 106-bit product rounding).
    static int cmpRel(const ScaledPos& a, const ScaledPos& b, double relTol) noexcept {
        if (a.isInf || b.isInf) return (a.isInf == b.isInf) ? 0 : (a.isInf ? 1 : -1);
        if (a.isZero() || b.isZero()) return (a.isZero() == b.isZero()) ? 0 : (a.isZero() ? -1 : 1);
        if (a.exp2 > b.exp2 && (static_cast<uint64_t>(a.exp2) - static_cast<uint64_t>(b.exp2)) > 1u) return 1;
        if (b.exp2 > a.exp2 && (static_cast<uint64_t>(b.exp2) - static_cast<uint64_t>(a.exp2)) > 1u) return -1;
        double aHi = a.hi, aLo = a.lo, aLo2 = a.lo2, bHi = b.hi, bLo = b.lo, bLo2 = b.lo2;
        if (a.exp2 > b.exp2) { bHi *= 0.5; bLo *= 0.5; bLo2 *= 0.5; }
        else if (b.exp2 > a.exp2) { aHi *= 0.5; aLo *= 0.5; aLo2 *= 0.5; }
        const double d = aHi - bHi;
        const double bb = d - aHi;
        const double e1 = (aHi - (d - bb)) + (-bHi - bb);
        const double tot = d + (aLo - bLo + e1 + (aLo2 - bLo2));
        const double scale = std::max(aHi, bHi);
        if (std::abs(tot) <= relTol * scale) return 0;
        return tot > 0.0 ? 1 : -1;
    }

    static ScaledPos minVal(const ScaledPos& a, const ScaledPos& b) noexcept {
        return cmpExact(a, b) <= 0 ? a : b;
    }

    static ScaledPos maxVal(const ScaledPos& a, const ScaledPos& b) noexcept {
        return cmpExact(a, b) >= 0 ? a : b;
    }

    // Internal 106-bit stack-only double-double helpers (zero heap, < 2^-100 accuracy).
    struct DD {
        double h = 0.0;
        double l = 0.0;
    };
    static constexpr double kLn2Hi  = 0x1.62e42fefa39efp-1;
    static constexpr double kLn2Mid = 0x1.abc9e3b39803fp-56;
    static constexpr double kLn2Lo  = 0x1.7b57a079a1934p-111;

    static DD ddQuickTwoSum(double a, double b) noexcept {
        const double s = a + b;
        return {s, b - (s - a)};
    }
    static DD ddTwoSum(double a, double b) noexcept {
        const double s = a + b;
        const double bv = s - a;
        return {s, (a - (s - bv)) + (b - bv)};
    }
    static DD ddTwoProd(double a, double b) noexcept {
        const double p = a * b;
        return {p, std::fma(a, b, -p)};
    }
    static DD ddAdd(DD a, DD b) noexcept {
        const DD s = ddTwoSum(a.h, b.h);
        const DD t = ddTwoSum(a.l, b.l);
        const DD c = ddQuickTwoSum(s.h, s.l + t.h);
        return ddQuickTwoSum(c.h, c.l + t.l);
    }
    static DD ddSub(DD a, DD b) noexcept { return ddAdd(a, {-b.h, -b.l}); }
    static DD ddMul(DD a, DD b) noexcept {
        const DD p = ddTwoProd(a.h, b.h);
        return ddQuickTwoSum(p.h, p.l + (a.h * b.l + a.l * b.h));
    }
    static DD ddDiv(DD a, DD b) noexcept {
        const double q1 = a.h / b.h;
        const DD r = ddSub(a, ddMul(b, {q1, 0.0}));
        const double q2 = r.h / b.h;
        const DD r2 = ddSub(r, ddMul(b, {q2, 0.0}));
        const double q3 = r2.h / b.h;
        const DD s = ddQuickTwoSum(q1, q2);
        return ddAdd(s, {q3, 0.0});
    }

    static constexpr DD kInvFact[21] = {
        {0x1.0000000000000p+0,  0x0.0p+0},
        {0x1.0000000000000p+0,  0x0.0p+0},
        {0x1.0000000000000p-1,  0x0.0p+0},
        {0x1.5555555555555p-3,  0x1.5555555555555p-57},
        {0x1.5555555555555p-5,  0x1.5555555555555p-59},
        {0x1.1111111111111p-7,  0x1.1111111111111p-63},
        {0x1.6c16c16c16c17p-10, -0x1.f49f49f49f49fp-65},
        {0x1.a01a01a01a01ap-13, 0x1.a01a01a01a01ap-73},
        {0x1.a01a01a01a01ap-16, 0x1.a01a01a01a01ap-76},
        {0x1.71de3a556c734p-19, -0x1.c154f8ddc6c00p-73},
        {0x1.27e4fb7789f5cp-22, 0x1.cbbc05b4fa99ap-76},
        {0x1.ae64567f544e4p-26, -0x1.c062e06d1f209p-80},
        {0x1.1eed8eff8d898p-29, -0x1.2aec959e14c06p-83},
        {0x1.6124613a86d09p-33, 0x1.f28e0cc748ebep-87},
        {0x1.93974a8c07c9dp-37, 0x1.05d6f8a2efd1fp-92},
        {0x1.ae7f3e733b81fp-41, 0x1.1d8656b0ee8cbp-97},
        {0x1.ae7f3e733b81fp-45, 0x1.1d8656b0ee8cbp-101},
        {0x1.952c77030ad4ap-49, 0x1.ac981465ddc6cp-103},
        {0x1.6827863b97d97p-53, 0x1.eec01221a8b0bp-107},
        {0x1.2f49b46814157p-57, 0x1.2650f61dbdcb4p-112},
        {0x1.e542ba4020225p-62, 0x1.ea72b4afe3c2fp-120}
    };

    // 106-bit exp(y) for |y| <= 0.4 via 2 halvings (|s| <= 0.1, truncation < 2^-120), 18-term Horner, and 2 squarings (4x amp).
    static DD ddExpSmall(DD y) noexcept {
        const DD s{std::ldexp(y.h, -2), std::ldexp(y.l, -2)};
        DD acc = kInvFact[18];
        for (int k = 17; k >= 0; --k) {
            acc = ddAdd(ddMul(acc, s), kInvFact[k]);
        }
        for (int i = 0; i < 2; ++i) acc = ddMul(acc, acc);
        return acc;
    }

    // 106-bit 1 - exp(-y) for y in [0, 1.0] with ZERO cancellation via 3 halvings (s <= 0.125), 19-term Horner, and 3 double-angles.
    static DD ddExpm1NegSmall(DD y) noexcept {
        const DD s{std::ldexp(y.h, -3), std::ldexp(y.l, -3)};
        const DD negS{-s.h, -s.l};
        // (1 - exp(-s)) / s = sum_{k=0}^{19} (-s)^k / (k+1)!
        DD acc = kInvFact[20];
        for (int k = 19; k >= 1; --k) {
            acc = ddAdd(ddMul(acc, negS), kInvFact[k]);
        }
        DD f = ddMul(s, acc);
        // Double-angle identity: 1 - exp(-2u) = f * (2 - f)
        for (int i = 0; i < 3; ++i) {
            f = ddMul(f, ddSub({2.0, 0.0}, f));
        }
        return f;
    }

    // Overflow-/underflow-free 106-bit exp(-xS) for ALL ScaledPos xS >= 0 (< 2^-100 error for x <= 2^36).
    // Strictly positive for ALL finite xS >= 0 (never rounds to 0 on large finite x).
    static ScaledPos expNegScaled(const ScaledPos& xS) noexcept {
        if (xS.isZero()) return one();
        if (xS.isInf) return zero();
        if (xS.exp2 > 36) return ScaledPos{0.5, 0.0, 0.0, -(1LL << 36), false};
        if (xS.exp2 < -100) {
            return one().sub(xS).value_or(one());
        }
        const int sh = static_cast<int>(xS.exp2);
        const DD xDD{std::ldexp(xS.hi, sh), std::ldexp(xS.lo, sh)};
        constexpr double kInvLn2 = 1.44269504088896340736;
        const double kf = std::floor(xDD.h * kInvLn2 + 0.5);
        const int64_t k = static_cast<int64_t>(kf);
        // 159-bit sequential Sterbenz-exact range reduction r = (((x - p1.h) - p1.l) - p2) - p3, |r| <= ln(2)/2.
        const DD p1 = ddTwoProd(kf, kLn2Hi);
        const DD p2 = ddTwoProd(kf, kLn2Mid);
        const DD p3{kf * kLn2Lo, 0.0};
        DD r = ddSub(xDD, {p1.h, 0.0});
        r = ddSub(r, {p1.l, 0.0});
        r = ddSub(r, p2);
        r = ddSub(r, p3);
        const DD e = ddExpSmall({-r.h, -r.l});
        return normalize(e.h, e.l, -k);
    }

    static ScaledPos expNeg(double x) noexcept {
        if (!(x > 0.0)) return one();
        if (!std::isfinite(x)) return zero();
        return expNegScaled(fromDouble(x));
    }

    static ScaledPos expMarginFor(const ScaledPos& xS) noexcept {
        return fromDouble(std::ldexp(1.0, (xS.exp2 <= 20) ? -92 : -84));
    }

    // Certified downward/upward bounds on exp(-xS): expNegDown(x) <= exp(-x) <= expNegUp(x) <= 1.
    static ScaledPos expNegDown(const ScaledPos& xS) noexcept {
        if (xS.isZero()) return one();
        if (xS.isInf || xS.exp2 > 36) return zero();
        const ScaledPos e = expNegScaled(xS);
        const ScaledPos margin = e.mulUp(expMarginFor(xS));
        return minVal(e.sub(margin).value_or(zero()), one());
    }

    static ScaledPos expNegUp(const ScaledPos& xS) noexcept {
        if (xS.isZero()) return one();
        if (xS.isInf) return zero();
        if (xS.exp2 > 36) return ScaledPos{0.5, 0.0, 0.0, -(1LL << 36), false};
        const ScaledPos e = expNegScaled(xS);
        const ScaledPos margin = e.mulUp(expMarginFor(xS));
        return minVal(e.addUp(margin), one());
    }

    // 106-bit 1 - exp(-xS) for ALL ScaledPos xS > 0 (< 2^-100 relative error, strictly < 1).
    static ScaledPos expm1NegScaled(const ScaledPos& xS) noexcept {
        if (xS.isZero()) return zero();
        if (xS.isInf) return one();
        if (xS.exp2 < -50) {
            // 1 - exp(-x) = x - x^2/2 + x^3/6 exact to > 106 bits!
            const ScaledPos x2 = xS.mulDown(xS);
            const ScaledPos halfX2 = x2.mulDown(fromDouble(0.5));
            const ScaledPos sixthX3 = x2.mulDown(xS).mulDown(fromDouble(1.0 / 6.0));
            return xS.sub(halfX2).value_or(zero()) + sixthX3;
        }
        if (cmpExact(xS, one()) <= 0) {
            const int sh = static_cast<int>(xS.exp2);
            const DD xDD{std::ldexp(xS.hi, sh), std::ldexp(xS.lo, sh)};
            const DD f = ddExpm1NegSmall(xDD);
            return normalize(f.h, f.l, 0);
        }
        return one().sub(expNegScaled(xS)).value_or(zero());
    }

    // Certified downward/upward bounds on 1 - exp(-xS) (coupled asymptote-preserving enclosure):
    // expm1NegDown(x) <= 1 - exp(-x) < 1 and expm1NegUp(x) >= 1 - exp(-x) (clamped <= 1).
    static ScaledPos expm1NegDown(const ScaledPos& xS) noexcept {
        if (xS.isZero()) return zero();
        if (cmpExact(xS, one()) > 0) {
            return one().sub(expNegUp(xS)).value_or(zero());
        }
        const ScaledPos m = expm1NegScaled(xS);
        if (m.isZero()) return zero();
        const ScaledPos margin = m.mulUp(expMarginFor(xS));
        ScaledPos res = m.sub(margin).value_or(zero());
        if (cmpExact(res, one()) >= 0) {
            res = normalize(0.5, -std::ldexp(1.0, -106), 1, false);
        }
        return res;
    }

    static ScaledPos expm1NegUp(const ScaledPos& xS) noexcept {
        if (xS.isZero()) return zero();
        if (xS.isInf) return one();
        if (cmpExact(xS, one()) > 0) {
            return minVal(one().subUp(expNegDown(xS)).value_or(one()), one());
        }
        const ScaledPos m = expm1NegScaled(xS);
        const ScaledPos margin = m.mulUp(expMarginFor(xS));
        return minVal(m.addUp(margin), one());
    }

    // Exact 106-bit -ln(v) for v in (0, 1) via 1-step Newton refinement against 106-bit ddExpSmall.
    static ScaledPos negLn(const ScaledPos& v) noexcept {
        if (v.isZero() || v.isInf || cmpExact(v, one()) >= 0) return zero();
        const ScaledPos ln2S = normalize(kLn2Hi, kLn2Mid, 0);
        if (v.hi == 0.5 && v.lo == 0.0 && v.lo2 == 0.0) {
            return fromDouble(1.0 - static_cast<double>(v.exp2)) * ln2S;
        }
        // Express v = m * 2^e with m in [sqrt(0.5), sqrt(2)] so |ln(m)| <= ln(2)/2 ~= 0.347.
        DD mDD{v.hi, v.lo};
        double ke = -static_cast<double>(v.exp2);
        if (mDD.h < 0.7071067811865475) {
            mDD.h *= 2.0;
            mDD.l *= 2.0;
            ke += 1.0;
        }
        const double y0 = -std::log(mDD.h);
        const DD e0 = ddExpSmall({-y0, 0.0});
        // m / e0 = exp(-(y - y0)) = 1 - delta => y - y0 = delta + delta^2 / 2 to > 104 bits.
        const DD delta = ddDiv(ddSub(e0, mDD), e0);
        const DD halfD2 = ddMul({0.5, 0.0}, ddMul(delta, delta));
        const DD negLnM = ddAdd({y0, 0.0}, ddAdd(delta, halfD2));
        // Total: (-e) * ln(2) + negLnM using 159-bit ln(2).
        const DD kLn2 = ddAdd(ddTwoProd(ke, kLn2Hi), ddAdd(ddTwoProd(ke, kLn2Mid), {ke * kLn2Lo, 0.0}));
        const DD tot = ddAdd(kLn2, negLnM);
        if (!(tot.h > 0.0)) return zero();
        return normalize(tot.h, tot.l, 0);
    }

    // Stack-only 159-bit signed triple-double with 128-bit WideExp (zero heap, < 2^-154 accuracy).
    // Preserves > 50 exact significant bits even across 104-bit single-piece (theta=1-2^-52, gamma=1+2^-52)
    // and 66-bit two-piece (i=475) near-asymptote cancellations.
    struct ScaledTD {
        double a = 0.0; // |a| in [0.5, 1.0) when non-zero; signed value = (a + b + c) * 2^exp2
        double b = 0.0;
        double c = 0.0;
        WideExp exp2{};

        bool isZero() const noexcept { return a == 0.0; }
        bool isPos() const noexcept { return a > 0.0; }
        bool isNeg() const noexcept { return a < 0.0; }

        static ScaledTD fromExp(double* buf, size_t len, WideExp baseE) noexcept {
            compressExp8(buf, len);
            if (len == 0u || buf[len - 1u] == 0.0) return {0.0, 0.0, 0.0, {}};
            int sh = 0;
            const double top = std::frexp(buf[len - 1u], &sh);
            const double mid = (len >= 2u) ? std::ldexp(buf[len - 2u], -sh) : 0.0;
            const double bot = (len >= 3u) ? std::ldexp(buf[len - 3u], -sh) : 0.0;
            return {top, mid, bot, WideExp::addI64(baseE, sh)};
        }

        static ScaledTD fromScaledPos(const ScaledPos& x) noexcept {
            if (!x.isFinitePos()) return {0.0, 0.0, 0.0, {}};
            double buf[6];
            size_t len = 0u;
            growExp8(buf, len, x.hi);
            if (x.lo != 0.0) growExp8(buf, len, x.lo);
            if (x.lo2 != 0.0) growExp8(buf, len, x.lo2);
            return fromExp(buf, len, WideExp::fromI64(x.exp2));
        }

        static ScaledTD fromDouble(double x) noexcept {
            if (x == 0.0 || !std::isfinite(x)) return {0.0, 0.0, 0.0, {}};
            int sh = 0;
            const double m = std::frexp(x, &sh);
            return {m, 0.0, 0.0, WideExp::fromI64(sh)};
        }

        static ScaledTD neg(ScaledTD x) noexcept {
            return {-x.a, -x.b, -x.c, x.exp2};
        }

        static ScaledTD add(ScaledTD x, ScaledTD y) noexcept {
            if (x.isZero()) return y;
            if (y.isZero()) return x;
            if (WideExp::cmp(x.exp2, y.exp2) < 0) std::swap(x, y);
            const uint64_t gap = WideExp::diffSat(x.exp2, y.exp2);
            if (gap > 200u) return x;
            const int sh = -static_cast<int>(gap);
            double buf[12];
            size_t len = 0u;
            growExp8(buf, len, x.a);
            growExp8(buf, len, x.b);
            growExp8(buf, len, x.c);
            growExp8(buf, len, std::ldexp(y.a, sh));
            if (y.b != 0.0) growExp8(buf, len, std::ldexp(y.b, sh));
            if (y.c != 0.0) growExp8(buf, len, std::ldexp(y.c, sh));
            return fromExp(buf, len, x.exp2);
        }

        static ScaledTD sub(ScaledTD x, ScaledTD y) noexcept { return add(x, neg(y)); }

        static ScaledTD mul(ScaledTD x, ScaledTD y) noexcept {
            if (x.isZero() || y.isZero()) return {0.0, 0.0, 0.0, {}};
            double buf[16];
            size_t len = 0u;
            auto accP = [&](double u, double v) noexcept {
                if (u == 0.0 || v == 0.0) return;
                const double p = u * v;
                growExp8(buf, len, p);
                growExp8(buf, len, std::fma(u, v, -p));
            };
            accP(x.a, y.a);
            accP(x.a, y.b); accP(x.b, y.a);
            accP(x.a, y.c); accP(x.b, y.b); accP(x.c, y.a);
            growExp8(buf, len, x.b * y.c + x.c * y.b);
            return fromExp(buf, len, WideExp::add(x.exp2, y.exp2));
        }

        static ScaledTD div(ScaledTD x, ScaledTD y) noexcept {
            if (x.isZero() || y.isZero()) return {0.0, 0.0, 0.0, {}};
            // Scale both to exp 0 for iterative division, then restore exp2 = x.exp2 - y.exp2.
            const ScaledTD xn{x.a, x.b, x.c, {}};
            const ScaledTD yn{y.a, y.b, y.c, {}};
            auto stepQ = [&](const ScaledTD& r) noexcept -> double {
                if (r.isZero()) return 0.0;
                int64_t re = 0;
                if (WideExp::toI64Range(r.exp2, re) != 0 || re < -300 || re > 300) return 0.0;
                return std::ldexp(r.a, static_cast<int>(re)) / yn.a;
            };
            const double q1 = xn.a / yn.a;
            const ScaledTD r1 = sub(xn, mul(yn, fromDouble(q1)));
            const double q2 = stepQ(r1);
            const ScaledTD r2 = (q2 == 0.0) ? r1 : sub(r1, mul(yn, fromDouble(q2)));
            const double q3 = stepQ(r2);
            const ScaledTD r3 = (q3 == 0.0) ? r2 : sub(r2, mul(yn, fromDouble(q3)));
            const double q4 = stepQ(r3);
            double buf[8];
            size_t len = 0u;
            growExp8(buf, len, q1);
            growExp8(buf, len, q2);
            growExp8(buf, len, q3);
            growExp8(buf, len, q4);
            return fromExp(buf, len, WideExp::sub(x.exp2, y.exp2));
        }

        static int cmpExact(const ScaledTD& x, const ScaledTD& y) noexcept {
            const ScaledTD d = sub(x, y);
            return d.isZero() ? 0 : (d.isPos() ? 1 : -1);
        }

        static int cmpRel(const ScaledTD& x, const ScaledTD& y, double relTol) noexcept {
            if (x.isZero() && y.isZero()) return 0;
            const ScaledTD d = sub(x, y);
            if (d.isZero()) return 0;
            const ScaledTD absX = x.isNeg() ? neg(x) : x;
            const ScaledTD absY = y.isNeg() ? neg(y) : y;
            const ScaledTD mx = (cmpExact(absX, absY) >= 0) ? absX : absY;
            const ScaledTD absD = d.isNeg() ? neg(d) : d;
            const ScaledTD bound = mul(mx, fromDouble(relTol));
            if (cmpExact(absD, bound) <= 0) return 0;
            return d.isPos() ? 1 : -1;
        }

        static ScaledTD minVal(const ScaledTD& x, const ScaledTD& y) noexcept {
            return cmpExact(x, y) <= 0 ? x : y;
        }

        static ScaledTD expNegTD(const ScaledTD& xTD) noexcept {
            if (!(xTD.a > 0.0)) return fromDouble(1.0);
            int64_t xe = 0;
            const int rc = WideExp::toI64Range(xTD.exp2, xe);
            if (rc > 0 || (rc == 0 && xe > 36)) return {0.0, 0.0, 0.0, {}};
            if (rc < 0 || xe < -150) return sub(fromDouble(1.0), xTD);
            static constexpr double kInvFactTD[25][3] = {
                {0x1.0000000000000p+0,  0x0.0p+0,                 0x0.0p+0},
                {0x1.0000000000000p+0,  0x0.0p+0,                 0x0.0p+0},
                {0x1.0000000000000p-1,  0x0.0p+0,                 0x0.0p+0},
                {0x1.5555555555555p-3,  0x1.5555555555555p-57,    0x1.5555555555555p-111},
                {0x1.5555555555555p-5,  0x1.5555555555555p-59,    0x1.5555555555555p-113},
                {0x1.1111111111111p-7,  0x1.1111111111111p-63,    0x1.1111111111111p-119},
                {0x1.6c16c16c16c17p-10, -0x1.f49f49f49f49fp-65,   -0x1.27d27d27d27d2p-119},
                {0x1.a01a01a01a01ap-13, 0x1.a01a01a01a01ap-73,    0x1.a01a01a01a01ap-133},
                {0x1.a01a01a01a01ap-16, 0x1.a01a01a01a01ap-76,    0x1.a01a01a01a01ap-136},
                {0x1.71de3a556c734p-19, -0x1.c154f8ddc6c00p-73,   0x1.71de3a556c734p-127},
                {0x1.27e4fb7789f5cp-22, 0x1.cbbc05b4fa99ap-76,    -0x1.c6d278883e8f5p-132},
                {0x1.ae64567f544e4p-26, -0x1.c062e06d1f209p-80,   0x1.c7880adcbc46ep-136},
                {0x1.1eed8eff8d898p-29, -0x1.2aec959e14c06p-83,   0x1.2fb0073dd2d9ep-139},
                {0x1.6124613a86d09p-33, 0x1.f28e0cc748ebep-87,    -0x1.7b2c4c8a840bcp-141},
                {0x1.93974a8c07c9dp-37, 0x1.05d6f8a2efd1fp-92,    0x1.3aa3346236a5dp-147},
                {0x1.ae7f3e733b81fp-41, 0x1.1d8656b0ee8cbp-97,    -0x1.6e142a138f825p-157},
                {0x1.ae7f3e733b81fp-45, 0x1.1d8656b0ee8cbp-101,   -0x1.6e142a138f825p-161},
                {0x1.952c77030ad4ap-49, 0x1.ac981465ddc6cp-103,   -0x1.588b72e53bc5fp-165},
                {0x1.6827863b97d97p-53, 0x1.eec01221a8b0bp-107,   -0x1.568798662118bp-161},
                {0x1.2f49b46814157p-57, 0x1.2650f61dbdcb4p-112,   -0x1.69502917cbf3bp-166},
                {0x1.e542ba4020225p-62, 0x1.ea72b4afe3c2fp-120,   -0x1.44020dfd65c8cp-174},
                {0x1.71b8ef6dcf572p-66, -0x1.d043ae40c4647p-120,  0x1.486121e81d5fep-176},
                {0x1.0ce396db7f853p-70, -0x1.aebcdbd20331cp-124,  -0x1.38a88578b4d75p-178},
                {0x1.761b41316381ap-75, -0x1.3423c7d91404fp-130,  0x1.e6135bfc1194ap-185},
                {0x1.f2cf01972f578p-80, -0x1.9ada5fcc1ab14p-135,  0x1.440ce7fd610dcp-189}
            };
            constexpr double kInvLn2 = 1.44269504088896340736;
            const double xApprox = std::ldexp(xTD.a, static_cast<int>(xe));
            const double kf = std::floor(xApprox * kInvLn2 + 0.5);
            const int64_t k = static_cast<int64_t>(kf);
            const ScaledTD ln2TD = {kLn2Hi, kLn2Mid, kLn2Lo, {}};
            const ScaledTD r = (kf == 0.0) ? xTD : sub(xTD, mul(fromDouble(kf), ln2TD));
            // Evaluate exp(-r) via 2 halvings (|s| <= 0.1), deg-24 Horner, and 2 squarings -> < 2^-154 error.
            const ScaledTD negS = { -r.a, -r.b, -r.c, WideExp::addI64(r.exp2, -2) };
            auto invFact = [&](int idx) noexcept -> ScaledTD {
                double buf[4]; size_t len = 0u;
                growExp8(buf, len, kInvFactTD[idx][0]);
                growExp8(buf, len, kInvFactTD[idx][1]);
                growExp8(buf, len, kInvFactTD[idx][2]);
                return fromExp(buf, len, {});
            };
            ScaledTD acc = invFact(24);
            for (int j = 23; j >= 0; --j) {
                acc = add(mul(acc, negS), invFact(j));
            }
            acc = mul(acc, acc);
            acc = mul(acc, acc);
            acc.exp2 = WideExp::addI64(acc.exp2, -k);
            return acc;
        }

        static ScaledTD expNeg(const ScaledPos& xS) noexcept {
            if (xS.isZero()) return fromDouble(1.0);
            if (xS.isInf || xS.exp2 > 36) return {0.0, 0.0, 0.0, {}};
            return expNegTD(fromScaledPos(xS));
        }

        ScaledPos toScaledPos() const noexcept {
            if (!(a > 0.0)) return zero();
            return normalize3Wide(a, b, c, exp2, false);
        }

        ScaledPos toScaledPosDirected(bool roundUp) const noexcept {
            if (!(a > 0.0)) return zero();
            double e[3];
            size_t len = 0u;
            if (c != 0.0) e[len++] = c;
            if (b != 0.0) e[len++] = b;
            e[len++] = a;
            return fromCompressedExpWide(e, len, exp2, 0, roundUp);
        }

        ScaledPos toScaledPosDown() const noexcept { return toScaledPosDirected(false); }
        ScaledPos toScaledPosUp() const noexcept { return toScaledPosDirected(true); }
    };

    ScaledPos operator/(const ScaledPos& b) const noexcept {
        if (isInf) return inf();
        if (b.isZero()) return inf();
        if (isZero() || b.isInf) return zero();
        if (b.isOneExact()) return *this;
        return ScaledTD::div(ScaledTD::fromScaledPos(*this), ScaledTD::fromScaledPos(b)).toScaledPos();
    }

    // Shared symmetric certified directed 159-bit quotient:
    // Delegates directly to `ShewchukPosAcc::finishDivDirected` so direct division and unrounded
    // multi-arrival accumulator folds share one identical refinement and certification engine.
    ScaledPos divDirected(const ScaledPos& b, bool roundUp) const noexcept {
        if (isInf) return inf();
        if (b.isZero()) return inf();
        if (isZero() || b.isInf) return zero();
        if (b.isOneExact()) return *this;
        ShewchukPosAcc acc{};
        acc.add(*this);
        return acc.finishDivDirected(b, roundUp);
    }

    ScaledPos divDown(const ScaledPos& b) const noexcept { return divDirected(b, false); }
    ScaledPos divUp(const ScaledPos& b) const noexcept { return divDirected(b, true); }

    // Exact 106-bit -ln(1 - u) for u in (0, 0.5] via 1-step Newton refinement against 106-bit expm1NegScaled.
    static ScaledPos negLn1m(const ScaledPos& u) noexcept {
        if (u.isZero() || u.isInf) return zero();
        if (u.exp2 < -35) {
            // u < 2^-35: u + u^2/2 + u^3/3 accurate to > 106 bits!
            const ScaledPos u2 = u * u;
            const ScaledPos u3 = u2 * u;
            return u + (u2 * fromDouble(0.5)) + (u3 * fromDouble(1.0 / 3.0));
        }
        const double ud = u.toDoubleNearest();
        if (!(ud > 0.0) || ud >= 1.0) return zero();
        const ScaledPos y0 = fromDouble(-std::log1p(-ud));
        const ScaledPos u0 = expm1NegScaled(y0);
        const ScaledPos oneMinusU0 = one().sub(u0).value_or(one());
        const int cmp = cmpExact(u, u0);
        if (cmp == 0) return y0;
        if (cmp > 0) {
            const ScaledPos dy = u.sub(u0).value_or(zero()) / oneMinusU0;
            return y0 + dy;
        }
        const ScaledPos dy = u0.sub(u).value_or(zero()) / oneMinusU0;
        return y0.sub(dy).value_or(zero());
    }

    // Single-rounding IEEE-754 round-to-nearest-even materialization:
    // +INFINITY iff isInf; finite overflow saturates to DBL_MAX; < 0.5*DBL_TRUE_MIN underflows to 0.0.
    double toDoubleNearest() const noexcept {
        if (isInf) return std::numeric_limits<double>::infinity();
        if (isZero()) return 0.0;
        if (exp2 > 1024) return std::numeric_limits<double>::max();
        if (exp2 < -1075) return 0.0;
        if (exp2 >= -1021) {
            double adjLo = lo;
            if (lo2 != 0.0) {
                const double sLo = lo + lo2;
                adjLo = (sLo != lo) ? sLo
                      : std::nextafter(lo, (lo2 > 0.0) ? std::numeric_limits<double>::infinity()
                                                       : -std::numeric_limits<double>::infinity());
            }
            const double v = std::ldexp(hi + adjLo, static_cast<int>(exp2));
            return std::isfinite(v) ? v : std::numeric_limits<double>::max();
        }
        // Subnormal range (-1075 <= exp2 <= -1022): single exact rounding in units of DBL_TRUE_MIN (2^-1074).
        const int sh = static_cast<int>(exp2 + 1074);
        const double qHi = std::ldexp(hi, sh);
        const double qLo = std::ldexp(lo, sh);
        const double qLo2 = std::ldexp(lo2, sh);
        double f = std::floor(qHi);
        const double rem = qHi - f;
        double s = rem + qLo;
        const double bb = s - rem;
        const double e = (rem - (s - bb)) + (qLo - bb) + qLo2;
        if (s < 0.0) { f -= 1.0; s += 1.0; }
        else if (s >= 1.0) { f += 1.0; s -= 1.0; }
        const double diff = (s - 0.5) + e;
        if (diff > 0.0) {
            f += 1.0;
        } else if (diff == 0.0) {
            if ((static_cast<uint64_t>(f) & 1ull) != 0ull) f += 1.0;
        }
        return std::ldexp(f, -1074);
    }

    // Strictly downward binary64 materialization (never exceeds exact *this; saturates finite overflow to DBL_MAX).
    double toDoubleDown() const noexcept {
        if (isInf) return std::numeric_limits<double>::infinity();
        if (isZero()) return 0.0;
        double v = toDoubleNearest();
        if (v > 0.0 && cmpExact(fromDouble(v), *this) > 0) {
            v = std::nextafter(v, 0.0);
        }
        return v;
    }

    // Strictly upward binary64 materialization (never less than exact *this; saturates finite overflow to DBL_MAX).
    double toDoubleUp() const noexcept {
        if (isInf) return std::numeric_limits<double>::infinity();
        if (isZero()) return 0.0;
        double v = toDoubleNearest();
        if (v < std::numeric_limits<double>::max() && cmpExact(fromDouble(v), *this) < 0) {
            v = std::nextafter(v, std::numeric_limits<double>::infinity());
        }
        return v;
    }

    // Strictly-positive ABI bandwidth materialization:
    // +INFINITY iff truly unbounded; 0.0 iff exact zero; finite positive saturates to [DBL_TRUE_MIN, DBL_MAX].
    double toDoubleSaturated() const noexcept {
        if (isInf) return std::numeric_limits<double>::infinity();
        if (isZero()) return 0.0;
        const double v = toDoubleNearest();
        return (v > 0.0) ? v : std::numeric_limits<double>::denorm_min();
    }
};

// Overflow-free, strictly conservative non-negative balance backed by 48-limb zero-heap
// `ShewchukPosAcc` (1,400-bit active window) with cached downward-safe 159-bit `pos`.
// Every add/sub accumulates losslessly inside the 48-limb expansion before projecting `pos = acc.finishDown()`,
// guaranteeing permutation-invariant multi-arrival carries and exact per-token debits without 3-limb drift.
struct ScaledBal {
    ScaledPos::ShewchukPosAcc acc{};
    ScaledPos pos = ScaledPos::zero();

    bool isZero() const noexcept { return pos.isZero(); }
    bool isPos() const noexcept { return !pos.isZero(); }

    ScaledPos value() const noexcept { return pos; }

    ScaledPos subPreviewDown(const ScaledPos& x) const noexcept {
        if (x.isZero()) return pos;
        ScaledPos::ShewchukPosAcc tmp = acc;
        tmp.sub(x);
        return tmp.finishDown();
    }

    bool exceedsValue(const ScaledPos& x) const noexcept {
        if (x.isInf) return false;
        if (x.isZero()) return !pos.isZero();
        return !subPreviewDown(x).isZero();
    }

    void clear() noexcept {
        acc.clear();
        pos = ScaledPos::zero();
    }

    void set(const ScaledPos& x) noexcept {
        acc.clear();
        if (!x.isZero()) acc.add(x);
        pos = acc.finishDown();
    }

    void add(const ScaledPos& x) noexcept {
        if (x.isZero()) return;
        acc.add(x);
        pos = acc.finishDown();
    }

    void addAcc(const ScaledPos::ShewchukPosAcc& o) noexcept {
        acc.addAcc(o);
        pos = acc.finishDown();
    }

    void sub(const ScaledPos& x) noexcept {
        if (x.isZero()) return;
        acc.sub(x);
        pos = acc.finishDown();
        if (pos.isZero() && (!acc.isNonNegativeCertified() || acc.isExactZero())) {
            acc.clear();
        }
    }
};

// Shewchuk exact non-overlapping binary64 Grow-Expansion (pure double TwoSum, zero-alloc within capacity).
// Order-invariant exact sign comparison against any finite binary64 target down to DBL_TRUE_MIN (2^-1074).
inline bool growExpansionNoAlloc(CoreVec<double>& expBuf, double b) noexcept {
    if (b == 0.0) return true;
    if (!std::isfinite(b)) return false;
    double q = b;
    size_t out = 0u;
    for (size_t i = 0; i < expBuf.size(); ++i) {
        const double ei = expBuf[i];
        const double s = q + ei;
        if (!std::isfinite(s)) return false;
        const double bv = s - q;
        const double h = (q - (s - bv)) + (ei - bv);
        q = s;
        if (h != 0.0) expBuf[out++] = h;
    }
    expBuf.resize(out);
    if (q != 0.0) expBuf.push_back(q);
    return true;
}

inline int cmpExpansionTargetNoAlloc(const CoreVec<double>& expBuf, double target,
                                     CoreVec<double>& diffBuf) noexcept {
    diffBuf.clear();
    for (double v : expBuf) diffBuf.push_back(v);
    if (!growExpansionNoAlloc(diffBuf, -target)) return 1;
    if (diffBuf.empty()) return 0;
    const double top = diffBuf.back();
    return (top > 0.0) ? 1 : ((top < 0.0) ? -1 : 0);
}

inline double sumExpansionNoAlloc(const CoreVec<double>& expBuf) noexcept {
    double s = 0.0;
    for (double v : expBuf) s += v;
    return s;
}

/* ========================================================================= */
/* Shared Algebraic Keys (Mirroring Lean `StreamKey` and `UnhandledKey`)     */
/* ========================================================================= */

enum class StreamKeyKind : uint8_t {
    InCh      = 0,
    IntEdge   = 1,
    LifPulse  = 2,
    OutFlow   = 3,
    MatchSlot = 4
};

struct StreamKey {
    StreamKeyKind kind = StreamKeyKind::InCh;
    uint64_t id = 0;       // channelId / edgeId / nodeIdx / originChId
    uint32_t slotIdx = 0;  // matchSlot index
    uint32_t parentIdx = 0; // interned parent index in Run's streamKeyTable (0 = none)

    bool operator==(const StreamKey& o) const noexcept {
        return kind == o.kind && id == o.id && slotIdx == o.slotIdx && parentIdx == o.parentIdx;
    }
};

enum class UnhandledKeyKind : uint8_t {
    NodeLeak    = 0,
    ConvLoss    = 1,
    RouterSpill = 2,
    MatchSpill  = 3,
    RestSpill   = 4
};

struct UnhandledKey {
    UnhandledKeyKind kind = UnhandledKeyKind::NodeLeak;
    uint32_t a = 0;     // nodeIdx
    uint32_t b = 0;     // fromM or slotIdx
    uint32_t c = 0;     // toM
    uint32_t skIdx = 0; // interned StreamKey index

    bool operator==(const UnhandledKey& o) const noexcept {
        return kind == o.kind && a == o.a && b == o.b && c == o.c && skIdx == o.skIdx;
    }
};

/* ========================================================================= */
/* Lexicon Data Structures                                                   */
/* ========================================================================= */

struct MeasureDef {
    OgmrMeasureId id = 0;
    CoreString name;

    explicit MeasureDef(AllocState a) : name(a) {}
};

struct ParamDef {
    CoreString name;
    OgmrRange range{};

    explicit ParamDef(AllocState a) : name(a) {}
};

struct ConceptDef {
    OgmrConceptId id = 0;
    CoreString name;
    CoreVec<OgmrMeasureId> allowedMeasures; // 0 = any, 1 = unique bound, >= 2 = whitelist
    CoreVec<ParamDef> params;

    explicit ConceptDef(AllocState a) : name(a), allowedMeasures(a), params(a) {}

    bool acceptsMeasure(OgmrMeasureId m) const noexcept {
        if (allowedMeasures.empty()) return true;
        for (OgmrMeasureId a : allowedMeasures) {
            if (a == m) return true;
        }
        return false;
    }

    OgmrMeasureId uniqueMeasure() const noexcept {
        return (allowedMeasures.size() == 1u) ? allowedMeasures[0] : OGMR_MEASURE_ID_NONE;
    }
};

struct RawConvEdge {
    OgmrMeasureId fromId = 0;
    OgmrMeasureId toId = 0;
    double rate = 0.0;
    double loss = 0.0;
};

struct CompiledConvEdge {
    uint32_t u = 0; // dense measure index 0..nM-1
    uint32_t v = 0;
    double rate = 0.0;
    double loss = 0.0;
};

struct CompiledConvRoute {
    bool exists = false;
    double rateProd = 1.0;
    double retentionProd = 1.0;
    ScaledPos rateScaled = ScaledPos::one();
    ScaledPos retentionScaled = ScaledPos::one();
    uint32_t hops = 0;
    CoreVec<CompiledConvEdge> edges;

    explicit CompiledConvRoute(AllocState a) : edges(a) {}
};

/* ========================================================================= */
/* Surface FlowGraph & Lowered Core IR Data Structures                       */
/* ========================================================================= */

struct SurfaceNode {
    OgmrMeasureId measureId = 0; // resolved non-zero Context measure ID
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_NONE;
    double threshold = 0.0;
    double leak = 0.0;
    CoreVec<double> params; // raw finite params (clamped on lowering)

    explicit SurfaceNode(AllocState a) : params(a) {}
};

struct SurfaceEdge {
    uint32_t fromNode = 0; // 0-based index
    uint32_t toNode = 0;   // 0-based index
    OgmrExitKind exitKind = OGMR_EXIT_KIND_NONE;
    double weight = 0.0;
    double bandwidth = 0.0;
};

enum class CoreNodeKind : uint8_t {
    Router   = 0,
    Lif      = 1,
    WorldOut = 2
};

struct CoreNode {
    CoreNodeKind kind = CoreNodeKind::Router;
    uint32_t measureIdx = 0;  // dense measure index 0..nM-1
    OgmrMeasureId measureId = 0;
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_NONE;
    double threshold = 0.0;
    double leak = 0.0;
    double topoB = std::numeric_limits<double>::infinity();
    CoreVec<double> clampedParams;

    explicit CoreNode(AllocState a) : clampedParams(a) {}
};

struct CoreEdge {
    uint32_t edgeId = 0;
    uint32_t fromNode = 0;
    uint32_t toNode = 0;
    OgmrExitKind exitKind = OGMR_EXIT_KIND_NONE;
    double weight = 0.0;
    ScaledPos exactWeight = ScaledPos::zero();
    double bandwidth = std::numeric_limits<double>::infinity();
};

struct InEntryDef {
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    OgmrMeasureId measureId = 0;
    double topoB = std::numeric_limits<double>::infinity();
};

} // namespace ogmr::detail

/* ========================================================================= */
/* Top-Level Opaque C ABI Struct Definitions                                 */
/* ========================================================================= */

struct OgmrContextImpl : public ogmr::detail::RefCounted<OgmrContextImpl> {
    uint32_t maxActivationsPerStep = ogmr::detail::kDefaultMaxActivationsPerStep;
    double quantumEpsilon = ogmr::detail::kDefaultQuantumEpsilon;
    std::mutex idAllocMutex;
    std::atomic<uint64_t> nextMeasureId{1ull};
    std::atomic<uint64_t> nextConceptId{1ull};

    OgmrContextImpl(ogmr::detail::AllocState a, uint32_t maxAct, double qEps) noexcept
        : RefCounted(a), maxActivationsPerStep(maxAct), quantumEpsilon(qEps) {}

    bool tryAllocateSymbolIdRange(uint64_t measureCount, uint64_t conceptCount,
                                  uint32_t& outMeasureStart, uint32_t& outConceptStart) noexcept {
        constexpr uint64_t kMaxSymbolId = static_cast<uint64_t>(UINT32_MAX);
        std::lock_guard<std::mutex> lock(idAllocMutex);
        const uint64_t curM = nextMeasureId.load(std::memory_order_relaxed);
        const uint64_t curC = nextConceptId.load(std::memory_order_relaxed);
        const uint64_t availM = (curM <= kMaxSymbolId) ? (kMaxSymbolId - curM + 1ull) : 0ull;
        const uint64_t availC = (curC <= kMaxSymbolId) ? (kMaxSymbolId - curC + 1ull) : 0ull;
        if (measureCount > availM || conceptCount > availC) {
            return false;
        }
        outMeasureStart = (measureCount > 0ull) ? static_cast<uint32_t>(curM) : OGMR_MEASURE_ID_NONE;
        outConceptStart = (conceptCount > 0ull) ? static_cast<uint32_t>(curC) : OGMR_CONCEPT_ID_NONE;
        nextMeasureId.store(curM + measureCount, std::memory_order_relaxed);
        nextConceptId.store(curC + conceptCount, std::memory_order_relaxed);
        return true;
    }

    bool tryAllocateMeasureId(uint32_t& outId) noexcept {
        uint32_t unusedConcept = OGMR_CONCEPT_ID_NONE;
        return tryAllocateSymbolIdRange(1ull, 0ull, outId, unusedConcept);
    }

    bool tryAllocateConceptId(uint32_t& outId) noexcept {
        uint32_t unusedMeasure = OGMR_MEASURE_ID_NONE;
        return tryAllocateSymbolIdRange(0ull, 1ull, unusedMeasure, outId);
    }
};

namespace ogmr::detail {

const OgmrContextImpl* swapActiveCallbackContext(const OgmrContextImpl* next) noexcept;

struct ActiveCallbackContextGuard {
    const OgmrContextImpl* prevCtx;
    explicit ActiveCallbackContextGuard(const OgmrContextImpl* ctx) noexcept
        : prevCtx(swapActiveCallbackContext(ctx)) {}
    ~ActiveCallbackContextGuard() noexcept {
        (void)swapActiveCallbackContext(prevCtx);
    }
    ActiveCallbackContextGuard(const ActiveCallbackContextGuard&) = delete;
    ActiveCallbackContextGuard& operator=(const ActiveCallbackContextGuard&) = delete;
};

} // namespace ogmr::detail
