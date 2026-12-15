#pragma once

#include "alloc.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <utility>

#if defined(_MSC_VER)
#  pragma fp_contract(off)
#elif defined(__clang__)
#  pragma STDC FP_CONTRACT OFF
#endif

namespace ogmr::detail {

/* ========================================================================= */
/* 1. Exact Arbitrary-Precision Unsigned Integer (Base-2^32, AllocState)     */
/* ========================================================================= */

class BigUint {
public:
    explicit BigUint(AllocState a = AllocState{}) noexcept : limbs_(a) {}

    static BigUint fromU64(AllocState a, uint64_t v) {
        BigUint r(a);
        if (v == 0) return r;
        r.limbs_.push_back(static_cast<uint32_t>(v & 0xFFFFFFFFull));
        if (v >> 32) {
            r.limbs_.push_back(static_cast<uint32_t>(v >> 32));
        }
        return r;
    }

    const AllocState& allocState() const noexcept { return limbs_.allocState(); }
    bool isZero() const noexcept { return limbs_.empty(); }

    uint64_t bitLength() const noexcept {
        if (limbs_.empty()) return 0;
        const uint32_t top = limbs_.back();
        const unsigned topBits = 32u - static_cast<unsigned>(std::countl_zero(top));
        return static_cast<uint64_t>(limbs_.size() - 1) * 32ull + static_cast<uint64_t>(topBits);
    }

    uint64_t countTrailingZeroBits() const noexcept {
        if (limbs_.empty()) return 0;
        uint64_t tz = 0;
        for (uint32_t w : limbs_) {
            if (w == 0u) {
                tz += 32ull;
            } else {
                tz += static_cast<uint64_t>(std::countr_zero(w));
                break;
            }
        }
        return tz;
    }

    void addU64(uint64_t v) {
        if (v == 0) return;
        uint64_t carry = v;
        for (size_t i = 0; i < limbs_.size() && carry > 0; ++i) {
            const uint64_t sum = static_cast<uint64_t>(limbs_[i]) + (carry & 0xFFFFFFFFull);
            limbs_[i] = static_cast<uint32_t>(sum & 0xFFFFFFFFull);
            carry = (carry >> 32) + (sum >> 32);
        }
        while (carry > 0) {
            limbs_.push_back(static_cast<uint32_t>(carry & 0xFFFFFFFFull));
            carry >>= 32;
        }
    }

    void addInPlace(const BigUint& o) {
        if (o.isZero()) return;
        if (limbs_.size() < o.limbs_.size()) {
            limbs_.resize(o.limbs_.size(), 0u);
        }
        uint64_t carry = 0;
        for (size_t i = 0; i < o.limbs_.size(); ++i) {
            const uint64_t sum = static_cast<uint64_t>(limbs_[i]) +
                                 static_cast<uint64_t>(o.limbs_[i]) + carry;
            limbs_[i] = static_cast<uint32_t>(sum & 0xFFFFFFFFull);
            carry = sum >> 32;
        }
        for (size_t i = o.limbs_.size(); i < limbs_.size() && carry > 0; ++i) {
            const uint64_t sum = static_cast<uint64_t>(limbs_[i]) + carry;
            limbs_[i] = static_cast<uint32_t>(sum & 0xFFFFFFFFull);
            carry = sum >> 32;
        }
        if (carry > 0) {
            limbs_.push_back(static_cast<uint32_t>(carry));
        }
    }

    static BigUint add(const BigUint& a, const BigUint& b) {
        BigUint r = a;
        r.addInPlace(b);
        return r;
    }

    // Assumes *this >= o
    void subInPlace(const BigUint& o) {
        uint64_t borrow = 0;
        for (size_t i = 0; i < limbs_.size(); ++i) {
            const uint64_t rhs = (i < o.limbs_.size() ? static_cast<uint64_t>(o.limbs_[i]) : 0ull) + borrow;
            const uint64_t lhs = static_cast<uint64_t>(limbs_[i]);
            if (lhs >= rhs) {
                limbs_[i] = static_cast<uint32_t>(lhs - rhs);
                borrow = 0;
            } else {
                limbs_[i] = static_cast<uint32_t>((1ull << 32) + lhs - rhs);
                borrow = 1;
            }
        }
        trim();
    }

    static BigUint mul(const BigUint& a, const BigUint& b) {
        AllocState al = a.limbs_.allocState();
        BigUint r(al);
        if (a.isZero() || b.isZero()) return r;
        r.limbs_.assign(a.limbs_.size() + b.limbs_.size(), 0u);
        for (size_t i = 0; i < a.limbs_.size(); ++i) {
            uint64_t carry = 0;
            const uint64_t ai = a.limbs_[i];
            for (size_t j = 0; j < b.limbs_.size(); ++j) {
                const uint64_t cur = static_cast<uint64_t>(r.limbs_[i + j]) +
                                     ai * static_cast<uint64_t>(b.limbs_[j]) + carry;
                r.limbs_[i + j] = static_cast<uint32_t>(cur & 0xFFFFFFFFull);
                carry = cur >> 32;
            }
            size_t k = i + b.limbs_.size();
            while (carry > 0) {
                const uint64_t cur = static_cast<uint64_t>(r.limbs_[k]) + carry;
                r.limbs_[k] = static_cast<uint32_t>(cur & 0xFFFFFFFFull);
                carry = cur >> 32;
                ++k;
            }
        }
        r.trim();
        return r;
    }

    void shlInPlace(uint64_t bits) {
        if (isZero() || bits == 0) return;
        const size_t wordShift = static_cast<size_t>(bits / 32ull);
        const unsigned bitShift = static_cast<unsigned>(bits % 32ull);
        if (bitShift != 0) {
            uint32_t carry = 0;
            for (size_t i = 0; i < limbs_.size(); ++i) {
                const uint32_t w = limbs_[i];
                limbs_[i] = static_cast<uint32_t>((w << bitShift) | carry);
                carry = w >> (32u - bitShift);
            }
            if (carry != 0u) {
                limbs_.push_back(carry);
            }
        }
        if (wordShift > 0) {
            const size_t curSz = limbs_.size();
            limbs_.resize(curSz + wordShift, 0u);
            for (size_t i = curSz; i > 0; --i) {
                limbs_[i - 1 + wordShift] = limbs_[i - 1];
            }
            for (size_t i = 0; i < wordShift; ++i) {
                limbs_[i] = 0u;
            }
        }
        trim();
    }

    void shrInPlace(uint64_t bits) noexcept {
        if (isZero() || bits == 0) return;
        const size_t wordShift = static_cast<size_t>(bits / 32ull);
        const unsigned bitShift = static_cast<unsigned>(bits % 32ull);
        if (wordShift >= limbs_.size()) {
            limbs_.clear();
            return;
        }
        const size_t newSz = limbs_.size() - wordShift;
        if (bitShift == 0) {
            for (size_t i = 0; i < newSz; ++i) {
                limbs_[i] = limbs_[i + wordShift];
            }
        } else {
            for (size_t i = 0; i < newSz; ++i) {
                const uint32_t lo = limbs_[i + wordShift] >> bitShift;
                const uint32_t hi = (i + wordShift + 1 < limbs_.size())
                    ? (limbs_[i + wordShift + 1] << (32u - bitShift))
                    : 0u;
                limbs_[i] = lo | hi;
            }
        }
        limbs_.resize(newSz);
        trim();
    }

    static BigUint pow2(AllocState a, uint64_t expBits) {
        BigUint r(a);
        const size_t wordIdx = static_cast<size_t>(expBits / 32ull);
        const unsigned bitIdx = static_cast<unsigned>(expBits % 32ull);
        r.limbs_.assign(wordIdx + 1, 0u);
        r.limbs_[wordIdx] = (1u << bitIdx);
        return r;
    }

    // Overflow-free comparison of (a * 2^shiftA) vs (b * 2^shiftB) without allocating.
    // Cancels common shift first so at least one remaining shift is zero (eliminating uint64_t wrap).
    static int cmpShifted(const BigUint& a, uint64_t shiftA,
                          const BigUint& b, uint64_t shiftB) noexcept {
        if (a.isZero() && b.isZero()) return 0;
        if (a.isZero()) return -1;
        if (b.isZero()) return 1;

        const uint64_t common = (shiftA < shiftB) ? shiftA : shiftB;
        shiftA -= common;
        shiftB -= common;

        const uint64_t blA = a.bitLength();
        const uint64_t blB = b.bitLength();
        uint64_t commonLen = 0;
        if (shiftA > 0) {
            // Compare (blA + shiftA) vs blB without overflow
            if (blB <= blA) return 1;
            const uint64_t gap = blB - blA;
            if (shiftA != gap) return (shiftA < gap) ? -1 : 1;
            commonLen = blB;
        } else if (shiftB > 0) {
            // Compare blA vs (blB + shiftB) without overflow
            if (blA <= blB) return -1;
            const uint64_t gap = blA - blB;
            if (gap != shiftB) return (gap < shiftB) ? -1 : 1;
            commonLen = blA;
        } else {
            if (blA != blB) return (blA < blB) ? -1 : 1;
            commonLen = blA;
        }

        auto getBit = [](const BigUint& x, uint64_t sh, uint64_t bitPos) noexcept -> uint32_t {
            if (bitPos < sh) return 0u;
            const uint64_t p = bitPos - sh;
            const size_t wi = static_cast<size_t>(p / 32ull);
            if (wi >= x.limbs_.size()) return 0u;
            return (x.limbs_[wi] >> static_cast<unsigned>(p % 32ull)) & 1u;
        };

        for (uint64_t pos = commonLen; pos > 0; --pos) {
            const uint32_t ba = getBit(a, shiftA, pos - 1);
            const uint32_t bb = getBit(b, shiftB, pos - 1);
            if (ba != bb) return (ba < bb) ? -1 : 1;
        }
        return 0;
    }

    static int cmp(const BigUint& a, const BigUint& b) noexcept {
        if (a.limbs_.size() != b.limbs_.size()) {
            return (a.limbs_.size() < b.limbs_.size()) ? -1 : 1;
        }
        for (size_t i = a.limbs_.size(); i > 0; --i) {
            if (a.limbs_[i - 1] != b.limbs_[i - 1]) {
                return (a.limbs_[i - 1] < b.limbs_[i - 1]) ? -1 : 1;
            }
        }
        return 0;
    }

    // Approximate top-53-bit conversion to (double mant in [0.5, 1.0), int64_t exp2)
    std::pair<double, int64_t> toScaledDouble() const noexcept {
        if (limbs_.empty()) return {0.0, 0};
        const uint64_t bl = bitLength();
        uint64_t top64 = 0;
        const uint64_t startBit = (bl > 64ull) ? (bl - 64ull) : 0ull;
        for (uint64_t pos = bl; pos > startBit; --pos) {
            const uint64_t p = pos - 1;
            const size_t wi = static_cast<size_t>(p / 32ull);
            const uint32_t bit = (limbs_[wi] >> static_cast<unsigned>(p % 32ull)) & 1u;
            top64 = (top64 << 1) | bit;
        }
        int e = 0;
        const double m = std::frexp(static_cast<double>(top64), &e);
        return {m, static_cast<int64_t>(startBit) + static_cast<int64_t>(e)};
    }

    bool operator<(const BigUint& o) const noexcept { return cmp(*this, o) < 0; }
    bool operator==(const BigUint& o) const noexcept { return cmp(*this, o) == 0; }
    bool operator!=(const BigUint& o) const noexcept { return cmp(*this, o) != 0; }

private:
    void trim() noexcept {
        while (!limbs_.empty() && limbs_.back() == 0u) {
            limbs_.pop_back();
        }
    }

    CoreVec<uint32_t> limbs_;
};

/* ========================================================================= */
/* 2. Exact Positive Rational (num / den) * 2^exp2 — Exact Single Rounding   */
/* ========================================================================= */

struct ExactPosRat {
    BigUint num;
    BigUint den;
    int64_t exp2 = 0;

    explicit ExactPosRat(AllocState a = AllocState{})
        : num(BigUint::fromU64(a, 1ull)), den(BigUint::fromU64(a, 1ull)), exp2(0) {}

    ExactPosRat(BigUint n, BigUint d, int64_t e) noexcept
        : num(std::move(n)), den(std::move(d)), exp2(e) {
        normalize();
    }

    const AllocState& allocState() const noexcept { return num.allocState(); }
    bool isZero() const noexcept { return num.isZero(); }

    void normalize() noexcept {
        if (num.isZero()) {
            exp2 = 0;
            return;
        }
        const uint64_t tzn = num.countTrailingZeroBits();
        if (tzn > 0) {
            num.shrInPlace(tzn);
            exp2 += static_cast<int64_t>(tzn);
        }
        const uint64_t tzd = den.countTrailingZeroBits();
        if (tzd > 0) {
            den.shrInPlace(tzd);
            exp2 -= static_cast<int64_t>(tzd);
        }
    }

    static ExactPosRat zero(AllocState a) {
        return ExactPosRat(BigUint(a), BigUint::fromU64(a, 1ull), 0);
    }

    static ExactPosRat one(AllocState a) {
        return ExactPosRat(BigUint::fromU64(a, 1ull), BigUint::fromU64(a, 1ull), 0);
    }

    // Exact conversion from any positive finite IEEE-754 double x = m * 2^e
    static ExactPosRat fromPositiveDouble(AllocState a, double x) {
        int e = 0;
        const double frac = std::frexp(x, &e); // frac in [0.5, 1.0), x = frac * 2^e
        const uint64_t mant = static_cast<uint64_t>(std::ldexp(frac, 53));
        return ExactPosRat(BigUint::fromU64(a, mant), BigUint::fromU64(a, 1ull),
                           static_cast<int64_t>(e) - 53);
    }

    // Exact conversion of (1 - loss) for finite loss in [0, 1)
    static ExactPosRat fromOneMinusLoss(AllocState a, double loss) {
        if (loss <= 0.0) return one(a);
        int e = 0;
        const double frac = std::frexp(loss, &e);
        const uint64_t mant = static_cast<uint64_t>(std::ldexp(frac, 53));
        const uint64_t shift = static_cast<uint64_t>(53 - e);
        BigUint n = BigUint::pow2(a, shift);
        BigUint m = BigUint::fromU64(a, mant);
        n.subInPlace(m);
        return ExactPosRat(std::move(n), BigUint::fromU64(a, 1ull), -static_cast<int64_t>(shift));
    }

    static ExactPosRat mul(const ExactPosRat& a, const ExactPosRat& b) {
        if (a.isZero() || b.isZero()) return zero(a.allocState());
        return ExactPosRat(BigUint::mul(a.num, b.num), BigUint::mul(a.den, b.den), a.exp2 + b.exp2);
    }

    static ExactPosRat div(const ExactPosRat& a, const ExactPosRat& b) {
        if (a.isZero()) return zero(a.allocState());
        return ExactPosRat(BigUint::mul(a.num, b.den), BigUint::mul(a.den, b.num), a.exp2 - b.exp2);
    }

    static ExactPosRat add(const ExactPosRat& a, const ExactPosRat& b) {
        if (a.isZero()) return b;
        if (b.isZero()) return a;
        BigUint lhs = BigUint::mul(a.num, b.den);
        BigUint rhs = BigUint::mul(b.num, a.den);
        BigUint commonDen = BigUint::mul(a.den, b.den);
        int64_t baseExp = 0;
        if (a.exp2 >= b.exp2) {
            lhs.shlInPlace(static_cast<uint64_t>(a.exp2 - b.exp2));
            baseExp = b.exp2;
        } else {
            rhs.shlInPlace(static_cast<uint64_t>(b.exp2 - a.exp2));
            baseExp = a.exp2;
        }
        lhs.addInPlace(rhs);
        return ExactPosRat(std::move(lhs), std::move(commonDen), baseExp);
    }

    static int cmp(const ExactPosRat& a, const ExactPosRat& b) {
        if (a.isZero() && b.isZero()) return 0;
        if (a.isZero()) return -1;
        if (b.isZero()) return 1;
        BigUint lhs = BigUint::mul(a.num, b.den);
        BigUint rhs = BigUint::mul(b.num, a.den);
        if (a.exp2 >= b.exp2) {
            return BigUint::cmpShifted(lhs, static_cast<uint64_t>(a.exp2 - b.exp2), rhs, 0ull);
        }
        return BigUint::cmpShifted(lhs, 0ull, rhs, static_cast<uint64_t>(b.exp2 - a.exp2));
    }

    int cmpOne() const {
        if (isZero()) return -1;
        if (exp2 >= 0) {
            return BigUint::cmpShifted(num, static_cast<uint64_t>(exp2), den, 0ull);
        }
        return BigUint::cmpShifted(num, 0ull, den, static_cast<uint64_t>(-exp2));
    }

    // Exact single-rounded IEEE-754 binary64 round-to-nearest-even conversion using exact remainder.
    // Eliminates double-rounding on all rationals such as (2^54 + 3) / (2^54 + 1) -> 1.0.
    double toDouble() const {
        if (num.isZero()) return 0.0;
        if (den.isZero()) return std::numeric_limits<double>::infinity();

        const int64_t bn = static_cast<int64_t>(num.bitLength());
        const int64_t bd = static_cast<int64_t>(den.bitLength());
        const int64_t e0 = bn - bd;
        const int c0 = (e0 >= 0)
            ? BigUint::cmpShifted(num, 0ull, den, static_cast<uint64_t>(e0))
            : BigUint::cmpShifted(num, static_cast<uint64_t>(-e0), den, 0ull);
        const int64_t qExp = (c0 >= 0) ? e0 : (e0 - 1);
        // Overflow-safe range check before computing E = qExp + exp2 (handles exp2 == INT64_MAX/MIN)
        if (qExp >= 0) {
            if (exp2 > 1023 - qExp) return std::numeric_limits<double>::infinity();
        } else {
            if (exp2 < -1075 - qExp) return 0.0;
        }
        int64_t E = qExp + exp2; // Exact floor(log2(val)) so 2^E <= val < 2^(E+1)

        if (E > 1023) return std::numeric_limits<double>::infinity();
        if (E < -1075) return 0.0;
        if (E == -1075) {
            // val in [2^-1075, 2^-1074): tie at 2^-1075 rounds to even (0.0); > 2^-1075 rounds up to denorm_min
            const int cHalf = (qExp >= 0)
                ? BigUint::cmpShifted(num, 0ull, den, static_cast<uint64_t>(qExp))
                : BigUint::cmpShifted(num, static_cast<uint64_t>(-qExp), den, 0ull);
            return (cHalf > 0) ? std::numeric_limits<double>::denorm_min() : 0.0;
        }

        const int p = (E >= -1022) ? 53 : static_cast<int>(E + 1075); // p in [1, 53]
        const int64_t s = static_cast<int64_t>(p - 1) - qExp;

        BigUint R = num;
        BigUint B = den;
        if (s > 0) {
            R.shlInPlace(static_cast<uint64_t>(s));
        } else if (s < 0) {
            B.shlInPlace(static_cast<uint64_t>(-s));
        }

        // Exact p-bit binary long division: 2^(p-1) <= R / B < 2^p
        uint64_t q = 0;
        BigUint D = B;
        if (p > 1) {
            D.shlInPlace(static_cast<uint64_t>(p - 1));
        }
        for (int k = p - 1; k >= 0; --k) {
            if (BigUint::cmp(R, D) >= 0) {
                R.subInPlace(D);
                q |= (1ull << static_cast<unsigned>(k));
            }
            if (k > 0) {
                D.shrInPlace(1ull);
            }
        }

        // Exact round-to-nearest-even using exact remainder R (0 <= R < B)
        const int remCmp = BigUint::cmpShifted(R, 1ull, B, 0ull);
        if (remCmp > 0 || (remCmp == 0 && (q & 1ull) != 0ull)) {
            ++q;
        }

        if (E >= -1022) {
            if (q == (1ull << 53)) {
                q >>= 1;
                ++E;
            }
            if (E > 1023) return std::numeric_limits<double>::infinity();
            const uint64_t bits =
                (static_cast<uint64_t>(E + 1023) << 52) | (q & 0x000FFFFFFFFFFFFFull);
            return std::bit_cast<double>(bits);
        }
        // Subnormal (E in [-1074, -1023]): q == 2^52 naturally encodes 2^-1022 (exp=1, frac=0)
        return std::bit_cast<double>(q);
    }
};

/* ========================================================================= */
/* 3. Exact Non-Negative Bandwidth (Finite ExactPosRat or +INFINITY)         */
/* ========================================================================= */

struct ExactBw {
    bool isInf = true;
    ExactPosRat val;

    explicit ExactBw(AllocState a = AllocState{}) : isInf(true), val(ExactPosRat::one(a)) {}
    ExactBw(bool inf, ExactPosRat v) noexcept : isInf(inf), val(std::move(v)) {}

    static ExactBw infinity(AllocState a) { return ExactBw(true, ExactPosRat::one(a)); }
    static ExactBw zero(AllocState a) { return ExactBw(false, ExactPosRat::zero(a)); }

    static ExactBw fromDouble(AllocState a, double x) {
        if (std::isinf(x) && x > 0.0) return infinity(a);
        if (!(x > 0.0)) return zero(a);
        return ExactBw(false, ExactPosRat::fromPositiveDouble(a, x));
    }

    static ExactBw fromExactPosRat(const ExactPosRat& r) {
        return ExactBw(false, r);
    }

    bool isZero() const noexcept { return !isInf && val.isZero(); }

    static ExactBw min(const ExactBw& a, const ExactBw& b) {
        if (a.isInf) return b;
        if (b.isInf) return a;
        return (ExactPosRat::cmp(a.val, b.val) <= 0) ? a : b;
    }

    static ExactBw mul(const ExactBw& a, const ExactBw& b) {
        if (a.isZero() || b.isZero()) return zero(a.val.allocState());
        if (a.isInf || b.isInf) return infinity(a.val.allocState());
        return ExactBw(false, ExactPosRat::mul(a.val, b.val));
    }

    static ExactBw divPos(const ExactBw& num, const ExactBw& den) {
        if (num.isInf) return infinity(num.val.allocState());
        if (num.isZero()) return zero(num.val.allocState());
        if (den.isInf) return zero(num.val.allocState());
        if (den.isZero()) return infinity(num.val.allocState());
        return ExactBw(false, ExactPosRat::div(num.val, den.val));
    }

    static ExactBw add(const ExactBw& a, const ExactBw& b) {
        if (a.isInf || b.isInf) return infinity(a.val.allocState());
        if (a.isZero()) return b;
        if (b.isZero()) return a;
        return ExactBw(false, ExactPosRat::add(a.val, b.val));
    }

    // Explicit binary64 ABI projection for topologyBandwidth:
    //  - +INFINITY strictly iff mathematically unbounded (isInf == true)
    //  - Finite capacities project via single-rounded IEEE-754 double clamped to [denorm_min, DBL_MAX]
    double projectTopoB() const {
        if (isInf) return std::numeric_limits<double>::infinity();
        const double d = val.toDouble();
        if (!std::isfinite(d)) return std::numeric_limits<double>::max();
        if (!(d > 0.0)) return std::numeric_limits<double>::denorm_min();
        return d;
    }
};

/* ========================================================================= */
/* 4. Extended-Exponent Non-Negative Scalar (O(1), Zero Alloc, Zero Interm.) */
/* ========================================================================= */

struct ScaledPos {
    bool isInf = false;
    double mant = 0.0; // 0.0 or normalized in [0.5, 1.0)
    int64_t exp2 = 0;

    static ScaledPos zero() noexcept { return ScaledPos{false, 0.0, 0}; }
    static ScaledPos infinity() noexcept { return ScaledPos{true, 0.0, 0}; }

    static ScaledPos fromDouble(double x) noexcept {
        if (std::isinf(x) && x > 0.0) return infinity();
        if (!(x > 0.0)) return zero();
        int e = 0;
        const double m = std::frexp(x, &e);
        return ScaledPos{false, m, static_cast<int64_t>(e)};
    }

    static ScaledPos fromExactPosRat(const ExactPosRat& r) noexcept {
        auto [mn, en] = r.num.toScaledDouble();
        auto [md, ed] = r.den.toScaledDouble();
        if (mn == 0.0) return zero();
        if (md == 0.0) return infinity();
        int e = 0;
        const double m = std::frexp(mn / md, &e);
        return ScaledPos{false, m, (en - ed) + r.exp2 + static_cast<int64_t>(e)};
    }

    bool isZero() const noexcept { return !isInf && mant == 0.0; }

    static int cmp(ScaledPos a, ScaledPos b) noexcept {
        if (a.isInf && b.isInf) return 0;
        if (a.isInf) return 1;
        if (b.isInf) return -1;
        if (a.isZero() && b.isZero()) return 0;
        if (a.isZero()) return -1;
        if (b.isZero()) return 1;
        if (a.exp2 != b.exp2) return (a.exp2 < b.exp2) ? -1 : 1;
        if (a.mant != b.mant) return (a.mant < b.mant) ? -1 : 1;
        return 0;
    }

    static ScaledPos mul(ScaledPos a, ScaledPos b) noexcept {
        if (a.isZero() || b.isZero()) return zero();
        if (a.isInf || b.isInf) return infinity();
        int e = 0;
        const double m = std::frexp(a.mant * b.mant, &e);
        return ScaledPos{false, m, a.exp2 + b.exp2 + static_cast<int64_t>(e)};
    }

    static ScaledPos divPos(ScaledPos num, ScaledPos den) noexcept {
        if (num.isInf) return infinity();
        if (num.isZero()) return zero();
        if (den.isInf) return zero();
        if (den.isZero()) return infinity();
        int e = 0;
        const double m = std::frexp(num.mant / den.mant, &e);
        return ScaledPos{false, m, num.exp2 - den.exp2 + static_cast<int64_t>(e)};
    }

    static ScaledPos min(ScaledPos a, ScaledPos b) noexcept {
        return (cmp(a, b) <= 0) ? a : b;
    }

    static ScaledPos max(ScaledPos a, ScaledPos b) noexcept {
        return (cmp(a, b) >= 0) ? a : b;
    }

    // Overflow/underflow-safe exp(-x) for finite x >= 0 across the full Kulisch dynamic range [0, 1600].
    // Uses Cody-Waite split of ln(2) so curA * exp(-40..1600) stays accurate to 53 bits instead of saturating to 0.
    static ScaledPos expNeg(double x) noexcept {
        if (!(x > 0.0)) return fromDouble(1.0);
        if (!std::isfinite(x) || x > 1600.0) return zero();
        static constexpr double kInvLn2 = 1.44269504088896340736;
        static constexpr double kLn2Hi  = 0x1.62e42fee00000p-1;  // upper 33 bits of ln(2)
        static constexpr double kLn2Lo  = 0x1.a39ef35793c76p-33; // exact residual of ln(2)
        const int64_t k = static_cast<int64_t>(std::floor(x * kInvLn2));
        const double r = (x - static_cast<double>(k) * kLn2Hi) - static_cast<double>(k) * kLn2Lo;
        ScaledPos s = fromDouble(std::exp(-r));
        if (!s.isZero() && !s.isInf) {
            s.exp2 -= k;
        }
        return s;
    }

    bool fitsFiniteDouble() const noexcept {
        if (isInf) return false;
        if (mant == 0.0) return true;
        if (exp2 > 1024) return false;
        if (exp2 < 1024) return true;
        return std::isfinite(std::ldexp(mant, static_cast<int>(exp2)));
    }

    double toDouble() const noexcept {
        if (isInf) return std::numeric_limits<double>::infinity();
        if (mant == 0.0) return 0.0;
        if (exp2 > 1024) return std::numeric_limits<double>::infinity();
        if (exp2 < -1076) return 0.0;
        return std::ldexp(mant, static_cast<int>(exp2));
    }
};

/* ========================================================================= */
/* 5. Exact Fixed-Point Kulisch Superaccumulator (272B, Zero Alloc/FP Ops)   */
/* ========================================================================= */

class ExactScalar {
public:
    // Fixed-point two's-complement accumulator over bit positions [-1088, +1087]:
    //  - 34 fractional words (1088 bits; IEEE-754 subnormal 2^-1074 is bit 14)
    //  - 34 integer words (1088 bits; DBL_MAX top bit 2^1023 is bit 2111 -> 63 bits signed headroom!)
    // Zero FP arithmetic, zero twoSum overflow/NaN near DBL_MAX, zero aliasing,
    // and exact single-rounded IEEE-754 round-to-nearest-even toDouble().
    static constexpr size_t kFracWords = 34;
    static constexpr size_t kIntWords  = 34;
    static constexpr size_t kWords     = kFracWords + kIntWords; // 68 words = 272 bytes
    static constexpr int    kFracBits  = static_cast<int>(kFracWords * 32); // 1088
    static constexpr int    kMaxPosBit = static_cast<int>(kWords * 32u) - 2; // 2174 (bit 2175 is sign)

    ExactScalar() noexcept = default;

    explicit ExactScalar(double v) noexcept {
        set(v);
    }

    static ExactScalar smallestPositive() noexcept {
        ExactScalar out;
        out.words_[0] = 1u; // 2^-1088 (1 Kulisch LSB)
        return out;
    }

    void set(double v) noexcept {
        clear();
        add(v);
    }

    // Construct ExactScalar from any finite non-negative ScaledPos across the full signed fixed-point grid
    // [2^-1088, (2 - 2^-52) * 2^1086] with exact RNE rounding below 2^-1088 (so denorm_min at bit 14 is exact!).
    static ExactScalar fromScaledPos(ScaledPos s) noexcept {
        ExactScalar out;
        if (s.isInf) {
            out.set(std::numeric_limits<double>::infinity());
            return out;
        }
        if (s.isZero()) return out;
        // Guard s.exp2 BEFORE computing topBit64 so INT64_MAX / INT64_MIN never signed-overflow!
        if (s.exp2 > 1087) {
            out.set(std::numeric_limits<double>::infinity());
            return out;
        }
        if (s.exp2 < -1088) {
            return out; // strictly < 2^-1089 -> rounds to 0
        }
        // s = s.mant * 2^s.exp2 with s.mant in [0.5, 1.0) -> mant = s.mant * 2^53 in [2^52, 2^53 - 1]
        const uint64_t mant = static_cast<uint64_t>(std::ldexp(s.mant, 53));
        const int64_t topBit64 = (s.exp2 - 1) + static_cast<int64_t>(kFracBits);
        if (topBit64 < -1) {
            return out; // strictly < 2^-1089 -> rounds to 0
        }
        if (topBit64 > static_cast<int64_t>(kMaxPosBit)) {
            out.set(std::numeric_limits<double>::infinity());
            return out;
        }
        if (topBit64 == -1) {
            // s in [0.5 * 2^-1088, 2^-1088): tie at 2^52 rounds to even (0); strictly above rounds to 2^-1088
            if (mant > (1ull << 52)) {
                out.words_[0] = 1u;
            }
            return out;
        }
        const int64_t lsbBit64 = topBit64 - 52;
        if (lsbBit64 < 0) {
            // Sub-grid rounding for 0 <= topBit64 <= 51 (covers denorm_min at topBit=14 with 0 error!)
            const unsigned r = static_cast<unsigned>(-lsbBit64); // in [1, 52]
            uint64_t q = mant >> r;
            const bool guard = ((mant >> (r - 1u)) & 1ull) != 0ull;
            const bool sticky = (r > 1u) && ((mant & ((1ull << (r - 1u)) - 1ull)) != 0ull);
            if (guard && (sticky || (q & 1ull) != 0ull)) {
                ++q;
            }
            out.words_[0] = static_cast<uint32_t>(q & 0xFFFFFFFFull);
            out.words_[1] = static_cast<uint32_t>(q >> 32);
            return out;
        }
        const int bitIdx = static_cast<int>(lsbBit64); // in [0, 2122], topBit <= 2174
        const size_t w = static_cast<size_t>(bitIdx >> 5);
        const unsigned b = static_cast<unsigned>(bitIdx & 31);
        const uint32_t d0 = static_cast<uint32_t>((mant << b) & 0xFFFFFFFFull);
        const uint64_t hi = (b == 0u) ? (mant >> 32) : (mant >> (32u - b));
        const uint32_t d1 = static_cast<uint32_t>(hi & 0xFFFFFFFFull);
        const uint32_t d2 = static_cast<uint32_t>(hi >> 32);
        const uint32_t ds[3] = {d0, d1, d2};
        uint64_t carry = 0;
        for (size_t k = 0; k < 3 && (w + k) < kWords; ++k) {
            const uint64_t sum = static_cast<uint64_t>(out.words_[w + k]) +
                                 static_cast<uint64_t>(ds[k]) + carry;
            out.words_[w + k] = static_cast<uint32_t>(sum & 0xFFFFFFFFull);
            carry = sum >> 32;
        }
        for (size_t idx = w + 3; idx < kWords && carry != 0; ++idx) {
            const uint64_t sum = static_cast<uint64_t>(out.words_[idx]) + carry;
            out.words_[idx] = static_cast<uint32_t>(sum & 0xFFFFFFFFull);
            carry = sum >> 32;
        }
        return out;
    }

    void clear() noexcept {
        words_.fill(0u);
        nonFinite_ = false;
        nonFiniteVal_ = 0.0;
    }

    bool isFinite() const noexcept { return !nonFinite_; }

    void add(double v) noexcept {
        const uint64_t bits = std::bit_cast<uint64_t>(v);
        const bool neg = (bits >> 63) != 0u;
        const uint32_t expBits = static_cast<uint32_t>((bits >> 52) & 0x7FFu);
        const uint64_t fracBits = bits & 0x000FFFFFFFFFFFFFull;

        if (nonFinite_) {
            nonFiniteVal_ += v;
            return;
        }
        if (expBits == 0x7FFu) {
            nonFinite_ = true;
            nonFiniteVal_ = v;
            words_.fill(0u);
            return;
        }
        uint64_t mant = 0;
        int exp2 = 0;
        if (expBits == 0u) {
            if (fracBits == 0u) return; // exact +/-0.0
            mant = fracBits;
            exp2 = -1074;
        } else {
            mant = (1ull << 52) | fracBits;
            exp2 = static_cast<int>(expBits) - 1023 - 52;
        }

        const int bitIdx = exp2 + kFracBits; // in [14, 2059]
        const size_t w = static_cast<size_t>(bitIdx >> 5); // in [0, 64]
        const unsigned b = static_cast<unsigned>(bitIdx & 31);

        const uint32_t d0 = static_cast<uint32_t>((mant << b) & 0xFFFFFFFFull);
        const uint64_t hi = (b == 0u) ? (mant >> 32) : (mant >> (32u - b));
        const uint32_t d1 = static_cast<uint32_t>(hi & 0xFFFFFFFFull);
        const uint32_t d2 = static_cast<uint32_t>(hi >> 32);

        const bool oldNeg = (words_[kWords - 1] >> 31) != 0u;
        if (!neg) {
            uint64_t carry = 0;
            const uint32_t ds[3] = {d0, d1, d2};
            for (size_t k = 0; k < 3; ++k) {
                const uint64_t sum = static_cast<uint64_t>(words_[w + k]) +
                                     static_cast<uint64_t>(ds[k]) + carry;
                words_[w + k] = static_cast<uint32_t>(sum & 0xFFFFFFFFull);
                carry = sum >> 32;
            }
            for (size_t idx = w + 3; idx < kWords && carry != 0; ++idx) {
                const uint64_t sum = static_cast<uint64_t>(words_[idx]) + carry;
                words_[idx] = static_cast<uint32_t>(sum & 0xFFFFFFFFull);
                carry = sum >> 32;
            }
        } else {
            uint64_t borrow = 0;
            const uint32_t ds[3] = {d0, d1, d2};
            for (size_t k = 0; k < 3; ++k) {
                const uint64_t rhs = static_cast<uint64_t>(ds[k]) + borrow;
                const uint64_t lhs = static_cast<uint64_t>(words_[w + k]);
                if (lhs >= rhs) {
                    words_[w + k] = static_cast<uint32_t>(lhs - rhs);
                    borrow = 0;
                } else {
                    words_[w + k] = static_cast<uint32_t>((1ull << 32) + lhs - rhs);
                    borrow = 1;
                }
            }
            for (size_t idx = w + 3; idx < kWords && borrow != 0; ++idx) {
                const uint64_t lhs = static_cast<uint64_t>(words_[idx]);
                if (lhs >= borrow) {
                    words_[idx] = static_cast<uint32_t>(lhs - borrow);
                    borrow = 0;
                } else {
                    words_[idx] = static_cast<uint32_t>((1ull << 32) + lhs - borrow);
                    borrow = 1;
                }
            }
        }
        const bool newNeg = (words_[kWords - 1] >> 31) != 0u;
        if (oldNeg == neg && newNeg != oldNeg) {
            nonFinite_ = true;
            nonFiniteVal_ = oldNeg ? -std::numeric_limits<double>::infinity()
                                   : std::numeric_limits<double>::infinity();
            words_.fill(0u);
        }
    }

    void sub(double v) noexcept {
        add(-v);
    }

    void add(const ExactScalar& o) noexcept {
        if (this == &o) {
            if (nonFinite_) {
                nonFiniteVal_ += nonFiniteVal_;
                return;
            }
            const bool oldNeg = (words_[kWords - 1] >> 31) != 0u;
            // Exact doubling in place (zero self-aliasing)
            uint32_t carry = 0;
            for (size_t i = 0; i < kWords; ++i) {
                const uint32_t w = words_[i];
                words_[i] = static_cast<uint32_t>((w << 1) | carry);
                carry = w >> 31;
            }
            const bool newNeg = (words_[kWords - 1] >> 31) != 0u;
            if (newNeg != oldNeg) {
                nonFinite_ = true;
                nonFiniteVal_ = oldNeg ? -std::numeric_limits<double>::infinity()
                                       : std::numeric_limits<double>::infinity();
                words_.fill(0u);
            }
            return;
        }
        if (nonFinite_) {
            // Adding any finite ExactScalar (even +/-2^1086) to +/-Inf preserves +/-Inf without NaN!
            if (o.nonFinite_) {
                nonFiniteVal_ += o.nonFiniteVal_;
            }
            return;
        }
        if (o.nonFinite_) {
            nonFinite_ = true;
            nonFiniteVal_ = o.nonFiniteVal_;
            words_.fill(0u);
            return;
        }
        const bool oldNeg = (words_[kWords - 1] >> 31) != 0u;
        const bool rhsNeg = (o.words_[kWords - 1] >> 31) != 0u;
        uint64_t carry = 0;
        for (size_t i = 0; i < kWords; ++i) {
            const uint64_t sum = static_cast<uint64_t>(words_[i]) +
                                 static_cast<uint64_t>(o.words_[i]) + carry;
            words_[i] = static_cast<uint32_t>(sum & 0xFFFFFFFFull);
            carry = sum >> 32;
        }
        const bool newNeg = (words_[kWords - 1] >> 31) != 0u;
        if (oldNeg == rhsNeg && newNeg != oldNeg) {
            nonFinite_ = true;
            nonFiniteVal_ = oldNeg ? -std::numeric_limits<double>::infinity()
                                   : std::numeric_limits<double>::infinity();
            words_.fill(0u);
        }
    }

    void sub(const ExactScalar& o) noexcept {
        if (this == &o) {
            if (nonFinite_) {
                nonFiniteVal_ -= nonFiniteVal_; // Inf - Inf -> NaN
                return;
            }
            clear();
            return;
        }
        if (nonFinite_) {
            // Subtracting any finite ExactScalar (even +/-2^1086) from +/-Inf preserves +/-Inf without NaN!
            if (o.nonFinite_) {
                nonFiniteVal_ -= o.nonFiniteVal_;
            }
            return;
        }
        if (o.nonFinite_) {
            nonFinite_ = true;
            nonFiniteVal_ = -o.nonFiniteVal_;
            words_.fill(0u);
            return;
        }
        const bool oldNeg = (words_[kWords - 1] >> 31) != 0u;
        const bool rhsNeg = (o.words_[kWords - 1] >> 31) != 0u;
        uint64_t borrow = 0;
        for (size_t i = 0; i < kWords; ++i) {
            const uint64_t rhs = static_cast<uint64_t>(o.words_[i]) + borrow;
            const uint64_t lhs = static_cast<uint64_t>(words_[i]);
            if (lhs >= rhs) {
                words_[i] = static_cast<uint32_t>(lhs - rhs);
                borrow = 0;
            } else {
                words_[i] = static_cast<uint32_t>((1ull << 32) + lhs - rhs);
                borrow = 1;
            }
        }
        const bool newNeg = (words_[kWords - 1] >> 31) != 0u;
        if (oldNeg != rhsNeg && newNeg != oldNeg) {
            nonFinite_ = true;
            nonFiniteVal_ = oldNeg ? -std::numeric_limits<double>::infinity()
                                   : std::numeric_limits<double>::infinity();
            words_.fill(0u);
        }
    }

    // Exact sign: -1, 0, +1 (0 if NaN)
    int sign() const noexcept {
        if (nonFinite_) {
            if (std::isnan(nonFiniteVal_)) return 0;
            return (nonFiniteVal_ > 0.0) ? 1 : -1;
        }
        if ((words_[kWords - 1] >> 31) != 0u) return -1;
        for (size_t i = kWords; i > 0; --i) {
            if (words_[i - 1] != 0u) return 1;
        }
        return 0;
    }

    bool isZero() const noexcept { return !nonFinite_ && sign() == 0; }
    bool isPositive() const noexcept { return sign() > 0; }
    bool isNegative() const noexcept { return sign() < 0; }

    void clampNonneg() noexcept {
        if (nonFinite_) {
            if (std::isnan(nonFiniteVal_) || nonFiniteVal_ <= 0.0) clear();
            return;
        }
        if ((words_[kWords - 1] >> 31) != 0u) clear();
    }

    // Overflow-free direct sign + word comparison (never subtracts, so (+2^1086).cmp(-2^1086) never wraps!)
    int cmp(const ExactScalar& rhs) const noexcept {
        if (nonFinite_ || rhs.nonFinite_) {
            if ((nonFinite_ && std::isnan(nonFiniteVal_)) ||
                (rhs.nonFinite_ && std::isnan(rhs.nonFiniteVal_))) {
                return 0;
            }
            const int aInf = nonFinite_ ? ((nonFiniteVal_ > 0.0) ? 1 : -1) : 0;
            const int bInf = rhs.nonFinite_ ? ((rhs.nonFiniteVal_ > 0.0) ? 1 : -1) : 0;
            if (aInf != bInf) return (aInf < bInf) ? -1 : 1;
            return 0;
        }
        const bool negA = (words_[kWords - 1] >> 31) != 0u;
        const bool negB = (rhs.words_[kWords - 1] >> 31) != 0u;
        if (negA != negB) return negA ? -1 : 1;
        for (size_t i = kWords; i > 0; --i) {
            const uint32_t a = words_[i - 1];
            const uint32_t b = rhs.words_[i - 1];
            if (a != b) return (a < b) ? -1 : 1;
        }
        return 0;
    }

    int cmp(double rhs) const noexcept {
        return cmp(ExactScalar(rhs));
    }

    // Exact magnitude as overflow-free ScaledPos (handles values > DBL_MAX cleanly)
    ScaledPos absToScaledPos() const noexcept {
        if (nonFinite_) {
            if (std::isnan(nonFiniteVal_)) return ScaledPos::zero();
            return ScaledPos::infinity();
        }
        std::array<uint32_t, kWords> mag{};
        const bool neg = extractMagnitude(mag);
        (void)neg;
        int topBit = findTopBit(mag);
        if (topBit < 0) return ScaledPos::zero();

        const int64_t E = static_cast<int64_t>(topBit) - static_cast<int64_t>(kFracBits);
        const int lsbBit = topBit - 52;
        uint64_t sig = extractBitsSafe(mag, lsbBit, 53);
        const bool guard = getBitSafe(mag, lsbBit - 1);
        const bool sticky = hasBitBelowSafe(mag, lsbBit - 1);
        int64_t expOut = E + 1;
        if (guard && (sticky || (sig & 1ull) != 0ull)) {
            ++sig;
            if (sig == (1ull << 53)) {
                sig >>= 1;
                ++expOut;
            }
        }
        const double mant = std::ldexp(static_cast<double>(sig), -53); // in [0.5, 1.0)
        return ScaledPos{false, mant, expOut};
    }

    ScaledPos toScaledPos() const noexcept {
        if (!isPositive()) return ScaledPos::zero();
        return absToScaledPos();
    }

    // Exact single-rounded IEEE-754 binary64 round-to-nearest-even conversion
    double toDouble() const noexcept {
        if (nonFinite_) return nonFiniteVal_;
        std::array<uint32_t, kWords> mag{};
        const bool neg = extractMagnitude(mag);
        const int topBit = findTopBit(mag);
        if (topBit < 0) return 0.0;

        int E = topBit - kFracBits; // Exact floor(log2(|x|))
        const uint64_t signMask = neg ? (1ull << 63) : 0ull;

        if (E >= -1022) {
            const int lsbBit = topBit - 52; // >= 14
            uint64_t sig = extractBitsSafe(mag, lsbBit, 53);
            const bool guard = getBitSafe(mag, lsbBit - 1);
            const bool sticky = hasBitBelowSafe(mag, lsbBit - 1);
            if (guard && (sticky || (sig & 1ull) != 0ull)) {
                ++sig;
                if (sig == (1ull << 53)) {
                    sig >>= 1;
                    ++E;
                }
            }
            if (E > 1023) {
                return neg ? -std::numeric_limits<double>::infinity()
                           :  std::numeric_limits<double>::infinity();
            }
            const uint64_t bits = signMask |
                                  (static_cast<uint64_t>(E + 1023) << 52) |
                                  (sig & 0x000FFFFFFFFFFFFFull);
            return std::bit_cast<double>(bits);
        }

        // Subnormal (E < -1022 -> topBit < 66; subnormal LSB is bit 14 = 2^-1074)
        uint64_t sig = extractBitsSafe(mag, 14, 52);
        const bool guard = getBitSafe(mag, 13);
        const bool sticky = hasBitBelowSafe(mag, 13);
        if (guard && (sticky || (sig & 1ull) != 0ull)) {
            ++sig;
        }
        return std::bit_cast<double>(signMask | sig);
    }

private:
    bool extractMagnitude(std::array<uint32_t, kWords>& mag) const noexcept {
        const bool neg = (words_[kWords - 1] >> 31) != 0u;
        if (!neg) {
            mag = words_;
            return false;
        }
        uint64_t carry = 1;
        for (size_t i = 0; i < kWords; ++i) {
            const uint64_t v = static_cast<uint64_t>(words_[i] ^ 0xFFFFFFFFu) + carry;
            mag[i] = static_cast<uint32_t>(v & 0xFFFFFFFFull);
            carry = v >> 32;
        }
        return true;
    }

    static int findTopBit(const std::array<uint32_t, kWords>& mag) noexcept {
        for (size_t i = kWords; i > 0; --i) {
            if (mag[i - 1] != 0u) {
                return static_cast<int>((i - 1) * 32u) +
                       (31 - static_cast<int>(std::countl_zero(mag[i - 1])));
            }
        }
        return -1;
    }

    static bool getBitSafe(const std::array<uint32_t, kWords>& mag, int bitPos) noexcept {
        if (bitPos < 0 || bitPos >= static_cast<int>(kWords * 32u)) return false;
        const size_t wi = static_cast<size_t>(bitPos >> 5);
        return ((mag[wi] >> static_cast<unsigned>(bitPos & 31)) & 1u) != 0u;
    }

    static uint64_t extractBitsSafe(const std::array<uint32_t, kWords>& mag, int lo, int count) noexcept {
        uint64_t out = 0;
        for (int i = count - 1; i >= 0; --i) {
            out = (out << 1) | (getBitSafe(mag, lo + i) ? 1ull : 0ull);
        }
        return out;
    }

    static bool hasBitBelowSafe(const std::array<uint32_t, kWords>& mag, int bitPos) noexcept {
        if (bitPos <= 0) return false;
        const int maxBit = bitPos - 1;
        const size_t topW = static_cast<size_t>(maxBit >> 5);
        const unsigned remBits = static_cast<unsigned>(maxBit & 31);
        for (size_t i = 0; i < topW && i < kWords; ++i) {
            if (mag[i] != 0u) return true;
        }
        if (topW < kWords) {
            const uint32_t mask = (remBits == 31u) ? 0xFFFFFFFFu : ((1u << (remBits + 1u)) - 1u);
            if ((mag[topW] & mask) != 0u) return true;
        }
        return false;
    }

    std::array<uint32_t, kWords> words_{};
    bool nonFinite_ = false;
    double nonFiniteVal_ = 0.0;
};

} // namespace ogmr::detail
