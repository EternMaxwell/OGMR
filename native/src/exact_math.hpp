#pragma once

#include "alloc.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <limits>
#include <utility>

#if defined(__clang__)
#  pragma clang fp contract(off)
#elif defined(_MSC_VER)
#  pragma fp_contract(off)
#else
#  pragma STDC FP_CONTRACT OFF
#endif

namespace ogmr::detail {

// The difference of ordered signed exponents can span all of uint64_t.
inline constexpr uint64_t expDistance(int64_t high, int64_t low) noexcept {
    return static_cast<uint64_t>(high) - static_cast<uint64_t>(low);
}

inline size_t checkedWordCount(uint64_t count) {
    if (count > SIZE_MAX / sizeof(uint32_t) || count > INT64_MAX / 32) throw std::bad_alloc();
    return static_cast<size_t>(count);
}

// Return the overflow direction without ever negating INT64_MIN.
inline int combineExponent(int64_t a, int64_t b, bool subtract, int64_t& result) noexcept {
    if (subtract) {
        if (b < 0 && a > INT64_MAX + b) return 1;
        if (b > 0 && a < INT64_MIN + b) return -1;
        result = a - b;
    } else {
        if (b > 0 && a > INT64_MAX - b) return 1;
        if (b < 0 && a < INT64_MIN - b) return -1;
        result = a + b;
    }
    return 0;
}

inline int64_t checkedExponent(int64_t a, int64_t b, bool subtract = false) {
    int64_t result;
    if (combineExponent(a, b, subtract, result)) throw std::bad_alloc();
    return result;
}

// Portable signed 128-bit accumulator for exact word-to-bit coordinate arithmetic without overflow.
struct ExactI128 {
    int64_t hi = 0;
    uint64_t lo = 0;

    static constexpr ExactI128 fromI64(int64_t v) noexcept {
        return {v < 0 ? -1 : 0, static_cast<uint64_t>(v)};
    }
    static constexpr ExactI128 fromU64(uint64_t v) noexcept { return {0, v}; }
    static constexpr ExactI128 add(ExactI128 a, ExactI128 b) noexcept {
        const uint64_t lo = a.lo + b.lo;
        const uint64_t carry = lo < a.lo ? 1ull : 0ull;
        return {static_cast<int64_t>(static_cast<uint64_t>(a.hi) + static_cast<uint64_t>(b.hi) + carry), lo};
    }
    static constexpr ExactI128 sub(ExactI128 a, ExactI128 b) noexcept {
        const uint64_t lo = a.lo - b.lo;
        const uint64_t borrow = a.lo < b.lo ? 1ull : 0ull;
        return {static_cast<int64_t>(static_cast<uint64_t>(a.hi) - static_cast<uint64_t>(b.hi) - borrow), lo};
    }
    // Exact signed multiplication by 32 (v * 2^5).
    static constexpr ExactI128 shl5(int64_t v) noexcept {
        return {v >> 59, static_cast<uint64_t>(v) << 5};
    }
    constexpr bool isNeg() const noexcept { return hi < 0; }
    constexpr bool fitsI64(int64_t& out) const noexcept {
        if ((hi == 0 && lo <= static_cast<uint64_t>(INT64_MAX)) ||
            (hi == -1 && lo >= static_cast<uint64_t>(INT64_MIN))) {
            out = static_cast<int64_t>(lo);
            return true;
        }
        return false;
    }
    // Exact floor division by 32 (arithmetic right shift by 5); returns true iff quotient fits in int64_t.
    constexpr bool shr5Floor(int64_t& wordOut) const noexcept {
        const int64_t qHi = hi >> 5;
        const uint64_t qLo = (lo >> 5) | (static_cast<uint64_t>(hi) << 59);
        return ExactI128{qHi, qLo}.fitsI64(wordOut);
    }
};

static_assert(ExactI128::add({INT64_MIN, UINT64_MAX}, ExactI128::fromI64(-1)).hi == INT64_MIN &&
              ExactI128::add({INT64_MIN, UINT64_MAX}, ExactI128::fromI64(-1)).lo == UINT64_MAX - 1ull);
static_assert(ExactI128::sub({INT64_MAX, 0ull}, ExactI128::fromI64(-1)).hi == INT64_MAX &&
              ExactI128::sub({INT64_MAX, 0ull}, ExactI128::fromI64(-1)).lo == 1ull);

/* ========================================================================= */
/* 1. Exact Arbitrary-Precision Unsigned Integer (Base-2^32, AllocState)     */
/* ========================================================================= */

class BigUint {
    friend class ExactScalar;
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

    static BigUint fromLimbs(AllocState a, const uint32_t* data, size_t count) {
        BigUint r(a);
        if (count == 0) return r;
        r.limbs_.reserve(count);
        for (size_t i = 0; i < count; ++i) {
            r.limbs_.push_back(data[i]);
        }
        r.trim();
        return r;
    }

    const AllocState& allocState() const noexcept { return limbs_.allocState(); }
    bool isZero() const noexcept { return limbs_.empty(); }
    size_t limbCount() const noexcept { return limbs_.size(); }
    uint32_t limbAt(size_t i) const noexcept { return (i < limbs_.size()) ? limbs_[i] : 0u; }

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
        limbs_.reserve(checkedAddSize(std::max<size_t>(limbs_.size(), 2), 1));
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
        limbs_.reserve(checkedAddSize(std::max(limbs_.size(), o.limbs_.size()), 1));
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

    // Assumes *this >= o
    void subInPlace(const BigUint& o) noexcept {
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
        r.limbs_.resize(checkedAddSize(a.limbCount(), b.limbCount()), 0u);
        multiplyPrepared(r, a.limbCount(), [&](size_t i) { return a.limbAt(i); }, b);
        return r;
    }

private:
    template<class Word>
    static void multiplyPrepared(BigUint& r, size_t count, Word word, const BigUint& b) noexcept {
        assert(r.limbCount() == count + b.limbCount());
        for (size_t i = 0; i < count; ++i) {
            uint64_t carry = 0;
            const uint64_t ai = word(i);
            for (size_t j = 0; j < b.limbs_.size(); ++j) {
                const uint64_t cur = static_cast<uint64_t>(r.limbs_[i + j]) +
                                     ai * static_cast<uint64_t>(b.limbs_[j]) + carry;
                r.limbs_[i + j] = static_cast<uint32_t>(cur & 0xFFFFFFFFull);
                carry = cur >> 32;
            }
            r.limbs_[i + b.limbCount()] = static_cast<uint32_t>(carry);
        }
        r.trim();
    }

public:
    void shlInPlace(uint64_t bits) {
        if (isZero() || bits == 0) return;
        const size_t wordShift = checkedWordCount(bits / 32ull);
        const unsigned bitShift = static_cast<unsigned>(bits % 32ull);
        limbs_.reserve(checkedAddSize(checkedAddSize(limbs_.size(), wordShift), bitShift != 0));
        shiftLeftPrepared(wordShift, bitShift);
    }

private:
    void shiftLeftPrepared(size_t wordShift, unsigned bitShift) noexcept {
        assert(limbs_.size() + wordShift + (bitShift != 0) <= limbs_.capacity());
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

public:
    void shrInPlace(uint64_t bits) noexcept {
        if (isZero() || bits == 0) return;
        if (bits / 32ull >= limbs_.size()) {
            limbs_.clear();
            return;
        }
        const size_t wordShift = static_cast<size_t>(bits / 32ull);
        const unsigned bitShift = static_cast<unsigned>(bits % 32ull);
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

    static std::pair<size_t, unsigned> bitPosition(uint64_t bit) {
        return {checkedWordCount(bit / 32ull), static_cast<unsigned>(bit % 32ull)};
    }

    static BigUint pow2(AllocState a, uint64_t expBits) {
        BigUint r(a);
        const auto [wordIdx, bitIdx] = bitPosition(expBits);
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
        if (shiftA > 0) {
            // Compare (blA + shiftA) vs blB without overflow
            if (blB <= blA) return 1;
            const uint64_t gap = blB - blA;
            if (shiftA != gap) return (shiftA < gap) ? -1 : 1;
        } else if (shiftB > 0) {
            // Compare blA vs (blB + shiftB) without overflow
            if (blA <= blB) return -1;
            const uint64_t gap = blA - blB;
            if (gap != shiftB) return (gap < shiftB) ? -1 : 1;
        } else if (blA != blB) {
            return (blA < blB) ? -1 : 1;
        }

        auto cmpLeftShifted = [](const BigUint& x, uint64_t sh, const BigUint& y) noexcept -> int {
            // Precondition: x.bitLength() + sh == y.bitLength(), so sh < y.bitLength().
            const size_t wSh = static_cast<size_t>(sh / 32ull);
            const unsigned bSh = static_cast<unsigned>(sh % 32ull);
            for (size_t i = y.limbs_.size(); i > 0; --i) {
                const size_t idx = i - 1;
                uint32_t wx = 0u;
                if (idx >= wSh) {
                    const size_t j = idx - wSh;
                    wx = x.limbAt(j) << bSh;
                    if (bSh != 0u && j > 0) wx |= x.limbAt(j - 1) >> (32u - bSh);
                }
                const uint32_t wy = y.limbs_[idx];
                if (wx != wy) return (wx < wy) ? -1 : 1;
            }
            return 0;
        };

        if (shiftA > 0) return cmpLeftShifted(a, shiftA, b);
        if (shiftB > 0) return -cmpLeftShifted(b, shiftB, a);
        return cmp(a, b);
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

    // Round the significand to nearest-even, including all discarded limbs.
    std::pair<double, int64_t> toScaledDouble() const noexcept {
        if (limbs_.empty()) return {0.0, 0};
        const uint64_t bl = bitLength();
        const uint64_t shift = bl > 53 ? bl - 53 : 0;
        auto bit = [&](uint64_t pos) noexcept {
            return (limbs_[static_cast<size_t>(pos / 32)] >> (pos % 32)) & 1u;
        };
        uint64_t sig = 0;
        for (uint64_t i = bl; i > shift; --i) sig = (sig << 1) | bit(i - 1);
        if (shift && bit(shift - 1) && ((sig & 1u) || countTrailingZeroBits() < shift - 1)) ++sig;
        int e = 0;
        const double m = std::frexp(static_cast<double>(sig), &e);
        return {m, static_cast<int64_t>(shift) + e};
    }

    // Exact quotient and remainder (requires !b.isZero())
    static std::pair<BigUint, BigUint> divMod(const BigUint& a, const BigUint& b) {
        AllocState al = a.limbs_.allocState();
        if (cmp(a, b) < 0) {
            return {BigUint(al), a};
        }
        const uint64_t blA = a.bitLength();
        const uint64_t blB = b.bitLength();
        const uint64_t shift = blA - blB;
        BigUint rem = a;
        BigUint d = b;
        d.shlInPlace(shift);
        BigUint q(al);
        q.limbs_.assign(checkedWordCount(shift / 32ull + 1u), 0u);
        dividePrepared(rem, d, q, shift);
        return {std::move(q), std::move(rem)};
    }

private:
    // The divisor is already aligned with the high bit of the dividend.
    static void dividePrepared(BigUint& rem, BigUint& d, BigUint& q, uint64_t shift) noexcept {
        for (uint64_t k = shift + 1ull; k > 0ull; --k) {
            const uint64_t bit = k - 1ull;
            if (cmp(rem, d) >= 0) {
                rem.subInPlace(d);
                q.limbs_[static_cast<size_t>(bit / 32)] |= (1u << (bit % 32));
            }
            if (bit > 0ull) {
                d.shrInPlace(1ull);
            }
        }
        q.trim();
    }

public:
    // Exact Stein's binary GCD (used to keep rational Gaussian elimination denominators compact)
    static BigUint gcd(BigUint u, BigUint v) {
        if (u.isZero()) return v;
        if (v.isZero()) return u;
        const uint64_t tzu = u.countTrailingZeroBits();
        const uint64_t tzv = v.countTrailingZeroBits();
        const uint64_t common = (tzu < tzv) ? tzu : tzv;
        u.shrInPlace(tzu);
        v.shrInPlace(tzv);
        while (!v.isZero()) {
            v.shrInPlace(v.countTrailingZeroBits());
            if (cmp(u, v) > 0) {
                std::swap(u, v);
            }
            v.subInPlace(u);
        }
        u.shlInPlace(common);
        return u;
    }

    bool operator==(const BigUint& o) const noexcept { return cmp(*this, o) == 0; }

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

    ExactPosRat(BigUint n, BigUint d, int64_t e)
        : num(std::move(n)), den(std::move(d)), exp2(e) {
        normalize();
    }

    const AllocState& allocState() const noexcept { return num.allocState(); }
    bool isZero() const noexcept { return num.isZero(); }

    static int64_t ratioTop(const BigUint& num, const BigUint& den) noexcept {
        assert(!num.isZero() && !den.isZero());
        const auto d = static_cast<int64_t>(num.bitLength()) - static_cast<int64_t>(den.bitLength());
        const int order = d < 0 ? BigUint::cmpShifted(num, expDistance(0, d), den, 0)
                                : BigUint::cmpShifted(num, 0, den, static_cast<uint64_t>(d));
        return d - (order < 0);
    }

    int64_t ratioTop() const noexcept { return ratioTop(num, den); }
    int64_t leadingExponent() const { return checkedExponent(exp2, ratioTop()); }

    void normalize() {
        if (num.isZero()) {
            exp2 = 0;
            return;
        }
        const uint64_t tzn = num.countTrailingZeroBits();
        const uint64_t tzd = den.countTrailingZeroBits();
        const uint64_t diff = tzn > tzd ? tzn - tzd : tzd - tzn;
        if (diff > INT64_MAX) throw std::bad_alloc();
        exp2 = checkedExponent(exp2, static_cast<int64_t>(diff), tzd > tzn);
        num.shrInPlace(tzn);
        den.shrInPlace(tzd);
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
        return ExactPosRat(BigUint::mul(a.num, b.num), BigUint::mul(a.den, b.den), checkedExponent(a.exp2, b.exp2));
    }

    static ExactPosRat div(const ExactPosRat& a, const ExactPosRat& b) {
        if (a.isZero()) return zero(a.allocState());
        return ExactPosRat(BigUint::mul(a.num, b.den), BigUint::mul(a.den, b.num), checkedExponent(a.exp2, b.exp2, true));
    }

    static ExactPosRat combineAligned(const ExactPosRat& a, const ExactPosRat& b, bool subtract) {
        const bool same = a.den == b.den;
        BigUint lhs = same ? a.num : BigUint::mul(a.num, b.den);
        BigUint rhs = same ? b.num : BigUint::mul(b.num, a.den);
        BigUint commonDen = same ? a.den : BigUint::mul(a.den, b.den);
        int64_t baseExp = 0;
        if (a.exp2 >= b.exp2) {
            lhs.shlInPlace(expDistance(a.exp2, b.exp2));
            baseExp = b.exp2;
        } else {
            rhs.shlInPlace(expDistance(b.exp2, a.exp2));
            baseExp = a.exp2;
        }
        if (subtract) lhs.subInPlace(rhs);
        else lhs.addInPlace(rhs);
        return ExactPosRat(std::move(lhs), std::move(commonDen), baseExp);
    }

    static ExactPosRat add(const ExactPosRat& a, const ExactPosRat& b) {
        if (a.isZero()) return b;
        if (b.isZero()) return a;
        return combineAligned(a, b, false);
    }

    // Exact subtraction assuming a > b > 0
    static ExactPosRat subGt(const ExactPosRat& a, const ExactPosRat& b) {
        return combineAligned(a, b, true);
    }

    void reduce() {
        normalize();
        if (num.isZero()) return;
        if (den.bitLength() <= 1ull || num.bitLength() <= 1ull) return;
        BigUint g = BigUint::gcd(num, den);
        if (g.bitLength() > 1ull) {
            num = BigUint::divMod(num, g).first;
            den = BigUint::divMod(den, g).first;
            normalize();
        }
    }

    static int cmp(const ExactPosRat& a, const ExactPosRat& b) {
        if (a.isZero() && b.isZero()) return 0;
        if (a.isZero()) return -1;
        if (b.isZero()) return 1;
        BigUint lhs = BigUint::mul(a.num, b.den);
        BigUint rhs = BigUint::mul(b.num, a.den);
        if (a.exp2 >= b.exp2) {
            return BigUint::cmpShifted(lhs, expDistance(a.exp2, b.exp2), rhs, 0ull);
        }
        return BigUint::cmpShifted(lhs, 0ull, rhs, expDistance(b.exp2, a.exp2));
    }

    int cmpOne() const {
        if (isZero()) return -1;
        if (exp2 >= 0) {
            return BigUint::cmpShifted(num, static_cast<uint64_t>(exp2), den, 0ull);
        }
        return BigUint::cmpShifted(num, 0ull, den, expDistance(0, exp2));
    }

    // Exact single-rounded IEEE-754 binary64 round-to-nearest-even conversion using exact remainder.
    // Eliminates double-rounding on all rationals such as (2^54 + 3) / (2^54 + 1) -> 1.0.
    double toDouble() const {
        if (num.isZero()) return 0.0;
        if (den.isZero()) return std::numeric_limits<double>::infinity();

        const int64_t qExp = ratioTop();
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

    static ExactBw fromExactPosRat(ExactPosRat r) {
        return ExactBw(false, std::move(r));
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
    //  - Exact 0.0 iff exact mathematical fixed point is 0 (e.g., dead unfed pure-router cycle)
    //  - Strictly positive finite capacities project via single-rounded IEEE-754 double clamped to [denorm_min, DBL_MAX]
    double projectTopoB() const {
        if (isInf) return std::numeric_limits<double>::infinity();
        if (val.isZero()) return 0.0;
        const double d = val.toDouble();
        if (!std::isfinite(d)) return std::numeric_limits<double>::max();
        if (!(d > 0.0)) return std::numeric_limits<double>::denorm_min();
        return d;
    }
};

/* ========================================================================= */
/* 3b. Exact Signed Arbitrary-Precision Rational (for Cyclic M-Matrix Solve) */
/* ========================================================================= */

struct ExactSignedRat {
    bool neg = false;
    ExactPosRat mag;

    explicit ExactSignedRat(AllocState a = AllocState{})
        : neg(false), mag(ExactPosRat::zero(a)) {}

    ExactSignedRat(bool isNeg, ExactPosRat m) noexcept
        : neg(m.isZero() ? false : isNeg), mag(std::move(m)) {}

    const AllocState& allocState() const noexcept { return mag.allocState(); }
    bool isZero() const noexcept { return mag.isZero(); }
    bool isPos() const noexcept { return !mag.isZero() && !neg; }
    bool isNeg() const noexcept { return !mag.isZero() && neg; }

    static ExactSignedRat zero(AllocState a) { return ExactSignedRat(false, ExactPosRat::zero(a)); }
    static ExactSignedRat one(AllocState a) { return ExactSignedRat(false, ExactPosRat::one(a)); }
    static ExactSignedRat fromPos(ExactPosRat r) {
        r.reduce();
        return ExactSignedRat(false, std::move(r));
    }

    static ExactSignedRat negate(const ExactSignedRat& a) {
        if (a.isZero()) return a;
        return ExactSignedRat(!a.neg, a.mag);
    }

    static ExactSignedRat add(const ExactSignedRat& a, const ExactSignedRat& b) {
        if (a.isZero()) return b;
        if (b.isZero()) return a;
        if (a.neg == b.neg) {
            ExactPosRat s = ExactPosRat::add(a.mag, b.mag);
            s.reduce();
            return ExactSignedRat(a.neg, std::move(s));
        }
        const int c = ExactPosRat::cmp(a.mag, b.mag);
        if (c == 0) return zero(a.allocState());
        if (c > 0) {
            ExactPosRat d = ExactPosRat::subGt(a.mag, b.mag);
            d.reduce();
            return ExactSignedRat(a.neg, std::move(d));
        }
        ExactPosRat d = ExactPosRat::subGt(b.mag, a.mag);
        d.reduce();
        return ExactSignedRat(b.neg, std::move(d));
    }

    static ExactSignedRat sub(const ExactSignedRat& a, const ExactSignedRat& b) {
        return add(a, negate(b));
    }

    static ExactSignedRat mul(const ExactSignedRat& a, const ExactSignedRat& b) {
        if (a.isZero() || b.isZero()) return zero(a.allocState());
        ExactPosRat p = ExactPosRat::mul(a.mag, b.mag);
        p.reduce();
        return ExactSignedRat(a.neg != b.neg, std::move(p));
    }

    static ExactSignedRat div(const ExactSignedRat& a, const ExactSignedRat& b) {
        if (a.isZero()) return zero(a.allocState());
        ExactPosRat q = ExactPosRat::div(a.mag, b.mag);
        q.reduce();
        return ExactSignedRat(a.neg != b.neg, std::move(q));
    }
};

// Exact M-matrix Gaussian elimination without pivoting: solves matrix * x = rhs in-place into rhs.
// Succeeds iff every diagonal pivot is strictly positive (nonsingular M-matrix).
// Arithmetic/OOM exceptions are captured into *failure (when non-null) so callers can distinguish
// singularity from allocation failure.
inline bool trySolveExactMMatrix(CoreVec<ExactSignedRat>& matrix, CoreVec<ExactSignedRat>& rhs,
                                 std::exception_ptr* failure = nullptr) noexcept try {
    using S = ExactSignedRat;
    const size_t k = rhs.size();
    for (size_t p = 0; p < k; ++p) {
        const auto& pivot = matrix[p * k + p];
        if (!pivot.isPos()) return false;
        for (size_t r = p + 1; r < k; ++r) {
            if (matrix[r * k + p].isZero()) continue;
            const auto factor = S::div(matrix[r * k + p], pivot);
            for (size_t c = p + 1; c < k; ++c) {
                const auto& entry = matrix[p * k + c];
                if (entry.isZero()) continue;
                auto& target = matrix[r * k + c];
                target = S::sub(target, S::mul(factor, entry));
            }
            if (!rhs[p].isZero()) rhs[r] = S::sub(rhs[r], S::mul(factor, rhs[p]));
        }
    }
    for (size_t r = k; r-- > 0;) {
        for (size_t c = r + 1; c < k; ++c) {
            const auto& entry = matrix[r * k + c];
            if (!entry.isZero()) rhs[r] = S::sub(rhs[r], S::mul(entry, rhs[c]));
        }
        rhs[r] = S::div(rhs[r], matrix[r * k + r]);
    }
    return true;
} catch (...) {
    if (failure) *failure = std::current_exception();
    return false;
}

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

    static ScaledPos normalized(double m, int64_t a, int64_t b, int shift, bool subtract) noexcept {
        // Fold frexp's adjustment into either operand before testing the final sum.
        int64_t adjusted;
        const int overflow = combineExponent(a, shift, false, adjusted);
        if (!overflow) a = adjusted;
        else if (combineExponent(b, shift, subtract, b)) return overflow > 0 ? infinity() : zero();
        int64_t exp;
        const int direction = combineExponent(a, b, subtract, exp);
        if (direction) return direction > 0 ? infinity() : zero();
        return {false, m, exp};
    }

    static ScaledPos fromExactPosRat(const ExactPosRat& r) noexcept {
        auto [mn, en] = r.num.toScaledDouble();
        auto [md, ed] = r.den.toScaledDouble();
        if (mn == 0.0) return zero();
        if (md == 0.0) return infinity();
        int e = 0;
        const double m = std::frexp(mn / md, &e);
        return normalized(m, r.exp2, en - ed, e, false);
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
        return normalized(m, a.exp2, b.exp2, e, false);
    }

    static ScaledPos divPos(ScaledPos num, ScaledPos den) noexcept {
        if (num.isInf) return infinity();
        if (num.isZero()) return zero();
        if (den.isInf) return zero();
        if (den.isZero()) return infinity();
        int e = 0;
        const double m = std::frexp(num.mant / den.mant, &e);
        return normalized(m, num.exp2, den.exp2, e, true);
    }

    static ScaledPos max(ScaledPos a, ScaledPos b) noexcept {
        return (cmp(a, b) >= 0) ? a : b;
    }

    // Overflow/underflow-safe exp(-x) for finite x >= 0 across the full Kulisch dynamic range [0, 2400].
    // Uses Cody-Waite split of ln(2) so curA * exp(-40..2400) stays accurate to 53 bits instead of saturating to 0.
    static ScaledPos expNeg(double x) noexcept {
        if (!(x > 0.0)) return fromDouble(1.0);
        if (!std::isfinite(x) || x > 2400.0) return zero();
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
        if (exp2 < -1074) return 0.0;
        const uint64_t sig = static_cast<uint64_t>(std::ldexp(mant, 53));
        if (exp2 <= -1021) {
            // Round once in units of 2^-1074, including the carry to min-normal.
            const unsigned shift = static_cast<unsigned>(-1021 - exp2);
            if (!shift) return std::bit_cast<double>(sig);
            const uint64_t half = 1ull << (shift - 1);
            const uint64_t rem = sig & (2 * half - 1);
            const uint64_t q = sig >> shift;
            return std::bit_cast<double>(q + (rem > half || (rem == half && (q & 1u))));
        }
        return std::bit_cast<double>((static_cast<uint64_t>(exp2 + 1021) << 52) + sig);
    }
};

/* ========================================================================= */
/* 5. Signed dyadic: magnitude * 2^(32 * baseWord_), inline or extended     */
/* ========================================================================= */

class ExactScalar {
public:
    static constexpr size_t kFracWords = 34;
    static constexpr size_t kInlineIntWords = 72;
    static constexpr size_t kInlineWords = kFracWords + kInlineIntWords;
    static constexpr int kFracBits = static_cast<int>(kFracWords * 32);
    static constexpr int kMaxExp2 = static_cast<int>(kInlineIntWords * 32); // exclusive inline limit

    static constexpr int64_t kDefaultBaseWord = -34;

    ExactScalar() noexcept = default;
    explicit ExactScalar(double v) noexcept { set(v); }
    explicit ExactScalar(AllocState a) noexcept : hi_(a), extensible_(true) {}
    ExactScalar(AllocState a, double v) noexcept : ExactScalar(a) { set(v); }
    ExactScalar(const ExactScalar&) = default;
    ExactScalar(ExactScalar&& src) noexcept
        : hi_(std::move(src.hi_)),
          baseWord_(src.baseWord_),
          extensible_(src.extensible_),
          negative_(src.negative_),
          inlineLen_(src.inlineLen_),
          special_(src.special_) {
        if (inlineLen_) std::copy_n(src.lo_.data(), inlineLen_, lo_.data());
        src.clear();
    }
    ExactScalar& operator=(ExactScalar&& src) noexcept {
        if (&src != this) {
            const uint8_t srcLen = src.inlineLen_;
            if (srcLen) std::copy_n(src.lo_.data(), srcLen, lo_.data());
            if (inlineLen_ > srcLen) std::fill_n(lo_.data() + srcLen, inlineLen_ - srcLen, 0u);
            inlineLen_ = srcLen;
            hi_ = std::move(src.hi_);
            baseWord_ = src.baseWord_;
            extensible_ = src.extensible_;
            negative_ = src.negative_;
            special_ = src.special_;
            src.clear();
        }
        return *this;
    }

    ExactScalar& operator=(double value) noexcept {
        set(value);
        return *this;
    }

    ExactScalar& operator=(const ExactScalar& src) {
        if (this != &src) {
            inheritAllocator(src);
            reserveWords(src.wordCount());
            assignNoAlloc(src);
        }
        return *this;
    }

    const AllocState& allocState() const noexcept { return hi_.allocState(); }
    bool hasExt() const noexcept { return !hi_.empty(); }
    size_t wordCount() const noexcept {
        assert(inlineLen_ <= kInlineWords && (!hi_.empty() || inlineLen_ == 0 || lo_[inlineLen_ - 1] != 0u));
        return hasExt() ? kInlineWords + hi_.size() : static_cast<size_t>(inlineLen_);
    }

    // Word coordinates are absolute. Storage indices are relative to baseWord_.
    int64_t baseWord() const noexcept { return baseWord_; }
    int64_t endWord() const noexcept { return baseWord_ + static_cast<int64_t>(wordCount()); }

    int64_t topBit() const noexcept {
        const size_t n = wordCount();
        return n ? static_cast<int64_t>(n) * 32 - 1 - std::countl_zero(word(n - 1)) : -1;
    }

    int64_t lowestBit() const noexcept {
        assert(isFinite() && !isZero());
        size_t i = 0;
        while (!word(i)) ++i;
        int64_t w = 0;
        const int dir = combineExponent(baseWord_, static_cast<int64_t>(i), false, w);
        if (dir != 0) return dir > 0 ? INT64_MAX : INT64_MIN;
        const ExactI128 bit = ExactI128::add(
            ExactI128::shl5(w), ExactI128::fromU64(static_cast<unsigned>(std::countr_zero(word(i)))));
        int64_t out = 0;
        if (bit.fitsI64(out)) return out;
        return bit.isNeg() ? INT64_MIN : INT64_MAX;
    }

    static constexpr int64_t floorDiv32(int64_t bit) noexcept {
        return bit / 32 - (bit % 32 < 0);
    }

    void reserveWords(uint64_t n) {
        if (n > kInlineWords) {
            hi_.reserve(checkedWordCount(n) - kInlineWords);
            extensible_ = true;
        }
    }

    // Stage space for the union of this value and any value in [base, end).
    // Reserving does not change the represented value or its coordinates.
    void reserveRange(int64_t base, int64_t end) {
        if (!isZero()) {
            base = std::min(base, baseWord_);
            end = std::max(end, endWord());
        }
        if (end > base) reserveWords(expDistance(end, base));
    }

    void reserveRange(const ExactScalar& rhs) {
        inheritAllocator(rhs);
        if (!rhs.isZero()) reserveRange(rhs.baseWord_, rhs.endWord());
    }

    void reserveSum(const ExactScalar& amount) {
        inheritAllocator(amount);
        if (amount.isZero()) return;
        if (isZero()) {
            reserveWords(amount.wordCount());
            return;
        }
        const int64_t base = std::min(baseWord_, amount.baseWord_);
        const int64_t end = std::max(endWord(), amount.endWord());
        const uint64_t span = expDistance(end, base);
        if (span < kInlineWords) return;
        (void)checkedWordCount(span);
        // A run summing to UINT32_MAX propagates a lower carry.
        int64_t i = end;
        while (i > base) {
            --i;
            const uint64_t sum = static_cast<uint64_t>(atWord(i)) + amount.atWord(i);
            if (sum == UINT32_MAX) continue;
            reserveWords(span + (sum > UINT32_MAX ? 1ull : 0ull));
            return;
        }
        reserveWords(span);
    }

    void assignNoAlloc(const ExactScalar& src) noexcept {
        if (&src == this) return;
        inheritAllocator(src);
        resizeHigh(src.wordCount());
        const uint8_t srcLen = src.inlineLen_;
        if (srcLen) std::copy_n(src.lo_.data(), srcLen, lo_.data());
        if (inlineLen_ > srcLen) std::fill_n(lo_.data() + srcLen, inlineLen_ - srcLen, 0u);
        inlineLen_ = srcLen;
        for (size_t i = 0; i < hi_.size(); ++i) hi_[i] = src.hi_[i];
        baseWord_ = src.baseWord_;
        negative_ = src.negative_;
        special_ = src.special_;
    }

    void clear() noexcept {
        if (inlineLen_) {
            std::fill_n(lo_.data(), inlineLen_, 0u);
            inlineLen_ = 0;
        }
        hi_.clear();
        baseWord_ = kDefaultBaseWord;
        negative_ = false;
        special_ = 0.0;
    }

    void floorAtBitNoAlloc(int64_t bit) noexcept {
        if (!isFinite() || !isPositive()) return;
        const int64_t cutWord = floorDiv32(bit);
        const unsigned cutBit = static_cast<unsigned>(bit - cutWord * 32);
        if (cutWord >= endWord()) {
            clear();
            return;
        }
        if (cutWord < baseWord_) return;
        const size_t rel = static_cast<size_t>(expDistance(cutWord, baseWord_));
        for (size_t i = 0; i < rel; ++i) limb(i) = 0u;
        if (cutBit != 0u) limb(rel) &= (~0u << cutBit);
        while (!hi_.empty() && hi_.back() == 0u) hi_.pop_back();
        trimInline();
        if (isZero()) clear();
    }

    void set(double value) noexcept {
        if (!std::isfinite(value)) {
            clear();
            special_ = value;
            return;
        }
        setScaledNoAlloc(ScaledPos::fromDouble(std::abs(value)));
        negative_ = value < 0.0;
    }

    static ExactScalar smallestPositive() noexcept {
        ExactScalar out;
        out.lo_[0] = 1u;
        out.inlineLen_ = 1u;
        return out;
    }

    uint32_t wordAtAbsolute(int64_t absolute) const noexcept { return atWord(absolute); }

    static ExactScalar fromUnitWord(int64_t wordIdx, AllocState a = {}) noexcept {
        ExactScalar out(a);
        if (wordIdx <= kDefaultBaseWord) {
            out.baseWord_ = wordIdx;
            out.lo_[0] = 1u;
            out.inlineLen_ = 1u;
        } else {
            const uint64_t offset = expDistance(wordIdx, kDefaultBaseWord);
            if (offset < kInlineWords) {
                out.lo_[static_cast<size_t>(offset)] = 1u;
                out.inlineLen_ = static_cast<uint8_t>(offset + 1u);
            }
        }
        return out;
    }

    static ExactScalar fromPow2(int64_t exp2, AllocState a = {}) {
        if (exp2 == INT64_MAX) throw std::bad_alloc();
        return fromScaledPos(a, {false, 0.5, exp2 + 1});
    }

    // The default base covers [-1088, +2303]. A lower base moves the
    // same inline storage down. Allocator-backed values can extend upward.
    static ExactScalar fromScaledPos(ScaledPos s) noexcept {
        ExactScalar out;
        if (s.exp2 > kMaxExp2) s = ScaledPos::infinity();
        out.setScaledNoAlloc(s);
        return out;
    }

    static ExactScalar fromScaledPos(AllocState a, ScaledPos s, bool floor = false) {
        ExactScalar out(a);
        if (!s.isInf && !s.isZero() && s.exp2 > kMaxExp2) {
            out.reserveWords(wordsThrough(s.exp2));
        }
        out.setScaledNoAlloc(s, floor);
        return out;
    }

    // A normalized significand occupies at most three words. Strip its
    // trailing zeros before picking the base so exact powers stay compact.
    void setScaledNoAlloc(ScaledPos s, bool floor = false) noexcept {
        clear();
        if (s.isInf) {
            special_ = std::numeric_limits<double>::infinity();
            return;
        }
        if (s.isZero() || s.exp2 == INT64_MIN) return;
        uint64_t mant = static_cast<uint64_t>(std::ldexp(s.mant, 53));
        const int width = 53 - std::countr_zero(mant);
        if (s.exp2 < INT64_MIN + width) return;
        mant >>= 53 - width;
        int64_t low = s.exp2 - width;
        if (floor && low < -kFracBits) {
            if (s.exp2 <= -kFracBits) return;
            mant >>= static_cast<unsigned>(-kFracBits - low);
            low = -kFracBits;
        }
        baseWord_ = std::min(kDefaultBaseWord, floorDiv32(low));
        const uint64_t pos = expDistance(low, baseWord_ * 32);
        const auto n = (expDistance(s.exp2, baseWord_ * 32) + 31) / 32;
        assert(n <= SIZE_MAX);
        resizeHigh(static_cast<size_t>(n));
        size_t i = static_cast<size_t>(pos / 32);
        const unsigned b = static_cast<unsigned>(pos % 32);
        setLimb(i++, static_cast<uint32_t>(mant << b));
        mant >>= 32 - b;
        if (mant) setLimb(i++, static_cast<uint32_t>(mant));
        if (mant >> 32) setLimb(i, static_cast<uint32_t>(mant >> 32));
        while (!hi_.empty() && !hi_.back()) hi_.pop_back();
    }

    ExactPosRat toExactPosRat(AllocState a) const {
        if (!isFinite() || !isPositive()) return ExactPosRat::zero(a);
        size_t first = 0;
        while (!word(first)) ++first;
        int64_t firstWord = 0;
        if (combineExponent(baseWord_, static_cast<int64_t>(first), false, firstWord)) throw std::bad_alloc();
        const unsigned tz = static_cast<unsigned>(std::countr_zero(word(first)));
        const ExactI128 low128 = ExactI128::add(ExactI128::shl5(firstWord), ExactI128::fromU64(tz));
        int64_t low = 0;
        if (!low128.fitsI64(low)) throw std::bad_alloc();
        BigUint n(a);
        const size_t count = wordCount() - first;
        n.limbs_.reserve(count);
        for (size_t i = 0; i < count; ++i) n.limbs_.push_back(word(first + i));
        if (tz) n.shrInPlace(tz);
        return ExactPosRat(std::move(n), BigUint::fromU64(a, 1), low);
    }

    static ExactScalar fromExactPosRatFloorAt(const ExactPosRat& r, int64_t gridExp) {
        return projectGrid(r, false, gridExp);
    }

    static ExactScalar fromExactPosRatFloor(const ExactPosRat& r) {
        return fromExactPosRatFloorAt(r, -kFracBits);
    }

    // A pipe boundary may be a repeating fraction. Floor that prefix with
    // the grid relative to its magnitude, so scaling all quantities by a
    // power of two commutes with projection. Dyadic endpoints need no rounding.
    static ExactScalar fromPipePrefix(const ExactPosRat& r, int64_t precision = kFracBits) {
        if (r.isZero() || r.den.bitLength() == 1) return projectGrid(r, true);
        // Normalization removes powers of two, but odd factors can still cancel.
        auto [qExact, remExact] = BigUint::divMod(r.num, r.den);
        if (remExact.isZero()) return dyadic(qExact, r.exp2, false, false);
        const auto shift = checkedExponent(-r.ratioTop(), precision);
        if (shift > 0) {
            BigUint num = r.num;
            num.shlInPlace(static_cast<uint64_t>(shift));
            qExact = BigUint::divMod(num, r.den).first;
        } else {
            qExact.shrInPlace(expDistance(0, shift));
        }
        // Bit zero is on the requested grid, with the leading one at precision.
        return dyadic(qExact, checkedExponent(r.exp2, shift, true), false, false);
    }

    struct PipePrefixScratch {
        BigUint product;
        BigUint divisor;
        BigUint quotient;

        explicit PipePrefixScratch(AllocState a) noexcept : product(a), divisor(a), quotient(a) {}

        void reserve(uint64_t words, uint64_t numBits, uint64_t denBits) {
            // The normalized quotient has kFracBits + 1 significant bits.
            // One spare limb covers a partial-word left shift.
            const size_t n = checkedAddSize(checkedWordCount(words), checkedWordCount((numBits + 31) / 32));
            const size_t d = checkedAddSize(checkedWordCount((denBits + 1 + 31) / 32), kFracWords);
            const auto capacity = checkedWordCount(checkedAddSize(std::max(n, d), 1u));
            product.limbs_.reserve(capacity);
            divisor.limbs_.reserve(capacity);
            quotient.limbs_.reserve(std::max<size_t>(kFracWords + 2u, checkedAddSize(n, 2u)));
        }

        void reserveRatioFloor(uint64_t rangeWords, uint64_t srcWords, uint64_t numLimbs, uint64_t denLimbs) {
            const size_t prodNeed = checkedAddSize(checkedWordCount(srcWords), checkedWordCount(numLimbs));
            const size_t divNeed = checkedAddSize(checkedWordCount(rangeWords), checkedWordCount(denLimbs));
            const size_t cap = checkedWordCount(checkedAddSize(std::max(prodNeed, divNeed), 4u));
            product.limbs_.reserve(cap);
            divisor.limbs_.reserve(cap);
            quotient.limbs_.reserve(checkedWordCount(checkedAddSize(rangeWords, 2u)));
        }
    };

    // Exact floor of `src * (num / den) * 2^exp2` onto the `2^(minBaseWord * 32)` grid
    // with zero allocations inside `noexcept` settlement commits (T3-R38-M1 / T3-R39-H1 / T3-R40-M1).
    // Returns true iff the division had zero remainder (exact on the `minBaseWord` grid).
    // When `remFracOut` is non-null, stores the approximate fractional remainder in `[0, 1]`.
    static bool mulDivFloorNoAlloc(const ExactScalar& src, const BigUint& num,
                                   const BigUint& den, int64_t exp2, int64_t minBaseWord,
                                   ExactScalar& dst, PipePrefixScratch& scratch,
                                   double* remFracOut = nullptr) noexcept {
        assert(&src != &dst);
        assert(minBaseWord <= kDefaultBaseWord);
        dst.clear();
        if (remFracOut) *remFracOut = 0.0;
        if (!src.isPositive() || num.isZero() || den.isZero()) return true;
        auto& [prod, div, q] = scratch;
        const size_t srcWords = src.wordCount();
        assert(srcWords + num.limbCount() <= prod.limbs_.capacity());
        prod.limbs_.assign(srcWords + num.limbCount(), 0u);
        BigUint::multiplyPrepared(prod, srcWords, [&](size_t i) { return src.word(i); }, num);
        prod.trim();
        if (prod.isZero()) return true;
        const uint64_t tz = prod.countTrailingZeroBits();
        prod.shrInPlace(tz);

        const ExactI128 delta128 = ExactI128::add(
            ExactI128::add(ExactI128::sub(ExactI128::shl5(src.baseWord_), ExactI128::shl5(minBaseWord)),
                           ExactI128::fromU64(tz)),
            ExactI128::fromI64(exp2));
        const int64_t top = ExactPosRat::ratioTop(prod, den);
        const ExactI128 relTop128 = ExactI128::add(delta128, ExactI128::fromI64(top));
        if (relTop128.isNeg()) {
            if (remFracOut) {
                auto [mp, ep] = prod.toScaledDouble();
                auto [md, ed] = den.toScaledDouble();
                ScaledPos r = ScaledPos::divPos({false, mp, ep}, {false, md, ed});
                int64_t shift = 0;
                int64_t e = 0;
                if (!r.isZero() && delta128.fitsI64(shift) &&
                    combineExponent(r.exp2, shift, false, e) == 0) {
                    r.exp2 = e;
                    const double d = r.toDouble();
                    *remFracOut = std::isfinite(d) ? std::clamp(d, 0.0, 1.0) : 0.0;
                }
            }
            return false;
        }

        assert(relTop128.hi == 0);
        const uint64_t qTopBit = relTop128.lo;
        auto shiftLeft = [](BigUint& x, uint64_t bits) noexcept {
            x.shiftLeftPrepared(static_cast<size_t>(bits / 32), static_cast<unsigned>(bits % 32));
        };
        assert(den.limbCount() <= div.limbs_.capacity());
        div.limbs_.resize(den.limbCount());
        std::copy(den.limbs_.begin(), den.limbs_.end(), div.limbs_.begin());
        if (!delta128.isNeg()) {
            assert(delta128.hi == 0);
            shiftLeft(prod, delta128.lo);
            shiftLeft(div, qTopBit);
        } else {
            // delta < 0 and relTop >= 0 => top == qTopBit - delta > 0
            assert(top > 0);
            shiftLeft(div, static_cast<uint64_t>(top));
        }
        const size_t qWords = static_cast<size_t>(qTopBit / 32) + 1u;
        assert(qWords <= q.limbs_.capacity());
        q.limbs_.assign(qWords, 0u);
        BigUint::dividePrepared(prod, div, q, qTopBit);
        const bool exact = prod.isZero();
        if (remFracOut && !exact) {
            auto [mp, ep] = prod.toScaledDouble();
            auto [md, ed] = div.toScaledDouble();
            const double d = ScaledPos::divPos({false, mp, ep}, {false, md, ed}).toDouble();
            *remFracOut = std::isfinite(d) ? std::clamp(d, 0.0, 1.0) : 0.0;
        }
        if (q.isZero()) return exact;

        dst.baseWord_ = minBaseWord;
        dst.writeDyadicNoAlloc(q, q.limbCount(), 0, 0);
        return exact;
    }

    // Same projection as fromPipePrefix(src * frac). The power of two in
    // the source limbs cancels from the relative shift and the result exponent.
    static void mulRatPipePrefixNoAlloc(const ExactScalar& src, const ExactPosRat& frac,
                                        ExactScalar& dst, PipePrefixScratch& scratch) noexcept {
        assert(&src != &dst);
        dst.clear();
        if (!src.isPositive() || frac.isZero()) return;
        auto& [num, den, q] = scratch;
        const size_t count = src.wordCount();
        assert(count + frac.num.limbCount() <= num.limbs_.capacity());
        num.limbs_.assign(count + frac.num.limbCount(), 0u);
        BigUint::multiplyPrepared(num, count, [&](size_t i) { return src.word(i); }, frac.num);

        int64_t appliedShift = 0;
        BigUint* result = &num;
        if (frac.den.bitLength() > 1) {
            const auto shift = kFracBits - ExactPosRat::ratioTop(num, frac.den);
            const auto left = [](BigUint& x, uint64_t bits) noexcept {
                x.shiftLeftPrepared(static_cast<size_t>(bits / 32), static_cast<unsigned>(bits % 32));
            };
            assert(frac.den.limbCount() <= den.limbs_.capacity());
            den.limbs_.resize(frac.den.limbCount());
            std::copy(frac.den.limbs_.begin(), frac.den.limbs_.end(), den.limbs_.begin());
            // For a wide product, divide before discarding low bits. An
            // exact quotient retains all of them, even below the relative grid.
            const auto drop = shift < 0 ? expDistance(0, shift) : 0u;
            const auto quotientBits = kFracBits + drop;
            if (shift > 0) left(num, static_cast<uint64_t>(shift));
            left(den, quotientBits);
            const size_t qWords = static_cast<size_t>(quotientBits / 32) + 1u;
            assert(qWords <= q.limbs_.capacity());
            q.limbs_.assign(qWords, 0u);
            BigUint::dividePrepared(num, den, q, quotientBits);
            if (shift >= 0 || !num.isZero()) {
                q.shrInPlace(drop);
                appliedShift = shift;
            }
            result = &q;
        }
        const auto trailing = result->countTrailingZeroBits();
        result->shrInPlace(trailing);
        // Compute exact 128-bit bit exponent without intermediate overflow at extreme baseWord_.
        const ExactI128 exp128 = ExactI128::add(
            ExactI128::sub(ExactI128::add(ExactI128::shl5(src.baseWord_), ExactI128::fromU64(trailing)),
                           ExactI128::fromI64(appliedShift)),
            ExactI128::fromI64(frac.exp2));
        int64_t expWord = 0;
        if (!exp128.shr5Floor(expWord)) {
            assert(false && "Unrepresentable pipe prefix exponent");
            return;
        }
        const uint64_t remBit = exp128.lo & 31ull;
        dst.baseWord_ = std::min(kDefaultBaseWord, expWord);
        const uint64_t wordGap = expDistance(expWord, dst.baseWord_);
        assert(wordGap <= UINT64_MAX / 32ull - 1ull);
        const uint64_t skip = wordGap * 32ull + remBit;
        const auto size = static_cast<size_t>((result->bitLength() + skip + 31) / 32);
        dst.writeDyadicNoAlloc(*result, size, skip, 0);
    }

    static ExactScalar fromExactPosRatRne(const ExactPosRat& r) {
        // A dyadic can have more than 53 significant bits even in the normal range.
        if (r.den.bitLength() == 1) return dyadic(r.num, r.exp2, /*fixed=*/false, /*odd=*/true);
        ExactScalar out = projectGrid(r, true);
        if (!out.isZero()) {
            int64_t high = 0;
            const int dir = out.leadingBitExp(high);
            if (dir > 0 || (dir == 0 && high >= -1022)) {
                const ScaledPos rounded = out.toScaledPos();
                out.reserveWords(wordsThrough(rounded.exp2));
                out.setScaledNoAlloc(rounded);
            }
        }
        return out;
    }

    // Compatibility for callers testing a specific strict upper boundary.
    // No value at or above the requested boundary is clipped.
    static constexpr int kConvHeadroomExp2 = 2175;
    static ExactScalar fromExactPosRatFloor(const ExactPosRat& r, int) {
        return fromExactPosRatFloor(r);
    }
    static ExactScalar fromExactPosRatRne(const ExactPosRat& r, int boundary) {
        auto out = fromExactPosRatRne(r);
        if (!out.isZero()) {
            int64_t high = 0;
            if (out.leadingBitExp(high) == 0 && high == boundary) {
                auto limit = ExactPosRat::one(r.allocState());
                limit.exp2 = boundary;
                if (ExactPosRat::cmp(r, limit) >= 0) return out;
                auto down = fromExactPosRatFloor(r);
                if (down.cmp(out) < 0) return down;
            }
        }
        return out;
    }

    bool isFinite() const noexcept { return special_ == 0.0; }
    bool isZero() const noexcept { return isFinite() && wordCount() == 0; }
    bool isPositive() const noexcept { return sign() > 0; }
    bool isNegative() const noexcept { return sign() < 0; }
    int sign() const noexcept {
        if (!isFinite()) return (special_ > 0.0) - (special_ < 0.0);
        return wordCount() ? (negative_ ? -1 : 1) : 0;
    }
    void clampNonneg() noexcept {
        if (negative_ || (!isFinite() && !(special_ > 0.0))) clear();
    }

    void add(double v) { add(ExactScalar(v)); }
    void sub(double v) { sub(ExactScalar(v)); }
    void add(const ExactScalar& rhs) { combine(rhs, false); }
    void sub(const ExactScalar& rhs) { combine(rhs, true); }
    void addNoAlloc(const ExactScalar& rhs) noexcept { combineNoAlloc(rhs, false); }
    void subNoAlloc(const ExactScalar& rhs) noexcept { combineNoAlloc(rhs, true); }

    int cmp(double rhs) const noexcept {
        if (rhs == 0.0) return sign();
        if (!isFinite() || !std::isfinite(rhs)) {
            const double rs = std::isfinite(rhs) ? 0.0 : rhs;
            return (special_ > rs) - (special_ < rs);
        }
        if (isZero()) return rhs > 0.0 ? -1 : 1;
        const bool rNeg = rhs < 0.0;
        if (negative_ != rNeg) return negative_ ? -1 : 1;
        int re = 0;
        const double rm = std::frexp(std::abs(rhs), &re);
        int64_t high = 0;
        int c = leadingBitExp(high);
        if (c == 0) {
            const int64_t rHigh = static_cast<int64_t>(re) - 1;
            if (high != rHigh) {
                c = high < rHigh ? -1 : 1;
            } else {
                const uint64_t rSig = static_cast<uint64_t>(std::ldexp(rm, 53));
                const uint64_t aSig = significand(topBit() - 52, true);
                if (aSig != rSig) c = aSig < rSig ? -1 : 1;
                else c = fits53Bits() ? 0 : 1;
            }
        }
        return negative_ ? -c : c;
    }
    int cmp(const ExactScalar& rhs) const noexcept {
        if (!isFinite() || !rhs.isFinite()) return (special_ > rhs.special_) - (special_ < rhs.special_);
        if (negative_ != rhs.negative_) return negative_ ? -1 : 1;
        const int c = compareMagnitude(rhs);
        return negative_ ? -c : c;
    }

    ScaledPos absToScaledPos(bool floor = false) const noexcept {
        if (!isFinite()) return std::isnan(special_) ? ScaledPos::zero() : ScaledPos::infinity();
        const int64_t top = topBit();
        if (top < 0) return ScaledPos::zero();
        uint64_t sig = significand(top - 52, floor);
        int64_t adj = 1;
        if (sig == (1ull << 53)) {
            sig >>= 1;
            adj = 2;
        }
        int64_t exp = 0;
        const int dir = leadingBitExp(exp, adj);
        if (dir != 0) return dir > 0 ? ScaledPos::infinity() : ScaledPos::zero();
        return {false, std::ldexp(static_cast<double>(sig), -53), exp};
    }

    ScaledPos toScaledPos() const noexcept {
        return isPositive() ? absToScaledPos() : ScaledPos::zero();
    }

    double toDouble() const noexcept {
        if (!isFinite()) return special_;
        const int64_t top = topBit();
        if (top < 0) return 0.0;
        int64_t high = 0;
        const int dir = leadingBitExp(high);
        if (dir > 0) return negative_ ? -std::numeric_limits<double>::infinity() : std::numeric_limits<double>::infinity();
        if (dir < 0 || high < -1022) {
            const uint64_t bits = (dir < 0 || high < -1075) ? 0 : significand(top - (high + 1074), false);
            return std::bit_cast<double>(bits | (static_cast<uint64_t>(negative_) << 63));
        }
        const double d = absToScaledPos().toDouble();
        return negative_ ? -d : d;
    }

    double toDoubleFloor() const noexcept {
        if (!isPositive()) return 0.0;
        constexpr double maxD = std::numeric_limits<double>::max();
        if (!isFinite()) return maxD;
        const int64_t top = topBit();
        int64_t high = 0;
        const int dir = leadingBitExp(high);
        if (dir > 0 || (dir == 0 && high > 1023)) return maxD;
        if (dir < 0 || high < -1074) return 0.0;
        if (high < -1022) return std::bit_cast<double>(significand(top - (high + 1074), true));
        return absToScaledPos(true).toDouble();
    }

    bool fits53Bits() const noexcept {
        const int64_t low = topBit() - 52;
        if (low <= 0) return true;
        const auto first = static_cast<size_t>(low / 32);
        if (word(first) & ((1u << (low % 32)) - 1u)) return false;
        for (size_t j = 0; j < first; ++j) if (word(j)) return false;
        return true;
    }

    // The caller reserves the product range and supplies a distinct destination.
    static void exactMulDoubleNoAlloc(const ExactScalar& amt, double w, ExactScalar& out) noexcept;
    static void exactMulNoAlloc(const ExactScalar& amt, const ExactScalar& w, ExactScalar& out) noexcept;

private:
    friend void exactMulDouble(const ExactScalar&, double, ExactScalar&) noexcept;
    static uint64_t wordsThrough(int64_t exp) noexcept {
        return (expDistance(exp, -kFracBits) + 31) / 32;
    }

    // Project the integer n * 2^exp without a temporary shifted numerator.
    // Only fixed-grid projection discards bits below the default base.
    static ExactScalar dyadic(const BigUint& n, int64_t exp, bool fixed, bool odd) {
        ExactScalar out(n.allocState());
        if (n.isZero()) return out;
        if (!fixed) out.baseWord_ = std::min(kDefaultBaseWord, floorDiv32(exp));
        const int64_t base = out.baseWord_ * 32;
        const uint64_t drop = exp < base ? expDistance(base, exp) : 0;
        if (drop >= n.bitLength()) return out;
        const uint64_t skip = exp > base ? expDistance(exp, base) : 0;
        const auto bits = n.bitLength() - drop;
        if (skip > static_cast<uint64_t>(INT64_MAX) - bits) throw std::bad_alloc();
        const size_t count = checkedWordCount((bits + skip + 31) / 32);
        out.reserveWords(count);
        out.writeDyadicNoAlloc(n, count, skip, drop);
        if (odd && drop && n.countTrailingZeroBits() < drop) {
            out.lo_[0] |= 1u;
            if (out.inlineLen_ == 0u) out.inlineLen_ = 1u;
        }
        return out;
    }

    void writeDyadicNoAlloc(const BigUint& n, size_t count, uint64_t skip, uint64_t drop) noexcept {
        resizeHigh(count);
        const auto start = static_cast<size_t>(skip / 32);
        const auto b = static_cast<unsigned>((skip | drop) % 32);
        for (size_t i = start; i < count; ++i) {
            const size_t j = i - start + static_cast<size_t>(drop / 32);
            const uint32_t v = n.limbAt(j);
            if (!b) limb(i) = v;
            else if (drop) limb(i) = (v >> b) | (n.limbAt(j + 1) << (32 - b));
            else limb(i) = (v << b) | (j ? n.limbAt(j - 1) >> (32 - b) : 0u);
        }
        while (!hi_.empty() && !hi_.back()) hi_.pop_back();
        inlineLen_ = static_cast<uint8_t>(std::min(count, kInlineWords));
        trimInline();
    }

    static ExactScalar projectGrid(const ExactPosRat& r, bool odd, int64_t grid = -kFracBits) {
        if (r.isZero()) return ExactScalar(r.allocState());
        if (r.den.bitLength() == 1) {
            if (odd || r.exp2 >= grid) return dyadic(r.num, r.exp2, false, odd);
            const auto drop = expDistance(grid, r.exp2);
            if (drop >= r.num.bitLength()) return ExactScalar(r.allocState());
            if (grid == -kFracBits) return dyadic(r.num, r.exp2, true, false);
            BigUint q = r.num;
            q.shrInPlace(drop);
            return dyadic(q, grid, false, false);
        }
        const int64_t top = r.ratioTop();
        const ExactI128 lead128 = ExactI128::add(ExactI128::fromI64(r.exp2), ExactI128::fromI64(top));
        const bool subnormal = ExactI128::sub(lead128, ExactI128::fromI64(-1022)).isNeg();
        if (!odd && checkedExponent(r.exp2, top) < grid) return ExactScalar(r.allocState());

        // Preserve a sticky bit below every binary64 midpoint. For very
        // small rationals the working grid follows the leading bit down.
        if (odd && subnormal) {
            int64_t targetGrid = 0;
            if (!ExactI128::sub(lead128, ExactI128::fromI64(106)).fitsI64(targetGrid)) throw std::bad_alloc();
            grid = std::min(grid, targetGrid);
        }
        BigUint num = r.num, den = r.den;
        if (r.exp2 < grid) den.shlInPlace(expDistance(grid, r.exp2));
        else num.shlInPlace(expDistance(r.exp2, grid));
        auto [q, rem] = BigUint::divMod(num, den);
        if (odd && !rem.isZero() && !q.isZero()) q.limbs_[0] |= 1u;
        const auto trailing = q.countTrailingZeroBits();
        q.shrInPlace(trailing);
        return dyadic(q, checkedExponent(grid, static_cast<int64_t>(trailing)), false, false);
    }

    void inheritAllocator(const ExactScalar& src) noexcept {
        if (!extensible_ && src.extensible_) {
            hi_ = CoreVec<uint32_t>(src.allocState());
            extensible_ = true;
        }
    }

    void resizeHigh(size_t n) noexcept {
        const size_t count = n > kInlineWords ? n - kInlineWords : 0;
        assert(count <= hi_.capacity());
        hi_.resize(count);
    }

    void trimInline() noexcept {
        while (inlineLen_ && !lo_[inlineLen_ - 1]) --inlineLen_;
    }

    void setLimb(size_t i, uint32_t v) noexcept {
        if (i < kInlineWords) {
            lo_[i] = v;
            if (v && i + 1 > inlineLen_) inlineLen_ = static_cast<uint8_t>(i + 1);
        } else {
            hi_[i - kInlineWords] = v;
        }
    }

    uint32_t& limb(size_t i) noexcept {
        return i < kInlineWords ? lo_[i] : hi_[i - kInlineWords];
    }

    uint32_t word(size_t i) const noexcept {
        if (i < kInlineWords) return lo_[i];
        return i - kInlineWords < hi_.size() ? hi_[i - kInlineWords] : 0u;
    }

    uint32_t atWord(int64_t absolute) const noexcept {
        if (absolute < baseWord_) return 0u;
        const uint64_t i = expDistance(absolute, baseWord_);
        return i < kInlineWords + hi_.size() ? word(static_cast<size_t>(i)) : 0u;
    }

    int compareMagnitude(const ExactScalar& rhs) const noexcept {
        const size_t n = wordCount(), m = rhs.wordCount();
        if (!n || !m) return (n != 0) - (m != 0);
        const int64_t end = baseWord_ + static_cast<int64_t>(n);
        const int64_t other = rhs.baseWord_ + static_cast<int64_t>(m);
        if (end != other) return end < other ? -1 : 1;
        const int64_t base = std::min(baseWord_, rhs.baseWord_);
        for (int64_t i = end; i > base; --i) {
            const auto a = atWord(i - 1), b = rhs.atWord(i - 1);
            if (a != b) return a < b ? -1 : 1;
        }
        return 0;
    }

    void combine(const ExactScalar& rhs, bool subtract) {
        inheritAllocator(rhs);
        if (isFinite() && rhs.isFinite()) {
            if (negative_ != (rhs.negative_ != subtract)) reserveRange(rhs);
            else if (extensible_ || baseWord_ != kDefaultBaseWord || rhs.baseWord_ != kDefaultBaseWord)
                reserveSum(rhs);
        }
        combineNoAlloc(rhs, subtract);
    }

    void combineNoAlloc(const ExactScalar& rhs, bool subtract) noexcept {
        if (!isFinite() || !rhs.isFinite()) {
            set(subtract ? special_ - rhs.special_ : special_ + rhs.special_);
            return;
        }
        if (rhs.isZero()) return;
        const bool rhsNeg = rhs.negative_ != subtract;
        if (isZero()) {
            assignNoAlloc(rhs);
            negative_ = rhsNeg;
            return;
        }
        const bool adding = negative_ == rhsNeg;
        const bool reverse = !adding && compareMagnitude(rhs) < 0;
        const auto base = std::min(baseWord_, rhs.baseWord_);
        const auto end = std::max(endWord(), rhs.endWord());
        const auto span = expDistance(end, base);
        assert(span <= SIZE_MAX);
        const size_t count = static_cast<size_t>(span);
        resizeHigh(count);
        // Move high to low before overwriting any lower source word.
        if (base < baseWord_) {
            const size_t gap = static_cast<size_t>(expDistance(baseWord_, base));
            for (size_t i = count; i > gap; --i) limb(i - 1) = word(i - 1 - gap);
            for (size_t i = 0; i < gap; ++i) limb(i) = 0;
            baseWord_ = base;
        }
        uint64_t carry = 0;
        for (size_t i = 0; i < count; ++i) {
            const uint64_t a = word(i), b = rhs.atWord(base + static_cast<int64_t>(i));
            if (adding) {
                const uint64_t sum = a + b + carry;
                limb(i) = static_cast<uint32_t>(sum);
                carry = sum >> 32;
            } else {
                const uint64_t diff = (reverse ? b - a : a - b) - carry;
                limb(i) = static_cast<uint32_t>(diff);
                carry = diff >> 63;
            }
        }
        inlineLen_ = static_cast<uint8_t>(std::min(count, kInlineWords));
        if (carry) {
            if (!extensible_ && count == kInlineWords) {
                const double inf = std::numeric_limits<double>::infinity();
                set(negative_ ? -inf : inf);
                return;
            }
            resizeHigh(count + 1);
            limb(count) = 1u;
            if (count < kInlineWords) inlineLen_ = static_cast<uint8_t>(count + 1);
        }
        while (!hi_.empty() && !hi_.back()) hi_.pop_back();
        trimInline();
        if (reverse) negative_ = rhsNeg;
        if (!wordCount()) clear();
    }

    // Compute exact leading bit exponent highOut = baseWord_ * 32 + topBit() + bitOffset (bitOffset in [0, 2])
    // without signed overflow. Returns 0 on exact fit in int64_t, +1 if > INT64_MAX, -1 if < INT64_MIN.
    // Precondition: wordCount() > 0.
    int leadingBitExp(int64_t& highOut, int64_t bitOffset = 0) const noexcept {
        const size_t n = wordCount();
        assert(n > 0 && bitOffset >= 0 && bitOffset <= 2);
        const int64_t bitSum = static_cast<int64_t>(31 - std::countl_zero(word(n - 1))) + bitOffset;
        const int64_t wordCarry = bitSum / 32;
        const int64_t remBit = bitSum % 32;
        int64_t topWord = 0;
        int wordDir = combineExponent(baseWord_, static_cast<int64_t>(n - 1), false, topWord);
        if (wordDir != 0) return wordDir;
        if (wordCarry != 0) {
            wordDir = combineExponent(topWord, wordCarry, false, topWord);
            if (wordDir != 0) return wordDir;
        }
        if (topWord > INT64_MAX / 32) return 1;
        if (topWord < INT64_MIN / 32) return -1;
        highOut = topWord * 32 + remBit;
        return 0;
    }

    uint64_t significand(int64_t low, bool floor) const noexcept {
        const uint64_t first = static_cast<uint64_t>(std::max<int64_t>(0, low));
        const size_t i = static_cast<size_t>(first / 32);
        const unsigned b = static_cast<unsigned>(first % 32);
        const uint64_t pair = word(i) | (static_cast<uint64_t>(word(i + 1)) << 32);
        if (low <= 0) return pair << static_cast<unsigned>(-low);
        uint64_t sig = pair >> b;
        if (b) sig |= static_cast<uint64_t>(word(i + 2)) << (64 - b);
        if (floor) return sig;
        const size_t guard = static_cast<size_t>((first - 1) / 32);
        const uint32_t mask = 1u << ((first - 1) % 32);
        if (!(word(guard) & mask)) return sig;
        if ((sig & 1u) || (word(guard) & (mask - 1u))) return sig + 1;
        for (size_t j = 0; j < guard; ++j) if (word(j)) return sig + 1;
        return sig;
    }

    std::array<uint32_t, kInlineWords> lo_{};
    CoreVec<uint32_t> hi_;
    int64_t baseWord_ = kDefaultBaseWord; // Invariant: baseWord_ <= kDefaultBaseWord (ensures endWord() never overflows int64_t)
    bool extensible_ = false;
    bool negative_ = false;
    uint8_t inlineLen_ = 0; // Smallest index in [0, kInlineWords] with lo_[i] == 0 for all i >= inlineLen_ (zero size growth: sits in tail padding)
    double special_ = 0.0;
};

static_assert(std::is_nothrow_move_constructible_v<ExactScalar> &&
              std::is_nothrow_move_assignable_v<ExactScalar>);
static_assert(ExactScalar::kInlineWords <= 255u, "inlineLen_ requires kInlineWords <= UINT8_MAX");
static_assert(sizeof(ExactScalar) == sizeof(std::array<uint32_t, ExactScalar::kInlineWords>) +
                                     sizeof(CoreVec<uint32_t>) + sizeof(int64_t) + 8u + sizeof(double),
              "inlineLen_ must fit in existing alignment padding without growing ExactScalar");

// Positive binary64 factors have an exact 106-bit product. Scaling first
// keeps the FMA residual normal even at the binary64 exponent limits.
inline ExactScalar exactDoubleProduct(double a, double b) noexcept {
    if (!(a > 0.0 && b > 0.0)) return {};
    if (std::isinf(a) || std::isinf(b)) return ExactScalar(std::numeric_limits<double>::infinity());
    int ea = 0, eb = 0;
    const double ma = std::frexp(a, &ea), mb = std::frexp(b, &eb);
    const double hi = ma * mb;
    const double lo = std::fma(ma, mb, -hi);
    auto scaled = [&](double m) noexcept {
        auto s = ScaledPos::fromDouble(m);
        s.exp2 += ea + eb;
        return s;
    };
    ExactScalar result;
    result.setScaledNoAlloc(scaled(hi));
    if (lo != 0.0) {
        const auto correction = ExactScalar::fromScaledPos(scaled(std::abs(lo)));
        if (lo > 0.0) result.addNoAlloc(correction);
        else result.subNoAlloc(correction);
    }
    return result;
}

inline void ExactScalar::exactMulDoubleNoAlloc(const ExactScalar& amt, double w, ExactScalar& out) noexcept {
    assert(&amt != &out);
    out.clear();
    if (amt.isZero() || !(w > 0.0)) return;
    if (!amt.isFinite() || (w == 1.0 && (amt.baseWord_ == kDefaultBaseWord || amt.word(0)))) {
        out.assignNoAlloc(amt);
        return;
    }
    if (std::isinf(w)) {
        out.special_ = amt.negative_ ? -w : w;
        return;
    }
    if (amt.fits53Bits() && amt.absToScaledPos().fitsFiniteDouble()) {
        // Subnormal projection can discard low bits even for a short significand.
        const double value = amt.toDouble();
        if (amt.cmp(value) == 0) {
            out.assignNoAlloc(exactDoubleProduct(std::abs(value), w));
            out.negative_ = amt.negative_;
            return;
        }
    }

    int exponent = 0;
    const double fraction = std::frexp(w, &exponent);
    uint64_t mant = static_cast<uint64_t>(std::ldexp(fraction, 53));
    const int trailing = std::countr_zero(mant);
    mant >>= trailing;
    const int64_t low = exponent - 53 + trailing;
    size_t first = 0;
    while (!amt.word(first)) ++first;
    // Work in word coordinates so adding the exponents cannot overflow.
    const int64_t firstWord = amt.baseWord_ + static_cast<int64_t>(first);
    const int64_t whole = floorDiv32(low);
    const int64_t lowWordShift = floorDiv32(static_cast<int64_t>(std::countr_zero(amt.word(first))) + low);
    int64_t productLowWord = 0;
    const int lowDir = combineExponent(firstWord, lowWordShift, false, productLowWord);
    assert(lowDir == 0);
    (void)lowDir;
    out.baseWord_ = std::min(kDefaultBaseWord, productLowWord);
    out.negative_ = amt.negative_;
    size_t outIdx = static_cast<size_t>(expDistance(productLowWord, out.baseWord_));
    bool skipFirst = lowWordShift > whole;
    const auto shift = static_cast<unsigned>(low - whole * 32);
    uint32_t pending = 0;
    const auto emit = [&](uint32_t digit) noexcept {
        const uint64_t shifted = (static_cast<uint64_t>(digit) << shift) | pending;
        pending = static_cast<uint32_t>(shifted >> 32);
        // A shift can place all of the first digit in the next word (skipFirst avoids INT64_MIN - 1 underflow).
        if (skipFirst) {
            assert(static_cast<uint32_t>(shifted) == 0u);
            skipFirst = false;
            return;
        }
        if (static_cast<uint32_t>(shifted)) {
            if (outIdx >= kInlineWords + out.hi_.size()) out.resizeHigh(outIdx + 1);
            out.setLimb(outIdx, static_cast<uint32_t>(shifted));
        }
        ++outIdx;
    };

    // Each 32 x 53 bit product plus carry fits in two 64-bit partial sums.
    uint64_t carry = 0;
    const size_t count = amt.wordCount();
    for (size_t i = first; i < count; ++i) {
        const uint64_t x = amt.word(i);
        const uint64_t lo = x * static_cast<uint32_t>(mant) + static_cast<uint32_t>(carry);
        carry = x * (mant >> 32) + (carry >> 32) + (lo >> 32);
        emit(static_cast<uint32_t>(lo));
    }
    while (carry) {
        emit(static_cast<uint32_t>(carry));
        carry >>= 32;
    }
    if (pending) emit(0u);
}

inline void ExactScalar::exactMulNoAlloc(const ExactScalar& amt, const ExactScalar& w,
                                         ExactScalar& out) noexcept {
    assert(&amt != &out && &w != &out);
    if (w.fits53Bits()) {
        const double factor = w.toDouble();
        if (w.cmp(factor) == 0) {
            exactMulDoubleNoAlloc(amt, factor, out);
            return;
        }
    }
    out.clear();
    if (amt.isZero() || !w.isPositive()) return;
    if (!amt.isFinite()) {
        out.assignNoAlloc(amt);
        return;
    }

    size_t firstAmt = 0, firstW = 0;
    while (!amt.word(firstAmt)) ++firstAmt;
    while (!w.word(firstW)) ++firstW;
    const int64_t firstAmtWord = amt.baseWord_ + static_cast<int64_t>(firstAmt);
    const int64_t firstWWord = w.baseWord_ + static_cast<int64_t>(firstW);
    const unsigned tzSum = static_cast<unsigned>(std::countr_zero(amt.word(firstAmt))) +
                           static_cast<unsigned>(std::countr_zero(w.word(firstW)));
    const size_t wordCarry = static_cast<size_t>(tzSum / 32u);
    int64_t aWord = firstAmtWord;
    int64_t bWord = firstWWord;
    if (wordCarry != 0u) {
        if (aWord < 0) ++aWord;
        else if (bWord < INT64_MAX) ++bWord;
    }
    int64_t productLowWord = 0;
    const int lowDir = combineExponent(aWord, bWord, false, productLowWord);
    assert(lowDir == 0);
    (void)lowDir;
    out.baseWord_ = std::min(kDefaultBaseWord, productLowWord);
    out.negative_ = amt.negative_;
    const size_t baseOff = static_cast<size_t>(expDistance(productLowWord, out.baseWord_));
    const size_t n = amt.wordCount(), m = w.wordCount();
    size_t maxInline = 0;
    for (size_t i = firstAmt; i < n; ++i) {
        const uint64_t x = amt.word(i);
        if (!x) continue;
        size_t raw = baseOff + (i - firstAmt);
        uint64_t carry = 0;
        for (size_t j = firstW; j < m; ++j, ++raw) {
            if (raw < wordCarry) {
                const uint64_t product = x * w.word(j);
                assert(static_cast<uint32_t>(product) == 0u);
                carry = product >> 32;
                continue;
            }
            const size_t k = raw - wordCarry;
            if (k >= kInlineWords + out.hi_.size()) out.resizeHigh(k + 1);
            auto& digit = out.limb(k);
            const uint64_t product = x * w.word(j) + digit + carry;
            digit = static_cast<uint32_t>(product);
            if (k < kInlineWords && digit && k + 1 > maxInline) maxInline = k + 1;
            carry = product >> 32;
        }
        if (carry) {
            assert(raw >= wordCarry);
            const size_t k = raw - wordCarry;
            if (k >= kInlineWords + out.hi_.size()) out.resizeHigh(k + 1);
            out.limb(k) = static_cast<uint32_t>(carry);
            if (k < kInlineWords && k + 1 > maxInline) maxInline = k + 1;
        }
    }
    while (!out.hi_.empty() && !out.hi_.back()) out.hi_.pop_back();
    out.inlineLen_ = static_cast<uint8_t>(maxInline);
    out.trimInline();
}

inline void exactMul(const ExactScalar& amt, const ExactScalar& w, ExactScalar& out) noexcept {
    ExactScalar::exactMulNoAlloc(amt, w, out);
}

inline void exactMulDouble(const ExactScalar& amt, double w, ExactScalar& out) noexcept {
    ExactScalar::exactMulDoubleNoAlloc(amt, std::abs(w), out);
    if (w < 0.0 && !out.isZero()) {
        if (out.isFinite()) out.negative_ = !out.negative_;
        else out.special_ = -out.special_;
    }
}

} // namespace ogmr::detail
