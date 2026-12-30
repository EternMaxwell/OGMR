#pragma once

#include "alloc.hpp"
#include "core_types.hpp"

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <limits>
#include <new>
#include <optional>
#include <utility>

namespace ogmr::detail {

/* ========================================================================= */
/* Cold-Path Compile-Time Exact Dyadic/Rational Arithmetic (Plan B)          */
/* Used ONLY in lexicon.cpp and graph.cpp (NEVER in runtime.cpp hot path).   */
/* 100% AllocState-backed (zero global new/malloc), 128-bit inline SBO.      */
/* ========================================================================= */

struct CompileUInt {
    static constexpr uint32_t kInlineCap = 4u;

    AllocState alloc;
    uint32_t small[kInlineCap] = {0u, 0u, 0u, 0u};
    uint32_t len = 0u;
    CoreVec<uint32_t> heap;

    explicit CompileUInt(AllocState a) noexcept : alloc(a), heap(a) {}

    static CompileUInt zero(AllocState a) noexcept { return CompileUInt(a); }

    static CompileUInt one(AllocState a) noexcept {
        CompileUInt r(a);
        r.small[0] = 1u;
        r.len = 1u;
        return r;
    }

    static CompileUInt fromU64(uint64_t v, AllocState a) noexcept {
        CompileUInt r(a);
        if (v == 0u) return r;
        r.small[0] = static_cast<uint32_t>(v & 0xFFFFFFFFull);
        const uint32_t hi = static_cast<uint32_t>(v >> 32u);
        if (hi != 0u) {
            r.small[1] = hi;
            r.len = 2u;
        } else {
            r.len = 1u;
        }
        return r;
    }

    bool isZero() const noexcept { return len == 0u; }
    bool isOne() const noexcept { return len == 1u && data()[0] == 1u; }
    bool usesHeap() const noexcept { return len > kInlineCap; }

    const uint32_t* data() const noexcept { return usesHeap() ? heap.data() : small; }
    uint32_t* dataMut() noexcept { return usesHeap() ? heap.data() : small; }

    uint64_t toU64() const noexcept {
        if (len == 0u) return 0u;
        const uint32_t* d = data();
        uint64_t v = d[0];
        if (len >= 2u) v |= (static_cast<uint64_t>(d[1]) << 32u);
        return v;
    }

    void resizeZero(uint32_t n) {
        if (n <= kInlineCap) {
            heap.clear();
            for (uint32_t i = 0; i < kInlineCap; ++i) small[i] = 0u;
            len = n;
        } else {
            heap.assign(n, 0u);
            len = n;
        }
    }

    void trim() noexcept {
        if (usesHeap()) {
            while (len > 0u && heap[len - 1u] == 0u) --len;
            if (len <= kInlineCap) {
                for (uint32_t i = 0; i < len; ++i) small[i] = heap[i];
                for (uint32_t i = len; i < kInlineCap; ++i) small[i] = 0u;
                heap.clear();
            } else {
                heap.resize(len);
            }
        } else {
            while (len > 0u && small[len - 1u] == 0u) --len;
        }
    }

    uint64_t bitLength() const noexcept {
        if (len == 0u) return 0u;
        const uint32_t top = data()[len - 1u];
        return static_cast<uint64_t>(len - 1u) * 32ull + static_cast<uint64_t>(32u - std::countl_zero(top));
    }

    uint64_t ctz() const noexcept {
        if (len == 0u) return 0u;
        const uint32_t* d = data();
        uint64_t bits = 0u;
        for (uint32_t i = 0; i < len; ++i) {
            if (d[i] != 0u) return bits + static_cast<uint64_t>(std::countr_zero(d[i]));
            bits += 32ull;
        }
        return bits;
    }

    static int cmp(const CompileUInt& a, const CompileUInt& b) noexcept {
        if (a.len != b.len) return (a.len > b.len) ? 1 : -1;
        const uint32_t* da = a.data();
        const uint32_t* db = b.data();
        for (uint32_t i = a.len; i-- > 0u;) {
            if (da[i] != db[i]) return (da[i] > db[i]) ? 1 : -1;
        }
        return 0;
    }

    void shrBitsInPlace(uint64_t shift) noexcept {
        if (len == 0u || shift == 0u) return;
        const uint64_t wordShift = shift / 32ull;
        const uint32_t bitShift  = static_cast<uint32_t>(shift % 32ull);
        if (wordShift >= len) {
            len = 0u;
            heap.clear();
            for (uint32_t i = 0; i < kInlineCap; ++i) small[i] = 0u;
            return;
        }
        const uint32_t ws = static_cast<uint32_t>(wordShift);
        const uint32_t newLen = len - ws;
        uint32_t* d = dataMut();
        if (bitShift == 0u) {
            for (uint32_t i = 0; i < newLen; ++i) d[i] = d[i + ws];
        } else {
            const uint32_t inv = 32u - bitShift;
            for (uint32_t i = 0; i < newLen; ++i) {
                uint32_t lo = d[i + ws] >> bitShift;
                uint32_t hi = (i + ws + 1u < len) ? (d[i + ws + 1u] << inv) : 0u;
                d[i] = lo | hi;
            }
        }
        for (uint32_t i = newLen; i < len; ++i) d[i] = 0u;
        trim();
    }

    static CompileUInt shlBits(const CompileUInt& a, uint64_t shift) {
        if (a.isZero() || shift == 0u) return a;
        const uint64_t wordShift = shift / 32ull;
        const uint32_t bitShift  = static_cast<uint32_t>(shift % 32ull);
        const uint64_t newLen64 = static_cast<uint64_t>(a.len) + wordShift + (bitShift ? 1ull : 0ull);
        if (newLen64 > UINT32_MAX) throw std::bad_alloc();
        const uint32_t ws = static_cast<uint32_t>(wordShift);
        CompileUInt out(a.alloc);
        out.resizeZero(static_cast<uint32_t>(newLen64));
        const uint32_t* da = a.data();
        uint32_t* dout = out.dataMut();
        if (bitShift == 0u) {
            for (uint32_t i = 0; i < a.len; ++i) dout[i + ws] = da[i];
        } else {
            const uint32_t inv = 32u - bitShift;
            uint32_t carry = 0u;
            for (uint32_t i = 0; i < a.len; ++i) {
                dout[i + ws] = (da[i] << bitShift) | carry;
                carry = da[i] >> inv;
            }
            dout[a.len + ws] = carry;
        }
        out.trim();
        return out;
    }

    static CompileUInt add(const CompileUInt& a, const CompileUInt& b) {
        if (a.isZero()) return b;
        if (b.isZero()) return a;
        const uint32_t n = std::max(a.len, b.len);
        if (n == UINT32_MAX) throw std::bad_alloc();
        CompileUInt out(a.alloc);
        out.resizeZero(n + 1u);
        const uint32_t* da = a.data();
        const uint32_t* db = b.data();
        uint32_t* dout = out.dataMut();
        uint64_t carry = 0u;
        for (uint32_t i = 0; i < n; ++i) {
            const uint64_t av = (i < a.len) ? da[i] : 0ull;
            const uint64_t bv = (i < b.len) ? db[i] : 0ull;
            const uint64_t s = av + bv + carry;
            dout[i] = static_cast<uint32_t>(s & 0xFFFFFFFFull);
            carry = s >> 32u;
        }
        dout[n] = static_cast<uint32_t>(carry);
        out.trim();
        return out;
    }

    void subInPlace(const CompileUInt& b) noexcept {
        // Precondition: *this >= b
        uint32_t* da = dataMut();
        const uint32_t* db = b.data();
        uint64_t borrow = 0u;
        for (uint32_t i = 0; i < len; ++i) {
            const uint64_t av = da[i];
            const uint64_t bv = (i < b.len ? static_cast<uint64_t>(db[i]) : 0ull) + borrow;
            if (av >= bv) {
                da[i] = static_cast<uint32_t>(av - bv);
                borrow = 0u;
            } else {
                da[i] = static_cast<uint32_t>((1ull << 32u) + av - bv);
                borrow = 1u;
            }
        }
        trim();
    }

    static CompileUInt sub(const CompileUInt& a, const CompileUInt& b) {
        CompileUInt r = a;
        r.subInPlace(b);
        return r;
    }

    static CompileUInt mul(const CompileUInt& a, const CompileUInt& b) {
        if (a.isZero() || b.isZero()) return zero(a.alloc);
        if (a.isOne()) return b;
        if (b.isOne()) return a;
        if (a.len == 1u && b.len == 1u) {
            return fromU64(static_cast<uint64_t>(a.data()[0]) * static_cast<uint64_t>(b.data()[0]), a.alloc);
        }
        const uint64_t outLen64 = static_cast<uint64_t>(a.len) + static_cast<uint64_t>(b.len);
        if (outLen64 > UINT32_MAX) throw std::bad_alloc();
        const uint32_t outLen = static_cast<uint32_t>(outLen64);
        CompileUInt out(a.alloc);
        out.resizeZero(outLen);
        const uint32_t* da = a.data();
        const uint32_t* db = b.data();
        uint32_t* dout = out.dataMut();
        for (uint32_t i = 0; i < a.len; ++i) {
            const uint64_t av = da[i];
            if (av == 0u) continue;
            uint64_t carry = 0u;
            for (uint32_t j = 0; j < b.len; ++j) {
                const uint64_t cur = static_cast<uint64_t>(dout[i + j]) + av * static_cast<uint64_t>(db[j]) + carry;
                dout[i + j] = static_cast<uint32_t>(cur & 0xFFFFFFFFull);
                carry = cur >> 32u;
            }
            dout[i + b.len] += static_cast<uint32_t>(carry);
        }
        out.trim();
        return out;
    }

    static std::pair<CompileUInt, CompileUInt> divMod(const CompileUInt& a, const CompileUInt& b) {
        if (a.isZero() || cmp(a, b) < 0) return {zero(a.alloc), a};
        if (b.isOne()) return {a, zero(a.alloc)};
        if (b.len == 1u) {
            const uint64_t d = b.data()[0];
            CompileUInt q(a.alloc);
            q.resizeZero(a.len);
            const uint32_t* da = a.data();
            uint32_t* dq = q.dataMut();
            uint64_t rem = 0u;
            for (uint32_t i = a.len; i-- > 0u;) {
                const uint64_t cur = (rem << 32u) | da[i];
                dq[i] = static_cast<uint32_t>(cur / d);
                rem = cur % d;
            }
            q.trim();
            return {std::move(q), fromU64(rem, a.alloc)};
        }
        if (a.len <= 2u && b.len <= 2u) {
            const uint64_t av = a.toU64();
            const uint64_t bv = b.toU64();
            return {fromU64(av / bv, a.alloc), fromU64(av % bv, a.alloc)};
        }
        const uint64_t diffBits = a.bitLength() - b.bitLength();
        CompileUInt rem = a;
        CompileUInt cur = shlBits(b, diffBits);
        CompileUInt q(a.alloc);
        q.resizeZero(static_cast<uint32_t>(diffBits / 32ull) + 1u);
        uint32_t* dq = q.dataMut();
        for (uint64_t bit = diffBits + 1u; bit-- > 0u;) {
            if (cmp(rem, cur) >= 0) {
                rem.subInPlace(cur);
                dq[static_cast<uint32_t>(bit / 32ull)] |= (1u << static_cast<uint32_t>(bit % 32ull));
            }
            if (bit > 0u) cur.shrBitsInPlace(1u);
        }
        q.trim();
        return {std::move(q), std::move(rem)};
    }

    // Binary Stein GCD for odd positive integers a, b.
    static CompileUInt gcdOdd(CompileUInt a, CompileUInt b) noexcept {
        if (a.isOne() || b.isOne()) return one(a.alloc);
        if (a.len <= 2u && b.len <= 2u) {
            uint64_t x = a.toU64();
            uint64_t y = b.toU64();
            while (x != y) {
                if (x > y) {
                    x -= y;
                    x >>= static_cast<unsigned>(std::countr_zero(x));
                } else {
                    y -= x;
                    y >>= static_cast<unsigned>(std::countr_zero(y));
                }
            }
            return fromU64(x, a.alloc);
        }
        for (;;) {
            const int c = cmp(a, b);
            if (c == 0) return a;
            if (c > 0) {
                a.subInPlace(b);
                a.shrBitsInPlace(a.ctz());
                if (a.isOne()) return a;
            } else {
                b.subInPlace(a);
                b.shrBitsInPlace(b.ctz());
                if (b.isOne()) return b;
            }
        }
    }
};

// Exact non-negative extended rational: (num / den) * 2^exp2, with odd coprime num, den when finite positive.
struct CompileRat {
    CompileUInt num;
    CompileUInt den;
    int64_t exp2 = 0;
    bool isInf = false;

    explicit CompileRat(AllocState a) noexcept
        : num(CompileUInt::zero(a)), den(CompileUInt::one(a)), exp2(0), isInf(false) {}

    CompileRat(CompileUInt n, CompileUInt d, int64_t e, bool infFlag) noexcept
        : num(std::move(n)), den(std::move(d)), exp2(e), isInf(infFlag) {}

    AllocState allocState() const noexcept { return num.alloc; }
    bool isZero() const noexcept { return !isInf && num.isZero(); }
    bool isFinitePos() const noexcept { return !isInf && !num.isZero(); }

    static CompileRat zero(AllocState a) noexcept { return CompileRat(a); }

    static CompileRat one(AllocState a) noexcept {
        return CompileRat(CompileUInt::one(a), CompileUInt::one(a), 0, false);
    }

    static CompileRat inf(AllocState a) noexcept {
        return CompileRat(CompileUInt::zero(a), CompileUInt::one(a), 0, true);
    }

    static CompileRat normalize(CompileUInt n, CompileUInt d, int64_t e) {
        const AllocState a = n.alloc;
        if (n.isZero()) return zero(a);
        const uint64_t tn = n.ctz();
        if (tn > 0u) {
            n.shrBitsInPlace(tn);
            e += static_cast<int64_t>(tn);
        }
        const uint64_t td = d.ctz();
        if (td > 0u) {
            d.shrBitsInPlace(td);
            e -= static_cast<int64_t>(td);
        }
        if (!n.isOne() && !d.isOne()) {
            const CompileUInt g = CompileUInt::gcdOdd(n, d);
            if (!g.isOne()) {
                n = CompileUInt::divMod(n, g).first;
                d = CompileUInt::divMod(d, g).first;
            }
        }
        return CompileRat(std::move(n), std::move(d), e, false);
    }

    static CompileRat fromDouble(double x, AllocState a) noexcept {
        if (!(x > 0.0)) return zero(a);
        if (!std::isfinite(x)) return inf(a);
        int e = 0;
        const double m = std::frexp(x, &e);
        const uint64_t mant = static_cast<uint64_t>(std::ldexp(m, 53));
        const unsigned tz = static_cast<unsigned>(std::countr_zero(mant));
        return CompileRat(
            CompileUInt::fromU64(mant >> tz, a),
            CompileUInt::one(a),
            static_cast<int64_t>(e - 53) + static_cast<int64_t>(tz),
            false);
    }

    static CompileRat oneMinusDouble(double loss, AllocState a) {
        if (!(loss > 0.0)) return one(a);
        if (loss >= 1.0) return zero(a);
        auto res = one(a).sub(fromDouble(loss, a));
        return res ? std::move(*res) : zero(a);
    }

    static int cmpExact(const CompileRat& a, const CompileRat& b) {
        if (a.isInf || b.isInf) return (a.isInf == b.isInf) ? 0 : (a.isInf ? 1 : -1);
        if (a.isZero() || b.isZero()) return (a.isZero() == b.isZero()) ? 0 : (a.isZero() ? -1 : 1);
        // O(1) bit-length rank short-circuit (avoids large shifts whenever values differ by >= 4x).
        const int64_t aRank = static_cast<int64_t>(a.num.bitLength()) - static_cast<int64_t>(a.den.bitLength()) + a.exp2;
        const int64_t bRank = static_cast<int64_t>(b.num.bitLength()) - static_cast<int64_t>(b.den.bitLength()) + b.exp2;
        if (aRank >= bRank + 2) return 1;
        if (bRank >= aRank + 2) return -1;

        CompileUInt lhs = CompileUInt::mul(a.num, b.den);
        CompileUInt rhs = CompileUInt::mul(b.num, a.den);
        if (a.exp2 > b.exp2) {
            lhs = CompileUInt::shlBits(lhs, static_cast<uint64_t>(a.exp2 - b.exp2));
        } else if (b.exp2 > a.exp2) {
            rhs = CompileUInt::shlBits(rhs, static_cast<uint64_t>(b.exp2 - a.exp2));
        }
        return CompileUInt::cmp(lhs, rhs);
    }

    static CompileRat minVal(const CompileRat& a, const CompileRat& b) {
        return cmpExact(a, b) <= 0 ? a : b;
    }

    CompileRat operator*(const CompileRat& b) const {
        const AllocState a = allocState();
        if (isZero() || b.isZero()) return zero(a);
        if (isInf || b.isInf) return inf(a);
        CompileUInt an = num, ad = den, bn = b.num, bd = b.den;
        if (!an.isOne() && !bd.isOne()) {
            const CompileUInt g1 = CompileUInt::gcdOdd(an, bd);
            if (!g1.isOne()) {
                an = CompileUInt::divMod(an, g1).first;
                bd = CompileUInt::divMod(bd, g1).first;
            }
        }
        if (!bn.isOne() && !ad.isOne()) {
            const CompileUInt g2 = CompileUInt::gcdOdd(bn, ad);
            if (!g2.isOne()) {
                bn = CompileUInt::divMod(bn, g2).first;
                ad = CompileUInt::divMod(ad, g2).first;
            }
        }
        return CompileRat(
            CompileUInt::mul(an, bn),
            CompileUInt::mul(ad, bd),
            exp2 + b.exp2,
            false);
    }

    CompileRat operator/(const CompileRat& b) const {
        const AllocState a = allocState();
        if (isInf) return inf(a);
        if (b.isZero()) return inf(a);
        if (isZero() || b.isInf) return zero(a);
        CompileRat invB(b.den, b.num, -b.exp2, false);
        return (*this) * invB;
    }

    CompileRat operator+(const CompileRat& b) const {
        const AllocState a = allocState();
        if (isInf || b.isInf) return inf(a);
        if (isZero()) return b;
        if (b.isZero()) return *this;
        const int64_t minE = std::min(exp2, b.exp2);
        CompileUInt lhs = CompileUInt::mul(num, b.den);
        CompileUInt rhs = CompileUInt::mul(b.num, den);
        if (exp2 > minE) lhs = CompileUInt::shlBits(lhs, static_cast<uint64_t>(exp2 - minE));
        if (b.exp2 > minE) rhs = CompileUInt::shlBits(rhs, static_cast<uint64_t>(b.exp2 - minE));
        return normalize(CompileUInt::add(lhs, rhs), CompileUInt::mul(den, b.den), minE);
    }

    // Returns exact (*this - b) iff strictly positive; else std::nullopt.
    std::optional<CompileRat> sub(const CompileRat& b) const {
        const AllocState a = allocState();
        if (isInf) return b.isInf ? std::nullopt : std::optional<CompileRat>(inf(a));
        if (b.isInf || isZero()) return std::nullopt;
        if (b.isZero()) return *this;
        if (cmpExact(*this, b) <= 0) return std::nullopt;
        const int64_t minE = std::min(exp2, b.exp2);
        CompileUInt lhs = CompileUInt::mul(num, b.den);
        CompileUInt rhs = CompileUInt::mul(b.num, den);
        if (exp2 > minE) lhs = CompileUInt::shlBits(lhs, static_cast<uint64_t>(exp2 - minE));
        if (b.exp2 > minE) rhs = CompileUInt::shlBits(rhs, static_cast<uint64_t>(b.exp2 - minE));
        return normalize(CompileUInt::sub(lhs, rhs), CompileUInt::mul(den, b.den), minE);
    }

    // Convert exact CompileRat to downward 159-bit (3-limb) ScaledPos for hot-path runtime weights & routes.
    ScaledPos toScaledPos() const {
        if (isInf) return ScaledPos::inf();
        if (isZero()) return ScaledPos::zero();
        const int64_t bitDiff = static_cast<int64_t>(num.bitLength()) - static_cast<int64_t>(den.bitLength());
        const int64_t shift = 164 - bitDiff;
        CompileUInt q(allocState());
        if (shift >= 0) {
            q = CompileUInt::divMod(CompileUInt::shlBits(num, static_cast<uint64_t>(shift)), den).first;
        } else {
            q = CompileUInt::divMod(num, CompileUInt::shlBits(den, static_cast<uint64_t>(-shift))).first;
        }
        // q is floor(exact * 2^shift) with ~164 bits. Extract up to 3 downward non-overlapping 53-bit limbs.
        const uint64_t bl = q.bitLength();
        if (bl == 0u) return ScaledPos::zero();
        const int64_t hiShift = (bl > 53u) ? static_cast<int64_t>(bl - 53u) : 0;
        CompileUInt hiInt = q;
        hiInt.shrBitsInPlace(static_cast<uint64_t>(hiShift));
        const double hiD = static_cast<double>(hiInt.toU64());
        CompileUInt rem1 = CompileUInt::sub(q, CompileUInt::shlBits(hiInt, static_cast<uint64_t>(hiShift)));
        double loD = 0.0;
        double lo2D = 0.0;
        if (!rem1.isZero()) {
            const uint64_t r1bl = rem1.bitLength();
            const int64_t loShift = (r1bl > 53u) ? static_cast<int64_t>(r1bl - 53u) : 0;
            CompileUInt loInt = rem1;
            if (loShift > 0) loInt.shrBitsInPlace(static_cast<uint64_t>(loShift));
            loD = std::ldexp(static_cast<double>(loInt.toU64()), static_cast<int>(loShift - hiShift));
            CompileUInt rem2 = CompileUInt::sub(rem1, CompileUInt::shlBits(loInt, static_cast<uint64_t>(loShift)));
            if (!rem2.isZero()) {
                const uint64_t r2bl = rem2.bitLength();
                const int64_t lo2Shift = (r2bl > 53u) ? static_cast<int64_t>(r2bl - 53u) : 0;
                if (lo2Shift > 0) rem2.shrBitsInPlace(static_cast<uint64_t>(lo2Shift));
                lo2D = std::ldexp(static_cast<double>(rem2.toU64()), static_cast<int>(lo2Shift - hiShift));
            }
        }
        return ScaledPos::normalize3(hiD, loD, lo2D, exp2 - shift + hiShift, false);
    }

    // Materialize to binary64 ONLY at the public ABI boundary via single-rounding IEEE-754 nearest-even:
    // +INFINITY iff truly unbounded; 0.0 iff exact zero; finite positive saturates to [DBL_TRUE_MIN, DBL_MAX].
    double toDoubleSaturated() const {
        if (isInf) return std::numeric_limits<double>::infinity();
        if (isZero()) return 0.0;
        const int64_t bn = static_cast<int64_t>(num.bitLength());
        const int64_t bd = static_cast<int64_t>(den.bitLength());
        const int64_t approxExp = (bn - bd) + exp2;
        if (approxExp > 1026) return std::numeric_limits<double>::max();
        if (approxExp < -1077) return std::numeric_limits<double>::denorm_min();

        // Determine exact e = floor(log2((num / den) * 2^exp2)).
        int cmpAligned = 0;
        if (bn >= bd) {
            cmpAligned = CompileUInt::cmp(num, CompileUInt::shlBits(den, static_cast<uint64_t>(bn - bd)));
        } else {
            cmpAligned = CompileUInt::cmp(CompileUInt::shlBits(num, static_cast<uint64_t>(bd - bn)), den);
        }
        int64_t e = (cmpAligned >= 0) ? approxExp : (approxExp - 1);
        if (e > 1023) return std::numeric_limits<double>::max();
        if (e < -1074) return std::numeric_limits<double>::denorm_min();

        // Exact shift k such that normal values scale to [2^52, 2^53) and subnormals to [1, 2^52).
        int64_t k = (e >= -1022) ? (52 - e) : 1074;
        const int64_t netShift = exp2 + k;
        CompileUInt A = (netShift > 0) ? CompileUInt::shlBits(num, static_cast<uint64_t>(netShift)) : num;
        CompileUInt B = (netShift < 0) ? CompileUInt::shlBits(den, static_cast<uint64_t>(-netShift)) : den;
        auto [qInt, rInt] = CompileUInt::divMod(A, B);
        uint64_t Q = qInt.toU64();

        // Single exact IEEE-754 round-to-nearest, ties-to-even check: compare 2*R vs B.
        if (!rInt.isZero()) {
            const CompileUInt twoR = CompileUInt::shlBits(rInt, 1u);
            const int cmpHalf = CompileUInt::cmp(twoR, B);
            if (cmpHalf > 0 || (cmpHalf == 0 && (Q & 1ull) != 0ull)) {
                ++Q;
            }
        }
        if (e >= -1022 && Q == (1ull << 53u)) {
            Q >>= 1u;
            ++e;
            --k;
            if (e > 1023) return std::numeric_limits<double>::max();
        }
        return std::ldexp(static_cast<double>(Q), -static_cast<int>(k));
    }
};

struct LexiconExactData {
    CoreVec<CompileRat> invVal;     // size nM: exact invVal[u] * (rate / (1 - loss)) <= invVal[v]
    CoreVec<CompileRat> routeRates; // flat nM * nM: exact route rateProd (zero if absent)

    explicit LexiconExactData(AllocState a) noexcept : invVal(a), routeRates(a) {}
};

} // namespace ogmr::detail
