#pragma once

#include "graph.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstring>
#include <limits>
#include <new>
#include <optional>
#include <type_traits>
#include <utility>

struct OgmrExecutionImpl;

struct OgmrAdapterImpl : public ogmr::detail::RefCounted<OgmrAdapterImpl> {
    ogmr::detail::IntrusivePtr<OgmrContextImpl> context;
    OgmrInChannelOpenFn    inChannelOpen    = nullptr;
    OgmrInChannelStepFn    inChannelStep    = nullptr;
    OgmrInChannelCloseFn   inChannelClose   = nullptr;
    OgmrOutChannelOpenFn   outChannelOpen   = nullptr;
    OgmrOutChannelPulseFn  outChannelPulse  = nullptr;
    OgmrOutChannelStreamFn outChannelStream = nullptr;
    OgmrOutChannelCloseFn  outChannelClose  = nullptr;
    OgmrMergeLociFn        mergeLoci        = nullptr;
    OgmrDiagnosticFn       onDiagnostic     = nullptr;
    OgmrCancelResidualFn   cancelResidual   = nullptr;

    OgmrAdapterImpl(ogmr::detail::AllocState a,
                    ogmr::detail::IntrusivePtr<OgmrContextImpl> ctx,
                    OgmrInChannelOpenFn inChannelOpenFn,
                    OgmrInChannelStepFn inChannelStepFn,
                    OgmrInChannelCloseFn inChannelCloseFn,
                    OgmrOutChannelOpenFn outChannelOpenFn,
                    OgmrOutChannelPulseFn outChannelPulseFn,
                    OgmrOutChannelStreamFn outChannelStreamFn,
                    OgmrOutChannelCloseFn outChannelCloseFn,
                    OgmrMergeLociFn mergeFn,
                    OgmrDiagnosticFn diagFn,
                    OgmrCancelResidualFn cancelResidualFn) noexcept
        : RefCounted(a),
          context(std::move(ctx)),
          inChannelOpen(inChannelOpenFn),
          inChannelStep(inChannelStepFn),
          inChannelClose(inChannelCloseFn),
          outChannelOpen(outChannelOpenFn),
          outChannelPulse(outChannelPulseFn),
          outChannelStream(outChannelStreamFn),
          outChannelClose(outChannelCloseFn),
          mergeLoci(mergeFn),
          onDiagnostic(diagFn),
          cancelResidual(cancelResidualFn) {}
};

struct OgmrAdapterBuilderImpl : public ogmr::detail::RefCounted<OgmrAdapterBuilderImpl> {
    uint32_t activeOpDepth = 0;
    ogmr::detail::IntrusivePtr<OgmrContextImpl> context;
    OgmrInChannelOpenFn    inChannelOpen    = nullptr;
    OgmrInChannelStepFn    inChannelStep    = nullptr;
    OgmrInChannelCloseFn   inChannelClose   = nullptr;
    OgmrOutChannelOpenFn   outChannelOpen   = nullptr;
    OgmrOutChannelPulseFn  outChannelPulse  = nullptr;
    OgmrOutChannelStreamFn outChannelStream = nullptr;
    OgmrOutChannelCloseFn  outChannelClose  = nullptr;
    OgmrMergeLociFn        mergeLoci        = nullptr;
    OgmrDiagnosticFn       onDiagnostic     = nullptr;
    OgmrCancelResidualFn   cancelResidual   = nullptr;

    OgmrAdapterBuilderImpl(ogmr::detail::AllocState a,
                           ogmr::detail::IntrusivePtr<OgmrContextImpl> ctx) noexcept
        : RefCounted(a), context(std::move(ctx)) {}

    void clear() noexcept {
        inChannelOpen    = nullptr;
        inChannelStep    = nullptr;
        inChannelClose   = nullptr;
        outChannelOpen   = nullptr;
        outChannelPulse  = nullptr;
        outChannelStream = nullptr;
        outChannelClose  = nullptr;
        mergeLoci        = nullptr;
        onDiagnostic     = nullptr;
        cancelResidual   = nullptr;
    }

    OgmrStatus build(ogmr::detail::IntrusivePtr<OgmrAdapterImpl>& outAdapter) const;
};

struct MatchReportItem {
    ogmr::detail::AlignedLocusBuf hitLocus;
    double gain = 0.0;

    MatchReportItem(ogmr::detail::AllocState a, OgmrBytesView view, double g)
        : hitLocus(a), gain(g) {
        hitLocus.assign(view);
    }
};

struct OgmrChannelOpenContextImpl {
    double bandwidth = std::numeric_limits<double>::infinity();
    bool hasNewOutLocus = false;
    bool shouldClose = false;
    ogmr::detail::AlignedLocusBuf newOutLocus;

    explicit OgmrChannelOpenContextImpl(ogmr::detail::AllocState a) noexcept
        : newOutLocus(a) {}
};

struct OgmrInChannelContextImpl {
    double supply = 0.0;
    bool hasNewOutLocus = false;
    bool shouldClose = false;
    ogmr::detail::AlignedLocusBuf newOutLocus;

    explicit OgmrInChannelContextImpl(ogmr::detail::AllocState a) noexcept
        : newOutLocus(a) {}
};

struct OgmrOutChannelContextImpl {
    ogmr::detail::AllocState alloc;
    bool isPulse = false;
    double consumed = 0.0;
    bool hasNewOutLocus = false;
    bool shouldClose = false;
    ogmr::detail::AlignedLocusBuf newOutLocus;
    ogmr::detail::CoreVec<MatchReportItem> matches;

    explicit OgmrOutChannelContextImpl(ogmr::detail::AllocState a, bool pulse) noexcept
        : alloc(a), isPulse(pulse), newOutLocus(a), matches(a) {}
};

struct OgmrLocusSinkImpl {
    bool hasWritten = false;
    ogmr::detail::AlignedLocusBuf written;

    explicit OgmrLocusSinkImpl(ogmr::detail::AllocState a) noexcept : written(a) {}
};

namespace ogmr::detail {

// Non-dereferencing monotonic-cookie lookup & guarded scoped mutators into current thread's active callback stack.
OgmrStatus scopedChannelOpenSetBandwidth(OgmrChannelOpenContext ctx, double bandwidth) noexcept;
OgmrStatus scopedChannelOpenSetOutLocus(OgmrChannelOpenContext ctx, OgmrBytesView outLocus) noexcept;
OgmrStatus scopedChannelOpenClose(OgmrChannelOpenContext ctx) noexcept;
OgmrStatus scopedInChannelSupply(OgmrInChannelContext ctx, double amount) noexcept;
OgmrStatus scopedInChannelSetOutLocus(OgmrInChannelContext ctx, OgmrBytesView outLocus) noexcept;
OgmrStatus scopedInChannelClose(OgmrInChannelContext ctx) noexcept;
OgmrStatus scopedOutChannelConsume(OgmrOutChannelContext ctx, double amount) noexcept;
OgmrStatus scopedOutChannelAddMatch(OgmrOutChannelContext ctx, OgmrBytesView hitLocus, double gain) noexcept;
OgmrStatus scopedOutChannelSetOutLocus(OgmrOutChannelContext ctx, OgmrBytesView outLocus) noexcept;
OgmrStatus scopedOutChannelClose(OgmrOutChannelContext ctx) noexcept;
OgmrStatus scopedLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus) noexcept;

// Non-dereferencing Execution-destruction reentrancy firewall (protects custom allocator deallocate() hooks).
bool isExecutionInRelease(const OgmrExecutionImpl* exec) noexcept;
void clearExecutionReleaseFrames(const OgmrExecutionImpl* exec) noexcept;
void releaseExecutionGuarded(OgmrExecutionImpl* exec) noexcept;

struct MeasureLedger {
    ScaledPos inflow    = ScaledPos::zero();
    ScaledPos convIn    = ScaledPos::zero();
    ScaledPos convOut   = ScaledPos::zero();
    ScaledPos absorbed  = ScaledPos::zero();
    ScaledPos unhandled = ScaledPos::zero();
    ScaledPos cancelled = ScaledPos::zero();
    ScaledPos::ShewchukPosAcc inflowExact{};
    ScaledPos::ShewchukPosAcc cancelledExact{};
};

struct DecaySplit {
    ScaledPos rem  = ScaledPos::zero();
    ScaledPos loss = ScaledPos::zero();
};

// V31-R3: Shared 7-term odd-terminated alternating-series upper bounds in 159-bit ScaledTD
// for 0 < x <= 2^-16 (truncation remainder < x^8 / 40320 < 2^-143, certified above 106-bit operational bounds):
//   1 - exp(-x)           <= x - x^2/2 + x^3/6 - x^4/24 + x^5/120 - x^6/720 + x^7/5040
//   1 - (1 - exp(-x)) / x <= x/2 - x^2/6 + x^3/24 - x^4/120 + x^5/720 - x^6/5040 + x^7/40320
inline ScaledPos::ScaledTD tdDecayFracUp(const ScaledPos::ScaledTD& x) noexcept {
    using TD = ScaledPos::ScaledTD;
    if (!x.isPos()) return TD{};
    const TD cOne = TD::fromDouble(1.0);
    const TD x2 = TD::mul(x, x);
    const TD x3 = TD::mul(x2, x);
    const TD x4 = TD::mul(x3, x);
    const TD x5 = TD::mul(x4, x);
    const TD x6 = TD::mul(x5, x);
    const TD x7 = TD::mul(x6, x);
    TD s = TD::sub(x, TD::mul(TD::fromDouble(0.5), x2));
    s = TD::add(s, TD::div(x3, TD::fromDouble(6.0)));
    s = TD::sub(s, TD::div(x4, TD::fromDouble(24.0)));
    s = TD::add(s, TD::div(x5, TD::fromDouble(120.0)));
    s = TD::sub(s, TD::div(x6, TD::fromDouble(720.0)));
    s = TD::add(s, TD::div(x7, TD::fromDouble(5040.0)));
    (void)cOne;
    return s;
}

inline ScaledPos::ScaledTD tdInLeakFracUp(const ScaledPos::ScaledTD& x) noexcept {
    using TD = ScaledPos::ScaledTD;
    if (!x.isPos()) return TD{};
    const TD x2 = TD::mul(x, x);
    const TD x3 = TD::mul(x2, x);
    const TD x4 = TD::mul(x3, x);
    const TD x5 = TD::mul(x4, x);
    const TD x6 = TD::mul(x5, x);
    const TD x7 = TD::mul(x6, x);
    TD s = TD::sub(TD::mul(TD::fromDouble(0.5), x), TD::div(x2, TD::fromDouble(6.0)));
    s = TD::add(s, TD::div(x3, TD::fromDouble(24.0)));
    s = TD::sub(s, TD::div(x4, TD::fromDouble(120.0)));
    s = TD::add(s, TD::div(x5, TD::fromDouble(720.0)));
    s = TD::sub(s, TD::div(x6, TD::fromDouble(5040.0)));
    s = TD::add(s, TD::div(x7, TD::fromDouble(40320.0)));
    return s;
}

// Unified conservation-consistent 159-bit (3-limb) ScaledPos LIF decay split (evaluated in 159-bit ScaledTD):
// - Enforces rem <= curA * exp(-gamma*dt) strictly across x in (0, +inf) while preserving all 3 ScaledPos
//   limbs across the entire internal exponent domain (including internal subnormal states; V33-R3).
// - Binary64 downward payout quantization happens strictly at the external callback boundary; persistent
//   NodeLeak channels reconcile committed state transitions (decay, inflow addition, split & firing residuals)
//   via 48-limb scale-aware ShewchukPosAcc (V33-R3 + V34-R2 + V35-R1).
inline DecaySplit computeDecaySplit(const ScaledPos& curA, double gamma, const ScaledPos& dtS) noexcept {
    if (curA.isZero()) return {ScaledPos::zero(), ScaledPos::zero()};
    if (!(gamma > 0.0) || dtS.isZero()) return {curA, ScaledPos::zero()};
    const ScaledPos gammaS = ScaledPos::fromDouble(gamma);
    const ScaledPos xUp = gammaS.mulUp(dtS);
    if (xUp.isInf) return {ScaledPos::zero(), curA};

    using TD = ScaledPos::ScaledTD;
    const TD curATD = TD::fromScaledPos(curA);
    const TD xTD    = TD::mul(TD::fromScaledPos(gammaS), TD::fromScaledPos(dtS));
    const TD cOne   = TD::fromDouble(1.0);

    if (ScaledPos::cmpExact(xUp, ScaledPos::fromDouble(std::ldexp(1.0, -16))) <= 0) {
        const TD lossFracUp = TD::mul(tdDecayFracUp(xTD), TD::add(cOne, TD::fromDouble(std::ldexp(1.0, -140))));
        const ScaledPos rawLoss = TD::mul(curATD, lossFracUp).toScaledPosUp();
        const auto remOpt = curA.sub(rawLoss);
        if (!remOpt) return {ScaledPos::zero(), curA};
        const ScaledPos rem = *remOpt;
        if (ScaledPos::cmpExact(rem, curA) >= 0) return {curA, ScaledPos::zero()};
        const ScaledPos actualLoss = curA.sub(rem).value_or(ScaledPos::zero());
        return {rem, actualLoss};
    }

    const TD eNegTD = TD::expNegTD(xTD);
    const TD facDownTD = TD::mul(eNegTD, TD::sub(cOne, TD::fromDouble(std::ldexp(1.0, -128))));
    const ScaledPos rem = ScaledPos::minVal(TD::mul(curATD, facDownTD).toScaledPosDown(), curA);
    if (ScaledPos::cmpExact(rem, curA) >= 0) return {curA, ScaledPos::zero()};
    const ScaledPos loss = curA.sub(rem).value_or(ScaledPos::zero());
    return {rem, loss};
}

inline ScaledPos computeDecayRetained(const ScaledPos& curA, double gamma, const ScaledPos& dtS) noexcept {
    return computeDecaySplit(curA, gamma, dtS).rem;
}

// V31-R3 + V32-R3a/b: 159-bit ScaledTD-certified downward retained gain `amt * (1 - exp(-gamma*dt)) / (gamma*dt)`.
// Soundness: strictly < min(amt, amt * (1 - exp(-gamma*dt)) / (gamma*dt)) across ALL finite x in (0, +inf)
// (eliminates V32-R3b large-x false pulses via explicit S - S*expUp(x) subtraction + 1 - 2^-142 enclosure).
// Precision: retains full 159-bit 3-limb internal precision across ALL finite x without single-double truncation (V32-R3a).
inline ScaledPos computeKeptGain(const ScaledPos& amt, double gamma, const ScaledPos& dtS) noexcept {
    if (amt.isZero()) return ScaledPos::zero();
    if (!(gamma > 0.0) || dtS.isZero()) return amt;
    const ScaledPos gammaS = ScaledPos::fromDouble(gamma);
    const ScaledPos xUp = gammaS.mulUp(dtS);
    if (xUp.isInf) return ScaledPos::zero();

    using TD = ScaledPos::ScaledTD;
    const TD amtTD = TD::fromScaledPos(amt);
    const TD xTD   = TD::mul(TD::fromScaledPos(gammaS), TD::fromScaledPos(dtS));
    const TD cOne  = TD::fromDouble(1.0);

    if (ScaledPos::cmpExact(xUp, ScaledPos::fromDouble(std::ldexp(1.0, -16))) <= 0) {
        const TD inLeakUp = TD::mul(tdInLeakFracUp(xTD), TD::add(cOne, TD::fromDouble(std::ldexp(1.0, -140))));
        const ScaledPos rawLeak = TD::mul(amtTD, inLeakUp).toScaledPosUp();
        return amt.sub(rawLeak).value_or(ScaledPos::zero());
    }

    const TD eNegTD = TD::expNegTD(xTD);
    if (ScaledPos::cmpExact(xUp, ScaledPos::fromDouble(0.5)) < 0) {
        const TD betaDownTD = TD::mul(TD::div(TD::sub(cOne, eNegTD), xTD),
                                      TD::sub(cOne, TD::fromDouble(std::ldexp(1.0, -128))));
        return ScaledPos::minVal(TD::mul(amtTD, betaDownTD).toScaledPosDown(), amt);
    }

    // x >= 0.5: Unified 159-bit ScaledTD lower enclosure on S * (1 - exp(-x)) = S - S * exp(-x).
    // - For 0.5 <= x <= 105: exp(-x) >= 2^-152 (gap <= 152 <= 200), so sTD - sTD * eNegUpTD subtracts the
    //   strict upper bound on S * exp(-x) without truncation, then multiplies by (1 - 2^-142) to cover TD rounding.
    // - For x > 105: exp(-x) < 2^-151.4 << 2^-142, so multiplying by (1 - 2^-142) strictly dominates exp(-x)
    //   while preserving full 159-bit 3-limb internal precision for subsequent ticks (V32-R3a + V32-R3b).
    const TD sTD = TD::div(amtTD, xTD);
    const TD eNegUpTD = eNegTD.isPos()
        ? TD::mul(eNegTD, TD::add(cOne, TD::fromDouble(std::ldexp(1.0, -140))))
        : TD{};
    TD keptTD = eNegUpTD.isPos() ? TD::sub(sTD, TD::mul(sTD, eNegUpTD)) : sTD;
    if (!keptTD.isPos()) return ScaledPos::zero();
    keptTD = TD::mul(keptTD, TD::sub(cOne, TD::fromDouble(std::ldexp(1.0, -142))));
    return ScaledPos::minVal(keptTD.toScaledPosDown(), amt);
}

// Snap finite positive `v` downward to an exact integer multiple of 2^gridExp (for 1 <= v.exp2 - gridExp <= 106).
// Guarantees: returned `s <= v` and `s` fits in <= 2 limbs on the 2^gridExp grid (zero 3rd-limb growth across splits).
inline ScaledPos snapDownToPow2Grid(const ScaledPos& v, int64_t gridExp) noexcept {
    if (!v.isFinitePos()) return v;
    if (v.exp2 <= gridExp) return ScaledPos::zero();
    const uint64_t diffU = static_cast<uint64_t>(v.exp2) - static_cast<uint64_t>(gridExp);
    if (diffU > 106u) return v;
    const int d = static_cast<int>(diffU);
    auto splitIntFrac = [&](double limb, double& intPart, double& fracPart) noexcept {
        if (limb == 0.0) { intPart = 0.0; fracPart = 0.0; return; }
        const double sc = std::ldexp(limb, d);
        if (!std::isfinite(sc)) { intPart = 0.0; fracPart = 0.0; return; }
        intPart = std::trunc(sc);
        fracPart = sc - intPart;
    };
    double i0 = 0.0, f0 = 0.0, i1 = 0.0, f1 = 0.0, i2 = 0.0, f2 = 0.0;
    splitIntFrac(v.hi,  i0, f0);
    splitIntFrac(v.lo,  i1, f1);
    splitIntFrac(v.lo2, i2, f2);
    double fBuf[6];
    size_t fLen = 0u;
    if (f0 != 0.0) ScaledPos::growExp8(fBuf, fLen, f0);
    if (f1 != 0.0) ScaledPos::growExp8(fBuf, fLen, f1);
    if (f2 != 0.0) ScaledPos::growExp8(fBuf, fLen, f2);
    ScaledPos::compressExp8(fBuf, fLen);
    double fracFloor = 0.0;
    if (fLen > 0u) {
        const double fTop = fBuf[fLen - 1u];
        const double fl = std::floor(fTop);
        double rem = fTop - fl;
        if (rem == 0.0 && fLen >= 2u && fBuf[fLen - 2u] < 0.0) {
            fracFloor = fl - 1.0;
        } else {
            fracFloor = fl;
        }
    }
    double iBuf[8];
    size_t iLen = 0u;
    if (i0 != 0.0) ScaledPos::growExp8(iBuf, iLen, i0);
    if (i1 != 0.0) ScaledPos::growExp8(iBuf, iLen, i1);
    if (i2 != 0.0) ScaledPos::growExp8(iBuf, iLen, i2);
    if (fracFloor != 0.0) ScaledPos::growExp8(iBuf, iLen, fracFloor);
    ScaledPos::compressExp8(iBuf, iLen);
    const ScaledPos s = ScaledPos::fromCompressedExpWide(iBuf, iLen, ScaledPos::WideExp::fromI64(gridExp), 0, false);
    if (s.isFinitePos() && ScaledPos::cmpExact(s, v) <= 0) return s;
    return ScaledPos::zero();
}

// Truncate finite positive `v` downward to a single-limb exact binary64 significand (`lo == 0 && lo2 == 0`).
inline ScaledPos truncDownTo1Limb(const ScaledPos& v) noexcept {
    if (!v.isFinitePos()) return v;
    if (v.lo == 0.0 && v.lo2 == 0.0) return v;
    if (v.lo > 0.0 || (v.lo == 0.0 && v.lo2 > 0.0)) {
        return ScaledPos{v.hi, 0.0, 0.0, v.exp2, false};
    }
    const double hPrev = std::nextafter(v.hi, 0.0);
    if (hPrev >= 0.5) return ScaledPos{hPrev, 0.0, 0.0, v.exp2, false};
    return ScaledPos::normalize3(hPrev, 0.0, 0.0, v.exp2, false);
}

// Exact-complement ScaledPos split helper (C1 + H17 + H18 + V37-R1 + V38-R1):
// Given raw downward prefix `a1Raw <= exact_target`, enforces BOTH unconditional exact conservation
// (`exact(a1 + a2) == exact(x)`) AND downward prefix soundness (`a1 <= a1Raw <= exact_target`),
// preventing limb-growth truncation across arbitrarily many pulses AND tiny-fraction splits.
inline std::pair<ScaledPos, ScaledPos> finishExactScaledSplit(const ScaledPos& x,
                                                              ScaledPos a1,
                                                              bool allowExact2LimbBypass = false) noexcept {
    if (x.isZero() || a1.isZero()) return {ScaledPos::zero(), x};
    if (ScaledPos::cmpExact(a1, x) >= 0) return {x, ScaledPos::zero()};
    if (allowExact2LimbBypass && a1.lo2 == 0.0 &&
        (a1.lo == 0.0 || (a1.exp2 >= x.exp2 - 53 && std::abs(a1.lo) >= std::ldexp(1.0, -106)))) {
        const ScaledPos a2Direct = x.sub(a1).value_or(ScaledPos::zero());
        if (a2Direct.lo2 == 0.0 &&
            (a2Direct.lo == 0.0 || (a2Direct.exp2 >= x.exp2 - 53 && std::abs(a2Direct.lo) >= std::ldexp(1.0, -106))) &&
            ScaledPos::cmpExactSumVs(a1, a2Direct, x) == 0) {
            return {a1, a2Direct};
        }
    }
    if (a1.isFinitePos() && x.exp2 > INT64_MIN + 200) {
        const bool sparseLo = (x.lo != 0.0) && (std::abs(x.lo) < std::ldexp(1.0, -106));
        const int64_t gridBits = (sparseLo && x.lo2 != 0.0) ? 53 : 106;
        const ScaledPos snapped = snapDownToPow2Grid(a1, x.exp2 - gridBits);
        if (snapped.isFinitePos()) {
            a1 = snapped;
        } else if (x.lo2 == 0.0 && a1.exp2 >= x.exp2 - 1015) {
            // x occupies <= 2 limbs and a1 lies within sparse 3-limb range: downward 1-limb a1
            // guarantees x - a1 fits in <= 3 limbs with exact conservation (V37-R1).
            a1 = truncDownTo1Limb(a1);
        } else if (x.lo2 != 0.0 && !sparseLo && std::abs(x.lo2) >= std::ldexp(1.0, -159) &&
                   a1.exp2 > x.exp2 - 159) {
            a1 = snapDownToPow2Grid(a1, x.exp2 - 159);
        } else {
            a1 = ScaledPos::zero();
        }
    }
    if (a1.isZero()) return {ScaledPos::zero(), x};
    const ScaledPos a2 = x.sub(a1).value_or(ScaledPos::zero());
    if (ScaledPos::cmpExactSumVs(a1, a2, x) != 0) {
        return {ScaledPos::zero(), x};
    }
    return {a1, a2};
}

inline std::pair<ScaledPos, ScaledPos> exactScaledSplit(const ScaledPos& x, const ScaledPos& fS) noexcept {
    if (x.isZero() || fS.isZero()) return {ScaledPos::zero(), x};
    if (ScaledPos::cmpExact(fS, ScaledPos::one()) >= 0) return {x, ScaledPos::zero()};
    const ScaledPos a1 = ScaledPos::minVal(x * fS, x);
    return finishExactScaledSplit(x, a1, false);
}

// V38-R1: Exact-complement ratio split for `(x * numDt) / denDt` WITHOUT rounding `numDt / denDt` first!
// Preserves exact cancellation between `x` and `denDt` (e.g. `(3/8) * (1/8) / (3/4) = 1/16` bit-for-bit!)
// while unconditionally guaranteeing `exact(a1 + a2) == exact(x)` and `a1 <= (x * numDt) / denDt`.
inline std::pair<ScaledPos, ScaledPos> exactScaledSplitRatio(const ScaledPos& x,
                                                             const ScaledPos& numDt,
                                                             const ScaledPos& denDt) noexcept {
    if (x.isZero() || numDt.isZero()) return {ScaledPos::zero(), x};
    if (denDt.isZero() || ScaledPos::cmpExact(numDt, denDt) >= 0) return {x, ScaledPos::zero()};
    ScaledPos::ShewchukPosAcc prod{};
    prod.addExactProd(x, numDt);
    const ScaledPos a1Raw = ScaledPos::minVal(prod.finishDivDown(denDt), x);
    if (a1Raw.isZero()) return {ScaledPos::zero(), x};
    prod.subExactProd(a1Raw, denDt);
    const bool isExactQuot = prod.isExactZero();
    return finishExactScaledSplit(x, a1Raw, isExactQuot);
}

// V3-B2 + V38-R1: Shared exact causal window contribution helper used identically by predictor
// (`lifNextEventOpt`) and executor (`resolveLifExactStep`). Evaluates `floor_159((amt * winDt) / effSpan)`
// via unrounded `ShewchukPosAcc` product before certified division; full-span quantity is granted ONLY
// when `winDt >= effSpan` exactly.
inline ScaledPos computeExactLifWindowAmount(const ScaledPos& amt, const ScaledPos& winDt,
                                             const ScaledPos& effSpan) noexcept {
    if (effSpan.isZero() || ScaledPos::cmpExact(winDt, effSpan) >= 0) return amt;
    ScaledPos::ShewchukPosAcc prod{};
    prod.addExactProd(amt, winDt);
    return ScaledPos::minVal(prod.finishDivDown(effSpan), amt);
}

// V3-B1 + V31-R1 + V35-R3 + V38-R3: Allocation-free, unlimited-denominator, permutation-invariant summation (noexcept).
// Each common-denominator numerator sum is accumulated unrounded in a 48-limb ShewchukPosAcc (>1,400 bits)
// and divided directly via certified `finishDivDown(curDen)` (recovering exact representable 159-bit 3-limb
// quotients through sparse offset -1015 even when unrounded multi-arrival numerators exceed 159 bits);
// distinct denominators are visited in strictly ascending exact order.
// Uses a 64-element stack fast path and caller-supplied pre-sized scratch for O(n log n) scaling.
template <typename GetItem>
inline ScaledPos sumDeferredGroups(size_t count, GetItem&& getItem,
                                   std::pair<ScaledPos, ScaledPos>* pairScratch = nullptr,
                                   size_t pairScratchCap = 0u) noexcept {
    if (count == 0u) return ScaledPos::zero();
    constexpr size_t kStackCap = 64u;
    std::pair<ScaledPos, ScaledPos> stackBuf[kStackCap];
    auto* buf = (count <= kStackCap) ? stackBuf
              : ((pairScratch != nullptr && pairScratchCap >= count) ? pairScratch : nullptr);

    if (buf != nullptr) {
        size_t nPos = 0u;
        for (size_t i = 0u; i < count; ++i) {
            const auto [amt, den] = getItem(i);
            if (amt.isZero()) continue;
            buf[nPos++] = {amt, den};
        }
        if (nPos == 0u) return ScaledPos::zero();
        std::sort(buf, buf + nPos, [](const std::pair<ScaledPos, ScaledPos>& a,
                                      const std::pair<ScaledPos, ScaledPos>& b) noexcept {
            const bool aOne = a.second.isOneExact();
            const bool bOne = b.second.isOneExact();
            if (aOne != bOne) return aOne;
            const int dCmp = ScaledPos::cmpExact(a.second, b.second);
            if (dCmp != 0) return dCmp < 0;
            return ScaledPos::cmpExact(a.first, b.first) < 0;
        });
        ScaledPos::ShewchukPosAcc totalAcc{};
        size_t i = 0u;
        while (i < nPos) {
            const ScaledPos curDen = buf[i].second;
            const bool isUnit = curDen.isOneExact();
            size_t j = i + 1u;
            while (j < nPos && ScaledPos::cmpExact(buf[j].second, curDen) == 0) ++j;
            ScaledPos::ShewchukPosAcc grpAcc{};
            bool hasInf = false;
            int64_t maxExp = INT64_MIN;
            for (size_t k = i; k < j; ++k) {
                if (buf[k].first.isInf) { hasInf = true; break; }
                if (k == i || buf[k].first.exp2 > maxExp) maxExp = buf[k].first.exp2;
            }
            if (hasInf) {
                grpAcc.isInf = true;
            } else {
                grpAcc.initAtMaxExp(maxExp);
                for (size_t k = i; k < j; ++k) grpAcc.add(buf[k].first);
            }
            if (isUnit) totalAcc.add(grpAcc.finishDown());
            else totalAcc.add(grpAcc.finishDivDown(curDen));
            i = j;
        }
        return totalAcc.finishDown();
    }

    ScaledPos::ShewchukPosAcc totalAcc{};
    const ScaledPos direct = ScaledPos::sumExactOrdered(count, [&](size_t i) noexcept -> ScaledPos {
        const auto [amt, den] = getItem(i);
        return (!amt.isZero() && den.isOneExact()) ? amt : ScaledPos::zero();
    });
    totalAcc.add(direct);

    bool hasNextDen = false;
    ScaledPos minDen = ScaledPos::zero();
    for (size_t i = 0u; i < count; ++i) {
        const auto [amt, den] = getItem(i);
        if (amt.isZero() || den.isOneExact()) continue;
        if (!hasNextDen || ScaledPos::cmpExact(den, minDen) < 0) {
            minDen = den;
            hasNextDen = true;
        }
    }
    while (hasNextDen) {
        const ScaledPos curDen = minDen;
        auto grpAcc = ScaledPos::sumExactOrderedAcc(count, [&](size_t i) noexcept -> ScaledPos {
            const auto [amt, den] = getItem(i);
            return (!amt.isZero() && !den.isOneExact() && ScaledPos::cmpExact(den, curDen) == 0)
                ? amt : ScaledPos::zero();
        });
        totalAcc.add(grpAcc.finishDivDown(curDen));

        bool foundLarger = false;
        ScaledPos nextMinDen = ScaledPos::zero();
        for (size_t i = 0u; i < count; ++i) {
            const auto [amt, den] = getItem(i);
            if (amt.isZero() || den.isOneExact()) continue;
            if (ScaledPos::cmpExact(den, curDen) > 0 &&
                (!foundLarger || ScaledPos::cmpExact(den, nextMinDen) < 0)) {
                nextMinDen = den;
                foundLarger = true;
            }
        }
        minDen = nextMinDen;
        hasNextDen = foundLarger;
    }
    return totalAcc.finishDown();
}

struct LifCrossSolution {
    ScaledPos tau0          = ScaledPos::zero(); // Conservatively padded commit crossing time (stored in 159-bit 3-limb ScaledPos)
    ScaledPos remAfter      = ScaledPos::zero(); // Remaining time matching padded commit root (computed in ScaledTD, stored in 159-bit ScaledPos)
    ScaledPos orderTau0     = ScaledPos::zero(); // Unpadded crossing root (evaluated in 159-bit ScaledTD, materialized to 159-bit ScaledPos)
    ScaledPos orderRemAfter = ScaledPos::zero(); // Unpadded remaining time (evaluated in 159-bit ScaledTD, materialized to 159-bit ScaledPos)
    ScaledPos remSpanAfter  = ScaledPos::zero(); // Remaining active span effSpan - tauCommit (coupled to remAfter - tailRem, V33-R2 + V37-R1 + V38-R2)
    ScaledPos::ScaledTD orderTauTD{};            // V35-R4: Unpadded 159-bit crossing root retained for exact chronological ordering
    ScaledPos::ScaledTD orderRemTD{};            // V35-R4: Unpadded 159-bit remaining time retained for exact chronological ordering
    ScaledPos remAfterNum   = ScaledPos::zero(); // V39-R1: Exact zero-heap deferred rational numerator for zero-leak crossing remaining time
    ScaledPos remAfterDen   = ScaledPos::one();  // V39-R1: Exact zero-heap deferred rational denominator (1 when remAfter is exact dyadic)
};

// V32-R2: ScaledTD evaluation of -ln(1 - u) = -ln(v):
// - For u <= 2^-16: 10-term Taylor series (analytical truncation remainder < 2^-179).
// - For u > 2^-16: 2-step Newton refinement against expNegTD (empirically ~145 bits relative accuracy
//   just above u = 2^-16 where expNegTD compares values near 1).
inline ScaledPos::ScaledTD tdNegLnExact(const ScaledPos::ScaledTD& uTD, const ScaledPos::ScaledTD& vTD) noexcept {
    using TD = ScaledPos::ScaledTD;
    const TD cSmall = TD::fromDouble(std::ldexp(1.0, -16));
    if (!TD::sub(cSmall, uTD).isNeg()) {
        TD term = uTD;
        TD sum  = uTD;
        for (int k = 2; k <= 10; ++k) {
            term = TD::mul(term, uTD);
            sum  = TD::add(sum, TD::div(term, TD::fromDouble(static_cast<double>(k))));
        }
        return sum;
    }
    const ScaledPos uS = uTD.toScaledPos();
    const ScaledPos vS = vTD.toScaledPos();
    const ScaledPos y0S = (ScaledPos::cmpExact(uS, ScaledPos::fromDouble(0.5)) <= 0)
        ? ScaledPos::negLn1m(uS)
        : ScaledPos::negLn(vS);
    TD y = TD::fromScaledPos(y0S);
    for (int iter = 0; iter < 2; ++iter) {
        const TD e = TD::expNegTD(y);
        if (!e.isPos()) break;
        const TD diff = TD::sub(e, vTD);
        if (diff.isZero()) break;
        y = TD::add(y, TD::div(diff, e));
    }
    return y;
}

// Closed-form 159-bit ScaledTD analytical LIF crossing solver on [0, winDt]:
// - Strictly separates mathematical reachability certification from root approximation:
//   * For small x = gamma * limitTau <= 2^-16, compares cancellation-free 3-term zero-leak surplus against
//     the shared 7-term odd-terminated alternating-series positive leak upper bound (zero false pulses to DBL_TRUE_MIN);
//   * For x > 2^-16, certifies exact endpoint margin numTop - numBot * exp(-x) > 0 (Piece 1) or
//     gap2 - S * exp(-x) > 0 (Piece 2) in 159-bit ScaledTD;
// - Independently evaluates unpadded ordering endpoints (orderTau0, orderRemAfter) and conservatively padded
//   commit timestamps (tau0, remAfter, remSpanAfter) in 159-bit ScaledTD before separate 159-bit 3-limb ScaledPos
//   materializations so operational late-tick races preserve chronological order and positive remaining time
//   (V32-R2 + V33-R2 + V38-R2). Note: in deeper-than-pad cancellation regimes where the analytical remainder is smaller
//   than the commit pad (2^-136 / 2^-115 of tau), commitRem may clamp to 0 while orderRemAfter stays positive and
//   finite-bandwidth delivery completes cleanly on the next tick.
inline std::optional<LifCrossSolution> solveLifCrossing(
    const ScaledPos& availDecay, const ScaledPos& theta, double gamma,
    const ScaledPos& a0, const ScaledPos& amt,
    const ScaledPos& tRem, const ScaledPos& winDt, const ScaledPos& effSpan,
    const ScaledPos& tRemNumIn = ScaledPos::zero(), const ScaledPos& tRemDenIn = ScaledPos::one(),
    const ScaledPos& winDtNumIn = ScaledPos::zero(), const ScaledPos& winDtDenIn = ScaledPos::one(),
    const ScaledPos& rateNumIn = ScaledPos::zero(), const ScaledPos& rateDenIn = ScaledPos::one(),
    const ScaledPos::ShewchukPosAcc* a0ExactPtr = nullptr) noexcept {
    if (winDt.isZero() || amt.isZero() || effSpan.isZero()) return std::nullopt;
    if (ScaledPos::cmpExact(a0, theta) >= 0) {
        return LifCrossSolution{ScaledPos::zero(), tRem, ScaledPos::zero(), tRem, effSpan,
                                ScaledPos::ScaledTD{}, ScaledPos::ScaledTD::fromScaledPos(tRem),
                                tRemNumIn, tRemDenIn};
    }

    if (!(gamma > 0.0)) {
        using TD = ScaledPos::ScaledTD;
        // V42-B1: Use exact 48-limb `nodeAccExact` when available so multi-split 4+-limb
        // accumulators crossing `theta` exactly at tick end are NEVER lost to 3-limb truncation!
        ScaledPos totalAvail = a0 + amt;
        ScaledPos surplusDown = ScaledPos::zero();
        ScaledPos needUp = theta.subUp(a0).value_or(amt);
        ScaledPos needDn = theta.sub(a0).value_or(ScaledPos::zero());
        bool exactSurp = false;
        bool exactNeed = false;
        if (a0ExactPtr != nullptr) {
            ScaledPos::ShewchukPosAcc availAcc = *a0ExactPtr;
            availAcc.add(amt);
            ScaledPos::ShewchukPosAcc surpAcc = availAcc;
            surpAcc.sub(theta);
            if (!surpAcc.isNonNegativeCertified()) return std::nullopt;
            totalAvail = availAcc.finishDown();
            if (surpAcc.isExactZero()) {
                surplusDown = ScaledPos::zero();
                exactSurp = true;
            } else {
                surplusDown = surpAcc.finishDown();
                ScaledPos::ShewchukPosAcc surpChk = surpAcc;
                surpChk.sub(surplusDown);
                exactSurp = surpChk.isExactZero();
            }
            ScaledPos::ShewchukPosAcc needAcc{};
            needAcc.add(theta);
            needAcc.subAcc(*a0ExactPtr);
            needDn = needAcc.finishDown();
            needUp = needAcc.finishUp();
            if (ScaledPos::cmpExact(needUp, amt) > 0) needUp = amt;
            if (ScaledPos::cmpExact(needDn, amt) > 0) needDn = amt;
            ScaledPos::ShewchukPosAcc needChk = needAcc;
            needChk.sub(needDn);
            exactNeed = (ScaledPos::cmpExact(needDn, needUp) == 0) && needChk.isExactZero();
        } else {
            if (ScaledPos::cmpExact(totalAvail, theta) < 0) return std::nullopt;
            surplusDown = totalAvail.sub(theta).value_or(ScaledPos::zero());
            const bool exactAvail = (ScaledPos::cmpExactSumVs(a0, amt, totalAvail) == 0);
            exactSurp = exactAvail &&
                (surplusDown.isZero() ? (ScaledPos::cmpExact(totalAvail, theta) == 0)
                                      : (ScaledPos::cmpExactSumVs(surplusDown, theta, totalAvail) == 0));
            exactNeed = (ScaledPos::cmpExact(needDn, needUp) == 0) &&
                        (ScaledPos::cmpExactSumVs(a0, needDn, theta) == 0);
        }
        const ScaledPos tailRem = tRem.sub(winDt).value_or(ScaledPos::zero());
        const ScaledPos tau0    = ScaledPos::minVal(needUp.mulUp(winDt).divUp(amt), winDt);

        // V39-R1 + V41-R1 + V42-B1: Preserve exact zero-heap deferred rational `remAfter` across
        // arbitrarily many consecutive pulses using immutable stream rate `(R_num, R_den)` so
        // denominators NEVER grow across multi-pulse crossings!
        const ScaledPos wDen = (!winDtDenIn.isOneExact() && !winDtNumIn.isZero()) ? winDtDenIn : ScaledPos::one();
        const ScaledPos wNum = (!winDtDenIn.isOneExact() && !winDtNumIn.isZero()) ? winDtNumIn : winDt;
        const ScaledPos rDen = (!tRemDenIn.isOneExact() && !tRemNumIn.isZero()) ? tRemDenIn : ScaledPos::one();
        const ScaledPos rNum = (!tRemDenIn.isOneExact() && !tRemNumIn.isZero()) ? tRemNumIn : tRem;

        ScaledPos effRateNum = ScaledPos::zero();
        ScaledPos effRateDen = ScaledPos::one();
        bool haveRatePair = false;
        auto tryReduceExactRate = [](const ScaledPos& rn, const ScaledPos& rd, ScaledPos& outRate) noexcept -> bool {
            if (rn.isZero() || rd.isZero()) return false;
            if (rd.isOneExact()) { outRate = rn; return true; }
            ScaledPos::ShewchukPosAcc rateAcc{};
            rateAcc.add(rn);
            const ScaledPos rateExact = rateAcc.finishDivDown(rd);
            if (!rateExact.isFinitePos()) return false;
            ScaledPos::ShewchukPosAcc rateChk = rateAcc;
            rateChk.subExactProd(rateExact, rd);
            if (!rateChk.isExactZero()) return false;
            outRate = rateExact;
            return true;
        };
        if (!rateNumIn.isZero() && !rateDenIn.isZero()) {
            ScaledPos red = ScaledPos::zero();
            if (tryReduceExactRate(rateNumIn, rateDenIn, red)) {
                effRateNum = red;
                effRateDen = ScaledPos::one();
            } else {
                effRateNum = rateNumIn;
                effRateDen = rateDenIn;
            }
            haveRatePair = true;
        } else if (!wNum.isZero()) {
            ScaledPos::ShewchukPosAcc rateAcc{};
            rateAcc.addExactProd(amt, wDen);
            const ScaledPos rateExact = rateAcc.finishDivDown(wNum);
            bool isExactR = false;
            if (rateExact.isFinitePos()) {
                ScaledPos::ShewchukPosAcc rateChk = rateAcc;
                rateChk.subExactProd(rateExact, wNum);
                isExactR = rateChk.isExactZero();
            }
            if (isExactR) {
                effRateNum = rateExact;
                effRateDen = ScaledPos::one();
                haveRatePair = true;
            } else {
                const ScaledPos rnDn = amt.mulDown(wDen);
                const ScaledPos rnUp = amt.mulUp(wDen);
                if (ScaledPos::cmpExact(rnDn, rnUp) == 0 && !rnDn.isZero()) {
                    effRateNum = rnDn;
                    effRateDen = wNum;
                    haveRatePair = true;
                }
            }
        }

        ScaledPos remAfterNum = ScaledPos::zero();
        ScaledPos remAfterDen = ScaledPos::one();
        ScaledPos remAfter    = ScaledPos::zero();
        bool haveExactRemRatio = false;
        auto tryCommitExactRem = [&](const ScaledPos& candNum, const ScaledPos& candDen) noexcept -> bool {
            if (candDen.isZero()) return false;
            if (candNum.isZero()) {
                remAfter = ScaledPos::zero();
                remAfterNum = ScaledPos::zero();
                remAfterDen = ScaledPos::one();
                haveExactRemRatio = true;
                return true;
            }
            const ScaledPos qDn = candNum.divDown(candDen);
            if (ScaledPos::cmpExact(qDn, tRem) <= 0 &&
                ScaledPos::exactProdDiffSign(candNum, rDen, rNum, candDen) <= 0) {
                remAfter = qDn;
                ScaledPos::ShewchukPosAcc chk{};
                chk.add(candNum);
                chk.subExactProd(qDn, candDen);
                if (!chk.isExactZero()) {
                    remAfterNum = candNum;
                    remAfterDen = candDen;
                }
                haveExactRemRatio = true;
                return true;
            }
            return false;
        };

        if (exactSurp && tailRem.isZero()) {
            if (surplusDown.isZero()) {
                remAfter = ScaledPos::zero();
                haveExactRemRatio = true;
            } else if (haveRatePair) {
                if (effRateDen.isOneExact()) {
                    (void)tryCommitExactRem(surplusDown, effRateNum);
                } else {
                    const ScaledPos numDn = surplusDown.mulDown(effRateDen);
                    const ScaledPos numUp = surplusDown.mulUp(effRateDen);
                    if (ScaledPos::cmpExact(numDn, numUp) == 0) {
                        (void)tryCommitExactRem(numDn, effRateNum);
                    }
                }
            }
        } else if (exactSurp && !tailRem.isZero()) {
            if (exactNeed && haveRatePair) {
                const ScaledPos needTermDn = effRateDen.isOneExact() ? needDn : needDn.mulDown(effRateDen);
                const ScaledPos needTermUp = effRateDen.isOneExact() ? needDn : needDn.mulUp(effRateDen);
                if (ScaledPos::cmpExact(needTermDn, needTermUp) == 0) {
                    if (rDen.isOneExact()) {
                        const ScaledPos pDn = rNum.mulDown(effRateNum);
                        const ScaledPos pUp = rNum.mulUp(effRateNum);
                        if (ScaledPos::cmpExact(pDn, pUp) == 0 && ScaledPos::cmpExact(pDn, needTermDn) >= 0) {
                            const ScaledPos diffDn = pDn.sub(needTermDn).value_or(ScaledPos::zero());
                            const ScaledPos diffUp = pDn.subUp(needTermDn).value_or(ScaledPos::zero());
                            if (ScaledPos::cmpExact(diffDn, diffUp) == 0) {
                                (void)tryCommitExactRem(diffDn, effRateNum);
                            }
                        }
                    } else if (ScaledPos::cmpExact(rDen, effRateNum) == 0 &&
                               ScaledPos::cmpExact(rNum, needTermDn) >= 0) {
                        const ScaledPos diffDn = rNum.sub(needTermDn).value_or(ScaledPos::zero());
                        const ScaledPos diffUp = rNum.subUp(needTermDn).value_or(ScaledPos::zero());
                        if (ScaledPos::cmpExact(diffDn, diffUp) == 0) {
                            (void)tryCommitExactRem(diffDn, effRateNum);
                        }
                    }
                }
            }
        }
        if (!haveExactRemRatio) {
            ScaledPos::ShewchukPosAcc prod{};
            prod.addExactProd(surplusDown, winDt);
            const ScaledPos remWin = prod.finishDivDown(amt);
            remAfter = ScaledPos::minVal(tailRem + remWin, tRem);
        }
        // V37-R1 + V41-R2: Couple remaining active span directly to the token's immutable end time
        // `origTail = tRem - effSpan` instead of adding/subtracting `winDt` (which dropped 1 bit at 2^-161
        // when `effSpan == tRem` and `winDt < effSpan`, creating a phantom positive `tailRem` on exact
        // tick-end pulses!). When `origTail == 0`, `remSpanAfter == remAfter` bit-for-bit!
        const ScaledPos origTail = tRem.sub(effSpan).value_or(ScaledPos::zero());
        const ScaledPos remSpanAfter = origTail.isZero()
            ? remAfter
            : ScaledPos::minVal(remAfter.sub(origTail).value_or(ScaledPos::zero()), effSpan);
        // V35-R4: Unpadded 159-bit ordering root & remaining time (separate from conservative commit timestamps).
        const TD a0TD      = TD::fromScaledPos(a0);
        const TD thetaTD   = TD::fromScaledPos(theta);
        const TD amtTD     = TD::fromScaledPos(amt);
        const TD winTD     = TD::fromScaledPos(winDt);
        const TD tRemTD    = TD::fromScaledPos(tRem);
        const TD needTD    = TD::sub(thetaTD, a0TD);
        const TD rawTauTD  = TD::div(TD::mul(needTD, winTD), amtTD);
        const TD ordTauTD  = TD::sub(rawTauTD, winTD).isPos() ? winTD : rawTauTD;
        const TD tailTD    = TD::sub(tRemTD, winTD);
        const TD surpTD    = TD::sub(TD::add(a0TD, amtTD), thetaTD);
        const TD remWinTD  = surpTD.isPos() ? TD::div(TD::mul(surpTD, winTD), amtTD) : TD{};
        const TD ordRemTD  = TD::add(tailTD.isPos() ? tailTD : TD{}, remWinTD);
        const ScaledPos orderTau0 = ScaledPos::minVal(ordTauTD.toScaledPos(), winDt);
        const ScaledPos orderRem  = ScaledPos::minVal(ordRemTD.toScaledPos(), tRem);
        return LifCrossSolution{tau0, remAfter, orderTau0, orderRem, remSpanAfter, ordTauTD, ordRemTD,
                                remAfterNum, remAfterDen};
    }

    using TD = ScaledPos::ScaledTD;
    using WE = ScaledPos::WideExp;

    const ScaledPos gammaS = ScaledPos::fromDouble(gamma);
    const TD thetaTD   = TD::fromScaledPos(theta);
    const TD gammaTD   = TD::fromScaledPos(gammaS);
    const TD a0TD      = TD::fromScaledPos(a0);
    const TD amtTD     = TD::fromScaledPos(amt);
    const TD tRemTD    = TD::fromScaledPos(tRem);
    const TD effSpanTD = TD::fromScaledPos(effSpan);
    const TD gSpanTD   = TD::mul(gammaTD, effSpanTD);
    const TD needTD    = TD::sub(thetaTD, a0TD);
    if (!needTD.isPos()) {
        return LifCrossSolution{ScaledPos::zero(), tRem, ScaledPos::zero(), tRem, effSpan,
                                TD{}, tRemTD};
    }

    const TD cOne      = TD::fromDouble(1.0);
    const TD smallXCap = TD::fromDouble(std::ldexp(1.0, -16));
    const TD leakHiMul = TD::add(cOne, TD::fromDouble(std::ldexp(1.0, -140)));

    // Exact cancellation-free 3-term surplus (base + inAmt - theta) for base < theta.
    auto exactSurplus3 = [&](const TD& baseTD, const TD& inTD, bool inDominates) noexcept -> TD {
        return inDominates ? TD::add(TD::sub(inTD, thetaTD), baseTD)
                           : TD::add(TD::sub(baseTD, thetaTD), inTD);
    };

    auto buildSolution = [&](const TD& tauExactTD, const ScaledPos& minBound,
                             const ScaledPos& limitTau, uint64_t cancelBits) noexcept -> std::optional<LifCrossSolution> {
        if (!tauExactTD.isPos()) return std::nullopt;
        const TD limitTD = TD::fromScaledPos(limitTau);
        const TD minTD   = TD::fromScaledPos(minBound);
        TD clampedTD = TD::sub(tauExactTD, limitTD).isPos() ? limitTD : tauExactTD;
        if (!minBound.isZero() && TD::sub(minTD, clampedTD).isPos()) clampedTD = minTD;

        const TD tailRemTD = TD::sub(tRemTD, limitTD);
        const TD remWinOrderTD = TD::sub(limitTD, clampedTD);
        const TD orderRemTD = TD::add(tailRemTD.isPos() ? tailRemTD : TD{},
                                      remWinOrderTD.isPos() ? remWinOrderTD : TD{});

        // V32-R2: Evaluate unpadded ordering endpoints in 159-bit ScaledTD before separate ScaledPos materialization.
        const ScaledPos orderTau0 = ScaledPos::minVal(ScaledPos::maxVal(clampedTD.toScaledPos(), minBound), limitTau);
        const ScaledPos orderRem  = ScaledPos::minVal(orderRemTD.toScaledPos(), tRem);

        // Tiny commit safety pad calibrated to 159-bit root precision (never collapses 10^-30 late residuals!).
        const int padShift = (cancelBits > 100u) ? -115 : -136;
        const TD padTD = TD::mul(clampedTD, TD::fromDouble(std::ldexp(1.0, padShift)));
        const TD tauCommitTD = TD::sub(TD::add(clampedTD, padTD), limitTD).isPos()
            ? limitTD : TD::add(clampedTD, padTD);
        const TD remWinCommitTD = TD::sub(limitTD, tauCommitTD);
        const TD remCommitTD = TD::add(tailRemTD.isPos() ? tailRemTD : TD{},
                                       remWinCommitTD.isPos() ? remWinCommitTD : TD{});
        const TD tailSpanTD = TD::sub(effSpanTD, limitTD);
        const TD remSpanCommitTD = TD::add(tailSpanTD.isPos() ? tailSpanTD : TD{},
                                           remWinCommitTD.isPos() ? remWinCommitTD : TD{});
        const ScaledPos commitTau0    = ScaledPos::minVal(ScaledPos::maxVal(tauCommitTD.toScaledPosUp(), minBound), limitTau);
        const ScaledPos commitRem     = ScaledPos::minVal(remCommitTD.toScaledPosDown(), tRem);
        const ScaledPos tailRemSP     = tRem.sub(limitTau).value_or(ScaledPos::zero());
        const ScaledPos commitWinCpl  = commitRem.sub(tailRemSP).value_or(ScaledPos::zero());
        const ScaledPos commitRemSpan = ScaledPos::minVal(
            effSpan.sub(limitTau).value_or(ScaledPos::zero()) + commitWinCpl,
            ScaledPos::minVal(remSpanCommitTD.toScaledPosDown(), effSpan));
        if (commitTau0.isZero() || commitTau0.isInf) return std::nullopt;
        return LifCrossSolution{commitTau0, commitRem, orderTau0, orderRem, commitRemSpan, clampedTD, orderRemTD};
    };

    auto solvePiece1 = [&](const ScaledPos& limitTau) noexcept -> std::optional<LifCrossSolution> {
        if (limitTau.isZero()) return std::nullopt;
        const TD numTopTD = TD::sub(amtTD, TD::mul(thetaTD, gSpanTD));
        if (!numTopTD.isPos()) return std::nullopt;
        const uint64_t cancelBits = WE::diffSat(amtTD.exp2, numTopTD.exp2);
        if (cancelBits >= 140u) return std::nullopt;
        const TD numBotTD = TD::sub(amtTD, TD::mul(a0TD, gSpanTD));
        if (!numBotTD.isPos()) return std::nullopt;

        // V3-B3 + V31-R3: Exact reachability certification at right endpoint `limitTau` BEFORE accepting any root.
        const TD limitTauTD = TD::fromScaledPos(limitTau);
        const TD xTD = TD::mul(gammaTD, limitTauTD);
        if (!TD::sub(smallXCap, xTD).isNeg()) {
            const bool fullExact = (ScaledPos::cmpExact(limitTau, effSpan) == 0);
            const TD winAmtTD = fullExact ? amtTD : TD::div(TD::mul(amtTD, limitTauTD), effSpanTD);
            const bool inDom = !TD::sub(winAmtTD, a0TD).isNeg();
            const TD deltaTD = exactSurplus3(a0TD, winAmtTD, inDom);
            if (!deltaTD.isPos()) return std::nullopt;
            const TD lossTD = TD::add(TD::mul(a0TD, tdDecayFracUp(xTD)), TD::mul(winAmtTD, tdInLeakFracUp(xTD)));
            TD reqTD = TD::mul(lossTD, leakHiMul);
            if (!fullExact) {
                reqTD = TD::add(reqTD, TD::mul(thetaTD, TD::fromDouble(std::ldexp(1.0, -145))));
            }
            if (!TD::sub(deltaTD, reqTD).isPos()) return std::nullopt;
        } else {
            const TD rhsTD = TD::mul(numBotTD, TD::expNegTD(xTD));
            const TD endMarginTD = TD::sub(numTopTD, rhsTD);
            if (!endMarginTD.isPos()) return std::nullopt;
            if (WE::diffSat(numTopTD.exp2, endMarginTD.exp2) >= 130u) return std::nullopt;
        }

        const TD uTD = TD::div(TD::mul(needTD, gSpanTD), numBotTD);
        const TD vTD = TD::div(numTopTD, numBotTD);
        const TD negLogTD = tdNegLnExact(uTD, vTD);
        const TD tauExactTD = TD::div(negLogTD, gammaTD);
        return buildSolution(tauExactTD, ScaledPos::zero(), limitTau, cancelBits);
    };

    const bool singlePiece = a0.isZero() || ScaledPos::cmpExact(availDecay, winDt) >= 0;
    if (singlePiece) {
        return solvePiece1(winDt);
    }

    if (const auto sol1 = solvePiece1(availDecay)) {
        return sol1;
    }

    // Piece 2 on [availDecay, winDt]: a(tau) = a0 * exp(-gamma*availDecay) + S * (1 - exp(-gamma*tau)).
    const TD gAvailTD  = TD::mul(gammaTD, TD::fromScaledPos(availDecay));
    const TD aFrozenTD = TD::mul(a0TD, TD::expNegTD(gAvailTD));
    const TD sTD       = TD::div(amtTD, gSpanTD);
    const TD sEffTD    = TD::add(aFrozenTD, sTD);
    const TD gap2TD    = TD::sub(sEffTD, thetaTD);
    if (!gap2TD.isPos()) return std::nullopt;
    const uint64_t cancel2 = WE::diffSat(sEffTD.exp2, gap2TD.exp2);
    if (cancel2 >= 140u) return std::nullopt;
    const TD need2TD = TD::sub(thetaTD, aFrozenTD);
    if (!need2TD.isPos()) {
        const ScaledPos rAv = tRem.sub(availDecay).value_or(ScaledPos::zero());
        const ScaledPos sAv = effSpan.sub(availDecay).value_or(ScaledPos::zero());
        return LifCrossSolution{availDecay, rAv, availDecay, rAv, sAv};
    }

    // V3-B3 + V31-R3: Exact Piece 2 endpoint reachability certification at `winDt`.
    // In small-x regime, compute decay loss directly from a0TD & gAvailTD (zero 1 - exp(-gAvail) underflow!).
    const TD winDtTD = TD::fromScaledPos(winDt);
    const TD x2TD = TD::mul(gammaTD, winDtTD);
    if (!TD::sub(smallXCap, x2TD).isNeg()) {
        const bool fullExact2 = (ScaledPos::cmpExact(winDt, effSpan) == 0);
        const TD winAmt2TD = fullExact2 ? amtTD : TD::div(TD::mul(amtTD, winDtTD), effSpanTD);
        const bool inDom2 = !TD::sub(winAmt2TD, a0TD).isNeg();
        const TD delta2TD = exactSurplus3(a0TD, winAmt2TD, inDom2);
        if (!delta2TD.isPos()) return std::nullopt;
        const TD loss2TD = TD::add(TD::mul(a0TD, tdDecayFracUp(gAvailTD)), TD::mul(winAmt2TD, tdInLeakFracUp(x2TD)));
        TD req2TD = TD::mul(loss2TD, leakHiMul);
        if (!fullExact2) {
            req2TD = TD::add(req2TD, TD::mul(thetaTD, TD::fromDouble(std::ldexp(1.0, -145))));
        }
        if (!TD::sub(delta2TD, req2TD).isPos()) return std::nullopt;
    } else {
        const TD endMargin2TD = TD::sub(gap2TD, TD::mul(sTD, TD::expNegTD(x2TD)));
        if (!endMargin2TD.isPos()) return std::nullopt;
        if (WE::diffSat(gap2TD.exp2, endMargin2TD.exp2) >= 130u) return std::nullopt;
    }

    const TD u2TD = TD::div(need2TD, sTD);
    const TD v2TD = TD::div(gap2TD, sTD);
    const TD negLog2TD = tdNegLnExact(u2TD, v2TD);
    const TD tau2ExactTD = TD::div(negLog2TD, gammaTD);
    return buildSolution(tau2ExactTD, availDecay, winDt, cancel2);
}

struct WeightedLocus {
    AlignedLocusBuf locus;
    ScaledPos weight = ScaledPos::zero();

    WeightedLocus(AllocState, const AlignedLocusBuf& src, const ScaledPos& w)
        : locus(src), weight(w) {}
    WeightedLocus(AllocState a, OgmrBytesView v, const ScaledPos& w)
        : locus(a), weight(w) {
        locus.assign(v);
    }
};

struct ZeroVisit {
    uint32_t nodeIdx = 0;
    std::optional<AlignedLocusBuf> locus;

    static ZeroVisit node(uint32_t v) noexcept { return {v, std::nullopt}; }
    static ZeroVisit matchVisit(uint32_t v, const AlignedLocusBuf& loc) noexcept { return {v, loc}; }

    bool operator==(uint32_t v) const noexcept { return nodeIdx == v && !locus; }
    bool operator==(const ZeroVisit& other) const noexcept {
        return nodeIdx == other.nodeIdx && locus.has_value() == other.locus.has_value() &&
               (!locus || (locus->size() == other.locus->size() &&
                           std::memcmp(locus->data(), other.locus->data(), locus->size()) == 0));
    }
};

using ZeroVisits    = CoreVec<ZeroVisit>;
using ZeroVisitPool = CoreVec<ZeroVisits>;
using EdgeShares    = CoreVec<std::pair<uint32_t, ScaledPos>>;

struct RuntimeToken {
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    ScaledPos amount      = ScaledPos::zero();
    ScaledPos amountDenom = ScaledPos::one(); // N5: zero-heap deferred denominator for normalized MATCH shares
    ScaledPos refScale    = ScaledPos::zero();
    AlignedLocusBuf locus;
    CoreVec<WeightedLocus> lociWeights;
    bool isContinuous = false;
    bool cleanCredit  = true;
    uint32_t streamKeyIdx = 0;
    ScaledPos remDt  = ScaledPos::zero();
    ScaledPos spanDt = ScaledPos::zero();
    ScaledPos remDtNum  = ScaledPos::zero(); // V39-R1: optional exact rational remaining time (num / den)
    ScaledPos remDtDen  = ScaledPos::one();
    ScaledPos spanDtNum = ScaledPos::zero(); // V39-R1: optional exact rational active span (num / den)
    ScaledPos spanDtDen = ScaledPos::one();
    ScaledPos rateNum   = ScaledPos::zero(); // V42-B1: immutable exact rational flow rate (rateNum / rateDen)
    ScaledPos rateDen   = ScaledPos::one();
    uint32_t zeroHops = 0;
    ZeroVisits zeroRejected;

    ScaledPos effectiveAmount() const noexcept {
        return (ScaledPos::cmpExact(amountDenom, ScaledPos::one()) == 0)
            ? amount : amount.divDown(amountDenom);
    }
    void materializeAmount() noexcept {
        if (ScaledPos::cmpExact(amountDenom, ScaledPos::one()) != 0) {
            amount = amount.divDown(amountDenom);
            amountDenom = ScaledPos::one();
        }
    }
    ScaledPos effSpan() const noexcept { return !spanDt.isZero() ? ScaledPos::minVal(spanDt, remDt) : remDt; }
    ScaledPos terminalDtS(const ScaledPos& availDt) const noexcept {
        return isContinuous ? ScaledPos::minVal(effSpan(), availDt) : availDt;
    }
    bool creditsClean() const noexcept { return cleanCredit && zeroRejected.empty(); }
    bool blockedAt(uint32_t v) const noexcept {
        const auto here = ZeroVisit::matchVisit(v, locus);
        for (const auto& visit : zeroRejected) {
            if (visit == v || visit == here) return true;
        }
        return false;
    }

    explicit RuntimeToken(AllocState a) noexcept
        : locus(a), lociWeights(a), zeroRejected(a) {}
};
static_assert(std::is_nothrow_move_constructible_v<RuntimeToken> &&
              std::is_nothrow_move_assignable_v<RuntimeToken>,
              "RuntimeToken must be nothrow-movable for noexcept commit");

struct IntArrival {
    ScaledPos remDt       = ScaledPos::zero();
    ScaledPos spanDt      = ScaledPos::zero();
    ScaledPos amount      = ScaledPos::zero();
    ScaledPos amountDenom = ScaledPos::one(); // C2: exact deferred MATCH denominator preserved per arrival
    ScaledPos remDtNum    = ScaledPos::zero(); // V39-R1: exact deferred rational arrival time (num / den)
    ScaledPos remDtDen    = ScaledPos::one();
};

struct IntBufState {
    uint32_t edgeId = 0;
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    double bandwidth = std::numeric_limits<double>::infinity();
    ScaledBal q{};
    // A4: Deferred MATCH denominator preserved across finite internal pipe aggregation.
    ScaledPos qNum   = ScaledPos::zero();
    ScaledPos qDenom = ScaledPos::one();
    AlignedLocusBuf locus;
    CoreVec<WeightedLocus> pendingLoci;
    ScaledPos availDt = ScaledPos::zero();
    CoreVec<IntArrival> arrivals;

    explicit IntBufState(AllocState a) noexcept
        : locus(a), pendingLoci(a), arrivals(a) {}

    bool hasPosArrival() const noexcept {
        for (const auto& ar : arrivals) {
            if (!ar.amount.isZero()) return true;
        }
        return false;
    }

    bool isZero() const noexcept { return q.isZero() && qNum.isZero() && !hasPosArrival(); }
    bool isPos() const noexcept { return !isZero(); }

    // V3-B1 + V31-R1 + V41-R3: Exact permutation-invariant unlimited-denominator sum over prior carry
    // `(q, qNum/qDenom)` and `arrivals`. When all parts have unit denominator, accumulates directly on top
    // of the persistent 48-limb `q.acc` expansion without intermediate 3-limb truncation!
    ScaledPos effectiveQ(std::pair<ScaledPos, ScaledPos>* pairScratch = nullptr,
                         size_t pairScratchCap = 0u) const noexcept {
        bool allUnit = qNum.isZero();
        if (allUnit) {
            for (const auto& ar : arrivals) {
                if (!ar.amount.isZero() && !ar.amountDenom.isOneExact()) {
                    allUnit = false;
                    break;
                }
            }
        }
        if (allUnit) {
            ScaledPos::ShewchukPosAcc tot = q.acc;
            for (const auto& ar : arrivals) {
                if (!ar.amount.isZero()) tot.add(ar.amount);
            }
            return tot.finishDown();
        }
        return sumDeferredGroups(arrivals.size() + 2u, [&](size_t i) noexcept -> std::pair<ScaledPos, ScaledPos> {
            if (i == 0u) return {q.value(), ScaledPos::one()};
            if (i == 1u) return {qNum, qDenom};
            const auto& ar = arrivals[i - 2u];
            return {ar.amount, ar.amountDenom};
        }, pairScratch, pairScratchCap);
    }

    // Order-independent exact accumulation of `effectiveQ` directly into a 48-limb `ShewchukPosAcc`
    // without intermediate 159-bit truncation when all pending parts have unit denominator.
    void addEffectiveQToAcc(ScaledPos::ShewchukPosAcc& dst,
                            std::pair<ScaledPos, ScaledPos>* pairScratch = nullptr,
                            size_t pairScratchCap = 0u) const noexcept {
        bool allUnit = qNum.isZero();
        if (allUnit) {
            for (const auto& ar : arrivals) {
                if (!ar.amount.isZero() && !ar.amountDenom.isOneExact()) {
                    allUnit = false;
                    break;
                }
            }
        }
        if (allUnit) {
            dst.addAcc(q.acc);
            for (const auto& ar : arrivals) {
                if (!ar.amount.isZero()) dst.add(ar.amount);
            }
            return;
        }
        dst.add(effectiveQ(pairScratch, pairScratchCap));
    }

    // Returns unrounded numerator accumulator `outAcc` + common non-1 denominator `outDenom` iff all
    // non-zero deferred parts share ONE common non-1 denominator `d` (V31-R1 + V35-R3).
    bool extractSingleDeferredAcc(ScaledPos::ShewchukPosAcc& outAcc, ScaledPos& outDenom,
                                  ScaledPos* valScratch = nullptr, size_t valScratchCap = 0u) const noexcept {
        bool hasNonOne = false;
        ScaledPos den = ScaledPos::one();
        auto checkPart = [&](const ScaledPos& a, const ScaledPos& d) noexcept -> bool {
            if (a.isZero() || d.isOneExact()) return true;
            if (!hasNonOne) { den = d; hasNonOne = true; return true; }
            return ScaledPos::cmpExact(den, d) == 0;
        };
        if (!checkPart(qNum, qDenom)) return false;
        for (const auto& ar : arrivals) {
            if (!checkPart(ar.amount, ar.amountDenom)) return false;
        }
        if (!hasNonOne) return false;
        const ScaledPos base = ScaledPos::sumExactOrdered(arrivals.size() + 2u, [&](size_t i) noexcept -> ScaledPos {
            if (i == 0u) return q.value();
            if (i == 1u) return (!qNum.isZero() && qDenom.isOneExact()) ? qNum : ScaledPos::zero();
            const auto& ar = arrivals[i - 2u];
            return (!ar.amount.isZero() && ar.amountDenom.isOneExact()) ? ar.amount : ScaledPos::zero();
        }, valScratch, valScratchCap);
        outAcc = ScaledPos::sumExactOrderedAcc(arrivals.size() + 1u, [&](size_t i) noexcept -> ScaledPos {
            if (i == 0u) return (!qNum.isZero() && !qDenom.isOneExact()) ? qNum : ScaledPos::zero();
            const auto& ar = arrivals[i - 1u];
            return (!ar.amount.isZero() && !ar.amountDenom.isOneExact()) ? ar.amount : ScaledPos::zero();
        }, valScratch, valScratchCap);
        if (!base.isZero()) {
            outAcc.addExactProd(base, den);
        }
        outDenom = den;
        return !outAcc.finishDown().isZero();
    }

    // Returns (totNum, singleDenom) iff all non-zero deferred parts (qNum + current-tick arrivals) share
    // ONE common non-1 denominator `d` (with exact permutation-invariant numerator reduction, V31-R1).
    bool extractSingleDeferred(ScaledPos& outNum, ScaledPos& outDenom,
                               ScaledPos* valScratch = nullptr, size_t valScratchCap = 0u) const noexcept {
        ScaledPos::ShewchukPosAcc acc{};
        if (!extractSingleDeferredAcc(acc, outDenom, valScratch, valScratchCap)) return false;
        outNum = acc.finishDown();
        return !outNum.isZero();
    }

    void clearQty() noexcept {
        q.clear();
        qNum = ScaledPos::zero();
        qDenom = ScaledPos::one();
        arrivals.clear();
    }

    // Folds all current-tick arrivals into prior-tick carry (`q` or single-denom `qNum/qDenom`)
    // via unlimited common-denominator grouping BEFORE clearing `arrivals` on tick boundary.
    void foldArrivalsToCarry(ScaledPos* valScratch = nullptr, size_t valScratchCap = 0u,
                             std::pair<ScaledPos, ScaledPos>* pairScratch = nullptr,
                             size_t pairScratchCap = 0u) noexcept {
        if (arrivals.empty()) return;
        // V40-R1: When all pending arrivals have unit denominator (and qNum == 0), accumulate each
        // arrival directly into the 48-limb zero-heap `q` (`ShewchukPosAcc`) without intermediate
        // 3-limb truncation so finite-pipe multi-arrival carries conserve exact mass to >1,200 bits.
        bool allUnitDenom = qNum.isZero();
        if (allUnitDenom) {
            for (const auto& ar : arrivals) {
                if (!ar.amount.isZero() && !ar.amountDenom.isOneExact()) {
                    allUnitDenom = false;
                    break;
                }
            }
        }
        if (allUnitDenom) {
            for (const auto& ar : arrivals) {
                if (!ar.amount.isZero()) q.add(ar.amount);
            }
            arrivals.clear();
            return;
        }
        ScaledPos::ShewchukPosAcc singleAcc{};
        ScaledPos singleDen = ScaledPos::one();
        if (q.isZero() && extractSingleDeferredAcc(singleAcc, singleDen, valScratch, valScratchCap)) {
            const ScaledPos exactQ = singleAcc.finishDivDown(singleDen);
            ScaledPos::ShewchukPosAcc chk = singleAcc;
            chk.subExactProd(exactQ, singleDen);
            if (chk.isExactZero()) {
                q.add(exactQ);
                qNum = ScaledPos::zero();
                qDenom = ScaledPos::one();
            } else {
                qNum = singleAcc.finishDown();
                qDenom = singleDen;
            }
            arrivals.clear();
            return;
        }
        const ScaledPos deferred = sumDeferredGroups(arrivals.size() + 1u, [&](size_t i) noexcept -> std::pair<ScaledPos, ScaledPos> {
            if (i == 0u) return {qNum, qDenom};
            const auto& ar = arrivals[i - 1u];
            return {ar.amount, ar.amountDenom};
        }, pairScratch, pairScratchCap);
        q.add(deferred);
        qNum = ScaledPos::zero();
        qDenom = ScaledPos::one();
        arrivals.clear();
    }

    void materializeToQ(ScaledPos* valScratch = nullptr, size_t valScratchCap = 0u,
                        std::pair<ScaledPos, ScaledPos>* pairScratch = nullptr,
                        size_t pairScratchCap = 0u) noexcept {
        foldArrivalsToCarry(valScratch, valScratchCap, pairScratch, pairScratchCap);
        if (qNum.isZero()) return;
        const ScaledPos deferred = qDenom.isOneExact() ? qNum : qNum.divDown(qDenom);
        q.add(deferred);
        qNum = ScaledPos::zero();
        qDenom = ScaledPos::one();
    }
};

struct InChState {
    OgmrChannelId channelId = OGMR_CHANNEL_ID_NONE;
    uint32_t streamKeyIdx = 0;
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    double topoB = std::numeric_limits<double>::infinity();
    double bandwidth = std::numeric_limits<double>::infinity();
    AlignedLocusBuf inLocus;
    AlignedLocusBuf outLocus;
    bool hasCustomOutLocus = false;
    bool closed = false;

    explicit InChState(AllocState a) noexcept : inLocus(a), outLocus(a) {}

    const AlignedLocusBuf& effOutLocus() const noexcept {
        return hasCustomOutLocus ? outLocus : inLocus;
    }
};

struct OutChState {
    OgmrChannelId channelId = OGMR_CHANNEL_ID_NONE;
    uint32_t nodeIdx = 0;
    uint32_t measureIdx = 0;
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_NONE;
    OgmrFlowKind flowKind = OGMR_FLOW_KIND_CONTINUOUS;
    double bandwidth = std::numeric_limits<double>::infinity();
    ScaledBal q{};
    ScaledPos refScale = ScaledPos::zero();
    AlignedLocusBuf inLocus;
    AlignedLocusBuf outLocus;
    bool hasCustomOutLocus = false;
    bool hasStreamKey = false;
    uint32_t streamKeyIdx = 0;
    uint32_t flowStreamKeyIdx = 0;
    bool fedThisTick = false;
    bool steppedThisTick = false;
    bool closed = false;
    ScaledPos::ShewchukPosAcc dischargedThisTick{};
    bool hasDischargedThisTick = false;
    ScaledPos availDt = ScaledPos::zero();
    ScaledPos activeSpan = ScaledPos::zero();
    uint32_t zeroHops = 0;
    ZeroVisits zeroRejected;

    explicit OutChState(AllocState a) noexcept
        : inLocus(a), outLocus(a), zeroRejected(a) {}

    const AlignedLocusBuf& effOutLocus() const noexcept {
        return hasCustomOutLocus ? outLocus : inLocus;
    }
};
static_assert(std::is_nothrow_move_constructible_v<OutChState> &&
              std::is_nothrow_move_assignable_v<OutChState>,
              "OutChState must be nothrow-movable for noexcept compaction");

// Downward-safe remaining finite per-tick OUT discharge capacity: floor(B_eff * dtS - dischargedThisTick).
inline ScaledPos remainingFiniteOutCap(const OutChState& c, const ScaledPos& dtS) noexcept {
    if (isInfPositive(c.bandwidth)) return ScaledPos::inf();
    if (!(c.bandwidth > 0.0) || dtS.isZero()) return ScaledPos::zero();
    ScaledPos::ShewchukPosAcc remAcc{};
    remAcc.addExactProd(ScaledPos::fromDouble(c.bandwidth), dtS);
    if (c.hasDischargedThisTick) {
        remAcc.subAcc(c.dischargedThisTick);
    }
    return remAcc.finishDown();
}

// Single authoritative Stage 2 readiness predicate for OUT(concept) channels (1:1 mirror of Step.lean).
inline bool outChReadyForStage2(const OutChState& c) noexcept {
    if (c.closed || c.steppedThisTick || c.q.isZero()) return false;
    if (isInfPositive(c.bandwidth)) return true;
    if (!c.hasDischargedThisTick) return true;
    const double dtD = c.availDt.toDoubleDown();
    const ScaledPos effDt = (dtD > 0.0) ? ScaledPos::fromDouble(dtD) : c.availDt;
    return !remainingFiniteOutCap(c, effDt).isZero();
}

struct UnhandledChState {
    OgmrChannelId channelId = OGMR_CHANNEL_ID_NONE;
    uint32_t stateIndex = 0;
    uint32_t keyIdx = 0;
    uint32_t measureIdx = 0;
    AlignedLocusBuf locus;
    bool fedThisTick = false;
    bool steppedThisTick = false;
    bool closed = false;
    bool pendingCarryOnly = false; // N4: carry normal-range <1 ULP residual to next fed tick without phantom idle callbacks
    uint32_t tickCallbacksEmitted = 0u;
    uint32_t tickResidualPartsEmitted = 0u; // A7: shared <= 4 residual-part budget across flush + close
    ScaledPos::ShewchukPosAcc pendingAcc{}; // V33-R3: >1,200-bit telescoping conservation accumulator (zero heap)
    ScaledPos pendingAmt = ScaledPos::zero();
    ScaledPos::ShewchukPosAcc pendingLogicalAcc{}; // Genuine same-tick locus contribution weight (excludes payout carry)
    ScaledPos pendingLogicalAmt = ScaledPos::zero();
    ScaledPos pendingDt  = ScaledPos::zero();

    explicit UnhandledChState(AllocState a) noexcept : locus(a) {}
};
static_assert(std::is_nothrow_move_constructible_v<UnhandledChState> &&
              std::is_nothrow_move_assignable_v<UnhandledChState>,
              "UnhandledChState must be nothrow-movable for noexcept compaction");

// Linear probing over stable vector indices. Rehashes only during preparation.
class RunIndex {
    CoreVec<uint32_t> slots_;
public:
    explicit RunIndex(AllocState a) noexcept : slots_(a) {}

    void clear() noexcept {
        for (uint32_t& slot : slots_) slot = UINT32_MAX;
    }

    template<class Hash>
    void reserve(size_t count, Hash hash) {
        if (count > UINT32_MAX) throw std::bad_alloc();
        if (count <= slots_.size() / 2) return;
        size_t size = 8;
        while (size / 2 < count) size = checkedMulSize(size, 2);
        RunIndex next(slots_.allocState());
        next.slots_.resize(size, UINT32_MAX);
        for (uint32_t i : slots_) if (i != UINT32_MAX) next.insert(hash(i), i);
        slots_.swap(next.slots_);
    }

    template<class Equal>
    uint32_t find(size_t hash, Equal equal) const noexcept {
        if (slots_.empty()) return UINT32_MAX;
        const size_t mask = slots_.size() - 1;
        size_t k = hash & mask;
        while (slots_[k] != UINT32_MAX && !equal(slots_[k])) k = (k + 1) & mask;
        return slots_[k];
    }

    void insert(size_t hash, uint32_t index) noexcept {
        assert(!slots_.empty());
        const size_t mask = slots_.size() - 1;
        size_t k = hash & mask;
        while (slots_[k] != UINT32_MAX) k = (k + 1) & mask;
        slots_[k] = index;
    }

    template<class Hash>
    void erase(uint32_t index, Hash hash) noexcept {
        if (slots_.empty()) return;
        const size_t mask = slots_.size() - 1;
        size_t k = hash(index) & mask;
        while (slots_[k] != index) {
            if (slots_[k] == UINT32_MAX) return;
            k = (k + 1) & mask;
        }
        slots_[k] = UINT32_MAX;
        for (k = (k + 1) & mask; slots_[k] != UINT32_MAX; k = (k + 1) & mask) {
            const auto i = std::exchange(slots_[k], UINT32_MAX);
            insert(hash(i), i);
        }
    }
};

} // namespace ogmr::detail

struct OgmrExecutionImpl {
    ogmr::detail::AllocState alloc;
    ogmr::detail::IntrusivePtr<OgmrGraphImpl> graph;
    ogmr::detail::IntrusivePtr<OgmrAdapterImpl> adapter;
    OgmrStepMode stepMode = OGMR_STEP_MODE_FIXED;
    uint64_t sourceTag = 0;
    uint32_t maxActivationsPerStep = ogmr::detail::kDefaultMaxActivationsPerStep;
    double quantumEpsilon = ogmr::detail::kDefaultQuantumEpsilon;

    enum class TickPhase : uint8_t {
        Init = 0,
        FixedDecay = 1,
        MainCascade = 2,
        Stage2Wave = 3,
        FinalCascade = 4,
        ExactTailDecay = 5,
        FlushAndClose = 6
    };

    OgmrExecutionState status = OGMR_EXECUTION_STATE_ACTIVE;
    void* activeUserdata = nullptr;
    size_t nextAutoInIdx = 0;
    bool lastStepOom = false;
    bool inputsStepped = false;
    bool maxActDiagEmitted = false;
    bool tickHitLimit = false;
    bool sawNearThresholdUlp = false;
    bool sawPadeThreshold = false;
    TickPhase tickPhase = TickPhase::Init;
    uint32_t fixedDecayCursor = 0u;
    uint32_t activeTickFuel = 0u;
    double activeTickDt = 0.0;
    uint32_t activeCallbackDepth = 0;
    uint32_t activeOpenOriginNodeIdx = UINT32_MAX; // internal provenance for test diagnostics (never in ABI)
    OgmrChannelId nextChannelId = 1ull;

    ogmr::detail::AlignedLocusBuf initLocus;

    // Intern tables for StreamKey & UnhandledKey (index 0 = invalid sentinel; valid indices start at 1)
    ogmr::detail::CoreVec<ogmr::detail::StreamKey> streamKeys;
    ogmr::detail::CoreVec<ogmr::detail::UnhandledKey> unhandledKeys;
    ogmr::detail::RunIndex streamKeyIndex;
    ogmr::detail::RunIndex unhandledKeyIndex;
    ogmr::detail::RunIndex openUnhandledIndex;
    ogmr::detail::CoreVec<uint32_t> compactSkRemap;
    ogmr::detail::CoreVec<uint32_t> compactUkRemap;

    // Core zero-heap ScaledPos runtime state (explicit Runtime Binary64 TCB; zero bignums)
    ogmr::detail::CoreVec<ogmr::detail::ScaledPos> nodeAcc;
    ogmr::detail::CoreVec<ogmr::detail::ScaledPos::ShewchukPosAcc> nodeAccExact; // V40-R1: 1,400-bit zero-heap exact zero-leak accumulator
    ogmr::detail::CoreVec<ogmr::detail::ScaledPos> nodeCleanAcc;
    ogmr::detail::ZeroVisitPool nodeZeroRejected;
    ogmr::detail::CoreVec<bool> nodeHasLocus;
    ogmr::detail::CoreVec<ogmr::detail::AlignedLocusBuf> nodeLocus;
    ogmr::detail::CoreVec<ogmr::detail::ScaledPos> nodeDecayedDt;
    ogmr::detail::CoreVec<std::optional<ogmr::detail::ScaledPos>> nodeFireRemDt;

    ogmr::detail::CoreVec<ogmr::detail::IntBufState> intBufs;
    ogmr::detail::CoreVec<ogmr::detail::InChState> inChannels;
    ogmr::detail::CoreVec<ogmr::detail::OutChState> outChannels;
    ogmr::detail::CoreVec<ogmr::detail::UnhandledChState> unhandledChs;
    ogmr::detail::CoreVec<ogmr::detail::RuntimeToken> pendingTokens;
    ogmr::detail::CoreVec<ogmr::detail::MeasureLedger> ledger;
    ogmr::detail::CoreVec<ogmr::detail::ScaledPos::ShewchukPosAcc> cancelDrainScratch;
    ogmr::detail::CoreVec<uint32_t> tickSteppedEdges;
    // Pre-sized O(n log n) ordered-summation scratch buffers (zero heap allocation during commit).
    mutable ogmr::detail::CoreVec<ogmr::detail::ScaledPos> scratchScaledPos;
    mutable ogmr::detail::CoreVec<std::pair<ogmr::detail::ScaledPos, ogmr::detail::ScaledPos>> scratchPairs;

    OgmrExecutionImpl(ogmr::detail::AllocState a,
                      ogmr::detail::IntrusivePtr<OgmrGraphImpl> g,
                      ogmr::detail::IntrusivePtr<OgmrAdapterImpl> adp,
                      const OgmrExecutionDesc* desc,
                      OgmrStepMode validatedStepMode);

    OgmrStatus step(double dTau, void* userdata);
    OgmrStatus cancel(void* userdata);

    void checkChannelIdRoom(size_t count) const;
    OgmrChannelId allocateChannelId() noexcept;
    void reserveChannelSlots(size_t spills, size_t other = 0);

    uint32_t internStreamKey(ogmr::detail::StreamKey sk);
    uint32_t internUnhandledKey(ogmr::detail::UnhandledKey uk);
    void reserveUnhandledChannels(size_t count);
    ogmr::detail::UnhandledChState* findOpenUnhandled(uint32_t measure, uint32_t key) noexcept;
    ogmr::detail::UnhandledChState* findOpenNodeLeak(uint32_t measure, uint32_t nodeIdx) noexcept;
    void removeOpenUnhandled(const ogmr::detail::UnhandledChState& u) noexcept;

    struct StepMatchPrealloc;

    // Internal ledger verification helpers (order-independent 1,400-bit ShewchukPosAcc conservation check)
    const ogmr::detail::ScaledPos::ShewchukPosAcc& cancelledLedgerExact(uint32_t m) const noexcept {
        return ledger[m].cancelledExact;
    }

    ogmr::detail::ScaledPos::ShewchukPosAcc physicalHeldExact(uint32_t m) const noexcept {
        ogmr::detail::ScaledPos::ShewchukPosAcc acc{};
        for (uint32_t v = 0; v < graph->nCV; ++v) {
            if (graph->nodes[v].measureIdx == m) {
                if (!(graph->nodes[v].leak > 0.0) && nodeAccExact[v].hasAnyState()) {
                    acc.addAcc(nodeAccExact[v]);
                } else if (!nodeAcc[v].isZero()) {
                    acc.add(nodeAcc[v]);
                }
            }
        }
        for (const auto& b : intBufs) {
            if (b.measureIdx == m && b.isPos()) {
                b.addEffectiveQToAcc(acc, scratchPairs.data(), scratchPairs.size());
            }
        }
        for (const auto& c : outChannels) {
            if (c.measureIdx == m && c.q.isPos()) {
                acc.addAcc(c.q.acc);
            }
        }
        for (const auto& t : pendingTokens) {
            if (t.measureIdx == m) {
                const auto amt = t.effectiveAmount();
                if (!amt.isZero()) acc.add(amt);
            }
        }
        return acc;
    }

    ogmr::detail::ScaledPos physicalHeldScaled(uint32_t m) const noexcept {
        auto acc = physicalHeldExact(m);
        return acc.finishDown();
    }

    double physicalHeld(uint32_t m) const noexcept {
        return physicalHeldScaled(m).toDoubleNearest();
    }

    bool isLedgerBalanced(double relTol = 1e-9) const noexcept {
        if (!std::isfinite(relTol) || relTol < 0.0) return false;
        const uint32_t nM = static_cast<uint32_t>(ledger.size());
        for (uint32_t m = 0; m < nM; ++m) {
            const auto& L = ledger[m];
            auto heldAcc = physicalHeldExact(m);
            if (L.inflow.isInf || L.inflowExact.isInf || L.convIn.isInf || L.convOut.isInf ||
                L.absorbed.isInf || L.unhandled.isInf || L.cancelled.isInf ||
                L.cancelledExact.isInf || heldAcc.isInf) {
                return false;
            }
            ogmr::detail::ScaledPos::ShewchukPosAcc lhsAcc{};
            if (L.inflowExact.hasAnyState()) lhsAcc.addAcc(L.inflowExact);
            else if (!L.inflow.isZero()) lhsAcc.add(L.inflow);
            if (!L.convIn.isZero()) lhsAcc.add(L.convIn);

            ogmr::detail::ScaledPos::ShewchukPosAcc rhsAcc{};
            if (!L.convOut.isZero()) rhsAcc.add(L.convOut);
            if (!L.absorbed.isZero()) rhsAcc.add(L.absorbed);
            if (!L.unhandled.isZero()) rhsAcc.add(L.unhandled);
            if (L.cancelledExact.hasAnyState()) rhsAcc.addAcc(L.cancelledExact);
            else if (!L.cancelled.isZero()) rhsAcc.add(L.cancelled);
            if (heldAcc.hasAnyState()) rhsAcc.addAcc(heldAcc);

            if (lhsAcc.isInf || rhsAcc.isInf) return false;
            if (lhsAcc.isExactZero() && rhsAcc.isExactZero()) continue;

            ogmr::detail::ScaledPos::ShewchukPosAcc diffLR = lhsAcc;
            diffLR.subAcc(rhsAcc);
            if (diffLR.isExactZero()) continue;
            if (relTol == 0.0) return false;

            const auto lhs = lhsAcc.finishDown();
            const auto rhs = rhsAcc.finishDown();
            if (lhs.isInf || rhs.isInf) return false;
            if (ogmr::detail::ScaledPos::cmpRel(lhs, rhs, relTol) != 0) return false;
        }
        return true;
    }

private:
    struct CallbackGuard {
        OgmrExecutionImpl& exec;
        const OgmrContextImpl* prevCtx;
        explicit CallbackGuard(OgmrExecutionImpl& e) noexcept
            : exec(e),
              prevCtx(ogmr::detail::swapActiveCallbackContext(e.graph->lexicon->context.get())) {
            ++exec.activeCallbackDepth;
        }
        ~CallbackGuard() noexcept {
            --exec.activeCallbackDepth;
            (void)ogmr::detail::swapActiveCallbackContext(prevCtx);
        }
        CallbackGuard(const CallbackGuard&) = delete;
        CallbackGuard& operator=(const CallbackGuard&) = delete;
    };

    struct UserdataGuard {
        OgmrExecutionImpl& exec;
        void* prev;
        UserdataGuard(OgmrExecutionImpl& e, void* ud) noexcept : exec(e), prev(e.activeUserdata) {
            exec.activeUserdata = ud;
        }
        ~UserdataGuard() noexcept { exec.activeUserdata = prev; }
    };

    struct OpenReplyLocal {
        double bandwidth = std::numeric_limits<double>::infinity();
        bool hasNewOutLocus = false;
        bool shouldClose = false;
        ogmr::detail::AlignedLocusBuf newOutLocus;
        explicit OpenReplyLocal(ogmr::detail::AllocState a) noexcept : newOutLocus(a) {}
    };

    struct InStepReplyLocal {
        double supply = 0.0;
        bool hasNewOutLocus = false;
        bool shouldClose = false;
        ogmr::detail::AlignedLocusBuf newOutLocus;
        explicit InStepReplyLocal(ogmr::detail::AllocState a) noexcept : newOutLocus(a) {}
    };

    struct OutStepReplyLocal {
        double consumed = 0.0;
        bool hasNewOutLocus = false;
        bool shouldClose = false;
        ogmr::detail::AlignedLocusBuf newOutLocus;
        ogmr::detail::CoreVec<MatchReportItem> matches;
        explicit OutStepReplyLocal(ogmr::detail::AllocState a) noexcept
            : newOutLocus(a), matches(a) {}
    };

    // Guarded callback dispatchers
    void emitDiagnostic(OgmrDiagnosticCode code, OgmrChannelId channelId, double reported, double clamped);
    OpenReplyLocal dispatchOpenIn(OgmrChannelId channelId, uint32_t entryIndex, uint32_t entryCount,
                                  uint32_t measureIdx, double topoB,
                                  const ogmr::detail::AlignedLocusBuf& inLocus,
                                  uint32_t originNodeIdx = UINT32_MAX);
    InStepReplyLocal dispatchStepIn(OgmrChannelId channelId, uint32_t measureIdx,
                                    double dTau, double budget,
                                    const ogmr::detail::AlignedLocusBuf& inLocus,
                                    const ogmr::detail::AlignedLocusBuf& outLocus);
    void dispatchCloseIn(OgmrChannelId channelId, uint32_t measureIdx, OgmrCloseReason reason,
                         const ogmr::detail::AlignedLocusBuf& inLocus,
                         const ogmr::detail::AlignedLocusBuf& outLocus);
    OpenReplyLocal dispatchOpenOut(OgmrChannelId channelId, OgmrFlowKind flowKind,
                                   uint32_t measureIdx, OgmrConceptId conceptId,
                                   const ogmr::detail::CoreVec<double>* params,
                                   double topoB, const ogmr::detail::AlignedLocusBuf& inLocus,
                                   uint32_t originNodeIdx = UINT32_MAX);
    OutStepReplyLocal dispatchStepPulse(OgmrChannelId channelId, uint32_t measureIdx,
                                        OgmrConceptId conceptId,
                                        const ogmr::detail::CoreVec<double>* params,
                                        double budget,
                                        const ogmr::detail::AlignedLocusBuf& inLocus,
                                        const ogmr::detail::AlignedLocusBuf& outLocus,
                                        StepMatchPrealloc* matchPre = nullptr);
    OutStepReplyLocal dispatchStepStream(OgmrChannelId channelId, uint32_t measureIdx,
                                         OgmrConceptId conceptId,
                                         const ogmr::detail::CoreVec<double>* params,
                                         double dTau, double budget,
                                         const ogmr::detail::AlignedLocusBuf& inLocus,
                                         const ogmr::detail::AlignedLocusBuf& outLocus,
                                         StepMatchPrealloc* matchPre = nullptr);
    void dispatchStepPulseNone(OgmrChannelId channelId, uint32_t measureIdx,
                               double budget, const ogmr::detail::AlignedLocusBuf& locus,
                               uint32_t originNodeIdx = UINT32_MAX);
    void dispatchStepStreamNone(OgmrChannelId channelId, uint32_t measureIdx,
                                double dTau, double budget,
                                const ogmr::detail::AlignedLocusBuf& locus,
                                uint32_t originNodeIdx = UINT32_MAX);
    void dispatchCloseOut(OgmrChannelId channelId, uint32_t measureIdx,
                          OgmrConceptId conceptId, OgmrCloseReason reason,
                          const ogmr::detail::CoreVec<double>* params,
                          const ogmr::detail::AlignedLocusBuf& inLocus,
                          const ogmr::detail::AlignedLocusBuf& outLocus);
    void dispatchCancelResidual(uint32_t measureIdx, double amount,
                                const ogmr::detail::AlignedLocusBuf& locus);
    void dispatchCancelResidualChunks(uint32_t measureIdx,
                                      ogmr::detail::ScaledPos::ShewchukPosAcc workAcc,
                                      const ogmr::detail::AlignedLocusBuf& locus);
    ogmr::detail::AlignedLocusBuf resolvePoolLocus(
        const ogmr::detail::AlignedLocusBuf& fallback,
        const ogmr::detail::AlignedLocusBuf* existingLocus,
        const ogmr::detail::ScaledPos& existingWeight,
        const ogmr::detail::CoreVec<ogmr::detail::WeightedLocus>& incoming,
        ogmr::detail::CoreVec<OgmrLocusMergeEntry>* scratchViews = nullptr);
    ogmr::detail::AlignedLocusBuf mergeTwoLoci(
        const ogmr::detail::AlignedLocusBuf& a, const ogmr::detail::ScaledPos& wa,
        const ogmr::detail::AlignedLocusBuf& b, const ogmr::detail::ScaledPos& wb) noexcept;

    // Core invariant-preserving primitives (1:1 mirror of Step.lean)
    bool needsNewUnhandledSlot(uint32_t measureIdx, const ogmr::detail::ScaledPos& bound,
                               std::optional<uint32_t> key) const noexcept;
    void emitUnhandled(uint32_t measureIdx, const ogmr::detail::ScaledPos& dTau, const ogmr::detail::ScaledPos& amt,
                       const ogmr::detail::AlignedLocusBuf& locus,
                       std::optional<uint32_t> persistKeyIdx,
                       uint32_t originNodeIdx = UINT32_MAX,
                       const ogmr::detail::ScaledPos* diffOld = nullptr,
                       const ogmr::detail::ScaledPos* diffAdd = nullptr,
                       const ogmr::detail::ScaledPos* diffNew = nullptr) noexcept;
    void injectInflow(uint32_t targetNode, uint32_t measureIdx, double supplied,
                      const ogmr::detail::AlignedLocusBuf& locus, bool isCont,
                      uint32_t streamKeyIdx, double remDt) noexcept;
    void convertHeadAlong(const ogmr::detail::CompiledConvRoute& route, const ogmr::detail::ScaledPos& dTau);
    void addNodeAcc(uint32_t v, const ogmr::detail::ScaledPos& kept) noexcept;
    void addNodeAccSplitDiff(uint32_t v, const ogmr::detail::ScaledPos& origAmt,
                             const ogmr::detail::ScaledPos& amt2) noexcept;
    bool isLifReady(uint32_t v) const noexcept;
    void accumulateHeadToNode(double gamma, ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>* stagedToks = nullptr);
    void applyLifExactWindow(ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>& workToks,
                             uint32_t v, double theta, double gamma, double tickDt,
                             bool doSplit, const ogmr::detail::ScaledPos& amt1Raw,
                             const ogmr::detail::ScaledPos& tau0, const ogmr::detail::ScaledPos& remAfter,
                             const ogmr::detail::ScaledPos& decayDt, bool findComp,
                             const ogmr::detail::ScaledPos& compRem, const ogmr::detail::ScaledPos& compSpan,
                             bool compClean, bool compZrEmpty, const ogmr::detail::ScaledPos& fireRem,
                             uint32_t& fuel, bool isCertifiedCrossing = false,
                             const ogmr::detail::ScaledPos& remSpanOverride = ogmr::detail::ScaledPos::zero(),
                             const ogmr::detail::ScaledPos& remAfterNum = ogmr::detail::ScaledPos::zero(),
                             const ogmr::detail::ScaledPos& remAfterDen = ogmr::detail::ScaledPos::one());
    void debitLeak(uint32_t v, const ogmr::detail::ScaledPos& amount) noexcept;
    void debitLeakTo(uint32_t v, const ogmr::detail::ScaledPos& newAcc) noexcept;
    void debitFire(uint32_t v, const ogmr::detail::ScaledPos& amount) noexcept;
    void leakNode(uint32_t v, const ogmr::detail::ScaledPos& delta, const ogmr::detail::ScaledPos& dTau, bool isCont);
    void leakNodeTo(uint32_t v, const ogmr::detail::ScaledPos& delta,
                    const ogmr::detail::ScaledPos& targetAcc, const ogmr::detail::ScaledPos& dTau, bool isCont);
    void decaySingleLifNode(uint32_t v, double theta, double gamma, const ogmr::detail::ScaledPos& tau, double tickDt);
    void addToIntBufNoMerge(uint32_t edgeId, uint32_t targetNode, uint32_t measureIdx,
                            double bandwidth, const ogmr::detail::ScaledPos& share,
                            const ogmr::detail::AlignedLocusBuf& locus, const ogmr::detail::ScaledPos& remDt,
                            ogmr::detail::CoreVec<ogmr::detail::IntBufState>* spareBuffers,
                            const ogmr::detail::ScaledPos& spanDt = ogmr::detail::ScaledPos::zero(),
                            const ogmr::detail::ScaledPos& amountDenom = ogmr::detail::ScaledPos::one(),
                            const ogmr::detail::ScaledPos& remDtNum = ogmr::detail::ScaledPos::zero(),
                            const ogmr::detail::ScaledPos& remDtDen = ogmr::detail::ScaledPos::one()) noexcept;
    void routeAllocated(uint32_t measureIdx, const ogmr::detail::AlignedLocusBuf& locus,
                        bool isCont, uint32_t skIdx, const ogmr::detail::ScaledPos& remDt,
                        const ogmr::detail::EdgeShares& allocs, uint32_t nextZeroHops,
                        const ogmr::detail::ScaledPos& refScale,
                        bool cleanCredit, ogmr::detail::ZeroVisitPool* zeroRejPool,
                        ogmr::detail::CoreVec<ogmr::detail::IntBufState>* spareBuffers,
                        std::optional<ogmr::detail::ScaledPos> spanDt = std::nullopt,
                        ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>* slotTokens = nullptr,
                        const ogmr::detail::ScaledPos& amountDenom = ogmr::detail::ScaledPos::one(),
                        const ogmr::detail::ScaledPos& remDtNum = ogmr::detail::ScaledPos::zero(),
                        const ogmr::detail::ScaledPos& remDtDen = ogmr::detail::ScaledPos::one()) noexcept;
    void fireFromNode(uint32_t v, const ogmr::detail::ScaledPos& amt, const ogmr::detail::ScaledPos& dTau,
                      const ogmr::detail::AlignedLocusBuf& locus,
                      const ogmr::detail::ScaledPos& remDtNum = ogmr::detail::ScaledPos::zero(),
                      const ogmr::detail::ScaledPos& remDtDen = ogmr::detail::ScaledPos::one());
    void fireWhileReady(uint32_t v, double theta, const ogmr::detail::ScaledPos& remDt, uint32_t& fuel,
                        const ogmr::detail::ScaledPos& remDtNum = ogmr::detail::ScaledPos::zero(),
                        const ogmr::detail::ScaledPos& remDtDen = ogmr::detail::ScaledPos::one());
    void dropHeadUnhandled(const ogmr::detail::ScaledPos& dTau, std::optional<uint32_t> pKeyIdx);
    void dropBlockedOutHead(double tickDt);
    void routeHeadInternal(const ogmr::detail::ScaledPos& dTau);
    void stepOneIntBuf(uint32_t targetEdgeId);
    void feedHeadToOutCh(uint32_t nodeIdx, double tickDt);
    void settleOutChAt(OgmrChannelId targetChId, const ogmr::detail::ScaledPos& dTau);

    // Stage helpers
    std::optional<uint32_t> firstReadyLif() const noexcept;
    bool hasReadyLifNode() const noexcept;
    bool upstreamLiveFor(uint32_t v) const noexcept;
    bool hasUpstreamReadyStage2(const ogmr::detail::CoreVec<uint32_t>& steppedEdges, double tickDt, uint32_t v) const noexcept;
    bool isDeferredExactLifToken(const ogmr::detail::CoreVec<uint32_t>& steppedEdges, double tickDt,
                                 const ogmr::detail::RuntimeToken& tok) const noexcept;
    bool hasStrictUpstreamPendingTok(const ogmr::detail::RuntimeToken& tok) const noexcept;
    std::optional<ogmr::detail::ScaledPos> findNextLifRemDt(
        uint32_t v, uint32_t m, const ogmr::detail::ScaledPos& curRemDt,
        const ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>* toks = nullptr) const noexcept;
    void decayAllNodes(double dTau, bool useRemaining);
    struct LifEventInfo {
        ogmr::detail::ScaledPos rem = ogmr::detail::ScaledPos::zero();
        ogmr::detail::ScaledPos elapsed = ogmr::detail::ScaledPos::zero();
        bool direct = false;
        ogmr::detail::ScaledPos cutSpan = ogmr::detail::ScaledPos::zero();
        ogmr::detail::ScaledPos crossingNeed = ogmr::detail::ScaledPos::zero();
        bool isZeroLeakCross = false;
        ogmr::detail::ScaledPos::ScaledTD orderElapsedTD{};
        ogmr::detail::ScaledPos::ScaledTD orderRemTD{};
        bool hasExactMonoRatio = false;
        bool hasCarriedHistory = false;
        double monoLeak = 0.0;
        ogmr::detail::ScaledPos linMaxRem = ogmr::detail::ScaledPos::zero();
        ogmr::detail::ScaledPos linWinDt  = ogmr::detail::ScaledPos::zero();
        ogmr::detail::ScaledPos linNeed   = ogmr::detail::ScaledPos::zero();
        ogmr::detail::ScaledPos linAmt    = ogmr::detail::ScaledPos::zero();
    };
    std::optional<LifEventInfo> lifNextEventOpt(
        const ogmr::detail::RuntimeToken& tok, double tickDt) const noexcept;
    void promotePassThrough() noexcept;
    void promoteEarliestLifEvent(const ogmr::detail::CoreVec<uint32_t>* deferStepped, double tickDt) noexcept;
    void promoteEarliestLifWindow(const ogmr::detail::CoreVec<uint32_t>* deferStepped, double tickDt) noexcept;
    ogmr::detail::CoreVec<ogmr::detail::RuntimeToken> stageAlignedLifTokens(
        const ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>& src,
        std::optional<LifEventInfo> mixedEv);
    ogmr::detail::CoreVec<ogmr::detail::RuntimeToken> stageCoalescedTokens(
        const ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>& src);
    void promoteCascadeReady(const ogmr::detail::CoreVec<uint32_t>* deferStepped, double tickDt) noexcept;
    void coalesceWithHead();
    void resolveLifExactStep(uint32_t v, double theta, double gamma, double tickDt, uint32_t& fuel);
    void resolveCascade(double tickDt, uint32_t& fuel,
                        const ogmr::detail::CoreVec<uint32_t>* deferStepped = nullptr);
    void runStage2Wave(double tickDt, uint32_t& fuel, ogmr::detail::CoreVec<uint32_t>& steppedEdges);
    void flushPersistentUnhandled();
    bool emitMaxActDiag(const ogmr::detail::CoreVec<uint32_t>& steppedEdges, double dt, uint32_t fuelFinal);
    void closeDrainedChannels(double dt, bool hitLimit);
    void checkTerminationAndFlush();
    void compactClosedChannels() noexcept;
    void ensureInEntriesOpened();
    void resetTickFlags(double dt);
    void stepInChannels(double dt);
};
