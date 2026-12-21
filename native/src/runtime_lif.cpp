#include "runtime_internal.hpp"

#include <numeric>

namespace {

using namespace ogmr::detail;

// Keep the product residual through range reduction and Horner evaluation.
// The operands of twoProd are normalized before multiplication at extreme scales.
struct DD {
    double hi;
    double lo = 0.0;
};

DD twoSum(double a, double b) noexcept {
    const double s = a + b;
    const double v = s - a;
    return {s, (a - (s - v)) + (b - v)};
}

DD twoProd(double a, double b) noexcept {
    const double p = a * b;
    return {p, std::fma(a, b, -p)};
}

DD ddAdd(DD a, DD b) noexcept {
    const auto s = twoSum(a.hi, b.hi);
    const auto t = twoSum(a.lo, b.lo);
    const auto u = twoSum(s.hi, s.lo + t.hi);
    return twoSum(u.hi, u.lo + t.lo);
}

DD ddSub(DD a, DD b) noexcept {
    return ddAdd(a, {-b.hi, -b.lo});
}

DD ddMul(DD a, DD b) noexcept {
    const auto p = twoProd(a.hi, b.hi);
    return twoSum(p.hi, p.lo + (a.hi * b.lo + a.lo * b.hi));
}

DD ddDiv(DD x, double divisor) noexcept {
    const double q = x.hi / divisor;
    return twoSum(q, (std::fma(-q, divisor, x.hi) + x.lo) / divisor);
}

DD scaleDD(DD x, int e) noexcept {
    return {std::ldexp(x.hi, e), std::ldexp(x.lo, e)};
}

ExactPosRat ddToExactPosRat(AllocState a, DD x) {
    ExactScalar sum(a, x.hi);
    sum.add(x.lo);
    return sum.toExactPosRat(a);
}

// Evaluate 1 - x / first * (1 - x / (first + 1) * (...)).
DD alternatingSeries(DD x, int first, int last) noexcept {
    DD result{1.0};
    for (int i = last; i >= first; --i)
        result = ddSub({1.0}, ddMul(ddDiv(x, i), result));
    return result;
}

struct ScaledDD {
    DD mant;
    int64_t exp2;
};

ScaledDD expNegDD(DD x, int squarings) noexcept {
    // The reduced argument is at most 1/2. Normalize after each square so
    // even a tail such as exp(-2000) retains both significands.
    DD mant = alternatingSeries(scaleDD(x, -squarings), 1, 36);
    int64_t exp2 = 0;
    for (int i = 0; i < squarings; ++i) {
        mant = ddMul(mant, mant);
        int e = 0;
        std::frexp(mant.hi, &e);
        mant = scaleDD(mant, -e);
        exp2 = 2 * exp2 + e;
    }
    return {mant, exp2};
}

ExactPosRat lifEquilibrium(const ExactScalar& amt, double gamma, double dt) {
    const auto a = amt.allocState();
    return ExactPosRat::div(amt.toExactPosRat(a), exactDoubleProduct(gamma, dt).toExactPosRat(a));
}

// Multiply both signed components exactly. This dyadic path also keeps
// threshold searches independent of rational scratch allocations.
ExactScalar mulDD(const ExactScalar& amount, DD factor) {
    ExactScalar high(amount.allocState()), low(amount.allocState());
    const auto words = expDistance(amount.endWord() + 1, amount.baseWord() - 34);
    high.reserveWords(words);
    low.reserveWords(words);
    exactMulDouble(amount, factor.hi, high);
    exactMulDouble(amount, factor.lo, low);
    high.add(low);
    return high;
}

ExactScalar stagedGain(double gamma, double dt, const ExactScalar& amt) {
    if (!amt.isPositive() || !(gamma > 0.0) || !(dt > 0.0)) return amt;
    const auto a = amt.allocState();
    const auto g = ScaledPos::fromDouble(gamma);
    const auto t = ScaledPos::fromDouble(dt);
    const auto x = ScaledPos::mul(g, t);
    const auto mant = twoProd(g.mant, t.mant);
    const int exponent = static_cast<int>(g.exp2 + t.exp2);
    const auto arg = exponent < -500 || x.exp2 > 32 ? DD{0.0} : scaleDD(mant, exponent);
    ExactScalar out(a);
    if (x.exp2 < 1 && arg.hi < 1e-2) {
        // Compute the loss directly. For exceptionally small x the omitted
        // relative correction to x/2 is below double-double precision.
        ExactScalar loss(a);
        if (exponent < -500) {
            auto factor = ddToExactPosRat(a, mant);
            factor.exp2 += exponent - 1;
            loss = ExactScalar::fromExactPosRatRne(ExactPosRat::mul(amt.toExactPosRat(a), factor));
        } else {
            loss = mulDD(amt, ddMul(scaleDD(arg, -1), alternatingSeries(arg, 3, 13)));
        }
        out = amt;
        out.sub(loss);
        out.clampNonneg();
    } else if (x.exp2 < 1) {
        out = mulDD(amt, alternatingSeries(arg, 2, 33));
    } else {
        const auto eq = lifEquilibrium(amt, gamma, dt);
        const auto eqTop = eq.leadingExponent();
        // Keep enough relative bits to resolve a surplus near the lowest
        // input bit after dividing by gamma * dt.
        const auto low = checkedExponent(amt.lowestBit(), x.exp2, true);
        const auto targetBits = std::clamp<int64_t>(
            checkedExponent(checkedExponent(eqTop, low, true), 64), ExactScalar::kFracBits, 4096);
        auto tail = ExactPosRat::zero(a);
        int64_t tailExp = 0;
        bool tinyTail = true;
        if (x.exp2 <= 32) {
            const auto e = expNegDD(arg, static_cast<int>(x.exp2) + 1);
            tailExp = e.exp2;
            tinyTail = tailExp < -4096;
            if (!tinyTail) {
                tail = ddToExactPosRat(a, e.mant);
                tail.exp2 = checkedExponent(tail.exp2, tailExp);
            }
        }
        if (!tinyTail) {
            // Subtract in rationals to retain the low component even when
            // 1 - exp(-x) would round to one. A relative prefix projection
            // preserves more than 53 bits for a non-dyadic equilibrium.
            const auto beta = ExactPosRat::subGt(ExactPosRat::one(a), tail);
            const auto gain = ExactPosRat::mul(eq, beta);
            out = ExactScalar::fromPipePrefix(gain, targetBits);
            if (ExactPosRat::cmp(out.toExactPosRat(a), eq) >= 0)
                out.sub(ExactScalar::fromPow2(checkedExponent(eqTop, -targetBits), a));
        } else {
            // Keep the debit below the last resolved surplus bit, subject
            // to a conservative upper bound on the omitted exponential tail.
            out = ExactScalar::fromPipePrefix(eq, targetBits);
            const auto baseMargin = std::min(checkedExponent(eqTop, -960),
                                             checkedExponent(out.lowestBit(), -4));
            const auto marginExp = x.exp2 <= 32
                ? std::max(checkedExponent(eqTop, checkedExponent(tailExp, 2)), baseMargin)
                : baseMargin;
            out.sub(ExactScalar::fromPow2(marginExp, a));
        }
        out.clampNonneg();
    }
    if (out.cmp(amt) > 0) out = amt;
    return out;
}

// Restoring the actual decay debit makes a stationary window exact
// even at a threshold boundary.
ExactScalar combinedGain(double gamma, double dt, const ExactScalar& amt,
                         const ExactScalar& a0, const ExactScalar& decayed, double decayDt) {
    if (decayDt == dt && gamma > 0.0 && dt > 0.0 && a0.isPositive() && amt.isPositive()) {
        const auto a = amt.allocState();
        const auto steady = ExactPosRat::mul(a0.toExactPosRat(a), exactDoubleProduct(gamma, dt).toExactPosRat(a));
        const auto supplied = amt.toExactPosRat(a);
        const int cmp = ExactPosRat::cmp(supplied, steady);
        auto kept = a0;
        kept.sub(decayed);
        if (cmp > 0) {
            const auto extra = ExactScalar::fromExactPosRatRne(ExactPosRat::subGt(supplied, steady));
            kept.add(stagedGain(gamma, dt, extra));
        } else if (cmp < 0) {
            const auto deficit = ExactScalar::fromExactPosRatRne(ExactPosRat::subGt(steady, supplied));
            const auto netDrop = stagedGain(gamma, dt, deficit);
            if (kept.cmp(netDrop) > 0) kept.sub(netDrop);
            else kept.clear();
            // A large deficit can cancel nearly all of the decay debit.
            // Bound the remainder by the gain from the actual input.
            const auto direct = stagedGain(gamma, dt, amt);
            if (direct.cmp(kept) < 0) kept = direct;
        }
        kept.clampNonneg();
        if (kept.cmp(amt) > 0) kept = amt;
        return kept;
    }
    return stagedGain(gamma, dt, amt);
}

ExactScalar computeLifDecayLoss(const ExactScalar& curA, double gamma, double dt) {
    ExactScalar d(curA.allocState());
    if (!curA.isPositive() || !(gamma > 0.0) || !(dt > 0.0)) return d;
    const auto g = ScaledPos::fromDouble(gamma);
    const auto t = ScaledPos::fromDouble(dt);
    const auto x = ScaledPos::mul(g, t);
    if (ScaledPos::cmp(x, ScaledPos::fromDouble(2400.0)) > 0) return curA;

    const auto mant = twoProd(g.mant, t.mant);
    const int exponent = static_cast<int>(g.exp2 + t.exp2);
    if (exponent < -500) {
        // Below this scale even the quadratic term is beyond DD precision.
        // Form x exactly without underflowing the binary64 exponent range.
        const auto a = curA.allocState();
        auto factor = ddToExactPosRat(a, mant);
        factor.exp2 += exponent;
        d = ExactScalar::fromExactPosRatRne(ExactPosRat::mul(curA.toExactPosRat(a), factor));
    } else {
        const auto arg = scaleDD(mant, exponent);
        if (x.exp2 < 1) {
            d = mulDD(curA, ddMul(arg, alternatingSeries(arg, 2, 36)));
        } else {
            const auto e = expNegDD(arg, static_cast<int>(x.exp2) + 1);
            const auto a = curA.allocState();
            auto tail = mulDD(curA, e.mant).toExactPosRat(a);
            tail.exp2 = checkedExponent(tail.exp2, e.exp2);
            d = curA;
            d.sub(ExactScalar::fromExactPosRatRne(tail));
        }
    }
    if (!d.isFinite()) d = curA;
    if (d.isZero() && curA.isPositive()) {
        // Sub-Kulisch progress guard (1 Kulisch LSB = 2^-1088, 16384x finer than denorm_min):
        // guarantees finite-step decay progress without prematurely wiping out denorm_min!
        d.assignNoAlloc(ExactScalar::smallestPositive());
    }
    if (d.cmp(curA) > 0) d = curA;
    return d;
}

ExactPosRat splitPrefixRatio(const ExactScalar& amt, double tau, double dTau) {
    const auto a = amt.allocState();
    const auto fraction = ExactPosRat::div(ExactPosRat::fromPositiveDouble(a, tau),
                                           ExactPosRat::fromPositiveDouble(a, dTau));
    return ExactPosRat::mul(amt.toExactPosRat(a), fraction);
}

ExactScalar evalSplitAmt1(const ExactScalar& amt, double tau, double dTau) {
    if (!amt.isPositive() || !(tau > 0.0) || !(dTau > 0.0)) return ExactScalar{};
    if (tau >= dTau) return amt;
    const int64_t span = std::max<int64_t>(0, amt.baseWord() * 32 + amt.topBit() - amt.lowestBit());
    const auto prec = std::clamp<int64_t>(span + 64, ExactScalar::kFracBits, 8192);
    auto result = ExactScalar::fromPipePrefix(splitPrefixRatio(amt, tau, dTau), prec);
    if (result.cmp(amt) > 0) result = amt;
    return result;
}

// Analytical + geometric/arithmetic bracketed solver for EXACT_SUBSTEP LIF crossing tau0 in [0, dTau].
// Accurate to 1 ULP even across extreme scales (e.g. dTau = 1e308, gamma = 2, amt = 1e308 -> tau0 = ln(2)/2).
double bisectLifCrossing(double availDecay, double theta, double gamma,
                         const ExactScalar& a0, const ExactScalar& amt, double dTau) {
    if (!(dTau > 0.0) || !amt.isPositive()) return 0.0;
    if (gamma <= 0.0) {
        ExactScalar need(theta);
        need.sub(a0);
        need.clampNonneg();
        const ScaledPos ratioS = ScaledPos::divPos(need.toScaledPos(), amt.toScaledPos());
        const ScaledPos tauS = ScaledPos::mul(ScaledPos::fromDouble(dTau), ratioS);
        return tauS.fitsFiniteDouble() ? clampFinite(tauS.toDouble(), 0.0, dTau) : dTau;
    }

    auto evalAt = [&](double tau) -> ExactScalar {
        const double dTauEff = std::min(clampNonneg(tau), clampNonneg(availDecay));
        ExactScalar aAfter = a0;
        if (dTauEff > 0.0) {
            aAfter.sub(computeLifDecayLoss(a0, gamma, dTauEff));
            aAfter.clampNonneg();
        }
        const ExactScalar amt1 = evalSplitAmt1(amt, tau, dTau);
        aAfter.add(combinedGain(gamma, tau, amt1, a0, aAfter, dTauEff));
        return aAfter;
    };

    double lo = 0.0;
    double hi = dTau;

    // Tighten [lo, hi] immediately around the exact analytical exponential crossing time
    auto probe = [&](double t) {
        if (!std::isfinite(t) || t <= lo || t >= hi) return;
        if (evalAt(t).cmp(theta) >= 0) {
            hi = t;
        } else {
            lo = t;
        }
    };

    const ScaledPos rate = ScaledPos::divPos(amt.toScaledPos(), ScaledPos::fromDouble(dTau));
    const ScaledPos steady = ScaledPos::divPos(rate, ScaledPos::fromDouble(gamma));
    const ScaledPos thetaS = ScaledPos::fromDouble(theta);
    const double tCap = std::min(dTau, clampNonneg(availDecay));
    probe(tCap);

    // Solve analytical root tauGuess in the active sub-interval [0, tCap] or [tCap, dTau]
    auto solveExpRoot = [&](const ExactScalar& baseA) -> double {
        ExactScalar num(theta);
        num.sub(baseA);
        num.clampNonneg();
        if (num.isZero()) return 0.0;
        // denom = steady - baseA (when tau <= availDecay) or steady (when baseA is fixed)
        ScaledPos denS = steady;
        if (hi <= tCap && baseA.isPositive()) {
            const ExactScalar steadyE = ExactScalar::fromScaledPos(amt.allocState(), steady);
            if (steadyE.isFinite() && steadyE.cmp(baseA) > 0) {
                ExactScalar diff = steadyE;
                diff.sub(baseA);
                denS = diff.toScaledPos();
            }
        }
        const ScaledPos uS = ScaledPos::divPos(num.toScaledPos(), denS);
        static const ScaledPos kOne = ScaledPos::fromDouble(1.0);
        static const ScaledPos kSmallU = ScaledPos::fromDouble(1e-6);
        if (ScaledPos::cmp(uS, kOne) >= 0) return hi;
        ScaledPos tauS = ScaledPos::zero();
        if (ScaledPos::cmp(uS, kSmallU) < 0) {
            // Avoid underflowing uS to 0 when steady >> theta and gamma is tiny (e.g. steady=1e500, gamma=1e-200):
            // -ln(1 - u) = u * (1 + u/2 + u^2/3 + ...) -> compute uS / gamma directly in ScaledPos!
            const double u = uS.fitsFiniteDouble() ? uS.toDouble() : 0.0;
            const double corr = (u > 0.0) ? (1.0 + u * (0.5 + u / 3.0)) : 1.0;
            tauS = ScaledPos::divPos(ScaledPos::mul(uS, ScaledPos::fromDouble(corr)),
                                     ScaledPos::fromDouble(gamma));
        } else {
            const double u = clampFinite(uS.toDouble(), 0.0, 1.0);
            if (u >= 1.0) return hi;
            const double logTerm = -std::log1p(-u);
            tauS = ScaledPos::divPos(ScaledPos::fromDouble(logTerm), ScaledPos::fromDouble(gamma));
        }
        return tauS.fitsFiniteDouble() ? clampFinite(tauS.toDouble(), lo, hi) : hi;
    };

    if (ScaledPos::cmp(steady, thetaS) > 0 || hi > tCap) {
        ExactScalar baseA = a0;
        if (lo >= tCap && tCap > 0.0) {
            baseA.sub(computeLifDecayLoss(a0, gamma, tCap));
            baseA.clampNonneg();
        }
        const double guess = solveExpRoot(baseA);
        probe(guess);
        probe(guess * 0.5);
        probe(guess * 2.0);
        probe(std::nextafter(guess, 0.0));
        probe(std::nextafter(guess, std::numeric_limits<double>::infinity()));
    }

    // Ensure lo > 0 before bisection so geometric exponent-bisection engages immediately across [denorm_min, 1e308]
    const double kMinPos = std::numeric_limits<double>::denorm_min();
    if (lo == 0.0 && hi > kMinPos) {
        if (evalAt(kMinPos).cmp(theta) >= 0) {
            hi = kMinPos;
        } else {
            lo = kMinPos;
        }
    }

    // Geometric + arithmetic bisection guarantees 1-ULP convergence across arbitrary [denorm_min, 1e308] spans
    for (int k = 0; k < 72; ++k) {
        if (!(lo < hi)) break;
        double mid = 0.0;
        if (lo > 0.0) {
            int eLo = 0, eHi = 0;
            const double mLo = std::frexp(lo, &eLo);
            const double mHi = std::frexp(hi, &eHi);
            if (eHi - eLo > 2) {
                // Exact floor division for signed sumE = eLo + eHi (negative odd sums round down, not toward 0!)
                const int sumE = eLo + eHi;
                const int eMid = (sumE >= 0) ? (sumE / 2) : ((sumE - 1) / 2);
                const double extra = (sumE & 1) ? std::sqrt(2.0) : 1.0;
                mid = std::ldexp(std::sqrt(mLo * mHi) * extra, eMid);
                if (!(mid > lo && mid < hi)) {
                    mid = std::midpoint(lo, hi);
                }
            } else {
                mid = std::midpoint(lo, hi);
            }
        } else {
            mid = std::midpoint(lo, hi);
        }
        if (mid == lo || mid == hi) break;
        if (evalAt(mid).cmp(theta) >= 0) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    return clampFinite(hi, 0.0, dTau);
}

// Split a combined quantity at the exact input ratio. Clamp the projection
// to the interval in which both parts fit their respective input balances.
ExactScalar proportionalPart(const ExactScalar& quantity, const ExactScalar& part, const ExactScalar& total) {
    if (quantity.cmp(total) == 0) return part;
    const auto a = total.allocState();
    const auto ratio = ExactPosRat::div(part.toExactPosRat(a), total.toExactPosRat(a));
    auto result = ExactScalar::fromPipePrefix(ExactPosRat::mul(quantity.toExactPosRat(a), ratio));
    auto minimum = quantity;
    minimum.sub(total);
    minimum.add(part);
    if (result.cmp(minimum) < 0) result = std::move(minimum);
    return result;
}

// A simultaneous stream's own end is already represented by its exact span.
double findLaterLifRemDt(const CoreVec<RuntimeToken>& pendingTokens, uint32_t v, uint32_t m,
                         double curRemDt) noexcept {
    double best = 0.0;
    for (const auto& x : pendingTokens) {
        if (x.targetNode == v && x.measureIdx == m && x.remDt < curRemDt)
            best = std::max(best, x.remDt);
    }
    return best;
}

// Exact rational zero-leak crossing span for simultaneous streams at (v, m, rem).
std::optional<Rat> exactZeroLeakCrossingSpan(
    const CoreVec<RuntimeToken>& pendingTokens, uint32_t v, uint32_t m, double rem,
    const ExactScalar& curAcc, double threshold, AllocState alloc) {
    if (!(threshold > 0.0) || curAcc.cmp(threshold) >= 0) return std::nullopt;
    std::optional<Rat> totalRate;
    for (const auto& x : pendingTokens) {
        if (x.targetNode != v || x.measureIdx != m || x.remDt != rem ||
            !x.isContinuous || !x.amount.isPositive() || !(x.effSpan() > 0.0)) continue;
        auto r = Rat::div(x.amount.toExactPosRat(alloc),
                          ExactPosRat::fromPositiveDouble(alloc, x.effSpan()));
        r.reduce();
        if (totalRate) {
            *totalRate = Rat::add(*totalRate, r);
            totalRate->reduce();
        } else {
            totalRate = std::move(r);
        }
    }
    if (!totalRate || totalRate->isZero()) return std::nullopt;
    ExactScalar needed(alloc, threshold);
    needed.sub(curAcc);
    if (!needed.isPositive()) return std::nullopt;
    auto spanRat = Rat::div(needed.toExactPosRat(alloc), *totalRate);
    spanRat.reduce();
    return spanRat;
}

// Coalesce inputs[0] with all inputs[i] (i >= 1) matching `include`.
// All fallible allocations complete BEFORE moving from inputs[0], preserving
// strong exception safety for callers that pass live `pendingTokens`.
template<class Pred>
RuntimeToken coalesceTokenGroup(CoreVec<RuntimeToken>& inputs, Pred&& include, AllocState alloc) {
    CoreVec<WeightedLocus> allLoci{alloc};
    const auto& hRef = inputs.front();
    auto appendLoci = [&](const RuntimeToken& tok) {
        if (tok.lociWeights.empty()) {
            allLoci.emplace_back(alloc, tok.locus, tok.amount.toScaledPos());
        } else {
            for (const auto& wl : tok.lociWeights) {
                allLoci.emplace_back(alloc, wl.locus, wl.weight);
            }
        }
    };
    appendLoci(hRef);

    ExactScalar tailAmt(alloc);
    const ExactScalar* maxRef = &hRef.refScale;
    uint32_t maxZeroHops = hRef.zeroHops;
    bool anyFromDelay = hRef.fromDelay;
    double maxRemDt = hRef.remDt;
    double maxSpanDt = hRef.spanDt;
    double endRemDt = hRef.endRemDt;
    ZeroVisits mergedZeroRej = hRef.zeroRejected;

    for (size_t i = 1; i < inputs.size(); ++i) {
        if (!include(inputs[i])) continue;
        const auto& x = inputs[i];
        mergedZeroRej.reserve(checkedAddSize(mergedZeroRej.size(), x.zeroRejected.size()));
        appendVisits(mergedZeroRej, x.zeroRejected);
        tailAmt.add(x.amount);
        if (x.refScale.cmp(*maxRef) > 0) maxRef = &x.refScale;
        if (x.zeroHops > maxZeroHops) maxZeroHops = x.zeroHops;
        anyFromDelay = anyFromDelay || x.fromDelay;
        if (x.remDt > maxRemDt) maxRemDt = x.remDt;
        maxSpanDt = std::max(maxSpanDt, x.spanDt);
        if (x.endRemDt >= 0.0) endRemDt = x.endRemDt;
        appendLoci(x);
    }

    AlignedLocusBuf bestLoc = maxWeightLocusRef(hRef.locus, allLoci);
    tailAmt.add(hRef.amount);
    ExactScalar refScale = *maxRef;

    RuntimeToken merged = std::move(inputs.front());
    merged.amount       = std::move(tailAmt);
    merged.refScale     = std::move(refScale);
    merged.zeroHops     = maxZeroHops;
    merged.fromDelay    = anyFromDelay;
    merged.remDt        = maxRemDt;
    merged.spanDt       = maxSpanDt;
    merged.endRemDt     = endRemDt;
    merged.locus        = std::move(bestLoc);
    merged.lociWeights  = std::move(allLoci);
    merged.zeroRejected = std::move(mergedZeroRej);
    return merged;
}

// The predictor and the commit path must agree on the pre-decay, split,
// and threshold predicate. This computation owns no mutable Run state.
struct LifWindow {
    ExactScalar before;
    ExactScalar amount;
    double available;
    double duration;
    double next;
    double tau = 0.0;
    std::optional<double> crossing;
};

double windowTail(double rem, double span, double endRem, double next) noexcept {
    // If the implicit endpoint lost bits, span < rem / 2, so rem - next
    // is exact. Preserve the original span in that case.
    if (endRem == rem - span && rem - endRem != span)
        return clampNonneg(span - (rem - next));
    return clampNonneg(next - endRem);
}

// Keep a very short suffix by subtracting its amount, even when the
// prefix duration rounds to the duration of the entire stream.
ExactScalar windowAmount(const ExactScalar& amount, double rem, double span, double endRem, double next) {
    if (!(next > 0.0) || next <= endRem) return amount;
    const double duration = std::min(span, clampNonneg(rem - next));
    if (duration <= span * 0.5) return evalSplitAmt1(amount, duration, span);
    const double tail = windowTail(rem, span, endRem, next);
    auto first = amount;
    first.sub(evalSplitAmt1(amount, tail, span));
    first.clampNonneg();
    return first;
}

// Relative floors on different grids can also sum above the group floor.
// Apply either correction in token order, bounded by each member's balance.
void correctLifPrefix(ExactScalar& first, const ExactScalar& amount, ExactScalar& extra) {
    if (extra.isZero()) return;
    auto adjusted = first;
    adjusted.add(extra);
    if (adjusted.isNegative()) adjusted.clear();
    if (adjusted.cmp(amount) > 0) adjusted = amount;
    extra.add(first);
    extra.sub(adjusted);
    first = std::move(adjusted);
}

// Rejected, mixed without a visit, and fully clean prefixes have
// independent balances. Only the last bucket can replenish clean credit.
size_t lifBucket(const RuntimeToken& x) noexcept {
    return !x.zeroRejected.empty() ? 0u : x.cleanCredit ? 2u : 1u;
}

// Include unsplit siblings as well. The smallest input can supply the
// surplus that makes the combined stream cross the firing threshold.
int64_t lifPrefixPrecision(const CoreVec<RuntimeToken>& tokens, uint32_t node,
                           uint32_t measure, double rem) noexcept {
    int64_t top = INT64_MIN, low = INT64_MAX;
    for (const auto& x : tokens) {
        if (!x.isContinuous || x.targetNode != node || x.measureIdx != measure ||
            x.remDt != rem || !x.amount.isPositive()) continue;
        top = std::max(top, x.amount.baseWord() * 32 + x.amount.topBit());
        low = std::min(low, x.amount.lowestBit());
    }
    if (top < low) return ExactScalar::kFracBits;
    const auto span = std::min<uint64_t>(expDistance(top, low), 8192);
    return std::clamp<int64_t>(static_cast<int64_t>(span) + 64, ExactScalar::kFracBits, 8192);
}

struct LifPrefixes {
    std::array<std::optional<Rat>, 3> sums;
    std::array<ExactScalar, 3> available;
    int64_t precision;

    LifPrefixes(AllocState a, int64_t prec)
        : available{ExactScalar(a), ExactScalar(a), ExactScalar(a)}, precision(prec) {}

    void include(const RuntimeToken& x, double width, double next, ExactScalar* first = nullptr) {
        const auto bucket = lifBucket(x);
        auto& sum = sums[bucket];
        // Match windowAmount's choice of endpoint before summing parallel pipes.
        const double tail = next > 0.0 ? windowTail(x.remDt, x.effSpan(), x.effEndRemDt(), next) : -1.0;
        const bool complement = tail > 0.0 && width > x.effSpan() * 0.5;
        auto part = splitPrefixRatio(x.amount, complement ? tail : width, x.effSpan());
        if (complement) {
            const auto a = x.amount.allocState();
            const auto amount = x.amount.toExactPosRat(a);
            part = Rat::cmp(amount, part) > 0 ? Rat::subGt(amount, part) : Rat::zero(a);
            part.reduce();
        }
        if (first) {
            *first = ExactScalar::fromPipePrefix(part, precision);
            available[bucket].add(x.amount);
        }
        if (sum) {
            *sum = Rat::add(*sum, part);
            sum->reduce();
        } else {
            sum = std::move(part);
        }
    }

    void includeRat(const RuntimeToken& x, const Rat& numWidth, ExactScalar* first = nullptr) {
        const auto bucket = lifBucket(x);
        auto& sum = sums[bucket];
        const auto a = x.amount.allocState();
        auto part = Rat::mul(x.amount.toExactPosRat(a),
                             Rat::div(numWidth, ExactPosRat::fromPositiveDouble(a, x.effSpan())));
        part.reduce();
        if (first) {
            *first = ExactScalar::fromPipePrefix(part, precision);
            available[bucket].add(x.amount);
        }
        if (sum) {
            *sum = Rat::add(*sum, part);
            sum->reduce();
        } else {
            sum = std::move(part);
        }
    }

    ExactScalar total() const {
        std::optional<Rat> combined;
        for (const auto& sum : sums) {
            if (sum) combined = combined ? Rat::add(*combined, *sum) : *sum;
        }
        return combined ? ExactScalar::fromPipePrefix(*combined, precision) : ExactScalar(available[0].allocState());
    }

    std::array<ExactScalar, 3> targets() const {
        const auto a = available[0].allocState();
        std::array<ExactScalar, 3> result{ExactScalar(a), ExactScalar(a), ExactScalar(a)};
        for (size_t i = 0; i < sums.size(); ++i) {
            if (sums[i]) result[i] = ExactScalar::fromPipePrefix(*sums[i], precision);
        }
        if (std::count_if(sums.begin(), sums.end(), [](const auto& s) { return s.has_value(); }) > 1) {
            // Correct the aggregate floor in bucket order, touching clean
            // credit only when neither other balance can absorb the error.
            auto difference = total();
            for (const auto& x : result) difference.sub(x);
            for (size_t i = 0; i < result.size(); ++i)
                correctLifPrefix(result[i], available[i], difference);
            assert(difference.isZero());
        }
        return result;
    }
};

RuntimeToken lifPortion(const RuntimeToken& token, ExactScalar&& quantity, double rem, double span,
                        double endRem = -1.0) {
    const auto a = token.lociWeights.allocState();
    const auto frac = ScaledPos::divPos(quantity.toScaledPos(), token.amount.toScaledPos());
    RuntimeToken part(a);
    part.targetNode = token.targetNode;
    part.measureIdx = token.measureIdx;
    part.amount = std::move(quantity);
    if (token.refScale.cmp(token.amount) == 0) {
        part.refScale = part.amount;
    } else if (part.amount.isPositive() && token.amount.isPositive() && token.refScale.isPositive()) {
        auto r = ExactPosRat::mul(token.refScale.toExactPosRat(a),
                                  ExactPosRat::div(part.amount.toExactPosRat(a),
                                                   token.amount.toExactPosRat(a)));
        r.reduce();
        part.refScale = ExactScalar::fromPipePrefix(r);
    }
    part.locus = token.locus;
    part.isContinuous = token.isContinuous;
    part.cleanCredit = token.cleanCredit;
    part.fromDelay = token.fromDelay;
    part.streamKeyIdx = token.streamKeyIdx;
    part.remDt = rem;
    part.spanDt = std::min(span, rem);
    part.endRemDt = endRem;
    part.zeroHops = token.zeroHops;
    part.zeroRejected = token.zeroRejected;
    if (!token.lociWeights.empty()) part.lociWeights = tokenWeightedLoci(token, frac, a);
    return part;
}

LifWindow evaluateWindow(const ExactScalar& acc, const ExactScalar& incoming, double theta,
                         double gamma, double tickDt, double remaining, double rem,
                         double span, double endRem, double next, bool continuous) {
    const double pre = clampNonneg(remaining - rem);
    const double duration = next <= endRem ? span : clampNonneg(rem - next);
    LifWindow w{acc, continuous ? windowAmount(incoming, rem, span, endRem, next) : incoming,
                std::min(remaining, rem), duration, next, 0.0, std::nullopt};
    if (pre > 0.0 && gamma > 0.0) w.before.sub(computeLifDecayLoss(acc, gamma, pre));
    if (!continuous || !(rem > 0.0) || !w.amount.isPositive()) return w;
    const double eff = std::min(w.duration, w.available);
    ExactScalar end = w.before;
    if (gamma > 0.0) end.sub(computeLifDecayLoss(w.before, gamma, eff));
    end.add(combinedGain(gamma, w.duration, w.amount, w.before, end, eff));
    if (end.cmp(theta) >= 0) {
        w.tau = bisectLifCrossing(eff, theta, gamma, w.before, w.amount, w.duration);
        const double suffix = std::max(next, endRem);
        w.crossing = std::min(rem, suffix + clampNonneg(w.duration - w.tau));
        // Recover the suffix from the exact excess if the crossing is
        // near the window end or the entire suffix is below tick precision.
        if (gamma <= 0.0 && (w.duration - w.tau < 0.25 * w.duration ||
                             tickDt + *w.crossing == tickDt)) {
            end.sub(theta);
            const auto fraction = ScaledPos::divPos(end.toScaledPos(), w.amount.toScaledPos());
            w.crossing = std::min(rem, suffix + ScaledPos::mul(ScaledPos::fromDouble(w.duration), fraction).toDouble());
        }
    }
    return w;
}

} // namespace

/* ========================================================================= */
/* LIF Accumulation, Leak, Decay, Alignment, Coalescing & Exact-Substep      */
/* ========================================================================= */

void OgmrRunImpl::accumulateHeadToNode(double gamma, double arrival, double windowDecay,
                                       double remAfter, RuntimeToken* prefix, const ExactScalar& pulseSpill,
                                       ZeroVisitPool* fireRejections, size_t fireCount, RuntimeToken* companion) {
    const auto& head = prefix ? *prefix : pendingTokens.front();
    const uint32_t v = head.targetNode;
    const uint32_t m = head.measureIdx;
    const bool fixed = stepMode == OGMR_STEP_MODE_FIXED;
    const double dt1 = fixed ? 0.0 : clampNonneg(nodeRemDecayDt[v] - arrival);
    const double dt2 = std::min(windowDecay, std::min(nodeRemDecayDt[v], arrival));
    auto preLoss = computeLifDecayLoss(nodeAcc[v], gamma, dt1);
    auto before = nodeAcc[v];
    before.sub(preLoss);
    auto winLoss = computeLifDecayLoss(before, gamma, dt2);
    auto after = before;
    after.sub(winLoss);

    // A mixed window has one decay and one threshold decision, but each
    // group keeps its own clean balance, rejection history and locus callbacks.
    const double span = head.effSpan();
    auto supplied = head.amount;
    if (companion) supplied.add(companion->amount);
    auto kept = head.isContinuous
        ? combinedGain(gamma, span, supplied, fixed ? fixedBeforeDecay[v] : before,
                       after, fixed ? fixedBeforeDecayDt[v] : dt2)
        : supplied;
    ExactScalar otherKept(alloc);
    if (companion) {
        auto firstKept = proportionalPart(kept, head.amount, supplied);
        otherKept = kept;
        otherKept.sub(firstKept);
        kept = std::move(firstKept);
    }

    struct Credit {
        ExactScalar leak;
        CoreVec<WeightedLocus> batch;
        CoreVec<WeightedLocus> retained;
        explicit Credit(AllocState a) : leak(a), batch(a), retained(a) {}
    };
    CoreVec<OgmrLocusMergeEntry> scratchViews(alloc);
    auto prepareCredit = [&](const RuntimeToken& input, const ExactScalar& gain, bool hasPrior) {
        Credit c(alloc);
        c.leak = input.amount;
        c.leak.sub(gain);
        const bool merge = hasPrior && gain.isPositive();
        if (c.leak.isPositive() || !merge)
            c.batch = tokenWeightedLoci(input, ScaledPos::fromDouble(1.0), alloc);
        if (merge) {
            const auto beta = ScaledPos::divPos(gain.toScaledPos(), input.amount.toScaledPos());
            c.retained = tokenWeightedLoci(input, beta, alloc);
        }
        const auto views = std::max(c.batch.size(), checkedAddSize(c.retained.size(), 1u));
        if (views > 8u) scratchViews.reserve(views);
        return c;
    };
    auto credit = prepareCredit(head, kept, after.isPositive());
    const bool prior = after.isPositive() || kept.isPositive();
    Credit other(alloc);
    if (companion) other = prepareCredit(*companion, otherKept, prior);

    auto historySize = checkedAddSize(nodeZeroRejected[v].size(), head.zeroRejected.size());
    if (companion) historySize = checkedAddSize(historySize, companion->zeroRejected.size());
    nodeZeroRejected[v].reserve(historySize);
    const bool cleanInput = (head.creditsClean() && kept.isPositive()) ||
        (companion && companion->creditsClean() && otherKept.isPositive());
    const bool hasCleanAfter = (after.isPositive() && nodeCleanAcc[v].isPositive()) || cleanInput;
    if (fireRejections && !hasCleanAfter && fireCount) {
        auto history = nodeZeroRejected[v];
        history.reserve(historySize);
        mergeRejections(history, head.zeroRejected, after.isPositive(), kept.isPositive());
        if (companion) mergeRejections(history, companion->zeroRejected, prior, otherKept.isPositive());
        if (!history.empty()) fireRejections->assign(fireCount, history);
    }

    // Reserve the union of the decay debits, credits and a possible pulse.
    const auto low = std::min({nodeAcc[v].baseWord(), nodeCleanAcc[v].baseWord(), preLoss.baseWord(),
                               winLoss.baseWord(), kept.baseWord(), otherKept.baseWord()});
    const auto end = std::max({nodeAcc[v].endWord(), kept.endWord(), otherKept.endWord()}) + 1;
    nodeAcc[v].reserveRange(low, end);
    nodeCleanAcc[v].reserveRange(low, end);
    ExactScalar loss = credit.leak;
    loss.add(other.leak);
    loss.add(preLoss);
    loss.add(winLoss);
    std::optional<uint32_t> pKey;
    if (loss.isPositive()) {
        pKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::NodeLeak, v, 0u, 0u, 0u});
        // The first emission can create the channel. Its moved-in balance
        // must already have space for both subsequent emissions.
        if (preLoss.isPositive()) preLoss.reserveWords(loss.wordCount());
        else if (winLoss.isPositive()) winLoss.reserveWords(loss.wordCount());
        else if (credit.leak.isPositive()) credit.leak.reserveWords(loss.wordCount());
    }
    const bool spill = pulseSpill.isPositive();
    if (pKey || spill) {
        const bool newLeak = reserveUnhandled(m, loss, pKey);
        if (spill) {
            loss.add(pulseSpill);
            ledger[m].unhandled.reserveSum(loss);
        }
        reserveChannelSlots(static_cast<size_t>(newLeak) + static_cast<size_t>(spill));
    }

    // All fallible work precedes the first decay and its observable callbacks.
    const auto& loc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
    auto decay = [&](ExactScalar& delta, double duration) noexcept {
        debitLeak(v, delta);
        emitUnhandled(m, duration, std::move(delta), loc, pKey);
    };
    decay(preLoss, dt1);
    if (!fixed) nodeRemDecayDt[v] = std::min(nodeRemDecayDt[v], arrival);
    if (prefix) pendingTokens.front() = std::move(*prefix);
    if (companion) pendingTokens[1] = std::move(*companion);
    decay(winLoss, dt2);
    if (fixed) {
        fixedBeforeDecay[v].clear();
        fixedBeforeDecayDt[v] = 0.0;
    } else {
        // When `nodeRemDecayDt[v] == arrival`, `remAfter` equals `arrival - windowDecay`
        // without binary64 cancellation (preserving sub-ULP suffixes like `2^-60` in Round8).
        // When a carried event already advanced the clock past `arrival` (`nodeRemDecayDt[v] < arrival`),
        // deduct exact spent `dt2` directly (matching `Step.lean:2656, 2660`: T3-R28-M1).
        nodeRemDecayDt[v] = (nodeRemDecayDt[v] == arrival && remAfter < arrival)
            ? std::min(nodeRemDecayDt[v], remAfter)
            : clampNonneg(nodeRemDecayDt[v] - dt2);
    }
    accumulateHeadToNodePrestaged(kept, std::move(credit.leak), std::move(credit.batch),
                                  std::move(credit.retained), pKey, scratchViews);
    if (companion)
        accumulateHeadToNodePrestaged(otherKept, std::move(other.leak), std::move(other.batch),
                                      std::move(other.retained), pKey, scratchViews);
}

void OgmrRunImpl::accumulateHeadToNodePrestaged(
    const ExactScalar& keptAmt, ExactScalar&& leakAmt,
    CoreVec<WeightedLocus>&& inc1,
    CoreVec<WeightedLocus>&& incKeep,
    std::optional<uint32_t> preLeakKey,
    CoreVec<OgmrLocusMergeEntry>& scratchViews) noexcept {
    if (pendingTokens.empty()) return;
    const auto& head = pendingTokens.front();
    const uint32_t v = head.targetNode;
    const uint32_t m0 = graph->nodes[v].measureIdx;
    const auto oldWeight = nodeAcc[v].toScaledPos();
    const bool hadAmount = nodeAcc[v].isPositive();

    // Exact Lean callback order (Step.lean:548): batchLoc -> emitUnhandled(NodeLeak) -> mergeLoci(nodeAcc + keptAmt).
    // All containers & scratchViews are pre-allocated by caller, so this entire commit is strictly noexcept!
    AlignedLocusBuf batchLoc(alloc);
    if (leakAmt.isPositive() || !(hadAmount && keptAmt.isPositive())) {
        batchLoc = resolvePoolLocus(head.locus, nullptr, ScaledPos::zero(), inc1, &scratchViews);
    } else {
        batchLoc = head.locus;
    }

    const double tokRemDt = head.effSpan();
    if (head.creditsClean() && keptAmt.isPositive()) nodeCleanAcc[v].addNoAlloc(keptAmt);
    mergeRejections(nodeZeroRejected[v], head.zeroRejected, hadAmount, keptAmt.isPositive());
    pendingTokens.erase(pendingTokens.begin());
    nodeAcc[v].addNoAlloc(keptAmt);

    if (leakAmt.isPositive()) {
        emitUnhandled(m0, tokRemDt, std::move(leakAmt), batchLoc, preLeakKey);
    }
    if (hadAmount && keptAmt.isPositive()) {
        const AlignedLocusBuf* existPtr = nodeHasLocus[v] ? &nodeLocus[v] : nullptr;
        AlignedLocusBuf nextNodeLoc =
            resolvePoolLocus(batchLoc, existPtr, oldWeight, incKeep, &scratchViews);
        nodeLocus[v] = std::move(nextNodeLoc);
        nodeHasLocus[v] = true;
    } else if (!hadAmount) {
        nodeLocus[v] = std::move(batchLoc);
        nodeHasLocus[v] = true;
    }
}

void OgmrRunImpl::debitLeak(uint32_t v, const ExactScalar& amount) noexcept {
    nodeAcc[v].subNoAlloc(amount);
    if (nodeCleanAcc[v].cmp(nodeAcc[v]) > 0) nodeCleanAcc[v].assignNoAlloc(nodeAcc[v]);
    if (nodeAcc[v].isZero()) nodeZeroRejected[v].clear();
}

void OgmrRunImpl::debitFire(uint32_t v, const ExactScalar& amount) noexcept {
    nodeAcc[v].subNoAlloc(amount);
    nodeAcc[v].clampNonneg();
    nodeCleanAcc[v].subNoAlloc(amount);
    nodeCleanAcc[v].clampNonneg();
    if (nodeAcc[v].isZero()) {
        nodeCleanAcc[v].clear();
        nodeZeroRejected[v].clear();
    }
}

void OgmrRunImpl::leakNode(uint32_t v, const ExactScalar& delta, double dTau, bool isCont) {
    ExactScalar d = delta;
    d.clampNonneg();
    if (d.cmp(nodeAcc[v]) > 0) d = nodeAcc[v];
    if (!d.isPositive()) return;

    const uint32_t m0 = graph->nodes[v].measureIdx;
    const AlignedLocusBuf loc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
    std::optional<uint32_t> pKey;
    if (isCont) {
        pKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::NodeLeak, v, 0u, 0u, 0u});
    }
    reserveChannelSlots(reserveUnhandled(m0, d, pKey));
    nodeAcc[v].reserveRange(d);
    nodeCleanAcc[v].reserveRange(std::min(nodeAcc[v].baseWord(), d.baseWord()), nodeAcc[v].endWord());
    debitLeak(v, d);
    emitUnhandled(m0, dTau, std::move(d), loc, pKey);
}

std::optional<uint32_t> OgmrRunImpl::firstReadyLif() const noexcept {
    std::optional<uint32_t> best;
    double earliest = -1.0;
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        const auto& cn = graph->nodes[v];
        if (cn.kind != CoreNodeKind::Lif || !(cn.threshold > 0.0) || nodeAcc[v].cmp(cn.threshold) < 0) continue;
        const double rem = nodeFireRemDt[v] >= 0.0 ? nodeFireRemDt[v] : activeTickDt;
        if (rem > earliest) {
            earliest = rem;
            best = v;
        }
    }
    return best;
}

bool OgmrRunImpl::hasReadyLifNode() const noexcept {
    return firstReadyLif().has_value();
}

void OgmrRunImpl::decayAllNodes(double dTau) {
    if (!(dTau > 0.0)) return;
    const double qEps = clampNonneg(quantumEpsilon);
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        const double effDt = clampNonneg(nodeRemDecayDt[v]);
        if (!(effDt > 0.0) && stepMode != OGMR_STEP_MODE_EXACT_SUBSTEP) continue;
        const auto& cn = graph->nodes[v];
        if (cn.kind != CoreNodeKind::Lif) continue;
        const ExactScalar& curA = nodeAcc[v];
        if (cn.leak > 0.0 && curA.isPositive() && curA.cmp(cn.threshold) < 0) {
            const ExactScalar rawDelta = computeLifDecayLoss(curA, cn.leak, effDt);
            ExactScalar rem = curA;
            rem.sub(rawDelta);
            rem.clampNonneg();
            const bool upLive = upstreamLiveFor(v);
            const bool belowQuantum = qEps > 0.0 &&
                isBelowQuantumCutoff(rem, qEps, ExactScalar(cn.threshold), alloc);
            const ExactScalar delta = (!upLive && belowQuantum) ? curA : rawDelta;
            // FIXED applies decay before resolving streams. Preserve the
            // undecayed charge for the first combined update of this tick.
            if (stepMode == OGMR_STEP_MODE_FIXED) {
                fixedBeforeDecay[v] = curA;
                fixedBeforeDecayDt[v] = effDt;
            }
            leakNode(v, delta, effDt, true);
        }
        nodeRemDecayDt[v] = 0.0;
    }
}

bool OgmrRunImpl::hasUpstreamReadyStage2(const CoreVec<uint32_t>& steppedEdges, uint32_t v) const noexcept {
    // T1-H2: check ALL ready unstepped Stage-2 IntBufs / OutChs that can reach LIF node `v`
    // (including same-SCC ready pipes), matching Step.lean so simultaneous direct + piped input always coalesces!
    for (const auto& b : intBufs) {
        if (!b.q.isPositive() || !(b.availDt > 0.0)) continue;
        if (std::find(steppedEdges.begin(), steppedEdges.end(), b.edgeId) != steppedEdges.end()) continue;
        if (coreReach(*graph, b.targetNode, v)) return true;
    }
    for (const auto& c : outChannels) {
        if (c.closed || c.steppedThisTick || !c.q.isPositive()) continue;
        const bool isInf = isInfPositive(c.effB);
        const bool ready = isInf || (c.availDt > 0.0 && c.effB != 0.0);
        if (!ready) continue;
        if (coreReach(*graph, c.nodeIdx, v)) {
            return true;
        }
    }
    for (const auto& t : pendingTokens) {
        if (graph->nodes[t.targetNode].kind == CoreNodeKind::WorldOut &&
            coreReach(*graph, t.targetNode, v)) return true;
    }
    return false;
}

bool OgmrRunImpl::isDeferredExactLifToken(const CoreVec<uint32_t>& steppedEdges,
                                          const RuntimeToken& tok) const noexcept {
    const auto& nd = graph->nodes[tok.targetNode];
    if (tok.measureIdx != nd.measureIdx) return false;
    if (nd.kind != CoreNodeKind::Lif) return false;
    return hasUpstreamReadyStage2(steppedEdges, tok.targetNode);
}

bool OgmrRunImpl::hasStrictUpstreamPendingTok(const RuntimeToken& tok) const noexcept {
    const auto& nd = graph->nodes[tok.targetNode];
    if (tok.measureIdx != nd.measureIdx) return false;
    if (nd.kind != CoreNodeKind::Lif) return false;
    for (const auto& other : pendingTokens) {
        if (coreReach(*graph, other.targetNode, tok.targetNode) &&
            !coreReach(*graph, tok.targetNode, other.targetNode)) {
            return true;
        }
    }
    return false;
}

double OgmrRunImpl::findNextLifRemDt(uint32_t v, uint32_t m, double curRemDt) const noexcept {
    double best = 0.0;
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& x = pendingTokens[i];
        if (x.targetNode != v || x.measureIdx != m) continue;
        const double boundary = x.isContinuous && x.remDt == curRemDt
            ? x.effEndRemDt() : x.remDt;
        if (boundary > best && boundary < curRemDt) best = boundary;
    }
    return best;
}

void OgmrRunImpl::promotePassThrough() noexcept {
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& t = pendingTokens[i];
        const auto& nd = graph->nodes[t.targetNode];
        if (t.measureIdx != nd.measureIdx || nd.kind == CoreNodeKind::Router) {
            if (i > 0) {
                std::rotate(pendingTokens.begin(),
                            pendingTokens.begin() + static_cast<ptrdiff_t>(i),
                            pendingTokens.begin() + static_cast<ptrdiff_t>(i) + 1);
            }
            return;
        }
    }
}

std::optional<OgmrRunImpl::LifNextEvent> OgmrRunImpl::lifNextEventOpt(
    const RuntimeToken& tok, double tickDt) const {
    const uint32_t v = tok.targetNode, m = tok.measureIdx;
    const auto& nd = graph->nodes[v];
    if (nd.kind != CoreNodeKind::Lif || m != nd.measureIdx || !(nd.threshold > 0.0)) return std::nullopt;
    auto ratOfNonneg = [&](double x) {
        return x > 0.0 ? ExactPosRat::fromPositiveDouble(alloc, x) : ExactPosRat::zero(alloc);
    };
    double rem = tok.remDt;
    for (const auto& x : pendingTokens) {
        if (x.targetNode == v && x.measureIdx == m) rem = std::max(rem, x.remDt);
    }
    if (nodeAcc[v].cmp(nd.threshold) >= 0) return LifNextEvent{rem, 0.0, rem, ratOfNonneg(rem), true, true};
    double minSpan = rem;
    double maxEndRem = 0.0;
    double firstSpan = -1.0;
    double firstEndRem = -1.0;
    bool unequalSupport = false;
    for (const auto& x : pendingTokens) {
        if (x.targetNode != v || x.measureIdx != m || x.remDt != rem) continue;
        if (!x.isContinuous) return LifNextEvent{rem, 0.0, rem, ratOfNonneg(rem), true, true};
        const double sp = x.effSpan(), er = x.effEndRemDt();
        if (firstSpan < 0.0) {
            firstSpan = sp;
            firstEndRem = er;
        } else {
            unequalSupport |= sp != firstSpan || er != firstEndRem;
        }
        minSpan = std::min(minSpan, sp);
        maxEndRem = std::max(maxEndRem, er);
    }
    const double next = findNextLifRemDt(v, m, rem);
    const double laterStart = unequalSupport ? findLaterLifRemDt(pendingTokens, v, m, rem) : 0.0;
    const bool cutByLater = unequalSupport && laterStart > maxEndRem;
    const double width = cutByLater ? std::min(minSpan, clampNonneg(rem - laterStart)) : minSpan;
    const double cutEnd = cutByLater ? laterStart : (maxEndRem > 0.0 && maxEndRem < rem ? maxEndRem : -1.0);
    const double endRem = cutByLater ? laterStart : maxEndRem;
    ExactScalar stream(alloc);
    LifPrefixes prefixes(alloc, lifPrefixPrecision(pendingTokens, v, m, rem));
    if (width > 0.0) {
        for (const auto& x : pendingTokens) {
            if (x.targetNode != v || x.measureIdx != m || x.remDt != rem) continue;
            if (x.effSpan() > width || (cutEnd > 0.0 && x.effEndRemDt() < cutEnd))
                prefixes.include(x, width, cutEnd);
            else stream.add(x.amount);
        }
        stream.add(prefixes.total());
    }
    const auto window = evaluateWindow(nodeAcc[v], stream, nd.threshold, nd.leak, tickDt,
                                       nodeRemDecayDt[v], rem, width, endRem, next, true);
    if (window.crossing) {
        // Compute exact rational remaining time for zero-leak crossings so simultaneous
        // mathematical ties (e.g. 1/3 vs 1/3 across different spans) always preserve
        // upstream tie-break priority (Step.lean:3279, 3287: T3-R33-M4).
        ExactPosRat exactRem = ratOfNonneg(*window.crossing);
        if (nd.leak <= 0.0) {
            if (auto tauRat = exactZeroLeakCrossingSpan(pendingTokens, v, m, rem,
                                                        nodeAcc[v], nd.threshold, alloc)) {
                exactRem = pipeDifference(ratOfNonneg(rem), *tauRat);
            }
        }
        return LifNextEvent{*window.crossing, window.tau, rem, std::move(exactRem), true, false};
    }
    if (next > 0.0) return LifNextEvent{next, 0.0, rem, ratOfNonneg(next), false, false};
    return std::nullopt;
}

void OgmrRunImpl::promoteEarliestLifEvent(const CoreVec<uint32_t>* deferred, double tickDt) {
    if (pendingTokens.size() < 2) return;
    const auto& head = pendingTokens.front();
    const auto& nd = graph->nodes[head.targetNode];
    if (nd.kind != CoreNodeKind::Lif || nd.measureIdx != head.measureIdx ||
        (deferred && isDeferredExactLifToken(*deferred, head))) return;
    size_t best = 0;
    std::optional<ExactPosRat> latestRem;
    bool independent = false, direct = false;
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& t = pendingTokens[i];
        if (deferred && isDeferredExactLifToken(*deferred, t)) continue;
        const auto event = lifNextEventOpt(t, tickDt);
        if (!event) continue;
        const bool isIndependent = !hasStrictUpstreamPendingTok(t);
        const int cmp = latestRem ? ExactPosRat::cmp(event->exactRem, *latestRem) : 1;
        if (cmp > 0 || (cmp == 0 &&
            (isIndependent != independent ? isIndependent : event->direct && !direct))) {
            latestRem = event->exactRem;
            independent = isIndependent;
            direct = event->direct;
            best = i;
        }
    }
    if (best) std::rotate(pendingTokens.begin(), pendingTokens.begin() + best, pendingTokens.begin() + best + 1);
}

void OgmrRunImpl::promoteEarliestLifWindow(const CoreVec<uint32_t>* deferStepped) noexcept {
    if (stepMode != OGMR_STEP_MODE_EXACT_SUBSTEP || pendingTokens.empty()) return;
    const auto& head = pendingTokens.front();
    if (deferStepped && isDeferredExactLifToken(*deferStepped, head)) return;
    const uint32_t v = head.targetNode;
    const uint32_t m = head.measureIdx;
    const auto& nd = graph->nodes[v];
    if (nd.kind != CoreNodeKind::Lif || m != nd.measureIdx) return;

    double maxRem = head.remDt;
    for (size_t i = 1; i < pendingTokens.size(); ++i) {
        const auto& x = pendingTokens[i];
        if (x.targetNode == v && x.measureIdx == m && x.remDt > maxRem) {
            maxRem = x.remDt;
        }
    }
    bool hasDisc = false;
    for (const auto& x : pendingTokens) {
        if (x.targetNode == v && x.measureIdx == m && x.remDt == maxRem && !x.isContinuous) {
            hasDisc = true;
            break;
        }
    }
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& x = pendingTokens[i];
        if (x.targetNode == v && x.measureIdx == m && x.remDt == maxRem &&
            (!hasDisc || !x.isContinuous)) {
            if (i > 0) {
                std::rotate(pendingTokens.begin(),
                            pendingTokens.begin() + static_cast<ptrdiff_t>(i),
                            pendingTokens.begin() + static_cast<ptrdiff_t>(i) + 1);
            }
            return;
        }
    }
}

void OgmrRunImpl::promoteCascadeReady(const CoreVec<uint32_t>* deferStepped, double tickDt) {
    promotePassThrough();
    if (stepMode != OGMR_STEP_MODE_EXACT_SUBSTEP) return;
    if (deferStepped) {
        for (size_t i = 0; i < pendingTokens.size(); ++i) {
            if (!isDeferredExactLifToken(*deferStepped, pendingTokens[i])) {
                if (i > 0) {
                    std::rotate(pendingTokens.begin(),
                                pendingTokens.begin() + static_cast<ptrdiff_t>(i),
                                pendingTokens.begin() + static_cast<ptrdiff_t>(i) + 1);
                }
                break;
            }
        }
    }
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& tok = pendingTokens[i];
        const bool isDef = (deferStepped != nullptr) && isDeferredExactLifToken(*deferStepped, tok);
        if (!isDef && !hasStrictUpstreamPendingTok(tok)) {
            if (i > 0) {
                std::rotate(pendingTokens.begin(),
                            pendingTokens.begin() + static_cast<ptrdiff_t>(i),
                            pendingTokens.begin() + static_cast<ptrdiff_t>(i) + 1);
            }
            break;
        }
    }
    promoteEarliestLifEvent(deferStepped, tickDt);
    promoteEarliestLifWindow(deferStepped);
}

void OgmrRunImpl::alignLifInputs(CoreVec<RuntimeToken>& aligned, bool forDeferred) const {
    if (pendingTokens.size() < 2) return;
    const auto& head = pendingTokens.front();
    const auto& nd = graph->nodes[head.targetNode];
    if (!head.isContinuous || nd.kind != CoreNodeKind::Lif || head.measureIdx != nd.measureIdx) return;
    const auto sameStart = [&](const RuntimeToken& x) noexcept {
        return x.isContinuous && x.targetNode == head.targetNode &&
               x.measureIdx == head.measureIdx && x.remDt == head.remDt;
    };
    double minSpan = head.effSpan();
    double maxEndRem = head.effEndRemDt();
    size_t siblings = 0;
    bool mixed = false;
    bool unequalSupport = false;
    for (const auto& x : pendingTokens) {
        if (sameStart(x)) {
            const double sp = x.effSpan(), er = x.effEndRemDt();
            unequalSupport |= sp != head.effSpan() || er != head.effEndRemDt();
            minSpan = std::min(minSpan, sp);
            maxEndRem = std::max(maxEndRem, er);
            mixed |= lifBucket(x) != lifBucket(head);
            ++siblings;
        }
    }
    double width = minSpan;
    double cutEnd = (maxEndRem > 0.0 && maxEndRem < head.remDt) ? maxEndRem : -1.0;
    bool cutByLater = false;
    bool mixedExactCross = false;
    std::optional<Rat> exactCrossSpan;
    if (mixed) {
        // Match Step.lean:3378-3405 (`mixedLifEvent` + `alignLifInputs`): cut mixed-history
        // streams (both equal and unequal spans, T3-R31-M1 / T3-R33-M1) at their combined next event.
        const auto ev = lifNextEventOpt(head, activeTickDt);
        // Zero-width mixed event (`clampNonneg(head.remDt - eventRem) == 0`, Step.lean:3345, 3403):
        // covers simultaneous discrete impulses, ready LIFs, AND passive boundaries / earlier-stream
        // events at or above `head.remDt` (T3-R33-M2 / T3-R35-M1), while preserving genuine positive-width
        // crossings of `head` itself whose `remDt - tau` rounds back to `remDt` (T3-R34-M3).
        if (ev) {
            const auto headRemRat = head.remDt > 0.0
                ? ExactPosRat::fromPositiveDouble(alloc, head.remDt) : ExactPosRat::zero(alloc);
            const int evCmp = ExactPosRat::cmp(ev->exactRem, headRemRat);
            const bool subUlpSelfCross = ev->direct && !ev->zeroWidth &&
                ev->startRem == head.remDt && ev->tau > 0.0;
            if (ev->zeroWidth || evCmp > 0 || (evCmp == 0 && !subUlpSelfCross)) return;
        }
        if (ev && ev->rem > maxEndRem && (ev->rem < head.remDt || (ev->direct && ev->rem == head.remDt))) {
            const double safeEvRem = (ev->rem > maxEndRem && ev->rem < head.remDt) ? ev->rem : -1.0;
            if (ev->direct && nd.leak <= 0.0) {
                // Exact rational zero-leak crossing width eliminates 1-ULP overshoot/spurious
                // suffix activations on non-dyadic crossing times such as 3/20 (T3-R32-M2).
                if (auto spanRat = exactZeroLeakCrossingSpan(pendingTokens, head.targetNode, head.measureIdx,
                                                             head.remDt, nodeAcc[head.targetNode],
                                                             nd.threshold, alloc)) {
                    const auto minSpanRat = ExactPosRat::fromPositiveDouble(alloc, minSpan);
                    const double laterStart = findLaterLifRemDt(
                        pendingTokens, head.targetNode, head.measureIdx, head.remDt);
                    const auto remRat = ExactPosRat::fromPositiveDouble(alloc, head.remDt);
                    const auto cutRemRat = pipeDifference(remRat, *spanRat);
                    const bool beforeLater = !(laterStart > maxEndRem) ||
                        Rat::cmp(cutRemRat, ExactPosRat::fromPositiveDouble(alloc, laterStart)) > 0;
                    const double spanD = spanRat->toDouble();
                    if (Rat::cmp(*spanRat, minSpanRat) < 0 && beforeLater && spanD > 0.0 && spanD < width) {
                        exactCrossSpan = std::move(*spanRat);
                        width = spanD;
                        const double cutD = cutRemRat.toDouble();
                        cutEnd = (cutD > maxEndRem && cutD < head.remDt) ? cutD : safeEvRem;
                        mixedExactCross = true;
                    }
                }
            } else if (ev->direct && nd.leak > 0.0 && ev->tau > 0.0 && ev->tau < width) {
                // Preserve the positive-leak solver's accepted upper endpoint `ev->tau` directly
                // rather than reconstructing `head.remDt - ev->rem`, which can lose 1 ULP and
                // drop the aligned crossing back below threshold (T3-R33-M3).
                exactCrossSpan = ExactPosRat::fromPositiveDouble(alloc, ev->tau);
                width = ev->tau;
                cutEnd = safeEvRem;
            }
            if (!mixedExactCross && !exactCrossSpan && safeEvRem > 0.0) {
                const double evSpan = clampNonneg(head.remDt - safeEvRem);
                if (evSpan > 0.0 && evSpan < width) {
                    width = evSpan;
                    cutEnd = safeEvRem;
                    mixedExactCross = ev->direct && nd.leak <= 0.0 && nd.threshold > 0.0;
                }
            }
        }
    } else if (unequalSupport && !forDeferred) {
        const double laterStart = findLaterLifRemDt(pendingTokens, head.targetNode, head.measureIdx, head.remDt);
        // Do not pre-cut at `laterStart` when the aligned streams cross threshold strictly BEFORE
        // `laterStart` (T3-R30-M1): Lean aligns to `minSpan` and splits once at the crossing
        // (`Step.lean:3170, 3399`), keeping the remaining common support as a single interval.
        if (laterStart > maxEndRem) {
            const auto ev = lifNextEventOpt(head, activeTickDt);
            const bool crossesBeforeLater = ev && ev->direct &&
                ExactPosRat::cmp(ev->exactRem, ExactPosRat::fromPositiveDouble(alloc, laterStart)) > 0;
            if (!crossesBeforeLater) {
                cutByLater = true;
                width = std::min(minSpan, clampNonneg(head.remDt - laterStart));
                cutEnd = laterStart;
            }
        }
    }
    const auto needsSplit = [&](const RuntimeToken& x) noexcept {
        return sameStart(x) && (x.effSpan() > width || (cutEnd > 0.0 && x.effEndRemDt() < cutEnd));
    };
    const auto needsSecondCut = [&](const RuntimeToken& x) noexcept {
        return !mixed && cutByLater && maxEndRem > 0.0 && maxEndRem < cutEnd &&
               needsSplit(x) && x.effEndRemDt() < maxEndRem;
    };
    if (!(width > 0.0) || siblings < 2) return;
    size_t splits = 0;
    size_t extraTails = 0;
    for (const auto& x : pendingTokens) {
        if (needsSplit(x)) ++splits;
        if (needsSecondCut(x)) ++extraTails;
    }
    // Keep a rollback copy when different histories must be coalesced independently.
    if (!splits && (forDeferred || !mixed)) return;
    aligned.reserve(checkedAddSize(pendingTokens.size(), checkedAddSize(splits, extraTails)));
    // For same-history intermediate cuts (`cutByLater`), emit `[firsts ++ midTails ++ restQueue]`
    // so the combined common-window suffix precedes all post-`maxEndRem` tails and unrelated
    // intervening tokens in their exact original order (`Step.lean:3405, 3021, 3182`: T3-R35-M2 / T3-R36-M1).
    const bool separateCutByLater = !mixed && cutByLater;
    CoreVec<RuntimeToken> midTails(alloc);
    CoreVec<RuntimeToken> restQueue(alloc);
    if (separateCutByLater) {
        midTails.reserve(splits);
        restQueue.reserve(checkedAddSize(pendingTokens.size() - splits, extraTails));
    }
    LifPrefixes prefixes(alloc, lifPrefixPrecision(pendingTokens, head.targetNode, head.measureIdx, head.remDt));
    CoreVec<ExactScalar> firsts(alloc);
    firsts.reserve(splits);
    std::array<ExactScalar, 3> projected{ExactScalar(alloc), ExactScalar(alloc), ExactScalar(alloc)};
    for (const auto& x : pendingTokens) {
        if (!needsSplit(x)) continue;
        auto& first = firsts.emplace_back(alloc);
        if (exactCrossSpan) prefixes.includeRat(x, *exactCrossSpan, &first);
        else prefixes.include(x, width, cutEnd, &first);
        projected[lifBucket(x)].add(first);
    }
    const auto targets = prefixes.targets();
    auto extra = targets;
    for (size_t i = 0; i < extra.size(); ++i) extra[i].sub(projected[i]);
    // For zero-leak mixed crossings, symmetrically close any tiny floor deficit OR rounding
    // excess onto the bucket prefixes so totalAligned == needed with zero spurious suffix (T3-R31-M1 / T3-R32-M2).
    if (mixedExactCross && nodeAcc[head.targetNode].cmp(nd.threshold) < 0) {
        ExactScalar needed(alloc, nd.threshold);
        needed.sub(nodeAcc[head.targetNode]);
        ExactScalar totalAligned(alloc);
        for (const auto& t : targets) totalAligned.add(t);
        for (const auto& x : pendingTokens) {
            if (sameStart(x) && !needsSplit(x)) totalAligned.add(x.amount);
        }
        const int cmp = totalAligned.cmp(needed);
        if (cmp < 0) {
            needed.sub(totalAligned);
            for (size_t b = 0; b < targets.size() && needed.isPositive(); ++b) {
                auto avail = prefixes.available[b];
                avail.sub(targets[b]);
                avail.clampNonneg();
                if (avail.isPositive()) {
                    const auto add = avail.cmp(needed) < 0 ? avail : needed;
                    extra[b].add(add);
                    needed.sub(add);
                }
            }
        } else if (cmp > 0) {
            totalAligned.sub(needed);
            for (size_t b = 0; b < targets.size() && totalAligned.isPositive(); ++b) {
                if (targets[b].isPositive()) {
                    const auto cut = targets[b].cmp(totalAligned) < 0 ? targets[b] : totalAligned;
                    extra[b].sub(cut);
                    totalAligned.sub(cut);
                }
            }
        }
    }
    size_t split = 0;
    for (const auto& x : pendingTokens) {
        if (!needsSplit(x)) {
            auto& dst = (separateCutByLater && !sameStart(x)) ? restQueue : aligned;
            dst.push_back(x);
            if (sameStart(x)) {
                dst.back().spanDt = width;
                if (cutEnd > 0.0 && dst.back().endRemDt < 0.0) dst.back().endRemDt = cutEnd;
            }
            continue;
        }
        auto& first = firsts[split++];
        correctLifPrefix(first, x.amount, extra[lifBucket(x)]);
        auto second = x.amount;
        second.sub(first);
        if (first.isPositive())
            aligned.push_back(lifPortion(x, std::move(first), x.remDt, width, cutEnd));
        if (second.isPositive()) {
            const double tailRem = cutEnd > 0.0 ? cutEnd : clampNonneg(x.remDt - width);
            double tailSpan = cutEnd > 0.0 ? windowTail(x.remDt, x.effSpan(), x.effEndRemDt(), cutEnd)
                                           : clampNonneg(x.effSpan() - width);
            if (!(tailSpan > 0.0)) tailSpan = clampNonneg(x.effSpan() - width);
            if (!(tailSpan > 0.0) && tailRem > 0.0) tailSpan = std::min(tailRem, std::numeric_limits<double>::denorm_min());
            // When same-history streams are cut at an intermediate event before `maxEndRem`,
            // also split the carried tail at `maxEndRem` so shorter-tick clamping preserves
            // the exact Lean alignment decomposition (Step.lean:3383, 3399, 3182: T3-R29-M1).
            const double midSpan = needsSecondCut(x) ? clampNonneg(tailRem - maxEndRem) : 0.0;
            if (midSpan > 0.0 && midSpan < tailSpan) {
                const auto frac = ExactPosRat::div(ExactPosRat::fromPositiveDouble(alloc, midSpan),
                                                   ExactPosRat::fromPositiveDouble(alloc, tailSpan));
                auto midAmt = ExactScalar::fromPipePrefix(
                    ExactPosRat::mul(second.toExactPosRat(alloc), frac));
                midAmt.clampNonneg();
                if (midAmt.cmp(second) > 0) midAmt = second;
                auto restTail = second;
                restTail.sub(midAmt);
                if (midAmt.isPositive()) {
                    auto& midDst = separateCutByLater ? midTails : aligned;
                    midDst.push_back(lifPortion(x, std::move(midAmt), tailRem, midSpan, maxEndRem));
                }
                if (restTail.isPositive()) {
                    double endSpan = windowTail(tailRem, tailSpan, x.effEndRemDt(), maxEndRem);
                    if (!(endSpan > 0.0)) endSpan = clampNonneg(tailSpan - midSpan);
                    if (!(endSpan > 0.0) && maxEndRem > 0.0)
                        endSpan = std::min(maxEndRem, std::numeric_limits<double>::denorm_min());
                    auto& endDst = separateCutByLater ? restQueue : aligned;
                    endDst.push_back(lifPortion(x, std::move(restTail), maxEndRem, endSpan, x.endRemDt));
                }
            } else {
                auto& tailDst = separateCutByLater ? midTails : aligned;
                tailDst.push_back(lifPortion(x, std::move(second), tailRem, tailSpan, x.endRemDt));
            }
        }
    }
    if (separateCutByLater) {
        // Materialize the same-history common-window suffix as one coalesced token carrying
        // grouped `lociWeights` so any subsequent deferred split preserves Lean's exact
        // `[A6,B12], [A6,B12]` provenance order (`Step.lean:3405, 3021, 3182`: T3-R37-M1).
        if (midTails.size() > 1u) {
            const auto& m0 = midTails.front();
            const bool allMatch = std::all_of(midTails.begin() + 1, midTails.end(), [&](const RuntimeToken& x) noexcept {
                return x.targetNode == m0.targetNode && x.measureIdx == m0.measureIdx &&
                       x.isContinuous == m0.isContinuous && x.cleanCredit == m0.cleanCredit &&
                       x.zeroRejected.empty() == m0.zeroRejected.empty() &&
                       x.remDt == m0.remDt && x.spanDt == m0.spanDt &&
                       x.effEndRemDt() == m0.effEndRemDt();
            });
            if (allMatch) {
                aligned.push_back(coalesceTokenGroup(
                    midTails, [](const RuntimeToken&) noexcept { return true; }, alloc));
            } else {
                for (auto& mt : midTails) aligned.push_back(std::move(mt));
            }
        } else if (!midTails.empty()) {
            aligned.push_back(std::move(midTails.front()));
        }
        for (auto& rq : restQueue) aligned.push_back(std::move(rq));
    }
    assert(std::all_of(extra.begin(), extra.end(), [](const auto& amount) { return amount.isZero(); }));
    if (!aligned.empty() && !sameStart(aligned.front())) {
        const auto it = std::find_if(aligned.begin(), aligned.end(), sameStart);
        if (it != aligned.end()) std::rotate(aligned.begin(), it, it + 1);
    }
}

void OgmrRunImpl::coalesceWithHead(CoreVec<RuntimeToken>* original) {
    if (pendingTokens.size() <= 1u) return;
    CoreVec<RuntimeToken> aligned(alloc);
    if (original) alignLifInputs(aligned);
    // Leave the original queue untouched through all fallible alignment,
    // locus, rejection and exact-amount work. Only the final moves commit.
    auto& inputs = aligned.empty() ? pendingTokens : aligned;
    const uint32_t headTarget   = inputs.front().targetNode;
    const uint32_t headMeasure  = inputs.front().measureIdx;
    const bool     headCont     = inputs.front().isContinuous;
    const double   headRemDt    = inputs.front().remDt;
    const double   headSpanDt   = inputs.front().spanDt;
    const double   headEndRem   = inputs.front().effEndRemDt();
    const uint32_t headSkIdx    = inputs.front().streamKeyIdx;
    const uint32_t headZeroHops = inputs.front().zeroHops;
    const auto& nd = graph->nodes[headTarget];
    if (nd.kind == CoreNodeKind::Router) return;
    // These predicates must survive moving the head into the output queue.
    const bool headUnmarked = inputs.front().zeroRejected.empty();
    const bool headClean = inputs.front().cleanCredit;
    const bool headSelfRej = nd.kind == CoreNodeKind::WorldOut && inputs.front().blockedAt(headTarget);

    auto canCoalesce = [&](const RuntimeToken& t2) noexcept -> bool {
        if (t2.cleanCredit != headClean || t2.zeroRejected.empty() != headUnmarked) return false;
        if (nd.kind == CoreNodeKind::Lif) {
            return t2.targetNode == headTarget &&
                   t2.measureIdx == headMeasure &&
                   t2.isContinuous == headCont &&
                   t2.remDt == headRemDt && t2.spanDt == headSpanDt &&
                   t2.effEndRemDt() == headEndRem;
        }
        if (nd.kind == CoreNodeKind::WorldOut) {
            return headCont && t2.isContinuous &&
                   t2.targetNode == headTarget &&
                   t2.measureIdx == headMeasure &&
                   t2.streamKeyIdx == headSkIdx &&
                   (t2.zeroHops >= graph->nCV) == (headZeroHops >= graph->nCV) &&
                   t2.remDt == headRemDt && t2.spanDt == headSpanDt &&
                   t2.blockedAt(headTarget) == headSelfRej;
        }
        return false;
    };

    bool anyMatch = false;
    for (size_t i = 1; i < inputs.size(); ++i) {
        if (canCoalesce(inputs[i])) {
            anyMatch = true;
            break;
        }
    }
    if (!anyMatch) {
        if (!aligned.empty()) {
            *original = std::move(pendingTokens);
            pendingTokens = std::move(aligned);
        }
        return;
    }

    // Reserve output before coalesceTokenGroup moves from inputs[0] (strong OOM rollback safety).
    CoreVec<RuntimeToken> rest{alloc};
    rest.reserve(inputs.size());
    rest.push_back(coalesceTokenGroup(inputs, canCoalesce, alloc));
    for (size_t i = 1; i < inputs.size(); ++i) {
        if (!canCoalesce(inputs[i])) {
            rest.push_back(std::move(inputs[i]));
        }
    }
    if (!aligned.empty()) *original = std::move(pendingTokens);
    pendingTokens = std::move(rest);
}

void OgmrRunImpl::resolveLifExactStep(uint32_t v, double theta, double gamma,
                                      double tickDt, uint32_t& fuel) {
    const double tRemDt = pendingTokens.front().remDt;
    // Promote and coalesce the complementary group before committing either
    // input. Both groups now have the same start and shortest support span.
    const auto complementary = [&](const RuntimeToken& x) {
        const auto& head = pendingTokens.front();
        return head.isContinuous && x.isContinuous && x.targetNode == v && x.measureIdx == head.measureIdx &&
               x.remDt == tRemDt && x.effSpan() == head.effSpan() &&
               x.effEndRemDt() == head.effEndRemDt() && lifBucket(x) != lifBucket(head);
    };
    auto sibling = std::find_if(pendingTokens.begin() + 1, pendingTokens.end(), complementary);
    const bool mixed = sibling != pendingTokens.end() && tRemDt > 0.0 && theta > 0.0;
    if (mixed) {
        std::rotate(pendingTokens.begin(), sibling, sibling + 1);
        coalesceWithHead();
        std::swap(pendingTokens[0], pendingTokens[1]);
    }
    const auto& token = pendingTokens.front();
    const bool tCont = token.isContinuous;
    // Evaluate the mixed event before splitting either stream. This also
    // preserves a suffix too small for remDt - tau to change the countdown.
    ExactScalar combined(alloc);
    if (mixed) {
        combined = token.amount;
        combined.add(pendingTokens[1].amount);
    }
    const ExactScalar& tAmt = mixed ? combined : token.amount;
    const double span = token.effSpan();
    const double endRem = token.effEndRemDt();
    const auto window = evaluateWindow(nodeAcc[v], tAmt, theta, gamma, tickDt, nodeRemDecayDt[v],
                                       tRemDt, span, endRem, findNextLifRemDt(v, token.measureIdx, tRemDt), tCont);
    const auto& aPre = window.before;

    auto commitSplitAndAccum = [&](const ExactScalar& splitAmtRaw, double splitDur,
                                   double remAfter, bool prestageFirstFire) {
        ExactScalar first = splitAmtRaw;
        first.clampNonneg();
        if (first.cmp(tAmt) > 0) first = tAmt;
        const bool stageFire = prestageFirstFire && fuel > 1u && theta > 0.0;
        const bool stageFireCycleFloor = stageFire && useCycleFloor(*graph, v);
        std::optional<ExactScalar> splitTotal;
        if (stageFireCycleFloor) splitTotal.emplace(first);
        ExactScalar second = tAmt;
        second.sub(first);

        // Cut both histories at the same event. Subtract each group's own
        // prefix to keep its suffix exact across repeated threshold crossings.
        std::optional<RuntimeToken> otherFirst, otherTail;
        auto firstShare = mixed ? proportionalPart(first, token.amount, tAmt) : std::move(first);
        RuntimeToken t1 = lifPortion(token, std::move(firstShare), tRemDt, splitDur, remAfter);
        if (mixed) {
            first.sub(t1.amount);
            otherFirst.emplace(lifPortion(pendingTokens[1], std::move(first), tRemDt, splitDur, remAfter));
        }
        std::optional<RuntimeToken> t2Opt;
        if (second.isPositive()) {
            double tail = clampNonneg(span - splitDur);
            if (!(tail > 0.0) && span > 0.0) {
                tail = std::min(span, ScaledPos::mul(ScaledPos::fromDouble(span),
                    ScaledPos::divPos(second.toScaledPos(), tAmt.toScaledPos())).toDouble());
            }
            if (!(tail > 0.0) && span > 0.0 && remAfter > 0.0) {
                tail = std::min(remAfter, std::numeric_limits<double>::denorm_min());
            }
            auto makeTail = [&](const RuntimeToken& input, const RuntimeToken& prefix,
                                std::optional<RuntimeToken>& suffix) {
                auto balance = input.amount;
                balance.sub(prefix.amount);
                if (balance.isPositive())
                    suffix.emplace(lifPortion(input, std::move(balance), remAfter, tail, input.endRemDt));
            };
            makeTail(token, t1, t2Opt);
            if (mixed) makeTail(pendingTokens[1], *otherFirst, otherTail);
        }

        // One activation belongs to the input. Charge it only after commit.
        uint32_t fireSkIdx = 0u;
        EdgeShares fireAllocs(alloc);
        ExactScalar fireRem(alloc);
        CoreVec<IntBufState> fireSparePools(alloc);
        ZeroVisitPool fireRejections(alloc);
        size_t infCount = 0;
        size_t extraPending = static_cast<size_t>(t2Opt.has_value()) + static_cast<size_t>(otherTail.has_value());
        bool fireUsedContingent = false;
        if (stageFire) {
            fireSkIdx = internStreamKey(StreamKey{StreamKeyKind::LifPulse, v, 0u, 0u});
            const ExactScalar stagedAmount(theta);
            std::optional<ExactScalar> postSrcAcc;
            if (stageFireCycleFloor) {
                postSrcAcc.emplace(aPre);
                const double eff = std::min(splitDur, window.available);
                if (gamma > 0.0 && eff > 0.0) {
                    postSrcAcc->sub(computeLifDecayLoss(aPre, gamma, eff));
                    postSrcAcc->clampNonneg();
                }
                postSrcAcc->add(combinedGain(gamma, splitDur, *splitTotal, aPre, *postSrcAcc, eff));
                postSrcAcc->sub(stagedAmount);
                postSrcAcc->clampNonneg();
            }
            const CycleRoutingCtx fireCycle{
                &nodeAcc, &pendingTokens, remAfter, mixed ? 2u : 1u, nullptr,
                nodeContingentTurn[v], &fireUsedContingent, &intBufs, &outChannels,
                postSrcAcc ? &*postSrcAcc : nullptr, globalContingentTurn, nullptr
            };
            allocateEdgesExact(*graph, v, graph->outEdgeIndices[v], stagedAmount, fireAllocs,
                               fireRem, stageFireCycleFloor, &fireCycle);
            const auto [fInf, finCount] = countInfFinShares(*graph, fireAllocs);
            infCount = fInf;
            extraPending += infCount;
            if (finCount > 0u) {
                intBufs.reserve(checkedAddSize(intBufs.size(), finCount));
                reserveBuffers(*this, fireSparePools, fireAllocs, graph->nodes[v].measureIdx);
            }
        }
        if (extraPending) pendingTokens.reserve(checkedAddSize(pendingTokens.size(), extraPending));
        accumulateHeadToNode(gamma, tRemDt, splitDur, remAfter, &t1, fireRem,
                             stageFire ? &fireRejections : nullptr, infCount, mixed ? &*otherFirst : nullptr);
        if (otherTail) pendingTokens.insert(pendingTokens.begin(), std::move(*otherTail));
        if (t2Opt) pendingTokens.insert(pendingTokens.begin(), std::move(*t2Opt));

        if (theta > 0.0 && nodeAcc[v].cmp(theta) >= 0) {
            if (nodeFireRemDt[v] < 0.0) {
                nodeFireRemDt[v] = remAfter;
            }
            if (stageFire && fuel > 0u) {
                --fuel;
                const uint32_t m0 = graph->nodes[v].measureIdx;
                const ExactScalar fireAmt(theta);
                const AlignedLocusBuf fireLoc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
                const bool emitClean = nodeCleanAcc[v].cmp(fireAmt) >= 0 && fireRejections.empty();
                debitFire(v, fireAmt);
                if (fireUsedContingent) advanceContingentTurn(v, false, false);
                if (nodeAcc[v].cmp(theta) < 0) {
                    nodeFireRemDt[v] = -1.0;
                }
                routeAllocated(m0, fireLoc, false, fireSkIdx, remAfter, fireAllocs,
                               0u, fireAmt, emitClean, &fireRejections, nullptr, &fireSparePools,
                               std::nullopt, nullptr, true);
                emitUnhandled(m0, remAfter, std::move(fireRem), fireLoc, std::nullopt);
            }
        }
    };

    if (tCont && theta > 0.0 && aPre.cmp(theta) < 0 && tRemDt > 0.0 && tAmt.isPositive()) {
        const auto& winAmt = window.amount;
        const double winDt = window.duration;
        if (window.crossing) {
            const double tau0 = window.tau;
            const double remAfter = *window.crossing;

            ExactScalar amt1;
            if (gamma <= 0.0) {
                // Exact zero-leak first split (eliminates 3.9999999999999996 < 4.0 split-miss!)
                amt1 = ExactScalar(theta);
                amt1.sub(aPre);
                amt1.clampNonneg();
                if (amt1.cmp(winAmt) > 0) amt1 = winAmt;
            } else {
                amt1 = evalSplitAmt1(winAmt, tau0, winDt);
                // The bisection predicate uses this same staged split and
                // combined gain. No independent rounded-rate correction.
            }
            commitSplitAndAccum(amt1, tau0, remAfter, /*prestageFirstFire=*/true);
        } else if (mixed || window.next > endRem) {
            const double remAfter = std::max(window.next, endRem);
            commitSplitAndAccum(winAmt, winDt, remAfter, /*prestageFirstFire=*/false);
        } else {
            accumulateHeadToNode(gamma, tRemDt, window.duration, endRem);
            if (theta > 0.0 && nodeAcc[v].cmp(theta) >= 0 && nodeFireRemDt[v] < 0.0) {
                nodeFireRemDt[v] = endRem;
            }
        }
    } else {
        accumulateHeadToNode(gamma, tRemDt, 0.0, tRemDt);
        if (theta > 0.0 && nodeAcc[v].cmp(theta) >= 0 && nodeFireRemDt[v] < 0.0) {
            nodeFireRemDt[v] = tRemDt;
        }
    }
}
