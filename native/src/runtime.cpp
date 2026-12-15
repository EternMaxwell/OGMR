#include "runtime.hpp"

#include <algorithm>
#include <atomic>
#include <cmath>
#include <limits>
#include <numeric>
#include <utility>

struct OgmrRunImpl::StepMatchPrealloc {
    struct StagedSlot {
        uint32_t slotIdx = 0;
        uint32_t slotSkIdx = 0;
        ogmr::detail::AlignedLocusBuf hitLocus;
        ogmr::detail::CoreVec<std::pair<uint32_t, ogmr::detail::ExactScalar>> allocs;
        ogmr::detail::ExactScalar rem;
        uint32_t pKeyIdx = 0;

        explicit StagedSlot(ogmr::detail::AllocState a) noexcept
            : hitLocus(a), allocs(ogmr::detail::CoreAllocator<std::pair<uint32_t, ogmr::detail::ExactScalar>>{a}) {}
    };

    OgmrRunImpl* run = nullptr;
    uint32_t nodeIdx = 0;
    uint32_t channelId = 0;
    uint32_t skIdx = 0;
    size_t matchEdgeCount = 0;
    size_t matchInfEdges = 0;
    size_t matchFinEdges = 0;
    size_t basePending = 0;
    size_t baseIntBufs = 0;
    size_t baseUnhChs = 0;
    size_t baseArenaSlots = 0;
    ogmr::detail::CoreVec<ogmr::detail::ExactScalar>* muMatches = nullptr;
    ogmr::detail::CoreVec<StagedSlot>* stagedMatches = nullptr;
    ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>* allMatchToks = nullptr;
};

namespace ogmr::detail {

namespace {

uintptr_t nextUniqueScopeCookie() noexcept {
    static std::atomic<uint64_t> g_scopeSeq{1u};
    uintptr_t cookie = 0u;
    do {
        const uint64_t seq = g_scopeSeq.fetch_add(1u, std::memory_order_relaxed);
        // 16-byte aligned, strictly non-zero on both 64-bit and 32-bit architectures.
        cookie = static_cast<uintptr_t>(seq << 4);
    } while (cookie == 0u);
    return cookie;
}

struct ActiveOpenFrame {
    uintptr_t cookie = 0;
    bool suspended = false;
    OgmrOpenContextImpl state;
    ActiveOpenFrame* prev = nullptr;

    ActiveOpenFrame(AllocState a, ChannelRole r) noexcept;
    ~ActiveOpenFrame() noexcept;

    ActiveOpenFrame(const ActiveOpenFrame&) = delete;
    ActiveOpenFrame& operator=(const ActiveOpenFrame&) = delete;
};

struct ActiveStepFrame {
    uintptr_t cookie = 0;
    bool suspended = false;
    OgmrStepContextImpl state;
    OgmrRunImpl::StepMatchPrealloc* matchPre = nullptr;
    ActiveStepFrame* prev = nullptr;

    ActiveStepFrame(AllocState a, ChannelRole r, OgmrRunImpl::StepMatchPrealloc* pre = nullptr) noexcept;
    ~ActiveStepFrame() noexcept;

    ActiveStepFrame(const ActiveStepFrame&) = delete;
    ActiveStepFrame& operator=(const ActiveStepFrame&) = delete;
};

struct ActiveMergeFrame {
    uintptr_t cookie = 0;
    bool suspended = false;
    OgmrLocusSinkImpl state;
    ActiveMergeFrame* prev = nullptr;

    explicit ActiveMergeFrame(AllocState a) noexcept;
    ~ActiveMergeFrame() noexcept;

    ActiveMergeFrame(const ActiveMergeFrame&) = delete;
    ActiveMergeFrame& operator=(const ActiveMergeFrame&) = delete;
};

struct ActiveReleaseRunFrame {
    const OgmrRunImpl* run = nullptr;
    ActiveReleaseRunFrame* prev = nullptr;

    explicit ActiveReleaseRunFrame(const OgmrRunImpl* r) noexcept;
    ~ActiveReleaseRunFrame() noexcept;

    ActiveReleaseRunFrame(const ActiveReleaseRunFrame&) = delete;
    ActiveReleaseRunFrame& operator=(const ActiveReleaseRunFrame&) = delete;
};

struct SuspendFlagGuard {
    bool& flag;
    explicit SuspendFlagGuard(bool& f) noexcept : flag(f) { flag = true; }
    ~SuspendFlagGuard() noexcept { flag = false; }
};

thread_local ActiveOpenFrame*       t_openTop    = nullptr;
thread_local ActiveStepFrame*       t_stepTop    = nullptr;
thread_local ActiveMergeFrame*      t_mergeTop   = nullptr;
thread_local ActiveReleaseRunFrame* t_releaseTop = nullptr;

ActiveOpenFrame::ActiveOpenFrame(AllocState a, ChannelRole r) noexcept
    : cookie(nextUniqueScopeCookie()), state(a, r), prev(t_openTop) {
    t_openTop = this;
}

ActiveOpenFrame::~ActiveOpenFrame() noexcept {
    t_openTop = prev;
}

ActiveStepFrame::ActiveStepFrame(AllocState a, ChannelRole r, OgmrRunImpl::StepMatchPrealloc* pre) noexcept
    : cookie(nextUniqueScopeCookie()), state(a, r), matchPre(pre), prev(t_stepTop) {
    t_stepTop = this;
}

ActiveStepFrame::~ActiveStepFrame() noexcept {
    t_stepTop = prev;
}

ActiveMergeFrame::ActiveMergeFrame(AllocState a) noexcept
    : cookie(nextUniqueScopeCookie()), state(a), prev(t_mergeTop) {
    t_mergeTop = this;
}

ActiveMergeFrame::~ActiveMergeFrame() noexcept {
    t_mergeTop = prev;
}

ActiveReleaseRunFrame::ActiveReleaseRunFrame(const OgmrRunImpl* r) noexcept
    : run(r), prev(t_releaseTop) {
    t_releaseTop = this;
}

ActiveReleaseRunFrame::~ActiveReleaseRunFrame() noexcept {
    t_releaseTop = prev;
}

ActiveOpenFrame* findActiveOpenFrame(OgmrOpenContext ctx) noexcept {
    const uintptr_t target = reinterpret_cast<uintptr_t>(ctx);
    for (ActiveOpenFrame* f = t_openTop; f != nullptr; f = f->prev) {
        if (f->cookie == target) return f->suspended ? nullptr : f;
    }
    return nullptr;
}

ActiveStepFrame* findActiveStepFrame(OgmrStepContext ctx) noexcept {
    const uintptr_t target = reinterpret_cast<uintptr_t>(ctx);
    for (ActiveStepFrame* f = t_stepTop; f != nullptr; f = f->prev) {
        if (f->cookie == target) return f->suspended ? nullptr : f;
    }
    return nullptr;
}

ActiveMergeFrame* findActiveMergeFrame(OgmrLocusSink sink) noexcept {
    const uintptr_t target = reinterpret_cast<uintptr_t>(sink);
    for (ActiveMergeFrame* f = t_mergeTop; f != nullptr; f = f->prev) {
        if (f->cookie == target) return f->suspended ? nullptr : f;
    }
    return nullptr;
}

} // namespace

OgmrStatus scopedOpenSetLocus(OgmrOpenContext ctx, OgmrBytesView locus) noexcept {
    if (!ctx) return OGMR_STATUS_INVALID_ARGUMENT;
    ActiveOpenFrame* frame = findActiveOpenFrame(ctx);
    if (!frame || frame->state.role == ChannelRole::OutNone) {
        return OGMR_STATUS_INVALID_STATE;
    }
    if (!isValidBytesView(locus)) return OGMR_STATUS_INVALID_ARGUMENT;
    SuspendFlagGuard sg(frame->suspended);
    try {
        frame->state.newLocus.assign(locus);
        frame->state.hasNewLocus = true;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

OgmrStatus scopedOpenClose(OgmrOpenContext ctx) noexcept {
    if (!ctx) return OGMR_STATUS_INVALID_ARGUMENT;
    ActiveOpenFrame* frame = findActiveOpenFrame(ctx);
    if (!frame || frame->state.role == ChannelRole::OutNone) {
        return OGMR_STATUS_INVALID_STATE;
    }
    frame->state.shouldClose = true;
    return OGMR_STATUS_OK;
}

OgmrStatus scopedStepSetLocus(OgmrStepContext ctx, OgmrBytesView locus) noexcept {
    if (!ctx) return OGMR_STATUS_INVALID_ARGUMENT;
    ActiveStepFrame* frame = findActiveStepFrame(ctx);
    if (!frame || frame->state.role == ChannelRole::OutNone) {
        return OGMR_STATUS_INVALID_STATE;
    }
    if (!isValidBytesView(locus)) return OGMR_STATUS_INVALID_ARGUMENT;
    SuspendFlagGuard sg(frame->suspended);
    try {
        frame->state.newLocus.assign(locus);
        frame->state.hasNewLocus = true;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

OgmrStatus scopedStepAddMatch(OgmrStepContext ctx, OgmrBytesView hitLocus, double gain) noexcept {
    if (!ctx) return OGMR_STATUS_INVALID_ARGUMENT;
    ActiveStepFrame* frame = findActiveStepFrame(ctx);
    if (!frame || frame->state.role != ChannelRole::OutConcept) {
        return OGMR_STATUS_INVALID_STATE;
    }
    if (!isValidBytesView(hitLocus) || !std::isfinite(gain) || gain < 0.0) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    SuspendFlagGuard sg(frame->suspended);
    try {
        const uint32_t slot = static_cast<uint32_t>(frame->state.matches.size());
        MatchReportItem item(frame->state.alloc, hitLocus, gain);
        frame->state.matches.reserve(static_cast<size_t>(slot) + 1u);

        if (OgmrRunImpl::StepMatchPrealloc* pre = frame->matchPre) {
            const size_t nextM = static_cast<size_t>(slot) + 1u;
            OgmrRunImpl::StepMatchPrealloc::StagedSlot sm(frame->state.alloc);
            sm.slotIdx = slot;
            sm.allocs.reserve(pre->matchEdgeCount);
            sm.slotSkIdx = pre->run->internStreamKey(
                StreamKey{StreamKeyKind::MatchSlot, pre->channelId, slot, pre->skIdx});
            sm.pKeyIdx = pre->run->internUnhandledKey(
                UnhandledKey{UnhandledKeyKind::MatchSpill, pre->nodeIdx, slot, 0u, pre->skIdx});

            pre->muMatches->reserve(nextM);
            pre->stagedMatches->reserve(nextM);
            if (pre->matchInfEdges > 0u) {
                pre->allMatchToks->reserve(nextM * pre->matchInfEdges);
                pre->run->pendingTokens.reserve(pre->basePending + nextM * pre->matchInfEdges);
            }
            if (pre->matchFinEdges > 0u) {
                pre->run->intBufs.reserve(pre->baseIntBufs + nextM * pre->matchFinEdges);
            }
            pre->run->unhandledChs.reserve(pre->baseUnhChs + nextM);
            pre->run->channelArena.reserve(pre->baseArenaSlots + nextM);

            // Commit atomically (100% noexcept after all reservations succeed!)
            pre->stagedMatches->push_back(std::move(sm));
        }

        frame->state.matches.push_back(std::move(item));
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

OgmrStatus scopedStepClose(OgmrStepContext ctx) noexcept {
    if (!ctx) return OGMR_STATUS_INVALID_ARGUMENT;
    ActiveStepFrame* frame = findActiveStepFrame(ctx);
    if (!frame || frame->state.role == ChannelRole::OutNone) {
        return OGMR_STATUS_INVALID_STATE;
    }
    frame->state.shouldClose = true;
    return OGMR_STATUS_OK;
}

OgmrStatus scopedLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus) noexcept {
    if (!sink) return OGMR_STATUS_INVALID_ARGUMENT;
    ActiveMergeFrame* frame = findActiveMergeFrame(sink);
    if (!frame) return OGMR_STATUS_INVALID_STATE;
    if (!isValidBytesView(locus)) return OGMR_STATUS_INVALID_ARGUMENT;
    SuspendFlagGuard sg(frame->suspended);
    try {
        frame->state.written.assign(locus);
        frame->state.hasWritten = true;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

bool isRunInRelease(const OgmrRunImpl* run) noexcept {
    for (ActiveReleaseRunFrame* f = t_releaseTop; f != nullptr; f = f->prev) {
        if (f->run == run) return true;
    }
    return false;
}

void releaseRunGuarded(OgmrRunImpl* run) noexcept {
    if (!run || isRunInRelease(run) || run->activeCallbackDepth > 0u) return;
    ActiveReleaseRunFrame relFrame(run);
    ++run->activeCallbackDepth;
    AllocState a = run->alloc;
    a.destroy(run);
}

} // namespace ogmr::detail

namespace {

using namespace ogmr::detail;

inline double clampFiniteWeight(const ExactScalar& x) noexcept {
    const double kMaxD = std::numeric_limits<double>::max();
    if (!x.isPositive()) return 0.0;
    const double d = x.toDouble();
    return std::isfinite(d) ? d : kMaxD;
}

inline double clampFiniteBudget(const ExactScalar& x) noexcept {
    const double kMaxD = std::numeric_limits<double>::max();
    if (!x.isPositive()) return 0.0;
    const double d = x.toDouble();
    return std::isfinite(d) ? d : kMaxD;
}

// Analytical IEEE-754 exponential LIF decay factors (SPEC-1):
// Computes beta(gamma * dt) * amt = ((1 - exp(-gamma*dt)) / (gamma*dt)) * amt via ScaledPos
// so huge gamma*dt (e.g. gamma=2, dt=1e308, amt=1e308 -> 0.5) never underflows beta to 0 before multiplying!
ExactScalar evalLifInflowGain(double gamma, double dt, const ExactScalar& amt) noexcept {
    if (!amt.isPositive()) return ExactScalar{};
    if (!(gamma > 0.0) || !(dt > 0.0)) return amt;
    const ScaledPos x = ScaledPos::mul(ScaledPos::fromDouble(gamma), ScaledPos::fromDouble(dt));
    if (x.isZero()) return amt;
    const ScaledPos amtS = amt.toScaledPos();
    ScaledPos gainS = ScaledPos::zero();
    if (ScaledPos::cmp(x, ScaledPos::fromDouble(745.0)) >= 0) {
        // exp(-x) == 0 to >1074 bits -> beta(x) = 1/x -> beta(x) * amt = amt / x
        gainS = ScaledPos::divPos(amtS, x);
    } else {
        const double xd = x.toDouble();
        double beta = 1.0;
        if (xd < 1e-6) {
            beta = 1.0 - xd * (0.5 - xd * ((1.0 / 6.0) - xd / 24.0));
        } else {
            beta = -std::expm1(-xd) / xd;
        }
        beta = clampFinite(beta, 0.0, 1.0);
        gainS = ScaledPos::mul(amtS, ScaledPos::fromDouble(beta));
    }
    ExactScalar out = ExactScalar::fromScaledPos(gainS);
    if (!out.isFinite() || out.cmp(amt) > 0) out = amt;
    return out;
}

ExactScalar computeLifDecayLoss(const ExactScalar& curA, double gamma, double dt) noexcept {
    if (!curA.isPositive() || !(gamma > 0.0) || !(dt > 0.0)) return ExactScalar{};
    const ScaledPos x = ScaledPos::mul(ScaledPos::fromDouble(gamma), ScaledPos::fromDouble(dt));
    if (x.isZero()) return ExactScalar{};

    // Full Kulisch dynamic range [2^-1088, 2^1087]:
    //  - x > 1600: exp(-x) < 2^-2308 -> curA * exp(-x) < 2^-1221 << 2^-1089 -> exact full decay
    //  - 1 < x <= 1600: compute rem = curA * exp(-x) via Cody-Waite ScaledPos::expNeg(x) and loss = curA - rem
    //    so EVERY x in (1, 1600] (including x = 40 and x = 745) retains 53-bit residual accuracy with <= 1 bit cancellation!
    //  - 2^-54 <= x <= 1: -expm1(-x) avoids cancellation near 0 while keeping rem >= 0.368 * curA
    //  - x < 2^-54 (including gamma*dt = 1e-400 where x.toDouble() == 0!): 1 - exp(-x) == x to >53 bits!
    static const ScaledPos kHugeX = ScaledPos::fromDouble(1600.0);
    static const ScaledPos kMidX  = ScaledPos::fromDouble(1.0);
    static const ScaledPos kTinyX = ScaledPos::fromDouble(std::ldexp(1.0, -54));

    if (ScaledPos::cmp(x, kHugeX) > 0) {
        return curA;
    }

    ExactScalar d;
    if (ScaledPos::cmp(x, kMidX) > 0) {
        const ScaledPos remS = ScaledPos::mul(curA.toScaledPos(), ScaledPos::expNeg(x.toDouble()));
        const ExactScalar rem = ExactScalar::fromScaledPos(remS);
        d = curA;
        if (rem.isFinite() && rem.isPositive()) {
            d.sub(rem);
            d.clampNonneg();
        }
    } else if (ScaledPos::cmp(x, kTinyX) < 0) {
        const ScaledPos lossS = ScaledPos::mul(curA.toScaledPos(), x);
        d = ExactScalar::fromScaledPos(lossS);
    } else {
        const double lossFrac = clampFinite(-std::expm1(-x.toDouble()), 0.0, 1.0);
        const ScaledPos lossS = ScaledPos::mul(curA.toScaledPos(), ScaledPos::fromDouble(lossFrac));
        d = ExactScalar::fromScaledPos(lossS);
    }

    if (!d.isFinite()) d = curA;
    if (d.isZero() && curA.isPositive()) {
        // Sub-Kulisch progress guard (1 Kulisch LSB = 2^-1088, 16384x finer than denorm_min):
        // guarantees finite-step decay progress without prematurely wiping out denorm_min!
        d = ExactScalar::smallestPositive();
    }
    if (d.cmp(curA) > 0) d = curA;
    return d;
}

ExactScalar evalSplitAmt1(const ExactScalar& amt, double tau, double dTau) noexcept {
    if (!amt.isPositive() || !(tau > 0.0) || !(dTau > 0.0)) return ExactScalar{};
    if (tau >= dTau) return amt;
    // Compute (amt / dTau) * tau via ScaledPos so tau = 0.35, dTau = 1e308 never underflows tau / dTau!
    const ScaledPos rate = ScaledPos::divPos(amt.toScaledPos(), ScaledPos::fromDouble(dTau));
    const ScaledPos partS = ScaledPos::mul(rate, ScaledPos::fromDouble(tau));
    ExactScalar out = ExactScalar::fromScaledPos(partS);
    if (!out.isFinite() || out.cmp(amt) > 0) out = amt;
    return out;
}

ExactScalar sliceQtyExact(const ExactScalar& q, double dt, double bw) noexcept {
    if (!q.isPositive()) return ExactScalar{};
    if (std::isinf(bw) && bw > 0.0) return q;
    if (!(bw > 0.0) || !(dt > 0.0)) return ExactScalar{};
    const ScaledPos capS = ScaledPos::mul(ScaledPos::fromDouble(bw), ScaledPos::fromDouble(dt));
    if (capS.isInf) return q;
    const ExactScalar cap = ExactScalar::fromScaledPos(capS);
    if (!cap.isFinite() || q.cmp(cap) <= 0) return q;
    return cap;
}

// Analytical + geometric/arithmetic bracketed solver for EXACT_SUBSTEP LIF crossing tau0 in [0, dTau].
// Accurate to 1 ULP even across extreme scales (e.g. dTau = 1e308, gamma = 2, amt = 1e308 -> tau0 = ln(2)/2).
double bisectLifCrossing(double availDecay, double theta, double gamma,
                         const ExactScalar& a0, const ExactScalar& amt, double dTau) noexcept {
    if (!(dTau > 0.0) || !amt.isPositive()) return 0.0;
    if (gamma <= 0.0) {
        ExactScalar need(theta);
        need.sub(a0);
        need.clampNonneg();
        const ScaledPos ratioS = ScaledPos::divPos(need.toScaledPos(), amt.toScaledPos());
        const ScaledPos tauS = ScaledPos::mul(ScaledPos::fromDouble(dTau), ratioS);
        return tauS.fitsFiniteDouble() ? clampFinite(tauS.toDouble(), 0.0, dTau) : dTau;
    }

    auto evalAt = [&](double tau) noexcept -> ExactScalar {
        const double dTauEff = std::min(clampNonneg(tau), clampNonneg(availDecay));
        ExactScalar aAfter = a0;
        if (dTauEff > 0.0) {
            aAfter.sub(computeLifDecayLoss(a0, gamma, dTauEff));
            aAfter.clampNonneg();
        }
        const ExactScalar amt1 = evalSplitAmt1(amt, tau, dTau);
        aAfter.add(evalLifInflowGain(gamma, tau, amt1));
        return aAfter;
    };

    double lo = 0.0;
    double hi = dTau;

    // Tighten [lo, hi] immediately around the exact analytical exponential crossing time
    auto probe = [&](double t) noexcept {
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
    auto solveExpRoot = [&](const ExactScalar& baseA) noexcept -> double {
        ExactScalar num(theta);
        num.sub(baseA);
        num.clampNonneg();
        if (num.isZero()) return 0.0;
        // denom = steady - baseA (when tau <= availDecay) or steady (when baseA is fixed)
        ScaledPos denS = steady;
        if (hi <= tCap && baseA.isPositive()) {
            const ExactScalar steadyE = ExactScalar::fromScaledPos(steady);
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

// Exact conservation-preserving sub-Markovian edge allocation matching `allocateEdges` in State.lean.
// Uses direct per-edge ScaledPos shares + largest-share residual absorption so:
//  - zero-weight edges ALWAYS receive 0,
//  - tiny positive shares (e.g. [1 - 2^-53, 2^-54, 2^-54]) are NEVER erased by cumulative prefix saturation,
//  - sum(shares) + outRem == amt holds to 0 bits in Kulisch ExactScalar (and outRem == 0 whenever W >= 1).
void allocateEdgesExact(const OgmrGraphImpl& g, const CoreVec<uint32_t>& edgeIndices,
                        const ExactScalar& amt,
                        CoreVec<std::pair<uint32_t, ExactScalar>>& outAllocs,
                        ExactScalar& outRem) {
    outAllocs.clear();
    outAllocs.reserve(edgeIndices.size());
    outRem.clear();
    if (!amt.isPositive()) {
        for (uint32_t ei : edgeIndices) {
            outAllocs.emplace_back(ei, ExactScalar{});
        }
        return;
    }

    ExactScalar W;
    size_t maxWeightIdx = edgeIndices.size();
    double maxWeight = 0.0;
    for (size_t i = 0; i < edgeIndices.size(); ++i) {
        const double wi = clampNonneg(g.edges[edgeIndices[i]].weight);
        if (wi > 0.0) {
            W.add(wi);
            if (maxWeightIdx == edgeIndices.size() || wi > maxWeight) {
                maxWeight = wi;
                maxWeightIdx = i;
            }
        }
    }
    if (maxWeightIdx == edgeIndices.size()) {
        for (uint32_t ei : edgeIndices) {
            outAllocs.emplace_back(ei, ExactScalar{});
        }
        outRem = amt;
        return;
    }

    const ScaledPos amtS = amt.toScaledPos();
    const ScaledPos wS = W.toScaledPos();
    const int cmpOne = W.cmp(1.0);
    const bool normalized = (cmpOne >= 0 && !wS.isZero());
    const bool exactUnitW = (cmpOne == 0);

    ExactScalar totalAlloc;
    for (size_t i = 0; i < edgeIndices.size(); ++i) {
        const uint32_t ei = edgeIndices[i];
        const double wi = clampNonneg(g.edges[ei].weight);
        if (!(wi > 0.0)) {
            outAllocs.emplace_back(ei, ExactScalar{});
            continue;
        }
        const ScaledPos wiS = ScaledPos::fromDouble(wi);
        const ScaledPos fracS = (normalized && !exactUnitW) ? ScaledPos::divPos(wiS, wS) : wiS;
        ExactScalar share = ExactScalar::fromScaledPos(ScaledPos::mul(amtS, fracS));
        if (!share.isFinite() || share.cmp(amt) > 0) share = amt;
        outAllocs.emplace_back(ei, share);
        totalAlloc.add(share);
    }

    size_t bestIdx = maxWeightIdx;
    for (size_t i = 0; i < outAllocs.size(); ++i) {
        if (outAllocs[i].second.cmp(outAllocs[bestIdx].second) > 0) {
            bestIdx = i;
        }
    }

    if (totalAlloc.cmp(amt) > 0) {
        ExactScalar excess = totalAlloc;
        excess.sub(amt);
        excess.clampNonneg();
        // Trim tiny rounding overshoot from largest share first so small positive shares are never erased
        auto trimAt = [&](size_t idx) noexcept {
            if (!excess.isPositive()) return;
            ExactScalar& s = outAllocs[idx].second;
            if (!s.isPositive()) return;
            ExactScalar cut = (s.cmp(excess) >= 0) ? excess : s;
            s.sub(cut);
            s.clampNonneg();
            excess.sub(cut);
            excess.clampNonneg();
            totalAlloc.sub(cut);
            totalAlloc.clampNonneg();
        };
        trimAt(bestIdx);
        for (size_t i = 0; i < outAllocs.size() && excess.isPositive(); ++i) {
            if (i != bestIdx) trimAt(i);
        }
    }

    if (normalized) {
        if (totalAlloc.cmp(amt) < 0) {
            ExactScalar deficit = amt;
            deficit.sub(totalAlloc);
            deficit.clampNonneg();
            outAllocs[bestIdx].second.add(deficit);
        }
        outRem.clear();
    } else {
        outRem = amt;
        outRem.sub(totalAlloc);
        outRem.clampNonneg();
    }
}

CoreVec<WeightedLocus> tokenWeightedLoci(const RuntimeToken& t, double scale, AllocState a) {
    CoreVec<WeightedLocus> out{CoreAllocator<WeightedLocus>{a}};
    const double kMaxD = std::numeric_limits<double>::max();
    if (t.lociWeights.empty()) {
        const double w = clampFinite(scale * clampFiniteWeight(t.amount), 0.0, kMaxD);
        if (w > 0.0) {
            out.emplace_back(a, t.locus, w);
        }
    } else {
        out.reserve(t.lociWeights.size());
        for (const auto& wl : t.lociWeights) {
            const double w = clampFinite(scale * wl.weight, 0.0, kMaxD);
            if (w > 0.0) {
                out.emplace_back(a, wl.locus, w);
            }
        }
    }
    return out;
}

const AlignedLocusBuf& maxWeightLocusRef(const AlignedLocusBuf& fallback,
                                         const CoreVec<WeightedLocus>& entries) noexcept {
    if (entries.empty()) return fallback;
    size_t bestIdx = 0;
    double bestW = entries[0].weight;
    for (size_t i = 1; i < entries.size(); ++i) {
        if (bestW < entries[i].weight) { // strict '<' preserves first tie-break
            bestW = entries[i].weight;
            bestIdx = i;
        }
    }
    return entries[bestIdx].locus;
}

bool coreReach(const OgmrGraphImpl& g, uint32_t u, uint32_t v) noexcept {
    return (u == v) || g.reaches(u, v);
}

uint32_t coreNodeStage2Rank(const OgmrGraphImpl& g, uint32_t v) noexcept {
    return 2u * g.topoRank(v);
}

uint32_t coreEdgeStage2Rank(const OgmrGraphImpl& g, const CoreEdge& ce) noexcept {
    return 2u * g.topoRank(ce.fromNode) + 1u;
}

} // namespace

/* ========================================================================= */
/* OgmrRunImpl Constructor & Public Lifecycle Methods                        */
/* ========================================================================= */

OgmrRunImpl::OgmrRunImpl(AllocState a,
                         IntrusivePtr<OgmrGraphImpl> g,
                         const OgmrAdapter& adp,
                         const OgmrRunDesc* desc,
                         OgmrStepMode validatedStepMode)
    : alloc(a),
      graph(std::move(g)),
      adapter(adp),
      stepMode(validatedStepMode),
      sourceTag(desc ? desc->sourceTag : 0u),
      maxActivationsPerStep(graph->lexicon->context->maxActivationsPerStep),
      quantumEpsilon(graph->lexicon->context->quantumEpsilon),
      initLocus(a),
      channelArena(a),
      streamKeys(CoreAllocator<StreamKey>{a}),
      unhandledKeys(CoreAllocator<UnhandledKey>{a}),
      nodeAcc(graph->nCV, ExactScalar{}, CoreAllocator<ExactScalar>{a}),
      nodeHasLocus(graph->nCV, false, CoreAllocator<bool>{a}),
      nodeLocus(CoreAllocator<AlignedLocusBuf>{a}),
      nodeDecayedDt(graph->nCV, 0.0, CoreAllocator<double>{a}),
      intBufs(CoreAllocator<IntBufState>{a}),
      inChannels(CoreAllocator<InChState>{a}),
      outChannels(CoreAllocator<OutChState>{a}),
      unhandledChs(CoreAllocator<UnhandledChState>{a}),
      pendingTokens(CoreAllocator<RuntimeToken>{a}),
      ledger(graph->lexicon->measures.size(), MeasureLedger{}, CoreAllocator<MeasureLedger>{a}) {
    // Index 0 sentinel in intern tables
    streamKeys.push_back(StreamKey{});
    unhandledKeys.push_back(UnhandledKey{});

    nodeLocus.reserve(graph->nCV);
    for (uint32_t i = 0; i < graph->nCV; ++i) {
        nodeLocus.emplace_back(a);
    }
    if (desc) {
        initLocus.assign(desc->initialLocus);
    }
}

uint32_t OgmrRunImpl::internStreamKey(StreamKey sk) {
    for (uint32_t i = 1; i < static_cast<uint32_t>(streamKeys.size()); ++i) {
        if (streamKeys[i] == sk) return i;
    }
    const uint32_t idx = static_cast<uint32_t>(streamKeys.size());
    streamKeys.push_back(sk);
    return idx;
}

uint32_t OgmrRunImpl::internUnhandledKey(UnhandledKey uk) {
    for (uint32_t i = 1; i < static_cast<uint32_t>(unhandledKeys.size()); ++i) {
        if (unhandledKeys[i] == uk) return i;
    }
    const uint32_t idx = static_cast<uint32_t>(unhandledKeys.size());
    unhandledKeys.push_back(uk);
    return idx;
}

/* ========================================================================= */
/* Guarded Callback Dispatchers (Zero-Aliasing Monotonic Token Cookies)      */
/* ========================================================================= */

void OgmrRunImpl::emitDiagnostic(OgmrDiagnosticCode code, OgmrChannelImpl* ch,
                                 double reported, double clamped) {
    if (!adapter.onDiagnostic) return;
    OgmrDiagnostic diag{};
    diag.code     = code;
    diag.channel  = ch;
    diag.reported = reported;
    diag.clamped  = clamped;
    CallbackGuard guard(*this);
    adapter.onDiagnostic(adapter.userdata, &diag);
}

OgmrRunImpl::OpenReplyLocal OgmrRunImpl::dispatchOpen(
    OgmrChannelImpl* ch, OgmrChannelDirection dir, uint32_t measureIdx,
    OgmrConceptId conceptId, const CoreVec<double>* params,
    double topoB, const AlignedLocusBuf& locus) {
    OgmrChannelOpen info{};
    info.channel           = ch;
    info.direction         = dir;
    info.measureId         = graph->lexicon->measures[measureIdx].id;
    info.conceptId         = conceptId;
    info.paramCount        = (params && !params->empty()) ? static_cast<uint32_t>(params->size()) : 0u;
    info.params            = (params && !params->empty()) ? params->data() : nullptr;
    info.topologyBandwidth = topoB;
    info.locus             = locus.view();
    info.sourceTag         = sourceTag;

    const ChannelRole role = ch->role;
    OpenReplyLocal rep(alloc);
    double rawB = 0.0;
    {
        ActiveOpenFrame frame(alloc, role);
        {
            CallbackGuard guard(*this);
            rawB = adapter.openChannel(
                adapter.userdata, &info, reinterpret_cast<OgmrOpenContext>(frame.cookie));
        }
        if (role != ChannelRole::OutNone) {
            rep.hasNewLocus = frame.state.hasNewLocus;
            if (rep.hasNewLocus) {
                rep.newLocus = std::move(frame.state.newLocus);
            }
            rep.shouldClose = frame.state.shouldClose;
        }
    }

    if (role == ChannelRole::OutNone) {
        rep.effB = std::numeric_limits<double>::infinity();
        rep.hasNewLocus = false;
        rep.shouldClose = false;
        return rep;
    }

    if (std::isnan(rawB) || rawB < 0.0) {
        rep.effB = 0.0;
        emitDiagnostic(OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED, ch, rawB, 0.0);
    } else {
        rep.effB = rawB;
    }
    return rep;
}

OgmrRunImpl::StepReplyLocal OgmrRunImpl::dispatchStep(
    OgmrChannelImpl* ch, OgmrChannelDirection dir, uint32_t measureIdx,
    OgmrConceptId conceptId, const CoreVec<double>* params,
    double dTau, double budget, const AlignedLocusBuf& locus,
    StepMatchPrealloc* matchPre) {
    OgmrChannelStep info{};
    info.channel    = ch;
    info.direction  = dir;
    info.measureId  = graph->lexicon->measures[measureIdx].id;
    info.conceptId  = conceptId;
    info.paramCount = (params && !params->empty()) ? static_cast<uint32_t>(params->size()) : 0u;
    info.params     = (params && !params->empty()) ? params->data() : nullptr;
    info.dTau       = dTau;
    info.budget     = budget;
    info.locus      = locus.view();
    info.sourceTag  = sourceTag;

    const ChannelRole role = ch->role;
    StepReplyLocal rep(alloc);
    {
        ActiveStepFrame frame(alloc, role, matchPre);
        {
            CallbackGuard guard(*this);
            rep.amount = adapter.stepChannel(
                adapter.userdata, &info, reinterpret_cast<OgmrStepContext>(frame.cookie));
        }
        if (role != ChannelRole::OutNone) {
            rep.hasNewLocus = frame.state.hasNewLocus;
            if (rep.hasNewLocus) {
                rep.newLocus = std::move(frame.state.newLocus);
            }
            rep.shouldClose = frame.state.shouldClose;
            rep.matches = std::move(frame.state.matches);
        }
    }
    return rep;
}

void OgmrRunImpl::dispatchClose(
    OgmrChannelImpl* ch, OgmrChannelDirection dir, uint32_t measureIdx,
    OgmrConceptId conceptId, OgmrCloseReason reason,
    const CoreVec<double>* params, const AlignedLocusBuf& locus) {
    ch->isOpen = false;
    OgmrChannelClose info{};
    info.channel    = ch;
    info.direction  = dir;
    info.measureId  = graph->lexicon->measures[measureIdx].id;
    info.conceptId  = conceptId;
    info.reason     = reason;
    info.paramCount = (params && !params->empty()) ? static_cast<uint32_t>(params->size()) : 0u;
    info.params     = (params && !params->empty()) ? params->data() : nullptr;
    info.locus      = locus.view();
    info.sourceTag  = sourceTag;

    CallbackGuard guard(*this);
    adapter.closeChannel(adapter.userdata, &info);
}

AlignedLocusBuf OgmrRunImpl::resolvePoolLocus(const AlignedLocusBuf& fallback,
                                              const AlignedLocusBuf* existingLocus,
                                              double existingWeight,
                                              const CoreVec<WeightedLocus>& incoming) {
    const bool hasExist = (existingLocus != nullptr) && (existingWeight > 0.0);
    size_t posCount = hasExist ? 1u : 0u;
    const AlignedLocusBuf* firstPos = hasExist ? existingLocus : nullptr;
    const AlignedLocusBuf* bestPos  = hasExist ? existingLocus : nullptr;
    double bestW = hasExist ? existingWeight : -1.0;

    for (const auto& wl : incoming) {
        if (wl.weight > 0.0) {
            ++posCount;
            if (!firstPos) firstPos = &wl.locus;
            if (bestW < wl.weight) { // strict '<' preserves first tie-break
                bestW = wl.weight;
                bestPos = &wl.locus;
            }
        }
    }
    if (posCount == 0u) return fallback;
    if (posCount == 1u) return *firstPos;
    const AlignedLocusBuf& defaultMax = bestPos ? *bestPos : fallback;
    if (!adapter.mergeLoci) return defaultMax;

    OgmrLocusMergeEntry stackViews[8];
    CoreVec<OgmrLocusMergeEntry> heapViews{CoreAllocator<OgmrLocusMergeEntry>{alloc}};
    OgmrLocusMergeEntry* viewsPtr = stackViews;
    if (posCount > 8u) {
        heapViews.reserve(posCount);
        if (hasExist) {
            heapViews.push_back(OgmrLocusMergeEntry{existingLocus->view(), existingWeight});
        }
        for (const auto& wl : incoming) {
            if (wl.weight > 0.0) {
                heapViews.push_back(OgmrLocusMergeEntry{wl.locus.view(), wl.weight});
            }
        }
        viewsPtr = heapViews.data();
    } else {
        size_t k = 0;
        if (hasExist) {
            stackViews[k++] = OgmrLocusMergeEntry{existingLocus->view(), existingWeight};
        }
        for (const auto& wl : incoming) {
            if (wl.weight > 0.0) {
                stackViews[k++] = OgmrLocusMergeEntry{wl.locus.view(), wl.weight};
            }
        }
    }

    ActiveMergeFrame frame(alloc);
    OgmrBool accepted = OGMR_FALSE;
    {
        CallbackGuard guard(*this);
        accepted = adapter.mergeLoci(adapter.userdata, static_cast<uint32_t>(posCount),
                                     viewsPtr, reinterpret_cast<OgmrLocusSink>(frame.cookie));
    }
    if (accepted != OGMR_FALSE && frame.state.hasWritten) {
        return std::move(frame.state.written);
    }
    return defaultMax;
}

AlignedLocusBuf OgmrRunImpl::mergeTwoLoci(const AlignedLocusBuf& a, double wa,
                                          const AlignedLocusBuf& b, double wb) noexcept {
    const bool posA = (wa > 0.0);
    const bool posB = (wb > 0.0);
    if (!posA && !posB) return b;
    if (posA && !posB) return a;
    if (!posA && posB) return b;
    const AlignedLocusBuf& defaultMax = (wa < wb) ? b : a; // strict '<' preserves first tie-break
    if (!adapter.mergeLoci) return defaultMax;

    OgmrLocusMergeEntry views[2] = {
        OgmrLocusMergeEntry{a.view(), wa},
        OgmrLocusMergeEntry{b.view(), wb}
    };
    ActiveMergeFrame frame(alloc);
    OgmrBool accepted = OGMR_FALSE;
    {
        CallbackGuard guard(*this);
        accepted = adapter.mergeLoci(adapter.userdata, 2u, views,
                                     reinterpret_cast<OgmrLocusSink>(frame.cookie));
    }
    if (accepted != OGMR_FALSE && frame.state.hasWritten) {
        return std::move(frame.state.written);
    }
    return defaultMax;
}

/* ========================================================================= */
/* Core Invariant-Preserving Primitives                                      */
/* ========================================================================= */

void OgmrRunImpl::emitUnhandled(uint32_t measureIdx, double dTau, const ExactScalar& amt,
                                const AlignedLocusBuf& locus,
                                std::optional<uint32_t> persistKeyIdx) {
    if (!amt.isPositive()) return;
    const double kInf = std::numeric_limits<double>::infinity();
    const double cleanDt = clampNonneg(dTau);

    if (!persistKeyIdx) {
        channelArena.reserve(1u);
        const uint32_t cid = nextChannelId++;
        OgmrChannelImpl* handle = channelArena.allocate(
            this, cid, ChannelRole::OutNone, std::numeric_limits<uint32_t>::max(), false);
        (void)dispatchOpen(handle, OGMR_CHANNEL_DIRECTION_OUT, measureIdx,
                           OGMR_CONCEPT_ID_NONE, nullptr, kInf, locus);
        (void)dispatchStep(handle, OGMR_CHANNEL_DIRECTION_OUT, measureIdx,
                           OGMR_CONCEPT_ID_NONE, nullptr, cleanDt, clampFiniteBudget(amt), locus);
        dispatchClose(handle, OGMR_CHANNEL_DIRECTION_OUT, measureIdx,
                      OGMR_CONCEPT_ID_NONE, OGMR_CLOSE_REASON_DEPLETED, nullptr, locus);
        return;
    }

    const uint32_t keyIdx = *persistKeyIdx;
    for (auto& u : unhandledChs) {
        if (!u.closed && u.keyIdx == keyIdx && u.measureIdx == measureIdx) {
            AlignedLocusBuf nextLoc = u.pendingAmt.isPositive()
                ? mergeTwoLoci(u.locus, clampFiniteWeight(u.pendingAmt), locus, clampFiniteWeight(amt))
                : locus;
            u.locus = std::move(nextLoc);
            u.fedThisTick = true;
            u.pendingAmt.add(amt);
            if (cleanDt > u.pendingDt) u.pendingDt = cleanDt;
            return;
        }
    }

    // Prepare state & reserve capacity BEFORE exposing handle in openChannel (OOM publication safety)
    unhandledChs.reserve(unhandledChs.size() + 1u);
    channelArena.reserve(1u);
    const uint32_t stateIdx = static_cast<uint32_t>(unhandledChs.size());
    UnhandledChState u(alloc);
    u.locus = locus; // noexcept COW copy
    const uint32_t cid = nextChannelId;
    OgmrChannelImpl* handle = channelArena.allocate(
        this, cid, ChannelRole::OutNone, stateIdx, true);
    nextChannelId = cid + 1u;

    u.channelId   = cid;
    u.handle      = handle;
    u.keyIdx      = keyIdx;
    u.measureIdx  = measureIdx;
    u.fedThisTick = true;
    u.closed      = false;
    u.pendingAmt  = amt;
    u.pendingDt   = cleanDt;
    unhandledChs.push_back(std::move(u)); // noexcept (reserved)

    (void)dispatchOpen(handle, OGMR_CHANNEL_DIRECTION_OUT, measureIdx,
                       OGMR_CONCEPT_ID_NONE, nullptr, kInf, unhandledChs[stateIdx].locus);
}

void OgmrRunImpl::injectInflow(uint32_t targetNode, uint32_t measureIdx, double supplied,
                               const AlignedLocusBuf& locus, bool isCont,
                               uint32_t streamKeyIdx, double remDt) {
    RuntimeToken tok(alloc);
    tok.targetNode   = targetNode;
    tok.measureIdx   = measureIdx;
    tok.amount       = ExactScalar(supplied);
    tok.refScale     = ExactScalar(supplied);
    tok.locus        = locus;
    tok.isContinuous = isCont;
    tok.streamKeyIdx = streamKeyIdx;
    tok.remDt        = remDt;
    tok.zeroHops     = 0;
    pendingTokens.reserve(pendingTokens.size() + 1u);
    pendingTokens.insert(pendingTokens.begin(), std::move(tok));
    ledger[measureIdx].inflow.add(supplied);
}

void OgmrRunImpl::convertHeadAlong(const CompiledConvRoute& route, double dTau) {
    if (pendingTokens.empty() || route.edges.empty()) return;
    if (pendingTokens.front().measureIdx != route.edges.front().u) return;

    const size_t nHops = route.edges.size();
    CoreVec<ScaledPos> hopAmts{CoreAllocator<ScaledPos>{alloc}};
    CoreVec<ScaledPos> hopRefs{CoreAllocator<ScaledPos>{alloc}};
    CoreVec<ScaledPos> hopWastes{CoreAllocator<ScaledPos>{alloc}};
    hopAmts.reserve(nHops + 1u);
    hopRefs.reserve(nHops + 1u);
    hopWastes.reserve(nHops);

    const auto& head0 = pendingTokens.front();
    const ExactScalar srcAmt = head0.amount;
    hopAmts.push_back(srcAmt.toScaledPos());
    hopRefs.push_back(head0.refScale.toScaledPos());

    // Carry scaled quantities across all hops so intermediate > DBL_MAX (e.g. DBL_MAX * 2 * 0.25)
    // never becomes +INFINITY when the final destination quantity is representable.
    for (size_t i = 0; i < nHops; ++i) {
        const auto& e = route.edges[i];
        const double rate = clampNonneg(e.rate);
        const double loss = clampFinite(e.loss, 0.0, 1.0);
        hopWastes.push_back(ScaledPos::mul(hopAmts[i], ScaledPos::fromDouble(loss)));
        hopAmts.push_back(ScaledPos::mul(hopAmts[i], ScaledPos::fromDouble(rate)));
        hopRefs.push_back(ScaledPos::mul(hopRefs[i], ScaledPos::fromDouble(rate)));
    }

    const AlignedLocusBuf tokLoc = head0.locus;
    const bool tokCont = head0.isContinuous;
    const uint32_t tokNode = head0.targetNode;
    const uint32_t tokSk = head0.streamKeyIdx;
    const double kMaxD = std::numeric_limits<double>::max();
    const ScaledPos kMaxDS = ScaledPos::fromDouble(kMaxD);
    auto clampScaledToExactMaxD = [&](ScaledPos s) noexcept -> ExactScalar {
        if (ScaledPos::cmp(s, kMaxDS) >= 0) return ExactScalar(kMaxD);
        ExactScalar e = ExactScalar::fromScaledPos(s);
        return e.isFinite() ? e : ExactScalar(kMaxD);
    };

    // Pre-intern all persistent ConvLoss keys & pre-reserve unhandled/arena slots BEFORE emitting any waste!
    CoreVec<std::optional<uint32_t>> pKeys(nHops, std::nullopt, CoreAllocator<std::optional<uint32_t>>{alloc});
    size_t wasteHops = 0;
    for (size_t i = 0; i < nHops; ++i) {
        if (!hopWastes[i].isZero()) {
            ++wasteHops;
            if (tokCont) {
                pKeys[i] = internUnhandledKey(UnhandledKey{
                    UnhandledKeyKind::ConvLoss, tokNode, route.edges[i].u, route.edges[i].v, tokSk});
            }
        }
    }
    if (wasteHops > 0) {
        if (tokCont) unhandledChs.reserve(unhandledChs.size() + wasteHops);
        channelArena.reserve(wasteHops);
    }

    // Exact per-hop intermediate inflows & waste values preserving 0-bit conservation at every hop
    // while monotonically clamping each converted measure to <= DBL_MAX (prevents 32-tick Kulisch saturation!).
    CoreVec<ExactScalar> hopMidInExacts{CoreAllocator<ExactScalar>{alloc}};
    CoreVec<ExactScalar> hopWasteExacts{CoreAllocator<ExactScalar>{alloc}};
    hopMidInExacts.reserve(nHops);
    hopWasteExacts.reserve(nHops);
    for (size_t i = 0; i < nHops; ++i) {
        const ExactScalar midInEx = (i == 0) ? srcAmt : clampScaledToExactMaxD(hopAmts[i]);
        hopMidInExacts.push_back(midInEx);
        if (hopWastes[i].isZero()) {
            hopWasteExacts.emplace_back();
        } else {
            ExactScalar wEx = ExactScalar::fromScaledPos(hopWastes[i]);
            if (!wEx.isFinite() || wEx.cmp(midInEx) > 0) wEx = midInEx;
            hopWasteExacts.push_back(wEx);
        }
    }

    // All reservations complete: emit hop wastes and commit destination token + ledger atomically (noexcept)
    for (size_t i = 0; i < nHops; ++i) {
        if (hopWasteExacts[i].isPositive()) {
            emitUnhandled(route.edges[i].u, dTau, hopWasteExacts[i], tokLoc, pKeys[i]);
        }
    }

    // Monotonic destination quantity clamped to <= DBL_MAX (full 53-bit Kulisch precision down to 2^-1088)
    const ExactScalar finalAmt = clampScaledToExactMaxD(hopAmts[nHops]);
    const ExactScalar finalRef = clampScaledToExactMaxD(hopRefs[nHops]);

    auto& tf = pendingTokens.front();
    const ScaledPos totalRate = ScaledPos::fromExactPosRat(route.exactRateProd);
    tf.measureIdx = route.edges.back().v;
    tf.amount     = finalAmt;
    tf.refScale   = finalRef;
    for (auto& wl : tf.lociWeights) {
        const ScaledPos sw = ScaledPos::mul(ScaledPos::fromDouble(wl.weight), totalRate);
        wl.weight = sw.fitsFiniteDouble() ? sw.toDouble() : kMaxD;
    }

    // Exact ledger accounting: preserves 0-bit conservation on source, every intermediate, and destination measure
    for (size_t i = 0; i < nHops; ++i) {
        const auto& e = route.edges[i];
        const ExactScalar& midInEx = hopMidInExacts[i];
        const ExactScalar& wEx = hopWasteExacts[i];
        ExactScalar cOut = midInEx;
        cOut.sub(wEx);
        cOut.clampNonneg();
        if (i > 0) {
            ledger[e.u].convIn.add(midInEx);
        }
        ledger[e.u].convOut.add(cOut);
        ledger[e.u].unhandled.add(wEx);
    }
    ledger[route.edges.back().v].convIn.add(finalAmt);
}

void OgmrRunImpl::accumulateHeadToNode(double gamma) {
    if (pendingTokens.empty()) return;
    // Stage ALL fallible operations (loci, interning, reservations) BEFORE erasing pendingTokens.front()!
    const auto& head = pendingTokens.front();
    const uint32_t v = head.targetNode;
    const uint32_t m0 = graph->nodes[v].measureIdx;
    const ExactScalar keptAmt = (head.isContinuous && gamma > 0.0 && head.remDt > 0.0)
                                    ? evalLifInflowGain(gamma, head.remDt, head.amount)
                                    : head.amount;
    ExactScalar leakAmt = head.amount;
    leakAmt.sub(keptAmt);
    leakAmt.clampNonneg();
    const ExactScalar oldA = nodeAcc[v];

    // Pre-compute merged loci & reserve unhandled/arena BEFORE mutating pendingTokens or nodeAcc
    AlignedLocusBuf batchLoc(alloc);
    if (leakAmt.isPositive() || !(oldA.isPositive() && keptAmt.isPositive())) {
        auto inc = tokenWeightedLoci(head, 1.0, alloc);
        batchLoc = resolvePoolLocus(head.locus, nullptr, 0.0, inc);
    } else {
        batchLoc = head.locus;
    }

    AlignedLocusBuf nextNodeLoc = batchLoc;
    if (oldA.isPositive() && keptAmt.isPositive()) {
        // Effective scale ratio keptAmt / head.amount
        const ScaledPos betaS = head.amount.isPositive()
            ? ScaledPos::divPos(keptAmt.toScaledPos(), head.amount.toScaledPos())
            : ScaledPos::fromDouble(1.0);
        const double betaScale = betaS.fitsFiniteDouble() ? clampFinite(betaS.toDouble(), 0.0, 1.0) : 1.0;
        auto inc = tokenWeightedLoci(head, betaScale, alloc);
        const AlignedLocusBuf* existPtr = nodeHasLocus[v] ? &nodeLocus[v] : nullptr;
        nextNodeLoc = resolvePoolLocus(batchLoc, existPtr, clampFiniteWeight(oldA), inc);
    }

    std::optional<uint32_t> pKey;
    if (leakAmt.isPositive()) {
        pKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::NodeLeak, v, 0u, 0u, 0u});
        unhandledChs.reserve(unhandledChs.size() + 1u);
        channelArena.reserve(1u);
    }

    // Commit atomically (100% noexcept from here down!)
    const double tokRemDt = pendingTokens.front().remDt;
    pendingTokens.erase(pendingTokens.begin());

    if (leakAmt.isPositive()) {
        emitUnhandled(m0, tokRemDt, leakAmt, batchLoc, pKey);
    }
    if (oldA.isPositive() && keptAmt.isPositive()) {
        nodeLocus[v] = std::move(nextNodeLoc);
        nodeHasLocus[v] = true;
    } else if (!oldA.isPositive()) {
        nodeLocus[v] = std::move(batchLoc);
        nodeHasLocus[v] = true;
    }

    nodeAcc[v].add(keptAmt);
    ledger[m0].unhandled.add(leakAmt);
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
        unhandledChs.reserve(unhandledChs.size() + 1u);
    }
    channelArena.reserve(1u);
    emitUnhandled(m0, dTau, d, loc, pKey);
    nodeAcc[v].sub(d);
    nodeAcc[v].clampNonneg();
    ledger[m0].unhandled.add(d);
}

void OgmrRunImpl::routeAllocated(uint32_t measureIdx, const AlignedLocusBuf& locus,
                                 bool isCont, uint32_t skIdx, double remDt,
                                 const CoreVec<std::pair<uint32_t, ExactScalar>>& allocs,
                                 uint32_t nextZeroHops, const ExactScalar& refScale) {
    // Pre-reserve pendingTokens & intBufs for all positive shares to prevent partial-routing OOM drops
    size_t infCount = 0;
    size_t finCount = 0;
    for (const auto& [ei, share] : allocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++infCount;
        else ++finCount;
    }
    if (infCount > 0) pendingTokens.reserve(pendingTokens.size() + infCount);
    if (finCount > 0) intBufs.reserve(intBufs.size() + finCount);

    // Match Lean's `routeAllocated` exact LIFO prepending order for infinite-B tokens (100% noexcept after reserve):
    for (const auto& [ei, share] : allocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) {
            RuntimeToken tok(alloc);
            tok.targetNode   = ce.toNode;
            tok.measureIdx   = measureIdx;
            tok.amount       = share;
            tok.refScale     = refScale;
            tok.locus        = locus;
            tok.isContinuous = isCont;
            tok.streamKeyIdx = skIdx;
            tok.remDt        = remDt;
            tok.zeroHops     = nextZeroHops;
            pendingTokens.insert(pendingTokens.begin(), std::move(tok));
        } else {
            bool found = false;
            for (auto& ib : intBufs) {
                if (ib.edgeId == ce.edgeId && ib.measureIdx == measureIdx) {
                    AlignedLocusBuf nextLoc = ib.q.isPositive()
                        ? mergeTwoLoci(ib.locus, clampFiniteWeight(ib.q), locus, clampFiniteWeight(share))
                        : locus;
                    ib.locus = std::move(nextLoc);
                    ib.q.add(share);
                    const double rdt = clampNonneg(remDt);
                    if (rdt > ib.availDt) ib.availDt = rdt;
                    found = true;
                    break;
                }
            }
            if (!found) {
                IntBufState ib(alloc);
                ib.edgeId     = ce.edgeId;
                ib.targetNode = ce.toNode;
                ib.measureIdx = measureIdx;
                ib.bandwidth  = clampNonneg(ce.bandwidth);
                ib.q          = share;
                ib.locus      = locus;
                ib.availDt    = clampNonneg(remDt);
                intBufs.push_back(std::move(ib));
            }
        }
    }
}

void OgmrRunImpl::fireFromNode(uint32_t v, const ExactScalar& amt, double dTau, const AlignedLocusBuf& locus) {
    ExactScalar clampedAmt = amt;
    clampedAmt.clampNonneg();
    if (clampedAmt.cmp(nodeAcc[v]) > 0) clampedAmt = nodeAcc[v];
    if (!clampedAmt.isPositive()) return;

    const uint32_t m0 = graph->nodes[v].measureIdx;
    const uint32_t skIdx = internStreamKey(StreamKey{StreamKeyKind::LifPulse, v, 0u, 0u});

    CoreVec<std::pair<uint32_t, ExactScalar>> allocs{CoreAllocator<std::pair<uint32_t, ExactScalar>>{alloc}};
    ExactScalar rem;
    allocateEdgesExact(*graph, graph->outEdgeIndices[v], clampedAmt, allocs, rem);

    // Pre-reserve ALL containers + channelArena BEFORE debiting nodeAcc[v] so commit is 100% noexcept
    size_t infCount = 0;
    size_t finCount = 0;
    for (const auto& [ei, share] : allocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++infCount;
        else ++finCount;
    }
    if (infCount > 0) pendingTokens.reserve(pendingTokens.size() + infCount);
    if (finCount > 0) intBufs.reserve(intBufs.size() + finCount);
    if (rem.isPositive()) channelArena.reserve(1u);

    nodeAcc[v].sub(clampedAmt);
    nodeAcc[v].clampNonneg();
    routeAllocated(m0, locus, false, skIdx, dTau, allocs, 0u, clampedAmt);
    emitUnhandled(m0, dTau, rem, locus, std::nullopt);
    ledger[m0].unhandled.add(rem);
}

void OgmrRunImpl::dropHeadUnhandled(double dTau, std::optional<uint32_t> pKeyIdx) {
    if (pendingTokens.empty()) return;
    if (pendingTokens.front().amount.isPositive()) {
        if (pKeyIdx) unhandledChs.reserve(unhandledChs.size() + 1u);
        channelArena.reserve(1u);
    }
    RuntimeToken t = std::move(pendingTokens.front());
    pendingTokens.erase(pendingTokens.begin());
    emitUnhandled(t.measureIdx, dTau, t.amount, t.locus, pKeyIdx);
    ledger[t.measureIdx].unhandled.add(t.amount);
}

void OgmrRunImpl::routeHeadInternal(double dTau) {
    if (pendingTokens.empty()) return;
    const auto& head = pendingTokens.front();
    const uint32_t v = head.targetNode;
    const uint32_t m0 = head.measureIdx;

    if (head.zeroHops >= graph->nCV && quantumEpsilon > 0.0 &&
        ScaledPos::cmp(head.amount.toScaledPos(),
                       ScaledPos::mul(ScaledPos::fromDouble(quantumEpsilon), head.refScale.toScaledPos())) < 0) {
        std::optional<uint32_t> pKey;
        if (head.isContinuous) {
            pKey = internUnhandledKey(UnhandledKey{
                UnhandledKeyKind::RouterSpill, v, 0u, 0u, head.streamKeyIdx});
        }
        dropHeadUnhandled(dTau, pKey);
        return;
    }

    CoreVec<std::pair<uint32_t, ExactScalar>> allocs{CoreAllocator<std::pair<uint32_t, ExactScalar>>{alloc}};
    ExactScalar rem;
    allocateEdgesExact(*graph, graph->outEdgeIndices[v], head.amount, allocs, rem);

    std::optional<uint32_t> pKey;
    if (head.isContinuous && rem.isPositive()) {
        pKey = internUnhandledKey(UnhandledKey{
            UnhandledKeyKind::RouterSpill, v, 0u, 0u, head.streamKeyIdx});
    }

    // Pre-reserve ALL targets BEFORE erasing head token so commit is 100% noexcept
    size_t infCount = 0;
    size_t finCount = 0;
    for (const auto& [ei, share] : allocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++infCount;
        else ++finCount;
    }
    if (infCount > 0) pendingTokens.reserve(pendingTokens.size() + infCount);
    if (finCount > 0) intBufs.reserve(intBufs.size() + finCount);
    if (rem.isPositive()) {
        if (pKey) unhandledChs.reserve(unhandledChs.size() + 1u);
        channelArena.reserve(1u);
    }

    RuntimeToken t = std::move(pendingTokens.front());
    pendingTokens.erase(pendingTokens.begin());

    routeAllocated(m0, t.locus, t.isContinuous, t.streamKeyIdx, t.remDt, allocs,
                   t.zeroHops + 1u, t.refScale);
    emitUnhandled(m0, dTau, rem, t.locus, pKey);
    ledger[m0].unhandled.add(rem);
}

void OgmrRunImpl::stepOneIntBuf(uint32_t targetEdgeId) {
    for (auto& b : intBufs) {
        if (b.edgeId != targetEdgeId) continue;
        const double dt = clampNonneg(b.availDt);
        const ExactScalar dq = sliceQtyExact(b.q, dt, b.bandwidth);
        if (dq.isPositive()) {
            // Stage ALL fallible allocations (locus copy, intern, reserve) BEFORE debiting b.q!
            RuntimeToken tok(alloc);
            tok.targetNode   = b.targetNode;
            tok.measureIdx   = b.measureIdx;
            tok.amount       = dq;
            tok.refScale     = dq;
            tok.locus        = b.locus;
            tok.isContinuous = true;
            tok.streamKeyIdx = internStreamKey(StreamKey{StreamKeyKind::IntEdge, b.edgeId, 0u, 0u});
            tok.remDt        = dt;
            tok.zeroHops     = 0u;
            pendingTokens.reserve(pendingTokens.size() + 1u);

            // Commit atomically (noexcept)
            b.q.sub(dq);
            b.q.clampNonneg();
            b.availDt = 0.0;
            pendingTokens.insert(pendingTokens.begin(), std::move(tok));
        } else {
            b.availDt = 0.0;
        }
        return;
    }
}

void OgmrRunImpl::feedHeadToOutCh(uint32_t nodeIdx, double tickDt) {
    if (pendingTokens.empty()) return;
    const auto& cn = graph->nodes[nodeIdx];
    const uint32_t m0 = pendingTokens.front().measureIdx;

    // 1. Try refilling an existing open continuous OUT channel with matching (nodeIdx, measureIdx, streamKey)
    if (pendingTokens.front().isContinuous) {
        const uint32_t headSk = pendingTokens.front().streamKeyIdx;
        for (auto& c : outChannels) {
            if (!c.closed && c.nodeIdx == nodeIdx && c.measureIdx == m0 &&
                c.hasStreamKey && c.streamKeyIdx == headSk) {
                // Stage fallible locus resolution BEFORE erasing head token!
                auto inc = tokenWeightedLoci(pendingTokens.front(), 1.0, alloc);
                const AlignedLocusBuf& fb = c.q.isPositive() ? c.locus : pendingTokens.front().locus;
                AlignedLocusBuf nextLoc = resolvePoolLocus(fb, &c.locus, clampFiniteWeight(c.q), inc);

                RuntimeToken t = std::move(pendingTokens.front());
                pendingTokens.erase(pendingTokens.begin());
                c.locus = std::move(nextLoc);
                c.q.add(t.amount);
                if (t.refScale.cmp(c.refScale) > 0) c.refScale = t.refScale;
                c.fedThisTick = true;
                const double availCand = clampNonneg(std::min(t.remDt, tickDt));
                if (availCand > c.availDt) c.availDt = availCand;
                if (t.zeroHops > c.zeroHops) c.zeroHops = t.zeroHops;
                return;
            }
        }
    }

    // 2. Open a new OUT(concept) channel — pre-stage ALL fallible resources (including immediate-rejection
    // REST routing & channelArena slots!) BEFORE publishing handle so rep.shouldClose can NEVER be lost on OOM!
    CoreVec<std::pair<uint32_t, ExactScalar>> rejectAllocs{CoreAllocator<std::pair<uint32_t, ExactScalar>>{alloc}};
    ExactScalar rejectRem;
    allocateEdgesExact(*graph, graph->exitEdgesOf(nodeIdx, OGMR_EXIT_KIND_REST),
                       pendingTokens.front().amount, rejectAllocs, rejectRem);
    size_t rejectInfCount = 0;
    size_t rejectFinCount = 0;
    for (const auto& [ei, share] : rejectAllocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++rejectInfCount;
        else ++rejectFinCount;
    }

    outChannels.reserve(outChannels.size() + 1u);
    streamKeys.reserve(streamKeys.size() + 1u);
    if (rejectInfCount > 0u) pendingTokens.reserve(pendingTokens.size() + rejectInfCount);
    if (rejectFinCount > 0u) intBufs.reserve(intBufs.size() + rejectFinCount);
    channelArena.reserve(1u + (rejectRem.isPositive() ? 1u : 0u));

    auto inc = tokenWeightedLoci(pendingTokens.front(), 1.0, alloc);
    AlignedLocusBuf openLoc = resolvePoolLocus(pendingTokens.front().locus, nullptr, 0.0, inc);

    const uint32_t cid = nextChannelId;
    const uint32_t stateIdx = static_cast<uint32_t>(outChannels.size());
    const uint32_t fskIdx = pendingTokens.front().isContinuous
                                ? pendingTokens.front().streamKeyIdx
                                : internStreamKey(StreamKey{StreamKeyKind::OutFlow, cid, 0u, 0u});

    OutChState provisional(alloc);
    provisional.locus = openLoc; // noexcept COW copy
    OgmrChannelImpl* handle = channelArena.allocate(
        this, cid, ChannelRole::OutConcept, stateIdx, true);

    // Commit provisional open state & consume head token atomically (noexcept) BEFORE dispatchOpen!
    nextChannelId = cid + 1u;
    RuntimeToken t = std::move(pendingTokens.front());
    pendingTokens.erase(pendingTokens.begin());
    const double avail0 = clampNonneg(std::min(t.remDt, tickDt));

    provisional.channelId        = cid;
    provisional.handle           = handle;
    provisional.nodeIdx          = nodeIdx;
    provisional.measureIdx       = m0;
    provisional.conceptId        = cn.conceptId;
    provisional.effB             = std::numeric_limits<double>::infinity();
    provisional.q                = t.amount;
    provisional.refScale         = t.refScale;
    provisional.hasStreamKey     = t.isContinuous;
    provisional.streamKeyIdx     = t.isContinuous ? t.streamKeyIdx : 0u;
    provisional.flowStreamKeyIdx = fskIdx;
    provisional.fedThisTick      = true;
    provisional.steppedThisTick  = false;
    provisional.closed           = false;
    provisional.woken            = false;
    provisional.availDt          = avail0;
    provisional.zeroHops         = t.zeroHops;
    outChannels.push_back(std::move(provisional)); // noexcept (reserved)

    OpenReplyLocal rep = dispatchOpen(handle, OGMR_CHANNEL_DIRECTION_OUT, m0,
                                      cn.conceptId, &cn.clampedParams, cn.topoB,
                                      outChannels[stateIdx].locus);
    outChannels[stateIdx].effB = rep.effB;
    if (rep.hasNewLocus) {
        outChannels[stateIdx].locus = std::move(rep.newLocus); // noexcept move
    }

    if (rep.shouldClose) {
        // Immediate rejection on open: strictly noexcept commit (all REST targets & arena slots pre-reserved
        // before dispatchOpen; any mergeLoci sink OOM is handled locally with max-weight fallback).
        const AlignedLocusBuf loc1 = outChannels[stateIdx].locus;
        outChannels[stateIdx].q.clear();
        outChannels[stateIdx].hasStreamKey    = false;
        outChannels[stateIdx].streamKeyIdx    = 0u;
        outChannels[stateIdx].steppedThisTick = true;
        outChannels[stateIdx].closed          = true;
        outChannels[stateIdx].woken           = false;
        outChannels[stateIdx].availDt         = 0.0;

        routeAllocated(m0, loc1, false, fskIdx, avail0, rejectAllocs, t.zeroHops + 1u, t.refScale);
        emitUnhandled(m0, avail0, rejectRem, loc1, std::nullopt);
        ledger[m0].unhandled.add(rejectRem);
        dispatchClose(handle, OGMR_CHANNEL_DIRECTION_OUT, m0, cn.conceptId,
                      OGMR_CLOSE_REASON_BY_WORLD, &cn.clampedParams, loc1);
    }
}

void OgmrRunImpl::settleOutChAt(uint32_t targetChId, double dTau, bool forceCloseIfEmpty,
                                bool isWakeAtZero, double closeRemDt) {
    size_t idx = outChannels.size();
    for (size_t i = 0; i < outChannels.size(); ++i) {
        if (outChannels[i].channelId == targetChId && !outChannels[i].closed) {
            idx = i;
            break;
        }
    }
    if (idx == outChannels.size()) return;

    const uint32_t v            = outChannels[idx].nodeIdx;
    const uint32_t m0           = outChannels[idx].measureIdx;
    const OgmrConceptId cId     = outChannels[idx].conceptId;
    const uint32_t cid          = outChannels[idx].channelId;
    OgmrChannelImpl* handle     = outChannels[idx].handle;
    const ExactScalar Q         = outChannels[idx].q;
    const double chEffB         = outChannels[idx].effB;
    const bool hasStreamKey     = outChannels[idx].hasStreamKey;
    const uint32_t skIdx        = outChannels[idx].flowStreamKeyIdx;
    const bool fedThisTick      = outChannels[idx].fedThisTick;
    const ExactScalar chRefScale = outChannels[idx].refScale;
    const uint32_t chZeroHops   = outChannels[idx].zeroHops;
    const AlignedLocusBuf chLoc = outChannels[idx].locus;
    const auto& paramsVec       = graph->nodes[v].clampedParams;

    const double dt = clampNonneg(dTau);
    const bool effBIsInf = std::isinf(chEffB) && chEffB > 0.0;
    const double effBStep = isWakeAtZero ? 0.0 : chEffB;

    double dtActual = 0.0;
    bool earlyDeplete = false;
    if (isWakeAtZero) {
        dtActual = 0.0;
    } else if (effBIsInf) {
        dtActual = dt;
    } else if (chEffB > 0.0 && (!hasStreamKey || !fedThisTick) && dt > 0.0) {
        const ScaledPos capS = ScaledPos::mul(ScaledPos::fromDouble(chEffB), ScaledPos::fromDouble(dt));
        const ExactScalar capE = ExactScalar::fromScaledPos(capS);
        if (capS.isInf || !capE.isFinite() || Q.cmp(capE) < 0) {
            const ScaledPos dtS = ScaledPos::divPos(Q.toScaledPos(), ScaledPos::fromDouble(chEffB));
            dtActual = dtS.fitsFiniteDouble() ? clampFinite(dtS.toDouble(), 0.0, dt) : dt;
            earlyDeplete = true;
        } else {
            dtActual = dt;
        }
    } else {
        dtActual = dt;
    }

    const auto& flowEdgeIds  = graph->exitEdgesOf(v, OGMR_EXIT_KIND_FLOW);
    const auto& matchEdgeIds = graph->exitEdgesOf(v, OGMR_EXIT_KIND_MATCH);
    const auto& restEdgeIds  = graph->exitEdgesOf(v, OGMR_EXIT_KIND_REST);

    const ExactScalar dq = isWakeAtZero
                               ? ExactScalar{}
                               : (earlyDeplete ? Q : sliceQtyExact(Q, dtActual, effBStep));

    // Exact FLOW pre-split: sum(flowAllocs) + budget == dq to 0 ULP.
    // Floor budgetD <= budgetExact (and finite) so returning info.budget never triggers spurious CONSUMED_CLAMPED.
    CoreVec<std::pair<uint32_t, ExactScalar>> flowAllocs{
        CoreAllocator<std::pair<uint32_t, ExactScalar>>{alloc}};
    ExactScalar budgetExact;
    allocateEdgesExact(*graph, flowEdgeIds, dq, flowAllocs, budgetExact);
    double budgetD = budgetExact.toDouble();
    if (!std::isfinite(budgetD)) {
        budgetD = std::numeric_limits<double>::max();
    }
    if (budgetExact.cmp(budgetD) < 0 && budgetD > 0.0) {
        budgetD = std::nextafter(budgetD, 0.0);
    }

    // Pre-reserve ALL FLOW + REST targets, keys, and scratch containers BEFORE dispatchStep, and wire
    // StepMatchPrealloc into ActiveStepFrame so each accepted ogmrStepAddMatch pre-reserves its MATCH
    // slot resources while still inside stepChannel (returning OGMR_STATUS_OUT_OF_MEMORY cleanly on OOM).
    // Once dispatchStep returns, Core's settlement & commit executes strictly noexcept without throwing
    // (any user mergeLoci ogmrLocusSinkWrite OOM is caught locally with max-weight fallback), so
    // consumed/shouldClose/newLocus/matches can NEVER be lost on OOM!
    size_t flowInf = 0, flowFin = 0;
    for (const auto& [ei, share] : flowAllocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++flowInf;
        else ++flowFin;
    }
    size_t restInf = 0, restFin = 0;
    for (uint32_t ei : restEdgeIds) {
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++restInf;
        else ++restFin;
    }
    size_t matchInf = 0, matchFin = 0;
    for (uint32_t ei : matchEdgeIds) {
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++matchInf;
        else ++matchFin;
    }

    const uint32_t restPKeyIdx = internUnhandledKey(
        UnhandledKey{UnhandledKeyKind::RestSpill, v, 0u, 0u, skIdx});

    CoreVec<ExactScalar> muMatches{CoreAllocator<ExactScalar>{alloc}};
    CoreVec<StepMatchPrealloc::StagedSlot> stagedMatches{CoreAllocator<StepMatchPrealloc::StagedSlot>{alloc}};
    CoreVec<std::pair<uint32_t, ExactScalar>> restAllocs{
        CoreAllocator<std::pair<uint32_t, ExactScalar>>{alloc}};
    CoreVec<RuntimeToken> allMatchToks{CoreAllocator<RuntimeToken>{alloc}};
    CoreVec<RuntimeToken> slotToks{CoreAllocator<RuntimeToken>{alloc}};

    restAllocs.reserve(restEdgeIds.size());
    slotToks.reserve(matchEdgeIds.size());
    const size_t basePending = pendingTokens.size() + flowInf + restInf;
    const size_t baseIntBufs = intBufs.size() + flowFin + restFin;
    const size_t baseUnhChs  = unhandledChs.size() + 1u;
    const size_t baseArena   = 1u;
    if (flowInf + restInf > 0u) pendingTokens.reserve(basePending);
    if (flowFin + restFin > 0u) intBufs.reserve(baseIntBufs);
    unhandledChs.reserve(baseUnhChs);
    channelArena.reserve(baseArena);

    StepMatchPrealloc matchPre{};
    matchPre.run            = this;
    matchPre.nodeIdx        = v;
    matchPre.channelId      = cid;
    matchPre.skIdx          = skIdx;
    matchPre.matchEdgeCount = matchEdgeIds.size();
    matchPre.matchInfEdges  = matchInf;
    matchPre.matchFinEdges  = matchFin;
    matchPre.basePending    = basePending;
    matchPre.baseIntBufs    = baseIntBufs;
    matchPre.baseUnhChs     = baseUnhChs;
    matchPre.baseArenaSlots = baseArena;
    matchPre.muMatches      = &muMatches;
    matchPre.stagedMatches  = &stagedMatches;
    matchPre.allMatchToks   = &allMatchToks;

    const bool didStep = isWakeAtZero || dq.isPositive();
    StepReplyLocal stepRep(alloc);
    ExactScalar consumedExact;
    bool matchSumAtLeastOne = false;
    ExactScalar rawGainSum;

    if (didStep) {
        stepRep = dispatchStep(handle, OGMR_CHANNEL_DIRECTION_OUT, m0, cId,
                               &paramsVec, dtActual, budgetD, chLoc, &matchPre);
        // Clamp consumed strictly against published budgetD (so consumedExact == diagnostic.clamped always!)
        if (!std::isfinite(stepRep.amount) || stepRep.amount < 0.0) {
            consumedExact.clear();
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED, handle, stepRep.amount, 0.0);
        } else if (stepRep.amount > budgetD) {
            consumedExact = ExactScalar(budgetD);
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED, handle, stepRep.amount, budgetD);
        } else {
            consumedExact = ExactScalar(stepRep.amount);
        }

        // Exact Kulisch MATCH gain summation (never divides by maxGain in double, so [DBL_MAX, 1e-20]
        // never underflows 1e-20 / DBL_MAX to 0.0 and never overflows even for DBL_MAX + DBL_MAX!)
        for (const auto& m : stepRep.matches) {
            const double g = clampNonneg(m.gain);
            if (g > 0.0) rawGainSum.add(g);
        }
        const int gainCmp = rawGainSum.cmp(1.0);
        if (gainCmp > 0) {
            matchSumAtLeastOne = true;
            const double repSum = rawGainSum.toDouble();
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED, handle,
                           std::isfinite(repSum) ? repSum : std::numeric_limits<double>::infinity(),
                           1.0);
        } else if (gainCmp == 0) {
            matchSumAtLeastOne = true;
        }
    }

    // === STRICTLY NOEXCEPT SETTLEMENT & COMMIT (CANNOT THROW OR LOSE CALLBACK DECISIONS!) ===
    const AlignedLocusBuf finalLoc = stepRep.hasNewLocus ? stepRep.newLocus : chLoc;
    const bool isWorldClose = didStep ? stepRep.shouldClose : false;
    ExactScalar q_after = Q;
    q_after.sub(dq);
    q_after.clampNonneg();

    const bool hasUpstreamDeferred = !pendingTokens.empty() || hasReadyLifNode();
    const bool isDepletedClose =
        (!isWakeAtZero) && q_after.isZero() &&
        (forceCloseIfEmpty || !hasStreamKey || (!fedThisTick && dt > 0.0 && !hasUpstreamDeferred));
    const bool closing = isWorldClose || isDepletedClose;

    // Unified 3-exit boundary operator (`channelStep`) in ExactScalar
    ExactScalar r_slice = budgetExact;
    r_slice.sub(consumedExact);
    r_slice.clampNonneg();

    ExactScalar pool = r_slice;
    if (closing) pool.add(q_after);
    const ExactScalar q_next = closing ? ExactScalar{} : q_after;

    // Direct per-match ScaledPos share computation + largest-share residual absorption:
    //  - zero-gain matches ALWAYS receive 0,
    //  - tiny representable shares (e.g. [DBL_MAX, 1e-20] with pool=DBL_MAX in either order, or
    //    sub-Markovian [1 - 2^-53, 2^-54]) are NEVER erased by double underflow or prefix saturation,
    //  - sum(muMatches) + muRest == pool holds to 0 bits in Kulisch ExactScalar.
    ExactScalar muRest;
    size_t maxGainIdx = stepRep.matches.size();
    double maxGainVal = 0.0;
    for (size_t i = 0; i < stepRep.matches.size(); ++i) {
        const double g = clampNonneg(stepRep.matches[i].gain);
        if (g > 0.0 && (maxGainIdx == stepRep.matches.size() || g > maxGainVal)) {
            maxGainVal = g;
            maxGainIdx = i;
        }
    }

    if (maxGainIdx == stepRep.matches.size() || !pool.isPositive()) {
        for (size_t i = 0; i < stepRep.matches.size(); ++i) {
            muMatches.emplace_back();
        }
        muRest = pool;
    } else {
        const ScaledPos poolS = pool.toScaledPos();
        const ScaledPos denomS = rawGainSum.toScaledPos();
        const bool exactUnitSum = (rawGainSum.cmp(1.0) == 0);

        ExactScalar totalMatch;
        for (size_t i = 0; i < stepRep.matches.size(); ++i) {
            const double g = clampNonneg(stepRep.matches[i].gain);
            if (!(g > 0.0)) {
                muMatches.emplace_back();
                continue;
            }
            const ScaledPos gS = ScaledPos::fromDouble(g);
            const ScaledPos fracS = (matchSumAtLeastOne && !exactUnitSum)
                                        ? ScaledPos::divPos(gS, denomS)
                                        : gS;
            ExactScalar share = ExactScalar::fromScaledPos(ScaledPos::mul(poolS, fracS));
            if (!share.isFinite() || share.cmp(pool) > 0) share = pool;
            muMatches.push_back(share);
            totalMatch.add(share);
        }

        size_t bestIdx = maxGainIdx;
        for (size_t i = 0; i < muMatches.size(); ++i) {
            if (muMatches[i].cmp(muMatches[bestIdx]) > 0) {
                bestIdx = i;
            }
        }

        if (totalMatch.cmp(pool) > 0) {
            ExactScalar excess = totalMatch;
            excess.sub(pool);
            excess.clampNonneg();
            auto trimAt = [&](size_t j) noexcept {
                if (!excess.isPositive()) return;
                ExactScalar& s = muMatches[j];
                if (!s.isPositive()) return;
                ExactScalar cut = (s.cmp(excess) >= 0) ? excess : s;
                s.sub(cut);
                s.clampNonneg();
                excess.sub(cut);
                excess.clampNonneg();
                totalMatch.sub(cut);
                totalMatch.clampNonneg();
            };
            trimAt(bestIdx);
            for (size_t i = 0; i < muMatches.size() && excess.isPositive(); ++i) {
                if (i != bestIdx) trimAt(i);
            }
        }

        if (matchSumAtLeastOne) {
            if (totalMatch.cmp(pool) < 0) {
                ExactScalar deficit = pool;
                deficit.sub(totalMatch);
                deficit.clampNonneg();
                muMatches[bestIdx].add(deficit);
            }
            muRest.clear();
        } else {
            muRest = pool;
            muRest.sub(totalMatch);
            muRest.clampNonneg();
        }
    }

    const double dtStream = dtActual;
    double dtClose = 0.0;
    if (isWakeAtZero) {
        dtClose = clampNonneg(closeRemDt);
    } else if (effBIsInf) {
        dtClose = dt;
    } else {
        dtClose = clampNonneg(dt - dtActual);
    }
    const double exitRemDt = closing ? dtClose : dtStream;

    const bool isFiniteDelay = (!std::isinf(effBStep)) && (effBStep > 0.0) && (dtActual > 0.0);
    const uint32_t exitZeroHops = isFiniteDelay ? 0u : (chZeroHops + 1u);
    const ExactScalar outRef = isFiniteDelay ? dq : (chRefScale.cmp(Q) >= 0 ? chRefScale : Q);

    const bool flowCont = hasStreamKey || (!effBIsInf && chEffB > 0.0);
    const bool matchCont = (!closing) || (q_after.isZero() && hasStreamKey);
    const bool restCont = (!closing) || (q_after.isZero() && hasStreamKey);

    for (uint32_t slot = 0; slot < static_cast<uint32_t>(stepRep.matches.size()); ++slot) {
        auto& sm = stagedMatches[slot];
        sm.hitLocus = stepRep.matches[slot].hitLocus; // noexcept COW copy
        allocateEdgesExact(*graph, matchEdgeIds, muMatches[slot], sm.allocs, sm.rem); // noexcept (pre-reserved)
    }

    ExactScalar restRem;
    allocateEdgesExact(*graph, restEdgeIds, muRest, restAllocs, restRem); // noexcept (pre-reserved)
    const std::optional<uint32_t> restPKey =
        (restRem.isPositive() && restCont) ? std::optional<uint32_t>(restPKeyIdx) : std::nullopt;

    outChannels[idx].q = q_next;
    outChannels[idx].locus = finalLoc;
    outChannels[idx].closed = closing;
    outChannels[idx].steppedThisTick =
        outChannels[idx].steppedThisTick || (!isWakeAtZero && !effBIsInf);
    outChannels[idx].woken = false;

    const OgmrCloseReason closeReason = isWorldClose
                                            ? OGMR_CLOSE_REASON_BY_WORLD
                                            : OGMR_CLOSE_REASON_DEPLETED;

    // 1. FLOW exit (static pre-split on dq)
    routeAllocated(m0, finalLoc, flowCont, skIdx, dtStream, flowAllocs, chZeroHops + 1u, outRef);

    // 2. MATCH exit (isolated StreamKey::MatchSlot per contact)
    for (const auto& sm : stagedMatches) {
        slotToks.clear();
        for (const auto& [ei, share] : sm.allocs) {
            if (!share.isPositive()) continue;
            const auto& ce = graph->edges[ei];
            if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) {
                RuntimeToken tok(alloc);
                tok.targetNode   = ce.toNode;
                tok.measureIdx   = m0;
                tok.amount       = share;
                tok.refScale     = outRef;
                tok.locus        = sm.hitLocus;
                tok.isContinuous = matchCont;
                tok.streamKeyIdx = sm.slotSkIdx;
                tok.remDt        = exitRemDt;
                tok.zeroHops     = exitZeroHops;
                slotToks.insert(slotToks.begin(), std::move(tok));
            } else {
                bool found = false;
                for (auto& ib : intBufs) {
                    if (ib.edgeId == ce.edgeId && ib.measureIdx == m0) {
                        AlignedLocusBuf nextLoc = ib.q.isPositive()
                            ? mergeTwoLoci(ib.locus, clampFiniteWeight(ib.q), sm.hitLocus, clampFiniteWeight(share))
                            : sm.hitLocus;
                        ib.locus = std::move(nextLoc);
                        ib.q.add(share);
                        const double rdt = clampNonneg(exitRemDt);
                        if (rdt > ib.availDt) ib.availDt = rdt;
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    IntBufState ib(alloc);
                    ib.edgeId     = ce.edgeId;
                    ib.targetNode = ce.toNode;
                    ib.measureIdx = m0;
                    ib.bandwidth  = clampNonneg(ce.bandwidth);
                    ib.q          = share;
                    ib.locus      = sm.hitLocus;
                    ib.availDt    = clampNonneg(exitRemDt);
                    intBufs.push_back(std::move(ib));
                }
            }
        }
        for (auto& tk : slotToks) {
            allMatchToks.push_back(std::move(tk));
        }
    }
    if (!allMatchToks.empty()) {
        pendingTokens.insert(pendingTokens.begin(),
                             std::make_move_iterator(allMatchToks.begin()),
                             std::make_move_iterator(allMatchToks.end()));
    }

    // 3. REST exit (residual complement)
    routeAllocated(m0, finalLoc, restCont, skIdx, exitRemDt, restAllocs, exitZeroHops, outRef);

    // 4. Emit unhandled deficits (MATCH spills first, then REST spill)
    ExactScalar unhTotal = restRem;
    for (const auto& sm : stagedMatches) {
        unhTotal.add(sm.rem);
        const std::optional<uint32_t> matchPKey =
            (sm.rem.isPositive() && matchCont) ? std::optional<uint32_t>(sm.pKeyIdx) : std::nullopt;
        emitUnhandled(m0, exitRemDt, sm.rem, sm.hitLocus, matchPKey);
    }
    emitUnhandled(m0, exitRemDt, restRem, finalLoc, restPKey);

    ledger[m0].absorbed.add(consumedExact);
    ledger[m0].unhandled.add(unhTotal);

    // 5. Close callback if closing
    if (closing) {
        dispatchClose(handle, OGMR_CHANNEL_DIRECTION_OUT, m0, cId, closeReason, &paramsVec, finalLoc);
    }
}

/* ========================================================================= */
/* Cascade, Decay, Stage-2 Wave, Drain & Termination                         */
/* ========================================================================= */

bool OgmrRunImpl::hasReadyLifNode() const noexcept {
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        const auto& cn = graph->nodes[v];
        if (cn.kind == CoreNodeKind::Lif && cn.threshold > 0.0 && nodeAcc[v].cmp(cn.threshold) >= 0) {
            return true;
        }
    }
    return false;
}

bool OgmrRunImpl::upstreamLiveFor(uint32_t v) const noexcept {
    for (const auto& c : inChannels) {
        if (!c.closed && coreReach(*graph, c.targetNode, v)) return true;
    }
    for (const auto& b : intBufs) {
        if (b.q.isPositive() && coreReach(*graph, b.targetNode, v)) return true;
    }
    for (const auto& t : pendingTokens) {
        if (coreReach(*graph, t.targetNode, v)) return true;
    }
    for (const auto& c : outChannels) {
        if (!c.closed && c.q.isPositive()) {
            for (uint32_t ei : graph->outEdgeIndices[c.nodeIdx]) {
                if (coreReach(*graph, graph->edges[ei].toNode, v)) return true;
            }
        }
    }
    for (uint32_t u = 0; u < graph->nCV; ++u) {
        if (u == v) continue;
        const auto& cn = graph->nodes[u];
        if (cn.kind == CoreNodeKind::Lif && cn.threshold > 0.0 &&
            nodeAcc[u].cmp(cn.threshold) >= 0 && coreReach(*graph, u, v)) {
            return true;
        }
    }
    return false;
}

void OgmrRunImpl::decayAllNodes(double dTau, bool useRemaining) {
    if (!(dTau > 0.0)) return;
    const double qEps = clampNonneg(quantumEpsilon);
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        const double effDt = useRemaining ? clampNonneg(dTau - nodeDecayedDt[v]) : dTau;
        if (!(effDt > 0.0)) continue;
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
                ScaledPos::cmp(rem.toScaledPos(),
                               ScaledPos::mul(ScaledPos::fromDouble(qEps),
                                              ScaledPos::fromDouble(cn.threshold))) < 0;
            const ExactScalar delta = (!upLive && belowQuantum) ? curA : rawDelta;
            leakNode(v, delta, effDt, true);
            nodeDecayedDt[v] = dTau;
        }
    }
}

void OgmrRunImpl::decaySingleLifNode(uint32_t v, double theta, double gamma, double tau, double tickDt) {
    const double stepTau = std::min(clampNonneg(tau), clampNonneg(tickDt - nodeDecayedDt[v]));
    if (!(stepTau > 0.0)) return;
    const ExactScalar& curA = nodeAcc[v];
    if (gamma > 0.0 && curA.isPositive() && curA.cmp(theta) < 0) {
        const ExactScalar rawDelta = computeLifDecayLoss(curA, gamma, stepTau);
        leakNode(v, rawDelta, stepTau, true);
    }
    nodeDecayedDt[v] += stepTau;
}

void OgmrRunImpl::splitHeadToken(const ExactScalar& amt1Raw, double tau0, double remDt2) {
    if (pendingTokens.empty()) return;
    ExactScalar origAmt = pendingTokens.front().amount;
    ExactScalar amt1 = amt1Raw;
    amt1.clampNonneg();
    if (amt1.cmp(origAmt) > 0) amt1 = origAmt;
    ExactScalar amt2 = origAmt;
    amt2.sub(amt1);
    amt2.clampNonneg();

    // Reserve BEFORE taking any reference to pendingTokens.front() so reallocation never dangles!
    if (amt2.isPositive()) {
        pendingTokens.reserve(pendingTokens.size() + 1u);
    }

    const auto& origRef = pendingTokens.front();
    const ScaledPos origAmtS = origAmt.toScaledPos();
    const ScaledPos frac1S = origAmtS.isZero() ? ScaledPos::zero() : ScaledPos::divPos(amt1.toScaledPos(), origAmtS);
    const ScaledPos frac2S = origAmtS.isZero() ? ScaledPos::zero() : ScaledPos::divPos(amt2.toScaledPos(), origAmtS);
    const double frac1 = frac1S.fitsFiniteDouble() ? clampFinite(frac1S.toDouble(), 0.0, 1.0) : 1.0;
    const double frac2 = frac2S.fitsFiniteDouble() ? clampFinite(frac2S.toDouble(), 0.0, 1.0) : 1.0;

    RuntimeToken t1(alloc);
    t1.targetNode   = origRef.targetNode;
    t1.measureIdx   = origRef.measureIdx;
    t1.amount       = amt1;
    t1.refScale     = ExactScalar::fromScaledPos(ScaledPos::mul(origRef.refScale.toScaledPos(), frac1S));
    t1.locus        = origRef.locus;
    t1.isContinuous = origRef.isContinuous;
    t1.streamKeyIdx = origRef.streamKeyIdx;
    t1.remDt        = tau0;
    t1.zeroHops     = origRef.zeroHops;
    t1.lociWeights.reserve(origRef.lociWeights.size());
    for (const auto& wl : origRef.lociWeights) {
        t1.lociWeights.emplace_back(alloc, wl.locus, frac1 * wl.weight);
    }

    if (amt2.isPositive()) {
        RuntimeToken t2(alloc);
        t2.targetNode   = origRef.targetNode;
        t2.measureIdx   = origRef.measureIdx;
        t2.amount       = amt2;
        t2.refScale     = ExactScalar::fromScaledPos(ScaledPos::mul(origRef.refScale.toScaledPos(), frac2S));
        t2.locus        = origRef.locus;
        t2.isContinuous = origRef.isContinuous;
        t2.streamKeyIdx = origRef.streamKeyIdx;
        t2.remDt        = remDt2;
        t2.zeroHops     = origRef.zeroHops;
        t2.lociWeights.reserve(origRef.lociWeights.size());
        for (const auto& wl : origRef.lociWeights) {
            t2.lociWeights.emplace_back(alloc, wl.locus, frac2 * wl.weight);
        }
        pendingTokens.front() = std::move(t1);
        pendingTokens.insert(pendingTokens.begin() + 1, std::move(t2));
    } else {
        pendingTokens.front() = std::move(t1);
    }
}

void OgmrRunImpl::fireWhileReady(uint32_t v, double theta, double remDt, uint32_t& fuel) {
    while (fuel > 0u && theta > 0.0 && nodeAcc[v].cmp(theta) >= 0) {
        --fuel;
        const AlignedLocusBuf fireLoc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
        fireFromNode(v, ExactScalar(theta), remDt, fireLoc);
    }
}

void OgmrRunImpl::promotePassThrough() {
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& t = pendingTokens[i];
        const auto& nd = graph->nodes[t.targetNode];
        if (t.measureIdx != nd.measureIdx || nd.kind == CoreNodeKind::Router) {
            if (i > 0) {
                RuntimeToken hit = std::move(pendingTokens[i]);
                pendingTokens.erase(pendingTokens.begin() + static_cast<ptrdiff_t>(i));
                pendingTokens.insert(pendingTokens.begin(), std::move(hit));
            }
            return;
        }
    }
}

void OgmrRunImpl::coalesceWithHead() {
    if (pendingTokens.size() <= 1u) return;
    const uint32_t headTarget  = pendingTokens.front().targetNode;
    const uint32_t headMeasure = pendingTokens.front().measureIdx;
    const bool     headCont    = pendingTokens.front().isContinuous;
    const double   headRemDt   = pendingTokens.front().remDt;
    const uint32_t headSkIdx   = pendingTokens.front().streamKeyIdx;
    const auto& nd = graph->nodes[headTarget];
    if (nd.kind == CoreNodeKind::Router) return;

    auto canCoalesce = [&](const RuntimeToken& t2) noexcept -> bool {
        if (nd.kind == CoreNodeKind::Lif) {
            return t2.targetNode == headTarget &&
                   t2.measureIdx == headMeasure &&
                   t2.isContinuous == headCont &&
                   t2.remDt == headRemDt;
        }
        if (nd.kind == CoreNodeKind::WorldOut) {
            return headCont && t2.isContinuous &&
                   t2.targetNode == headTarget &&
                   t2.measureIdx == headMeasure &&
                   t2.streamKeyIdx == headSkIdx;
        }
        return false;
    };

    bool anyMatch = false;
    for (size_t i = 1; i < pendingTokens.size(); ++i) {
        if (canCoalesce(pendingTokens[i])) {
            anyMatch = true;
            break;
        }
    }
    if (!anyMatch) return;

    // Sum coalesced tail first, then add head using ExactScalar (exact & associative -> [1, 2^-53, 2^-53] == 1 + 2^-52!)
    CoreVec<WeightedLocus> allLoci{CoreAllocator<WeightedLocus>{alloc}};
    const auto& hRef = pendingTokens.front();
    if (hRef.lociWeights.empty()) {
        allLoci.emplace_back(alloc, hRef.locus, clampFiniteWeight(hRef.amount));
    } else {
        for (const auto& wl : hRef.lociWeights) {
            allLoci.emplace_back(alloc, wl.locus, wl.weight);
        }
    }

    ExactScalar tailAmt;
    ExactScalar tailRef;
    uint32_t maxZeroHops = hRef.zeroHops;
    double maxRemDt = hRef.remDt;

    for (size_t i = 1; i < pendingTokens.size(); ++i) {
        if (canCoalesce(pendingTokens[i])) {
            const auto& x = pendingTokens[i];
            tailAmt.add(x.amount);
            tailRef.add(x.refScale);
            if (x.zeroHops > maxZeroHops) maxZeroHops = x.zeroHops;
            if (x.remDt > maxRemDt) maxRemDt = x.remDt;
            if (x.lociWeights.empty()) {
                allLoci.emplace_back(alloc, x.locus, clampFiniteWeight(x.amount));
            } else {
                for (const auto& wl : x.lociWeights) {
                    allLoci.emplace_back(alloc, wl.locus, wl.weight);
                }
            }
        }
    }

    AlignedLocusBuf bestLoc = maxWeightLocusRef(hRef.locus, allLoci);

    CoreVec<RuntimeToken> rest{CoreAllocator<RuntimeToken>{alloc}};
    rest.reserve(pendingTokens.size());
    rest.push_back(std::move(pendingTokens.front()));

    tailAmt.add(rest[0].amount);
    tailRef.add(rest[0].refScale);
    rest[0].amount      = tailAmt;
    rest[0].refScale    = tailRef;
    rest[0].zeroHops    = maxZeroHops;
    rest[0].remDt       = maxRemDt;
    rest[0].locus       = std::move(bestLoc);
    rest[0].lociWeights = std::move(allLoci);

    for (size_t i = 1; i < pendingTokens.size(); ++i) {
        if (!canCoalesce(pendingTokens[i])) {
            rest.push_back(std::move(pendingTokens[i]));
        }
    }
    pendingTokens = std::move(rest);
}

void OgmrRunImpl::resolveLifExactStep(uint32_t v, double theta, double gamma,
                                      double tickDt, uint32_t& fuel) {
    if (theta > 0.0 && nodeAcc[v].cmp(theta) >= 0) {
        const double remDt = pendingTokens.front().remDt;
        fireWhileReady(v, theta, remDt, fuel);
        return;
    }

    const double tRemDt = pendingTokens.front().remDt;
    const double tStart = clampNonneg(tickDt - clampNonneg(tRemDt));
    const double preDecay = clampNonneg(tStart - nodeDecayedDt[v]);
    decaySingleLifNode(v, theta, gamma, preDecay, tickDt);

    const ExactScalar aPre = nodeAcc[v];
    const double availDecay = clampNonneg(tickDt - nodeDecayedDt[v]);
    const double effFullDecay = std::min(clampNonneg(tRemDt), availDecay);
    const bool tCont = pendingTokens.front().isContinuous;
    const ExactScalar tAmt = pendingTokens.front().amount;

    if (tCont && theta > 0.0 && aPre.cmp(theta) < 0 && tRemDt > 0.0 && tAmt.isPositive()) {
        ExactScalar aEnd = aPre;
        if (effFullDecay > 0.0 && gamma > 0.0) {
            aEnd.sub(computeLifDecayLoss(aPre, gamma, effFullDecay));
            aEnd.clampNonneg();
        }
        const ExactScalar fullGain = (gamma > 0.0) ? evalLifInflowGain(gamma, tRemDt, tAmt) : tAmt;
        aEnd.add(fullGain);

        if (aEnd.cmp(theta) >= 0) {
            const double tau0 = bisectLifCrossing(availDecay, theta, gamma, aPre, tAmt, tRemDt);
            const double remAfter = clampNonneg(tRemDt - tau0);

            ExactScalar amt1;
            if (gamma <= 0.0) {
                // Exact zero-leak first split (eliminates 3.9999999999999996 < 4.0 split-miss!)
                amt1 = ExactScalar(theta);
                amt1.sub(aPre);
                amt1.clampNonneg();
                if (amt1.cmp(tAmt) > 0) amt1 = tAmt;
            } else {
                amt1 = evalSplitAmt1(tAmt, tau0, tRemDt);
                // Verify actual split satisfies threshold predicate after decaySingleLifNode + evalLifInflowGain
                const double dTauEff = std::min(clampNonneg(tau0), availDecay);
                ExactScalar aAfter = aPre;
                if (dTauEff > 0.0) {
                    aAfter.sub(computeLifDecayLoss(aPre, gamma, dTauEff));
                    aAfter.clampNonneg();
                }
                ExactScalar checkPost = aAfter;
                checkPost.add(evalLifInflowGain(gamma, tau0, amt1));
                if (checkPost.cmp(theta) < 0) {
                    // Solve exact deficit / beta(gamma * tau0) cleanly via ScaledPos
                    ExactScalar deficit(theta);
                    deficit.sub(aAfter);
                    deficit.clampNonneg();
                    const ScaledPos x = ScaledPos::mul(ScaledPos::fromDouble(gamma), ScaledPos::fromDouble(tau0));
                    ScaledPos bumpS = ScaledPos::zero();
                    if (ScaledPos::cmp(x, ScaledPos::fromDouble(745.0)) >= 0) {
                        bumpS = ScaledPos::mul(deficit.toScaledPos(), x);
                    } else {
                        const double xd = x.toDouble();
                        const double beta = (xd <= 0.0) ? 1.0
                            : ((xd < 1e-6) ? (1.0 - xd * (0.5 - xd * ((1.0 / 6.0) - xd / 24.0)))
                                           : clampFinite(-std::expm1(-xd) / xd, 0.0, 1.0));
                        bumpS = (beta > 0.0) ? ScaledPos::divPos(deficit.toScaledPos(), ScaledPos::fromDouble(beta))
                                             : tAmt.toScaledPos();
                    }
                    ExactScalar cand = ExactScalar::fromScaledPos(bumpS);
                    if (!cand.isFinite() || cand.cmp(tAmt) > 0) cand = tAmt;
                    if (cand.cmp(amt1) > 0) amt1 = cand;
                    for (int tries = 0; tries < 4; ++tries) {
                        ExactScalar chk = aAfter;
                        chk.add(evalLifInflowGain(gamma, tau0, amt1));
                        if (chk.cmp(theta) >= 0 || amt1.cmp(tAmt) >= 0) break;
                        const double curD = amt1.toDouble();
                        if (!std::isfinite(curD)) { amt1 = tAmt; break; }
                        ExactScalar nextC(std::nextafter(curD, std::numeric_limits<double>::infinity()));
                        if (nextC.cmp(tAmt) > 0) nextC = tAmt;
                        amt1 = nextC;
                    }
                }
            }

            // Pre-reserve NodeLeak key + unhandledChs + channelArena BEFORE splitHeadToken so OOM
            // cannot split the head token and then fail mid-decay!
            if (gamma > 0.0) {
                (void)internUnhandledKey(UnhandledKey{UnhandledKeyKind::NodeLeak, v, 0u, 0u, 0u});
                unhandledChs.reserve(unhandledChs.size() + 1u);
                channelArena.reserve(1u);
            }
            splitHeadToken(amt1, tau0, remAfter);
            decaySingleLifNode(v, theta, gamma, tau0, tickDt);
            accumulateHeadToNode(gamma);
            fireWhileReady(v, theta, remAfter, fuel);
        } else {
            decaySingleLifNode(v, theta, gamma, tRemDt, tickDt);
            accumulateHeadToNode(gamma);
            fireWhileReady(v, theta, tRemDt, fuel);
        }
    } else {
        accumulateHeadToNode(gamma);
        fireWhileReady(v, theta, tRemDt, fuel);
    }
}

uint32_t OgmrRunImpl::resolveCascade(double tickDt, uint32_t fuel) {
    while (fuel > 0u) {
        promotePassThrough();
        if (pendingTokens.empty()) {
            bool fired = false;
            for (uint32_t v = 0; v < graph->nCV; ++v) {
                const auto& cn = graph->nodes[v];
                if (cn.kind == CoreNodeKind::Lif && cn.threshold > 0.0 &&
                    nodeAcc[v].cmp(cn.threshold) >= 0) {
                    --fuel;
                    const AlignedLocusBuf fireLoc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
                    fireFromNode(v, ExactScalar(cn.threshold), tickDt, fireLoc);
                    fired = true;
                    break;
                }
            }
            if (!fired) return fuel; // Quiescent without consuming fuel
            continue;
        }

        --fuel;
        const uint32_t v = pendingTokens.front().targetNode;
        const uint32_t tokM = pendingTokens.front().measureIdx;
        const double tokRemDt = pendingTokens.front().remDt;
        const auto& nd = graph->nodes[v];

        if (tokM != nd.measureIdx) {
            const CompiledConvRoute* rt = graph->lexicon->getRoute(tokM, nd.measureIdx);
            if (rt) {
                convertHeadAlong(*rt, tokRemDt);
            } else {
                dropHeadUnhandled(tokRemDt, std::nullopt);
            }
            continue;
        }

        if (nd.kind == CoreNodeKind::Router) {
            routeHeadInternal(tokRemDt);
        } else if (nd.kind == CoreNodeKind::Lif) {
            coalesceWithHead();
            if (stepMode == OGMR_STEP_MODE_FIXED) {
                const double remDt = pendingTokens.front().remDt;
                accumulateHeadToNode(nd.leak);
                fireWhileReady(v, nd.threshold, remDt, fuel);
            } else {
                resolveLifExactStep(v, nd.threshold, nd.leak, tickDt, fuel);
            }
        } else {
            coalesceWithHead();
            const auto& tC = pendingTokens.front();
            if (tC.zeroHops >= graph->nCV && quantumEpsilon > 0.0 &&
                ScaledPos::cmp(tC.amount.toScaledPos(),
                               ScaledPos::mul(ScaledPos::fromDouble(quantumEpsilon), tC.refScale.toScaledPos())) < 0) {
                std::optional<uint32_t> pKey;
                if (tC.isContinuous) {
                    pKey = internUnhandledKey(UnhandledKey{
                        UnhandledKeyKind::RouterSpill, v, 0u, 0u, tC.streamKeyIdx});
                }
                dropHeadUnhandled(tC.remDt, pKey);
            } else {
                feedHeadToOutCh(v, tickDt);
            }
        }
    }
    return 0u;
}

void OgmrRunImpl::runStage2Wave(double tickDt, uint32_t& fuel, CoreVec<uint32_t>& steppedEdges) {
    const size_t waveBound = intBufs.size() + graph->edges.size() + static_cast<size_t>(fuel) + 16u;
    for (size_t iter = 0; iter < waveBound; ++iter) {
        if (fuel == 0u) return;

        bool found = false;
        uint32_t bestRank = 0;
        uint32_t bestPrio = 0;
        bool bestIsOut = false;
        uint32_t bestId = 0;

        auto consider = [&](uint32_t rk, uint32_t prio, bool isOut, uint32_t id) noexcept {
            if (!found || rk < bestRank || (rk == bestRank && prio < bestPrio)) {
                found = true;
                bestRank = rk;
                bestPrio = prio;
                bestIsOut = isOut;
                bestId = id;
            }
        };

        for (const auto& b : intBufs) {
            if (!b.q.isPositive() || !(b.availDt > 0.0)) continue;
            if (std::find(steppedEdges.begin(), steppedEdges.end(), b.edgeId) != steppedEdges.end()) {
                continue;
            }
            const uint32_t rk = (b.edgeId < graph->edges.size())
                                    ? coreEdgeStage2Rank(*graph, graph->edges[b.edgeId])
                                    : 0u;
            consider(rk, 1u, false, b.edgeId);
        }

        for (const auto& c : outChannels) {
            if (c.closed || c.steppedThisTick || !c.q.isPositive()) continue;
            const bool isInf = std::isinf(c.effB) && c.effB > 0.0;
            if (isInf) {
                consider(coreNodeStage2Rank(*graph, c.nodeIdx), 0u, true, c.channelId);
            } else if (c.availDt > 0.0 && c.effB != 0.0) {
                consider(coreNodeStage2Rank(*graph, c.nodeIdx), 2u, true, c.channelId);
            }
        }

        if (!found) return;

        if (!bestIsOut) {
            steppedEdges.reserve(steppedEdges.size() + 1u);
            stepOneIntBuf(bestId);
            fuel = resolveCascade(tickDt, fuel);
            steppedEdges.push_back(bestId);
        } else {
            double avail = 0.0;
            for (const auto& c : outChannels) {
                if (c.channelId == bestId && !c.closed) {
                    avail = c.availDt;
                    break;
                }
            }
            settleOutChAt(bestId, avail, /*forceCloseIfEmpty=*/false,
                          /*isWakeAtZero=*/false, /*closeRemDt=*/avail);
            fuel = resolveCascade(tickDt, (fuel > 0u) ? (fuel - 1u) : 0u);
        }
    }
}

void OgmrRunImpl::flushPersistentUnhandled() {
    const double kMaxD = std::numeric_limits<double>::max();
    for (auto& u : unhandledChs) {
        if (u.closed || !u.pendingAmt.isPositive()) continue;
        const double dt = u.pendingDt;
        // Drain any excess strictly above DBL_MAX in exact DBL_MAX slices so > DBL_MAX spills never truncate,
        // then emit the final <= DBL_MAX single-rounded binary64 budget in one coalesced stepChannel call!
        while (u.pendingAmt.cmp(kMaxD) > 0) {
            u.pendingAmt.sub(kMaxD);
            u.pendingAmt.clampNonneg();
            (void)dispatchStep(u.handle, OGMR_CHANNEL_DIRECTION_OUT, u.measureIdx,
                               OGMR_CONCEPT_ID_NONE, nullptr, dt, kMaxD, u.locus);
        }
        if (u.pendingAmt.isPositive()) {
            const double amt = clampFiniteBudget(u.pendingAmt);
            u.pendingAmt.clear();
            u.pendingDt = 0.0;
            if (amt > 0.0) {
                (void)dispatchStep(u.handle, OGMR_CHANNEL_DIRECTION_OUT, u.measureIdx,
                                   OGMR_CONCEPT_ID_NONE, nullptr, dt, amt, u.locus);
            }
        } else {
            u.pendingDt = 0.0;
        }
    }
}

bool OgmrRunImpl::emitMaxActDiag(const CoreVec<uint32_t>& steppedEdges, uint32_t fuelFinal) {
    if (fuelFinal != 0u) return false;

    bool hasUnfinished = !pendingTokens.empty() || hasReadyLifNode();
    if (!hasUnfinished) {
        for (const auto& b : intBufs) {
            if (b.q.isPositive() && b.availDt > 0.0 &&
                std::find(steppedEdges.begin(), steppedEdges.end(), b.edgeId) == steppedEdges.end()) {
                hasUnfinished = true;
                break;
            }
        }
    }
    if (!hasUnfinished) {
        for (const auto& c : outChannels) {
            const bool isInf = std::isinf(c.effB) && c.effB > 0.0;
            if (!c.closed && !c.steppedThisTick && c.q.isPositive() &&
                (isInf || (c.availDt > 0.0 && c.effB != 0.0))) {
                hasUnfinished = true;
                break;
            }
        }
    }

    if (hasUnfinished) {
        const double lim = static_cast<double>(maxActivationsPerStep);
        emitDiagnostic(OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT, nullptr, lim, lim);
        return true;
    }
    return false;
}

void OgmrRunImpl::closeDrainedChannels(double dt, bool hitLimit) {
    bool hasOpenIn = false;
    for (const auto& c : inChannels) {
        if (!c.closed) { hasOpenIn = true; break; }
    }
    bool hasIntBuf = false;
    for (const auto& b : intBufs) {
        if (b.q.isPositive()) { hasIntBuf = true; break; }
    }
    bool hasActiveOutQ = false;
    for (const auto& c : outChannels) {
        if (!c.closed && c.q.isPositive()) { hasActiveOutQ = true; break; }
    }
    const bool hasPending = !pendingTokens.empty();
    const bool hasReadyLif = hasReadyLifNode();
    const bool truncatedUpstream = hitLimit || hasPending || hasReadyLif;
    const bool canFeedMore = hasOpenIn || hasIntBuf || hasActiveOutQ || truncatedUpstream;
    const bool timeElapsed = (dt > 0.0);

    CoreVec<uint32_t> toCloseIds{CoreAllocator<uint32_t>{alloc}};
    for (const auto& c : outChannels) {
        if (!c.closed && c.q.isZero() &&
            (!canFeedMore || (timeElapsed && !c.fedThisTick && !truncatedUpstream))) {
            toCloseIds.push_back(c.channelId);
        }
    }
    for (uint32_t cid : toCloseIds) {
        settleOutChAt(cid, 0.0, /*forceCloseIfEmpty=*/true,
                      /*isWakeAtZero=*/false, /*closeRemDt=*/0.0);
    }

    // Re-evaluate active sources for persistent OUT(NONE) channel closing
    bool hasOpenIn1 = false;
    for (const auto& c : inChannels) {
        if (!c.closed) { hasOpenIn1 = true; break; }
    }
    bool hasOpenOut1 = false;
    for (const auto& c : outChannels) {
        if (!c.closed) { hasOpenOut1 = true; break; }
    }
    bool hasIntBuf1 = false;
    for (const auto& b : intBufs) {
        if (b.q.isPositive()) { hasIntBuf1 = true; break; }
    }
    const bool truncated1 = hitLimit || !pendingTokens.empty() || hasReadyLifNode();
    bool hasLeaking1 = false;
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        const auto& cn = graph->nodes[v];
        if (cn.kind == CoreNodeKind::Lif && cn.leak > 0.0 && nodeAcc[v].isPositive()) {
            hasLeaking1 = true;
            break;
        }
    }
    const bool anyActiveSource = hasOpenIn1 || hasOpenOut1 || hasIntBuf1 || truncated1 || hasLeaking1;

    for (auto& u : unhandledChs) {
        if (!u.closed && (!anyActiveSource || (timeElapsed && !u.fedThisTick && !truncated1))) {
            u.closed = true;
            dispatchClose(u.handle, OGMR_CHANNEL_DIRECTION_OUT, u.measureIdx,
                          OGMR_CONCEPT_ID_NONE, OGMR_CLOSE_REASON_DEPLETED, nullptr, u.locus);
        }
    }
}

void OgmrRunImpl::checkTerminationAndFlush() {
    if (status == OGMR_RUN_STATE_CANCELLED) return;

    for (const auto& c : inChannels) { if (!c.closed) return; }
    for (const auto& c : outChannels) { if (!c.closed) return; }
    for (const auto& u : unhandledChs) { if (!u.closed) return; }
    for (const auto& b : intBufs) { if (b.q.isPositive()) return; }
    if (!pendingTokens.empty()) return;
    if (hasReadyLifNode()) return;
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        const auto& cn = graph->nodes[v];
        if (cn.kind == CoreNodeKind::Lif && cn.leak > 0.0 && nodeAcc[v].isPositive()) return;
    }

    // Dead-state flush of remaining non-leaky sub-threshold LIF accumulators
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        if (nodeAcc[v].isPositive()) {
            leakNode(v, nodeAcc[v], 0.0, false);
        }
    }
    status = OGMR_RUN_STATE_FINISHED;
}

/* ========================================================================= */
/* Stage 0 & Stage 1 Drivers                                                 */
/* ========================================================================= */

void OgmrRunImpl::ensureInEntriesOpened() {
    if (nextAutoInIdx >= graph->inEntries.size()) return;

    // Reserve full capacity BEFORE exposing any handle or advancing nextAutoInIdx
    inChannels.reserve(graph->inEntries.size());
    while (nextAutoInIdx < graph->inEntries.size()) {
        const auto& entry = graph->inEntries[nextAutoInIdx];
        const uint32_t stateIdx = static_cast<uint32_t>(inChannels.size());
        const uint32_t cid = nextChannelId;

        // Pre-stage provisional InChState (including fallible initLocus copy) BEFORE arena alloc & openChannel!
        InChState provisional(alloc);
        provisional.locus = initLocus;
        OgmrChannelImpl* handle = channelArena.allocate(
            this, cid, ChannelRole::In, stateIdx, true);

        // Commit provisional entry atomically (noexcept) BEFORE calling openChannel
        nextChannelId = cid + 1u;
        ++nextAutoInIdx;
        provisional.channelId  = cid;
        provisional.handle     = handle;
        provisional.targetNode = entry.targetNode;
        provisional.measureIdx = entry.measureIdx;
        provisional.effB       = std::numeric_limits<double>::infinity();
        provisional.closed     = false;
        provisional.woken      = false;
        inChannels.push_back(std::move(provisional)); // noexcept (reserved)

        OpenReplyLocal rep = dispatchOpen(handle, OGMR_CHANNEL_DIRECTION_IN, entry.measureIdx,
                                          OGMR_CONCEPT_ID_NONE, nullptr, entry.topoB,
                                          inChannels[stateIdx].locus);
        // All post-open updates are noexcept (move-assign of AlignedLocusBuf never allocates!)
        inChannels[stateIdx].effB = rep.effB;
        if (rep.hasNewLocus) {
            inChannels[stateIdx].locus = std::move(rep.newLocus);
        }
        const bool closed0 = rep.shouldClose || (rep.effB == 0.0);
        inChannels[stateIdx].closed = closed0;
        if (closed0) {
            dispatchClose(handle, OGMR_CHANNEL_DIRECTION_IN, entry.measureIdx,
                          OGMR_CONCEPT_ID_NONE, OGMR_CLOSE_REASON_BY_WORLD, nullptr,
                          inChannels[stateIdx].locus);
        }
    }
}

void OgmrRunImpl::resetTickFlags(double dt) {
    for (double& d : nodeDecayedDt) d = 0.0;
    for (auto& b : intBufs) b.availDt = dt;
    for (auto& c : outChannels) {
        c.fedThisTick = false;
        c.steppedThisTick = false;
        c.availDt = (!c.closed && c.q.isPositive()) ? dt : 0.0;
    }
    for (auto& u : unhandledChs) {
        // Preserve any queued pendingAmt from a prior OOM-interrupted step so notifications are never lost!
        u.fedThisTick = u.pendingAmt.isPositive();
    }
}

void OgmrRunImpl::wakeInChannels() {
    for (auto& ch : inChannels) {
        if (ch.closed || !ch.woken) continue;
        StepReplyLocal rep = dispatchStep(ch.handle, OGMR_CHANNEL_DIRECTION_IN, ch.measureIdx,
                                          OGMR_CONCEPT_ID_NONE, nullptr, 0.0, 0.0, ch.locus);
        if (!std::isfinite(rep.amount) || rep.amount != 0.0) {
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED, ch.handle, rep.amount, 0.0);
        }
        if (rep.hasNewLocus) {
            ch.locus = std::move(rep.newLocus);
        }
        ch.woken = false;
        if (rep.shouldClose) {
            ch.closed = true;
            dispatchClose(ch.handle, OGMR_CHANNEL_DIRECTION_IN, ch.measureIdx,
                          OGMR_CONCEPT_ID_NONE, OGMR_CLOSE_REASON_BY_WORLD, nullptr, ch.locus);
        }
    }
}

void OgmrRunImpl::wakeOutChannels(double dt) {
    CoreVec<uint32_t> wokenOutIds{CoreAllocator<uint32_t>{alloc}};
    for (const auto& c : outChannels) {
        if (!c.closed && c.woken) {
            wokenOutIds.push_back(c.channelId);
        }
    }
    for (uint32_t cid : wokenOutIds) {
        settleOutChAt(cid, 0.0, /*forceCloseIfEmpty=*/false,
                      /*isWakeAtZero=*/true, /*closeRemDt=*/dt);
    }
}

void OgmrRunImpl::stepInChannels(double dt) {
    const double kInf = std::numeric_limits<double>::infinity();
    for (auto& ch : inChannels) {
        if (ch.closed) continue;

        // Pre-reserve streamKeys & pendingTokens BEFORE stepChannel so accepted supply cannot be dropped on OOM
        streamKeys.reserve(streamKeys.size() + 1u);
        pendingTokens.reserve(pendingTokens.size() + 1u);

        double supplied = 0.0;
        bool isClosing = false;
        const bool isInf = std::isinf(ch.effB) && ch.effB > 0.0;

        if (isInf) {
            StepReplyLocal rep = dispatchStep(ch.handle, OGMR_CHANNEL_DIRECTION_IN, ch.measureIdx,
                                              OGMR_CONCEPT_ID_NONE, nullptr, dt, kInf, ch.locus);
            if (!std::isfinite(rep.amount) || rep.amount < 0.0) {
                supplied = 0.0;
                emitDiagnostic(OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED, ch.handle, rep.amount, 0.0);
            } else {
                supplied = rep.amount;
            }
            if (rep.hasNewLocus) ch.locus = std::move(rep.newLocus);
            isClosing = rep.shouldClose;
        } else {
            const double cap = ch.effB * dt;
            if (cap > 0.0) {
                StepReplyLocal rep = dispatchStep(ch.handle, OGMR_CHANNEL_DIRECTION_IN, ch.measureIdx,
                                                  OGMR_CONCEPT_ID_NONE, nullptr, dt, cap, ch.locus);
                if (!std::isfinite(rep.amount) || rep.amount < 0.0) {
                    supplied = 0.0;
                    emitDiagnostic(OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED, ch.handle, rep.amount, 0.0);
                } else if (rep.amount > cap) {
                    supplied = cap;
                    emitDiagnostic(OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED, ch.handle, rep.amount, cap);
                } else {
                    supplied = rep.amount;
                }
                if (rep.hasNewLocus) ch.locus = std::move(rep.newLocus);
                isClosing = rep.shouldClose;
            } else {
                supplied = 0.0;
                isClosing = false;
            }
        }

        ch.woken = false;
        if (isClosing) {
            ch.closed = true;
            dispatchClose(ch.handle, OGMR_CHANNEL_DIRECTION_IN, ch.measureIdx,
                          OGMR_CONCEPT_ID_NONE, OGMR_CLOSE_REASON_BY_WORLD, nullptr, ch.locus);
        }

        const bool isCont = isInf ? (!isClosing) : (ch.effB > 0.0);
        if (supplied > 0.0) {
            const uint32_t skIdx = internStreamKey(StreamKey{
                StreamKeyKind::InCh, ch.channelId, 0u, 0u});
            injectInflow(ch.targetNode, ch.measureIdx, supplied, ch.locus, isCont, skIdx, dt);
        }
    }
}

/* ========================================================================= */
/* Public Step / Cancel / Wake Entry Points                                  */
/* ========================================================================= */

OgmrStatus OgmrRunImpl::step(double dTau) {
    // Exact guard precedence from ApiContract.lean: REENTRANT_CALL -> INVALID_ARGUMENT -> INVALID_STATE
    if (activeCallbackDepth > 0u) {
        return OGMR_STATUS_REENTRANT_CALL;
    }
    if (!std::isfinite(dTau) || dTau < 0.0) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    if (status != OGMR_RUN_STATE_ACTIVE) {
        return OGMR_STATUS_INVALID_STATE;
    }

    // Guard the ENTIRE step operation (including custom allocator hooks!) against per-Run reentry
    // while leaving distinct concurrent Runs completely independent.
    CallbackGuard opGuard(*this);

    const double dt = clampNonneg(dTau);

    // Stage 0: Open auto-IN on first step, reset tick flags, settle wakes, resolve cascade
    ensureInEntriesOpened();
    resetTickFlags(dt);
    wakeInChannels();
    wakeOutChannels(dt);
    uint32_t fuel = resolveCascade(dt, maxActivationsPerStep);

    // Stage 1: Step IN channels, FIXED decay, resolve cascade
    stepInChannels(dt);
    if (stepMode == OGMR_STEP_MODE_FIXED) {
        decayAllNodes(dt, /*useRemaining=*/false);
    }
    fuel = resolveCascade(dt, fuel);

    // Stage 2: Condensation-DAG causal wave, post-wave cascade, EXACT_SUBSTEP remaining decay,
    // persistent OUT(NONE) flush, maxActivationsPerStep diagnostic
    CoreVec<uint32_t> steppedEdges{CoreAllocator<uint32_t>{alloc}};
    runStage2Wave(dt, fuel, steppedEdges);
    fuel = resolveCascade(dt, fuel);
    if (stepMode == OGMR_STEP_MODE_EXACT_SUBSTEP) {
        decayAllNodes(dt, /*useRemaining=*/true);
    }
    flushPersistentUnhandled();
    const bool hitLimit = emitMaxActDiag(steppedEdges, fuel);

    // Stage 3: Drain close & termination + dead-state flush
    closeDrainedChannels(dt, hitLimit);
    checkTerminationAndFlush();
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrRunImpl::cancel() {
    if (activeCallbackDepth > 0u) {
        return OGMR_STATUS_REENTRANT_CALL;
    }
    if (status != OGMR_RUN_STATE_ACTIVE) {
        return OGMR_STATUS_INVALID_STATE;
    }

    // Zero allocations + guarded against reentrancy for entire cancel operation
    CallbackGuard opGuard(*this);

    status = OGMR_RUN_STATE_CANCELLED;
    for (auto& c : inChannels) {
        if (!c.closed) {
            c.closed = true;
            c.woken = false;
            dispatchClose(c.handle, OGMR_CHANNEL_DIRECTION_IN, c.measureIdx,
                          OGMR_CONCEPT_ID_NONE, OGMR_CLOSE_REASON_CANCELLED, nullptr, c.locus);
        }
    }
    for (auto& c : outChannels) {
        if (!c.closed) {
            c.closed = true;
            c.woken = false;
            dispatchClose(c.handle, OGMR_CHANNEL_DIRECTION_OUT, c.measureIdx,
                          c.conceptId, OGMR_CLOSE_REASON_CANCELLED,
                          &graph->nodes[c.nodeIdx].clampedParams, c.locus);
        }
    }
    // Cancel contract (ogmr.h / Step.lean): ZERO stepChannel callbacks during cancel; close directly with CANCELLED.
    for (auto& u : unhandledChs) {
        if (!u.closed) {
            u.closed = true;
            u.pendingAmt.clear();
            u.pendingDt = 0.0;
            dispatchClose(u.handle, OGMR_CHANNEL_DIRECTION_OUT, u.measureIdx,
                          OGMR_CONCEPT_ID_NONE, OGMR_CLOSE_REASON_CANCELLED, nullptr, u.locus);
        }
    }
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrRunImpl::wakeChannel(OgmrChannelImpl* ch) {
    if (activeCallbackDepth > 0u) {
        return OGMR_STATUS_REENTRANT_CALL;
    }
    if (!ch || ch->ownerRun != this || status != OGMR_RUN_STATE_ACTIVE ||
        !ch->isOpen || ch->role == ChannelRole::OutNone) {
        return OGMR_STATUS_INVALID_STATE;
    }
    if (ch->role == ChannelRole::In) {
        if (ch->stateIndex >= inChannels.size()) return OGMR_STATUS_INVALID_STATE;
        auto& ic = inChannels[ch->stateIndex];
        if (ic.handle != ch || ic.closed) return OGMR_STATUS_INVALID_STATE;
        ic.woken = true;
        return OGMR_STATUS_OK;
    }
    if (ch->role == ChannelRole::OutConcept) {
        if (ch->stateIndex >= outChannels.size()) return OGMR_STATUS_INVALID_STATE;
        auto& oc = outChannels[ch->stateIndex];
        if (oc.handle != ch || oc.closed) return OGMR_STATUS_INVALID_STATE;
        oc.woken = true;
        return OGMR_STATUS_OK;
    }
    return OGMR_STATUS_INVALID_STATE;
}
