#include "runtime.hpp"

#include <algorithm>
#include <atomic>
#include <cmath>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <exception>

namespace ogmr::detail {
using EdgeShares = CoreVec<std::pair<uint32_t, ExactScalar>>;
using PieceShares = CoreVec<EdgeShares>;
}

struct OgmrRunImpl::StepMatchPrealloc {
    struct StagedSlot {
        uint32_t slotSkIdx = 0;
        ogmr::detail::AlignedLocusBuf hitLocus;
        ogmr::detail::EdgeShares allocs;
        ogmr::detail::PieceShares prefixes;
        ogmr::detail::ExactScalar rem;
        ogmr::detail::ExactScalar quantity;
        std::optional<ogmr::detail::ExactPosRat> gainRat;
        double matchBias = 0.0;
        double colRemFrac = 0.0;
        bool colExact = true;
        ogmr::detail::CoreVec<ogmr::detail::ExactScalar> refCopies;
        ogmr::detail::ZeroVisitPool zeroRejPool;
        uint32_t pKeyIdx = 0;

        explicit StagedSlot(ogmr::detail::AllocState a) noexcept
            : hitLocus(a), allocs(a), prefixes(a), rem(a), quantity(a), refCopies(a), zeroRejPool(a) {}
    };

    OgmrRunImpl* run = nullptr;
    uint32_t nodeIdx = 0;
    uint32_t channelId = 0;
    uint32_t skIdx = 0;
    const ogmr::detail::CoreVec<uint32_t>* matchEdgeIds = nullptr;
    const ogmr::detail::CoreVec<size_t>* matchExistingBufIdx = nullptr;
    int64_t shareBase = 0;
    int64_t shareEnd = 0;
    uint64_t matchNormRangeWords = 0;
    uint64_t matchNormSrcWords = 0;
    const ogmr::detail::ExactScalar* outRef = nullptr;
    uint32_t measureIdx = 0;
    size_t pieceCount = 1;
    size_t matchInfTokens = 0;
    size_t chZeroRejSize = 0;
    size_t matchFinEdges = 0;
    size_t basePending = 0;
    size_t baseIntBufs = 0;
    size_t baseSpills = 0;
    size_t newMatchSpills = 0;
    bool matchCanSpill = false;
    bool alwaysContinuous = false;
    ogmr::detail::CoreVec<StagedSlot>* stagedMatches = nullptr;
    ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>* allMatchToks = nullptr;
    ogmr::detail::CoreVec<ogmr::detail::IntBufState>* matchSparePools = nullptr;
    std::optional<ogmr::detail::ExactPosRat>* matchGainTotal = nullptr;
    ogmr::detail::ExactScalar::PipePrefixScratch* matchNormScratch = nullptr;
    ogmr::detail::CoreVec<size_t>* matchInexactIdx = nullptr;
};

namespace ogmr::detail {

static void prepareShares(EdgeShares& shares, const CoreVec<uint32_t>& edges, uint64_t words) {
    shares.clear();
    shares.reserve(edges.size());
    for (uint32_t ei : edges) {
        shares.emplace_back(ei, ExactScalar(shares.allocState()));
        shares.back().second.reserveWords(words);
    }
}

static void preparePrefixes(PieceShares& prefixes, size_t count,
                            const CoreVec<uint32_t>& edges, uint64_t words) {
    if (edges.empty()) return;
    prefixes.reserve(count - 1);
    for (size_t i = 1; i < count; ++i) {
        prepareShares(prefixes.emplace_back(prefixes.allocState()), edges, words);
    }
}

static void prepareVisits(ZeroVisitPool& pool, size_t count, size_t capacity) {
    pool.reserve(count);
    for (size_t i = 0; i < count; ++i) pool.emplace_back(pool.allocState()).reserve(capacity);
}

static void prepareRefs(CoreVec<ExactScalar>& copies, size_t count, const ExactScalar& ref) {
    if (!ref.hasExt()) return;
    copies.reserve(count);
    for (size_t i = 0; i < count; ++i) copies.push_back(ref);
}

static void assignRef(ExactScalar& dst, const ExactScalar& ref, CoreVec<ExactScalar>* copies) noexcept {
    if (ref.hasExt()) {
        dst = std::move(copies->back());
        copies->pop_back();
    } else {
        dst.assignNoAlloc(ref);
    }
}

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
        if (frame->state.matches.size() >= UINT32_MAX) return OGMR_STATUS_OUT_OF_MEMORY;
        const uint32_t slot = static_cast<uint32_t>(frame->state.matches.size());
        MatchReportItem item(frame->state.alloc, hitLocus, gain);
        growReserve(frame->state.matches, static_cast<size_t>(slot) + 1u);

        if (OgmrRunImpl::StepMatchPrealloc* pre = frame->matchPre) {
            const size_t nextM = static_cast<size_t>(slot) + 1u;
            OgmrRunImpl::StepMatchPrealloc::StagedSlot sm(frame->state.alloc);
            const auto words = expDistance(pre->shareEnd, pre->shareBase);
            sm.rem.reserveWords(words);
            sm.quantity.reserveWords(words);
            std::optional<ExactPosRat> nextGainTotal;
            if (gain > 0.0) {
                sm.gainRat.emplace(ExactPosRat::fromPositiveDouble(frame->state.alloc, gain));
                if (pre->matchGainTotal) {
                    nextGainTotal.emplace(pre->matchGainTotal->has_value()
                        ? ExactPosRat::add(**pre->matchGainTotal, *sm.gainRat)
                        : *sm.gainRat);
                    nextGainTotal->reduce();
                    if (pre->matchNormScratch && !nextGainTotal->isZero()) {
                        pre->matchNormScratch->reserveRatioFloor(
                            pre->matchNormRangeWords, pre->matchNormSrcWords, 2u,
                            nextGainTotal->num.limbCount());
                    }
                }
            }
            prepareShares(sm.allocs, *pre->matchEdgeIds, words);
            preparePrefixes(sm.prefixes, pre->pieceCount, *pre->matchEdgeIds, words);
            prepareRefs(sm.refCopies, pre->matchInfTokens, *pre->outRef);
            prepareVisits(sm.zeroRejPool, pre->matchInfTokens, checkedAddSize(pre->chZeroRejSize, 3u));
            sm.slotSkIdx = pre->run->internStreamKey(
                StreamKey{StreamKeyKind::MatchSlot, pre->channelId, slot, pre->skIdx});
            sm.pKeyIdx = pre->run->internUnhandledKey(
                UnhandledKey{UnhandledKeyKind::MatchSpill, pre->nodeIdx, slot, 0u, pre->skIdx});

            auto* u = pre->run->findOpenUnhandled(pre->measureIdx, sm.pKeyIdx);
            if (u) {
                auto& dest = u->pendingAmt;
                const auto end = dest.isZero() ? pre->shareEnd : std::max(dest.endWord() + 1, pre->shareEnd);
                dest.reserveRange(pre->shareBase, end);
            }
            growReserve(*pre->stagedMatches, nextM);
            if (pre->matchInexactIdx) growReserve(*pre->matchInexactIdx, nextM);
            if (pre->matchInfTokens > 0u) {
                const size_t totalMatchInf = checkedMulSize(nextM, pre->matchInfTokens);
                growReserve(*pre->allMatchToks, totalMatchInf);
                growReserve(pre->run->pendingTokens, checkedAddSize(pre->basePending, totalMatchInf));
            }
            if (pre->matchFinEdges > 0u) {
                // Each finite edge has one queue shared by all contacts and pieces.
                const size_t additions = checkedMulSize(nextM, pre->pieceCount);
                pre->run->intBufs.reserve(checkedAddSize(pre->baseIntBufs, pre->matchFinEdges));
                for (size_t k : *pre->matchExistingBufIdx) {
                    auto& ib = pre->run->intBufs[k];
                    growReserve(ib.pendingLoci, checkedAddSize(ib.pendingLoci.size(), checkedAddSize(additions, 1u)));
                    growReserve(ib.arrivals, checkedAddSize(ib.arrivals.size(), additions));
                }
                auto& spares = *pre->matchSparePools;
                growReserve(spares, pre->matchFinEdges);
                if (spares.size() < pre->matchFinEdges) {
                    spares.clear();
                    for (const auto ei : *pre->matchEdgeIds) {
                        const auto& edge = pre->run->graph->edges[ei];
                        if (std::isinf(edge.bandwidth)) continue;
                        IntBufState spare(frame->state.alloc);
                        spare.edgeId = edge.edgeId;
                        spare.q.reserveRange(pre->shareBase, pre->shareEnd);
                        spares.push_back(std::move(spare));
                    }
                }
                for (auto& spare : spares) {
                    growReserve(spare.pendingLoci, additions);
                    growReserve(spare.arrivals, additions);
                }
            }
            size_t nextNewSpills = pre->newMatchSpills;
            if (pre->matchCanSpill) {
                const bool needsNewSink = !(pre->alwaysContinuous && u);
                nextNewSpills = checkedAddSize(nextNewSpills, static_cast<size_t>(needsNewSink));
                pre->run->reserveChannelSlots(checkedAddSize(pre->baseSpills, nextNewSpills));
            }

            // Commit atomically (100% noexcept after all reservations succeed!)
            pre->stagedMatches->push_back(std::move(sm));
            if (pre->matchGainTotal && nextGainTotal) *pre->matchGainTotal = std::move(nextGainTotal);
            pre->newMatchSpills = nextNewSpills;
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

void clearRunReleaseFrames(const OgmrRunImpl* run) noexcept {
    for (auto* f = t_releaseTop; f; f = f->prev)
        if (f->run == run) f->run = nullptr;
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

inline double projectMergeWeight(ScaledPos w, int64_t shiftExp2) noexcept {
    if (w.isZero()) return 0.0;
    ScaledPos s = w;
    if (shiftExp2 != 0 && !s.isInf) {
        s.exp2 += shiftExp2;
    }
    const double d = s.toDouble();
    if (!std::isfinite(d)) return std::numeric_limits<double>::max();
    if (!(d > 0.0)) return std::numeric_limits<double>::denorm_min();
    return d;
}

inline bool isOutOfNormalDoubleRange(ScaledPos w) noexcept {
    if (w.isZero()) return false;
    // Normal doubles [2^-1022, DBL_MAX] have frexp exponent in [-1021, 1024] (e.g. frexp(2^1023) = (0.5, 1024)).
    return w.isInf || w.exp2 < -1021 || w.exp2 > 1024 || !w.fitsFiniteDouble();
}

inline double clampFiniteBudget(const ExactScalar& x) noexcept {
    const double kMaxD = std::numeric_limits<double>::max();
    if (!x.isPositive()) return 0.0;
    const double d = x.toDouble();
    return std::isfinite(d) ? d : kMaxD;
}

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

ExactScalar evalSplitAmt1(const ExactScalar& amt, double tau, double dTau, bool = false) {
    if (!amt.isPositive() || !(tau > 0.0) || !(dTau > 0.0)) return ExactScalar{};
    if (tau >= dTau) return amt;
    const int64_t span = std::max<int64_t>(0, amt.baseWord() * 32 + amt.topBit() - amt.lowestBit());
    const auto prec = std::clamp<int64_t>(span + 64, ExactScalar::kFracBits, 8192);
    auto result = ExactScalar::fromPipePrefix(splitPrefixRatio(amt, tau, dTau), prec);
    if (result.cmp(amt) > 0) result = amt;
    return result;
}

ExactScalar sliceQtyExact(const ExactScalar& q, double dt, double bw) {
    if (!q.isPositive()) return ExactScalar{};
    if (std::isinf(bw) && bw > 0.0) return q;
    if (!(bw > 0.0) || !(dt > 0.0)) return ExactScalar{};
    ExactScalar cap(q.allocState());
    cap.assignNoAlloc(exactDoubleProduct(bw, dt));
    return q.cmp(cap) <= 0 ? q : cap;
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
        const ExactScalar amt1 = evalSplitAmt1(amt, tau, dTau, true);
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

// Sub-grid amounts can still be recovered by conversion on a path to an
// exit. Floor them only in a zero-delay cycle or a closed component.
bool useCycleFloor(const OgmrGraphImpl& g, uint32_t v) noexcept {
    return g.zeroActiveReaches(v, v) || (g.reaches(v, v) && g.exitDist[v] == UINT32_MAX);
}

int64_t cycleGridExponent(const OgmrGraphImpl& graph, uint32_t node) {
    return checkedExponent(-ExactScalar::kFracBits, -graph.nodeExitConvShift[node]);
}

ExactPosRat convertForRouting(const OgmrGraphImpl& g, uint32_t fromMeasure, uint32_t dst,
                              const ExactPosRat& amount) {
    const auto toMeasure = g.nodes[dst].measureIdx;
    if (fromMeasure == toMeasure) return amount;
    const auto* route = g.lexicon->getRoute(fromMeasure, toMeasure);
    if (!route) return ExactPosRat::zero(amount.allocState());
    return ExactPosRat::mul(amount, route->exactRateProd);
}

// Rule 4 guarantees positive pivots for the instantaneous system. Delayed
// returns can make it singular. Keep arithmetic failures distinguishable
// from singularity so the caller can retry an interrupted preparation.
bool trySolveRouterVisits(CoreVec<ExactSignedRat>& matrix, CoreVec<ExactSignedRat>& rhs,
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
        assert(!rhs[r].isNeg());
    }
    return true;
} catch (...) {
    if (failure) *failure = std::current_exception();
    return false;
}

// The same normalized router transfer matrix serves pending event credits
// and the two time horizons of an indivisible atom. Stop at the first LIF.
struct RouterVisits {
    using S = ExactSignedRat;
    const OgmrGraphImpl& g;
    AllocState alloc;
    CoreVec<uint32_t> routers, index;
    CoreVec<S> rhs;
    bool hasFiniteRouterEdge = false;
    bool hasFiniteLifEdge = false;

    RouterVisits(const OgmrGraphImpl& graph, AllocState a)
        : g(graph), alloc(a), routers(a), index(a), rhs(a) {}

    uint32_t activate(uint32_t u) {
        if (index.empty()) index.assign(g.nCV, UINT32_MAX);
        if (index[u] == UINT32_MAX) {
            index[u] = static_cast<uint32_t>(routers.size());
            routers.push_back(u);
            rhs.emplace_back(alloc);
        }
        return index[u];
    }

    void inject(uint32_t u, ExactPosRat amount) {
        const auto j = activate(u);
        rhs[j] = S::add(rhs[j], S::fromPos(std::move(amount)));
    }

    bool deliver(CoreVec<ExactPosRat>& deliveries, bool includeFinite = false,
                 bool onlyNonLeakingLif = false, bool forceFiniteSolve = false) {
        // Expand through router edges only. Every positive edge still
        // contributes to the source denominator, including delayed exits.
        CoreVec<ExactPosRat> denominators(alloc);
        for (size_t j = 0; j < routers.size(); ++j) {
            const auto u = routers[j];
            ExactScalar sum;
            for (auto ei : g.outEdgeIndices[u]) {
                const auto& e = g.edges[ei];
                if (!e.weight.isPositive()) continue;
                sum.addNoAlloc(e.weight);
                const auto kind = g.nodes[e.toNode].kind;
                if (kind == CoreNodeKind::Lif) {
                    if (!std::isinf(e.bandwidth) && g.nodes[e.toNode].leak == 0.0) hasFiniteLifEdge = true;
                    continue;
                }
                if (kind != CoreNodeKind::Router) continue;
                if (!std::isinf(e.bandwidth)) {
                    hasFiniteRouterEdge = true;
                    if (!includeFinite) continue;
                }
                activate(e.toNode);
            }
            denominators.push_back(sum.cmp(1.0) > 0 ? sum.toExactPosRat(alloc) : ExactPosRat::one(alloc));
        }
        if (includeFinite && !forceFiniteSolve && !hasFiniteRouterEdge && !hasFiniteLifEdge) return false;
        const size_t k = routers.size();
        CoreVec<S> matrix(checkedMulSize(k, k), S::zero(alloc), alloc);
        auto distribute = [&](size_t j, CoreNodeKind target, const ExactPosRat& visits, auto send) {
            const auto u = routers[j];
            const auto base = ExactPosRat::div(visits, denominators[j]);
            for (auto ei : g.outEdgeIndices[u]) {
                const auto& e = g.edges[ei];
                if (!e.weight.isPositive() || g.nodes[e.toNode].kind != target) continue;
                if (!std::isinf(e.bandwidth) && !includeFinite) continue;
                const auto part = ExactPosRat::mul(base, e.weight.toExactPosRat(alloc));
                send(e.toNode, convertForRouting(g, g.nodes[u].measureIdx, e.toNode, part));
            }
        };
        // Columns are sources, rows are destinations. Parallel edges add.
        const auto one = ExactPosRat::one(alloc);
        for (size_t j = 0; j < k; ++j) {
            matrix[j * k + j] = S::one(alloc);
            distribute(j, CoreNodeKind::Router, one, [&](uint32_t v, ExactPosRat part) {
                auto& entry = matrix[index[v] * k + j];
                entry = S::sub(entry, S::fromPos(std::move(part)));
            });
        }
        std::exception_ptr failure;
        if (!trySolveRouterVisits(matrix, rhs, &failure)) {
            if (failure) std::rethrow_exception(failure);
            if (includeFinite) return false;
            throw std::logic_error("Invalid zero-delay router pivot");
        }
        for (size_t j = 0; j < k; ++j) {
            if (!rhs[j].isPos()) continue;
            distribute(j, CoreNodeKind::Lif, rhs[j].mag, [&](uint32_t v, const ExactPosRat& part) {
                if (onlyNonLeakingLif && g.nodes[v].leak != 0.0) return;
                deliveries[v] = ExactPosRat::add(deliveries[v], part);
                deliveries[v].reduce();
            });
        }
        return true;
    }
};

// Predict arrivals at this event, stopping at the first LIF on each path.
CoreVec<ExactPosRat> effectiveAccumulators(const OgmrGraphImpl& g,
        const CoreVec<ExactScalar>* nodeAcc, const CoreVec<RuntimeToken>* pendingTokens,
        double headRemDt, size_t pendingBegin, AllocState a,
        uint32_t overrideNode = UINT32_MAX, const ExactScalar* overrideAcc = nullptr) {
    CoreVec<ExactPosRat> effectiveAcc(a);
    effectiveAcc.reserve(g.nCV);
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (overrideAcc && u == overrideNode) effectiveAcc.push_back(overrideAcc->toExactPosRat(a));
        else effectiveAcc.push_back(nodeAcc ? (*nodeAcc)[u].toExactPosRat(a) : ExactPosRat::zero(a));
    }
    if (!pendingTokens || pendingBegin >= pendingTokens->size()) return effectiveAcc;

    RouterVisits visits(g, a);
    auto credit = [&](uint32_t v, const ExactPosRat& amount) {
        auto& acc = effectiveAcc[v];
        acc = ExactPosRat::add(acc, amount);
        acc.reduce();
    };
    for (size_t i = pendingBegin; i < pendingTokens->size(); ++i) {
        const auto& t = (*pendingTokens)[i];
        if (t.remDt != headRemDt || !t.amount.isPositive()) continue;
        const auto u = t.targetNode;
        const auto kind = g.nodes[u].kind;
        if (kind == CoreNodeKind::WorldOut) continue;
        auto amount = convertForRouting(g, t.measureIdx, u, t.amount.toExactPosRat(a));
        if (amount.isZero()) continue;
        if (kind == CoreNodeKind::Lif) credit(u, amount);
        else visits.inject(u, std::move(amount));
    }
    if (!visits.routers.empty()) visits.deliver(effectiveAcc);
    return effectiveAcc;
}

// Project eventual balances for non-leaking LIFs directly from base accumulators,
// ALL pending tokens (including delayed exits of equal-remDt pending routers),
// finite internal queues, and unconditional open-channel FLOW shares.
CoreVec<ExactPosRat> projectedLifAccumulators(const OgmrGraphImpl& g,
        const CoreVec<ExactScalar>* nodeAcc, const CoreVec<ExactPosRat>& instantAcc,
        const CoreVec<RuntimeToken>* pendingTokens, size_t pendingBegin,
        const CoreVec<IntBufState>* intBufs, const CoreVec<OutChState>* outChannels,
        uint32_t excludeOutNode, AllocState a,
        uint32_t overrideNode = UINT32_MAX, const ExactScalar* overrideAcc = nullptr) {
    CoreVec<ExactPosRat> projected(a);
    projected.reserve(g.nCV);
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (g.nodes[u].kind == CoreNodeKind::Lif && g.nodes[u].leak == 0.0) {
            if (overrideAcc && u == overrideNode) projected.push_back(overrideAcc->toExactPosRat(a));
            else projected.push_back(nodeAcc ? (*nodeAcc)[u].toExactPosRat(a) : ExactPosRat::zero(a));
        } else {
            projected.push_back(instantAcc[u]);
        }
    }
    RouterVisits instantVisits(g, a), finiteVisits(g, a);
    auto addTarget = [&](uint32_t fromMeasure, uint32_t u, ExactPosRat rawAmt) {
        const auto kind = g.nodes[u].kind;
        if (kind == CoreNodeKind::WorldOut) return;
        auto amount = convertForRouting(g, fromMeasure, u, rawAmt);
        if (amount.isZero()) return;
        if (kind == CoreNodeKind::Lif) {
            if (g.nodes[u].leak != 0.0) return;
            projected[u] = ExactPosRat::add(projected[u], amount);
            projected[u].reduce();
        } else {
            instantVisits.inject(u, amount);
            finiteVisits.inject(u, std::move(amount));
        }
    };
    if (pendingTokens) {
        for (size_t i = pendingBegin; i < pendingTokens->size(); ++i) {
            const auto& t = (*pendingTokens)[i];
            if (!t.amount.isPositive()) continue;
            addTarget(t.measureIdx, t.targetNode, t.amount.toExactPosRat(a));
        }
    }
    if (intBufs) {
        for (const auto& b : *intBufs) {
            if (!b.q.isPositive()) continue;
            addTarget(b.measureIdx, b.targetNode, b.q.toExactPosRat(a));
        }
    }
    if (outChannels) {
        for (const auto& c : *outChannels) {
            if (c.closed || !c.q.isPositive() || c.nodeIdx == excludeOutNode) continue;
            const auto& flowEdges = g.exitEdgesOf(c.nodeIdx, OGMR_EXIT_KIND_FLOW);
            if (flowEdges.empty()) continue;
            ExactScalar flowSum;
            for (uint32_t ei : flowEdges) {
                if (g.edges[ei].weight.isPositive()) flowSum.addNoAlloc(g.edges[ei].weight);
            }
            if (!flowSum.isPositive()) continue;
            auto fresh = c.q;
            fresh.subNoAlloc(c.flowFreeCarry);
            fresh.clampNonneg();
            if (!fresh.isPositive()) continue;
            const auto denom = flowSum.cmp(1.0) > 0 ? flowSum.toExactPosRat(a) : ExactPosRat::one(a);
            const auto base = ExactPosRat::div(fresh.toExactPosRat(a), denom);
            for (uint32_t ei : flowEdges) {
                const auto& ce = g.edges[ei];
                if (!ce.weight.isPositive()) continue;
                addTarget(c.measureIdx, ce.toNode, ExactPosRat::mul(base, ce.weight.toExactPosRat(a)));
            }
        }
    }
    if (!finiteVisits.routers.empty()) {
        CoreVec<ExactPosRat> extraFinite(g.nCV, ExactPosRat::zero(a), a);
        CoreVec<ExactPosRat> extraInstant(g.nCV, ExactPosRat::zero(a), a);
        const bool okFinite = finiteVisits.deliver(extraFinite, true, true, true);
        instantVisits.deliver(extraInstant, false, true);
        for (uint32_t u = 0; u < g.nCV; ++u) {
            if (g.nodes[u].kind != CoreNodeKind::Lif || g.nodes[u].leak != 0.0) continue;
            const auto& best = (okFinite && ExactPosRat::cmp(extraFinite[u], extraInstant[u]) > 0)
                ? extraFinite[u] : extraInstant[u];
            if (!best.isZero()) {
                projected[u] = ExactPosRat::add(projected[u], best);
                projected[u].reduce();
            }
        }
    }
    return projected;
}

void addEdgePartDeliveries(const OgmrGraphImpl& g, uint32_t src, const CoreVec<uint32_t>& edges,
                           const CoreVec<ExactPosRat>& parts, CoreVec<ExactPosRat>& instantDest,
                           CoreVec<ExactPosRat>& eventualDest, AllocState a) {
    RouterVisits instantVisits(g, a), finiteVisits(g, a);
    bool anyFiniteEdge = false;
    for (size_t i = 0; i < edges.size(); ++i) {
        if (parts[i].isZero()) continue;
        const auto& e = g.edges[edges[i]];
        const auto dst = e.toNode;
        const auto kind = g.nodes[dst].kind;
        if (kind == CoreNodeKind::WorldOut) continue;
        const auto conv = convertForRouting(g, g.nodes[src].measureIdx, dst, parts[i]);
        if (conv.isZero()) continue;
        const bool infBw = std::isinf(e.bandwidth);
        if (!infBw) anyFiniteEdge = true;
        if (kind == CoreNodeKind::Lif) {
            if (infBw) {
                instantDest[dst] = ExactPosRat::add(instantDest[dst], conv);
                instantDest[dst].reduce();
                eventualDest[dst] = ExactPosRat::add(eventualDest[dst], conv);
                eventualDest[dst].reduce();
            } else if (g.nodes[dst].leak == 0.0) {
                eventualDest[dst] = ExactPosRat::add(eventualDest[dst], conv);
                eventualDest[dst].reduce();
            }
        } else {
            if (infBw) instantVisits.inject(dst, conv);
            finiteVisits.inject(dst, conv);
        }
    }
    CoreVec<ExactPosRat> instantFromR(g.nCV, ExactPosRat::zero(a), a);
    if (!instantVisits.routers.empty()) instantVisits.deliver(instantFromR, false);
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (!instantFromR[u].isZero()) {
            instantDest[u] = ExactPosRat::add(instantDest[u], instantFromR[u]);
            instantDest[u].reduce();
        }
    }
    CoreVec<ExactPosRat> eventualFromR(g.nCV, ExactPosRat::zero(a), a);
    bool usedFinite = false;
    if (!finiteVisits.routers.empty() &&
        (anyFiniteEdge || instantVisits.hasFiniteRouterEdge || instantVisits.hasFiniteLifEdge)) {
        usedFinite = finiteVisits.deliver(eventualFromR, true, true, anyFiniteEdge);
    }
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (g.nodes[u].kind != CoreNodeKind::Lif) continue;
        const auto& add = (usedFinite && g.nodes[u].leak == 0.0 &&
                           ExactPosRat::cmp(eventualFromR[u], instantFromR[u]) > 0)
            ? eventualFromR[u] : instantFromR[u];
        if (!add.isZero()) {
            eventualDest[u] = ExactPosRat::add(eventualDest[u], add);
            eventualDest[u].reduce();
        }
    }
}

bool convertedWouldRefire(const OgmrGraphImpl& g, uint32_t src, uint32_t dst,
                          const CoreVec<ExactPosRat>& effectiveAcc, const ExactPosRat& amount) {
    const auto& node = g.nodes[dst];
    if (node.kind != CoreNodeKind::Lif || !(node.threshold > 0.0)) return false;
    const auto converted = convertForRouting(g, g.nodes[src].measureIdx, dst, amount);
    return ExactPosRat::cmp(ExactPosRat::add(effectiveAcc[dst], converted),
                            ExactPosRat::fromPositiveDouble(amount.allocState(), node.threshold)) >= 0;
}

// A lossless, instantaneous same-measure router subgraph with no external
// escape returns an indivisible atom to the identical decision indefinitely.
bool returnsUnchanged(const OgmrGraphImpl& g, uint32_t src, const CoreEdge& first, AllocState a) {
    if (!std::isinf(first.bandwidth) || g.nodes[first.toNode].measureIdx != g.nodes[src].measureIdx)
        return false;
    if (first.toNode == src) return true;
    if (g.nodes[first.toNode].kind != CoreNodeKind::Router) return false;
    CoreVec<uint8_t> seen(g.nCV, 0u, a);
    CoreVec<uint32_t> stack(a);
    stack.reserve(g.nCV);
    seen[first.toNode] = 1u;
    stack.push_back(first.toNode);
    const auto m0 = g.nodes[src].measureIdx;
    while (!stack.empty()) {
        const uint32_t u = stack.back();
        stack.pop_back();
        if (!g.zeroActiveReaches(u, src)) return false;
        ExactScalar wSum;
        for (auto ei : g.outEdgeIndices[u]) {
            const auto& e = g.edges[ei];
            if (!e.weight.isPositive()) continue;
            if (!std::isinf(e.bandwidth) || g.nodes[e.toNode].measureIdx != m0) return false;
            wSum.addNoAlloc(e.weight);
            if (e.toNode == src) continue;
            if (g.nodes[e.toNode].kind != CoreNodeKind::Router) return false;
            if (!seen[e.toNode]) {
                seen[e.toNode] = 1u;
                stack.push_back(e.toNode);
            }
        }
        if (wSum.cmp(1.0) < 0) return false;
    }
    return true;
}

// Delayed returns can accumulate to threshold only at a non-leaking LIF.
// Keep the instantaneous prediction if the delayed system is singular.
CoreVec<ExactPosRat> exactIndivisibleLifDeliveries(const OgmrGraphImpl& g, uint32_t src,
                                                   const ExactPosRat& residue, AllocState a) {
    CoreVec<ExactPosRat> instant(g.nCV, ExactPosRat::zero(a), a);
    RouterVisits now(g, a);
    now.inject(src, residue);
    now.deliver(instant);
    if (!now.hasFiniteRouterEdge && !now.hasFiniteLifEdge) return instant;

    RouterVisits all(g, a);
    all.inject(src, residue);
    CoreVec<ExactPosRat> eventual(g.nCV, ExactPosRat::zero(a), a);
    if (all.deliver(eventual, true)) {
        for (uint32_t v = 0; v < g.nCV; ++v) {
            if (g.nodes[v].kind == CoreNodeKind::Lif && g.nodes[v].leak == 0.0 &&
                ExactPosRat::cmp(eventual[v], instant[v]) > 0)
                instant[v] = std::move(eventual[v]);
        }
    }
    return instant;
}

bool internalRouterHop(const OgmrGraphImpl& g, const CoreEdge& e) noexcept {
    const auto u = e.fromNode, v = e.toNode;
    if (g.nodes[v].kind != CoreNodeKind::Router) return false;
    if (std::isinf(e.bandwidth)) {
        if (!g.zeroActiveReaches(v, u)) return true;
    } else if (!g.reaches(v, u)) {
        return false;
    }
    return !g.lexicon->isContractiveRoute(g.nodes[u].measureIdx, g.nodes[v].measureIdx);
}

bool exactDeliveryFires(const OgmrGraphImpl& g, uint32_t dst, const CoreVec<ExactPosRat>& effectiveAcc,
                        const CoreVec<ExactPosRat>& deliveries) {
    const auto threshold = g.nodes[dst].threshold;
    return threshold > 0.0 &&
           ExactPosRat::cmp(ExactPosRat::add(effectiveAcc[dst], deliveries[dst]),
                            ExactPosRat::fromPositiveDouble(deliveries.allocState(), threshold)) >= 0;
}

bool worldCanLoopInScc(const OgmrGraphImpl& g, uint32_t u, uint32_t sccNode) noexcept {
    if (g.nodes[u].kind != CoreNodeKind::WorldOut || !g.reaches(u, sccNode)) return false;
    for (OgmrExitKind kind : {OGMR_EXIT_KIND_FLOW, OGMR_EXIT_KIND_MATCH, OGMR_EXIT_KIND_REST}) {
        ExactScalar sum;
        bool returns = false;
        for (uint32_t ei : g.exitEdgesOf(u, kind)) {
            const auto& ce = g.edges[ei];
            if (!ce.weight.isPositive()) continue;
            if (sum.cmp(1.0) < 0) sum.addNoAlloc(ce.weight);
            if (g.reaches(ce.toNode, sccNode)) returns = true;
        }
        if (returns && sum.cmp(1.0) >= 0) return true;
    }
    return false;
}

ExactPosRat floorIntRat(const ExactPosRat& r) {
    const auto a = r.allocState();
    if (r.isZero() || r.leadingExponent() < 0) return ExactPosRat::zero(a);
    if (r.leadingExponent() > 256) return r;
    BigUint n = r.num;
    BigUint d = r.den;
    if (r.exp2 > 0) n.shlInPlace(static_cast<uint64_t>(r.exp2));
    else if (r.exp2 < 0) d.shlInPlace(expDistance(0, r.exp2));
    return ExactPosRat(BigUint::divMod(n, d).first, BigUint::fromU64(a, 1ull), 0);
}

// Return true if firing `firstLif` (an in-SCC exact-firing LIF receiving `firstPulseAdd`)
// can deterministically return firing strength back to `src` (directly, via arbitrary
// multi-threshold LIF cascades including already-ready sibling LIFs, Routers, or looping
// WorldOuts), or if `firstLif` already reached threshold from floored shares alone.
// Conservatively returns true if propagation exceeds bound.
bool exactFireReturnsToSrc(const OgmrGraphImpl& g, uint32_t firstLif, uint32_t src,
                           const ExactPosRat& firstPulseAdd,
                           const CoreVec<ExactPosRat>& postInstantAcc,
                           const CoreVec<ExactPosRat>& postEventualAcc, AllocState a) {
    if (!g.reaches(firstLif, src)) return false;
    if (firstLif == src) return true;
    const auto& fNd = g.nodes[firstLif];
    if (!(fNd.threshold > 0.0)) return false;
    const auto& fAcc = (fNd.leak == 0.0) ? postEventualAcc : postInstantAcc;
    const auto fThr = ExactPosRat::fromPositiveDouble(a, fNd.threshold);
    if (ExactPosRat::cmp(fAcc[firstLif], fThr) >= 0) return true;
    struct PulseStep {
        uint32_t node;
        ExactPosRat pulse;
        bool inf;
    };
    CoreVec<ExactPosRat> spentPulse(g.nCV, ExactPosRat::zero(a), a);
    CoreVec<ExactPosRat> incoming(g.nCV, ExactPosRat::zero(a), a);
    CoreVec<uint8_t> influenced(g.nCV, 0u, a);
    CoreVec<PulseStep> q(a);
    const size_t maxSteps = std::max<size_t>(64u, checkedMulSize(4u, g.nCV));
    q.reserve(std::min<size_t>(maxSteps, 128u));
    incoming[firstLif] = firstPulseAdd;
    const auto firstTotal = ExactPosRat::add(fAcc[firstLif], firstPulseAdd);
    auto kFirst = floorIntRat(ExactPosRat::div(firstTotal, fThr));
    if (kFirst.isZero()) kFirst = ExactPosRat::one(a);
    auto firstFireAmt = ExactPosRat::mul(kFirst, fThr);
    firstFireAmt.reduce();
    spentPulse[firstLif] = firstFireAmt;
    influenced[firstLif] = 1u;
    q.push_back({firstLif, std::move(firstFireAmt), true});
    // Also seed sibling LIFs already at/above threshold from floored shares or existing
    // balances: they fire alongside `firstLif` and can combine with `firstLif`'s pulse
    // to reconstruct firing strength at `src` (T3-R26-H1).
    for (uint32_t y = 0; y < g.nCV; ++y) {
        if (y == firstLif || y == src) continue;
        const auto& yNd = g.nodes[y];
        if (yNd.kind != CoreNodeKind::Lif || !(yNd.threshold > 0.0)) continue;
        const auto& yAcc = (yNd.leak == 0.0) ? postEventualAcc : postInstantAcc;
        const auto yThr = ExactPosRat::fromPositiveDouble(a, yNd.threshold);
        if (ExactPosRat::cmp(yAcc[y], yThr) >= 0) {
            auto k = floorIntRat(ExactPosRat::div(yAcc[y], yThr));
            if (k.isZero()) k = ExactPosRat::one(a);
            auto fireAmt = ExactPosRat::mul(k, yThr);
            fireAmt.reduce();
            spentPulse[y] = fireAmt;
            if (q.size() >= maxSteps) return true;
            q.push_back({y, std::move(fireAmt), false});
        }
    }
    bool uninfWorldLoop = false;
    for (size_t qi = 0; qi < q.size(); ++qi) {
        if (qi >= maxSteps) return true;
        const uint32_t x = q[qi].node;
        const ExactPosRat pulse = q[qi].pulse;
        const bool stepInf = q[qi].inf;
        ExactScalar outSum;
        for (uint32_t ei : g.outEdgeIndices[x]) {
            if (g.edges[ei].weight.isPositive()) outSum.addNoAlloc(g.edges[ei].weight);
        }
        const auto denom = outSum.cmp(1.0) > 0 ? outSum.toExactPosRat(a) : ExactPosRat::one(a);
        const auto base = ExactPosRat::div(pulse, denom);
        RouterVisits instV(g, a), finV(g, a);
        CoreVec<uint8_t> visitedR(g.nCV, 0u, a);
        CoreVec<uint32_t> rStack(a);
        for (uint32_t ei : g.outEdgeIndices[x]) {
            const auto& ce = g.edges[ei];
            if (!ce.weight.isPositive()) continue;
            const uint32_t y = ce.toNode;
            const auto part = convertForRouting(g, g.nodes[x].measureIdx, y,
                ExactPosRat::mul(base, ce.weight.toExactPosRat(a)));
            if (part.isZero()) continue;
            const auto yKind = g.nodes[y].kind;
            if (yKind == CoreNodeKind::WorldOut) {
                if (worldCanLoopInScc(g, y, src)) {
                    if (stepInf) return true;
                    uninfWorldLoop = true;
                }
                continue;
            }
            if (yKind == CoreNodeKind::Router) {
                if (y == src && stepInf) return true;
                instV.inject(y, part);
                finV.inject(y, part);
                if (!visitedR[y]) { visitedR[y] = 1u; rStack.push_back(y); }
            } else {
                incoming[y] = ExactPosRat::add(incoming[y], part);
                incoming[y].reduce();
                if (stepInf) influenced[y] = 1u;
            }
        }
        for (size_t ri = 0; ri < rStack.size(); ++ri) {
            const uint32_t r = rStack[ri];
            for (uint32_t ei : g.outEdgeIndices[r]) {
                const auto& ce = g.edges[ei];
                if (!ce.weight.isPositive()) continue;
                const uint32_t y = ce.toNode;
                if (y == src && g.nodes[y].kind == CoreNodeKind::Router && stepInf) return true;
                if (g.nodes[y].kind == CoreNodeKind::WorldOut && worldCanLoopInScc(g, y, src)) {
                    if (stepInf) return true;
                    uninfWorldLoop = true;
                }
                if (g.nodes[y].kind == CoreNodeKind::Router && !visitedR[y]) {
                    visitedR[y] = 1u;
                    rStack.push_back(y);
                }
            }
        }
        if (!finV.routers.empty()) {
            CoreVec<ExactPosRat> finDel(g.nCV, ExactPosRat::zero(a), a);
            CoreVec<ExactPosRat> instDel(g.nCV, ExactPosRat::zero(a), a);
            const bool okFin = finV.deliver(finDel, true, true, true);
            instV.deliver(instDel, false, false);
            for (uint32_t y = 0; y < g.nCV; ++y) {
                if (g.nodes[y].kind != CoreNodeKind::Lif) continue;
                const auto& add = (okFin && g.nodes[y].leak == 0.0 &&
                                   ExactPosRat::cmp(finDel[y], instDel[y]) > 0)
                    ? finDel[y] : instDel[y];
                if (!add.isZero()) {
                    incoming[y] = ExactPosRat::add(incoming[y], add);
                    incoming[y].reduce();
                    if (stepInf) influenced[y] = 1u;
                }
            }
        }
        if (influenced[src] && uninfWorldLoop) return true;
        for (uint32_t y = 0; y < g.nCV; ++y) {
            if (g.nodes[y].kind != CoreNodeKind::Lif || !(g.nodes[y].threshold > 0.0)) continue;
            const auto& yAcc = (g.nodes[y].leak == 0.0) ? postEventualAcc : postInstantAcc;
            const auto totalY = ExactPosRat::add(yAcc[y], incoming[y]);
            if (ExactPosRat::cmp(totalY, spentPulse[y]) <= 0) continue;
            const auto availY = spentPulse[y].isZero() ? totalY : ExactPosRat::subGt(totalY, spentPulse[y]);
            const auto yThr = ExactPosRat::fromPositiveDouble(a, g.nodes[y].threshold);
            if (ExactPosRat::cmp(availY, yThr) >= 0) {
                if (y == src) {
                    if (influenced[src]) return true;
                    continue;
                }
                auto k = floorIntRat(ExactPosRat::div(availY, yThr));
                if (k.isZero()) k = ExactPosRat::one(a);
                auto fireAmt = ExactPosRat::mul(k, yThr);
                fireAmt.reduce();
                spentPulse[y] = ExactPosRat::add(spentPulse[y], fireAmt);
                spentPulse[y].reduce();
                if (q.size() >= maxSteps) return true;
                q.push_back({y, std::move(fireAmt), influenced[y] != 0u});
            }
        }
    }
    return false;
}

// A larger converted atom may invalidate an apparent LIF escape. Finish
// propagating maxima before seeding the reverse search. No conversion cycle
// can amplify, so a maximal path needs at most nCV - 1 edges.
CoreVec<uint32_t> computeRouterSafeEscapeDist(const OgmrGraphImpl& g, uint32_t src,
        const ExactPosRat& residue,
        const CoreVec<ExactPosRat>& postInstantAcc, const CoreVec<ExactPosRat>& postEventualAcc,
        const CoreVec<ExactPosRat>& baseInstantAcc, const CoreVec<ExactPosRat>& baseEventualAcc,
        const CoreVec<ExactPosRat>& deliveries, bool strictDrainOnly = true) {
    const auto a = residue.allocState();
    CoreVec<uint32_t> dist(g.nCV, UINT32_MAX, a), queue(a);
    CoreVec<std::optional<ExactPosRat>> residueAt(g.nCV, std::nullopt, a);
    queue.reserve(g.nCV);
    residueAt[src] = residue;
    queue.push_back(src);
    CoreVec<uint8_t> queued(g.nCV, 0u, a);
    CoreVec<uint32_t> next(a);
    for (size_t depth = 1; depth < g.nCV && !queue.empty(); ++depth) {
        next.clear();
        for (auto u : queue) {
            for (auto ei : g.outEdgeIndices[u]) {
                const auto& e = g.edges[ei];
                if (!e.weight.isPositive() || !internalRouterHop(g, e)) continue;
                const auto v = e.toNode;
                auto converted = convertForRouting(g, g.nodes[u].measureIdx, v, *residueAt[u]);
                if (residueAt[v] && ExactPosRat::cmp(converted, *residueAt[v]) <= 0) continue;
                residueAt[v] = std::move(converted);
                if (!queued[v]) {
                    queued[v] = 1u;
                    next.push_back(v);
                }
            }
        }
        queue.swap(next);
        for (auto u : queue) queued[u] = 0u;
    }

    queue.clear();
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (!residueAt[u]) continue;
        ExactScalar sum;
        for (auto ei : g.outEdgeIndices[u]) {
            const auto& e = g.edges[ei];
            if (!e.weight.isPositive()) continue;
            sum.addNoAlloc(e.weight);
            if (internalRouterHop(g, e)) continue;
            const auto v = e.toNode;
            if (worldCanLoopInScc(g, v, src)) continue;
            const bool isLif = g.nodes[v].kind == CoreNodeKind::Lif;
            const bool checkRefire = std::isinf(e.bandwidth) || g.nodes[v].leak == 0.0;
            const auto& postAcc = (g.nodes[v].leak == 0.0) ? postEventualAcc : postInstantAcc;
            const auto& baseAcc = (g.nodes[v].leak == 0.0) ? baseEventualAcc : baseInstantAcc;
            const bool refire = isLif && convertedWouldRefire(g, u, v, postAcc, *residueAt[u]);
            // In Phase 1 (strictDrainOnly), an in-SCC LIF is an unconditional drain only when it
            // leaks and cannot refire; non-leaking or refiring in-SCC LIFs yield to strict drains.
            // In Phase 2 (!strictDrainOnly), non-false-fire LIF traps/exact firings are allowed
            // unless firing `v` can reconstruct firing strength back at `src` (direct or indirect).
            if (strictDrainOnly && isLif && g.reaches(v, src) && (g.nodes[v].leak == 0.0 || refire)) continue;
            const bool lifCycleReconstruct = !strictDrainOnly && isLif && refire &&
                exactFireReturnsToSrc(g, v, src, convertForRouting(g, g.nodes[u].measureIdx, v, *residueAt[u]),
                                      postInstantAcc, postEventualAcc, a);
            if (lifCycleReconstruct) continue;
            if (!isLif || !checkRefire || !refire ||
                exactDeliveryFires(g, v, baseAcc, deliveries)) {
                dist[u] = 0u;
                break;
            }
        }
        if (sum.cmp(1.0) < 0) dist[u] = 0u;
        if (dist[u] == 0u) queue.push_back(u);
    }
    for (size_t i = 0; i < queue.size(); ++i) {
        const auto u = queue[i];
        for (auto ei : g.inEdgeIndices[u]) {
            const auto& e = g.edges[ei];
            const auto p = e.fromNode;
            if (!residueAt[p] || dist[p] != UINT32_MAX || !e.weight.isPositive() || !internalRouterHop(g, e))
                continue;
            dist[p] = dist[u] + 1u;
            queue.push_back(p);
        }
    }
    return dist;
}

// Prefer progress toward a safe escape, then avoid spurious firings.
std::array<uint32_t, 13> residuePriority(const OgmrGraphImpl& g, uint32_t src, const CoreEdge& edge,
        const CoreVec<ExactPosRat>& postInstantAcc, const CoreVec<ExactPosRat>& postEventualAcc,
        const CoreVec<ExactPosRat>& baseInstantAcc, const CoreVec<ExactPosRat>& baseEventualAcc,
        const ExactPosRat& exactPart, const ExactScalar& share,
        const ExactPosRat& rem, bool indivisible, const CoreVec<ExactPosRat>* exactLifDeliveries,
        const CoreVec<uint32_t>& safeDist, const CoreVec<uint32_t>* cleanTrapDist,
        const CoreVec<uint32_t>* anyTrapDist, bool strictDrainOnly = true) {
    const auto d = g.edgeExitDist(src, edge);
    const auto dst = edge.toNode;
    const bool lif = g.nodes[dst].kind == CoreNodeKind::Lif;
    const bool checkRefire = std::isinf(edge.bandwidth) || g.nodes[dst].leak == 0.0;
    const auto& postAcc = (g.nodes[dst].leak == 0.0) ? postEventualAcc : postInstantAcc;
    const auto& baseAcc = (g.nodes[dst].leak == 0.0) ? baseEventualAcc : baseInstantAcc;
    const bool refire = lif && convertedWouldRefire(g, src, dst, postAcc, rem);
    const bool exactWouldFire = lif && (exactLifDeliveries
        ? exactDeliveryFires(g, dst, baseAcc, *exactLifDeliveries)
        : convertedWouldRefire(g, src, dst, baseAcc, exactPart));
    const bool falseFire = lif && !exactWouldFire && refire;
    uint32_t progress = 0u;
    if (!safeDist.empty()) {
        const bool blockedInSccLif = strictDrainOnly
            ? (lif && g.reaches(dst, src) && (g.nodes[dst].leak == 0.0 || refire))
            : (lif && refire &&
               exactFireReturnsToSrc(g, dst, src, convertForRouting(g, g.nodes[src].measureIdx, dst, rem),
                                     postInstantAcc, postEventualAcc, rem.allocState()));
        if (internalRouterHop(g, edge))
            progress = safeDist[dst] == UINT32_MAX ? UINT32_MAX : safeDist[dst] + 1u;
        else if (worldCanLoopInScc(g, dst, src) || blockedInSccLif || (checkRefire && falseFire))
            progress = UINT32_MAX;
    } else if (indivisible && returnsUnchanged(g, src, edge, rem.allocState())) {
        progress = 1u;
    }
    if (d[0] != UINT32_MAX || d[1] != UINT32_MAX)
        return {progress, falseFire, d[0], d[1], 0u, 0u, 0u, 0u, 0u, 0u, 0u, d[2], d[3]};
    const auto dissip = dst == src || g.dissipDist[dst] == UINT32_MAX ? UINT32_MAX : g.dissipDist[dst] + 1u;
    const bool trap = lif && !refire;
    const auto cleanTrapStep = trap ? 0u :
        (dst != src && !refire && cleanTrapDist && (*cleanTrapDist)[dst] != UINT32_MAX
            ? (*cleanTrapDist)[dst] + 1u : UINT32_MAX);
    const auto anyTrapStep = trap ? 0u :
        (dst != src && anyTrapDist && (*anyTrapDist)[dst] != UINT32_MAX
            ? (*anyTrapDist)[dst] + 1u : UINT32_MAX);
    const bool finiteSelf = dst == src && !std::isinf(edge.bandwidth) && !lif &&
        (anyTrapDist ? (*anyTrapDist)[src] != UINT32_MAX : g.fallbackDist[src] != UINT32_MAX);
    return {progress, falseFire, d[0], d[1], share.isPositive() ? 1u : 0u, dissip, cleanTrapStep, anyTrapStep,
            refire ? 1u : 0u, trap ? 0u : 1u, finiteSelf ? 1u : 0u, d[2], d[3]};
}

inline uint64_t mixContingentTurn(uint64_t z) noexcept {
    z += 0x9e3779b97f4a7c15ull;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

struct ZeroRevisitCtx {
    const ZeroVisits* activeZeroRej = nullptr;
    const CoreVec<uint8_t>* brokeZeroTime = nullptr;
    bool selfAddsZeroVisit = false;
    bool preferZeroRevisit = false;
    bool* usedZeroProbe = nullptr;
};

// Edge and MATCH splits use the same exact residual. Each output is bounded
// by the input and owns its storage before any callback may publish a choice.
struct ExactMatchNormCtx {
    const CoreVec<OgmrRunImpl::StepMatchPrealloc::StagedSlot>* slots = nullptr;
    const std::optional<ExactPosRat>* totalGain = nullptr;
    ExactScalar::PipePrefixScratch* scratch = nullptr;
    int64_t minBaseWord = ExactScalar::kDefaultBaseWord;
};

template<bool ExactCycle = false, class Weight, class Share>
ExactScalar distributeShares(const ExactScalar& amt, size_t count, Weight weight, Share share,
                             ExactScalar& rem, const CoreVec<uint32_t>* edges = nullptr,
                             const OgmrGraphImpl* graph = nullptr, uint32_t srcNode = 0,
                             const CoreVec<ExactScalar>* nodeAcc = nullptr,
                             const CoreVec<RuntimeToken>* pendingTokens = nullptr,
                             double headRemDt = 0.0, size_t pendingBegin = 0,
                             CoreVec<ExactPosRat>* routerPlan = nullptr,
                             int64_t floorBit = INT64_MIN,
                             size_t preferredIdx = SIZE_MAX,
                             uint32_t contingentTurn = 0u,
                             bool* usedContingent = nullptr,
                             const CoreVec<IntBufState>* intBufs = nullptr,
                             const CoreVec<OutChState>* outChannels = nullptr,
                             const ExactScalar* srcAccOverride = nullptr,
                             uint64_t globalTurn = 0u,
                             const ZeroRevisitCtx* zr = nullptr,
                             const ExactMatchNormCtx* matchNorm = nullptr) noexcept(!ExactCycle);

struct DrainChoice {
    size_t index = SIZE_MAX;
    std::array<uint32_t, 2> key{UINT32_MAX, UINT32_MAX};
    bool found(size_t count) const noexcept { return index < count; }
};

// Return the best positive-weight edge in `edgeIds` that can drain, contract, or trap
// an indivisible atom without first returning to `v`, ranked by unconditional-first tier.
// A WorldOut inside v's SCC is unconditional iff NONE of its FLOW/MATCH/REST groups can
// return 100% of an atom to v's SCC. A LIF inside v's SCC is an unconditional trap/drain
// only when the candidate atom cannot replenish it to firing threshold.
// When only callback-contingent (Tier 4) edges exist, alternate shortest unbroken zero-time
// revisit sweeps (O(|V|^2) worst-case drop on arbitrary-length rejection rings) with
// deterministic 2-sweep + aperiodic global-turn rotation.
DrainChoice findBestDrainingEdge(const OgmrGraphImpl& g, uint32_t v,
                                 const CoreVec<uint32_t>& edgeIds, AllocState a,
                                 uint32_t turn = 0u,
                                 const CoreVec<ExactPosRat>* lifAcc = nullptr,
                                 const ExactPosRat* atom = nullptr,
                                 bool tier4WorldOutOnly = false,
                                 uint64_t globalTurn = 0u,
                                 const ZeroRevisitCtx* zr = nullptr) {
    if (edgeIds.empty()) return {};
    CoreVec<uint8_t> worldCanLoop(g.nCV, 0u, a);
    CoreVec<uint8_t> worldFlowLtOne(g.nCV, 0u, a);
    CoreVec<uint8_t> lifCanRefire(g.nCV, 0u, a);
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (g.nodes[u].kind == CoreNodeKind::WorldOut) {
            if (worldCanLoopInScc(g, u, v)) worldCanLoop[u] = 1u;
            ExactScalar flowSum;
            for (uint32_t ei : g.exitEdgesOf(u, OGMR_EXIT_KIND_FLOW)) {
                if (g.edges[ei].weight.isPositive() && flowSum.cmp(1.0) < 0)
                    flowSum.addNoAlloc(g.edges[ei].weight);
            }
            if (flowSum.cmp(1.0) < 0) worldFlowLtOne[u] = 1u;
        } else if (g.nodes[u].kind == CoreNodeKind::Lif && u != v &&
                   lifAcc && atom && g.nodes[u].threshold > 0.0) {
            const auto maxArr = convertForRouting(g, g.nodes[v].measureIdx, u, *atom);
            if (ExactPosRat::cmp(ExactPosRat::add((*lifAcc)[u], maxArr),
                                 ExactPosRat::fromPositiveDouble(a, g.nodes[u].threshold)) >= 0) {
                lifCanRefire[u] = 1u;
            }
        }
    }
    const auto isUnconditionalEdge = [&](uint32_t src, const CoreEdge& ce) noexcept {
        if (!ce.weight.isPositive()) return false;
        if (g.nodes[src].kind == CoreNodeKind::WorldOut) return worldCanLoop[src] == 0u;
        if (g.nodes[src].kind == CoreNodeKind::Lif) return false;
        return true;
    };
    const auto isReachableEdge = [&](uint32_t src, const CoreEdge& ce) noexcept {
        if (!ce.weight.isPositive()) return false;
        // Armed LIFs fire along all positive outgoing edges, propagating transitive
        // contingent reachability across arbitrary Router/WorldOut/armed-LIF chains
        // (T3-R26-H2); unarmed LIFs with threshold > 0 are already seeded at distance 0.
        if (g.nodes[src].kind == CoreNodeKind::Lif)
            return lifCanRefire[src] != 0u || g.nodes[src].leak > 0.0;
        if (g.nodes[src].kind != CoreNodeKind::WorldOut) return true;
        if (ce.exitKind == OGMR_EXIT_KIND_MATCH) return worldFlowLtOne[src] != 0u;
        return true; // FLOW always active when open; REST always reachable on open-reject or flowSum < 1.
    };

    const auto canZeroTimeRevisit = [&](uint32_t start, uint32_t target) {
        if (start == target) return true;
        CoreVec<uint8_t> zSeen(g.nCV, 0u, a);
        CoreVec<uint32_t> zq(a);
        zSeen[start] = 1u;
        zq.push_back(start);
        for (size_t zi = 0; zi < zq.size(); ++zi) {
            const uint32_t w = zq[zi];
            const auto wk = g.nodes[w].kind;
            if (wk == CoreNodeKind::Lif) continue;
            for (uint32_t ei : g.outEdgeIndices[w]) {
                const auto& ce = g.edges[ei];
                if (!ce.weight.isPositive() || !std::isinf(ce.bandwidth)) continue;
                if (wk == CoreNodeKind::WorldOut &&
                    ce.exitKind != OGMR_EXIT_KIND_REST && ce.exitKind != OGMR_EXIT_KIND_FLOW) continue;
                if (ce.toNode == target) return true;
                if (!zSeen[ce.toNode]) { zSeen[ce.toNode] = 1u; zq.push_back(ce.toNode); }
            }
        }
        return false;
    };

    CoreVec<uint32_t> drainDist(g.nCV, UINT32_MAX, a);
    CoreVec<uint32_t> contingentDist(g.nCV, UINT32_MAX, a);
    CoreVec<uint32_t> queue(a), contQueue(a);
    queue.reserve(g.nCV);
    contQueue.reserve(g.nCV);
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (u == v || !g.reaches(v, u) || !g.reaches(u, v)) continue;
        const auto& nd = g.nodes[u];
        bool seed = false;
        bool contSeed = false;
        if (nd.kind == CoreNodeKind::WorldOut) {
            if (!worldCanLoop[u]) {
                seed = true;
            } else {
                // Any looping WorldOut with flowSum < 1 has positive callback budget and can
                // consume directly; otherwise it can still dissipate via an external/contractive
                // exit, a REST deficit (< 1), or a zero-time revisit cycle triggering the
                // zero-progress guard on open rejection / zero-consumption FLOW (T3-R27-H1).
                if (worldFlowLtOne[u]) {
                    contSeed = true;
                }
                for (uint32_t ei : g.outEdgeIndices[u]) {
                    if (contSeed) break;
                    const auto& ce = g.edges[ei];
                    if (!isReachableEdge(u, ce)) continue;
                    if (!g.reaches(ce.toNode, v) ||
                        g.lexicon->isContractiveRoute(nd.measureIdx, g.nodes[ce.toNode].measureIdx)) {
                        contSeed = true;
                    }
                }
                if (!contSeed) {
                    ExactScalar restSum;
                    for (uint32_t ei : g.exitEdgesOf(u, OGMR_EXIT_KIND_REST)) {
                        if (g.edges[ei].weight.isPositive() && restSum.cmp(1.0) < 0)
                            restSum.addNoAlloc(g.edges[ei].weight);
                    }
                    if (restSum.cmp(1.0) < 0) contSeed = true;
                }
                if (!contSeed) {
                    for (uint32_t ei : g.outEdgeIndices[u]) {
                        const auto& ce = g.edges[ei];
                        if (!ce.weight.isPositive() || !std::isinf(ce.bandwidth)) continue;
                        if (ce.exitKind != OGMR_EXIT_KIND_REST && ce.exitKind != OGMR_EXIT_KIND_FLOW) continue;
                        if (canZeroTimeRevisit(ce.toNode, u)) { contSeed = true; break; }
                    }
                }
            }
        } else if (nd.kind == CoreNodeKind::Lif) {
            // An in-SCC LIF is an unconditional Tier-2 drain only when it leaks and cannot refire.
            // Unarmed non-leaking LIF traps and armed leaking LIFs join fair Tier-4 rotation so they
            // never outrank strict drains or starve contingent WorldOuts. Armed non-leaking LIFs
            // are seeded below if they carry a firing dissipation certificate, or reached via
            // transitive propagation from downstream dissipative/contingent targets.
            if (!lifCanRefire[u] && nd.leak > 0.0) {
                seed = true;
            } else if ((!lifCanRefire[u] && nd.threshold > 0.0) || (lifCanRefire[u] && nd.leak > 0.0)) {
                contSeed = true;
            }
        } else {
            ExactScalar sum;
            std::optional<CoreVec<ExactPosRat>> uDeliveries;
            const auto checkLifEscape = [&](const CoreEdge& le) {
                const bool isLif = g.nodes[le.toNode].kind == CoreNodeKind::Lif;
                const bool checkRefire = isLif && (std::isinf(le.bandwidth) || g.nodes[le.toNode].leak == 0.0);
                if (checkRefire && lifCanRefire[le.toNode] != 0u) {
                    // A Router may reject an armed LIF edge as a false fire, so never certify it
                    // as an unconditional Tier-2 drain (T3-R27-H2, T3-R28-H2). Only admit u to
                    // Tier-4 rotation if u's own exact delivery genuinely fires le.toNode.
                    if (lifAcc && atom) {
                        if (!uDeliveries) {
                            const auto uAtom = convertForRouting(g, g.nodes[v].measureIdx, u, *atom);
                            uDeliveries = exactIndivisibleLifDeliveries(g, u, uAtom, a);
                        }
                        if (exactDeliveryFires(g, le.toNode, *lifAcc, *uDeliveries)) {
                            contSeed = true;
                        }
                    }
                } else {
                    seed = true;
                }
            };
            for (uint32_t ei : g.outEdgeIndices[u]) {
                const auto& ce = g.edges[ei];
                if (!ce.weight.isPositive()) continue;
                if (sum.cmp(1.0) < 0) sum.addNoAlloc(ce.weight);
                const bool escapes = !g.reaches(ce.toNode, v) ||
                    g.lexicon->isContractiveRoute(nd.measureIdx, g.nodes[ce.toNode].measureIdx);
                if (!escapes) continue;
                if (internalRouterHop(g, ce)) {
                    // An external non-contractive infinite-bandwidth Router subgraph (e.g. R -> S -> L)
                    // is traversed by computeRouterSafeEscapeDist at u; inspect all reachable external
                    // Routers via internalRouterHop so false-fire-only tails never get Tier-2 seeds
                    // (T3-R28-H2).
                    CoreVec<uint8_t> extSeen(g.nCV, 0u, a);
                    CoreVec<uint32_t> eq(a);
                    extSeen[ce.toNode] = 1u;
                    eq.push_back(ce.toNode);
                    for (size_t qi = 0; !seed && qi < eq.size(); ++qi) {
                        const uint32_t w = eq[qi];
                        ExactScalar wSum;
                        for (uint32_t wei : g.outEdgeIndices[w]) {
                            const auto& we = g.edges[wei];
                            if (!we.weight.isPositive()) continue;
                            if (wSum.cmp(1.0) < 0) wSum.addNoAlloc(we.weight);
                            if (internalRouterHop(g, we)) {
                                if (!extSeen[we.toNode]) {
                                    extSeen[we.toNode] = 1u;
                                    eq.push_back(we.toNode);
                                }
                            } else {
                                checkLifEscape(we);
                            }
                        }
                        if (wSum.cmp(1.0) < 0) seed = true;
                    }
                } else {
                    checkLifEscape(ce);
                }
            }
            if (sum.cmp(1.0) < 0) seed = true;
        }
        if (seed) {
            drainDist[u] = 0u;
            queue.push_back(u);
        } else if (contSeed) {
            contingentDist[u] = 0u;
            contQueue.push_back(u);
        }
    }
    auto propagate = [&](CoreVec<uint32_t>& dist, CoreVec<uint32_t>& q, bool allowContingent) {
        for (size_t i = 0; i < q.size(); ++i) {
            const uint32_t u = q[i];
            for (uint32_t ei : g.inEdgeIndices[u]) {
                const auto& ce = g.edges[ei];
                const uint32_t p = ce.fromNode;
                if (p == v || dist[p] != UINT32_MAX || !g.reaches(v, p) || !g.reaches(p, v)) continue;
                const bool ok = allowContingent ? isReachableEdge(p, ce) : isUnconditionalEdge(p, ce);
                if (!ok) continue;
                dist[p] = dist[u] + 1u;
                q.push_back(p);
            }
        }
    };
    propagate(drainDist, queue, false);
    if (!tier4WorldOutOnly) {
        for (uint32_t u = 0; u < g.nCV; ++u) {
            if (u != v && contingentDist[u] == UINT32_MAX && drainDist[u] != UINT32_MAX) {
                contingentDist[u] = 0u;
                contQueue.push_back(u);
            }
        }
    }
    // Seed looping WorldOuts reaching an in-SCC strict drain (for tier4WorldOutOnly) and
    // ALL in-SCC armed LIFs carrying a firing dissipation certificate (for BOTH Router/Lif
    // Phase 2a and WorldOut residue selection: T3-R25-H2, T3-R26-H2, T3-R26-H3). Transitive
    // chains across armed LIFs / Routers / WorldOuts are then closed by propagate() below.
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (u == v || !g.reaches(v, u) || !g.reaches(u, v) || contingentDist[u] != UINT32_MAX) continue;
        const auto& nd = g.nodes[u];
        if (tier4WorldOutOnly && nd.kind == CoreNodeKind::WorldOut && worldCanLoop[u]) {
            for (uint32_t ei : g.outEdgeIndices[u]) {
                const auto& ce = g.edges[ei];
                if (!isReachableEdge(u, ce)) continue;
                if (ce.toNode != v && drainDist[ce.toNode] != UINT32_MAX) {
                    contingentDist[u] = 0u;
                    contQueue.push_back(u);
                    break;
                }
            }
        } else if (nd.kind == CoreNodeKind::Lif && lifCanRefire[u] != 0u && nd.threshold > 0.0) {
            ExactScalar sum;
            bool dissipates = false;
            for (uint32_t ei : g.outEdgeIndices[u]) {
                const auto& ce = g.edges[ei];
                if (!ce.weight.isPositive()) continue;
                if (sum.cmp(1.0) < 0) sum.addNoAlloc(ce.weight);
                if (!g.reaches(ce.toNode, v) ||
                    g.lexicon->isContractiveRoute(nd.measureIdx, g.nodes[ce.toNode].measureIdx) ||
                    (ce.toNode != v && drainDist[ce.toNode] != UINT32_MAX)) {
                    dissipates = true;
                }
            }
            if (sum.cmp(1.0) < 0) dissipates = true;
            if (dissipates) {
                contingentDist[u] = 0u;
                contQueue.push_back(u);
            }
        }
    }
    propagate(contingentDist, contQueue, true);
    if (tier4WorldOutOnly) {
        bool anyReachableWorldOut = false;
        for (uint32_t u = 0; u < g.nCV; ++u) {
            if (u != v && g.nodes[u].kind == CoreNodeKind::WorldOut &&
                g.reaches(v, u) && g.reaches(u, v) && contingentDist[u] != UINT32_MAX) {
                anyReachableWorldOut = true;
                break;
            }
        }
        if (!anyReachableWorldOut) return {};
    }
    size_t best = edgeIds.size();
    std::array<uint32_t, 2> bestKey{UINT32_MAX, UINT32_MAX};
    CoreVec<size_t> tier4(a);
    for (size_t i = 0; i < edgeIds.size(); ++i) {
        const auto& ce = g.edges[edgeIds[i]];
        if (!ce.weight.isPositive()) continue;
        const uint32_t dst = ce.toNode;
        std::array<uint32_t, 2> key{UINT32_MAX, UINT32_MAX};
        if (!tier4WorldOutOnly && !g.reaches(dst, v)) {
            key = {0u, 0u};
        } else if (!tier4WorldOutOnly && g.lexicon->isContractiveRoute(g.nodes[v].measureIdx, g.nodes[dst].measureIdx)) {
            key = {1u, 0u};
        } else if (!tier4WorldOutOnly && dst != v && drainDist[dst] != UINT32_MAX) {
            key = {2u, drainDist[dst]};
        } else if (dst != v && contingentDist[dst] != UINT32_MAX) {
            tier4.push_back(i);
            continue;
        } else if (!tier4WorldOutOnly && g.nodes[v].kind == CoreNodeKind::WorldOut &&
                   std::isinf(ce.bandwidth) &&
                   (ce.exitKind == OGMR_EXIT_KIND_REST || ce.exitKind == OGMR_EXIT_KIND_FLOW ||
                    ce.exitKind == OGMR_EXIT_KIND_MATCH) &&
                   canZeroTimeRevisit(dst, v)) {
            // Immediate zero-time revisit from WorldOut v (direct self-edge or via Routers /
            // WorldOuts) triggers the zero-progress revisit drop (T3-R28-H1).
            tier4.push_back(i);
            continue;
        } else {
            continue;
        }
        if (best == edgeIds.size() || key < bestKey ||
            (key == bestKey && ce.weight.cmp(g.edges[edgeIds[best]].weight) > 0)) {
            best = i;
            bestKey = key;
        }
    }
    if (best < edgeIds.size()) return {best, bestKey};
    if (!tier4.empty()) {
        // When parallel finite and infinite edges target the same WorldOut `dst != v`,
        // the infinite edge strictly dominates for zero-progress revisit while offering
        // identical WorldOut callbacks (T3-R29-H1).
        CoreVec<uint8_t> hasInfWorldOut(g.nCV, 0u, a);
        for (size_t idx : tier4) {
            const auto& ce = g.edges[edgeIds[idx]];
            if (ce.toNode != v && g.nodes[ce.toNode].kind == CoreNodeKind::WorldOut &&
                std::isinf(ce.bandwidth)) {
                hasInfWorldOut[ce.toNode] = 1u;
            }
        }
        CoreVec<size_t> filtered(a);
        filtered.reserve(tier4.size());
        for (size_t idx : tier4) {
            const auto& ce = g.edges[edgeIds[idx]];
            if (ce.toNode != v && hasInfWorldOut[ce.toNode] && !std::isinf(ce.bandwidth)) continue;
            filtered.push_back(idx);
        }
        const auto& pool = filtered.empty() ? tier4 : filtered;
        // On EVEN zero-revisit epochs, greedily advance along the shortest unbroken infinite-bandwidth
        // path toward any node already in `activeZeroRej` (or `v` itself when `selfAddsZeroVisit`),
        // guaranteeing O(|V|) drop completion on arbitrary-length rejection/FLOW rings (T3-R30-H1).
        if (zr && zr->preferZeroRevisit &&
            (zr->selfAddsZeroVisit || (zr->activeZeroRej && !zr->activeZeroRej->empty()))) {
            CoreVec<uint32_t> zeroDist(g.nCV, UINT32_MAX, a);
            CoreVec<uint32_t> zq(a);
            zq.reserve(g.nCV);
            if (zr->activeZeroRej) {
                for (const auto& zv : *zr->activeZeroRej) {
                    if (!zv.locus && zv.nodeIdx < g.nCV && zeroDist[zv.nodeIdx] == UINT32_MAX) {
                        zeroDist[zv.nodeIdx] = 0u;
                        zq.push_back(zv.nodeIdx);
                    }
                }
            }
            if (zr->selfAddsZeroVisit && zeroDist[v] == UINT32_MAX) {
                zeroDist[v] = 0u;
                zq.push_back(v);
            }
            for (size_t zi = 0; zi < zq.size(); ++zi) {
                const uint32_t u = zq[zi];
                for (uint32_t ei : g.inEdgeIndices[u]) {
                    const auto& ce = g.edges[ei];
                    const uint32_t p = ce.fromNode;
                    if (zeroDist[p] != UINT32_MAX || !ce.weight.isPositive() || !std::isinf(ce.bandwidth)) continue;
                    const auto pk = g.nodes[p].kind;
                    if (pk == CoreNodeKind::Lif) continue;
                    if (pk == CoreNodeKind::Router) {
                        if (p != v && zr->brokeZeroTime &&
                            ((*zr->brokeZeroTime)[p] & OgmrRunImpl::kBrokeZeroAll) == OgmrRunImpl::kBrokeZeroAll)
                            continue;
                    } else if (pk == CoreNodeKind::WorldOut) {
                        if (ce.exitKind != OGMR_EXIT_KIND_REST && ce.exitKind != OGMR_EXIT_KIND_FLOW) continue;
                        if (p != v && zr->brokeZeroTime) {
                            const uint8_t mask = (*zr->brokeZeroTime)[p];
                            if (ce.exitKind == OGMR_EXIT_KIND_FLOW && (mask & OgmrRunImpl::kBrokeZeroFlow) != 0u) continue;
                            if (ce.exitKind == OGMR_EXIT_KIND_REST && (mask & OgmrRunImpl::kBrokeZeroRest) != 0u) continue;
                        }
                    }
                    zeroDist[p] = zeroDist[u] + 1u;
                    zq.push_back(p);
                }
            }
            size_t bestZeroIdx = edgeIds.size();
            uint32_t bestZeroD = UINT32_MAX;
            for (size_t idx : pool) {
                const auto& ce = g.edges[edgeIds[idx]];
                if (!std::isinf(ce.bandwidth)) continue;
                if (g.nodes[v].kind == CoreNodeKind::WorldOut &&
                    ce.exitKind != OGMR_EXIT_KIND_REST && ce.exitKind != OGMR_EXIT_KIND_FLOW) continue;
                const uint32_t d = zeroDist[ce.toNode];
                if (d == UINT32_MAX) continue;
                if (d < bestZeroD) {
                    bestZeroD = d;
                    bestZeroIdx = idx;
                }
            }
            if (bestZeroIdx < edgeIds.size()) {
                if (zr->usedZeroProbe) *zr->usedZeroProbe = true;
                const uint32_t pd = g.edges[edgeIds[bestZeroIdx]].toNode;
                return {bestZeroIdx, {4u, (pd != v && contingentDist[pd] != UINT32_MAX) ? contingentDist[pd] : 0u}};
            }
        }
        // Sweep all candidates in exact deterministic order for the first 2 full sweeps,
        // then switch to aperiodic global-turn mixing so multi-node equal-degree rings can never
        // phase-lock across independent local modulo counters (T3-R29-H1).
        const size_t slot = (turn < 2u * pool.size())
            ? (static_cast<size_t>(turn) % pool.size())
            : static_cast<size_t>(mixContingentTurn(globalTurn) % pool.size());
        const size_t pick = pool[slot];
        const uint32_t pd = g.edges[edgeIds[pick]].toNode;
        return {pick, {4u, (pd != v && contingentDist[pd] != UINT32_MAX) ? contingentDist[pd] : 0u}};
    }
    return {};
}

template<bool ExactCycle, class Weight, class Share>
ExactScalar distributeShares(const ExactScalar& amt, size_t count, Weight weight, Share share,
                             ExactScalar& rem, const CoreVec<uint32_t>* edges,
                             const OgmrGraphImpl* graph, uint32_t srcNode,
                             const CoreVec<ExactScalar>* nodeAcc,
                             const CoreVec<RuntimeToken>* pendingTokens,
                             double headRemDt, size_t pendingBegin,
                             CoreVec<ExactPosRat>* routerPlan,
                             int64_t floorBit,
                             size_t preferredIdx,
                             uint32_t contingentTurn,
                             bool* usedContingent,
                             const CoreVec<IntBufState>* intBufs,
                             const CoreVec<OutChState>* outChannels,
                             const ExactScalar* srcAccOverride,
                             uint64_t globalTurn,
                             const ZeroRevisitCtx* zr,
                             const ExactMatchNormCtx* matchNorm) noexcept(!ExactCycle) {
    rem.assignNoAlloc(amt);
    ExactScalar sum;
    size_t best = count;
    constexpr bool exactWeights = std::is_same_v<std::remove_cvref_t<decltype(weight(0u))>, ExactScalar>;
    const auto positive = [](const auto& w) noexcept {
        if constexpr (exactWeights) return w.isPositive();
        else return w > 0.0;
    };
    for (size_t i = 0; i < count; ++i) {
        const auto& w = weight(i);
        if (!positive(w)) continue;
        if constexpr (exactWeights) {
            sum.addNoAlloc(w);
            if (best == count || w.cmp(weight(best)) > 0) best = i;
        } else {
            sum.addNoAlloc(ExactScalar(w));
            if (best == count || w > weight(best)) best = i;
        }
    }
    if (best == count || !amt.isPositive()) return sum;

    const int cmp = sum.cmp(1.0);
    const ScaledPos base = amt.toScaledPos(), denom = sum.toScaledPos();
    const AllocState a = rem.allocState();
    std::optional<ExactPosRat> rational;
    CoreVec<ExactPosRat> exactParts(a);
    std::optional<ExactPosRat> gridUnit;
    int64_t gridExp = -ExactScalar::kFracBits;
    if constexpr (ExactCycle) {
        gridExp = cycleGridExponent(*graph, srcNode);
        gridUnit = ExactPosRat::one(a);
        gridUnit->exp2 = gridExp;
        exactParts.assign(count, ExactPosRat::zero(a));
        rational = amt.toExactPosRat(a);
        if (cmp > 0) rational = ExactPosRat::div(*rational, sum.toExactPosRat(a));
    }
    size_t bestInexact = count;
    for (size_t i = 0; i < count; ++i) {
        const auto& w = weight(i);
        if (!positive(w)) continue;
        ExactScalar& s = share(i);
        bool slotExact = true;
        if constexpr (ExactCycle) {
            auto& part = exactParts[i];
            part = ExactPosRat::mul(*rational, w.toExactPosRat(a));
            const auto dst = graph->edges[(*edges)[i]].toNode;
            // Preserve dyadic exits while leaving indivisible atoms to the
            // residue policy, which must make progress around feedback loops.
            if (cmp <= 0 && !graph->reaches(dst, srcNode) && ExactPosRat::cmp(part, *gridUnit) >= 0)
                exactMul(amt, w, s);
            else {
                s.assignNoAlloc(ExactScalar::fromExactPosRatFloorAt(part, gridExp));
                slotExact = false;
            }
        } else if (cmp <= 0) {
            if constexpr (exactWeights) exactMul(amt, w, s);
            else exactMulDouble(amt, w, s);
            if (floorBit > INT64_MIN) {
                s.floorAtBitNoAlloc(floorBit);
                slotExact = false;
            }
        } else if (matchNorm && matchNorm->slots && matchNorm->totalGain && matchNorm->totalGain->has_value() &&
                   matchNorm->scratch && !(*matchNorm->totalGain)->isZero() && (*matchNorm->slots)[i].gainRat) {
            const auto& gRat = *(*matchNorm->slots)[i].gainRat;
            const auto& tot = **matchNorm->totalGain;
            assert(tot.den.bitLength() == 1u);
            slotExact = ExactScalar::mulDivFloorNoAlloc(amt, gRat.num, tot.num, gRat.exp2 - tot.exp2,
                                                        matchNorm->minBaseWord, s, *matchNorm->scratch);
            if (floorBit > INT64_MIN) {
                s.floorAtBitNoAlloc(floorBit);
                slotExact = false;
            }
        } else {
            ScaledPos scaled;
            if constexpr (exactWeights) scaled = w.toScaledPos();
            else scaled = ScaledPos::fromDouble(w);
            const auto f = ScaledPos::divPos(scaled, denom);
            const ScaledPos part = ScaledPos::mul(base, f);
            if (ScaledPos::cmp(part, base) >= 0) s.assignNoAlloc(amt);
            else s.setScaledNoAlloc(part);
            if (floorBit > INT64_MIN) s.floorAtBitNoAlloc(floorBit);
            slotExact = false;
        }
        if (!slotExact && (bestInexact == count || s.cmp(share(bestInexact)) > 0)) bestInexact = i;
        rem.subNoAlloc(s);
    }
    for (size_t i = 0; i < count; ++i) {
        if (share(i).cmp(share(best)) > 0) best = i;
    }

    // Trim roundoff from the largest share first. The residual changes
    // sign precisely when the last affected share can cover the excess.
    auto trim = [&](size_t i) noexcept {
        auto& s = share(i);
        rem.addNoAlloc(s);
        if (rem.isPositive()) {
            s.assignNoAlloc(rem);
            rem.clear();
        } else {
            s.clear();
        }
    };
    if (rem.isNegative()) trim(best);
    for (size_t i = 0; rem.isNegative() && i < count; ++i) trim(i);

    if (cmp >= 0 && rem.isPositive()) {
        if constexpr (ExactCycle) {
            const auto instantAcc = effectiveAccumulators(*graph, nodeAcc, pendingTokens,
                                                          headRemDt, pendingBegin, a,
                                                          srcAccOverride ? srcNode : UINT32_MAX,
                                                          srcAccOverride);
            const uint32_t excludeOut =
                graph->nodes[srcNode].kind == CoreNodeKind::WorldOut ? srcNode : UINT32_MAX;
            const auto eventualAcc = projectedLifAccumulators(*graph, nodeAcc, instantAcc, pendingTokens,
                                                              pendingBegin, intBufs, outChannels, excludeOut, a,
                                                              srcAccOverride ? srcNode : UINT32_MAX, srcAccOverride);
            const bool indivisible = rem.cmp(amt) == 0;
            auto postInstantAcc = instantAcc;
            auto postEventualAcc = eventualAcc;
            if (!indivisible && edges) {
                CoreVec<ExactPosRat> flooredParts(a);
                flooredParts.reserve(count);
                for (size_t i = 0; i < count; ++i)
                    flooredParts.push_back(share(i).isPositive() ? share(i).toExactPosRat(a) : ExactPosRat::zero(a));
                addEdgePartDeliveries(*graph, srcNode, *edges, flooredParts, postInstantAcc, postEventualAcc, a);
            }
            const auto residue = rem.toExactPosRat(a);
            // Prefer paths to a retaining LIF that avoid every armed LIF.
            // If none exists, still make progress toward the closest trap.
            CoreVec<uint32_t> cleanTrapDist(a), anyTrapDist(a);
            if (graph->exitDist[srcNode] == UINT32_MAX && graph->contractDist[srcNode] == UINT32_MAX) {
                CoreVec<uint8_t> armed(graph->nCV, 0u, a);
                cleanTrapDist.assign(graph->nCV, UINT32_MAX);
                for (uint32_t u = 0; u < graph->nCV; ++u) {
                    if (graph->nodes[u].kind != CoreNodeKind::Lif ||
                        !graph->reaches(srcNode, u) || !graph->reaches(u, srcNode)) continue;
                    const auto& acc = (graph->nodes[u].leak == 0.0) ? postEventualAcc : postInstantAcc;
                    if (convertedWouldRefire(*graph, srcNode, u, acc, residue))
                        armed[u] = 1u;
                    else
                        cleanTrapDist[u] = 0u;
                }
                anyTrapDist = cleanTrapDist;
                CoreVec<uint32_t> queue(a);
                queue.reserve(graph->nCV);
                graph->propagateDistances(cleanTrapDist, queue, &armed);
                graph->propagateDistances(anyTrapDist, queue);
            }
            const auto* clean = cleanTrapDist.empty() ? nullptr : &cleanTrapDist;
            const auto* any = anyTrapDist.empty() ? nullptr : &anyTrapDist;
            CoreVec<uint32_t> safeDist(a);
            bool safeStrictDrain = true;
            CoreVec<ExactPosRat> tempDel(a);
            const CoreVec<ExactPosRat>* lifDel = nullptr;
            auto runEscapePhases = [&]() -> bool {
                safeDist = computeRouterSafeEscapeDist(*graph, srcNode, residue,
                    postInstantAcc, postEventualAcc, instantAcc, eventualAcc, *lifDel, true);
                if (safeDist[srcNode] != UINT32_MAX) return true;
                if (edges) {
                    const auto drain = findBestDrainingEdge(*graph, srcNode, *edges, a, contingentTurn,
                                                            &postEventualAcc, &residue, true, globalTurn, zr);
                    if (drain.found(count) && drain.key[0] == 4u) {
                        if (usedContingent) *usedContingent = true;
                        share(drain.index).addNoAlloc(rem);
                        rem.clear();
                        return false;
                    }
                }
                safeDist = computeRouterSafeEscapeDist(*graph, srcNode, residue,
                    postInstantAcc, postEventualAcc, instantAcc, eventualAcc, *lifDel, false);
                if (safeDist[srcNode] != UINT32_MAX) {
                    safeStrictDrain = false;
                    return true;
                }
                return false;
            };
            if (graph->nodes[srcNode].kind == CoreNodeKind::Router) {
                // If every floored share stays inside (including in-SCC non-leaking or refiring LIFs),
                // the residue must make progress. Judge LIF firings against the entire incoming amount.
                bool allFlooredInternal = !indivisible;
                for (size_t i = 0; allFlooredInternal && i < count; ++i) {
                    if (!share(i).isPositive()) continue;
                    const auto& ce = graph->edges[(*edges)[i]];
                    const auto dst = ce.toNode;
                    const bool inSccUnsafeLif = graph->nodes[dst].kind == CoreNodeKind::Lif &&
                        graph->reaches(dst, srcNode) &&
                        (graph->nodes[dst].leak == 0.0 ||
                         convertedWouldRefire(*graph, srcNode, dst, postInstantAcc, ExactPosRat::zero(a)));
                    if (!internalRouterHop(*graph, ce) &&
                        !worldCanLoopInScc(*graph, dst, srcNode) &&
                        !inSccUnsafeLif)
                        allFlooredInternal = false;
                }
                if (indivisible) {
                    assert(routerPlan);
                    if (routerPlan->empty())
                        *routerPlan = exactIndivisibleLifDeliveries(*graph, srcNode, residue, a);
                    lifDel = routerPlan;
                } else if (allFlooredInternal) {
                    tempDel = exactIndivisibleLifDeliveries(*graph, srcNode, amt.toExactPosRat(a), a);
                    lifDel = &tempDel;
                }
                if (lifDel && !runEscapePhases()) {
                    // Either handled via Tier-4 contingent rotation or no safe exit exists (RouterSpill).
                    return sum;
                }
            } else if (graph->nodes[srcNode].kind == CoreNodeKind::Lif && edges) {
                CoreVec<ExactPosRat> exactInstantDel(graph->nCV, ExactPosRat::zero(a), a);
                tempDel.assign(graph->nCV, ExactPosRat::zero(a));
                addEdgePartDeliveries(*graph, srcNode, *edges, exactParts, exactInstantDel, tempDel, a);
                lifDel = &tempDel;
                if (!runEscapePhases()) {
                    // Either handled via Tier-4 contingent rotation or no safe exit exists (Unhandled spill).
                    return sum;
                }
            } else if (graph->nodes[srcNode].kind == CoreNodeKind::WorldOut && edges) {
                const auto drain = findBestDrainingEdge(*graph, srcNode, *edges, a, contingentTurn,
                                                        &postEventualAcc, &residue, false, globalTurn, zr);
                if (drain.found(count)) {
                    if (usedContingent && drain.key[0] == 4u) *usedContingent = true;
                    share(drain.index).addNoAlloc(rem);
                    rem.clear();
                    return sum;
                }
            }
            auto priority = residuePriority(*graph, srcNode, graph->edges[(*edges)[best]],
                                            postInstantAcc, postEventualAcc, instantAcc, eventualAcc,
                                            exactParts[best], share(best), residue,
                                            indivisible, lifDel, safeDist, clean, any, safeStrictDrain);
            for (size_t i = 0; i < count; ++i) {
                const auto& ce = graph->edges[(*edges)[i]];
                if (!ce.weight.isPositive() || i == best) continue;
                const auto key = residuePriority(*graph, srcNode, ce,
                                                 postInstantAcc, postEventualAcc, instantAcc, eventualAcc,
                                                 exactParts[i], share(i), residue,
                                                 indivisible, lifDel, safeDist, clean, any, safeStrictDrain);
                if (key < priority || (key == priority && ce.weight.cmp(weight(best)) > 0)) {
                    best = i;
                    priority = key;
                }
            }
        } else if (preferredIdx < count) {
            best = preferredIdx;
        } else if (floorBit > INT64_MIN && graph && edges) {
            const auto rank = [&](const CoreEdge& ce) noexcept {
                return std::tuple{ce.toNode == srcNode ? 1u : 0u, graph->edgeExitDist(srcNode, ce)};
            };
            auto bestRank = rank(graph->edges[(*edges)[best]]);
            for (size_t i = 0; i < count; ++i) {
                const auto& ce = graph->edges[(*edges)[i]];
                if (!ce.weight.isPositive() || i == best) continue;
                const auto r = rank(ce);
                if (r < bestRank || (r == bestRank && ce.weight.cmp(weight(best)) > 0)) {
                    best = i;
                    bestRank = r;
                }
            }
        } else if (bestInexact < count) {
            // Preserve already-exact normalized slots when an inexact slot can absorb the floor deficit (T3-R39-M1).
            best = bestInexact;
        }
        share(best).addNoAlloc(rem);
        rem.clear();
    }
    return sum;
}

// MATCH and REST quantities are unknown until the callback returns. All
// storage, including the maximum possible residual, is reserved beforehand.
void distributePreparedEdges(const OgmrGraphImpl& g, uint32_t srcNode, const CoreVec<uint32_t>& edges,
                             const ExactScalar& amt, EdgeShares& shares, ExactScalar& rem,
                             int64_t floorBit = INT64_MIN, size_t preferredIdx = SIZE_MAX) noexcept {
    distributeShares(amt, edges.size(),
        [&](size_t i) -> const ExactScalar& { return g.edges[edges[i]].weight; },
        [&](size_t i) -> ExactScalar& { return shares[i].second; }, rem, &edges, &g, srcNode,
        nullptr, nullptr, 0.0, 0, nullptr, floorBit, preferredIdx);
}

void allocateEdgesExact(const OgmrGraphImpl& g, uint32_t srcNode, const CoreVec<uint32_t>& edges,
                        const ExactScalar& amt, EdgeShares& shares, ExactScalar& rem,
                        bool exactCycleFloor = false, const CoreVec<ExactScalar>* nodeAcc = nullptr,
                        const CoreVec<RuntimeToken>* pendingTokens = nullptr,
                        double headRemDt = 0.0, size_t pendingBegin = 0,
                        CoreVec<ExactPosRat>* routerPlan = nullptr,
                        uint32_t contingentTurn = 0u,
                        bool* usedContingent = nullptr,
                        const CoreVec<IntBufState>* intBufs = nullptr,
                        const CoreVec<OutChState>* outChannels = nullptr,
                        const ExactScalar* srcAccOverride = nullptr,
                        uint64_t globalTurn = 0u,
                        const ZeroRevisitCtx* zr = nullptr) {
    // A merged weight spans at most 34 fractional words and is <= 1.
    // For normalized shares also cover 2^-1074 / 2^1056, 53 bits and alignment.
    const int64_t end = amt.endWord();
    const int64_t base = exactCycleFloor
        ? std::min({amt.baseWord() - 35, end - 70, ExactScalar::floorDiv32(cycleGridExponent(g, srcNode))})
        : edges.empty() ? amt.baseWord() : std::min(amt.baseWord() - 35, end - 70);
    const auto words = expDistance(end + 1, base);
    if (shares.empty()) prepareShares(shares, edges, words);
    else for (auto& s : shares) {
        s.second.clear();
        s.second.reserveWords(words);
    }
    rem.reserveWords(words);
    if (exactCycleFloor) {
        distributeShares<true>(amt, edges.size(),
            [&](size_t i) -> const ExactScalar& { return g.edges[edges[i]].weight; },
            [&](size_t i) -> ExactScalar& { return shares[i].second; }, rem, &edges, &g, srcNode, nodeAcc,
            pendingTokens, headRemDt, pendingBegin, routerPlan, INT64_MIN, SIZE_MAX, contingentTurn,
            usedContingent, intBufs, outChannels, srcAccOverride, globalTurn, zr);
    } else {
        distributePreparedEdges(g, srcNode, edges, amt, shares, rem);
    }
}

// Stage both metadata vectors and the independent queue balance. The share
// itself moves into the arrival after its contribution to q has been read.
void reserveBuffers(OgmrRunImpl& run, CoreVec<IntBufState>& spares,
                    const EdgeShares& shares, uint32_t m,
                    const ExactScalar* upper = nullptr, int64_t base = ExactScalar::kDefaultBaseWord,
                    size_t additions = 1) {
    for (const auto& [ei, share] : shares) {
        const auto& edge = run.graph->edges[ei];
        if (std::isinf(edge.bandwidth) || (!upper && !share.isPositive())) continue;
        auto it = std::find_if(run.intBufs.begin(), run.intBufs.end(), [&](const auto& b) {
            return b.measureIdx == m && b.edgeId == edge.edgeId;
        });
        auto& b = it == run.intBufs.end() ? spares.emplace_back(run.alloc) : *it;
        if (it == run.intBufs.end()) b.edgeId = edge.edgeId;
        if (upper) {
            const auto end = b.q.isZero() ? upper->endWord() : std::max(b.q.endWord(), upper->endWord()) + 1;
            b.q.reserveRange(base, end);
        } else {
            b.q.reserveSum(share);
        }
        b.pendingLoci.reserve(checkedAddSize(b.pendingLoci.size(), checkedAddSize(additions, b.q.isPositive() ? 1u : 0u)));
        b.arrivals.reserve(checkedAddSize(b.arrivals.size(), additions));
    }
}

CoreVec<WeightedLocus> tokenWeightedLoci(const RuntimeToken& t, ScaledPos scale, AllocState a) {
    CoreVec<WeightedLocus> out{CoreAllocator<WeightedLocus>{a}};
    if (scale.isZero()) return out;
    if (t.lociWeights.empty()) {
        const ScaledPos w = ScaledPos::mul(scale, t.amount.toScaledPos());
        if (!w.isZero()) {
            out.emplace_back(a, t.locus, w);
        }
    } else {
        out.reserve(t.lociWeights.size());
        for (const auto& wl : t.lociWeights) {
            const ScaledPos w = ScaledPos::mul(scale, wl.weight);
            if (!w.isZero()) {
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
    ScaledPos bestW = entries[0].weight;
    for (size_t i = 1; i < entries.size(); ++i) {
        if (ScaledPos::cmp(bestW, entries[i].weight) < 0) { // strict '<' preserves first tie-break
            bestW = entries[i].weight;
            bestIdx = i;
        }
    }
    return entries[bestIdx].locus;
}

bool coreReach(const OgmrGraphImpl& g, uint32_t u, uint32_t v) noexcept {
    return (u == v) || g.reaches(u, v);
}

bool vecContainsU32(const CoreVec<uint32_t>& xs, uint32_t v) noexcept {
    for (uint32_t x : xs) {
        if (x == v) return true;
    }
    return false;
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
      streamKeyIndex(a), unhandledKeyIndex(a), openUnhandledIndex(a),
      nodeAcc(graph->nCV, ExactScalar(a), CoreAllocator<ExactScalar>{a}),
      nodeCleanAcc(graph->nCV, ExactScalar(a), CoreAllocator<ExactScalar>{a}),
      nodeZeroRejected(graph->nCV, ZeroVisits(a), a),
      nodeHasLocus(graph->nCV, false, CoreAllocator<bool>{a}),
      nodeLocus(CoreAllocator<AlignedLocusBuf>{a}),
      nodeRemDecayDt(graph->nCV, 0.0, CoreAllocator<double>{a}),
      fixedBeforeDecay(validatedStepMode == OGMR_STEP_MODE_FIXED ? graph->nCV : 0u,
                       ExactScalar(a), CoreAllocator<ExactScalar>{a}),
      fixedBeforeDecayDt(validatedStepMode == OGMR_STEP_MODE_FIXED ? graph->nCV : 0u, 0.0, a),
      nodeFireRemDt(graph->nCV, -1.0, CoreAllocator<double>{a}),
      nodeContingentTurn(graph->nCV, 0u, CoreAllocator<uint32_t>{a}),
      nodeBrokeZeroTime(graph->nCV, 0u, CoreAllocator<uint8_t>{a}),
      intBufs(CoreAllocator<IntBufState>{a}),
      inChannels(CoreAllocator<InChState>{a}),
      outChannels(CoreAllocator<OutChState>{a}),
      unhandledChs(CoreAllocator<UnhandledChState>{a}),
      pendingTokens(CoreAllocator<RuntimeToken>{a}),
      indivisiblePlans(a),
      ledger(graph->lexicon->measures.size(), MeasureLedger(a), CoreAllocator<MeasureLedger>{a}),
      tickSteppedEdges(a) {
    // Index 0 sentinel in intern tables
    streamKeys.push_back(StreamKey{});
    unhandledKeys.push_back(UnhandledKey{});
    // Reserve alongside the sentinel entries. The first channel settlement
    // must not have to allocate a table for its spill key.
    streamKeyIndex.reserve(streamKeys.size(), [](uint32_t) { return 0u; });
    unhandledKeyIndex.reserve(unhandledKeys.size(), [](uint32_t) { return 0u; });

    nodeLocus.reserve(graph->nCV);
    for (uint32_t i = 0; i < graph->nCV; ++i) {
        nodeLocus.emplace_back(a);
    }
    if (desc) {
        initLocus.assign(desc->initialLocus);
    }
}

namespace {
template<class... Fields>
size_t keyHash(Fields... fields) noexcept {
    uint32_t hash = 2166136261u;
    ((hash = (hash ^ static_cast<uint32_t>(fields)) * 16777619u), ...);
    hash ^= hash >> 16;
    hash *= 0x7feb352du;
    return hash ^ (hash >> 15);
}

size_t keyHash(const StreamKey& k) noexcept {
    return keyHash(k.kind, k.id, k.slotIdx, k.parentIdx);
}
size_t keyHash(const UnhandledKey& k) noexcept {
    return keyHash(k.kind, k.a, k.b, k.c, k.skIdx);
}

template<class Key>
uint32_t internKey(CoreVec<Key>& keys, RunIndex& index, const Key& key) {
    const size_t hash = keyHash(key);
    const auto found = index.find(hash, [&](uint32_t i) { return keys[i] == key; });
    if (found != UINT32_MAX) return found;
    const auto needed = checkedAddSize(keys.size(), 1);
    index.reserve(needed, [&](uint32_t i) { return keyHash(keys[i]); });
    growReserve(keys, needed);
    const auto i = static_cast<uint32_t>(keys.size());
    keys.push_back(key);
    index.insert(hash, i);
    return i;
}
} // namespace

uint32_t OgmrRunImpl::internStreamKey(StreamKey sk) {
    return internKey(streamKeys, streamKeyIndex, sk);
}

uint32_t OgmrRunImpl::internUnhandledKey(UnhandledKey uk) {
    return internKey(unhandledKeys, unhandledKeyIndex, uk);
}

void OgmrRunImpl::checkChannelIdRoom(size_t count) const {
    constexpr uint64_t limit = uint64_t{UINT32_MAX} + 1u;
    if (nextChannelId == 0u || nextChannelId > limit || count > limit - nextChannelId)
        throw std::bad_alloc();
}

uint32_t OgmrRunImpl::allocateChannelId() noexcept {
    assert(nextChannelId >= 1u && nextChannelId <= UINT32_MAX);
    return static_cast<uint32_t>(nextChannelId++);
}

void OgmrRunImpl::reserveChannelSlots(size_t spills, size_t other) {
    const size_t count = checkedAddSize(spills, other);
    checkChannelIdRoom(count);
    if (spills) reserveUnhandledChannels(checkedAddSize(unhandledChs.size(), spills));
    channelArena.reserve(count);
}

void OgmrRunImpl::reserveUnhandledChannels(size_t count) {
    openUnhandledIndex.reserve(count, [&](uint32_t i) {
        return keyHash(unhandledChs[i].measureIdx, unhandledChs[i].keyIdx);
    });
    growReserve(unhandledChs, count);
}

UnhandledChState* OgmrRunImpl::findOpenUnhandled(uint32_t measure, uint32_t key) noexcept {
    const auto i = openUnhandledIndex.find(keyHash(measure, key), [&](uint32_t j) {
        const auto& u = unhandledChs[j];
        return u.measureIdx == measure && u.keyIdx == key;
    });
    return i == UINT32_MAX ? nullptr : &unhandledChs[i];
}

void OgmrRunImpl::removeOpenUnhandled(const UnhandledChState& u) noexcept {
    if (u.isDiscreteCarryover) return;
    openUnhandledIndex.erase(u.handle->stateIndex, [&](uint32_t i) {
        return keyHash(unhandledChs[i].measureIdx, unhandledChs[i].keyIdx);
    });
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
                                              ScaledPos existingWeight,
                                              const CoreVec<WeightedLocus>& incoming,
                                              CoreVec<OgmrLocusMergeEntry>* scratchViews) {
    const bool hasExist = (existingLocus != nullptr) && !existingWeight.isZero();
    size_t posCount = hasExist ? 1u : 0u;
    const AlignedLocusBuf* firstPos = hasExist ? existingLocus : nullptr;
    const AlignedLocusBuf* bestPos  = hasExist ? existingLocus : nullptr;
    ScaledPos bestW = hasExist ? existingWeight : ScaledPos::zero();
    bool needRescale = hasExist && isOutOfNormalDoubleRange(existingWeight);
    int64_t maxExp2 = hasExist ? existingWeight.exp2 : std::numeric_limits<int64_t>::min();

    for (const auto& wl : incoming) {
        if (!wl.weight.isZero()) {
            ++posCount;
            if (!firstPos) {
                firstPos = &wl.locus;
                bestPos  = &wl.locus;
                bestW    = wl.weight;
            } else if (ScaledPos::cmp(bestW, wl.weight) < 0) { // strict '<' preserves first tie-break
                bestW   = wl.weight;
                bestPos = &wl.locus;
            }
            if (isOutOfNormalDoubleRange(wl.weight)) needRescale = true;
            if (!wl.weight.isInf && wl.weight.exp2 > maxExp2) maxExp2 = wl.weight.exp2;
        }
    }
    if (posCount == 0u) return fallback;
    if (posCount == 1u) return *firstPos;
    const AlignedLocusBuf& defaultMax = bestPos ? *bestPos : fallback;
    if (!adapter.mergeLoci) return defaultMax;

    // Uniform power-of-2 rescaling ONLY when any positive weight falls outside normal double range
    // [2^-1022, DBL_MAX], preserving exact relative ratios for sub-double weights (e.g. [2^-1080, 2^-1080] -> [0.5, 0.5])
    // while leaving normal weights (e.g. [2.0, 3.0, 4.0]) byte-for-byte unchanged!
    const int64_t shiftExp2 = (needRescale && maxExp2 != std::numeric_limits<int64_t>::min())
                                  ? -maxExp2
                                  : 0;

    OgmrLocusMergeEntry stackViews[8];
    CoreVec<OgmrLocusMergeEntry> localHeapViews{CoreAllocator<OgmrLocusMergeEntry>{alloc}};
    OgmrLocusMergeEntry* viewsPtr = stackViews;
    if (posCount > 8u) {
        CoreVec<OgmrLocusMergeEntry>& hv = scratchViews ? *scratchViews : localHeapViews;
        hv.clear();
        hv.reserve(posCount);
        if (hasExist) {
            hv.push_back(OgmrLocusMergeEntry{existingLocus->view(), projectMergeWeight(existingWeight, shiftExp2)});
        }
        for (const auto& wl : incoming) {
            if (!wl.weight.isZero()) {
                hv.push_back(OgmrLocusMergeEntry{wl.locus.view(), projectMergeWeight(wl.weight, shiftExp2)});
            }
        }
        viewsPtr = hv.data();
    } else {
        size_t k = 0;
        if (hasExist) {
            stackViews[k++] = OgmrLocusMergeEntry{existingLocus->view(), projectMergeWeight(existingWeight, shiftExp2)};
        }
        for (const auto& wl : incoming) {
            if (!wl.weight.isZero()) {
                stackViews[k++] = OgmrLocusMergeEntry{wl.locus.view(), projectMergeWeight(wl.weight, shiftExp2)};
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

AlignedLocusBuf OgmrRunImpl::mergeTwoLoci(const AlignedLocusBuf& a, ScaledPos wa,
                                          const AlignedLocusBuf& b, ScaledPos wb) noexcept {
    const bool posA = !wa.isZero();
    const bool posB = !wb.isZero();
    if (!posA && !posB) return b;
    if (posA && !posB) return a;
    if (!posA && posB) return b;
    const AlignedLocusBuf& defaultMax = (ScaledPos::cmp(wa, wb) < 0) ? b : a; // strict '<' preserves first tie-break
    if (!adapter.mergeLoci) return defaultMax;

    const bool needRescale = isOutOfNormalDoubleRange(wa) || isOutOfNormalDoubleRange(wb);
    int64_t shiftExp2 = 0;
    if (needRescale) {
        const int64_t maxE = std::max(wa.isInf ? int64_t{0} : wa.exp2, wb.isInf ? int64_t{0} : wb.exp2);
        shiftExp2 = -maxE;
    }

    OgmrLocusMergeEntry views[2] = {
        OgmrLocusMergeEntry{a.view(), projectMergeWeight(wa, shiftExp2)},
        OgmrLocusMergeEntry{b.view(), projectMergeWeight(wb, shiftExp2)}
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

// Return whether the caller must include a fresh handle in its publication batch.
bool OgmrRunImpl::reserveUnhandled(uint32_t m, const ExactScalar& bound, std::optional<uint32_t> key) {
    if (!bound.isPositive()) return false;
    ledger[m].unhandled.reserveSum(bound);
    if (key) {
        if (auto* u = findOpenUnhandled(m, *key)) {
            u->pendingAmt.reserveSum(bound);
            return false;
        }
    }
    return true;
}

void OgmrRunImpl::emitUnhandled(uint32_t measureIdx, double dTau, ExactScalar&& amt,
                                const AlignedLocusBuf& locus,
                                std::optional<uint32_t> persistKeyIdx) noexcept {
    if (!amt.isPositive()) return;
    ledger[measureIdx].unhandled.addNoAlloc(amt);
    const double kInf = std::numeric_limits<double>::infinity();
    const double kMaxD = std::numeric_limits<double>::max();
    const double cleanDt = clampNonneg(dTau);

    if (!persistKeyIdx) {
        if (amt.cmp(kMaxD) <= 0) {
            const uint32_t cid = allocateChannelId();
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
        // Discrete OUT(NONE) strictly > DBL_MAX: emit one capped DBL_MAX step this tick and retain
        // the exact remainder as a carryover OUT(NONE) channel (zero silent truncation, <= 1 step/tick).
        const uint32_t stateIdx = static_cast<uint32_t>(unhandledChs.size());
        UnhandledChState u(alloc);
        u.locus = locus;
        const uint32_t cid = allocateChannelId();
        OgmrChannelImpl* handle = channelArena.allocate(
            this, cid, ChannelRole::OutNone, stateIdx, true);

        amt.subNoAlloc(ExactScalar(kMaxD));

        u.channelId           = cid;
        u.handle              = handle;
        u.keyIdx              = std::numeric_limits<uint32_t>::max();
        u.measureIdx          = measureIdx;
        u.fedThisTick         = true;
        u.steppedThisTick     = true;
        u.isDiscreteCarryover = true;
        u.closed              = false;
        u.pendingAmt          = std::move(amt);
        u.pendingDt           = cleanDt;
        unhandledChs.push_back(std::move(u));

        (void)dispatchOpen(handle, OGMR_CHANNEL_DIRECTION_OUT, measureIdx,
                           OGMR_CONCEPT_ID_NONE, nullptr, kInf, unhandledChs[stateIdx].locus);
        (void)dispatchStep(handle, OGMR_CHANNEL_DIRECTION_OUT, measureIdx,
                           OGMR_CONCEPT_ID_NONE, nullptr, cleanDt, kMaxD, unhandledChs[stateIdx].locus);
        return;
    }

    const uint32_t keyIdx = *persistKeyIdx;
    if (auto* existing = findOpenUnhandled(measureIdx, keyIdx)) {
        auto& u = *existing;
        AlignedLocusBuf nextLoc = u.pendingAmt.isPositive()
            ? mergeTwoLoci(u.locus, u.pendingAmt.toScaledPos(), locus, amt.toScaledPos())
            : locus;
        u.locus = std::move(nextLoc);
        u.fedThisTick = true;
        u.pendingAmt.addNoAlloc(amt);
        if (cleanDt > u.pendingDt) u.pendingDt = cleanDt;
        return;
    }

    // Prepare state & reserve capacity BEFORE exposing handle in openChannel (OOM publication safety)
    const uint32_t stateIdx = static_cast<uint32_t>(unhandledChs.size());
    UnhandledChState u(alloc);
    u.locus = locus; // noexcept COW copy
    const uint32_t cid = allocateChannelId();
    OgmrChannelImpl* handle = channelArena.allocate(
        this, cid, ChannelRole::OutNone, stateIdx, true);

    u.channelId           = cid;
    u.handle              = handle;
    u.keyIdx              = keyIdx;
    u.measureIdx          = measureIdx;
    u.fedThisTick         = true;
    u.steppedThisTick     = false;
    u.isDiscreteCarryover = false;
    u.closed              = false;
    u.pendingAmt          = std::move(amt);
    u.pendingDt           = cleanDt;
    unhandledChs.push_back(std::move(u)); // noexcept (reserved)
    openUnhandledIndex.insert(keyHash(measureIdx, keyIdx), stateIdx);

    (void)dispatchOpen(handle, OGMR_CHANNEL_DIRECTION_OUT, measureIdx,
                       OGMR_CONCEPT_ID_NONE, nullptr, kInf, unhandledChs[stateIdx].locus);
}

void OgmrRunImpl::injectInflow(uint32_t targetNode, uint32_t measureIdx, double supplied,
                               const AlignedLocusBuf& locus, bool isCont,
                              uint32_t streamKeyIdx, double remDt) noexcept {
    RuntimeToken tok(alloc);
    tok.targetNode   = targetNode;
    tok.measureIdx   = measureIdx;
    tok.amount.set(supplied);
    tok.refScale.set(supplied);
    tok.locus        = locus;
    tok.isContinuous = isCont;
    tok.cleanCredit  = true;
    tok.streamKeyIdx = streamKeyIdx;
    tok.remDt        = remDt;
    tok.spanDt       = isCont ? remDt : 0.0;
    tok.zeroHops     = 0;
    pendingTokens.insert(pendingTokens.begin(), std::move(tok));
    ledger[measureIdx].inflow.addNoAlloc(ExactScalar(supplied));
}

void OgmrRunImpl::convertHeadAlong(const CompiledConvRoute& route, double dTau) {
    if (pendingTokens.empty() || route.edges.empty()) return;
    if (pendingTokens.front().measureIdx != route.edges.front().u) return;

    const size_t nHops = route.edges.size();
    const auto& head0 = pendingTokens.front();
    const ExactScalar& srcAmt = head0.amount;
    const ExactScalar& srcRef = head0.refScale;
    const AlignedLocusBuf tokLoc = head0.locus;
    const bool tokCont = head0.isContinuous;
    const uint32_t tokNode = head0.targetNode;
    const uint32_t tokSk = head0.streamKeyIdx;
    const double sinkDt = head0.terminalDt(dTau);
    const int64_t dstGridExp = cycleGridExponent(*graph, tokNode);
    auto atDelayedCycleFloor = [&]() {
        if (!head0.fromDelay || !graph->reaches(tokNode, tokNode))
            return false;
        auto dstGridUnit = ExactPosRat::one(alloc);
        dstGridUnit.exp2 = dstGridExp;
        return ExactPosRat::cmp(ExactPosRat::mul(srcAmt.toExactPosRat(alloc), route.exactRateProd), dstGridUnit) <= 0;
    };
    // A LIF firing or delayed channel resets the hop counter even on a feedback cycle.
    const bool exactCycleFloor = head0.zeroHops >= graph->nCV ||
        (streamKeys[tokSk].kind == StreamKeyKind::LifPulse && graph->zeroActiveReaches(tokNode, tokNode)) ||
        atDelayedCycleFloor();
    CoreVec<int64_t> suffixAmpShift(alloc);
    if (exactCycleFloor) {
        // Every rate is dyadic. The normalized suffix is a power of two
        // exactly when its odd numerator is one.
        suffixAmpShift.resize(nHops);
        auto suffix = ExactPosRat::one(alloc);
        for (size_t i = nHops; i-- > 0;) {
            suffix = ExactPosRat::mul(suffix, ExactPosRat::fromPositiveDouble(alloc, route.edges[i].rate));
            if (suffix.cmpOne() > 0)
                suffixAmpShift[i] = checkedExponent(suffix.leadingExponent(), suffix.num.bitLength() > 1);
        }
    }
    auto ratToExact = [&](const ExactPosRat& r, int64_t gridExp) {
        return exactCycleFloor ? ExactScalar::fromExactPosRatFloorAt(r, gridExp)
                               : ExactScalar::fromExactPosRatRne(r);
    };
    ExactPosRat curRat = srcAmt.toExactPosRat(alloc);
    ExactPosRat curRefRat = srcRef.toExactPosRat(alloc);

    CoreVec<ExactScalar> hopMidInExacts{CoreAllocator<ExactScalar>{alloc}};
    CoreVec<ExactScalar> hopWasteExacts{CoreAllocator<ExactScalar>{alloc}};
    hopMidInExacts.reserve(nHops);
    hopWasteExacts.reserve(nHops);

    CoreVec<std::optional<uint32_t>> pKeys(nHops, std::nullopt, CoreAllocator<std::optional<uint32_t>>{alloc});
    size_t wasteHops = 0;

    for (size_t i = 0; i < nHops; ++i) {
        const auto& e = route.edges[i];
        const double rate = clampNonneg(e.rate);
        const double loss = clampFinite(e.loss, 0.0, 1.0);

        const auto hopGridExp = exactCycleFloor ? checkedExponent(dstGridExp, -suffixAmpShift[i]) : dstGridExp;
        hopMidInExacts.push_back(i == 0 ? srcAmt : ratToExact(curRat, hopGridExp));
        const auto& midInEx = hopMidInExacts.back();
        ExactScalar wEx(alloc);
        if (loss > 0.0 && midInEx.isPositive()) {
            const auto wRat = ExactPosRat::mul(midInEx.toExactPosRat(alloc),
                                               ExactPosRat::fromPositiveDouble(alloc, loss));
            wEx = ratToExact(wRat, hopGridExp);
            if (wEx.cmp(midInEx) > 0) wEx = midInEx;
        }

        if (wEx.isPositive()) {
            if (tokCont) {
                pKeys[i] = internUnhandledKey(UnhandledKey{
                    UnhandledKeyKind::ConvLoss, tokNode, e.u, e.v, tokSk});
            }
        }
        hopWasteExacts.push_back(std::move(wEx));
        const auto factor = ExactPosRat::fromPositiveDouble(alloc, rate);
        curRat = ExactPosRat::mul(curRat, factor);
        curRefRat = ExactPosRat::mul(curRefRat, factor);
    }

    // Project once at the destination, with floor on directed cycles.
    ExactScalar finalAmt = ratToExact(curRat, dstGridExp);
    if (route.rateProdLtOne && srcAmt.isPositive() && finalAmt.cmp(srcAmt) >= 0) {
        finalAmt = srcAmt;
        const auto bit = std::min<int64_t>({-ExactScalar::kFracBits, dstGridExp, srcAmt.lowestBit()});
        finalAmt.sub(ExactScalar::fromPow2(bit, alloc));
        finalAmt.clampNonneg();
    }
    ExactScalar finalRef = ExactScalar::fromExactPosRatRne(curRefRat);

    // Compiled routes are simple paths. Each per-measure accumulator and
    // per-edge loss key is updated at most once during this commit.
    for (size_t i = 0; i < nHops; ++i) {
        const auto m = route.edges[i].u;
        if (i) ledger[m].convIn.reserveSum(hopMidInExacts[i]);
        auto& mid = hopMidInExacts[i];
        mid.reserveRange(hopWasteExacts[i]);
        auto& dest = ledger[m].convOut;
        dest.reserveSum(mid);
        if (hopWasteExacts[i].isPositive() && hopWasteExacts[i].baseWord() < mid.baseWord()) {
            const auto end = dest.isZero() ? mid.endWord() : std::max(dest.endWord(), mid.endWord()) + 1;
            dest.reserveRange(hopWasteExacts[i].baseWord(), end);
        }
        if (reserveUnhandled(m, hopWasteExacts[i], pKeys[i])) ++wasteHops;
    }
    ledger[route.edges.back().v].convIn.reserveSum(finalAmt);
    reserveChannelSlots(wasteHops);

    for (size_t i = 0; i < nHops; ++i) {
        const auto m = route.edges[i].u;
        auto& mid = hopMidInExacts[i];
        if (i) ledger[m].convIn.addNoAlloc(mid);
        mid.subNoAlloc(hopWasteExacts[i]);
        ledger[m].convOut.addNoAlloc(mid);
        emitUnhandled(m, sinkDt, std::move(hopWasteExacts[i]), tokLoc, pKeys[i]);
    }
    auto& tf = pendingTokens.front();
    tf.measureIdx = route.edges.back().v;
    ledger[tf.measureIdx].convIn.addNoAlloc(finalAmt);
    tf.amount = std::move(finalAmt);
    tf.refScale = std::move(finalRef);
    const ScaledPos totalRate = ScaledPos::fromExactPosRat(route.exactRateProd);
    for (auto& wl : tf.lociWeights) wl.weight = ScaledPos::mul(wl.weight, totalRate);
}

namespace {
// All callers reserve the sum of the input sizes before updating live state.
void appendVisit(ZeroVisits& visits, const ZeroVisit& visit) noexcept {
    if (std::find(visits.begin(), visits.end(), visit) == visits.end()) {
        assert(visits.size() < visits.capacity());
        visits.push_back(visit);
    }
}

void appendVisits(ZeroVisits& visits, const ZeroVisits& incoming) noexcept {
    for (const auto& visit : incoming) appendVisit(visits, visit);
}

void mergeRejections(ZeroVisits& old, const ZeroVisits& incoming, bool hadAmount, bool kept) noexcept {
    if (!hadAmount) old.clear();
    if (kept) appendVisits(old, incoming);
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
} // namespace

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

void OgmrRunImpl::addToIntBufNoMerge(uint32_t edgeId, uint32_t targetNode, uint32_t measureIdx,
                                     double bandwidth, ExactScalar&& share,
                                     const AlignedLocusBuf& locus, double remDt,
                                     CoreVec<IntBufState>* spareBuffers, double spanDt) noexcept {
    const double rem = std::min(clampNonneg(remDt), activeTickDt);
    const double span = std::min(clampNonneg(spanDt), rem);
    auto it = std::find_if(intBufs.begin(), intBufs.end(), [&](const auto& b) {
        return b.edgeId == edgeId && b.measureIdx == measureIdx;
    });
    if (it == intBufs.end()) {
        assert(spareBuffers && !spareBuffers->empty());
        // Select by edge ID. Different edges can have different
        // reserved word ranges, even for the same outgoing allocation.
        auto spare = std::find_if(spareBuffers->begin(), spareBuffers->end(), [&](const auto& s) {
            return s.edgeId == edgeId;
        });
        assert(spare != spareBuffers->end());
        if (spare != &spareBuffers->back()) std::swap(*spare, spareBuffers->back());
        intBufs.push_back(std::move(spareBuffers->back()));
        spareBuffers->pop_back();
        it = &intBufs.back();
        it->edgeId = edgeId;
        it->targetNode = targetNode;
        it->measureIdx = measureIdx;
        it->bandwidth = clampNonneg(bandwidth);
    }
    auto& ib = *it;
    if (!ib.q.isPositive()) {
        ib.locus = locus;
        ib.pendingLoci.clear();
    } else if (ib.pendingLoci.empty()) {
        ib.pendingLoci.emplace_back(alloc, ib.locus, ib.q.toScaledPos());
    }
    ib.pendingLoci.emplace_back(alloc, locus, share.toScaledPos());
    ib.q.addNoAlloc(share);
    ib.arrivals.push_back(IntArrival{rem, span, std::move(share)});
    ib.availDt = std::max(ib.availDt, rem);
}

void OgmrRunImpl::routeAllocated(uint32_t measureIdx, const AlignedLocusBuf& locus,
                                 bool isCont, uint32_t skIdx, double remDt,
                                 EdgeShares& allocs, uint32_t nextZeroHops, const ExactScalar& refScale,
                                 bool cleanCredit,
                                 ZeroVisitPool* zeroRejPool,
                                 CoreVec<ExactScalar>* refCopies,
                                 CoreVec<IntBufState>* spareBuffers,
                                 std::optional<double> spanDt, CoreVec<RuntimeToken>* slotTokens,
                                 bool fromDelay) noexcept {
    auto& tokens = slotTokens ? *slotTokens : pendingTokens;
    // Match Lean's `routeAllocated` exact LIFO prepending order for infinite-B tokens:
    for (auto& [ei, share] : allocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) {
            RuntimeToken tok(alloc);
            tok.targetNode   = ce.toNode;
            tok.measureIdx   = measureIdx;
            tok.amount = std::move(share);
            assignRef(tok.refScale, refScale, refCopies);
            tok.locus        = locus;
            tok.isContinuous = isCont;
            tok.fromDelay    = fromDelay;
            tok.streamKeyIdx = skIdx;
            tok.remDt        = remDt;
            tok.spanDt       = isCont ? std::min(spanDt.value_or(remDt), remDt) : 0.0;
            tok.zeroHops     = nextZeroHops;
            if (zeroRejPool && !zeroRejPool->empty()) {
                tok.zeroRejected = std::move(zeroRejPool->back());
                zeroRejPool->pop_back();
            }
            tok.cleanCredit = cleanCredit && tok.zeroRejected.empty();
            tokens.insert(tokens.begin(), std::move(tok));
        } else {
            addToIntBufNoMerge(ce.edgeId, ce.toNode, measureIdx, ce.bandwidth,
                               std::move(share), locus, remDt, spareBuffers,
                               isCont ? spanDt.value_or(remDt) : 0.0);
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

    EdgeShares allocs(alloc);
    ExactScalar rem(alloc);
    const bool cycleFloor = useCycleFloor(*graph, v);
    std::optional<ExactScalar> postSrcAcc;
    if (cycleFloor) {
        postSrcAcc.emplace(nodeAcc[v]);
        postSrcAcc->sub(clampedAmt);
        postSrcAcc->clampNonneg();
    }
    bool lifUsedContingent = false;
    allocateEdgesExact(*graph, v, graph->outEdgeIndices[v], clampedAmt, allocs, rem,
                       cycleFloor, &nodeAcc, &pendingTokens, dTau, 0u, nullptr,
                       nodeContingentTurn[v], &lifUsedContingent, &intBufs, &outChannels,
                       postSrcAcc ? &*postSrcAcc : nullptr, globalContingentTurn);

    // Pre-reserve ALL containers + spare pendingLoci pools + channelArena BEFORE debiting nodeAcc[v]
    size_t infCount = 0;
    size_t finCount = 0;
    for (const auto& [ei, share] : allocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++infCount;
        else ++finCount;
    }
    CoreVec<IntBufState> sparePools(alloc);
    if (infCount > 0) pendingTokens.reserve(checkedAddSize(pendingTokens.size(), infCount));
    if (finCount > 0) {
        intBufs.reserve(checkedAddSize(intBufs.size(), finCount));
        reserveBuffers(*this, sparePools, allocs, m0);
    }
    ZeroVisitPool zeroRejPool(alloc);
    const bool hasClean = nodeCleanAcc[v].isPositive();
    if (!hasClean && !nodeZeroRejected[v].empty()) zeroRejPool.assign(infCount, nodeZeroRejected[v]);
    const bool emitClean = nodeCleanAcc[v].cmp(clampedAmt) >= 0 && zeroRejPool.empty();
    nodeAcc[v].reserveRange(clampedAmt);
    nodeCleanAcc[v].reserveRange(clampedAmt);
    CoreVec<ExactScalar> refs(alloc);
    prepareRefs(refs, infCount, clampedAmt);
    reserveChannelSlots(reserveUnhandled(m0, rem, std::nullopt));

    debitFire(v, clampedAmt);
    if (lifUsedContingent) advanceContingentTurn(v, false, false);
    if (graph->nodes[v].threshold > 0.0 && nodeAcc[v].cmp(graph->nodes[v].threshold) < 0) {
        nodeFireRemDt[v] = -1.0;
    }
    routeAllocated(m0, locus, false, skIdx, dTau, allocs, 0u, clampedAmt,
                   emitClean, &zeroRejPool, &refs, &sparePools, std::nullopt, nullptr, true);
    emitUnhandled(m0, dTau, std::move(rem), locus, std::nullopt);
}

// An indivisible atom has at most one successor. Reclaim its slot when
// the chain ends, including drops before a router gets to distribute it.
void OgmrRunImpl::releaseIndivisiblePlan(uint32_t index) noexcept {
    if (index == UINT32_MAX) return;
    indivisiblePlans[index].clear();
    while (!indivisiblePlans.empty() && indivisiblePlans.back().empty())
        indivisiblePlans.pop_back();
}

void OgmrRunImpl::dropHeadUnhandled(double dTau, std::optional<uint32_t> pKeyIdx) {
    if (pendingTokens.empty()) return;
    const auto& head = pendingTokens.front();
    reserveChannelSlots(reserveUnhandled(head.measureIdx, head.amount, pKeyIdx));
    RuntimeToken t = std::move(pendingTokens.front());
    pendingTokens.erase(pendingTokens.begin());
    releaseIndivisiblePlan(t.indivisiblePlanIdx);
    emitUnhandled(t.measureIdx, dTau, std::move(t.amount), t.locus, pKeyIdx);
}

void OgmrRunImpl::dropBlockedOutHead(double tickDt) {
    const auto& head = pendingTokens.front();
    const double avail0 = clampNonneg(std::min(head.remDt, tickDt));
    const double sinkDt = head.terminalDt(avail0);
    std::optional<uint32_t> key;
    if (head.isContinuous)
        key = internUnhandledKey({UnhandledKeyKind::RestSpill, head.targetNode, 0u, 0u, head.streamKeyIdx});
    dropHeadUnhandled(sinkDt, key);
}

namespace {

bool isBelowQuantumCutoff(const ExactScalar& value, double qEps, const ExactScalar& refScale, AllocState alloc) {
    if (!(qEps > 0.0) || !refScale.isPositive()) return false;
    if (!value.isPositive()) return true;
    const auto lhs = value.toScaledPos();
    const auto rhs = ScaledPos::mul(ScaledPos::fromDouble(qEps), refScale.toScaledPos());
    if (lhs.exp2 + 2 < rhs.exp2) return true;
    if (lhs.exp2 > rhs.exp2 + 2) return false;
    return ExactPosRat::cmp(value.toExactPosRat(alloc),
                            ExactPosRat::mul(ExactPosRat::fromPositiveDouble(alloc, qEps),
                                             refScale.toExactPosRat(alloc))) < 0;
}

} // namespace

void OgmrRunImpl::routeHeadInternal(double dTau) {
    if (pendingTokens.empty()) return;
    const auto& head = pendingTokens.front();
    const uint32_t v = head.targetNode;
    const uint32_t m0 = head.measureIdx;

    if (head.zeroHops >= graph->nCV && quantumEpsilon > 0.0 &&
        isBelowQuantumCutoff(head.amount, quantumEpsilon, head.refScale, alloc)) {
        std::optional<uint32_t> pKey;
        if (head.isContinuous) {
            pKey = internUnhandledKey(UnhandledKey{
                UnhandledKeyKind::RouterSpill, v, 0u, 0u, head.streamKeyIdx});
        }
        dropHeadUnhandled(head.terminalDt(dTau), pKey);
        return;
    }

    EdgeShares allocs(alloc);
    ExactScalar rem(alloc);
    const auto& outgoing = graph->outEdgeIndices[v];
    const auto planIdx = head.indivisiblePlanIdx;
    CoreVec<ExactPosRat> newPlan(alloc);
    auto& plan = planIdx == UINT32_MAX ? newPlan : indivisiblePlans[planIdx];

    // Any directed cycle through v can return a sub-grid atom across delayed
    // edges even when the instantaneous subgraph is acyclic and has an exit.
    const bool exactCycleFloor = planIdx != UINT32_MAX || head.zeroHops >= graph->nCV ||
        useCycleFloor(*graph, v) ||
        (graph->reaches(v, v) &&
         head.amount.cmp(ExactScalar::fromPow2(cycleGridExponent(*graph, v), alloc)) <= 0);
    bool routerUsedContingent = false;
    bool routerUsedZeroProbe = false;
    const bool routerHasZero = !head.zeroRejected.empty();
    const ZeroRevisitCtx routerZr{
        &head.zeroRejected, &nodeBrokeZeroTime, false,
        preferZeroRevisit(routerHasZero), &routerUsedZeroProbe
    };
    allocateEdgesExact(*graph, v, outgoing, head.amount, allocs, rem,
                       exactCycleFloor, &nodeAcc, &pendingTokens, head.remDt, 1u, &plan,
                       nodeContingentTurn[v], &routerUsedContingent, &intBufs, &outChannels,
                       nullptr, globalContingentTurn, routerHasZero ? &routerZr : nullptr);

    std::optional<uint32_t> pKey;
    if (head.isContinuous && rem.isPositive()) {
        pKey = internUnhandledKey(UnhandledKey{
            UnhandledKeyKind::RouterSpill, v, 0u, 0u, head.streamKeyIdx});
    }

    // A unit-weight forwarder also carries the whole atom, even if its
    // sole share fit the grid and distribution had no residual to assign.
    bool forwardPlan = false;
    size_t infCount = 0;
    size_t finCount = 0;
    for (const auto& [ei, share] : allocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) {
            ++infCount;
            if (!plan.empty() && graph->nodes[ce.toNode].kind == CoreNodeKind::Router &&
                share.cmp(head.amount) == 0) forwardPlan = true;
        } else {
            ++finCount;
        }
    }
    CoreVec<ExactScalar> refCopies(alloc);
    prepareRefs(refCopies, infCount, head.refScale);
    reserveChannelSlots(reserveUnhandled(m0, rem, pKey));
    ZeroVisitPool zeroRejPool(alloc);
    if (infCount > 0) {
        pendingTokens.reserve(checkedAddSize(pendingTokens.size(), infCount));
        const auto& headAfterReserve = pendingTokens.front();
        if (!headAfterReserve.zeroRejected.empty()) {
            zeroRejPool.reserve(infCount);
            for (size_t k = 0; k < infCount; ++k) {
                zeroRejPool.push_back(headAfterReserve.zeroRejected);
            }
        }
    }
    CoreVec<IntBufState> sparePools(alloc);
    if (finCount > 0) {
        intBufs.reserve(checkedAddSize(intBufs.size(), finCount));
        reserveBuffers(*this, sparePools, allocs, m0);
    }

    // Publish a new plan last, after all other reservations have succeeded.
    // A failed preparation leaves the head and every live index intact.
    uint32_t childPlan = planIdx;
    if (forwardPlan && planIdx == UINT32_MAX) {
        if (indivisiblePlans.size() >= UINT32_MAX) throw std::bad_alloc();
        childPlan = static_cast<uint32_t>(indivisiblePlans.size());
        growReserve(indivisiblePlans, checkedAddSize(indivisiblePlans.size(), 1u));
        indivisiblePlans.push_back(std::move(newPlan));
    }
    RuntimeToken t = std::move(pendingTokens.front());
    pendingTokens.erase(pendingTokens.begin());
    if (routerHasZero && infCount == 0u && finCount > 0u) {
        nodeBrokeZeroTime[v] |= kBrokeZeroAll;
    }
    if (routerUsedContingent) advanceContingentTurn(v, routerHasZero, routerUsedZeroProbe);

    routeAllocated(m0, t.locus, t.isContinuous, t.streamKeyIdx, dTau, allocs,
                   t.zeroHops + 1u, t.refScale, t.creditsClean(),
                   &zeroRejPool, &refCopies, &sparePools, std::min(t.spanDt, dTau), nullptr, t.fromDelay);
    if (forwardPlan) {
        assert(infCount == 1u && finCount == 0u);
        pendingTokens.front().indivisiblePlanIdx = childPlan;
    } else {
        releaseIndivisiblePlan(planIdx);
    }
    emitUnhandled(m0, t.terminalDt(dTau), std::move(rem), t.locus, pKey);
}

namespace {
// Keep times and rates rational until all boundaries, drain points and joins
// are known. Working in queue units cancels Lean's common normalization by q.
using Rat = ExactPosRat;
struct PipePiece {
    Rat remDt;
    Rat spanDt;
    Rat amount;
};

Rat pipeDifference(const Rat& a, const Rat& b) {
    if (Rat::cmp(a, b) <= 0) return Rat::zero(a.allocState());
    auto result = Rat::subGt(a, b);
    result.reduce();
    return result;
}

void joinPipePieces(CoreVec<PipePiece>& pieces, Rat rem, Rat span, Rat amount) {
    if (amount.isZero() || span.isZero()) return;
    span.reduce();
    amount.reduce();
    if (!pieces.empty()) {
        auto& prev = pieces.back();
        if (Rat::cmp(pipeDifference(prev.remDt, prev.spanDt), rem) == 0 &&
            Rat::cmp(Rat::mul(prev.amount, span), Rat::mul(amount, prev.spanDt)) == 0) {
            prev.spanDt = Rat::add(prev.spanDt, span);
            prev.amount = Rat::add(prev.amount, amount);
            prev.spanDt.reduce();
            prev.amount.reduce();
            return;
        }
    }
    pieces.push_back({std::move(rem), std::move(span), std::move(amount)});
}

CoreVec<PipePiece> pipeWalk(const CoreVec<PipePiece>& arrivals, const CoreVec<Rat>& times, double bw) {
    const auto a = times.allocState();
    CoreVec<PipePiece> pieces(a);
    auto backlog = Rat::zero(a);
    const bool finite = !std::isinf(bw);
    const auto rate = finite ? Rat::fromPositiveDouble(a, bw) : Rat::zero(a);
    for (size_t j = 1; j < times.size(); ++j) {
        const auto& r = times[j - 1];
        const auto& stop = times[j];
        const auto width = pipeDifference(r, stop);
        auto inflow = Rat::zero(a);
        for (const auto& x : arrivals) {
            const int start = Rat::cmp(r, x.remDt);
            if (x.spanDt.isZero()) {
                if (start == 0) backlog = Rat::add(backlog, x.amount);
            } else if (start <= 0 && Rat::cmp(pipeDifference(x.remDt, x.spanDt), stop) <= 0) {
                inflow = Rat::add(inflow, Rat::mul(x.amount, Rat::div(width, x.spanDt)));
                inflow.reduce();
            }
        }
        auto avail = Rat::add(backlog, inflow);
        avail.reduce();
        const auto cap = finite ? Rat::mul(rate, width) : avail;
        const bool drains = Rat::cmp(avail, cap) < 0;
        const auto& dq = drains ? avail : cap;
        if (drains && !inflow.isZero() && !backlog.isZero()) {
            auto drain = Rat::div(backlog, pipeDifference(rate, Rat::div(inflow, width)));
            drain.reduce();
            const auto first = Rat::mul(rate, drain);
            joinPipePieces(pieces, r, drain, first);
            joinPipePieces(pieces, pipeDifference(r, drain), pipeDifference(width, drain),
                           pipeDifference(dq, first));
        } else if (drains && inflow.isZero()) {
            joinPipePieces(pieces, r, Rat::div(dq, rate), dq);
        } else {
            joinPipePieces(pieces, r, width, dq);
        }
        backlog = pipeDifference(avail, dq);
    }
    return pieces;
}

void appendPipeToken(CoreVec<RuntimeToken>& tokens, const IntBufState& b,
                     double rem, double span, ExactScalar amount) {
    if (!amount.isPositive()) return;
    auto& tok = tokens.emplace_back(tokens.allocState());
    tok.targetNode = b.targetNode;
    tok.measureIdx = b.measureIdx;
    tok.refScale = amount;
    tok.amount = std::move(amount);
    tok.isContinuous = true;
    tok.cleanCredit = true;
    tok.remDt = rem;
    tok.spanDt = std::min(rem, span);
}

// Bound exact cumulative volume first. Round a non-dyadic boundary only once,
// then difference the projected prefixes. A drained queue ends at exactly b.q.
ExactScalar boundPipe(const IntBufState& b, const CoreVec<PipePiece>& pieces,
                      CoreVec<RuntimeToken>& tokens) {
    const auto a = tokens.allocState();
    const auto limit = b.q.toExactPosRat(a);
    auto volume = Rat::zero(a);
    ExactScalar total(a);
    for (const auto& piece : pieces) {
        volume = Rat::add(volume, piece.amount);
        volume.reduce();
        const bool exhausted = Rat::cmp(volume, limit) >= 0;
        auto prefix = exhausted ? b.q : ExactScalar::fromPipePrefix(volume);
        if (prefix.cmp(total) > 0) {
            auto amount = prefix;
            amount.sub(total);
            const double remD = piece.remDt.toDouble();
            double spanD = piece.spanDt.toDouble();
            // A zero span denotes the entire remaining tick in effSpan().
            if (!piece.spanDt.isZero() && remD > 0.0 && !(spanD > 0.0)) {
                spanD = std::min(remD, std::numeric_limits<double>::denorm_min());
            }
            appendPipeToken(tokens, b, remD, spanD, std::move(amount));
            total = std::move(prefix);
        }
        if (exhausted) break;
    }
    return total;
}

// Both internal buffers and world outputs integrate the same arrival history.
CoreVec<PipePiece> pipeSupport(const CoreVec<IntArrival>& history, const ExactScalar& q,
                               double dt, double bandwidth) {
    const auto a = history.allocState();
    CoreVec<PipePiece> arrivals(a);
    CoreVec<Rat> times(a);
    ExactScalar incoming(a);
    for (const auto& x : history) {
        if (!x.amount.isPositive()) continue;
        incoming.add(x.amount);
        auto rem = Rat::fromPositiveDouble(a, x.remDt);
        auto span = Rat::fromPositiveDouble(a, x.spanDt);
        if (!rem.isZero()) times.push_back(rem);
        auto end = pipeDifference(rem, span);
        if (!end.isZero()) times.push_back(std::move(end));
        arrivals.push_back({std::move(rem), std::move(span), x.amount.toExactPosRat(a)});
    }
    auto carry = q;
    carry.sub(incoming);
    if (carry.isPositive()) {
        times.push_back(Rat::fromPositiveDouble(a, dt));
        arrivals.push_back({times.back(), Rat::zero(a), carry.toExactPosRat(a)});
    }
    if (times.empty()) return CoreVec<PipePiece>(a);
    std::sort(times.begin(), times.end(), [](const Rat& x, const Rat& y) { return Rat::cmp(x, y) > 0; });
    const auto end = std::unique(times.begin(), times.end(),
                                 [](const Rat& x, const Rat& y) { return Rat::cmp(x, y) == 0; });
    while (times.end() != end) times.pop_back();
    times.push_back(Rat::zero(a));
    return pipeWalk(arrivals, times, bandwidth);
}

ExactScalar pipeSchedule(const IntBufState& b, CoreVec<RuntimeToken>& tokens) {
    const auto a = tokens.allocState();
    const double dt = clampNonneg(b.availDt);
    if (!b.q.isPositive() || !(dt > 0.0) || !(b.bandwidth > 0.0)) return ExactScalar(a);
    if (b.arrivals.empty()) {
        auto dq = sliceQtyExact(b.q, dt, b.bandwidth);
        double span = dt;
        if (std::isfinite(b.bandwidth) && dq.cmp(exactDoubleProduct(b.bandwidth, dt)) < 0) {
            span = std::min(dt, Rat::div(dq.toExactPosRat(a), Rat::fromPositiveDouble(a, b.bandwidth)).toDouble());
            if (!(span > 0.0)) span = std::min(dt, std::numeric_limits<double>::denorm_min());
        }
        appendPipeToken(tokens, b, dt, span, dq);
        return dq;
    }
    return boundPipe(b, pipeSupport(b.arrivals, b.q, dt, b.bandwidth), tokens);
}

// Limit service in queue units. A budget cap can interrupt the last piece
// mid-stream, so shorten that interval at the same rate and discard the tail.
Rat boundOutSupport(CoreVec<PipePiece>& pieces, const ExactScalar& limit) {
    auto left = limit.toExactPosRat(pieces.allocState());
    auto total = Rat::zero(pieces.allocState());
    size_t n = 0;
    for (auto& p : pieces) {
        if (left.isZero()) break;
        if (Rat::cmp(p.amount, left) > 0) {
            p.spanDt = Rat::mul(p.spanDt, Rat::div(left, p.amount));
            p.spanDt.reduce();
            p.amount = left;
        }
        total = Rat::add(total, p.amount);
        total.reduce();
        left = pipeDifference(left, p.amount);
        ++n;
    }
    while (pieces.size() > n) pieces.pop_back();
    return total;
}

double positiveDuration(const Rat& duration, double limit) {
    if (duration.isZero()) return 0.0;
    return std::min(limit, std::max(duration.toDouble(), std::numeric_limits<double>::denorm_min()));
}

struct OutWindow {
    double rem;
    double span;
    std::optional<Rat> fraction;
};

// FLOW is known before dispatch. Project exact cumulative volumes once,
// then difference the prefixes so the final piece owns the exact residual.
void prepareFlowPrefix(PieceShares& prefixes, const EdgeShares& shares, const Rat& fraction) {
    const auto a = shares.allocState();
    auto& prefix = prefixes.emplace_back(a);
    prefix.reserve(shares.size());
    for (const auto& [ei, share] : shares) {
        auto part = Rat::mul(share.toExactPosRat(a), fraction);
        prefix.emplace_back(ei, ExactScalar::fromPipePrefix(part));
    }
}

void differencePrefixes(PieceShares& prefixes, EdgeShares& last) noexcept {
    auto* next = &last;
    for (size_t j = prefixes.size(); j > 0; --j) {
        auto& prefix = prefixes[j - 1];
        for (size_t i = 0; i < last.size(); ++i) {
            auto& amount = (*next)[i].second;
            auto& prev = prefix[i].second;
            if (prev.cmp(amount) > 0) prev.assignNoAlloc(amount);
            amount.subNoAlloc(prev);
        }
        next = &prefix;
    }
}

// A prefix multiplies the original share only once, independent of the
// number of pieces. All products and differences use reserved word ranges.
void splitPrepared(PieceShares& prefixes, EdgeShares& shares, const CoreVec<OutWindow>& windows,
                   ExactScalar::PipePrefixScratch& scratch) noexcept {
    for (size_t j = 0; j < prefixes.size(); ++j) {
        for (size_t i = 0; i < shares.size(); ++i) {
            ExactScalar::mulRatPipePrefixNoAlloc(shares[i].second, *windows[j].fraction,
                                                 prefixes[j][i].second, scratch);
        }
    }
    differencePrefixes(prefixes, shares);
}
} // namespace

void OgmrRunImpl::stepOneIntBuf(uint32_t targetEdgeId) {
    for (auto& b : intBufs) {
        if (b.edgeId != targetEdgeId) continue;
        CoreVec<RuntimeToken> tokens(alloc);
        const auto total = pipeSchedule(b, tokens);
        if (total.isPositive()) {
            const auto key = internStreamKey(StreamKey{StreamKeyKind::IntEdge, b.edgeId, 0u, 0u});
            pendingTokens.reserve(checkedAddSize(pendingTokens.size(), tokens.size()));
            b.pendingLoci.reserve(1u);
            b.q.reserveRange(total);
            auto loc = resolvePoolLocus(b.locus, nullptr, ScaledPos::zero(), b.pendingLoci);
            for (auto& tok : tokens) {
                tok.streamKeyIdx = key;
                tok.locus = loc;
                tok.fromDelay = true;
            }
            b.q.subNoAlloc(total);
            b.locus = std::move(loc);
            b.pendingLoci.clear();
            if (b.q.isPositive()) b.pendingLoci.emplace_back(alloc, b.locus, b.q.toScaledPos());
            pendingTokens.insert(pendingTokens.begin(), std::make_move_iterator(tokens.begin()),
                                 std::make_move_iterator(tokens.end()));
            // Fresh tokens from a finite pipe begin a new zero-time chain (T3-R32-H1).
            finishZeroEpochChain();
        }
        // A drained queue can retain a large number of inline scalar slots.
        // Release them before downstream channel vectors grow.
        if (b.q.isZero()) {
            b.arrivals = CoreVec<IntArrival>(alloc);
            b.pendingLoci = CoreVec<WeightedLocus>(alloc);
        } else b.arrivals.clear();
        b.availDt = 0.0;
        return;
    }
}

void OgmrRunImpl::feedHeadToOutCh(uint32_t nodeIdx, double tickDt) {
    if (pendingTokens.empty()) return;
    if (pendingTokens.front().blockedAt(nodeIdx)) {
        dropBlockedOutHead(tickDt);
        return;
    }
    const auto& cn = graph->nodes[nodeIdx];
    const uint32_t m0 = pendingTokens.front().measureIdx;

    // 1. Try refilling an existing open continuous OUT channel with matching (nodeIdx, measureIdx, streamKey)
    if (pendingTokens.front().isContinuous) {
        const uint32_t headSk = pendingTokens.front().streamKeyIdx;
        for (auto& c : outChannels) {
            if (!c.closed && c.nodeIdx == nodeIdx && c.measureIdx == m0 &&
                c.hasStreamKey && c.streamKeyIdx == headSk) {
                // Stage fallible locus resolution BEFORE erasing head token!
                c.q.reserveSum(pendingTokens.front().amount);
                if (pendingTokens.front().amount.isPositive())
                    c.arrivals.reserve(checkedAddSize(c.arrivals.size(), 1u));
                const bool hadQ = c.q.isPositive();
                const auto& incoming = pendingTokens.front();
                if (hadQ && incoming.amount.isPositive() && !c.zeroRejected.empty())
                    c.zeroRejected.reserve(checkedAddSize(c.zeroRejected.size(), incoming.zeroRejected.size()));
                auto inc = tokenWeightedLoci(pendingTokens.front(), ScaledPos::fromDouble(1.0), alloc);
                const AlignedLocusBuf& fb = hadQ ? c.locus : pendingTokens.front().locus;
                AlignedLocusBuf nextLoc = resolvePoolLocus(fb, &c.locus, c.q.toScaledPos(), inc);

                RuntimeToken t = std::move(pendingTokens.front());
                pendingTokens.erase(pendingTokens.begin());
                c.locus = std::move(nextLoc);
                c.q.addNoAlloc(t.amount);
                if (hadQ) {
                    if (t.refScale.cmp(c.refScale) > 0) c.refScale = std::move(t.refScale);
                    if (t.zeroHops > c.zeroHops) c.zeroHops = t.zeroHops;
                    c.fromDelay = c.fromDelay || t.fromDelay;
                    if (t.amount.isPositive()) {
                        if (c.zeroRejected.empty() || t.zeroRejected.empty()) c.zeroRejected.clear();
                        else appendVisits(c.zeroRejected, t.zeroRejected);
                    }
                } else {
                    c.openLocus = c.locus;
                    c.refScale     = std::move(t.refScale);
                    c.zeroHops     = t.zeroHops;
                    c.fromDelay    = t.fromDelay;
                    c.zeroRejected = std::move(t.zeroRejected);
                }
                c.fedThisTick = true;
                const double availCand = clampNonneg(std::min(t.remDt, tickDt));
                if (availCand > c.availDt) c.availDt = availCand;
                const double span = std::min(t.effSpan(), availCand);
                if (t.amount.isPositive()) c.arrivals.push_back({availCand, span, std::move(t.amount)});
                c.activeSpan = hadQ ? std::max(c.activeSpan, span) : span;
                return;
            }
        }
    }

    // 2. Open a new OUT(concept) channel — pre-stage ALL fallible resources (including immediate-rejection
    // REST routing, zeroRejected pools, spare IntBuf pools & channelArena slots!) BEFORE publishing handle!
    EdgeShares rejectAllocs(alloc);
    ExactScalar rejectRem(alloc);
    const bool rejectCycleFloor = graph->reaches(nodeIdx, nodeIdx) &&
        pendingTokens.front().amount.cmp(ExactScalar::fromPow2(cycleGridExponent(*graph, nodeIdx), alloc)) <= 0;
    bool rejectUsedContingent = false;
    bool rejectUsedZeroProbe = false;
    const bool rejectHasZero = !pendingTokens.front().zeroRejected.empty();
    const ZeroRevisitCtx rejectZr{
        &pendingTokens.front().zeroRejected, &nodeBrokeZeroTime, true,
        preferZeroRevisit(rejectHasZero), &rejectUsedZeroProbe
    };
    allocateEdgesExact(*graph, nodeIdx, graph->exitEdgesOf(nodeIdx, OGMR_EXIT_KIND_REST),
                       pendingTokens.front().amount, rejectAllocs, rejectRem,
                       rejectCycleFloor, &nodeAcc, &pendingTokens, pendingTokens.front().remDt,
                       0u, nullptr, nodeContingentTurn[nodeIdx], &rejectUsedContingent,
                       &intBufs, &outChannels, nullptr, globalContingentTurn, &rejectZr);
    size_t rejectInfCount = 0;
    size_t rejectFinCount = 0;
    for (const auto& [ei, share] : rejectAllocs) {
        if (!share.isPositive()) continue;
        const auto& ce = graph->edges[ei];
        if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++rejectInfCount;
        else ++rejectFinCount;
    }

    checkChannelIdRoom(1u);
    const auto candidateId = static_cast<uint32_t>(nextChannelId);
    const bool headCont = pendingTokens.front().isContinuous;
    const double avail0 = clampNonneg(std::min(pendingTokens.front().remDt, tickDt));
    const double restSpan = headCont ? std::min(pendingTokens.front().effSpan(), avail0) : 0.0;
    const uint32_t fskIdx = headCont ? pendingTokens.front().streamKeyIdx
                                     : internStreamKey(StreamKey{StreamKeyKind::OutFlow, candidateId, 0u, 0u});
    std::optional<uint32_t> rejectPKey;
    if (headCont && rejectRem.isPositive()) {
        rejectPKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::RestSpill, nodeIdx, 0u, 0u, fskIdx});
    }
    CoreVec<ExactScalar> rejectRefs(alloc);
    prepareRefs(rejectRefs, rejectInfCount, pendingTokens.front().refScale);
    reserveChannelSlots(reserveUnhandled(m0, rejectRem, rejectPKey), 1u);
    ZeroVisitPool rejectZeroRejPool(alloc);
    if (rejectInfCount > 0u) {
        pendingTokens.reserve(checkedAddSize(pendingTokens.size(), rejectInfCount));
        const auto& history = pendingTokens.front().zeroRejected;
        prepareVisits(rejectZeroRejPool, rejectInfCount, checkedAddSize(history.size(), 1u));
        for (auto& zr : rejectZeroRejPool) {
            appendVisit(zr, ZeroVisit::node(nodeIdx));
            appendVisits(zr, history);
        }
    }
    CoreVec<IntBufState> rejectSparePools(alloc);
    if (rejectFinCount > 0u) {
        intBufs.reserve(checkedAddSize(intBufs.size(), rejectFinCount));
        reserveBuffers(*this, rejectSparePools, rejectAllocs, m0);
    }

    if (outChannels.size() == outChannels.capacity()) {
        // Parallel finite edges have distinct stream keys. Grow once for
        // their ready arrivals instead of repeatedly copying the OUT table.
        size_t count = 1;
        if (pendingTokens.front().isContinuous) {
            for (const auto& b : intBufs) {
                if (b.targetNode == nodeIdx && b.q.isPositive() && b.availDt > 0.0)
                    count = checkedAddSize(count, 1u);
            }
        }
        growReserve(outChannels, checkedAddSize(outChannels.size(), count));
    }

    const uint32_t stateIdx = static_cast<uint32_t>(outChannels.size());

    OutChState provisional(alloc);
    const auto& head = pendingTokens.front();
    provisional.activeSpan = restSpan;
    if (head.amount.isPositive()) {
        provisional.arrivals.reserve(1u);
        provisional.arrivals.push_back({avail0, provisional.activeSpan, head.amount});
    }
    auto inc = tokenWeightedLoci(pendingTokens.front(), ScaledPos::fromDouble(1.0), alloc);
    AlignedLocusBuf openLoc = resolvePoolLocus(pendingTokens.front().locus, nullptr, ScaledPos::zero(), inc);

    provisional.openLocus = openLoc;
    provisional.locus = openLoc; // noexcept COW copy
    const uint32_t cid = allocateChannelId();
    OgmrChannelImpl* handle = channelArena.allocate(
        this, cid, ChannelRole::OutConcept, stateIdx, true);

    // Commit provisional open state & consume head token atomically (noexcept) BEFORE dispatchOpen!
    RuntimeToken t = std::move(pendingTokens.front());
    pendingTokens.erase(pendingTokens.begin());

    provisional.channelId        = cid;
    provisional.handle           = handle;
    provisional.nodeIdx          = nodeIdx;
    provisional.measureIdx       = m0;
    provisional.conceptId        = cn.conceptId;
    provisional.effB             = std::numeric_limits<double>::infinity();
    provisional.q                = std::move(t.amount);
    provisional.refScale         = std::move(t.refScale);
    provisional.hasStreamKey     = t.isContinuous;
    provisional.streamKeyIdx     = t.isContinuous ? t.streamKeyIdx : 0u;
    provisional.flowStreamKeyIdx = fskIdx;
    provisional.fedThisTick      = true;
    provisional.steppedThisTick  = false;
    provisional.closed           = false;
    provisional.woken            = false;
    provisional.availDt          = avail0;
    provisional.zeroHops         = t.zeroHops;
    provisional.fromDelay        = t.fromDelay;
    provisional.zeroRejected     = std::move(t.zeroRejected);
    outChannels.push_back(std::move(provisional)); // noexcept (reserved)

    OpenReplyLocal rep = dispatchOpen(handle, OGMR_CHANNEL_DIRECTION_OUT, m0,
                                      cn.conceptId, &cn.clampedParams, cn.topoB,
                                      outChannels[stateIdx].locus);
    outChannels[stateIdx].effB = rep.effB;
    if (rep.hasNewLocus) {
        outChannels[stateIdx].locus = std::move(rep.newLocus); // noexcept move
    }

    if (rep.shouldClose) {
        // Immediate rejection on open: close concept channel STRICTLY BEFORE REST/OUT(NONE) callbacks
        // (T1-M7), attach `nodeIdx` to REST `zeroRejected` (A2/T1-M6), and commit strictly noexcept!
        const AlignedLocusBuf loc1 = outChannels[stateIdx].locus;
        outChannels[stateIdx].q.clear();
        outChannels[stateIdx].flowFreeCarry.clear();
        outChannels[stateIdx].arrivals = CoreVec<IntArrival>(alloc);
        outChannels[stateIdx].hasStreamKey    = false;
        outChannels[stateIdx].streamKeyIdx    = 0u;
        outChannels[stateIdx].steppedThisTick = true;
        outChannels[stateIdx].closed          = true;
        outChannels[stateIdx].woken           = false;
        outChannels[stateIdx].availDt         = 0.0;
        outChannels[stateIdx].zeroRejected.clear();

        dispatchClose(handle, OGMR_CHANNEL_DIRECTION_OUT, m0, cn.conceptId,
                      OGMR_CLOSE_REASON_BY_WORLD, &cn.clampedParams, loc1);
        // Immediate open rejection cannot use FLOW exits; clear REST mask on infinite REST, or mark REST broken if only finite exits ran (T3-R31-H1 / T3-R32-H1).
        nodeBrokeZeroTime[nodeIdx] |= kBrokeZeroFlow;
        if (rejectInfCount > 0u) nodeBrokeZeroTime[nodeIdx] &= static_cast<uint8_t>(~kBrokeZeroRest);
        else if (rejectHasZero && rejectFinCount > 0u) nodeBrokeZeroTime[nodeIdx] |= kBrokeZeroRest;
        if (rejectUsedContingent) advanceContingentTurn(nodeIdx, rejectHasZero, rejectUsedZeroProbe);
        routeAllocated(m0, loc1, t.isContinuous, fskIdx, avail0, rejectAllocs, t.zeroHops + 1u,
                       outChannels[stateIdx].refScale, false, &rejectZeroRejPool, &rejectRefs, &rejectSparePools,
                       restSpan, nullptr, t.fromDelay);
        emitUnhandled(m0, headCont ? restSpan : avail0, std::move(rejectRem), loc1, rejectPKey);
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
    const ExactScalar chFlowFree = outChannels[idx].flowFreeCarry;
    assert(!chFlowFree.isNegative() && chFlowFree.cmp(Q) <= 0);
    const double chEffB         = outChannels[idx].effB;
    const bool hasStreamKey     = outChannels[idx].hasStreamKey;
    const uint32_t skIdx        = outChannels[idx].flowStreamKeyIdx;
    const bool fedThisTick      = outChannels[idx].fedThisTick;
    const ExactScalar chRefScale = outChannels[idx].refScale;
    const uint32_t chZeroHops   = outChannels[idx].zeroHops;
    const bool     chFromDelay  = outChannels[idx].fromDelay;
    const AlignedLocusBuf chOpenLoc = outChannels[idx].openLocus;
    const AlignedLocusBuf chLoc = outChannels[idx].locus;
    const auto& paramsVec       = graph->nodes[v].clampedParams;

    const double dt = clampNonneg(dTau);
    const bool effBIsInf = std::isinf(chEffB) && chEffB > 0.0;
    const double effBStep = isWakeAtZero ? 0.0 : chEffB;

    const auto& flowEdgeIds  = graph->exitEdgesOf(v, OGMR_EXIT_KIND_FLOW);
    const auto& matchEdgeIds = graph->exitEdgesOf(v, OGMR_EXIT_KIND_MATCH);
    const auto& restEdgeIds  = graph->exitEdgesOf(v, OGMR_EXIT_KIND_REST);
    const bool hasPosFlowSelfCycle = std::any_of(flowEdgeIds.begin(), flowEdgeIds.end(), [&](uint32_t ei) {
        const auto& ce = graph->edges[ei];
        return ce.weight.isPositive() && coreReach(*graph, ce.toNode, v);
    });

    CoreVec<PipePiece> pieces(alloc);
    const auto& history = outChannels[idx].arrivals;
    if (hasStreamKey && Q.isPositive() && effBStep > 0.0 && dt > 0.0)
        pieces = pipeSupport(history, Q, dt, effBStep);

    ExactScalar dq(alloc);
    double dtActual = 0.0;
    bool earlyDeplete = false;
    bool hasCappedCloseRem = false;
    double earlyCloseRem = 0.0;
    if (!pieces.empty()) {
        // Service volume can differ from bandwidth times active duration.
        const auto limit = sliceQtyExact(Q, dt, effBStep);
        if (effBIsInf) {
            // Infinite-bandwidth settlement always serves the full queue Q (matching
            // Step.lean `serviceDuration ... .infinite` / `sliceQty Q dt .infinite = Q`),
            // even when a carried zero-time arrival is absent from positive-duration pieces.
            // Rescale piece amounts uniformly to Q so downstream fraction/cap/carry splits stay exact.
            dq = limit;
            auto pieceTotal = Rat::zero(alloc);
            for (const auto& piece : pieces) {
                pieceTotal = Rat::add(pieceTotal, piece.amount);
                pieceTotal.reduce();
            }
            const auto qRat = dq.toExactPosRat(alloc);
            if (!pieceTotal.isZero() && Rat::cmp(pieceTotal, qRat) != 0) {
                auto scale = Rat::div(qRat, pieceTotal);
                scale.reduce();
                for (auto& piece : pieces) {
                    piece.amount = Rat::mul(piece.amount, scale);
                    piece.amount.reduce();
                }
            }
        } else {
            const auto volume = boundOutSupport(pieces, limit);
            dq = Rat::cmp(volume, limit.toExactPosRat(alloc)) >= 0 ? limit : ExactScalar::fromPipePrefix(volume);
            if (dq.cmp(limit) > 0) dq = limit;
        }
    } else if (!isWakeAtZero) {
        const double span = outChannels[idx].activeSpan;
        const double spanCap = hasStreamKey && span > 0.0 ? std::min(span, dt) : dt;
        dtActual = effBIsInf ? spanCap : dt;
        if (!effBIsInf && chEffB > 0.0 && dt > 0.0) {
            const auto capacity = exactDoubleProduct(chEffB, dt);
            if (hasStreamKey && fedThisTick && span > 0.0 && span < dt &&
                Q.cmp(exactDoubleProduct(chEffB, spanCap)) <= 0) {
                dtActual = spanCap;
            } else if ((!hasStreamKey || !fedThisTick || span < dt) && Q.cmp(capacity) < 0) {
                const auto duration = Rat::div(Q.toExactPosRat(alloc), Rat::fromPositiveDouble(alloc, chEffB));
                dtActual = positiveDuration(duration, dt);
                earlyCloseRem = pipeDifference(Rat::fromPositiveDouble(alloc, dt), duration).toDouble();
                earlyDeplete = true;
            }
        }
        dq = earlyDeplete ? Q : sliceQtyExact(Q, dtActual, effBStep);
    }

    const double kMaxD = std::numeric_limits<double>::max();
    EdgeShares flowAllocs(alloc);
    ExactScalar budgetExact(alloc);
    // Serve unoffered carry first. Only fresh volume owes FLOW.
    const ExactScalar flowFree = dq.cmp(chFlowFree) <= 0 ? dq : chFlowFree;
    ExactScalar freshDq = dq;
    freshDq.sub(flowFree);
    const bool onCycle = graph->reaches(v, v);
    const int64_t cycleExp = onCycle ? cycleGridExponent(*graph, v) : INT64_MIN;
    const ExactScalar cycleAtom = onCycle ? ExactScalar::fromPow2(cycleExp, alloc) : ExactScalar(alloc);
    const uint32_t turn = onCycle ? nodeContingentTurn[v] : 0u;
    bool restReturnsAll = false;
    bool hasReturningRestOrMatch = false;
    bool matchCanDrain = false;
    size_t bestMatchDrain = SIZE_MAX;
    size_t bestRestDrain = SIZE_MAX;
    bool restChoiceContingent = false;
    bool matchChoiceContingent = false;
    bool flowChoiceContingent = false;
    bool restUsedZeroProbe = false;
    bool flowUsedZeroProbe = false;
    const bool outHasZero = !outChannels[idx].zeroRejected.empty();
    const bool outPreferZero = preferZeroRevisit(outHasZero);
    const bool outZeroTimeCapable = effBIsInf || !(chEffB > 0.0) || !(dtActual > 0.0);
    std::array<uint32_t, 2> restEffectiveKey{0u, 0u};
    std::array<uint32_t, 2> matchEffectiveKey{0u, 0u};
    std::array<uint32_t, 2> budgetEffectiveKey{0u, 0u};
    CoreVec<ExactPosRat> outInstAcc(alloc);
    CoreVec<ExactPosRat> outLifAcc(alloc);
    std::optional<ExactPosRat> cycleAtomRat;
    ExactScalar restSum, matchSum;
    bool matchReturns = false;
    bool matchCanLoop = false;
    auto evaluateMatchAndRest = [&](const CoreVec<ExactPosRat>& lifAcc) {
        bestMatchDrain = SIZE_MAX;
        bestRestDrain = SIZE_MAX;
        restEffectiveKey = {0u, 0u};
        matchEffectiveKey = {0u, 0u};
        budgetEffectiveKey = {0u, 0u};
        restChoiceContingent = false;
        matchChoiceContingent = false;
        restUsedZeroProbe = false;
        matchCanDrain = false;
        const uint32_t groupTurn = turn / 3u;
        const uint32_t groupSlot = (turn < 3u)
            ? (turn % 3u)
            : static_cast<uint32_t>(mixContingentTurn(globalContingentTurn ^ 0x517cc1b727220a95ull) % 3u);
        DrainChoice matchChoice;
        if (matchSum.cmp(1.0) >= 0) {
            matchChoice = findBestDrainingEdge(*graph, v, matchEdgeIds, alloc, groupTurn,
                                               &lifAcc, &*cycleAtomRat, false, globalContingentTurn);
            bestMatchDrain = matchChoice.index;
            matchEffectiveKey = matchChoice.key;
            matchChoiceContingent = matchChoice.key[0] >= 4u;
        }
        if (restSum.cmp(1.0) >= 0) {
            const ZeroRevisitCtx restZr{
                &outChannels[idx].zeroRejected, &nodeBrokeZeroTime, outZeroTimeCapable,
                outPreferZero && outZeroTimeCapable, &restUsedZeroProbe
            };
            const auto restChoice = findBestDrainingEdge(*graph, v, restEdgeIds, alloc, groupTurn,
                                                         &lifAcc, &*cycleAtomRat, false, globalContingentTurn,
                                                         outZeroTimeCapable ? &restZr : nullptr);
            bestRestDrain = restChoice.index;
            restEffectiveKey = restChoice.key;
            restChoiceContingent = restChoice.key[0] >= 4u;
        }
        // If MATCH can return 100% of pool to v's SCC, REST drainage is callback-contingent (Tier 4).
        if (matchCanLoop && restEffectiveKey[0] < 4u) {
            restEffectiveKey = {4u, 0u};
            restChoiceContingent = true;
        }
        // Sending freshDq to budget offers both MATCH and REST; if REST cannot drain but
        // MATCH can (callback-contingently), budget is still Tier 4 rather than non-draining.
        budgetEffectiveKey = restEffectiveKey;
        if (budgetEffectiveKey[0] > 4u && matchEffectiveKey[0] <= 4u) {
            budgetEffectiveKey = {4u, 0u};
        }
        // Compare drainer tiers across exit groups. Within Tier 4 (callback-contingent),
        // hop distance is uninformative because any callback can loop; rotate strictly by turn.
        const auto tierWins = [&](const std::array<uint32_t, 2>& cand,
                                  const std::array<uint32_t, 2>& base, uint32_t slot) noexcept {
            if (cand[0] >= 4u && base[0] == 4u) return cand[0] == 4u && groupSlot == slot;
            return cand < base;
        };
        if (restReturnsAll) {
            matchCanDrain = tierWins(matchEffectiveKey, restEffectiveKey, 1u);
        }
    };
    if (onCycle) {
        outInstAcc = effectiveAccumulators(*graph, &nodeAcc, &pendingTokens, dt, 0u, alloc);
        outLifAcc = projectedLifAccumulators(*graph, &nodeAcc, outInstAcc, &pendingTokens, 0u,
                                             &intBufs, &outChannels, v, alloc);
        cycleAtomRat.emplace(cycleAtom.toExactPosRat(alloc));
        for (uint32_t ei : restEdgeIds) {
            const auto& ce = graph->edges[ei];
            if (!ce.weight.isPositive()) continue;
            if (restSum.cmp(1.0) < 0) restSum.addNoAlloc(ce.weight);
            if (graph->reaches(ce.toNode, v)) hasReturningRestOrMatch = true;
        }
        restReturnsAll = hasReturningRestOrMatch && restSum.cmp(1.0) >= 0;
        for (uint32_t ei : matchEdgeIds) {
            const auto& ce = graph->edges[ei];
            if (!ce.weight.isPositive()) continue;
            if (matchSum.cmp(1.0) < 0) matchSum.addNoAlloc(ce.weight);
            if (graph->reaches(ce.toNode, v)) {
                matchReturns = true;
                hasReturningRestOrMatch = true;
            }
        }
        matchCanLoop = matchReturns && matchSum.cmp(1.0) >= 0;
        if (freshDq.cmp(cycleAtom) <= 0) {
            evaluateMatchAndRest(outLifAcc);
        }
    }
    auto allocateFlow = [&] {
        flowChoiceContingent = false;
        flowUsedZeroProbe = false;
        const uint32_t groupTurn = turn / 3u;
        const uint32_t groupSlot = (turn < 3u)
            ? (turn % 3u)
            : static_cast<uint32_t>(mixContingentTurn(globalContingentTurn ^ 0x517cc1b727220a95ull) % 3u);
        const bool flowCycleFloor = onCycle && freshDq.cmp(cycleAtom) <= 0;
        const ZeroRevisitCtx flowZr{
            &outChannels[idx].zeroRejected, &nodeBrokeZeroTime, outZeroTimeCapable,
            outPreferZero && outZeroTimeCapable, &flowUsedZeroProbe
        };
        allocateEdgesExact(*graph, v, flowEdgeIds, freshDq, flowAllocs, budgetExact,
                           flowCycleFloor, &nodeAcc, &pendingTokens, dt, 0u, nullptr,
                           groupTurn, &flowChoiceContingent, &intBufs, &outChannels,
                           nullptr, globalContingentTurn, outZeroTimeCapable ? &flowZr : nullptr);
        if (flowCycleFloor && freshDq.isPositive() && hasReturningRestOrMatch &&
            budgetExact.cmp(freshDq) == 0 && !flowEdgeIds.empty()) {
            const auto freshRat = freshDq.toExactPosRat(alloc);
            bool candFlowProbe = false;
            const ZeroRevisitCtx candFlowZr{
                &outChannels[idx].zeroRejected, &nodeBrokeZeroTime, outZeroTimeCapable,
                outPreferZero && outZeroTimeCapable, &candFlowProbe
            };
            const auto flowChoice = findBestDrainingEdge(*graph, v, flowEdgeIds, alloc, groupTurn,
                                                         &outLifAcc, &freshRat, false, globalContingentTurn,
                                                         outZeroTimeCapable ? &candFlowZr : nullptr);
            const bool wins = (flowChoice.key[0] >= 4u && budgetEffectiveKey[0] == 4u)
                ? (flowChoice.key[0] == 4u && (candFlowProbe || groupSlot == 0u))
                : (flowChoice.key < budgetEffectiveKey);
            if (flowChoice.found(flowEdgeIds.size()) && wins) {
                flowAllocs[flowChoice.index].second.assignNoAlloc(freshDq);
                budgetExact.clear();
                flowChoiceContingent = (flowChoice.key[0] == 4u);
                flowUsedZeroProbe = candFlowProbe;
            }
        }
        budgetExact.add(flowFree);
    };
    allocateFlow();
    const bool wasBudgetCapped = !isWakeAtZero && budgetExact.cmp(kMaxD) > 0;
    if (wasBudgetCapped) {
        // W_flow < 1, so this branch partitions every dyadic debit exactly.
        ExactScalar wFlow(alloc);
        for (uint32_t ei : flowEdgeIds) {
            const auto& w = graph->edges[ei].weight;
            if (w.isPositive()) wFlow.add(w);
        }
        ExactScalar comp(alloc, 1.0);
        comp.sub(wFlow);
        assert(comp.isPositive());
        const auto complement = comp.toExactPosRat(alloc);
        if (flowFree.isZero() && comp.fits53Bits()) {
            // comp = M * 2^e with M odd. The largest multiple of M in
            // the top binary64 binade makes the entire residual publishable.
            const uint64_t m = complement.num.limbAt(0) |
                               (static_cast<uint64_t>(complement.num.limbAt(1)) << 32);
            constexpr uint64_t maxSig = (uint64_t{1} << 53) - 1;
            const auto qMax = maxSig / m;
            auto cap = Rat::fromPositiveDouble(alloc, static_cast<double>(qMax));
            cap.exp2 += 971 - complement.exp2;
            auto candidate = ExactScalar::fromPipePrefix(cap);
            if (candidate.cmp(freshDq) < 0) freshDq = std::move(candidate);
        } else {
            const auto carried = flowFree.toExactPosRat(alloc);
            const auto room = [&](double limit) {
                if (flowFree.cmp(limit) >= 0) return Rat::zero(alloc);
                const auto full = Rat::fromPositiveDouble(alloc, limit);
                return flowFree.isZero() ? full : Rat::subGt(full, carried);
            };
            const auto capRoom = room(kMaxD);
            auto capped = ExactScalar::fromPipePrefix(Rat::div(capRoom, complement));
            if (capped.cmp(freshDq) < 0) freshDq = std::move(capped);
            allocateFlow();
            const double offer = budgetExact.toDoubleFloor();
            if (flowFree.cmp(offer) < 0 && budgetExact.cmp(offer) > 0) {
                // Round the inverse image of the offer up by at most one
                // relative bit. Repartition the final debit before publishing it.
                const auto target = Rat::div(room(offer), complement);
                auto candidate = ExactScalar::fromPipePrefix(target);
                if (Rat::cmp(candidate.toExactPosRat(alloc), target) < 0) {
                    const auto bit = ExactScalar::fromPow2(target.leadingExponent() - ExactScalar::kFracBits, alloc);
                    candidate.add(bit);
                    // The bit-length estimate in fromPipePrefix can be one
                    // above the true leading exponent. Refine that last bit.
                    if (Rat::cmp(candidate.toExactPosRat(alloc), target) < 0) candidate.add(bit);
                }
                if (candidate.cmp(freshDq) < 0) freshDq = std::move(candidate);
            }
        }
        allocateFlow();
        dq = freshDq;
        dq.add(flowFree);
        assert(budgetExact.cmp(kMaxD) <= 0);
        if (!pieces.empty()) {
            boundOutSupport(pieces, dq);
        } else if (!effBIsInf && chEffB > 0.0 && dt > 0.0) {
            const auto capacity = exactDoubleProduct(chEffB, dt);
            if (dq.cmp(capacity) < 0) {
                const auto duration = Rat::div(dq.toExactPosRat(alloc), Rat::fromPositiveDouble(alloc, chEffB));
                dtActual = positiveDuration(duration, dt);
                earlyCloseRem = pipeDifference(Rat::fromPositiveDouble(alloc, dt), duration).toDouble();
                hasCappedCloseRem = true;
            }
        }
        if (earlyDeplete && dq.cmp(Q) < 0) earlyDeplete = false;
    }
    if (onCycle) {
        bool anyFlowShare = false;
        for (const auto& [ei, sh] : flowAllocs) {
            if (sh.isPositive()) { anyFlowShare = true; break; }
        }
        if (anyFlowShare) {
            CoreVec<ExactPosRat> flowParts(alloc);
            flowParts.reserve(flowAllocs.size());
            for (const auto& [ei, sh] : flowAllocs)
                flowParts.push_back(sh.isPositive() ? sh.toExactPosRat(alloc) : ExactPosRat::zero(alloc));
            addEdgePartDeliveries(*graph, v, flowEdgeIds, flowParts, outInstAcc, outLifAcc, alloc);
        }
        evaluateMatchAndRest(outLifAcc);
    }
    const double budgetD = budgetExact.toDoubleFloor();

    // MATCH and REST span all service. FLOW only spans volume that has
    // not already paid its FLOW share on an earlier tick.
    CoreVec<OutWindow> windows(alloc), flowWindows(alloc);
    PieceShares flowPrefixes(alloc);
    if (!pieces.empty()) {
        auto active = Rat::zero(alloc);
        auto total = Rat::zero(alloc);
        for (const auto& piece : pieces) {
            active = Rat::add(active, piece.spanDt);
            active.reduce();
            total = Rat::add(total, piece.amount);
            total.reduce();
        }
        dtActual = positiveDuration(active, dt);
        earlyCloseRem = pipeDifference(pieces.back().remDt, pieces.back().spanDt).toDouble();
        windows.reserve(pieces.size());
        auto volume = Rat::zero(alloc);
        for (size_t j = 0; j < pieces.size(); ++j) {
            const auto& p = pieces[j];
            const double rem = positiveDuration(p.remDt, dt);
            std::optional<Rat> fraction;
            if (j + 1 < pieces.size()) {
                volume = Rat::add(volume, p.amount);
                volume.reduce();
                fraction = Rat::div(volume, total);
                fraction->reduce();
            }
            windows.push_back({rem, positiveDuration(p.spanDt, rem), std::move(fraction)});
        }

        auto carryRem = flowFree.toExactPosRat(alloc);
        const auto freshTotal = pipeDifference(total, carryRem);
        auto cumFresh = Rat::zero(alloc);
        flowWindows.reserve(pieces.size());
        flowPrefixes.reserve(pieces.size() - 1);
        for (const auto& p : pieces) {
            if (Rat::cmp(carryRem, p.amount) >= 0) {
                carryRem = pipeDifference(carryRem, p.amount);
                continue;
            }
            auto freshRem = p.remDt;
            auto freshSpan = p.spanDt;
            auto freshAmt = p.amount;
            if (!carryRem.isZero()) {
                const auto carrySpan = Rat::mul(p.spanDt, Rat::div(carryRem, p.amount));
                freshRem = pipeDifference(p.remDt, carrySpan);
                freshSpan = pipeDifference(p.spanDt, carrySpan);
                freshAmt = pipeDifference(p.amount, carryRem);
                carryRem = Rat::zero(alloc);
            }
            const double rem = positiveDuration(freshRem, dt);
            flowWindows.push_back({rem, positiveDuration(freshSpan, rem), std::nullopt});
            if (&p != &pieces.back()) {
                cumFresh = Rat::add(cumFresh, freshAmt);
                cumFresh.reduce();
                auto fraction = Rat::div(cumFresh, freshTotal);
                fraction.reduce();
                prepareFlowPrefix(flowPrefixes, flowAllocs, fraction);
            }
        }
    } else if (!isWakeAtZero && !effBIsInf && chEffB > 0.0 && dt > 0.0 &&
               flowFree.isPositive() && freshDq.isPositive()) {
        // An impulse has no arrival pieces. Fresh FLOW starts after servicing carry.
        const auto bw = Rat::fromPositiveDouble(alloc, chEffB);
        const auto carryDt = Rat::div(flowFree.toExactPosRat(alloc), bw);
        const auto freshDur = Rat::div(freshDq.toExactPosRat(alloc), bw);
        const double rem = positiveDuration(pipeDifference(Rat::fromPositiveDouble(alloc, dt), carryDt), dt);
        flowWindows.push_back({rem, positiveDuration(freshDur, rem), std::nullopt});
    }
    const size_t pieceCount = std::max<size_t>(1u, windows.size());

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

    flowInf = checkedMulSize(flowInf, pieceCount);
    restInf = checkedMulSize(restInf, pieceCount);
    const size_t matchInfTokens = checkedMulSize(matchInf, pieceCount);

    const uint32_t restPKeyIdx = internUnhandledKey(
        UnhandledKey{UnhandledKeyKind::RestSpill, v, 0u, 0u, skIdx});

    CoreVec<StepMatchPrealloc::StagedSlot> stagedMatches(alloc);
    EdgeShares restAllocs(alloc);
    ExactScalar restRem(alloc), muRest(alloc), pool(alloc);
    ExactScalar q_after = Q;
    q_after.sub(dq);
    // A callback may consume any binary64 quantity up to budgetD. The
    // pool and carry must cover the finest bit of every possible debit.
    // A positive MATCH factor is >= 2^-1074 / 2^1056 (UINT32_MAX gains).
    // Round the worst-case exponent gaps plus 53 significand bits up to
    // whole words. Normalized edge weights have the same bound as gains.
    // Each stage also covers the full 34-word low extension of a dyadic weight.
    const int64_t poolBase = std::min({Q.baseWord(), dq.baseWord(), budgetExact.baseWord(),
                                       chFlowFree.baseWord()});
    const bool splitAgain = !matchEdgeIds.empty() || !restEdgeIds.empty();
    constexpr int64_t gainWords = (1074 + 1056 + 53 + 31) / 32;
    constexpr int64_t edgeWords = (1074 + 1056 + 53 + 31) / 32;
    // A dyadic fraction can lower the least bit by -exp2. For a repeating
    // fraction also cover its denominator and all bits of the relative grid.
    uint64_t numBits = 0, denBits = 0, extraBits = 0;
    for (const auto& window : windows) {
        if (!window.fraction) continue;
        const auto& f = *window.fraction;
        numBits = std::max(numBits, f.num.bitLength());
        denBits = std::max(denBits, f.den.bitLength());
        const auto low = f.exp2 < 0 ? expDistance(0, f.exp2) : 0;
        const auto shift = f.den.bitLength() == 1 ? 0 : f.den.bitLength() + ExactScalar::kFracBits + 1u;
        if (low > INT64_MAX - shift) throw std::bad_alloc();
        extraBits = std::max(extraBits, low + shift);
    }
    const auto pieceWords = static_cast<int64_t>((extraBits + 31) / 32);
    const int64_t gainBase = poolBase - gainWords;
    const int64_t matchEdgeBase = gainBase - (splitAgain ? edgeWords : 0);
    const int64_t shareBase = matchEdgeBase - pieceWords;
    const int64_t shareEnd = Q.endWord() + 1;
    const auto words = expDistance(shareEnd, shareBase);
    ExactScalar poolEdgeTmp(alloc), spillPoolTmp(alloc), colRemTmp(alloc);
    const uint64_t poolEdgeSrcWords = expDistance(shareEnd + 1, poolBase - edgeWords);
    const uint64_t matchNormRangeWords = expDistance(shareEnd, matchEdgeBase);
    poolEdgeTmp.reserveWords(poolEdgeSrcWords);
    spillPoolTmp.reserveWords(poolEdgeSrcWords);
    colRemTmp.reserveWords(expDistance(shareEnd + 1, matchEdgeBase));
    const ExactScalar matchUnitTmp = ExactScalar::fromUnitWord(matchEdgeBase, alloc);
    CoreVec<size_t> matchInexactIdx(alloc);
    ExactScalar::PipePrefixScratch prefixScratch(alloc);
    if (splitAgain && pieceCount > 1) prefixScratch.reserve(words, numBits, denBits);
    PieceShares restPrefixes(alloc);
    prepareShares(restAllocs, restEdgeIds, words);
    preparePrefixes(restPrefixes, pieceCount, restEdgeIds, words);
    restRem.reserveWords(words);
    muRest.reserveWords(words);
    pool.reserveRange(poolBase, shareEnd);
    q_after.reserveRange(poolBase, shareEnd);
    outChannels[idx].flowFreeCarry.reserveRange(poolBase, shareEnd);
    const bool isFiniteDelay = !std::isinf(effBStep) && effBStep > 0.0 && dtActual > 0.0;
    const ExactScalar& outRef = isFiniteDelay ? dq : (chRefScale.cmp(Q) >= 0 ? chRefScale : Q);
    CoreVec<ExactScalar> refCopies(alloc);
    const auto staticTokens = checkedAddSize(flowInf, restInf);
    prepareRefs(refCopies, staticTokens, outRef);
    auto reserveSpill = [&](ExactScalar& dest) {
        dest.reserveRange(shareBase, dest.isZero() ? shareEnd : std::max(dest.endWord() + 1, shareEnd));
    };
    reserveSpill(ledger[m0].unhandled);
    if (auto* u = findOpenUnhandled(m0, restPKeyIdx)) reserveSpill(u->pendingAmt);
    ledger[m0].absorbed.reserveSum(budgetExact);
    CoreVec<RuntimeToken> allMatchToks{CoreAllocator<RuntimeToken>{alloc}};
    CoreVec<RuntimeToken> slotToks{CoreAllocator<RuntimeToken>{alloc}};

    slotToks.reserve(matchInfTokens);
    const size_t basePending = checkedAddSize(pendingTokens.size(), staticTokens);
    const size_t baseIntBufs = checkedAddSize(intBufs.size(), checkedAddSize(flowFin, restFin));
    // A fully allocated exit has no deficit, including after normalization.
    const auto canSpill = [&](const CoreVec<uint32_t>& edges) {
        ExactScalar sum;
        for (auto ei : edges) {
            const auto& w = graph->edges[ei].weight;
            if (w.isPositive()) sum.addNoAlloc(w);
            if (sum.cmp(1.0) >= 0) return false;
        }
        return true;
    };
    const bool didStep = isWakeAtZero || dq.isPositive();
    const bool canHavePool = didStep && (budgetExact.isPositive() || q_after.isPositive());
    const bool alwaysContinuous = hasStreamKey && q_after.isZero();
    const size_t baseSpills = canHavePool && canSpill(restEdgeIds) &&
        !(alwaysContinuous && findOpenUnhandled(m0, restPKeyIdx));
    pendingTokens.reserve(basePending);
    intBufs.reserve(baseIntBufs);
    CoreVec<IntBufState> flowRestSparePools(alloc);
    flowRestSparePools.reserve(checkedAddSize(flowFin, restFin));
    if (flowPrefixes.empty()) {
        reserveBuffers(*this, flowRestSparePools, flowAllocs, m0);
    } else {
        int64_t flowBase = dq.baseWord();
        for (const auto& s : flowAllocs) flowBase = std::min(flowBase, s.second.baseWord());
        for (const auto& row : flowPrefixes)
            for (const auto& s : row) flowBase = std::min(flowBase, s.second.baseWord());
        for (auto& s : flowAllocs) s.second.reserveRange(flowBase, shareEnd);
        for (auto& row : flowPrefixes)
            for (auto& s : row) s.second.reserveRange(flowBase, shareEnd);
        reserveBuffers(*this, flowRestSparePools, flowAllocs, m0, &Q, flowBase, pieceCount);
        differencePrefixes(flowPrefixes, flowAllocs);
    }
    reserveBuffers(*this, flowRestSparePools, restAllocs, m0, &Q, shareBase, pieceCount);
    CoreVec<size_t> matchExistingBufIdx(alloc);
    if (matchFin) {
        matchExistingBufIdx.reserve(matchFin);
        for (size_t k = 0; k < intBufs.size(); ++k) {
            auto& ib = intBufs[k];
            if (ib.measureIdx == m0 && !std::isinf(ib.bandwidth) && vecContainsU32(matchEdgeIds, ib.edgeId)) {
                reserveSpill(ib.q);
                matchExistingBufIdx.push_back(k);
            }
        }
    }
    CoreVec<IntBufState> matchSparePools(alloc);
    const ZeroVisits chZeroRejSnap = outChannels[idx].zeroRejected;
    ZeroVisitPool flowZeroRejPool(alloc), restZeroRejPool(alloc);
    const auto rejectionSize = checkedAddSize(chZeroRejSnap.size(), 3u);
    prepareVisits(flowZeroRejPool, flowInf, rejectionSize);
    prepareVisits(restZeroRejPool, restInf, rejectionSize);
    reserveChannelSlots(baseSpills);

    StepMatchPrealloc matchPre{};
    matchPre.run             = this;
    matchPre.nodeIdx         = v;
    matchPre.channelId       = cid;
    matchPre.skIdx           = skIdx;
    matchPre.matchEdgeIds = &matchEdgeIds;
    matchPre.matchExistingBufIdx = &matchExistingBufIdx;
    matchPre.measureIdx = m0;
    matchPre.shareBase = shareBase;
    matchPre.shareEnd = shareEnd;
    matchPre.matchNormRangeWords = matchNormRangeWords;
    matchPre.matchNormSrcWords = poolEdgeSrcWords;
    matchPre.outRef = &outRef;
    matchPre.pieceCount      = pieceCount;
    matchPre.chZeroRejSize   = chZeroRejSnap.size();
    matchPre.matchInfTokens  = matchInfTokens;
    matchPre.matchFinEdges   = matchFin;
    matchPre.basePending     = basePending;
    matchPre.baseIntBufs     = baseIntBufs;
    matchPre.baseSpills      = baseSpills;
    matchPre.alwaysContinuous = alwaysContinuous;
    matchPre.newMatchSpills  = 0;
    matchPre.matchCanSpill   = canHavePool && canSpill(matchEdgeIds);
    std::optional<ExactPosRat> matchGainTotal;
    ExactScalar::PipePrefixScratch matchNormScratch(alloc);
    matchPre.stagedMatches   = &stagedMatches;
    matchPre.allMatchToks    = &allMatchToks;
    matchPre.matchSparePools = &matchSparePools;
    matchPre.matchGainTotal  = &matchGainTotal;
    matchPre.matchNormScratch = &matchNormScratch;
    matchPre.matchInexactIdx = &matchInexactIdx;

    StepReplyLocal stepRep(alloc);
    ExactScalar consumedExact;

    if (didStep) {
        stepRep = dispatchStep(handle, OGMR_CHANNEL_DIRECTION_OUT, m0, cId,
                               &paramsVec, dtActual, budgetD, chLoc, &matchPre);
    }
    // All storage for the callback's decisions is now owned by the run or staged here.
    const auto commit = [&]() noexcept {
        if (didStep) {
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
        }

        const AlignedLocusBuf finalLoc = stepRep.hasNewLocus ? stepRep.newLocus : chLoc;
        const bool isWorldClose = didStep && stepRep.shouldClose;

        const bool hasUpstreamDeferred = !pendingTokens.empty() || hasReadyLifNode();
        const bool isDepletedClose =
            (!isWakeAtZero) && q_after.isZero() &&
            (forceCloseIfEmpty || !hasStreamKey || (!fedThisTick && dt > 0.0 && !hasUpstreamDeferred));
        const bool closing = isWorldClose || isDepletedClose;

        // Unified 3-exit boundary operator (`channelStep`) in ExactScalar.
        // When the channel is already staying open (!closing) and the adapter consumed
        // 100% of the downward-safe binary64 ABI budget without MATCH contacts, retain
        // any unoffered sub-ULP excess (budgetExact - budgetD) in ch.q instead of
        // misclassifying it as world-rejected REST / OUT(NONE).
        pool.assignNoAlloc(budgetExact);
        pool.subNoAlloc(consumedExact);
        const bool subUlpCarryover =
            didStep && !isWakeAtZero && !closing &&
            stepRep.matches.empty() &&
            budgetD > 0.0 && consumedExact.cmp(budgetD) == 0 &&
            budgetExact.cmp(budgetD) > 0 &&
            (q_after.isPositive() || (!hasPosFlowSelfCycle && upstreamLiveFor(v)));
        auto& carry = outChannels[idx].flowFreeCarry;
        carry.subNoAlloc(flowFree);
        carry.clampNonneg();
        if (subUlpCarryover) {
            q_after.addNoAlloc(pool);
            carry.addNoAlloc(pool);
            pool.clear();
        }
        if (closing) pool.addNoAlloc(q_after);
        const int64_t matchPoolFloor = (onCycle && pool.cmp(cycleAtom) <= 0) ? cycleExp : INT64_MIN;
        // Floor normalized MATCH shares at `gainBase = poolBase - gainWords` so subsequent
        // edge multiplications and support-prefix splits never exceed `[shareBase, shareEnd]` (T3-R39-H1).
        const ExactMatchNormCtx matchNorm{&stagedMatches, &matchGainTotal, &matchNormScratch, gainBase};
        const auto gainSum = distributeShares(pool, stagedMatches.size(),
            [&](size_t i) { return stepRep.matches[i].gain; },
            [&](size_t i) -> ExactScalar& { return stagedMatches[i].quantity; }, muRest,
            nullptr, nullptr, 0, nullptr, nullptr, 0.0, 0, nullptr, matchPoolFloor,
            SIZE_MAX, 0u, nullptr, nullptr, nullptr, nullptr, 0u, nullptr, &matchNorm);
        if (matchPoolFloor > INT64_MIN && restReturnsAll && matchCanDrain &&
            !stagedMatches.empty() && pool.isPositive() && muRest.cmp(pool) == 0) {
            size_t bestSlot = stagedMatches.size();
            for (size_t i = 0; i < stagedMatches.size(); ++i) {
                const double g = stepRep.matches[i].gain;
                if (g > 0.0 && (bestSlot == stagedMatches.size() || g > stepRep.matches[bestSlot].gain)) {
                    bestSlot = i;
                }
            }
            if (bestSlot < stagedMatches.size()) {
                stagedMatches[bestSlot].quantity.assignNoAlloc(muRest);
                muRest.clear();
            }
        }
        if (gainSum.cmp(1.0) > 0) {
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED, handle, gainSum.toDouble(), 1.0);
        }

        const double dtStream = dtActual;
        double dtClose = 0.0;
        if (isWakeAtZero) {
            dtClose = clampNonneg(closeRemDt);
        } else if (effBIsInf) {
            dtClose = dt;
        } else if (earlyDeplete || hasCappedCloseRem || !windows.empty()) {
            dtClose = earlyCloseRem;
        } else {
            dtClose = clampNonneg(dt - dtActual);
        }
        const double exitRemDt = closing ? dtClose : dtStream;

        const uint32_t exitZeroHops = isFiniteDelay ? 0u : (chZeroHops + 1u);
        const bool exitFromDelay = isFiniteDelay || chFromDelay;
        // All zero-time exits inherit the same history. Only positive
        // MATCH quantities introduce locus-specific visits.
        bool hasPosMatch = false;
        for (const auto& sm : stagedMatches) {
            if (sm.quantity.isPositive()) {
                hasPosMatch = true;
                break;
            }
        }
        const bool zeroTime = !isFiniteDelay && consumedExact.isZero();
        const bool exitIsZeroProgress = zeroTime && !hasPosMatch;
        const bool trackMatches = zeroTime && hasPosMatch;
        auto tagExits = [&](ZeroVisitPool& exits) noexcept {
            for (auto& visits : exits) {
                if (exitIsZeroProgress) {
                    appendVisit(visits, ZeroVisit::node(v));
                } else {
                    appendVisit(visits, ZeroVisit::matchVisit(v, chOpenLoc));
                    appendVisit(visits, ZeroVisit::matchVisit(v, chLoc));
                    appendVisit(visits, ZeroVisit::matchVisit(v, finalLoc));
                }
                appendVisits(visits, chZeroRejSnap);
            }
        };
        if (zeroTime) {
            tagExits(flowZeroRejPool);
            tagExits(restZeroRejPool);
        }

        const bool flowCont = hasStreamKey || (!effBIsInf && chEffB > 0.0);
        const bool matchCont = (!closing) || (q_after.isZero() && hasStreamKey);
        const bool restCont = matchCont;

        bool rotatedContingent = flowChoiceContingent;
        ExactScalar matchEdgeWeightSum;
        bool matchEdgesUnitBounded = true;
        for (uint32_t ei : matchEdgeIds) {
            const auto& w = graph->edges[ei].weight;
            if (!w.isPositive()) continue;
            if (w.cmp(1.0) > 0) { matchEdgesUnitBounded = false; break; }
            matchEdgeWeightSum.addNoAlloc(w);
            if (matchEdgeWeightSum.cmp(1.0) > 0) { matchEdgesUnitBounded = false; break; }
        }

        bool anyCycleFloorSlot = (matchPoolFloor > INT64_MIN);
        if (onCycle && matchReturns && !anyCycleFloorSlot) {
            for (const auto& sm : stagedMatches) {
                if (sm.quantity.isPositive() && sm.quantity.cmp(cycleAtom) <= 0) {
                    anyCycleFloorSlot = true;
                    break;
                }
            }
        }

        if (matchEdgesUnitBounded && gainSum.cmp(1.0) > 0 && !anyCycleFloorSlot &&
            matchGainTotal && !matchGainTotal->isZero() && pool.isPositive() && !stagedMatches.empty()) {
            // Column-first exact MATCH distribution (T3-R39-M2 / T3-R40-M1):
            // Each edge column total `pool * w_j` and spill total `pool - sum_j(pool * w_j)` is
            // exact on `poolBase - 34 >= matchEdgeBase`. Distributing each column across slots via
            // floor + running-deficit-guided largest-remainder apportionment on `matchEdgeBase`:
            // 1. Conserves EVERY per-edge aggregate `sum_i A[i,j] == pool * w_j` and aggregate spill
            //    `sum_i R[i] == pool * (1 - W)` to the last bit (exact finite-edge depletion);
            // 2. Preserves EVERY individually exact entry (`exact == true`, zero perturbation);
            // 3. Minimizes cross-edge row drift so subset cancellations (`w_A + w_B`) also stay exact;
            // 4. Leaves full `pieceWords` headroom below `matchEdgeBase` inside `[shareBase, shareEnd]`
            //    with zero commit-time allocations (`noexcept commit()`).
            for (size_t slot = 0; slot < stagedMatches.size(); ++slot) {
                auto& sm = stagedMatches[slot];
                sm.hitLocus = stepRep.matches[slot].hitLocus; // noexcept COW copy
                if (trackMatches) tagExits(sm.zeroRejPool);
                sm.matchBias = 0.0;
                sm.rem.clear();
            }
            const auto& tot = *matchGainTotal;
            auto distributeMatchColumn = [&](const ExactScalar& colTotal, auto&& getSlotDest) noexcept {
                if (!colTotal.isPositive()) {
                    for (size_t slot = 0; slot < stagedMatches.size(); ++slot) {
                        getSlotDest(slot).clear();
                    }
                    return;
                }
                colRemTmp.assignNoAlloc(colTotal);
                matchInexactIdx.clear();
                size_t bestSlot = stagedMatches.size();
                for (size_t slot = 0; slot < stagedMatches.size(); ++slot) {
                    auto& dst = getSlotDest(slot);
                    dst.clear();
                    auto& sm = stagedMatches[slot];
                    sm.colExact = true;
                    sm.colRemFrac = 0.0;
                    if (!sm.gainRat || sm.gainRat->isZero()) continue;
                    const auto& gRat = *sm.gainRat;
                    sm.colExact = ExactScalar::mulDivFloorNoAlloc(
                        colTotal, gRat.num, tot.num, gRat.exp2 - tot.exp2,
                        matchEdgeBase, dst, matchNormScratch, &sm.colRemFrac);
                    colRemTmp.subNoAlloc(dst);
                    if (!sm.colExact) matchInexactIdx.push_back(slot);
                    if (bestSlot == stagedMatches.size() ||
                        dst.cmp(getSlotDest(bestSlot)) > 0 ||
                        (dst.cmp(getSlotDest(bestSlot)) == 0 &&
                         stepRep.matches[slot].gain > stepRep.matches[bestSlot].gain)) {
                        bestSlot = slot;
                    }
                }
                if (colRemTmp.isPositive() && !matchInexactIdx.empty()) {
                    std::sort(matchInexactIdx.begin(), matchInexactIdx.end(), [&](size_t a, size_t b) noexcept {
                        const double da = stagedMatches[a].colRemFrac - stagedMatches[a].matchBias;
                        const double db = stagedMatches[b].colRemFrac - stagedMatches[b].matchBias;
                        if (da != db) return da > db;
                        if (stagedMatches[a].colRemFrac != stagedMatches[b].colRemFrac)
                            return stagedMatches[a].colRemFrac > stagedMatches[b].colRemFrac;
                        if (stepRep.matches[a].gain != stepRep.matches[b].gain)
                            return stepRep.matches[a].gain > stepRep.matches[b].gain;
                        return a < b;
                    });
                    const size_t kUnits = static_cast<size_t>(colRemTmp.wordAtAbsolute(matchEdgeBase));
                    assert(kUnits <= matchInexactIdx.size());
                    const size_t nGive = std::min(kUnits, matchInexactIdx.size());
                    for (size_t k = 0; k < nGive; ++k) {
                        const size_t s = matchInexactIdx[k];
                        getSlotDest(s).addNoAlloc(matchUnitTmp);
                        colRemTmp.subNoAlloc(matchUnitTmp);
                        stagedMatches[s].matchBias += 1.0 - stagedMatches[s].colRemFrac;
                    }
                    for (size_t k = nGive; k < matchInexactIdx.size(); ++k) {
                        const size_t s = matchInexactIdx[k];
                        stagedMatches[s].matchBias -= stagedMatches[s].colRemFrac;
                    }
                    assert(colRemTmp.isZero());
                } else {
                    for (size_t s : matchInexactIdx) {
                        stagedMatches[s].matchBias -= stagedMatches[s].colRemFrac;
                    }
                }
                if (colRemTmp.isPositive() && bestSlot < stagedMatches.size()) {
                    getSlotDest(bestSlot).addNoAlloc(colRemTmp);
                    colRemTmp.clear();
                }
            };

            spillPoolTmp.assignNoAlloc(pool);
            for (size_t j = 0; j < matchEdgeIds.size(); ++j) {
                const auto& w = graph->edges[matchEdgeIds[j]].weight;
                if (!w.isPositive()) {
                    for (auto& sm : stagedMatches) sm.allocs[j].second.clear();
                    continue;
                }
                exactMul(pool, w, poolEdgeTmp);
                spillPoolTmp.subNoAlloc(poolEdgeTmp);
                distributeMatchColumn(poolEdgeTmp, [&](size_t slot) noexcept -> ExactScalar& {
                    return stagedMatches[slot].allocs[j].second;
                });
            }
            distributeMatchColumn(spillPoolTmp, [&](size_t slot) noexcept -> ExactScalar& {
                return stagedMatches[slot].rem;
            });
        } else {
            for (size_t slot = 0; slot < stagedMatches.size(); ++slot) {
                auto& sm = stagedMatches[slot];
                sm.hitLocus = stepRep.matches[slot].hitLocus; // noexcept COW copy
                if (trackMatches) tagExits(sm.zeroRejPool);
                const int64_t smFloor = (onCycle && matchReturns && sm.quantity.cmp(cycleAtom) <= 0) ? cycleExp : INT64_MIN;
                if (smFloor > INT64_MIN && sm.quantity.isPositive() && matchChoiceContingent) rotatedContingent = true;
                distributePreparedEdges(*graph, v, matchEdgeIds, sm.quantity, sm.allocs, sm.rem,
                                        smFloor, smFloor > INT64_MIN ? bestMatchDrain : SIZE_MAX);
            }
        }

        const int64_t restFloor = (onCycle && muRest.cmp(cycleAtom) <= 0) ? cycleExp : INT64_MIN;
        const bool usedRestRot = restFloor > INT64_MIN && muRest.isPositive() && restChoiceContingent;
        if (usedRestRot) rotatedContingent = true;
        distributePreparedEdges(*graph, v, restEdgeIds, muRest, restAllocs, restRem,
                                restFloor, restFloor > INT64_MIN ? bestRestDrain : SIZE_MAX);
        if (outHasZero || zeroTime) {
            bool emittedInfFlow = false;
            bool emittedInfRest = false;
            if (zeroTime) {
                for (const auto& [ei, sh] : flowAllocs) {
                    if (sh.isPositive() && std::isinf(graph->edges[ei].bandwidth)) { emittedInfFlow = true; break; }
                }
                for (const auto& [ei, sh] : restAllocs) {
                    if (sh.isPositive() && std::isinf(graph->edges[ei].bandwidth)) { emittedInfRest = true; break; }
                }
            }
            if (emittedInfFlow) nodeBrokeZeroTime[v] &= static_cast<uint8_t>(~kBrokeZeroFlow);
            else if (outHasZero && consumedExact.isZero()) nodeBrokeZeroTime[v] |= kBrokeZeroFlow;
            if (emittedInfRest) nodeBrokeZeroTime[v] &= static_cast<uint8_t>(~kBrokeZeroRest);
            else if (outHasZero && consumedExact.isZero()) nodeBrokeZeroTime[v] |= kBrokeZeroRest;
        }
        if (!zeroTime) finishZeroEpochChain();
        if (rotatedContingent) {
            const bool usedProbe = zeroTime &&
                ((flowChoiceContingent && flowUsedZeroProbe) || (usedRestRot && restUsedZeroProbe));
            advanceContingentTurn(v, outHasZero, usedProbe);
        }
        const std::optional<uint32_t> restPKey =
            (restRem.isPositive() && restCont) ? std::optional<uint32_t>(restPKeyIdx) : std::nullopt;

        if (closing) q_after.clear();
        outChannels[idx].q = std::move(q_after);
        outChannels[idx].locus = finalLoc;
        outChannels[idx].closed = closing;
        outChannels[idx].steppedThisTick =
            outChannels[idx].steppedThisTick || (!isWakeAtZero && (!effBIsInf || outChannels[idx].q.isPositive()));
        outChannels[idx].woken = false;
        if (closing || outChannels[idx].q.isZero()) {
            carry.clear();
            outChannels[idx].arrivals = CoreVec<IntArrival>(alloc);
            outChannels[idx].zeroRejected.clear();
            outChannels[idx].fromDelay = false;
        } else if (!isWakeAtZero) {
            outChannels[idx].arrivals.clear();
            outChannels[idx].fromDelay = true;
        }

        const OgmrCloseReason closeReason = isWorldClose
                                                ? OGMR_CLOSE_REASON_BY_WORLD
                                                : OGMR_CLOSE_REASON_DEPLETED;

        // Lean routes the tail first and prepends tokens. Preserve this order for
        // finite arrivals as well as the isolated token list of each MATCH slot.
        auto routeSupported = [&](const CoreVec<OutWindow>& support, bool supported, bool continuous,
                                  uint32_t key, const AlignedLocusBuf& loc,
                                  double rem, double span, EdgeShares& last, PieceShares& prefixes,
                                  ZeroVisitPool* rejections, CoreVec<ExactScalar>& refs,
                                  CoreVec<IntBufState>& spares, CoreVec<RuntimeToken>* tokens = nullptr) noexcept {
            if (!supported || support.empty()) {
                routeAllocated(m0, loc, continuous, key, rem, last, exitZeroHops, outRef,
                               rejections == nullptr, rejections, &refs, &spares, span, tokens, exitFromDelay);
                return;
            }
            if (last.empty()) return;
            for (size_t j = support.size(); j > 0; --j) {
                const auto& window = support[j - 1];
                auto& shares = j == support.size() ? last : prefixes[j - 1];
                routeAllocated(m0, loc, continuous, key, window.rem, shares, exitZeroHops, outRef,
                               rejections == nullptr, rejections, &refs, &spares, window.span, tokens, exitFromDelay);
            }
        };
        routeSupported(flowWindows, true, flowCont, skIdx, finalLoc, dt, dtStream, flowAllocs, flowPrefixes,
                       zeroTime ? &flowZeroRejPool : nullptr, refCopies, flowRestSparePools);

        for (auto& sm : stagedMatches) {
            slotToks.clear();
            if (matchCont) splitPrepared(sm.prefixes, sm.allocs, windows, prefixScratch);
            routeSupported(windows, matchCont, matchCont, sm.slotSkIdx, sm.hitLocus, exitRemDt, exitRemDt, sm.allocs,
                           sm.prefixes, trackMatches ? &sm.zeroRejPool : nullptr, sm.refCopies,
                           matchSparePools, &slotToks);
            for (auto& tk : slotToks) {
                allMatchToks.push_back(std::move(tk));
            }
        }
        if (!allMatchToks.empty()) {
            pendingTokens.insert(pendingTokens.begin(),
                                 std::make_move_iterator(allMatchToks.begin()),
                                 std::make_move_iterator(allMatchToks.end()));
        }

        if (restCont) splitPrepared(restPrefixes, restAllocs, windows, prefixScratch);
        routeSupported(windows, restCont, restCont, skIdx, finalLoc, exitRemDt, exitRemDt, restAllocs, restPrefixes,
                       zeroTime ? &restZeroRejPool : nullptr, refCopies, flowRestSparePools);

        // 4. Emit unhandled deficits (MATCH spills first, then REST spill)
        const double matchSpillDt = matchCont ? dtStream : exitRemDt;
        const double restSpillDt = restCont ? dtStream : exitRemDt;
        for (auto& sm : stagedMatches) {
            const std::optional<uint32_t> matchPKey =
                (sm.rem.isPositive() && matchCont) ? std::optional<uint32_t>(sm.pKeyIdx) : std::nullopt;
            emitUnhandled(m0, matchSpillDt, std::move(sm.rem), sm.hitLocus, matchPKey);
        }
        emitUnhandled(m0, restSpillDt, std::move(restRem), finalLoc, restPKey);
        ledger[m0].absorbed.addNoAlloc(consumedExact);

        // 5. Close callback if closing
        if (closing) {
            dispatchClose(handle, OGMR_CHANNEL_DIRECTION_OUT, m0, cId, closeReason, &paramsVec, finalLoc);
        }
    };
    commit();
}

/* ========================================================================= */
/* Cascade, Decay, Stage-2 Wave, Drain & Termination                         */
/* ========================================================================= */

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
                if (graph->edges[ei].weight.isPositive() && coreReach(*graph, graph->edges[ei].toNode, v)) {
                    return true;
                }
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
        const bool isInf = std::isinf(c.effB) && c.effB > 0.0;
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

namespace {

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
        if (nd.leak <= 0.0 && nodeAcc[v].cmp(nd.threshold) < 0) {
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
            if (totalRate && !totalRate->isZero()) {
                ExactScalar needed(alloc, nd.threshold);
                needed.sub(nodeAcc[v]);
                if (needed.isPositive()) {
                    auto tauRat = Rat::div(needed.toExactPosRat(alloc), *totalRate);
                    tauRat.reduce();
                    exactRem = pipeDifference(ratOfNonneg(rem), tauRat);
                }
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
            if (ev->direct && nd.leak <= 0.0 && nd.threshold > 0.0 &&
                nodeAcc[head.targetNode].cmp(nd.threshold) < 0) {
                // Exact rational zero-leak crossing width eliminates 1-ULP overshoot/spurious
                // suffix activations on non-dyadic crossing times such as 3/20 (T3-R32-M2).
                std::optional<Rat> totalRate;
                for (const auto& x : pendingTokens) {
                    if (!sameStart(x) || !x.amount.isPositive() || !(x.effSpan() > 0.0)) continue;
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
                if (totalRate && !totalRate->isZero()) {
                    ExactScalar needed(alloc, nd.threshold);
                    needed.sub(nodeAcc[head.targetNode]);
                    if (needed.isPositive()) {
                        auto spanRat = Rat::div(needed.toExactPosRat(alloc), *totalRate);
                        spanRat.reduce();
                        const auto minSpanRat = ExactPosRat::fromPositiveDouble(alloc, minSpan);
                        const double laterStart = findLaterLifRemDt(
                            pendingTokens, head.targetNode, head.measureIdx, head.remDt);
                        const auto remRat = ExactPosRat::fromPositiveDouble(alloc, head.remDt);
                        const auto cutRemRat = pipeDifference(remRat, spanRat);
                        const bool beforeLater = !(laterStart > maxEndRem) ||
                            Rat::cmp(cutRemRat, ExactPosRat::fromPositiveDouble(alloc, laterStart)) > 0;
                        const double spanD = spanRat.toDouble();
                        if (Rat::cmp(spanRat, minSpanRat) < 0 && beforeLater && spanD > 0.0 && spanD < width) {
                            exactCrossSpan = std::move(spanRat);
                            width = spanD;
                            const double cutD = cutRemRat.toDouble();
                            cutEnd = (cutD > maxEndRem && cutD < head.remDt) ? cutD : safeEvRem;
                            mixedExactCross = true;
                        }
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
                CoreVec<WeightedLocus> midLoci(alloc);
                if (m0.lociWeights.empty()) {
                    midLoci.emplace_back(alloc, m0.locus, m0.amount.toScaledPos());
                } else {
                    for (const auto& wl : m0.lociWeights) midLoci.emplace_back(alloc, wl.locus, wl.weight);
                }
                ExactScalar midAmt(alloc);
                const ExactScalar* maxRef = &m0.refScale;
                uint32_t maxZeroHops = m0.zeroHops;
                bool anyFromDelay = m0.fromDelay;
                double maxRemDt = m0.remDt;
                double maxSpanDt = m0.spanDt;
                double midEndRem = m0.endRemDt;
                ZeroVisits midZeroRej = m0.zeroRejected;
                for (size_t i = 1; i < midTails.size(); ++i) {
                    const auto& x = midTails[i];
                    midZeroRej.reserve(checkedAddSize(midZeroRej.size(), x.zeroRejected.size()));
                    appendVisits(midZeroRej, x.zeroRejected);
                    midAmt.add(x.amount);
                    if (x.refScale.cmp(*maxRef) > 0) maxRef = &x.refScale;
                    if (x.zeroHops > maxZeroHops) maxZeroHops = x.zeroHops;
                    anyFromDelay = anyFromDelay || x.fromDelay;
                    if (x.remDt > maxRemDt) maxRemDt = x.remDt;
                    maxSpanDt = std::max(maxSpanDt, x.spanDt);
                    if (x.endRemDt >= 0.0) midEndRem = x.endRemDt;
                    if (x.lociWeights.empty()) {
                        midLoci.emplace_back(alloc, x.locus, x.amount.toScaledPos());
                    } else {
                        for (const auto& wl : x.lociWeights) midLoci.emplace_back(alloc, wl.locus, wl.weight);
                    }
                }
                AlignedLocusBuf bestLoc = maxWeightLocusRef(m0.locus, midLoci);
                midAmt.add(m0.amount);
                ExactScalar refScale = *maxRef;
                RuntimeToken grouped = std::move(midTails.front());
                grouped.amount       = std::move(midAmt);
                grouped.refScale     = std::move(refScale);
                grouped.zeroHops     = maxZeroHops;
                grouped.fromDelay    = anyFromDelay;
                grouped.remDt        = maxRemDt;
                grouped.spanDt       = maxSpanDt;
                grouped.endRemDt     = midEndRem;
                grouped.locus        = std::move(bestLoc);
                grouped.lociWeights  = std::move(midLoci);
                grouped.zeroRejected = std::move(midZeroRej);
                aligned.push_back(std::move(grouped));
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
    const uint32_t headTarget  = inputs.front().targetNode;
    const uint32_t headMeasure = inputs.front().measureIdx;
    const bool     headCont    = inputs.front().isContinuous;
    const double   headRemDt   = inputs.front().remDt;
    const double   headSpanDt  = inputs.front().spanDt;
    const double   headEndRem  = inputs.front().effEndRemDt();
    const uint32_t headSkIdx   = inputs.front().streamKeyIdx;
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

    // Sum coalesced tail first, then add head using ExactScalar (exact & associative -> [1, 2^-53, 2^-53] == 1 + 2^-52!)
    CoreVec<WeightedLocus> allLoci{CoreAllocator<WeightedLocus>{alloc}};
    const auto& hRef = inputs.front();
    if (hRef.lociWeights.empty()) {
        allLoci.emplace_back(alloc, hRef.locus, hRef.amount.toScaledPos());
    } else {
        for (const auto& wl : hRef.lociWeights) {
            allLoci.emplace_back(alloc, wl.locus, wl.weight);
        }
    }

    ExactScalar tailAmt(alloc);
    const ExactScalar* maxRef = &hRef.refScale;
    uint32_t maxZeroHops = hRef.zeroHops;
    bool anyFromDelay = hRef.fromDelay;
    double maxRemDt = hRef.remDt;
    double maxSpanDt = hRef.spanDt;
    double endRemDt = hRef.endRemDt;
    ZeroVisits mergedZeroRej = hRef.zeroRejected;

    for (size_t i = 1; i < inputs.size(); ++i) {
        if (canCoalesce(inputs[i])) {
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
            if (x.lociWeights.empty()) {
                allLoci.emplace_back(alloc, x.locus, x.amount.toScaledPos());
            } else {
                for (const auto& wl : x.lociWeights) {
                    allLoci.emplace_back(alloc, wl.locus, wl.weight);
                }
            }
        }
    }

    AlignedLocusBuf bestLoc = maxWeightLocusRef(hRef.locus, allLoci);

    CoreVec<RuntimeToken> rest{CoreAllocator<RuntimeToken>{alloc}};
    rest.reserve(inputs.size());
    tailAmt.add(hRef.amount);
    ExactScalar refScale = *maxRef;
    rest.push_back(std::move(inputs.front()));
    rest[0].amount       = std::move(tailAmt);
    rest[0].refScale     = std::move(refScale);
    rest[0].zeroHops     = maxZeroHops;
    rest[0].fromDelay    = anyFromDelay;
    rest[0].remDt        = maxRemDt;
    rest[0].spanDt       = maxSpanDt;
    rest[0].endRemDt     = endRemDt;
    rest[0].locus        = std::move(bestLoc);
    rest[0].lociWeights  = std::move(allLoci);
    rest[0].zeroRejected = std::move(mergedZeroRej);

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
            allocateEdgesExact(*graph, v, graph->outEdgeIndices[v], stagedAmount, fireAllocs,
                               fireRem, stageFireCycleFloor, &nodeAcc, &pendingTokens, remAfter,
                               mixed ? 2u : 1u, nullptr, nodeContingentTurn[v], &fireUsedContingent,
                               &intBufs, &outChannels, postSrcAcc ? &*postSrcAcc : nullptr,
                               globalContingentTurn);
            size_t finCount = 0u;
            for (const auto& [ei, share] : fireAllocs) {
                if (!share.isPositive()) continue;
                const auto& ce = graph->edges[ei];
                if (std::isinf(ce.bandwidth) && ce.bandwidth > 0.0) ++infCount;
                else ++finCount;
            }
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
                amt1 = evalSplitAmt1(winAmt, tau0, winDt, true);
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

void OgmrRunImpl::resolveCascade(double tickDt, uint32_t& fuel, const CoreVec<uint32_t>* deferStepped) {
    while (fuel > 0u) {
        if (const auto ready = firstReadyLif()) {
            const auto v = *ready;
            const double fireDt = nodeFireRemDt[v] >= 0.0 ? nodeFireRemDt[v] : tickDt;
            const auto fireLoc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
            fireFromNode(v, ExactScalar(graph->nodes[v].threshold), fireDt, fireLoc);
            --fuel;
            continue;
        }
        if (pendingTokens.empty()) return;
        promoteCascadeReady(deferStepped, tickDt);

        if (stepMode == OGMR_STEP_MODE_EXACT_SUBSTEP && deferStepped != nullptr &&
            isDeferredExactLifToken(*deferStepped, pendingTokens.front())) {
            // Match Step.lean:3464 (`vrPromoteCascadeReady` runs `vrAlignLifInputs` before deferred return, T3-R32-M1).
            CoreVec<RuntimeToken> aligned(alloc);
            alignLifInputs(aligned, /*forDeferred=*/true);
            if (!aligned.empty()) pendingTokens = std::move(aligned);
            return; // Wait for upstream Stage-2 arrivals.
        }

        const uint32_t v = pendingTokens.front().targetNode;
        const uint32_t tokM = pendingTokens.front().measureIdx;
        const double tokRemDt = pendingTokens.front().remDt;
        const auto& nd = graph->nodes[v];

        if (tokM != nd.measureIdx) {
            const CompiledConvRoute* rt = graph->lexicon->getRoute(tokM, nd.measureIdx);
            if (rt) {
                convertHeadAlong(*rt, std::min(tokRemDt, tickDt));
            } else {
                dropHeadUnhandled(pendingTokens.front().terminalDt(std::min(tokRemDt, tickDt)), std::nullopt);
            }
            --fuel;
            continue;
        }

        if (nd.kind == CoreNodeKind::Router) {
            routeHeadInternal(std::min(tokRemDt, tickDt));
        } else if (nd.kind == CoreNodeKind::Lif) {
            if (stepMode == OGMR_STEP_MODE_FIXED) {
                coalesceWithHead();
                const double remDt = pendingTokens.front().remDt;
                accumulateHeadToNode(nd.leak);
                if (nd.threshold > 0.0 && nodeAcc[v].cmp(nd.threshold) >= 0 && nodeFireRemDt[v] < 0.0) {
                    nodeFireRemDt[v] = remDt;
                }
            } else {
                CoreVec<RuntimeToken> original(alloc);
                coalesceWithHead(&original);
                try {
                    resolveLifExactStep(v, nd.threshold, nd.leak, tickDt, fuel);
                } catch (...) {
                    // A rounded suffix may still have the same start. Restore
                    // its unsplit input if accumulation staging also fails.
                    if (!original.empty()) pendingTokens = std::move(original);
                    throw;
                }
            }
        } else {
            coalesceWithHead();
            const auto& tC = pendingTokens.front();
            if (tC.blockedAt(v)) {
                dropBlockedOutHead(tickDt);
            } else if (tC.zeroHops >= graph->nCV && quantumEpsilon > 0.0 &&
                isBelowQuantumCutoff(tC.amount, quantumEpsilon, tC.refScale, alloc)) {
                std::optional<uint32_t> pKey;
                if (tC.isContinuous) {
                    pKey = internUnhandledKey(UnhandledKey{
                        UnhandledKeyKind::RouterSpill, v, 0u, 0u, tC.streamKeyIdx});
                }
                dropHeadUnhandled(tC.terminalDt(std::min(tC.remDt, tickDt)), pKey);
            } else {
                feedHeadToOutCh(v, tickDt);
            }
        }
        --fuel;
    }
}

void OgmrRunImpl::runStage2Wave(double tickDt, uint32_t& fuel, CoreVec<uint32_t>& steppedEdges) {
    const uint64_t waveBound = static_cast<uint64_t>(intBufs.size()) + graph->edges.size() + fuel + 16u;
    for (uint64_t iter = 0; iter < waveBound; ++iter) {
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
            steppedEdges.reserve(checkedAddSize(steppedEdges.size(), 1u));
            stepOneIntBuf(bestId);
            steppedEdges.push_back(bestId);
            resolveCascade(tickDt, fuel, &steppedEdges);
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
            --fuel;
            resolveCascade(tickDt, fuel, &steppedEdges);
        }
    }
}

void OgmrRunImpl::flushPersistentUnhandled() {
    const double kMaxD = std::numeric_limits<double>::max();
    for (auto& u : unhandledChs) {
        if (u.closed || u.steppedThisTick || !u.pendingAmt.isPositive()) continue;
        const double dt = u.pendingDt;
        // Strictly <= 1 stepChannel callback per tick per OUT(NONE) channel (T3-M5 / A3):
        // cap at DBL_MAX and retain exact remainder in u.pendingAmt for subsequent ticks.
        const double amt = clampFiniteBudget(u.pendingAmt);
        if (u.pendingAmt.cmp(kMaxD) > 0) u.pendingAmt.subNoAlloc(ExactScalar(kMaxD));
        else u.pendingAmt.clear();
        u.steppedThisTick = true;
        if (!u.pendingAmt.isPositive()) {
            u.pendingDt = 0.0;
        }
        // Track 3 Medium #3: ALWAYS invoke stepChannel for positive pendingAmt (even when < 0.5 * DBL_TRUE_MIN
        // projects to budget = 0.0) so persistent OUT(NONE) sinks never silently clear without a callback!
        (void)dispatchStep(u.handle, OGMR_CHANNEL_DIRECTION_OUT, u.measureIdx,
                           OGMR_CONCEPT_ID_NONE, nullptr, dt, amt, u.locus);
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
        if (!u.closed && !u.pendingAmt.isPositive() &&
            (u.isDiscreteCarryover || !anyActiveSource || (timeElapsed && !u.fedThisTick && !truncated1))) {
            removeOpenUnhandled(u);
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
    // Stage every ledger sum and discrete handle before publishing any
    // of the final balances. Each node can then transfer its storage.
    CoreVec<ExactScalar> totals(alloc);
    size_t count = 0;
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        if (!nodeAcc[v].isPositive()) continue;
        if (totals.empty()) totals.resize(ledger.size(), ExactScalar(alloc));
        totals[graph->nodes[v].measureIdx].add(nodeAcc[v]);
        ++count;
    }
    reserveChannelSlots(count);
    for (size_t m = 0; m < totals.size(); ++m) ledger[m].unhandled.reserveSum(totals[m]);
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        if (!nodeAcc[v].isPositive()) continue;
        auto balance = std::move(nodeAcc[v]);
        nodeAcc[v].clear();
        nodeCleanAcc[v].clear();
        nodeZeroRejected[v].clear();
        emitUnhandled(graph->nodes[v].measureIdx, 0.0, std::move(balance),
                      nodeHasLocus[v] ? nodeLocus[v] : initLocus, std::nullopt);
    }
    for (const auto& u : unhandledChs) { if (!u.closed) return; }
    status = OGMR_RUN_STATE_FINISHED;
}

/* ========================================================================= */
/* Stage 0 & Stage 1 Drivers                                                 */
/* ========================================================================= */

void OgmrRunImpl::ensureInEntriesOpened() {
    if (nextAutoInIdx >= graph->inEntries.size()) return;

    // Reserve full capacity BEFORE exposing any handle or advancing nextAutoInIdx
    reserveChannelSlots(0, graph->inEntries.size() - nextAutoInIdx);
    inChannels.reserve(graph->inEntries.size());
    while (nextAutoInIdx < graph->inEntries.size()) {
        const auto& entry = graph->inEntries[nextAutoInIdx];
        const uint32_t stateIdx = static_cast<uint32_t>(inChannels.size());
        const uint32_t cid = allocateChannelId();

        // Pre-stage provisional InChState (including fallible initLocus copy) BEFORE arena alloc & openChannel!
        InChState provisional(alloc);
        provisional.locus = initLocus;
        OgmrChannelImpl* handle = channelArena.allocate(
            this, cid, ChannelRole::In, stateIdx, true);

        // Commit provisional entry atomically (noexcept) BEFORE calling openChannel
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
    if (lastStepOom && dt >= activeTickDt) return;
    activeTickDt = dt;
    for (auto& t : pendingTokens) {
        if (t.remDt > dt) t.endRemDt = -1.0;
        t.remDt = std::min(t.remDt, dt);
        t.spanDt = std::min(t.spanDt, t.remDt);
    }
    if (lastStepOom) {
        for (auto& b : intBufs) {
            b.availDt = std::min(b.availDt, dt);
            for (auto& a : b.arrivals) {
                a.remDt = std::min(a.remDt, dt);
                a.spanDt = std::min(a.spanDt, a.remDt);
            }
        }
        for (auto& c : outChannels) {
            c.availDt = std::min(c.availDt, dt);
            c.activeSpan = std::min(c.activeSpan, c.availDt);
            for (auto& a : c.arrivals) {
                a.remDt = std::min(a.remDt, dt);
                a.spanDt = std::min(a.spanDt, a.remDt);
            }
        }
        for (auto& u : unhandledChs) u.pendingDt = std::min(u.pendingDt, dt);
        for (auto& rem : nodeRemDecayDt) rem = std::min(rem, dt);
        for (auto& rem : nodeFireRemDt) rem = std::min(rem, dt);
        return;
    }
    activeTickFuel = maxActivationsPerStep;
    tickSteppedEdges.clear();
    inputsStepped = false;
    for (auto& a : fixedBeforeDecay) a.clear();
    for (double& d : fixedBeforeDecayDt) d = 0.0;
    for (double& d : nodeRemDecayDt) d = dt;
    for (auto& b : intBufs) {
        b.arrivals.clear();
        b.availDt = b.q.isPositive() ? dt : 0.0;
    }
    for (auto& c : outChannels) {
        c.arrivals.clear();
        c.activeSpan = 0.0;
        c.fedThisTick = false;
        c.steppedThisTick = false;
        c.availDt = (!c.closed && c.q.isPositive()) ? dt : 0.0;
    }
    for (auto& u : unhandledChs) {
        // Preserve any queued pendingAmt from a prior carryover or OOM-interrupted step so notifications are never lost!
        u.steppedThisTick = false;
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

    // Pre-reserve ALL open IN channel staging slots BEFORE dispatching any IN callback (T2-M4 / A3),
    // preventing mid-loop OOM between open IN channels from leaving partial Stage-1 callback commits.
    size_t openInCount = 0;
    for (const auto& ch : inChannels) {
        if (ch.closed) continue;
        ++openInCount;
        auto& inflow = ledger[ch.measureIdx].inflow;
        // Up to UINT32_MAX binary64 inputs can share the same ledger.
        inflow.reserveRange(ExactScalar::kDefaultBaseWord, std::max<int64_t>(32, inflow.endWord()) + 1);
    }
    if (openInCount == 0u) return;
    // All stream keys used after input dispatch must already be interned.
    for (auto& ch : inChannels) {
        if (!ch.closed && !ch.streamKeyIdx)
            ch.streamKeyIdx = internStreamKey(StreamKey{StreamKeyKind::InCh, ch.channelId, 0u, 0u});
    }
    pendingTokens.reserve(checkedAddSize(pendingTokens.size(), openInCount));

    for (auto& ch : inChannels) {
        if (ch.closed) continue;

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
        } else if (ch.effB > 0.0 && dt > 0.0) {
            // Even a capacity below denorm_min receives a zero-budget callback.
            const ExactScalar exactCap = exactDoubleProduct(ch.effB, dt);
            const double cap = exactCap.toDoubleFloor();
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

        ch.woken = false;
        if (isClosing) {
            ch.closed = true;
            dispatchClose(ch.handle, OGMR_CHANNEL_DIRECTION_IN, ch.measureIdx,
                          OGMR_CONCEPT_ID_NONE, OGMR_CLOSE_REASON_BY_WORLD, nullptr, ch.locus);
        }

        const bool isCont = isInf ? (!isClosing) : (ch.effB > 0.0);
        if (supplied > 0.0) {
            injectInflow(ch.targetNode, ch.measureIdx, supplied, ch.locus, isCont, ch.streamKeyIdx, dt);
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

    struct TickGuard {
        OgmrRunImpl& run;
        int exceptions = std::uncaught_exceptions();
        ~TickGuard() noexcept {
            run.lastStepOom = std::uncaught_exceptions() > exceptions;
            if (!run.lastStepOom) {
                for (double& r : run.nodeFireRemDt) r = -1.0;
                run.finishZeroEpochChain();
            }
        }
    } tickGuard{*this};
    // Wakes accepted during an interrupted tick precede ordinary settlement.
    resetTickFlags(clampNonneg(dTau));
    const double dt = activeTickDt;
    auto& fuel = activeTickFuel;
    if (!inputsStepped) ensureInEntriesOpened();
    wakeInChannels();
    wakeOutChannels(dt);
    if (!inputsStepped) {
        resolveCascade(dt, fuel, stepMode == OGMR_STEP_MODE_EXACT_SUBSTEP ? &tickSteppedEdges : nullptr);
        stepInChannels(dt);
        inputsStepped = true;
    }

    // Stage 1: Step IN channels, FIXED decay, resolve cascade (EXACT_SUBSTEP defers LIF tokens with upstream Stage-2 arrivals)
    auto& steppedEdges = tickSteppedEdges;
    if (stepMode == OGMR_STEP_MODE_FIXED) {
        decayAllNodes(dt);
        resolveCascade(dt, fuel, nullptr);
    } else {
        resolveCascade(dt, fuel, &steppedEdges);
    }

    // Stage 2: Condensation-DAG causal wave, post-wave cascade, EXACT_SUBSTEP remaining decay,
    // persistent OUT(NONE) flush, maxActivationsPerStep diagnostic
    runStage2Wave(dt, fuel, steppedEdges);
    resolveCascade(dt, fuel, nullptr);
    if (stepMode == OGMR_STEP_MODE_EXACT_SUBSTEP) {
        decayAllNodes(dt);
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
            c.flowFreeCarry.clear();
            dispatchClose(c.handle, OGMR_CHANNEL_DIRECTION_OUT, c.measureIdx,
                          c.conceptId, OGMR_CLOSE_REASON_CANCELLED,
                          &graph->nodes[c.nodeIdx].clampedParams, c.locus);
        }
    }
    // Cancel contract (ogmr.h / Step.lean): ZERO stepChannel callbacks during cancel; close directly with CANCELLED.
    for (auto& u : unhandledChs) {
        if (!u.closed) {
            removeOpenUnhandled(u);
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
