#include "runtime.hpp"

#include <algorithm>
#include <atomic>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iterator>
#include <limits>
#include <new>
#include <numeric>
#include <optional>
#include <utility>

/* ========================================================================= */
/* StepMatchPrealloc (Minimal Zero-Alloc Commit Staging for MATCH Contacts)  */
/* ========================================================================= */

struct OgmrExecutionImpl::StepMatchPrealloc {
    struct StagedSlot {
        uint32_t slotSkIdx = 0;
        uint32_t pKeyIdx   = 0;
        ogmr::detail::AlignedLocusBuf hitLocus;
        ogmr::detail::EdgeShares allocs;
        ogmr::detail::ScaledPos quantity = ogmr::detail::ScaledPos::zero();
        ogmr::detail::ScaledPos denom    = ogmr::detail::ScaledPos::one(); // N5 deferred denominator
        ogmr::detail::ScaledPos rem      = ogmr::detail::ScaledPos::zero();
        ogmr::detail::ZeroVisitPool zeroRejPool;

        explicit StagedSlot(ogmr::detail::AllocState a) noexcept
            : hitLocus(a), allocs(a), zeroRejPool(a) {}
    };

    OgmrExecutionImpl* exec = nullptr;
    uint32_t nodeIdx = 0;
    OgmrChannelId channelId = OGMR_CHANNEL_ID_NONE;
    uint32_t skIdx = 0;
    uint32_t measureIdx = 0;
    const ogmr::detail::CoreVec<uint32_t>* matchEdgeIds = nullptr;
    const ogmr::detail::CoreVec<size_t>* matchExistingBufIdx = nullptr;
    size_t matchInfTokens = 0;
    size_t matchFinEdges = 0;
    size_t chZeroRejSize = 0;
    size_t basePending = 0;
    size_t baseIntBufs = 0;
    size_t baseSpills = 0;
    size_t newMatchSpills = 0;
    size_t poolChunkFactor = 1u;
    bool matchCanSpill = false;
    ogmr::detail::CoreVec<StagedSlot>* stagedMatches = nullptr;
    ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>* allMatchToks = nullptr;
    ogmr::detail::CoreVec<ogmr::detail::IntBufState>* matchSparePools = nullptr;
    ogmr::detail::CoreVec<double>* matchGainExp = nullptr;
    ogmr::detail::CoreVec<double>* matchGainDiff = nullptr;
};

/* ========================================================================= */
/* Scoped Callback Token Firewall & Execution Release Reentrancy Guard       */
/* ========================================================================= */

namespace ogmr::detail {

namespace {

constexpr double kInf = std::numeric_limits<double>::infinity();

thread_local const OgmrContextImpl* g_activeCallbackContext = nullptr;

uintptr_t nextUniqueScopeCookie() noexcept {
    static std::atomic<uint64_t> g_scopeSeq{1u};
    uintptr_t cookie = 0u;
    do {
        const uint64_t seq = g_scopeSeq.fetch_add(1u, std::memory_order_relaxed);
        cookie = static_cast<uintptr_t>(seq << 4);
    } while (cookie == 0u);
    return cookie;
}

template<class State>
struct ScopedCallbackFrame {
    uintptr_t cookie = 0;
    const OgmrContextImpl* ownerContext = nullptr;
    bool suspended = false;
    State state;
    ScopedCallbackFrame* prev = nullptr;

    static thread_local ScopedCallbackFrame* top;

    template<class... Args>
    explicit ScopedCallbackFrame(const OgmrContextImpl* ctx, Args&&... args) noexcept
        : cookie(nextUniqueScopeCookie()),
          ownerContext(ctx),
          state(std::forward<Args>(args)...),
          prev(top) {
        top = this;
    }

    ~ScopedCallbackFrame() noexcept { top = prev; }
    ScopedCallbackFrame(const ScopedCallbackFrame&) = delete;
    ScopedCallbackFrame& operator=(const ScopedCallbackFrame&) = delete;

    template<class Handle>
    static OgmrStatus find(Handle h, ScopedCallbackFrame*& outFrame) noexcept {
        outFrame = nullptr;
        if (!h) return OGMR_STATUS_INVALID_ARGUMENT;
        const uintptr_t target = reinterpret_cast<uintptr_t>(h);
        for (ScopedCallbackFrame* f = top; f != nullptr; f = f->prev) {
            if (f->cookie == target) {
                if (g_activeCallbackContext != nullptr &&
                    f->ownerContext != g_activeCallbackContext) {
                    return OGMR_STATUS_INVALID_ARGUMENT;
                }
                if (f->suspended) return OGMR_STATUS_INVALID_STATE;
                outFrame = f;
                return OGMR_STATUS_OK;
            }
        }
        return OGMR_STATUS_INVALID_STATE;
    }
};

template<class State>
thread_local ScopedCallbackFrame<State>* ScopedCallbackFrame<State>::top = nullptr;

struct OutFrameState {
    OgmrOutChannelContextImpl ctx;
    OgmrExecutionImpl::StepMatchPrealloc* matchPre = nullptr;

    OutFrameState(AllocState a, bool isPulse, OgmrExecutionImpl::StepMatchPrealloc* pre = nullptr) noexcept
        : ctx(a, isPulse), matchPre(pre) {}
};

using ActiveOpenFrame      = ScopedCallbackFrame<OgmrChannelOpenContextImpl>;
using ActiveInFrame        = ScopedCallbackFrame<OgmrInChannelContextImpl>;
using ActiveOutFrame       = ScopedCallbackFrame<OutFrameState>;
using ActiveLocusSinkFrame = ScopedCallbackFrame<OgmrLocusSinkImpl>;

struct ActiveReleaseExecutionFrame {
    const OgmrExecutionImpl* exec = nullptr;
    ActiveReleaseExecutionFrame* prev = nullptr;
    static thread_local ActiveReleaseExecutionFrame* top;

    explicit ActiveReleaseExecutionFrame(const OgmrExecutionImpl* e) noexcept : exec(e), prev(top) { top = this; }
    ~ActiveReleaseExecutionFrame() noexcept { top = prev; }
    ActiveReleaseExecutionFrame(const ActiveReleaseExecutionFrame&) = delete;
    ActiveReleaseExecutionFrame& operator=(const ActiveReleaseExecutionFrame&) = delete;
};

thread_local ActiveReleaseExecutionFrame* ActiveReleaseExecutionFrame::top = nullptr;

struct SuspendFlagGuard {
    bool& flag;
    explicit SuspendFlagGuard(bool& f) noexcept : flag(f) { flag = true; }
    ~SuspendFlagGuard() noexcept { flag = false; }
};

inline void prepareVisits(ZeroVisitPool& pool, size_t count, size_t capacity) {
    pool.reserve(count);
    for (size_t i = 0; i < count; ++i) pool.emplace_back(pool.allocState()).reserve(capacity);
}

inline void appendVisit(ZeroVisits& visits, const ZeroVisit& visit) noexcept {
    if (std::find(visits.begin(), visits.end(), visit) == visits.end()) {
        assert(visits.size() < visits.capacity());
        visits.push_back(visit);
    }
}

inline void appendVisits(ZeroVisits& visits, const ZeroVisits& incoming) noexcept {
    for (const auto& visit : incoming) appendVisit(visits, visit);
}

inline void mergeRejections(ZeroVisits& old, const ZeroVisits& incoming, bool hadAmount, bool kept) noexcept {
    if (!hadAmount) old.clear();
    if (kept) appendVisits(old, incoming);
}

template<class T>
inline uint32_t foldHashField(uint32_t hash, T field) noexcept {
    if constexpr (sizeof(T) > sizeof(uint32_t)) {
        const uint64_t v = static_cast<uint64_t>(field);
        hash = (hash ^ static_cast<uint32_t>(v)) * 16777619u;
        hash = (hash ^ static_cast<uint32_t>(v >> 32)) * 16777619u;
        return hash;
    } else {
        return (hash ^ static_cast<uint32_t>(field)) * 16777619u;
    }
}

template<class... Fields>
size_t keyHash(Fields... fields) noexcept {
    uint32_t hash = 2166136261u;
    ((hash = foldHashField(hash, fields)), ...);
    hash ^= hash >> 16;
    hash *= 0x7feb352du;
    return hash ^ (hash >> 15);
}

size_t keyHash(const StreamKey& k) noexcept {
    return keyHash(k.kind, static_cast<uint32_t>(k.id), static_cast<uint32_t>(k.id >> 32),
                   k.slotIdx, k.parentIdx);
}

size_t keyHash(const UnhandledKey& k) noexcept {
    return keyHash(k.kind, k.a, k.b, k.c, k.skIdx);
}

template<class Key>
uint32_t internKey(CoreVec<Key>& keys, RunIndex& index, CoreVec<uint32_t>& remapScratch, const Key& key) {
    const size_t hash = keyHash(key);
    const auto found = index.find(hash, [&](uint32_t i) { return keys[i] == key; });
    if (found != UINT32_MAX) return found;
    const auto needed = checkedAddSize(keys.size(), 1);
    index.reserve(needed, [&](uint32_t i) { return keyHash(keys[i]); });
    growReserve(keys, needed);
    growReserve(remapScratch, std::max<size_t>(needed, 8u));
    const auto i = static_cast<uint32_t>(keys.size());
    keys.push_back(key);
    index.insert(hash, i);
    return i;
}

inline bool coreReach(const OgmrGraphImpl& g, uint32_t u, uint32_t v) noexcept {
    return (u == v) || g.reaches(u, v);
}

inline bool vecContainsU32(const CoreVec<uint32_t>& xs, uint32_t v) noexcept {
    return std::find(xs.begin(), xs.end(), v) != xs.end();
}

inline uint32_t coreNodeStage2Rank(const OgmrGraphImpl& g, uint32_t v) noexcept {
    return 2u * g.topoRank(v);
}

inline uint32_t coreEdgeStage2Rank(const OgmrGraphImpl& g, const CoreEdge& ce) noexcept {
    return 2u * g.topoRank(ce.fromNode) + 1u;
}

// DecaySplit, computeDecaySplit, computeDecayRetained, computeKeptGain, exactScaledSplit,
// LifCrossSolution, and solveLifCrossing are defined inline in ogmr::detail (runtime.hpp).

inline ScaledPos sliceQtyScaled(const ScaledPos& q, const ScaledPos& dtS, double bw) noexcept {
    if (q.isZero()) return ScaledPos::zero();
    if (isInfPositive(bw)) return q;
    if (!(bw > 0.0) || dtS.isZero()) return ScaledPos::zero();
    const ScaledPos cap = ScaledPos::fromDouble(bw).mulDown(dtS);
    return ScaledPos::minVal(q, cap);
}

template <typename T>
inline void ensureScratchSize(CoreVec<T>& vec, size_t needed) {
    if (needed > 64u && vec.size() < needed) {
        growReserve(vec, needed);
        vec.resize(vec.capacity());
    }
}

// Distribute `amt` across `edgeIds` strictly enforcing BOTH per-edge soundness (shares[i] <= amt * w_i)
// AND global conservation (sum(shares) + rem <= amt) unconditionally (C1 + V35-R1 + V35-R2 + V36-R1).
// Every edge receives `amt.mulDown(w_i)` independently (zero sibling-residue theft, zero declaration-order
// dependence, zero positive-leak false pulses on tied or unique maxima). When `exactFullSplit == true`,
// `rem == 0` by construction (Rule C0-Sync); when `exactFullSplit == false`, `rem` is bounded by BOTH
// `amt.mulDown(remWeight)` (precomputed at graph compile time) and the unrounded global complement
// `subSumExactOrderedDown(amt, shares)`.
inline void distributeEdgesNoAlloc(const OgmrGraphImpl& g, const CoreVec<uint32_t>& edgeIds,
                                   bool exactFullSplit, const ScaledPos& remWeight,
                                   const ScaledPos& amt, EdgeShares& shares, ScaledPos& rem,
                                   ScaledPos* scratch, size_t scratchCap) noexcept {
    assert(shares.size() == edgeIds.size());
    if (amt.isZero()) {
        for (auto& p : shares) p.second = ScaledPos::zero();
        rem = ScaledPos::zero();
        return;
    }
    bool anyPos = false;
    for (size_t i = 0; i < edgeIds.size(); ++i) {
        const ScaledPos& w = g.edges[edgeIds[i]].exactWeight;
        if (w.isZero()) {
            shares[i].second = ScaledPos::zero();
        } else {
            anyPos = true;
            shares[i].second = amt.mulDown(w);
        }
    }
    if (!anyPos) {
        rem = amt;
        return;
    }
    if (exactFullSplit) {
        rem = ScaledPos::zero();
    } else {
        const ScaledPos remEntitle = amt.mulDown(remWeight);
        const ScaledPos remGlobal  = ScaledPos::subSumExactOrderedDown(
            amt, edgeIds.size(),
            [&](size_t i) noexcept { return shares[i].second; },
            scratch, scratchCap);
        rem = ScaledPos::minVal(remEntitle, remGlobal);
    }
}

inline void prepareEdgeShares(EdgeShares& shares, const CoreVec<uint32_t>& edgeIds) {
    shares.clear();
    shares.reserve(edgeIds.size());
    for (uint32_t ei : edgeIds) shares.emplace_back(ei, ScaledPos::zero());
}

inline std::pair<size_t, size_t> countInfFinEdges(const OgmrGraphImpl& g,
                                                  const CoreVec<uint32_t>& edgeIds) noexcept {
    size_t infCount = 0, finCount = 0;
    for (uint32_t ei : edgeIds) {
        if (isInfPositive(g.edges[ei].bandwidth)) ++infCount;
        else ++finCount;
    }
    return {infCount, finCount};
}

inline std::pair<size_t, size_t> countInfFinShares(const OgmrGraphImpl& g,
                                                   const EdgeShares& shares) noexcept {
    size_t infCount = 0, finCount = 0;
    for (const auto& [ei, s] : shares) {
        if (s.isZero()) continue;
        if (isInfPositive(g.edges[ei].bandwidth)) ++infCount;
        else ++finCount;
    }
    return {infCount, finCount};
}

inline bool isBelowQuantumCutoff(const ScaledPos& value, double qEps, const ScaledPos& refScale) noexcept {
    if (!(qEps > 0.0) || refScale.isZero()) return false;
    if (value.isZero()) return true;
    const ScaledPos cutS = ScaledPos::fromDouble(qEps) * refScale;
    return ScaledPos::cmpExact(value, cutS) < 0;
}

inline CoreVec<WeightedLocus> tokenWeightedLoci(const RuntimeToken& t, const ScaledPos& scale, AllocState a) {
    CoreVec<WeightedLocus> out{a};
    if (scale.isZero()) return out;
    if (t.lociWeights.empty()) {
        const ScaledPos w = scale * t.effectiveAmount();
        if (!w.isZero()) out.emplace_back(a, t.locus, w);
    } else {
        out.reserve(t.lociWeights.size());
        for (const auto& wl : t.lociWeights) {
            const ScaledPos w = scale * wl.weight;
            if (!w.isZero()) out.emplace_back(a, wl.locus, w);
        }
    }
    return out;
}

inline const AlignedLocusBuf& maxWeightLocusRef(const AlignedLocusBuf& fallback,
                                                const CoreVec<WeightedLocus>& entries) noexcept {
    if (entries.empty()) return fallback;
    size_t bestIdx = 0;
    ScaledPos bestW = entries[0].weight;
    for (size_t i = 1; i < entries.size(); ++i) {
        if (ScaledPos::cmpExact(entries[i].weight, bestW) > 0) {
            bestW = entries[i].weight;
            bestIdx = i;
        }
    }
    return entries[bestIdx].locus;
}

inline double scaledMergeWeightForAbi(const ScaledPos& w, int64_t maxExp, bool doRescale) noexcept {
    if (w.isZero()) return 0.0;
    if (!doRescale) return w.toDoubleSaturated();
    // C6: Overflow-free 128-bit WideExp difference (avoids -INT64_MIN and w.exp2 + shift signed UB).
    const auto diff = ScaledPos::WideExp::sub(
        ScaledPos::WideExp::fromI64(w.exp2),
        ScaledPos::WideExp::fromI64(maxExp));
    int64_t clampedExp = 0;
    const int rng = ScaledPos::WideExp::toI64Range(diff, clampedExp);
    if (rng < 0 || clampedExp < -1200) return 0.0;
    if (rng > 0 || clampedExp > 1200) return std::numeric_limits<double>::max();
    return ScaledPos{w.hi, w.lo, w.lo2, clampedExp, false}.toDoubleSaturated();
}

// Pre-reserve IntBufState spare slots and existing buffer capacity so addToIntBufNoMerge is strictly noexcept.
inline void reserveIntBuffers(OgmrExecutionImpl& exec, CoreVec<IntBufState>& spares,
                              const CoreVec<uint32_t>& edgeIds, uint32_t m, size_t additions = 1) {
    for (uint32_t ei : edgeIds) {
        const auto& ce = exec.graph->edges[ei];
        if (isInfPositive(ce.bandwidth)) continue;
        bool exists = false;
        for (auto& ib : exec.intBufs) {
            if (ib.edgeId == ce.edgeId && ib.measureIdx == m) {
                exists = true;
                const size_t nextArr = checkedAddSize(ib.arrivals.size(), additions);
                growReserve(ib.pendingLoci, checkedAddSize(ib.pendingLoci.size(), checkedAddSize(additions, 1u)));
                growReserve(ib.arrivals, nextArr);
                const size_t scratchNeed = checkedAddSize(nextArr, 2u);
                ensureScratchSize(exec.scratchScaledPos, scratchNeed);
                ensureScratchSize(exec.scratchPairs, scratchNeed);
                break;
            }
        }
        if (!exists) {
            bool haveSpare = false;
            for (const auto& sp : spares) {
                if (sp.edgeId == ce.edgeId) { haveSpare = true; break; }
            }
            if (!haveSpare) {
                IntBufState sp(exec.alloc);
                sp.edgeId = ce.edgeId;
                sp.pendingLoci.reserve(additions);
                sp.arrivals.reserve(additions);
                const size_t scratchNeed = checkedAddSize(additions, 2u);
                ensureScratchSize(exec.scratchScaledPos, scratchNeed);
                ensureScratchSize(exec.scratchPairs, scratchNeed);
                spares.push_back(std::move(sp));
            }
        }
    }
}

/* ========================================================================= */
/* Piecewise Pipe Support (1:1 IEEE-754 Mirror of Step.lean `pipeSupport`)   */
/* ========================================================================= */

struct PipePiece {
    ScaledPos remDt     = ScaledPos::zero();
    ScaledPos spanDt    = ScaledPos::zero();
    ScaledPos amount    = ScaledPos::zero();
    ScaledPos spanDtNum = ScaledPos::zero(); // V41-R1: exact deferred rational span (dq / bw) on unmerged finite drain
    ScaledPos spanDtDen = ScaledPos::one();
    ScaledPos rateNum   = ScaledPos::zero(); // V42-B1: immutable exact rational flow rate (rateNum / rateDen)
    ScaledPos rateDen   = ScaledPos::one();
};

inline void joinPipePieces(CoreVec<PipePiece>& pieces, const ScaledPos& remS,
                           const ScaledPos& spanS, const ScaledPos& amt,
                           const ScaledPos& spanNum = ScaledPos::zero(),
                           const ScaledPos& spanDen = ScaledPos::one(),
                           const ScaledPos& rateNum = ScaledPos::zero(),
                           const ScaledPos& rateDen = ScaledPos::one()) {
    if (amt.isZero() || spanS.isZero()) return;
    if (!pieces.empty()) {
        auto& prev = pieces.back();
        const ScaledPos prevEndS = prev.remDt.sub(prev.spanDt).value_or(ScaledPos::zero());
        // C3: Match exact Step.lean:151-160 cross-product rate equality within 106-bit representation rounding
        // (2^-92 ~= 2e-28, > 39 bits tighter than binary64 ULP 2^-53 and 51 bits tighter than C3's 2^-41),
        // merging identical non-dyadic rates (e.g. 1/3) while NEVER coalescing distinguishable binary64 rates!
        const double kRateTol = std::ldexp(1.0, -92);
        if (ScaledPos::cmpRel(prevEndS, remS, kRateTol) == 0 &&
            ScaledPos::cmpRel(prev.amount * spanS, amt * prev.spanDt, kRateTol) == 0) {
            const ScaledPos endCur = remS.sub(spanS).value_or(ScaledPos::zero());
            prev.spanDt = prev.remDt.sub(endCur).value_or(prev.spanDt + spanS);
            prev.amount = prev.amount + amt;
            prev.spanDtNum = ScaledPos::zero();
            prev.spanDtDen = ScaledPos::one();
            if (ScaledPos::cmpExact(prev.rateNum, rateNum) != 0 ||
                ScaledPos::cmpExact(prev.rateDen, rateDen) != 0) {
                prev.rateNum = ScaledPos::zero();
                prev.rateDen = ScaledPos::one();
            }
            return;
        }
    }
    pieces.push_back(PipePiece{remS, spanS, amt, spanNum, spanDen, rateNum, rateDen});
}

inline ScaledPos mulDivDownExact(const ScaledPos& a, const ScaledPos& num, const ScaledPos& den) noexcept {
    if (a.isZero() || num.isZero()) return ScaledPos::zero();
    if (den.isOneExact()) return a.mulDown(num);
    ScaledPos::ShewchukPosAcc prod{};
    prod.addExactProd(a, num);
    return prod.finishDivDown(den);
}

inline CoreVec<PipePiece> pipeSupport(const CoreVec<IntArrival>& history, const ScaledPos& q,
                                      const ScaledPos& dtS, double bandwidth,
                                      bool* outAllDrained = nullptr,
                                      std::pair<ScaledPos, ScaledPos>* pairScratch = nullptr,
                                      size_t pairScratchCap = 0u) {
    const AllocState a = history.allocState();
    CoreVec<PipePiece> pieces(a);
    if (outAllDrained) *outAllDrained = false;
    if (q.isZero() || dtS.isZero() || !(bandwidth > 0.0)) return pieces;

    const ScaledPos bwS = ScaledPos::fromDouble(bandwidth);
    const bool finite = !isInfPositive(bandwidth);

    struct GroupedSlot {
        ScaledPos remDt    = ScaledPos::zero();
        ScaledPos spanDt   = ScaledPos::zero();
        ScaledPos remDtNum = ScaledPos::zero();
        ScaledPos remDtDen = ScaledPos::one();
    };
    CoreVec<GroupedSlot> grouped(a);
    for (const auto& x : history) {
        if (x.amount.isZero()) continue;
        const bool clampedByDt = (ScaledPos::cmpExact(x.remDt, dtS) > 0);
        const ScaledPos rem  = clampedByDt ? dtS : x.remDt;
        const ScaledPos span = ScaledPos::minVal(x.spanDt, rem);
        const ScaledPos rNum = (!clampedByDt && !x.remDtDen.isOneExact() && !x.remDtNum.isZero())
            ? x.remDtNum : ScaledPos::zero();
        const ScaledPos rDen = (!clampedByDt && !x.remDtDen.isOneExact() && !x.remDtNum.isZero())
            ? x.remDtDen : ScaledPos::one();
        bool exists = false;
        for (auto& g : grouped) {
            if (ScaledPos::cmpExact(g.remDt, rem) == 0 && ScaledPos::cmpExact(g.spanDt, span) == 0) {
                if (g.remDtDen.isOneExact() && !rDen.isOneExact()) {
                    g.remDtNum = rNum;
                    g.remDtDen = rDen;
                }
                exists = true;
                break;
            }
        }
        if (!exists) grouped.push_back(GroupedSlot{rem, span, rNum, rDen});
    }

    struct TimePoint {
        ScaledPos val = ScaledPos::zero();
        ScaledPos num = ScaledPos::zero();
        ScaledPos den = ScaledPos::one();
    };
    struct ArrivalWork {
        ScaledPos remDt     = ScaledPos::zero();
        ScaledPos spanDt    = ScaledPos::zero();
        ScaledPos endT      = ScaledPos::zero();
        ScaledPos effLen    = ScaledPos::zero();
        ScaledPos amount    = ScaledPos::zero();
        ScaledPos remAmt    = ScaledPos::zero();
        ScaledPos remDtNum  = ScaledPos::zero();
        ScaledPos remDtDen  = ScaledPos::one();
        bool      isInstant = false;
    };

    CoreVec<ArrivalWork> arrivals(a);
    CoreVec<TimePoint> times(a);
    ScaledPos incomingSum = ScaledPos::zero();
    size_t maxArrIdx = SIZE_MAX;
    ScaledPos maxArrAmt = ScaledPos::zero();
    for (const auto& g : grouped) {
        // V3-B1: Unlimited zero-heap common-denominator sum over all history entries in this (remDt, spanDt) slot.
        const ScaledPos effAmt = sumDeferredGroups(history.size(), [&](size_t i) noexcept -> std::pair<ScaledPos, ScaledPos> {
            const auto& x = history[i];
            if (x.amount.isZero()) return {ScaledPos::zero(), ScaledPos::one()};
            const ScaledPos rem  = ScaledPos::minVal(x.remDt, dtS);
            const ScaledPos span = ScaledPos::minVal(x.spanDt, rem);
            if (ScaledPos::cmpExact(g.remDt, rem) == 0 && ScaledPos::cmpExact(g.spanDt, span) == 0) {
                return {x.amount, x.amountDenom};
            }
            return {ScaledPos::zero(), ScaledPos::one()};
        }, pairScratch, pairScratchCap);
        if (effAmt.isZero()) continue;
        incomingSum = incomingSum + effAmt;
        const ScaledPos rem  = g.remDt;
        const ScaledPos span = g.spanDt;
        const ScaledPos endT = rem.sub(span).value_or(ScaledPos::zero());
        const ScaledPos effL = rem.sub(endT).value_or(ScaledPos::zero());
        if (!rem.isZero()) {
            times.push_back(TimePoint{rem, g.remDtNum, g.remDtDen});
        }
        if (!endT.isZero()) {
            const bool sameAsRem = (ScaledPos::cmpExact(endT, rem) == 0);
            times.push_back(TimePoint{endT, sameAsRem ? g.remDtNum : ScaledPos::zero(),
                                      sameAsRem ? g.remDtDen : ScaledPos::one()});
        }
        if (ScaledPos::cmpExact(effAmt, maxArrAmt) > 0) {
            maxArrAmt = effAmt;
            maxArrIdx = arrivals.size();
        }
        arrivals.push_back(ArrivalWork{rem, span, endT, effL, effAmt, effAmt, g.remDtNum, g.remDtDen, false});
    }
    const ScaledPos carry = q.sub(incomingSum).value_or(ScaledPos::zero());
    const ScaledPos carryEps = ScaledPos::fromDouble(std::ldexp(1.0, -100)) * q;
    if (arrivals.empty()) {
        times.push_back(TimePoint{dtS, ScaledPos::zero(), ScaledPos::one()});
        arrivals.push_back(ArrivalWork{dtS, ScaledPos::zero(), dtS, ScaledPos::zero(), q, q,
                                       ScaledPos::zero(), ScaledPos::one(), true});
    } else if (ScaledPos::cmpExact(carry, carryEps) > 0) {
        times.push_back(TimePoint{dtS, ScaledPos::zero(), ScaledPos::one()});
        arrivals.push_back(ArrivalWork{dtS, ScaledPos::zero(), dtS, ScaledPos::zero(), carry, carry,
                                       ScaledPos::zero(), ScaledPos::one(), true});
    } else if (!carry.isZero() && maxArrIdx < arrivals.size()) {
        if (arrivals.size() == 1u) {
            arrivals[0].amount = q;
            arrivals[0].remAmt = q;
        } else {
            arrivals[maxArrIdx].amount = arrivals[maxArrIdx].amount + carry;
            arrivals[maxArrIdx].remAmt = arrivals[maxArrIdx].remAmt + carry;
        }
    }
    if (times.empty()) return pieces;

    // H29 + H35 + C2 + V39-R1: Single-arrival exact zero-subtraction fast path with deferred rational
    // capacity cancellation and certified upward causal duration.
    if (arrivals.size() == 1u) {
        const auto& x = arrivals[0];
        if (x.remDt.isZero() || x.amount.isZero()) return pieces;
        if (!finite) {
            const ScaledPos dur = !x.spanDt.isZero() ? ScaledPos::minVal(x.spanDt, x.remDt) : x.remDt;
            joinPipePieces(pieces, x.remDt, dur, x.amount);
            if (outAllDrained) *outAllDrained = true;
            return pieces;
        }
        const ScaledPos maxCap = (!x.remDtDen.isOneExact() && !x.remDtNum.isZero())
            ? mulDivDownExact(bwS, x.remDtNum, x.remDtDen)
            : bwS.mulDown(x.remDt);
        const ScaledPos dq = ScaledPos::minVal(x.amount, maxCap);
        if (dq.isZero()) return pieces;
        if (outAllDrained) *outAllDrained = (ScaledPos::cmpExact(x.amount, maxCap) <= 0);
        if (x.spanDt.isZero()) {
            const bool earlyFin = (ScaledPos::cmpExact(x.amount, maxCap) < 0);
            const ScaledPos dur = earlyFin ? ScaledPos::minVal(x.remDt, dq.divUp(bwS)) : x.remDt;
            joinPipePieces(pieces, x.remDt, dur, dq,
                           earlyFin ? dq : (!x.remDtDen.isOneExact() ? x.remDtNum : ScaledPos::zero()),
                           earlyFin ? bwS : (!x.remDtDen.isOneExact() ? x.remDtDen : ScaledPos::one()),
                           bwS, ScaledPos::one());
        } else {
            const ScaledPos spanCap = (ScaledPos::cmpExact(x.spanDt, x.remDt) == 0 && !x.remDtDen.isOneExact() && !x.remDtNum.isZero())
                ? maxCap : bwS.mulDown(x.spanDt);
            if (ScaledPos::cmpExact(x.amount, spanCap) <= 0) {
                const bool exactSpan = (ScaledPos::cmpExact(x.spanDt, x.remDt) == 0 && !x.remDtDen.isOneExact() && !x.remDtNum.isZero());
                joinPipePieces(pieces, x.remDt, x.spanDt, x.amount,
                               exactSpan ? x.remDtNum : ScaledPos::zero(),
                               exactSpan ? x.remDtDen : ScaledPos::one(),
                               exactSpan ? ScaledPos::zero() : x.amount,
                               exactSpan ? ScaledPos::one() : x.spanDt);
            } else {
                const bool earlyFin = (ScaledPos::cmpExact(x.amount, maxCap) < 0);
                const ScaledPos dur = earlyFin ? ScaledPos::minVal(x.remDt, dq.divUp(bwS)) : x.remDt;
                joinPipePieces(pieces, x.remDt, dur, dq,
                               earlyFin ? dq : (!x.remDtDen.isOneExact() ? x.remDtNum : ScaledPos::zero()),
                               earlyFin ? bwS : (!x.remDtDen.isOneExact() ? x.remDtDen : ScaledPos::one()),
                               bwS, ScaledPos::one());
            }
        }
        return pieces;
    }

    std::sort(times.begin(), times.end(), [](const TimePoint& x, const TimePoint& y) noexcept {
        return ScaledPos::cmpExact(x.val, y.val) > 0;
    });
    // B3: Exact 106-bit endpoint deduplication (zero artificial dedupTol!) preserves every distinct
    // representable arrival interval across the full 106-bit contract (including shift 104 and shift 96 dt=256).
    CoreVec<TimePoint> uniqTimes(a);
    uniqTimes.reserve(times.size() + 1);
    for (const auto& t : times) {
        if (uniqTimes.empty() || ScaledPos::cmpExact(uniqTimes.back().val, t.val) > 0) {
            uniqTimes.push_back(t);
        } else if (uniqTimes.back().den.isOneExact() && !t.den.isOneExact()) {
            uniqTimes.back().num = t.num;
            uniqTimes.back().den = t.den;
        }
    }
    uniqTimes.push_back(TimePoint{ScaledPos::zero(), ScaledPos::zero(), ScaledPos::one()});

    for (auto& x : arrivals) {
        x.isInstant = x.spanDt.isZero() || x.effLen.isZero();
    }

    // V42-B1: General exact rational interval capacity `floor(bwS * (hi - lo))` supporting ANY
    // rational endpoints `hi = a/b`, `lo = c/d` (equal denoms, power-of-2 scaled denoms, unit-vs-rational,
    // AND general distinct denominators via exact 48-limb cross-product `a*d - c*b` over `b*d`)!
    auto computeIntervalCap = [&](const TimePoint& hi, const TimePoint& lo, const ScaledPos& width) noexcept -> ScaledPos {
        if (!finite) return ScaledPos::inf();
        const bool hiRat = !hi.den.isOneExact() && !hi.num.isZero();
        const bool loRat = !lo.den.isOneExact() && !lo.num.isZero();
        if (hiRat || loRat) {
            const ScaledPos aVal = hiRat ? hi.num : hi.val;
            const ScaledPos bDen = hiRat ? hi.den : ScaledPos::one();
            const ScaledPos cVal = loRat ? lo.num : lo.val;
            const ScaledPos dDen = loRat ? lo.den : ScaledPos::one();
            if (cVal.isZero()) {
                return mulDivDownExact(bwS, aVal, bDen);
            }
            // Fast path 1: equal denominators (no squaring)
            if (ScaledPos::cmpExact(bDen, dDen) == 0) {
                ScaledPos::ShewchukPosAcc diffAcc{};
                diffAcc.add(aVal);
                diffAcc.sub(cVal);
                if (diffAcc.isNonNegativeCertified()) {
                    const ScaledPos diff = diffAcc.finishDown();
                    ScaledPos::ShewchukPosAcc chk = diffAcc;
                    chk.sub(diff);
                    if (chk.isExactZero()) return mulDivDownExact(bwS, diff, bDen);
                }
            }
            // Fast path 2: same significand differing only by power-of-2 exponent (e.g. 3/4 vs 3/8)
            if (bDen.hi == dDen.hi && bDen.lo == dDen.lo && bDen.lo2 == dDen.lo2 &&
                !bDen.isInf && !dDen.isInf) {
                const int64_t sh = bDen.exp2 - dDen.exp2;
                if (sh >= -500 && sh <= 500) {
                    const ScaledPos commonDen = (sh >= 0) ? bDen : dDen;
                    const ScaledPos aSc = (sh >= 0) ? aVal : ScaledPos{aVal.hi, aVal.lo, aVal.lo2, aVal.exp2 - sh, false};
                    const ScaledPos cSc = (sh >= 0) ? ScaledPos{cVal.hi, cVal.lo, cVal.lo2, cVal.exp2 + sh, false} : cVal;
                    ScaledPos::ShewchukPosAcc diffAcc{};
                    diffAcc.add(aSc);
                    diffAcc.sub(cSc);
                    if (diffAcc.isNonNegativeCertified()) {
                        const ScaledPos diff = diffAcc.finishDown();
                        ScaledPos::ShewchukPosAcc chk = diffAcc;
                        chk.sub(diff);
                        if (chk.isExactZero()) return mulDivDownExact(bwS, diff, commonDen);
                    }
                }
            }
            // General path: exact `(a * d - c * b) / (b * d)` in 48-limb ShewchukPosAcc!
            const ScaledPos denDn = bDen.mulDown(dDen);
            const ScaledPos denUp = bDen.mulUp(dDen);
            if (!denDn.isZero() && ScaledPos::cmpExact(denDn, denUp) == 0) {
                ScaledPos::ShewchukPosAcc diffAcc{};
                diffAcc.addExactProd(aVal, dDen);
                diffAcc.subExactProd(cVal, bDen);
                if (diffAcc.isNonNegativeCertified()) {
                    const ScaledPos diff = diffAcc.finishDown();
                    ScaledPos::ShewchukPosAcc chk = diffAcc;
                    chk.sub(diff);
                    if (chk.isExactZero()) return mulDivDownExact(bwS, diff, denDn);
                }
            }
        }
        return bwS.mulDown(width);
    };

    // V42-B1: 48-limb exact backlog tracking + continuously-backlogged run accumulation!
    // When a finite pipe stays continuously backlogged across consecutive sub-intervals `[r_0, r_1, ..., r_k]`,
    // cumulative drained output is computed directly against the exact rational endpoints `(r_0, r_k)`
    // (`computeIntervalCap(runStartPt, sPt)`), eliminating multi-interval floor accumulation across 20+ pulses!
    ScaledPos::ShewchukPosAcc backlogAcc{};
    bool inBacklogRun = false;
    TimePoint runStartPt{};
    ScaledPos runEmitted = ScaledPos::zero();
    size_t runPieceIdx = SIZE_MAX;

    for (size_t j = 1; j < uniqTimes.size(); ++j) {
        const TimePoint& rPt = uniqTimes[j - 1];
        const TimePoint& sPt = uniqTimes[j];
        const ScaledPos r = rPt.val;
        const ScaledPos stop = sPt.val;
        const ScaledPos width = r.sub(stop).value_or(ScaledPos::zero());
        if (width.isZero()) continue;

        ScaledPos::ShewchukPosAcc inflowAcc{};
        ScaledPos subUlpSpan = ScaledPos::zero();
        for (auto& x : arrivals) {
            if (x.remAmt.isZero() || x.remDt.isZero()) continue;
            if (x.isInstant) {
                if (ScaledPos::cmpExact(r, x.remDt) == 0) {
                    if (!finite && !x.spanDt.isZero()) {
                        joinPipePieces(pieces, x.remDt, ScaledPos::minVal(x.spanDt, width), x.remAmt);
                        x.remAmt = ScaledPos::zero();
                    } else {
                        if (!x.spanDt.isZero()) {
                            subUlpSpan = ScaledPos::maxVal(subUlpSpan, ScaledPos::minVal(x.spanDt, width));
                        }
                        backlogAcc.add(x.remAmt);
                        x.remAmt = ScaledPos::zero();
                    }
                }
            } else if (ScaledPos::cmpExact(r, x.remDt) <= 0 &&
                       ScaledPos::cmpExact(x.endT, stop) <= 0) {
                if (ScaledPos::cmpExact(stop, x.endT) <= 0) {
                    inflowAcc.add(x.remAmt);
                    x.remAmt = ScaledPos::zero();
                } else {
                    const ScaledPos remEffLen = r.sub(x.endT).value_or(ScaledPos::zero());
                    const auto [contrib, nextRem] = !remEffLen.isZero()
                        ? exactScaledSplitRatio(x.remAmt, width, remEffLen)
                        : std::make_pair(x.remAmt, ScaledPos::zero());
                    inflowAcc.add(contrib);
                    x.remAmt = nextRem;
                }
            }
        }
        const ScaledPos backlog = backlogAcc.finishDown();
        const ScaledPos inflow  = inflowAcc.finishDown();
        ScaledPos::ShewchukPosAcc availAcc = backlogAcc;
        if (!inflow.isZero()) availAcc.add(inflow);
        const ScaledPos avail = availAcc.finishDown();
        if (avail.isZero()) {
            inBacklogRun = false;
            continue;
        }

        if (!finite) {
            inBacklogRun = false;
            joinPipePieces(pieces, r, width, avail);
            backlogAcc.clear();
            continue;
        }

        if (inBacklogRun) {
            const ScaledPos runSpan = runStartPt.val.sub(stop).value_or(ScaledPos::zero());
            ScaledPos cumCap = computeIntervalCap(runStartPt, sPt, runSpan);
            if (ScaledPos::cmpExact(cumCap, runEmitted) < 0) cumCap = runEmitted;
            const ScaledPos stepCap = cumCap.sub(runEmitted).value_or(ScaledPos::zero());
            ScaledPos::ShewchukPosAcc remAcc = availAcc;
            remAcc.sub(stepCap);
            if (remAcc.isNonNegativeCertified()) {
                // Still continuously backlogged at `sPt`: update single run piece directly to exact `cumCap`!
                auto& rp = pieces[runPieceIdx];
                rp.spanDt = runSpan;
                rp.amount = cumCap;
                rp.rateNum = bwS;
                rp.rateDen = ScaledPos::one();
                if (stop.isZero() && !runStartPt.den.isOneExact() && !runStartPt.num.isZero()) {
                    rp.spanDtNum = runStartPt.num;
                    rp.spanDtDen = runStartPt.den;
                } else {
                    rp.spanDtNum = ScaledPos::zero();
                    rp.spanDtDen = ScaledPos::one();
                }
                runEmitted = cumCap;
                backlogAcc = remAcc;
                continue;
            }
            // Drains during `[rPt, sPt]`! End the continuously-backlogged run cleanly.
            inBacklogRun = false;
            if (inflow.isZero()) {
                // Pure backlog drain at constant rate `bwS`: extend `pieces[runPieceIdx]` cleanly!
                const ScaledPos totalRunAmt = runEmitted + avail;
                const ScaledPos divDur = totalRunAmt.divUp(bwS);
                const ScaledPos maxSpan = runStartPt.val.sub(stop).value_or(ScaledPos::zero());
                const bool exactBwSpan = (ScaledPos::cmpExact(divDur, maxSpan) <= 0);
                auto& rp = pieces[runPieceIdx];
                rp.amount = totalRunAmt;
                rp.spanDt = ScaledPos::maxVal(rp.spanDt, ScaledPos::minVal(divDur, maxSpan));
                rp.spanDtNum = exactBwSpan ? totalRunAmt : ScaledPos::zero();
                rp.spanDtDen = exactBwSpan ? bwS : ScaledPos::one();
                rp.rateNum = bwS;
                rp.rateDen = ScaledPos::one();
                backlogAcc.clear();
                continue;
            }
            // Mixed backlog + inflow draining mid-interval: fall through to standard split below.
        }

        const ScaledPos cap = computeIntervalCap(rPt, sPt, width);
        ScaledPos::ShewchukPosAcc remAcc = availAcc;
        remAcc.sub(cap);
        const bool drains = !remAcc.isNonNegativeCertified();
        const ScaledPos dq = drains ? avail : cap;
        if (!drains) {
            // Starts a new continuously-backlogged run at constant rate `bwS`!
            const bool exactEndSpan = stop.isZero() && !rPt.den.isOneExact() && !rPt.num.isZero();
            pieces.push_back(PipePiece{
                r, width, cap,
                exactEndSpan ? rPt.num : ScaledPos::zero(),
                exactEndSpan ? rPt.den : ScaledPos::one(),
                bwS, ScaledPos::one()
            });
            inBacklogRun = true;
            runStartPt = rPt;
            runEmitted = cap;
            runPieceIdx = pieces.size() - 1u;
            backlogAcc = remAcc;
        } else if (!inflow.isZero() && !backlog.isZero()) {
            const ScaledPos inRate = inflow.divUp(width);
            const auto rdOpt = bwS.sub(inRate);
            if (rdOpt && !rdOpt->isZero()) {
                const ScaledPos drain = ScaledPos::minVal(backlog.divUp(*rdOpt), width);
                const ScaledPos first = ScaledPos::minVal(dq, bwS.mulDown(drain));
                joinPipePieces(pieces, r, drain, first, ScaledPos::zero(), ScaledPos::one(), bwS, ScaledPos::one());
                joinPipePieces(pieces, r.sub(drain).value_or(ScaledPos::zero()),
                               width.sub(drain).value_or(ScaledPos::zero()),
                               dq.sub(first).value_or(ScaledPos::zero()));
            } else {
                joinPipePieces(pieces, r, width, dq);
            }
            backlogAcc.clear();
        } else if (inflow.isZero()) {
            const ScaledPos divDur = dq.divUp(bwS);
            const bool exactBwSpan = (ScaledPos::cmpExact(divDur, width) <= 0 &&
                                      ScaledPos::cmpExact(subUlpSpan, divDur) <= 0);
            const ScaledPos dur = ScaledPos::maxVal(subUlpSpan, ScaledPos::minVal(divDur, width));
            joinPipePieces(pieces, r, dur, dq,
                           exactBwSpan ? dq : ScaledPos::zero(),
                           exactBwSpan ? bwS : ScaledPos::one(),
                           bwS, ScaledPos::one());
            backlogAcc.clear();
        } else {
            joinPipePieces(pieces, r, width, dq, ScaledPos::zero(), ScaledPos::one(), dq, width);
            backlogAcc.clear();
        }
    }

    bool allDrained = backlogAcc.finishDown().isZero();
    if (allDrained) {
        for (const auto& x : arrivals) {
            if (!x.remAmt.isZero()) { allDrained = false; break; }
        }
    }
    if (outAllDrained) *outAllDrained = allDrained;
    if (allDrained && !pieces.empty() && (!finite || ScaledPos::cmpExact(q, bwS.mulDown(dtS)) <= 0)) {
        ScaledPos sumP = ScaledPos::zero();
        for (size_t i = 0; i < pieces.size(); ++i) {
            sumP = sumP + pieces[i].amount;
        }
        const ScaledPos def = q.sub(sumP).value_or(ScaledPos::zero());
        const ScaledPos maxRepair = ScaledPos::fromDouble(1e-24 * static_cast<double>(pieces.size())) * q;
        if (!def.isZero() && ScaledPos::cmpExact(def, maxRepair) <= 0) {
            // C2: Only the causally final piece (strictly after all arrivals) may receive `def`,
            // preserving causal arrival ordering and finite-pipe bandwidth/duration bounds.
            const size_t targetIdx = pieces.size() - 1u;
            if (finite) {
                const ScaledPos finalSlot = pieces[targetIdx].remDt;
                const ScaledPos finalAmt = pieces[targetIdx].amount + def;
                if (ScaledPos::cmpExact(finalAmt, bwS.mulDown(finalSlot)) <= 0) {
                    pieces[targetIdx].amount = finalAmt;
                    pieces[targetIdx].spanDtNum = ScaledPos::zero();
                    pieces[targetIdx].spanDtDen = ScaledPos::one();
                    pieces[targetIdx].rateNum = ScaledPos::zero();
                    pieces[targetIdx].rateDen = ScaledPos::one();
                    const ScaledPos minDur = ScaledPos::minVal(finalSlot, finalAmt.divUp(bwS));
                    if (ScaledPos::cmpExact(pieces[targetIdx].spanDt, minDur) < 0) {
                        pieces[targetIdx].spanDt = minDur;
                    }
                }
            } else {
                pieces[targetIdx].amount = pieces[targetIdx].amount + def;
                pieces[targetIdx].spanDtNum = ScaledPos::zero();
                pieces[targetIdx].spanDtDen = ScaledPos::one();
                pieces[targetIdx].rateNum = ScaledPos::zero();
                pieces[targetIdx].rateDen = ScaledPos::one();
            }
        }
    }
    return pieces;
}

inline ScaledPos boundPieces(CoreVec<PipePiece>& pieces, const ScaledPos& limit) noexcept {
    ScaledPos left = limit;
    ScaledPos total = ScaledPos::zero();
    size_t n = 0;
    for (auto& p : pieces) {
        if (left.isZero()) break;
        if (ScaledPos::cmpExact(p.amount, left) > 0) {
            const ScaledPos ratio = ScaledPos::minVal(left / p.amount, ScaledPos::one());
            p.spanDt = ScaledPos::minVal(p.spanDt * ratio, p.spanDt);
            p.amount = left;
            p.spanDtNum = ScaledPos::zero();
            p.spanDtDen = ScaledPos::one();
            p.rateNum = ScaledPos::zero();
            p.rateDen = ScaledPos::one();
        }
        total = total + p.amount;
        left = left.sub(p.amount).value_or(ScaledPos::zero());
        ++n;
    }
    while (pieces.size() > n) pieces.pop_back();
    if (ScaledPos::cmpExact(total, limit) > 0) total = limit;
    return total;
}

} // namespace

/* ========================================================================= */
/* Public Scoped Callback Mutators & Execution Release Firewall              */
/* ========================================================================= */

const OgmrContextImpl* swapActiveCallbackContext(const OgmrContextImpl* next) noexcept {
    const OgmrContextImpl* prev = g_activeCallbackContext;
    g_activeCallbackContext = next;
    return prev;
}

OgmrStatus scopedChannelOpenSetBandwidth(OgmrChannelOpenContext ctx, double bandwidth) noexcept {
    ActiveOpenFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveOpenFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    frame->state.bandwidth = bandwidth;
    return OGMR_STATUS_OK;
}

OgmrStatus scopedChannelOpenSetOutLocus(OgmrChannelOpenContext ctx, OgmrBytesView outLocus) noexcept {
    ActiveOpenFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveOpenFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    if (!isValidBytesView(outLocus)) return OGMR_STATUS_INVALID_ARGUMENT;
    SuspendFlagGuard sg(frame->suspended);
    try {
        frame->state.newOutLocus.assign(outLocus);
        frame->state.hasNewOutLocus = true;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

OgmrStatus scopedChannelOpenClose(OgmrChannelOpenContext ctx) noexcept {
    ActiveOpenFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveOpenFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    frame->state.shouldClose = true;
    return OGMR_STATUS_OK;
}

OgmrStatus scopedInChannelSupply(OgmrInChannelContext ctx, double amount) noexcept {
    ActiveInFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveInFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    frame->state.supply = amount;
    return OGMR_STATUS_OK;
}

OgmrStatus scopedInChannelSetOutLocus(OgmrInChannelContext ctx, OgmrBytesView outLocus) noexcept {
    ActiveInFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveInFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    if (!isValidBytesView(outLocus)) return OGMR_STATUS_INVALID_ARGUMENT;
    SuspendFlagGuard sg(frame->suspended);
    try {
        frame->state.newOutLocus.assign(outLocus);
        frame->state.hasNewOutLocus = true;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

OgmrStatus scopedInChannelClose(OgmrInChannelContext ctx) noexcept {
    ActiveInFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveInFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    frame->state.shouldClose = true;
    return OGMR_STATUS_OK;
}

OgmrStatus scopedOutChannelConsume(OgmrOutChannelContext ctx, double amount) noexcept {
    ActiveOutFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveOutFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    frame->state.ctx.consumed = amount;
    return OGMR_STATUS_OK;
}

OgmrStatus scopedOutChannelAddMatch(OgmrOutChannelContext ctx, OgmrBytesView hitLocus, double gain) noexcept {
    ActiveOutFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveOutFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    if (!isValidBytesView(hitLocus) || !std::isfinite(gain) || gain < 0.0) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    SuspendFlagGuard sg(frame->suspended);
    try {
        auto& st = frame->state.ctx;
        if (st.matches.size() >= UINT32_MAX) return OGMR_STATUS_OUT_OF_MEMORY;
        const uint32_t slot = static_cast<uint32_t>(st.matches.size());
        MatchReportItem item(st.alloc, hitLocus, gain);
        growReserve(st.matches, static_cast<size_t>(slot) + 1u);

        if (OgmrExecutionImpl::StepMatchPrealloc* pre = frame->state.matchPre) {
            const size_t nextM = static_cast<size_t>(slot) + 1u;
            const size_t chunkFactor = pre->poolChunkFactor;
            OgmrExecutionImpl::StepMatchPrealloc::StagedSlot sm(st.alloc);
            prepareEdgeShares(sm.allocs, *pre->matchEdgeIds);
            prepareVisits(sm.zeroRejPool, checkedMulSize(pre->matchInfTokens, chunkFactor),
                          checkedAddSize(pre->chZeroRejSize, 3u));
            sm.slotSkIdx = pre->exec->internStreamKey(
                StreamKey{StreamKeyKind::MatchSlot, pre->channelId, slot, pre->skIdx});
            sm.pKeyIdx = pre->exec->internUnhandledKey(
                UnhandledKey{UnhandledKeyKind::MatchSpill, pre->nodeIdx, slot, 0u, pre->skIdx});

            growReserve(*pre->stagedMatches, nextM);
            growReserve(*pre->matchGainExp, checkedAddSize(nextM, 2u));
            growReserve(*pre->matchGainDiff, checkedAddSize(nextM, 2u));
            ensureScratchSize(pre->exec->scratchScaledPos, nextM);
            if (pre->matchInfTokens > 0u) {
                const size_t perChunkMatchInf = checkedMulSize(nextM, pre->matchInfTokens);
                const size_t totalMatchInf = checkedMulSize(perChunkMatchInf, chunkFactor);
                growReserve(*pre->allMatchToks, perChunkMatchInf);
                growReserve(pre->exec->pendingTokens, checkedAddSize(pre->basePending, totalMatchInf));
            }
            if (pre->matchFinEdges > 0u) {
                const size_t additions = checkedMulSize(nextM, chunkFactor);
                pre->exec->intBufs.reserve(checkedAddSize(pre->baseIntBufs, pre->matchFinEdges));
                for (size_t k : *pre->matchExistingBufIdx) {
                    auto& ib = pre->exec->intBufs[k];
                    const size_t nextArr = checkedAddSize(ib.arrivals.size(), additions);
                    growReserve(ib.pendingLoci, checkedAddSize(ib.pendingLoci.size(), checkedAddSize(additions, 1u)));
                    growReserve(ib.arrivals, nextArr);
                    const size_t scratchNeed = checkedAddSize(nextArr, 2u);
                    ensureScratchSize(pre->exec->scratchScaledPos, scratchNeed);
                    ensureScratchSize(pre->exec->scratchPairs, scratchNeed);
                }
                auto& spares = *pre->matchSparePools;
                growReserve(spares, pre->matchFinEdges);
                if (spares.size() < pre->matchFinEdges) {
                    spares.clear();
                    for (uint32_t ei : *pre->matchEdgeIds) {
                        const auto& edge = pre->exec->graph->edges[ei];
                        if (isInfPositive(edge.bandwidth)) continue;
                        IntBufState spare(st.alloc);
                        spare.edgeId = edge.edgeId;
                        spares.push_back(std::move(spare));
                    }
                }
                for (auto& spare : spares) {
                    growReserve(spare.pendingLoci, additions);
                    growReserve(spare.arrivals, additions);
                }
                const size_t spareScratchNeed = checkedAddSize(additions, 2u);
                ensureScratchSize(pre->exec->scratchScaledPos, spareScratchNeed);
                ensureScratchSize(pre->exec->scratchPairs, spareScratchNeed);
            }
            size_t nextNewSpills = pre->newMatchSpills;
            if (pre->matchCanSpill) {
                nextNewSpills = checkedAddSize(nextNewSpills, chunkFactor);
                pre->exec->reserveChannelSlots(checkedAddSize(pre->baseSpills, nextNewSpills));
            }

            pre->stagedMatches->push_back(std::move(sm));
            pre->newMatchSpills = nextNewSpills;
        }

        st.matches.push_back(std::move(item));
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

OgmrStatus scopedOutChannelSetOutLocus(OgmrOutChannelContext ctx, OgmrBytesView outLocus) noexcept {
    ActiveOutFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveOutFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    if (!isValidBytesView(outLocus)) return OGMR_STATUS_INVALID_ARGUMENT;
    SuspendFlagGuard sg(frame->suspended);
    try {
        auto& st = frame->state.ctx;
        st.newOutLocus.assign(outLocus);
        st.hasNewOutLocus = true;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

OgmrStatus scopedOutChannelClose(OgmrOutChannelContext ctx) noexcept {
    ActiveOutFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveOutFrame::find(ctx, frame); st != OGMR_STATUS_OK) return st;
    if (!frame->state.ctx.isPulse) {
        frame->state.ctx.shouldClose = true;
    }
    return OGMR_STATUS_OK;
}

OgmrStatus scopedLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus) noexcept {
    ActiveLocusSinkFrame* frame = nullptr;
    if (const OgmrStatus st = ActiveLocusSinkFrame::find(sink, frame); st != OGMR_STATUS_OK) return st;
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

void clearExecutionReleaseFrames(const OgmrExecutionImpl* exec) noexcept {
    for (auto* f = ActiveReleaseExecutionFrame::top; f; f = f->prev) {
        if (f->exec == exec) f->exec = nullptr;
    }
}

bool isExecutionInRelease(const OgmrExecutionImpl* exec) noexcept {
    for (ActiveReleaseExecutionFrame* f = ActiveReleaseExecutionFrame::top; f != nullptr; f = f->prev) {
        if (f->exec == exec) return true;
    }
    return false;
}

void releaseExecutionGuarded(OgmrExecutionImpl* exec) noexcept {
    if (!exec || isExecutionInRelease(exec) || exec->activeCallbackDepth > 0u) return;
    ActiveReleaseExecutionFrame relFrame(exec);
    ++exec->activeCallbackDepth;
    AllocState a = exec->alloc;
    a.destroy(exec);
}

} // namespace ogmr::detail

using namespace ogmr::detail;

/* ========================================================================= */
/* OgmrExecutionImpl Constructor & Key/Slot Infrastructure                   */
/* ========================================================================= */

OgmrExecutionImpl::OgmrExecutionImpl(AllocState a,
                                     IntrusivePtr<OgmrGraphImpl> g,
                                     IntrusivePtr<OgmrAdapterImpl> adp,
                                     const OgmrExecutionDesc* desc,
                                     OgmrStepMode validatedStepMode)
    : alloc(a),
      graph(std::move(g)),
      adapter(std::move(adp)),
      stepMode(validatedStepMode),
      sourceTag(desc ? desc->sourceTag : 0u),
      maxActivationsPerStep(graph->lexicon->context->maxActivationsPerStep),
      quantumEpsilon(graph->lexicon->context->quantumEpsilon),
      initLocus(a),
      streamKeys(a),
      unhandledKeys(a),
      streamKeyIndex(a),
      unhandledKeyIndex(a),
      openUnhandledIndex(a),
      compactSkRemap(a),
      compactUkRemap(a),
      nodeAcc(graph->nCV, ScaledPos::zero(), a),
      nodeAccExact(graph->nCV, ScaledPos::ShewchukPosAcc{}, a),
      nodeCleanAcc(graph->nCV, ScaledPos::zero(), a),
      nodeZeroRejected(graph->nCV, ZeroVisits(a), a),
      nodeHasLocus(graph->nCV, false, a),
      nodeLocus(a),
      nodeDecayedDt(graph->nCV, ScaledPos::zero(), a),
      nodeFireRemDt(graph->nCV, std::nullopt, a),
      intBufs(a),
      inChannels(a),
      outChannels(a),
      unhandledChs(a),
      pendingTokens(a),
      ledger(graph->lexicon->measures.size(), MeasureLedger{}, a),
      cancelDrainScratch(graph->lexicon->measures.size(), ScaledPos::ShewchukPosAcc{}, a),
      tickSteppedEdges(a),
      scratchScaledPos(a),
      scratchPairs(a) {
    streamKeys.push_back(StreamKey{});
    unhandledKeys.push_back(UnhandledKey{});
    streamKeyIndex.reserve(streamKeys.size(), [](uint32_t) { return 0u; });
    unhandledKeyIndex.reserve(unhandledKeys.size(), [](uint32_t) { return 0u; });
    ensureScratchSize(scratchScaledPos, graph->maxOutDegree);

    nodeLocus.reserve(graph->nCV);
    for (uint32_t i = 0; i < graph->nCV; ++i) nodeLocus.emplace_back(a);
    if (desc) initLocus.assign(desc->initialLocus);
}

uint32_t OgmrExecutionImpl::internStreamKey(StreamKey sk) {
    return internKey(streamKeys, streamKeyIndex, compactSkRemap, sk);
}

uint32_t OgmrExecutionImpl::internUnhandledKey(UnhandledKey uk) {
    return internKey(unhandledKeys, unhandledKeyIndex, compactUkRemap, uk);
}

void OgmrExecutionImpl::checkChannelIdRoom(size_t count) const {
    if (count == 0u) return;
    static_assert(sizeof(decltype(StreamKey::id)) == sizeof(OgmrChannelId),
                  "StreamKey::id must hold full 64-bit OgmrChannelId");
    constexpr uint64_t kMaxId = UINT64_MAX;
    if (nextChannelId == 0u || static_cast<uint64_t>(count - 1u) > (kMaxId - nextChannelId)) {
        throw std::bad_alloc();
    }
}

OgmrChannelId OgmrExecutionImpl::allocateChannelId() noexcept {
    assert(nextChannelId >= 1u);
    return nextChannelId++;
}

void OgmrExecutionImpl::reserveChannelSlots(size_t spills, size_t other) {
    const size_t count = checkedAddSize(spills, other);
    checkChannelIdRoom(count);
    if (spills) reserveUnhandledChannels(checkedAddSize(unhandledChs.size(), spills));
}

void OgmrExecutionImpl::reserveUnhandledChannels(size_t count) {
    openUnhandledIndex.reserve(count, [&](uint32_t i) {
        return keyHash(unhandledChs[i].measureIdx, unhandledChs[i].keyIdx);
    });
    growReserve(unhandledChs, count);
}

UnhandledChState* OgmrExecutionImpl::findOpenUnhandled(uint32_t measure, uint32_t key) noexcept {
    const auto i = openUnhandledIndex.find(keyHash(measure, key), [&](uint32_t j) {
        const auto& u = unhandledChs[j];
        return u.measureIdx == measure && u.keyIdx == key;
    });
    return i == UINT32_MAX ? nullptr : &unhandledChs[i];
}

UnhandledChState* OgmrExecutionImpl::findOpenNodeLeak(uint32_t measure, uint32_t nodeIdx) noexcept {
    const UnhandledKey k{UnhandledKeyKind::NodeLeak, nodeIdx, 0u, 0u, 0u};
    const uint32_t keyIdx = unhandledKeyIndex.find(keyHash(k), [&](uint32_t j) {
        return unhandledKeys[j] == k;
    });
    return keyIdx == UINT32_MAX ? nullptr : findOpenUnhandled(measure, keyIdx);
}

void OgmrExecutionImpl::removeOpenUnhandled(const UnhandledChState& u) noexcept {
    openUnhandledIndex.erase(u.stateIndex, [&](uint32_t i) {
        return keyHash(unhandledChs[i].measureIdx, unhandledChs[i].keyIdx);
    });
}

/* ========================================================================= */
/* Guarded Callback Dispatchers                                              */
/* ========================================================================= */

uint32_t OgmrExecutionImpl::classify(OgmrBytesView locus) {
    const auto fn = adapter->dispatch.classifyLocus;
    if (!fn) return 0;
    CallbackGuard guard(*this);
    return fn(activeUserdata, locus);
}

const OgmrOutHandler* OgmrExecutionImpl::resolveNone(uint32_t measureIdx, const AlignedLocusBuf& locus) {
    const auto tag = classify(locus.view());
    const auto* handler = adapter->dispatch.resolveOutNone(tag, graph->lexicon->measures[measureIdx].id);
    if (!handler) {
        emitDiagnostic(OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS, OGMR_CHANNEL_ID_NONE, static_cast<double>(tag), 0.0);
    }
    return handler;
}

void OgmrExecutionImpl::emitDiagnostic(OgmrDiagnosticCode code, OgmrChannelId channelId,
                                       double reported, double clamped) {
    if (!adapter->dispatch.onDiagnostic) return;
    OgmrDiagnostic diag{};
    diag.code      = code;
    diag.channelId = channelId;
    diag.reported  = reported;
    diag.clamped   = clamped;
    diag.sourceTag = sourceTag;
    CallbackGuard guard(*this);
    adapter->dispatch.onDiagnostic(activeUserdata, &diag);
}

OgmrExecutionImpl::OpenReplyLocal OgmrExecutionImpl::dispatchOpenIn(
    const OgmrInHandler& handler, OgmrChannelId channelId, uint32_t entryIndex, uint32_t entryCount,
    uint32_t measureIdx, double topoB,
    const AlignedLocusBuf& inLocus, uint32_t originNodeIdx) {
    OpenReplyLocal rep(alloc);
    if (!handler.open) return rep;

    OgmrInChannelOpenInfo info{};
    info.channelId         = channelId;
    info.entryIndex        = entryIndex;
    info.entryCount        = entryCount;
    info.measureId         = graph->lexicon->measures[measureIdx].id;
    info.topologyBandwidth = topoB;
    info.inLocus           = inLocus.view();
    info.sourceTag         = sourceTag;

    struct OriginGuard {
        uint32_t& slot;
        uint32_t prev;
        OriginGuard(uint32_t& s, uint32_t next) noexcept : slot(s), prev(s) { slot = next; }
        ~OriginGuard() noexcept { slot = prev; }
    } originGuard(activeOpenOriginNodeIdx, originNodeIdx);

    {
        ActiveOpenFrame frame(graph->lexicon->context.get(), alloc);
        {
            CallbackGuard guard(*this);
            handler.open(activeUserdata, &info, reinterpret_cast<OgmrChannelOpenContext>(frame.cookie));
        }
        rep.bandwidth      = frame.state.bandwidth;
        rep.hasNewOutLocus = frame.state.hasNewOutLocus;
        rep.shouldClose    = frame.state.shouldClose;
        if (rep.hasNewOutLocus) rep.newOutLocus = std::move(frame.state.newOutLocus);
    }
    return rep;
}

OgmrExecutionImpl::InStepReplyLocal OgmrExecutionImpl::dispatchStepIn(
    const OgmrInHandler& handler, OgmrChannelId channelId, uint32_t measureIdx, double dTau, double budget,
    const AlignedLocusBuf& inLocus, const AlignedLocusBuf& outLocus) {
    OgmrInChannelStepInfo info{};
    info.channelId = channelId;
    info.measureId = graph->lexicon->measures[measureIdx].id;
    info.dTau      = dTau;
    info.budget    = budget;
    info.inLocus   = inLocus.view();
    info.outLocus  = outLocus.view();
    info.sourceTag = sourceTag;

    InStepReplyLocal rep(alloc);
    {
        ActiveInFrame frame(graph->lexicon->context.get(), alloc);
        {
            CallbackGuard guard(*this);
            handler.step(activeUserdata, &info, reinterpret_cast<OgmrInChannelContext>(frame.cookie));
        }
        rep.supply         = frame.state.supply;
        rep.hasNewOutLocus = frame.state.hasNewOutLocus;
        rep.shouldClose    = frame.state.shouldClose;
        if (rep.hasNewOutLocus) rep.newOutLocus = std::move(frame.state.newOutLocus);
    }
    return rep;
}

void OgmrExecutionImpl::dispatchCloseIn(
    const OgmrInHandler& handler, OgmrChannelId channelId, uint32_t measureIdx, OgmrCloseReason reason,
    const AlignedLocusBuf& inLocus, const AlignedLocusBuf& outLocus) {
    if (!handler.close) return;
    OgmrInChannelCloseInfo info{};
    info.channelId = channelId;
    info.measureId = graph->lexicon->measures[measureIdx].id;
    info.reason    = reason;
    info.inLocus   = inLocus.view();
    info.outLocus  = outLocus.view();
    info.sourceTag = sourceTag;

    CallbackGuard guard(*this);
    handler.close(activeUserdata, &info);
}

OgmrExecutionImpl::OpenReplyLocal OgmrExecutionImpl::dispatchOpenOut(
    const OgmrOutHandler& handler, OgmrChannelId channelId, OgmrFlowKind flowKind, uint32_t measureIdx,
    OgmrConceptId conceptId, const CoreVec<double>* params,
    double topoB, const AlignedLocusBuf& inLocus, uint32_t originNodeIdx) {
    OgmrOutChannelOpenInfo info{};
    info.channelId         = channelId;
    info.flowKind          = flowKind;
    info.measureId         = graph->lexicon->measures[measureIdx].id;
    info.conceptId         = conceptId;
    info.paramCount        = (params && !params->empty()) ? static_cast<uint32_t>(params->size()) : 0u;
    info.params            = (params && !params->empty()) ? params->data() : nullptr;
    info.topologyBandwidth = topoB;
    info.inLocus           = inLocus.view();
    info.sourceTag         = sourceTag;

    struct OriginGuard {
        uint32_t& slot;
        uint32_t prev;
        OriginGuard(uint32_t& s, uint32_t next) noexcept : slot(s), prev(s) { slot = next; }
        ~OriginGuard() noexcept { slot = prev; }
    } originGuard(activeOpenOriginNodeIdx, originNodeIdx);

    OpenReplyLocal rep(alloc);
    {
        ActiveOpenFrame frame(graph->lexicon->context.get(), alloc);
        {
            CallbackGuard guard(*this);
            handler.open(activeUserdata, &info, reinterpret_cast<OgmrChannelOpenContext>(frame.cookie));
        }
        rep.bandwidth      = frame.state.bandwidth;
        rep.hasNewOutLocus = frame.state.hasNewOutLocus;
        rep.shouldClose    = frame.state.shouldClose;
        if (rep.hasNewOutLocus) rep.newOutLocus = std::move(frame.state.newOutLocus);
    }
    return rep;
}

OgmrExecutionImpl::OutStepReplyLocal OgmrExecutionImpl::dispatchStepPulse(
    const OgmrOutHandler& handler, OgmrChannelId channelId, uint32_t measureIdx, OgmrConceptId conceptId,
    const CoreVec<double>* params, double budget,
    const AlignedLocusBuf& inLocus, const AlignedLocusBuf& outLocus,
    StepMatchPrealloc* matchPre) {
    OgmrOutChannelPulseInfo info{};
    info.channelId  = channelId;
    info.measureId  = graph->lexicon->measures[measureIdx].id;
    info.conceptId  = conceptId;
    info.paramCount = (params && !params->empty()) ? static_cast<uint32_t>(params->size()) : 0u;
    info.params     = (params && !params->empty()) ? params->data() : nullptr;
    info.budget     = budget;
    info.inLocus    = inLocus.view();
    info.outLocus   = outLocus.view();
    info.sourceTag  = sourceTag;

    OutStepReplyLocal rep(alloc);
    {
        ActiveOutFrame frame(graph->lexicon->context.get(), alloc, /*isPulse=*/true, matchPre);
        {
            CallbackGuard guard(*this);
            handler.pulse(activeUserdata, &info, reinterpret_cast<OgmrOutChannelContext>(frame.cookie));
        }
        rep.consumed       = frame.state.ctx.consumed;
        rep.hasNewOutLocus = frame.state.ctx.hasNewOutLocus;
        rep.shouldClose    = false; // outChannelPulse close is a pure no-op; pulse always closes DEPLETED
        if (rep.hasNewOutLocus) rep.newOutLocus = std::move(frame.state.ctx.newOutLocus);
        rep.matches        = std::move(frame.state.ctx.matches);
    }
    return rep;
}

OgmrExecutionImpl::OutStepReplyLocal OgmrExecutionImpl::dispatchStepStream(
    const OgmrOutHandler& handler, OgmrChannelId channelId, uint32_t measureIdx, OgmrConceptId conceptId,
    const CoreVec<double>* params, double dTau, double budget,
    const AlignedLocusBuf& inLocus, const AlignedLocusBuf& outLocus,
    StepMatchPrealloc* matchPre) {
    OgmrOutChannelStreamInfo info{};
    info.channelId  = channelId;
    info.measureId  = graph->lexicon->measures[measureIdx].id;
    info.conceptId  = conceptId;
    info.paramCount = (params && !params->empty()) ? static_cast<uint32_t>(params->size()) : 0u;
    info.params     = (params && !params->empty()) ? params->data() : nullptr;
    info.dTau       = dTau;
    info.budget     = budget;
    info.inLocus    = inLocus.view();
    info.outLocus   = outLocus.view();
    info.sourceTag  = sourceTag;

    OutStepReplyLocal rep(alloc);
    {
        ActiveOutFrame frame(graph->lexicon->context.get(), alloc, /*isPulse=*/false, matchPre);
        {
            CallbackGuard guard(*this);
            handler.stream(activeUserdata, &info, reinterpret_cast<OgmrOutChannelContext>(frame.cookie));
        }
        rep.consumed       = frame.state.ctx.consumed;
        rep.hasNewOutLocus = frame.state.ctx.hasNewOutLocus;
        rep.shouldClose    = frame.state.ctx.shouldClose;
        if (rep.hasNewOutLocus) rep.newOutLocus = std::move(frame.state.ctx.newOutLocus);
        rep.matches        = std::move(frame.state.ctx.matches);
    }
    return rep;
}

void OgmrExecutionImpl::dispatchStepPulseNone(
    const OgmrOutHandler& handler, OgmrChannelId channelId, uint32_t measureIdx, double budget,
    const AlignedLocusBuf& locus, uint32_t originNodeIdx) {
    OgmrOutChannelPulseInfo info{};
    info.channelId  = channelId;
    info.measureId  = graph->lexicon->measures[measureIdx].id;
    info.conceptId  = OGMR_CONCEPT_ID_NONE;
    info.paramCount = 0u;
    info.params     = nullptr;
    info.budget     = budget;
    info.inLocus    = locus.view();
    info.outLocus   = locus.view();
    info.sourceTag  = sourceTag;

    struct OriginGuard {
        uint32_t& slot;
        uint32_t prev;
        OriginGuard(uint32_t& s, uint32_t next) noexcept : slot(s), prev(s) { slot = next; }
        ~OriginGuard() noexcept { slot = prev; }
    } originGuard(activeOpenOriginNodeIdx, originNodeIdx);

    CallbackGuard guard(*this);
    handler.pulse(activeUserdata, &info, nullptr);
}

void OgmrExecutionImpl::dispatchStepStreamNone(
    const OgmrOutHandler& handler, OgmrChannelId channelId, uint32_t measureIdx, double dTau, double budget,
    const AlignedLocusBuf& locus, uint32_t originNodeIdx) {
    OgmrOutChannelStreamInfo info{};
    info.channelId  = channelId;
    info.measureId  = graph->lexicon->measures[measureIdx].id;
    info.conceptId  = OGMR_CONCEPT_ID_NONE;
    info.paramCount = 0u;
    info.params     = nullptr;
    info.dTau       = dTau;
    info.budget     = budget;
    info.inLocus    = locus.view();
    info.outLocus   = locus.view();
    info.sourceTag  = sourceTag;

    struct OriginGuard {
        uint32_t& slot;
        uint32_t prev;
        OriginGuard(uint32_t& s, uint32_t next) noexcept : slot(s), prev(s) { slot = next; }
        ~OriginGuard() noexcept { slot = prev; }
    } originGuard(activeOpenOriginNodeIdx, originNodeIdx);

    CallbackGuard guard(*this);
    handler.stream(activeUserdata, &info, nullptr);
}

void OgmrExecutionImpl::dispatchCloseOut(
    const OgmrOutHandler& handler, OgmrChannelId channelId, uint32_t measureIdx, OgmrConceptId conceptId,
    OgmrCloseReason reason, const CoreVec<double>* params,
    const AlignedLocusBuf& inLocus, const AlignedLocusBuf& outLocus) {
    OgmrOutChannelCloseInfo info{};
    info.channelId  = channelId;
    info.measureId  = graph->lexicon->measures[measureIdx].id;
    info.conceptId  = conceptId;
    info.reason     = reason;
    info.paramCount = (params && !params->empty()) ? static_cast<uint32_t>(params->size()) : 0u;
    info.params     = (params && !params->empty()) ? params->data() : nullptr;
    info.inLocus    = inLocus.view();
    info.outLocus   = outLocus.view();
    info.sourceTag  = sourceTag;

    CallbackGuard guard(*this);
    handler.close(activeUserdata, &info);
}

void OgmrExecutionImpl::dispatchCancelResidual(
    uint32_t measureIdx, double amount, const AlignedLocusBuf& locus) {
    if (!adapter->dispatch.cancelResidual || !(amount > 0.0)) return;
    OgmrCancelResidualInfo info{};
    info.measureId = graph->lexicon->measures[measureIdx].id;
    info.amount    = amount;
    info.locus     = locus.view();
    info.sourceTag = sourceTag;

    CallbackGuard guard(*this);
    adapter->dispatch.cancelResidual(activeUserdata, &info);
}

void OgmrExecutionImpl::dispatchCancelResidualChunks(
    uint32_t measureIdx, ScaledPos::ShewchukPosAcc workAcc, const AlignedLocusBuf& locus) {
    if (!adapter->dispatch.cancelResidual) return;
    ScaledPos rem = workAcc.finishDown();
    if (rem.isZero()) return;

    constexpr uint32_t kMaxOverflowChunks = 16u;
    constexpr uint32_t kMaxResidualParts  = 4u;
    const ScaledPos kMinSub = ScaledPos::fromDouble(std::numeric_limits<double>::denorm_min());
    const ScaledPos kDblMax = ScaledPos::fromDouble(std::numeric_limits<double>::max());

    auto exceedsDblMax = [&](const ScaledPos::ShewchukPosAcc& acc) noexcept -> bool {
        ScaledPos::ShewchukPosAcc probe = acc;
        probe.sub(kDblMax);
        return !probe.finishDown().isZero();
    };

    uint32_t dblMaxChunks = 0u;
    bool saturated = false;
    while (exceedsDblMax(workAcc) && dblMaxChunks < kMaxOverflowChunks) {
        workAcc.sub(kDblMax);
        const ScaledPos next = workAcc.finishDown();
        dispatchCancelResidual(measureIdx, std::numeric_limits<double>::max(), locus);
        ++dblMaxChunks;
        if (ScaledPos::cmpExact(next, rem) >= 0) {
            rem = ScaledPos::zero();
            saturated = true;
            break;
        }
        rem = next;
    }
    if (dblMaxChunks >= kMaxOverflowChunks) {
        rem = ScaledPos::zero();
        saturated = true;
    }
    if (!saturated) {
        if (dblMaxChunks == 0u) {
            const double lastAmt = rem.toDoubleDown();
            if (lastAmt > 0.0 && std::isfinite(lastAmt)) {
                dispatchCancelResidual(measureIdx, lastAmt, locus);
            }
        } else {
            for (uint32_t part = 0u; part < kMaxResidualParts &&
                                     ScaledPos::cmpExact(rem, kMinSub) >= 0; ++part) {
                const double emitAmt = rem.toDoubleDown();
                if (!(emitAmt > 0.0) || !std::isfinite(emitAmt)) break;
                dispatchCancelResidual(measureIdx, emitAmt, locus);
                workAcc.sub(ScaledPos::fromDouble(emitAmt));
                rem = workAcc.finishDown();
            }
        }
    }
}

AlignedLocusBuf OgmrExecutionImpl::resolvePoolLocus(const AlignedLocusBuf& fallback,
                                                    const AlignedLocusBuf* existingLocus,
                                                    const ScaledPos& existingWeight,
                                                    const CoreVec<WeightedLocus>& incoming,
                                                    CoreVec<OgmrLocusMergeEntry>* scratchViews) {
    const bool hasExist = (existingLocus != nullptr) && !existingWeight.isZero();
    size_t posCount = hasExist ? 1u : 0u;
    const AlignedLocusBuf* firstPos = hasExist ? existingLocus : nullptr;
    const AlignedLocusBuf* bestPos  = hasExist ? existingLocus : nullptr;
    ScaledPos bestW = hasExist ? existingWeight : ScaledPos::zero();
    int64_t maxExp = hasExist ? existingWeight.exp2 : INT64_MIN;

    for (const auto& wl : incoming) {
        if (!wl.weight.isZero()) {
            ++posCount;
            if (wl.weight.exp2 > maxExp) maxExp = wl.weight.exp2;
            if (!firstPos) {
                firstPos = &wl.locus;
                bestPos  = &wl.locus;
                bestW    = wl.weight;
            } else if (ScaledPos::cmpExact(wl.weight, bestW) > 0) {
                bestW   = wl.weight;
                bestPos = &wl.locus;
            }
        }
    }
    if (posCount == 0u) return fallback;
    if (posCount == 1u) return *firstPos;
    const AlignedLocusBuf& defaultMax = bestPos ? *bestPos : fallback;
    if (!adapter->dispatch.mergeLoci && !adapter->dispatch.classifyLocus) return defaultMax;

    const bool doRescale = (maxExp > 1000 || maxExp < -900);
    OgmrLocusMergeEntry stackViews[8];
    CoreVec<OgmrLocusMergeEntry> localHeapViews{alloc};
    OgmrLocusMergeEntry* viewsPtr = stackViews;
    if (posCount > 8u) {
        CoreVec<OgmrLocusMergeEntry>& hv = scratchViews ? *scratchViews : localHeapViews;
        hv.clear();
        hv.reserve(posCount);
        if (hasExist) hv.push_back(OgmrLocusMergeEntry{existingLocus->view(), scaledMergeWeightForAbi(existingWeight, maxExp, doRescale)});
        for (const auto& wl : incoming) {
            if (!wl.weight.isZero()) hv.push_back(OgmrLocusMergeEntry{wl.locus.view(), scaledMergeWeightForAbi(wl.weight, maxExp, doRescale)});
        }
        viewsPtr = hv.data();
    } else {
        size_t k = 0;
        if (hasExist) stackViews[k++] = OgmrLocusMergeEntry{existingLocus->view(), scaledMergeWeightForAbi(existingWeight, maxExp, doRescale)};
        for (const auto& wl : incoming) {
            if (!wl.weight.isZero()) stackViews[k++] = OgmrLocusMergeEntry{wl.locus.view(), scaledMergeWeightForAbi(wl.weight, maxExp, doRescale)};
        }
    }

    return dispatchMerge(static_cast<uint32_t>(posCount), viewsPtr, defaultMax);
}

AlignedLocusBuf OgmrExecutionImpl::mergeTwoLoci(const AlignedLocusBuf& a, const ScaledPos& wa,
                                                const AlignedLocusBuf& b, const ScaledPos& wb) noexcept {
    const bool posA = !wa.isZero(), posB = !wb.isZero();
    if (!posA && !posB) return b;
    if (posA && !posB) return a;
    if (!posA && posB) return b;
    const AlignedLocusBuf& defaultMax = (ScaledPos::cmpExact(wb, wa) > 0) ? b : a;
    if (!adapter->dispatch.mergeLoci && !adapter->dispatch.classifyLocus) return defaultMax;

    const int64_t maxExp = std::max(wa.exp2, wb.exp2);
    const bool doRescale = (maxExp > 1000 || maxExp < -900);
    OgmrLocusMergeEntry views[2] = {
        OgmrLocusMergeEntry{a.view(), scaledMergeWeightForAbi(wa, maxExp, doRescale)},
        OgmrLocusMergeEntry{b.view(), scaledMergeWeightForAbi(wb, maxExp, doRescale)}
    };
    return dispatchMerge(2u, views, defaultMax);
}

AlignedLocusBuf OgmrExecutionImpl::dispatchMerge(uint32_t count, const OgmrLocusMergeEntry* entries,
                                                const AlignedLocusBuf& defaultMax) {
    const auto& dispatch = adapter->dispatch;
    auto fn = dispatch.mergeLoci;
    if (dispatch.classifyLocus && count >= 2u) {
        const auto first = classify(entries[0].locus);
        bool uniform = first != 0;
        for (uint32_t i = 1; i < count; ++i) {
            if (classify(entries[i].locus) != first) uniform = false;
        }
        if (uniform) {
            if (auto* overrideFn = dispatch.merges.find({0, 0, first})) fn = *overrideFn;
        }
    }
    if (!fn) return defaultMax;
    ActiveLocusSinkFrame frame(graph->lexicon->context.get(), alloc);
    OgmrBool accepted = OGMR_FALSE;
    {
        CallbackGuard guard(*this);
        accepted = fn(activeUserdata, count, entries, reinterpret_cast<OgmrLocusSink>(frame.cookie));
    }
    if (accepted != OGMR_FALSE && frame.state.hasWritten) return std::move(frame.state.written);
    return defaultMax;
}

/* ========================================================================= */
/* Core Invariant-Preserving Primitives (1:1 Mirror of Step.lean)            */
/* ========================================================================= */

bool OgmrExecutionImpl::needsNewUnhandledSlot(uint32_t measureIdx, const ScaledPos& bound,
                                              std::optional<uint32_t> key) const noexcept {
    if (bound.isZero()) return false;
    if (key) {
        const auto i = openUnhandledIndex.find(keyHash(measureIdx, *key), [&](uint32_t j) {
            const auto& u = unhandledChs[j];
            return u.measureIdx == measureIdx && u.keyIdx == *key;
        });
        if (i != UINT32_MAX) return false;
    }
    return true;
}

void OgmrExecutionImpl::emitUnhandled(uint32_t measureIdx, const ScaledPos& dTau, const ScaledPos& amt,
                                      const AlignedLocusBuf& locus,
                                      std::optional<uint32_t> persistKeyIdx,
                                      uint32_t originNodeIdx,
                                      const ScaledPos* diffOld,
                                      const ScaledPos* diffAdd,
                                      const ScaledPos* diffNew) noexcept {
    if (amt.isZero()) return;
    ledger[measureIdx].unhandled = ledger[measureIdx].unhandled + amt;
    const ScaledPos cleanDtS = dTau;

    if (!persistKeyIdx) {
        const OgmrChannelId cid = allocateChannelId();
        // Resolve once per logical payout, before binary64 chunking. The
        // entire amount is already in the dissipation ledger.
        const auto* handler = resolveNone(measureIdx, locus);
        if (!handler) return;
        constexpr uint32_t kMaxOverflowChunks = 16u;
        constexpr uint32_t kMaxResidualParts  = 4u;
        const ScaledPos kMinSub = ScaledPos::fromDouble(std::numeric_limits<double>::denorm_min());
        const ScaledPos kDblMax = ScaledPos::fromDouble(std::numeric_limits<double>::max());
        ScaledPos rem = amt;
        uint32_t dblMaxChunks = 0u;
        bool saturated = false;
        while (ScaledPos::cmpExact(rem, kDblMax) > 0 && dblMaxChunks < kMaxOverflowChunks) {
            const ScaledPos next = rem.sub(kDblMax).value_or(ScaledPos::zero());
            dispatchStepPulseNone(*handler, cid, measureIdx, std::numeric_limits<double>::max(), locus, originNodeIdx);
            ++dblMaxChunks;
            if (ScaledPos::cmpExact(next, rem) >= 0) {
                rem = ScaledPos::zero();
                saturated = true;
                break;
            }
            rem = next;
        }
        // H2 + N3 / T1(c): Strictly saturate ONLY when original amt > 16 * DBL_MAX (dblMaxChunks == 16).
        // For amt <= 16 * DBL_MAX (including 3-part 106-bit residuals like 3*(2^1023 - 2^917)), allow up to
        // 4 representable residual parts (<= 20 callbacks total, strictly O(1), zero representable loss).
        if (dblMaxChunks >= kMaxOverflowChunks) {
            rem = ScaledPos::zero();
            saturated = true;
        }
        if (!saturated) {
            if (dblMaxChunks == 0u) {
                const double lastAmt = rem.toDoubleDown();
                dispatchStepPulseNone(*handler, cid, measureIdx, lastAmt, locus, originNodeIdx);
            } else {
                for (uint32_t part = 0u; part < kMaxResidualParts &&
                                         ScaledPos::cmpExact(rem, kMinSub) >= 0; ++part) {
                    const double emitAmt = rem.toDoubleDown();
                    if (!(emitAmt > 0.0)) break;
                    dispatchStepPulseNone(*handler, cid, measureIdx, emitAmt, locus, originNodeIdx);
                    rem = rem.sub(ScaledPos::fromDouble(emitAmt)).value_or(ScaledPos::zero());
                }
            }
        }
        return;
    }

    const bool useTransitionDiff = (diffOld != nullptr || diffAdd != nullptr || diffNew != nullptr);
    const ScaledPos dOld = diffOld ? *diffOld : ScaledPos::zero();
    const ScaledPos dAdd = diffAdd ? *diffAdd : ScaledPos::zero();
    const ScaledPos dNew = diffNew ? *diffNew : ScaledPos::zero();
    const uint32_t keyIdx = *persistKeyIdx;
    if (auto* existing = findOpenUnhandled(measureIdx, keyIdx)) {
        auto& u = *existing;
        const bool hasLogicalPending = !u.pendingCarryOnly && !u.pendingLogicalAmt.isZero();
        u.locus = hasLogicalPending ? mergeTwoLoci(u.locus, u.pendingLogicalAmt, locus, amt) : locus;
        u.fedThisTick = true;
        u.pendingCarryOnly = false;
        if (useTransitionDiff) u.pendingAcc.addTransitionDiff(dOld, dAdd, dNew);
        else u.pendingAcc.add(amt);
        u.pendingAmt = u.pendingAcc.finishDown();
        u.pendingLogicalAcc.add(amt);
        u.pendingLogicalAmt = u.pendingLogicalAcc.finishDown();
        if (ScaledPos::cmpExact(cleanDtS, u.pendingDt) > 0) u.pendingDt = cleanDtS;
        return;
    }

    const uint32_t stateIdx = static_cast<uint32_t>(unhandledChs.size());
    const OgmrChannelId cid = allocateChannelId();
    UnhandledChState u(alloc);
    u.channelId                = cid;
    u.stateIndex               = stateIdx;
    u.keyIdx                   = keyIdx;
    u.measureIdx               = measureIdx;
    u.locus                    = locus;
    u.fedThisTick              = true;
    u.steppedThisTick          = false;
    u.closed                   = false;
    u.tickCallbacksEmitted     = 0u;
    u.tickResidualPartsEmitted = 0u;
    if (useTransitionDiff) u.pendingAcc.addTransitionDiff(dOld, dAdd, dNew);
    else u.pendingAcc.add(amt);
    u.pendingAmt               = u.pendingAcc.finishDown();
    u.pendingLogicalAcc.add(amt);
    u.pendingLogicalAmt        = u.pendingLogicalAcc.finishDown();
    u.pendingDt                = cleanDtS;
    unhandledChs.push_back(std::move(u));
    openUnhandledIndex.insert(keyHash(measureIdx, keyIdx), stateIdx);
}

void OgmrExecutionImpl::injectInflow(uint32_t targetNode, uint32_t measureIdx, double supplied,
                                     const AlignedLocusBuf& locus, bool isCont,
                                     uint32_t streamKeyIdx, double remDt) noexcept {
    const ScaledPos supS = ScaledPos::fromDouble(supplied);
    RuntimeToken tok(alloc);
    tok.targetNode   = targetNode;
    tok.measureIdx   = measureIdx;
    tok.amount       = supS;
    tok.refScale     = supS;
    tok.locus        = locus;
    tok.isContinuous = isCont;
    tok.cleanCredit  = true;
    tok.streamKeyIdx = streamKeyIdx;
    tok.remDt        = ScaledPos::fromDouble(clampNonneg(remDt));
    tok.spanDt       = isCont ? tok.remDt : ScaledPos::zero();
    if (isCont && !tok.spanDt.isZero()) {
        tok.rateNum = supS;
        tok.rateDen = tok.spanDt;
    }
    tok.zeroHops     = 0;
    pendingTokens.insert(pendingTokens.begin(), std::move(tok));
    ledger[measureIdx].inflowExact.add(supS);
    ledger[measureIdx].inflow = ledger[measureIdx].inflowExact.finishDown();
}

void OgmrExecutionImpl::convertHeadAlong(const CompiledConvRoute& route, const ScaledPos& dTau) {
    if (pendingTokens.empty() || route.edges.empty()) return;
    if (pendingTokens.front().measureIdx != route.edges.front().u) return;

    const size_t nHops = route.edges.size();
    const auto& head0 = pendingTokens.front();
    const AlignedLocusBuf tokLoc = head0.locus;
    const bool tokCont = head0.isContinuous;
    const uint32_t tokNode = head0.targetNode;
    const uint32_t tokSk = head0.streamKeyIdx;
    const ScaledPos sinkDt = head0.terminalDtS(dTau);

    CoreVec<ScaledPos> hopMidIn(nHops, ScaledPos::zero(), alloc);
    CoreVec<ScaledPos> hopWaste(nHops, ScaledPos::zero(), alloc);
    CoreVec<std::optional<uint32_t>> pKeys(nHops, std::nullopt, alloc);
    size_t wasteHops = 0;

    // H26 + H31 + H39 + N5: Keep full 106-bit ScaledPos & deferred MATCH denominator across ALL hops.
    const ScaledPos denom = head0.amountDenom;
    const bool hasDenom = (ScaledPos::cmpExact(denom, ScaledPos::one()) != 0);
    auto effOf = [&](const ScaledPos& x) noexcept -> ScaledPos {
        return hasDenom ? x.divDown(denom) : x;
    };
    ScaledPos curS = head0.amount;
    ScaledPos refS = head0.refScale;
    for (size_t i = 0; i < nHops; ++i) {
        const auto& e = route.edges[i];
        const double rate = clampNonneg(e.rate);
        const double loss = clampFinite(e.loss, 0.0, 1.0);
        hopMidIn[i] = effOf(curS);
        const ScaledPos waste = (loss > 0.0 && !curS.isZero())
            ? ScaledPos::minVal(effOf(curS.mulDown(ScaledPos::fromDouble(loss))), hopMidIn[i])
            : ScaledPos::zero();
        hopWaste[i] = waste;
        if (!waste.isZero()) {
            if (tokCont) {
                pKeys[i] = internUnhandledKey(UnhandledKey{
                    UnhandledKeyKind::ConvLoss, tokNode, e.u, e.v, tokSk});
            }
            if (needsNewUnhandledSlot(e.u, waste, pKeys[i])) ++wasteHops;
        }
        const ScaledPos rateS = ScaledPos::fromDouble(rate);
        curS = curS.mulDown(rateS);
        refS = refS.mulDown(rateS);
    }
    reserveChannelSlots(wasteHops);

    for (size_t i = 0; i < nHops; ++i) {
        const uint32_t m = route.edges[i].u;
        const ScaledPos& mid = hopMidIn[i];
        const ScaledPos& w   = hopWaste[i];
        if (i > 0) ledger[m].convIn = ledger[m].convIn + mid;
        ledger[m].convOut = ledger[m].convOut + mid.sub(w).value_or(ScaledPos::zero());
        emitUnhandled(m, sinkDt, w, tokLoc, pKeys[i], tokNode);
    }
    auto& tf = pendingTokens.front();
    tf.measureIdx = route.edges.back().v;
    ledger[tf.measureIdx].convIn = ledger[tf.measureIdx].convIn + effOf(curS);
    tf.amount   = curS;
    tf.refScale = refS;
    if (!tf.rateNum.isZero()) {
        ScaledPos rN = tf.rateNum;
        bool rExact = true;
        for (size_t i = 0; i < nHops; ++i) {
            const ScaledPos rateS = ScaledPos::fromDouble(clampNonneg(route.edges[i].rate));
            const ScaledPos dn = rN.mulDown(rateS);
            const ScaledPos up = rN.mulUp(rateS);
            if (dn.isZero() || ScaledPos::cmpExact(dn, up) != 0) { rExact = false; break; }
            rN = dn;
        }
        if (rExact) tf.rateNum = rN;
        else { tf.rateNum = ScaledPos::zero(); tf.rateDen = ScaledPos::one(); }
    }
    for (auto& wl : tf.lociWeights) {
        wl.weight = wl.weight * route.rateScaled;
    }
}

void OgmrExecutionImpl::addNodeAcc(uint32_t v, const ScaledPos& kept) noexcept {
    if (kept.isZero()) return;
    if (!(graph->nodes[v].leak > 0.0)) {
        // V40-R1: Back zero-leak LIF/router node accumulators with 48-limb zero-heap `ShewchukPosAcc`
        // so arbitrarily many staggered partial-drain / split additions conserve mass without 159-bit drift.
        nodeAccExact[v].add(kept);
        nodeAcc[v] = nodeAccExact[v].finishDown();
    } else {
        nodeAcc[v] = nodeAcc[v] + kept;
    }
}

void OgmrExecutionImpl::addNodeAccSplitDiff(uint32_t v, const ScaledPos& origAmt,
                                      const ScaledPos& amt2) noexcept {
    if (origAmt.isZero()) return;
    nodeAccExact[v].add(origAmt);
    if (!amt2.isZero()) nodeAccExact[v].sub(amt2);
    nodeAcc[v] = nodeAccExact[v].finishDown();
}

bool OgmrExecutionImpl::isLifReady(uint32_t v) const noexcept {
    const auto& cn = graph->nodes[v];
    if (cn.kind != CoreNodeKind::Lif || !(cn.threshold > 0.0)) return false;
    const ScaledPos thetaS = ScaledPos::fromDouble(cn.threshold);
    if (ScaledPos::cmpExact(nodeAcc[v], thetaS) >= 0) return true;
    if (!(cn.leak > 0.0)) {
        ScaledPos::ShewchukPosAcc chk = nodeAccExact[v];
        chk.sub(thetaS);
        return chk.isNonNegativeCertified();
    }
    return false;
}

void OgmrExecutionImpl::debitLeak(uint32_t v, const ScaledPos& amount) noexcept {
    if (!(graph->nodes[v].leak > 0.0)) {
        nodeAccExact[v].sub(amount);
        nodeAcc[v] = nodeAccExact[v].finishDown();
        if (nodeAcc[v].isZero() && (!nodeAccExact[v].isNonNegativeCertified() || nodeAccExact[v].isExactZero())) {
            nodeAccExact[v].clear();
        }
    } else {
        nodeAcc[v] = nodeAcc[v].sub(amount).value_or(ScaledPos::zero());
    }
    if (ScaledPos::cmpExact(nodeCleanAcc[v], nodeAcc[v]) > 0) nodeCleanAcc[v] = nodeAcc[v];
    if (nodeAcc[v].isZero()) nodeZeroRejected[v].clear();
}

void OgmrExecutionImpl::debitLeakTo(uint32_t v, const ScaledPos& newAcc) noexcept {
    nodeAcc[v] = ScaledPos::minVal(newAcc, nodeAcc[v]);
    if (!(graph->nodes[v].leak > 0.0)) {
        nodeAccExact[v].clear();
        if (!nodeAcc[v].isZero()) nodeAccExact[v].add(nodeAcc[v]);
    }
    if (ScaledPos::cmpExact(nodeCleanAcc[v], nodeAcc[v]) > 0) nodeCleanAcc[v] = nodeAcc[v];
    if (nodeAcc[v].isZero()) nodeZeroRejected[v].clear();
}

void OgmrExecutionImpl::debitFire(uint32_t v, const ScaledPos& amount) noexcept {
    if (!(graph->nodes[v].leak > 0.0)) {
        nodeAccExact[v].sub(amount);
        nodeAcc[v] = nodeAccExact[v].finishDown();
        if (nodeAcc[v].isZero() && (!nodeAccExact[v].isNonNegativeCertified() || nodeAccExact[v].isExactZero())) {
            nodeAccExact[v].clear();
        }
    } else {
        nodeAcc[v] = nodeAcc[v].sub(amount).value_or(ScaledPos::zero());
    }
    nodeCleanAcc[v] = nodeCleanAcc[v].sub(amount).value_or(ScaledPos::zero());
    if (nodeAcc[v].isZero()) {
        nodeCleanAcc[v] = ScaledPos::zero();
        nodeZeroRejected[v].clear();
    }
}

void OgmrExecutionImpl::leakNode(uint32_t v, const ScaledPos& delta, const ScaledPos& dTau, bool isCont) {
    const ScaledPos origA = nodeAcc[v];
    const ScaledPos d = ScaledPos::minVal(delta, origA);
    if (d.isZero()) return;
    const uint32_t m0 = graph->nodes[v].measureIdx;
    const AlignedLocusBuf loc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
    std::optional<uint32_t> pKey;
    if (isCont) pKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::NodeLeak, v, 0u, 0u, 0u});
    reserveChannelSlots(needsNewUnhandledSlot(m0, d, pKey) ? 1u : 0u);
    debitLeak(v, d);
    const ScaledPos newA = nodeAcc[v];
    emitUnhandled(m0, dTau, d, loc, pKey, v, &origA, nullptr, &newA);
}

void OgmrExecutionImpl::leakNodeTo(uint32_t v, const ScaledPos& delta, const ScaledPos& targetAcc,
                             const ScaledPos& dTau, bool isCont) {
    const ScaledPos origA = nodeAcc[v];
    const ScaledPos d = ScaledPos::minVal(delta, origA);
    if (d.isZero()) {
        debitLeakTo(v, targetAcc);
        return;
    }
    const uint32_t m0 = graph->nodes[v].measureIdx;
    const AlignedLocusBuf loc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
    std::optional<uint32_t> pKey;
    if (isCont) pKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::NodeLeak, v, 0u, 0u, 0u});
    reserveChannelSlots(needsNewUnhandledSlot(m0, d, pKey) ? 1u : 0u);
    debitLeakTo(v, targetAcc);
    const ScaledPos newA = nodeAcc[v];
    emitUnhandled(m0, dTau, d, loc, pKey, v, &origA, nullptr, &newA);
}

void OgmrExecutionImpl::decaySingleLifNode(uint32_t v, double theta, double gamma, const ScaledPos& tau, double tickDt) {
    const ScaledPos tickDtS = ScaledPos::fromDouble(clampNonneg(tickDt));
    const ScaledPos remDecay = tickDtS.sub(nodeDecayedDt[v]).value_or(ScaledPos::zero());
    const ScaledPos stepTau = ScaledPos::minVal(tau, remDecay);
    if (stepTau.isZero()) return;
    const ScaledPos curA = nodeAcc[v];
    if (gamma > 0.0 && !curA.isZero() && ScaledPos::cmpExact(curA, ScaledPos::fromDouble(theta)) < 0) {
        const DecaySplit ds = computeDecaySplit(curA, gamma, stepTau);
        leakNodeTo(v, ds.loss, ds.rem, stepTau, true);
    }
    nodeDecayedDt[v] = ScaledPos::minVal(tickDtS, nodeDecayedDt[v] + stepTau);
}

void OgmrExecutionImpl::accumulateHeadToNode(double gamma, CoreVec<RuntimeToken>* stagedToks) {
    auto& srcToks = stagedToks ? *stagedToks : pendingTokens;
    if (srcToks.empty()) return;
    srcToks.front().materializeAmount();
    const auto& head = srcToks.front();
    const uint32_t v = head.targetNode;
    const uint32_t m0 = graph->nodes[v].measureIdx;
    const ScaledPos tokSpan = head.effSpan();
    const ScaledPos keptAmt = head.isContinuous ? computeKeptGain(head.amount, gamma, tokSpan) : head.amount;
    const ScaledPos leakAmt = head.amount.sub(keptAmt).value_or(ScaledPos::zero());
    const ScaledPos oldWeight = nodeAcc[v];
    const bool hadAmount = !oldWeight.isZero();

    std::optional<uint32_t> leakKey;
    if (!leakAmt.isZero()) {
        leakKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::NodeLeak, v, 0u, 0u, 0u});
    }
    CoreVec<WeightedLocus> inc1(alloc);
    CoreVec<WeightedLocus> incKeep(alloc);
    if (!leakAmt.isZero() || !(hadAmount && !keptAmt.isZero())) {
        inc1 = tokenWeightedLoci(head, ScaledPos::one(), alloc);
    }
    if (hadAmount && !keptAmt.isZero()) {
        const ScaledPos beta = !head.amount.isZero() ? (keptAmt / head.amount) : ScaledPos::zero();
        incKeep = tokenWeightedLoci(head, beta, alloc);
    }
    CoreVec<OgmrLocusMergeEntry> scratchViews(alloc);
    const size_t maxViews = std::max(inc1.size(), checkedAddSize(incKeep.size(), 1u));
    if (maxViews > 8u) scratchViews.reserve(maxViews);

    nodeZeroRejected[v].reserve(checkedAddSize(nodeZeroRejected[v].size(), head.zeroRejected.size()));
    reserveChannelSlots(needsNewUnhandledSlot(m0, leakAmt, leakKey) ? 1u : 0u);

    // Commit strictly noexcept (exact Lean callback order: batchLoc -> NodeLeak -> mergeLoci)
    AlignedLocusBuf batchLoc = (!leakAmt.isZero() || !(hadAmount && !keptAmt.isZero()))
        ? resolvePoolLocus(head.locus, nullptr, ScaledPos::zero(), inc1, &scratchViews)
        : head.locus;
    if (head.creditsClean() && !keptAmt.isZero()) {
        nodeCleanAcc[v] = nodeCleanAcc[v] + keptAmt;
    }
    mergeRejections(nodeZeroRejected[v], head.zeroRejected, hadAmount, !keptAmt.isZero());
    const ScaledPos headAmt = head.amount;
    srcToks.erase(srcToks.begin());
    if (stagedToks) pendingTokens = std::move(*stagedToks);
    addNodeAcc(v, keptAmt);
    const ScaledPos newAcc = nodeAcc[v];

    if (!leakAmt.isZero()) {
        // V34-R2: Reconcile full committed transition (oldWeight + headAmt - newAcc) so any 159-bit addition
        // residual rho = oldWeight + keptAmt - newAcc telescopes into persistent NodeLeak conservation.
        emitUnhandled(m0, tokSpan, leakAmt, batchLoc, leakKey, v, &oldWeight, &headAmt, &newAcc);
    } else if (auto* existing = findOpenNodeLeak(m0, v)) {
        existing->pendingAcc.addTransitionDiff(oldWeight, headAmt, newAcc);
        existing->pendingAmt = existing->pendingAcc.finishDown();
    }
    if (hadAmount && !keptAmt.isZero()) {
        const AlignedLocusBuf* existPtr = nodeHasLocus[v] ? &nodeLocus[v] : nullptr;
        nodeLocus[v] = resolvePoolLocus(batchLoc, existPtr, oldWeight, incKeep, &scratchViews);
        nodeHasLocus[v] = true;
    } else if (!hadAmount) {
        nodeLocus[v] = std::move(batchLoc);
        nodeHasLocus[v] = true;
    }
}

void OgmrExecutionImpl::applyLifExactWindow(CoreVec<RuntimeToken>& workToks,
                                      uint32_t v, double theta, double gamma, double tickDt,
                                      bool doSplit, const ScaledPos& amt1Raw,
                                      const ScaledPos& tau0, const ScaledPos& remAfter,
                                      const ScaledPos& decayDt, bool findComp,
                                      const ScaledPos& compRem, const ScaledPos& compSpan,
                                      bool compClean, bool compZrEmpty, const ScaledPos& fireRem,
                                      uint32_t& fuel, bool isCertifiedCrossing,
                                      const ScaledPos& remSpanOverride,
                                      const ScaledPos& remAfterNum,
                                      const ScaledPos& remAfterDen) {
    if (workToks.empty()) return;
    workToks.front().materializeAmount();
    const auto& head = workToks.front();
    const uint32_t m0 = graph->nodes[v].measureIdx;

    // 1. Stage optional split pieces locally (ZERO mutation to pendingTokens before commit)
    RuntimeToken tok1(alloc);
    std::optional<RuntimeToken> optT2;
    ScaledPos splitOrigAmt = ScaledPos::zero();
    ScaledPos splitAmt1 = ScaledPos::zero();
    ScaledPos splitAmt2 = ScaledPos::zero();
    if (doSplit) {
        // B5: Enforce strict positive-progress invariant (never split off 0 mass and re-enqueue identical head).
        splitOrigAmt = head.amount;
        const ScaledPos amt1 = amt1Raw.isZero() ? head.amount : ScaledPos::minVal(amt1Raw, head.amount);
        const ScaledPos amt2 = head.amount.sub(amt1).value_or(ScaledPos::zero());
        splitAmt1 = amt1;
        splitAmt2 = amt2;
        const ScaledPos frac1 = !head.amount.isZero() ? (amt1 / head.amount) : ScaledPos::zero();
        const ScaledPos frac2 = !head.amount.isZero() ? (amt2 / head.amount) : ScaledPos::zero();

        tok1.targetNode   = head.targetNode;
        tok1.measureIdx   = head.measureIdx;
        tok1.amount       = amt1;
        tok1.refScale     = frac1 * head.refScale;
        tok1.locus        = head.locus;
        tok1.isContinuous = head.isContinuous;
        tok1.cleanCredit  = head.cleanCredit;
        tok1.streamKeyIdx = head.streamKeyIdx;
        tok1.remDt        = tau0;
        tok1.spanDt       = head.isContinuous ? tau0 : ScaledPos::zero();
        tok1.zeroHops     = head.zeroHops;
        tok1.zeroRejected = head.zeroRejected;
        tok1.lociWeights.reserve(head.lociWeights.size());
        for (const auto& wl : head.lociWeights) {
            tok1.lociWeights.emplace_back(alloc, wl.locus, frac1 * wl.weight);
        }

        if (!amt2.isZero()) {
            RuntimeToken t2(alloc);
            t2.targetNode   = head.targetNode;
            t2.measureIdx   = head.measureIdx;
            t2.amount       = amt2;
            t2.refScale     = frac2 * head.refScale;
            t2.locus        = head.locus;
            t2.isContinuous = head.isContinuous;
            t2.cleanCredit  = head.cleanCredit;
            t2.streamKeyIdx = head.streamKeyIdx;
            const ScaledPos tailRem = head.remDt.sub(head.effSpan()).value_or(ScaledPos::zero());
            t2.remDt        = remAfter;
            t2.remDtNum     = remAfterNum;
            t2.remDtDen     = remAfterDen;
            t2.spanDt       = head.isContinuous
                ? (!remSpanOverride.isZero()
                    ? ScaledPos::minVal(remSpanOverride, remAfter)
                    : remAfter.sub(tailRem).value_or(ScaledPos::zero()))
                : ScaledPos::zero();
            if (t2.isContinuous && !remAfterDen.isOneExact() && !remAfterNum.isZero() &&
                tailRem.isZero() && ScaledPos::cmpExact(t2.spanDt, t2.remDt) == 0) {
                t2.spanDtNum = remAfterNum;
                t2.spanDtDen = remAfterDen;
            }
            // V42-B1: Preserve IMMUTABLE exact rational stream rate `(rateNum, rateDen)` on `t2` across
            // arbitrarily many consecutive pulses so crossing denominators NEVER grow!
            if (t2.isContinuous) {
                if (!head.rateNum.isZero() && !head.rateDen.isZero()) {
                    t2.rateNum = head.rateNum;
                    t2.rateDen = head.rateDen;
                } else if (!head.spanDtDen.isOneExact() && !head.spanDtNum.isZero() && !head.amount.isZero()) {
                    const ScaledPos rnDn = head.amount.mulDown(head.spanDtDen);
                    const ScaledPos rnUp = head.amount.mulUp(head.spanDtDen);
                    if (ScaledPos::cmpExact(rnDn, rnUp) == 0 && !rnDn.isZero()) {
                        t2.rateNum = rnDn;
                        t2.rateDen = head.spanDtNum;
                    }
                } else if (!head.effSpan().isZero() && !head.amount.isZero()) {
                    t2.rateNum = head.amount;
                    t2.rateDen = head.effSpan();
                }
            }
            if (t2.isContinuous && t2.spanDt.isZero()) t2.isContinuous = false;
            t2.zeroHops     = head.zeroHops;
            t2.zeroRejected = head.zeroRejected;
            t2.lociWeights.reserve(head.lociWeights.size());
            for (const auto& wl : head.lociWeights) {
                t2.lociWeights.emplace_back(alloc, wl.locus, frac2 * wl.weight);
            }
            optT2.emplace(std::move(t2));
        }
    }
    const RuntimeToken& t1Ref = doSplit ? tok1 : head;

    // 2. Stage optional complementary simultaneous LIF window group locally (Step.lean:3005-3027)
    std::optional<RuntimeToken> optComp;
    CoreVec<uint8_t> removeComp(alloc);
    if (findComp) {
        size_t firstComp = workToks.size();
        for (size_t i = 1u; i < workToks.size(); ++i) {
            const auto& x = workToks[i];
            if (x.isContinuous && x.targetNode == v && x.measureIdx == m0 &&
                ScaledPos::cmpExact(x.remDt, compRem) == 0 &&
                ScaledPos::cmpExact(x.effSpan(), compSpan) == 0 &&
                (x.cleanCredit != compClean || x.zeroRejected.empty() != compZrEmpty)) {
                firstComp = i;
                break;
            }
        }
        if (firstComp < workToks.size()) {
            removeComp.assign(workToks.size(), 0u);
            const auto& c0 = workToks[firstComp];
            const bool cClean = c0.cleanCredit;
            const bool cUnm   = c0.zeroRejected.empty();
            const ScaledPos cRem  = c0.remDt;
            const ScaledPos cSpan = c0.spanDt;

            CoreVec<WeightedLocus> allLoci(alloc);
            auto appendLoci = [&](const RuntimeToken& tok) {
                if (tok.lociWeights.empty()) allLoci.emplace_back(alloc, tok.locus, tok.effectiveAmount());
                else for (const auto& wl : tok.lociWeights) allLoci.emplace_back(alloc, wl.locus, wl.weight);
            };
            ScaledPos maxRef   = c0.refScale;
            uint32_t maxZh     = c0.zeroHops;
            ZeroVisits mergedZr = c0.zeroRejected;
            appendLoci(c0);
            removeComp[firstComp] = 1u;

            bool anyMerged = false;
            for (size_t j = firstComp + 1u; j < workToks.size(); ++j) {
                const auto& x = workToks[j];
                if (x.cleanCredit == cClean && x.zeroRejected.empty() == cUnm &&
                    x.targetNode == v && x.measureIdx == m0 && x.isContinuous &&
                    ScaledPos::cmpExact(x.remDt, cRem) == 0 &&
                    ScaledPos::cmpExact(x.spanDt, cSpan) == 0) {
                    anyMerged = true;
                    removeComp[j] = 1u;
                    mergedZr.reserve(checkedAddSize(mergedZr.size(), x.zeroRejected.size()));
                    appendVisits(mergedZr, x.zeroRejected);
                    maxRef   = ScaledPos::maxVal(maxRef, x.refScale);
                    maxZh    = std::max(maxZh, x.zeroHops);
                    appendLoci(x);
                }
            }
            // V3-B1: Unlimited zero-heap common-denominator aggregation across all merged complementary tokens.
            ensureScratchSize(scratchPairs, workToks.size());
            const ScaledPos totalAmt = sumDeferredGroups(workToks.size(), [&](size_t idx) noexcept -> std::pair<ScaledPos, ScaledPos> {
                if (!removeComp[idx]) return {ScaledPos::zero(), ScaledPos::one()};
                return {workToks[idx].amount, workToks[idx].amountDenom};
            }, scratchPairs.data(), scratchPairs.size());
            RuntimeToken comp(alloc);
            comp.targetNode   = c0.targetNode;
            comp.measureIdx   = c0.measureIdx;
            comp.amount       = totalAmt;
            comp.amountDenom  = ScaledPos::one();
            comp.refScale     = maxRef;
            comp.zeroHops     = maxZh;
            comp.remDt        = cRem;
            comp.spanDt       = cSpan;
            comp.isContinuous = true;
            comp.cleanCredit  = cClean;
            comp.streamKeyIdx = c0.streamKeyIdx;
            comp.zeroRejected = std::move(mergedZr);
            if (anyMerged) {
                comp.locus       = maxWeightLocusRef(c0.locus, allLoci);
                comp.lociWeights = std::move(allLoci);
            } else {
                comp.locus       = c0.locus;
                comp.lociWeights = c0.lociWeights;
            }
            optComp.emplace(std::move(comp));
        }
    }

    // 3. Stage ALL fallible allocations for decay + tok1 + optional complementary group
    const ScaledPos tickDtS = ScaledPos::fromDouble(clampNonneg(tickDt));
    const ScaledPos stepTau = ScaledPos::minVal(decayDt, tickDtS.sub(nodeDecayedDt[v]).value_or(ScaledPos::zero()));
    const ScaledPos curA = nodeAcc[v];
    const ScaledPos thetaS = ScaledPos::fromDouble(theta);
    const bool doDecay = (!stepTau.isZero() && gamma > 0.0 && !curA.isZero() &&
                          ScaledPos::cmpExact(curA, thetaS) < 0);
    const DecaySplit ds = doDecay ? computeDecaySplit(curA, gamma, stepTau) : DecaySplit{curA, ScaledPos::zero()};
    ScaledPos decayRem = ds.rem;
    ScaledPos decayDelta = ds.loss;
    const AlignedLocusBuf decayLoc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;

    const ScaledPos span1 = t1Ref.effSpan();
    ScaledPos kept1 = t1Ref.isContinuous ? computeKeptGain(t1Ref.amount, gamma, span1) : t1Ref.amount;
    ScaledPos leak1 = t1Ref.amount.sub(kept1).value_or(ScaledPos::zero());

    // C4: When solveLifCrossing certified a positive-leak crossing via 159-bit ScaledTD, bridge any tiny
    // conservative enclosure slack (<= 2^-76 * theta) strictly from leak1 / decayDelta so the certified crossing
    // fires immediately at tau0 with ZERO measure creation (kept1 + leak1 <= amt1 && decayRem + decayDelta <= curA).
    if (isCertifiedCrossing && theta > 0.0) {
        const ScaledPos curSum = decayRem + kept1;
        if (ScaledPos::cmpExact(curSum, thetaS) < 0) {
            const ScaledPos shortfall = thetaS.subUp(curSum).value_or(ScaledPos::zero());
            const ScaledPos maxSlack = ScaledPos::fromDouble(std::ldexp(1.0, -76)) * thetaS;
            if (ScaledPos::cmpExact(shortfall, maxSlack) <= 0) {
                if (!leak1.isZero()) {
                    const ScaledPos take1 = ScaledPos::minVal(shortfall, leak1);
                    kept1 = ScaledPos::minVal(t1Ref.amount, kept1.addUp(take1));
                    if (ScaledPos::cmpExact(decayRem + kept1, thetaS) < 0) {
                        const ScaledPos needK = thetaS.subUp(decayRem).value_or(ScaledPos::zero());
                        if (ScaledPos::cmpExact(needK, t1Ref.amount) <= 0) {
                            kept1 = needK;
                            if (ScaledPos::cmpExact(decayRem + kept1, thetaS) < 0) {
                                const ScaledPos remB = thetaS.subUp(decayRem + kept1).value_or(ScaledPos::zero());
                                kept1 = ScaledPos::minVal(t1Ref.amount, kept1.addUp(remB));
                            }
                        }
                    }
                    leak1 = t1Ref.amount.sub(kept1).value_or(ScaledPos::zero());
                }
                const ScaledPos remShort = thetaS.subUp(decayRem + kept1).value_or(ScaledPos::zero());
                if (!remShort.isZero() && !decayDelta.isZero() &&
                    ScaledPos::cmpExact(remShort, maxSlack) <= 0) {
                    const ScaledPos take2 = ScaledPos::minVal(remShort, decayDelta);
                    decayRem = ScaledPos::minVal(curA, decayRem.addUp(take2));
                    if (ScaledPos::cmpExact(decayRem + kept1, thetaS) < 0) {
                        const ScaledPos remB2 = thetaS.subUp(decayRem + kept1).value_or(ScaledPos::zero());
                        decayRem = ScaledPos::minVal(curA, decayRem.addUp(remB2));
                    }
                    decayDelta = curA.sub(decayRem).value_or(ScaledPos::zero());
                }
            }
        }
    }

    const ScaledPos oldW1 = decayRem;
    const bool hadAmt1 = !oldW1.isZero();
    const ScaledPos oldW2 = oldW1 + kept1;
    const bool hadAmt2 = !oldW2.isZero();
    ScaledPos span2 = ScaledPos::zero();
    ScaledPos kept2 = ScaledPos::zero(), leak2 = ScaledPos::zero();
    if (optComp) {
        span2 = optComp->effSpan();
        kept2 = optComp->isContinuous ? computeKeptGain(optComp->amount, gamma, span2) : optComp->amount;
        leak2 = optComp->amount.sub(kept2).value_or(ScaledPos::zero());
    }

    std::optional<uint32_t> leakKey;
    if (!decayDelta.isZero() || !leak1.isZero() || !leak2.isZero()) {
        leakKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::NodeLeak, v, 0u, 0u, 0u});
    }

    CoreVec<WeightedLocus> inc1A(alloc), incKeepA(alloc), inc1B(alloc), incKeepB(alloc);
    if (!leak1.isZero() || !(hadAmt1 && !kept1.isZero())) inc1A = tokenWeightedLoci(t1Ref, ScaledPos::one(), alloc);
    if (hadAmt1 && !kept1.isZero()) {
        const ScaledPos beta1 = !t1Ref.amount.isZero() ? (kept1 / t1Ref.amount) : ScaledPos::zero();
        incKeepA = tokenWeightedLoci(t1Ref, beta1, alloc);
    }
    if (optComp) {
        if (!leak2.isZero() || !(hadAmt2 && !kept2.isZero())) inc1B = tokenWeightedLoci(*optComp, ScaledPos::one(), alloc);
        if (hadAmt2 && !kept2.isZero()) {
            const ScaledPos beta2 = !optComp->amount.isZero() ? (kept2 / optComp->amount) : ScaledPos::zero();
            incKeepB = tokenWeightedLoci(*optComp, beta2, alloc);
        }
    }

    CoreVec<OgmrLocusMergeEntry> scratchViews(alloc);
    const size_t maxViewsA = std::max(inc1A.size(), checkedAddSize(incKeepA.size(), 1u));
    const size_t maxViewsB = optComp ? std::max(inc1B.size(), checkedAddSize(incKeepB.size(), 1u)) : 0u;
    const size_t maxViews = std::max(maxViewsA, maxViewsB);
    if (maxViews > 8u) scratchViews.reserve(maxViews);

    const size_t extraRej = checkedAddSize(t1Ref.zeroRejected.size(),
                                           optComp ? optComp->zeroRejected.size() : 0u);
    nodeZeroRejected[v].reserve(checkedAddSize(nodeZeroRejected[v].size(), extraRej));
    const ScaledPos totalLeak = decayDelta + leak1 + leak2;
    reserveChannelSlots(needsNewUnhandledSlot(m0, totalLeak, leakKey) ? 1u : 0u);

    // 4. Atomic commit (all storage pre-reserved; exact Lean event order; H17 pendingTokens committed here)
    if (!decayDelta.isZero()) {
        debitLeakTo(v, decayRem);
        const ScaledPos postDecayA = nodeAcc[v];
        emitUnhandled(m0, stepTau, decayDelta, decayLoc, leakKey, v, &curA, nullptr, &postDecayA);
    }
    if (!stepTau.isZero()) {
        nodeDecayedDt[v] = ScaledPos::minVal(tickDtS, nodeDecayedDt[v] + stepTau);
    }

    RuntimeToken movedHead(alloc);
    const RuntimeToken* t1Ptr = &tok1;
    if (!doSplit) {
        movedHead = std::move(workToks.front());
        t1Ptr = &movedHead;
    }
    size_t writeIdx = 0u;
    if (doSplit && optT2) {
        workToks[0] = std::move(*optT2);
        writeIdx = 1u;
    }
    for (size_t i = 1u; i < workToks.size(); ++i) {
        if (findComp && i < removeComp.size() && removeComp[i]) continue;
        if (writeIdx != i) workToks[writeIdx] = std::move(workToks[i]);
        ++writeIdx;
    }
    while (workToks.size() > writeIdx) workToks.pop_back();
    pendingTokens = std::move(workToks);

    auto commitAcc = [&](const RuntimeToken& tok, const ScaledPos& span, const ScaledPos& kept, const ScaledPos& lk,
                         const ScaledPos& oldW, bool hadAmt,
                         const CoreVec<WeightedLocus>& inc1,
                         const CoreVec<WeightedLocus>& incKeep,
                         bool useExactSplitDiff = false) {
        AlignedLocusBuf batchLoc = (!lk.isZero() || !(hadAmt && !kept.isZero()))
            ? resolvePoolLocus(tok.locus, nullptr, ScaledPos::zero(), inc1, &scratchViews)
            : tok.locus;
        if (tok.creditsClean() && !kept.isZero()) {
            nodeCleanAcc[v] = nodeCleanAcc[v] + kept;
        }
        mergeRejections(nodeZeroRejected[v], tok.zeroRejected, hadAmt, !kept.isZero());
        const ScaledPos accBefore = nodeAcc[v];
        if (useExactSplitDiff) {
            addNodeAccSplitDiff(v, splitOrigAmt, splitAmt2);
        } else {
            addNodeAcc(v, kept);
        }
        const ScaledPos accAfter = nodeAcc[v];
        if (!lk.isZero()) {
            emitUnhandled(m0, span, lk, batchLoc, leakKey, v, &accBefore, &tok.amount, &accAfter);
        } else if (auto* existing = findOpenNodeLeak(m0, v)) {
            existing->pendingAcc.addTransitionDiff(accBefore, tok.amount, accAfter);
            existing->pendingAmt = existing->pendingAcc.finishDown();
        }
        if (hadAmt && !kept.isZero()) {
            const AlignedLocusBuf* existPtr = nodeHasLocus[v] ? &nodeLocus[v] : nullptr;
            nodeLocus[v] = resolvePoolLocus(batchLoc, existPtr, oldW, incKeep, &scratchViews);
            nodeHasLocus[v] = true;
        } else if (!hadAmt) {
            nodeLocus[v] = std::move(batchLoc);
            nodeHasLocus[v] = true;
        }
    };
    // V40-R1: On zero-leak token splits, debit `splitOrigAmt - splitAmt2` directly in 48-limb
    // `nodeAccExact[v]` so `exact(nodeAccExact[v]_after + t2.amount) == exact(nodeAccExact[v]_before + head.amount)`
    // even when `head.amount.sub(amt1)` rounds down past 159 bits!
    const bool useZeroLeakSplitDiff = doSplit && !(gamma > 0.0) && !(graph->nodes[v].leak > 0.0) &&
                                      leak1.isZero() && !splitOrigAmt.isZero();
    commitAcc(*t1Ptr, span1, kept1, leak1, oldW1, hadAmt1, inc1A, incKeepA, useZeroLeakSplitDiff);
    if (doSplit && !splitOrigAmt.isZero()) {
        if (auto* existing = findOpenNodeLeak(m0, v)) {
            existing->pendingAcc.add(splitOrigAmt);
            if (!splitAmt1.isZero()) existing->pendingAcc.sub(splitAmt1);
            if (!splitAmt2.isZero()) existing->pendingAcc.sub(splitAmt2);
            existing->pendingAmt = existing->pendingAcc.finishDown();
        }
    }
    if (optComp) {
        commitAcc(*optComp, span2, kept2, leak2, oldW2, hadAmt2, inc1B, incKeepB);
    }

    if (fuel > 0u) --fuel;
    if (isLifReady(v) && !nodeFireRemDt[v].has_value()) {
        nodeFireRemDt[v] = fireRem;
    }
    const bool useExactFireRatio = (!remAfterDen.isOneExact() && !remAfterNum.isZero() &&
                                    ScaledPos::cmpExact(fireRem, remAfter) == 0);
    fireWhileReady(v, theta, fireRem, fuel,
                   useExactFireRatio ? remAfterNum : ScaledPos::zero(),
                   useExactFireRatio ? remAfterDen : ScaledPos::one());
}

void OgmrExecutionImpl::addToIntBufNoMerge(uint32_t edgeId, uint32_t targetNode, uint32_t measureIdx,
                                     double bandwidth, const ScaledPos& share,
                                     const AlignedLocusBuf& locus, const ScaledPos& remDt,
                                     CoreVec<IntBufState>* spareBuffers, const ScaledPos& spanDt,
                                     const ScaledPos& amountDenom,
                                     const ScaledPos& remDtNum, const ScaledPos& remDtDen) noexcept {
    const ScaledPos tickDtS = ScaledPos::fromDouble(clampNonneg(activeTickDt));
    const bool clampedByTick = (ScaledPos::cmpExact(remDt, tickDtS) > 0);
    const ScaledPos rem  = clampedByTick ? tickDtS : remDt;
    const ScaledPos span = ScaledPos::minVal(spanDt, rem);
    const ScaledPos effShare = amountDenom.isOneExact() ? share : share.divDown(amountDenom);
    auto it = std::find_if(intBufs.begin(), intBufs.end(), [&](const auto& b) {
        return b.edgeId == edgeId && b.measureIdx == measureIdx;
    });
    if (it == intBufs.end()) {
        assert(spareBuffers && !spareBuffers->empty());
        auto sp = std::find_if(spareBuffers->begin(), spareBuffers->end(), [&](const auto& s) {
            return s.edgeId == edgeId;
        });
        assert(sp != spareBuffers->end());
        if (sp != &spareBuffers->back()) std::swap(*sp, spareBuffers->back());
        intBufs.push_back(std::move(spareBuffers->back()));
        spareBuffers->pop_back();
        it = &intBufs.back();
        it->edgeId     = edgeId;
        it->targetNode = targetNode;
        it->measureIdx = measureIdx;
        it->bandwidth  = clampNonneg(bandwidth);
    }
    auto& ib = *it;
    if (ib.isZero()) {
        ib.locus = locus;
        ib.pendingLoci.clear();
    } else if (ib.pendingLoci.empty()) {
        ib.pendingLoci.emplace_back(alloc, ib.locus, ib.effectiveQ(scratchPairs.data(), scratchPairs.size()));
    }
    ib.pendingLoci.emplace_back(alloc, locus, effShare);
    ib.arrivals.push_back(IntArrival{rem, span, share, amountDenom,
                                     clampedByTick ? ScaledPos::zero() : remDtNum,
                                     clampedByTick ? ScaledPos::one() : remDtDen});
    if (ScaledPos::cmpExact(rem, ib.availDt) > 0) ib.availDt = rem;
}

void OgmrExecutionImpl::routeAllocated(uint32_t measureIdx, const AlignedLocusBuf& locus,
                                 bool isCont, uint32_t skIdx, const ScaledPos& remDt,
                                 const EdgeShares& allocs, uint32_t nextZeroHops,
                                 const ScaledPos& refScale,
                                 bool cleanCredit, ZeroVisitPool* zeroRejPool,
                                 CoreVec<IntBufState>* spareBuffers,
                                 std::optional<ScaledPos> spanDt, CoreVec<RuntimeToken>* slotTokens,
                                 const ScaledPos& amountDenom,
                                 const ScaledPos& remDtNum, const ScaledPos& remDtDen) noexcept {
    auto& tokens = slotTokens ? *slotTokens : pendingTokens;
    for (const auto& [ei, share] : allocs) {
        if (share.isZero()) continue;
        const auto& ce = graph->edges[ei];
        if (isInfPositive(ce.bandwidth)) {
            RuntimeToken tok(alloc);
            tok.targetNode   = ce.toNode;
            tok.measureIdx   = measureIdx;
            tok.amount       = share;
            tok.amountDenom  = amountDenom;
            tok.refScale     = refScale;
            tok.locus        = locus;
            tok.isContinuous = isCont;
            tok.streamKeyIdx = skIdx;
            tok.remDt        = remDt;
            tok.remDtNum     = remDtNum;
            tok.remDtDen     = remDtDen;
            tok.spanDt       = isCont ? ScaledPos::minVal(spanDt.value_or(remDt), remDt) : ScaledPos::zero();
            if (isCont && !remDtDen.isOneExact() && !remDtNum.isZero() &&
                ScaledPos::cmpExact(tok.spanDt, remDt) == 0) {
                tok.spanDtNum = remDtNum;
                tok.spanDtDen = remDtDen;
            } else if (isCont && amountDenom.isOneExact() && !tok.spanDt.isZero()) {
                tok.rateNum = share;
                tok.rateDen = tok.spanDt;
            }
            tok.zeroHops     = nextZeroHops;
            if (zeroRejPool && !zeroRejPool->empty()) {
                tok.zeroRejected = std::move(zeroRejPool->back());
                zeroRejPool->pop_back();
            }
            tok.cleanCredit = cleanCredit && tok.zeroRejected.empty();
            tokens.insert(tokens.begin(), std::move(tok));
        } else {
            // A4 + V39-R1: Preserve deferred MATCH denominator and exact arrival time ratio through finite internal pipe aggregation!
            addToIntBufNoMerge(ce.edgeId, ce.toNode, measureIdx, ce.bandwidth, share, locus, remDt,
                               spareBuffers, isCont ? spanDt.value_or(remDt) : ScaledPos::zero(),
                               amountDenom, remDtNum, remDtDen);
        }
    }
}

void OgmrExecutionImpl::fireFromNode(uint32_t v, const ScaledPos& amt, const ScaledPos& dTau, const AlignedLocusBuf& locus,
                               const ScaledPos& remDtNum, const ScaledPos& remDtDen) {
    const ScaledPos clampedAmt = ScaledPos::minVal(amt, nodeAcc[v]);
    if (clampedAmt.isZero()) return;
    const uint32_t m0 = graph->nodes[v].measureIdx;
    const uint32_t skIdx = internStreamKey(StreamKey{StreamKeyKind::LifPulse, static_cast<uint64_t>(v), 0u, 0u});

    const auto& outgoing = graph->outEdgeIndices[v];
    EdgeShares allocs(alloc);
    prepareEdgeShares(allocs, outgoing);
    ScaledPos rem = ScaledPos::zero();
    distributeEdgesNoAlloc(*graph, outgoing, graph->outFullSplit[v] != 0u, graph->outRemWeight[v],
                           clampedAmt, allocs, rem, scratchScaledPos.data(), scratchScaledPos.size());

    const auto [infCount, finCount] = countInfFinShares(*graph, allocs);
    CoreVec<IntBufState> sparePools(alloc);
    if (infCount > 0) pendingTokens.reserve(checkedAddSize(pendingTokens.size(), infCount));
    if (finCount > 0) {
        intBufs.reserve(checkedAddSize(intBufs.size(), finCount));
        reserveIntBuffers(*this, sparePools, outgoing, m0);
    }
    ZeroVisitPool zeroRejPool(alloc);
    if (nodeCleanAcc[v].isZero() && !nodeZeroRejected[v].empty()) {
        zeroRejPool.assign(infCount, nodeZeroRejected[v]);
    }
    const bool emitClean = (ScaledPos::cmpExact(nodeCleanAcc[v], clampedAmt) >= 0) && zeroRejPool.empty();
    reserveChannelSlots(needsNewUnhandledSlot(m0, rem, std::nullopt) ? 1u : 0u);

    const ScaledPos accBeforeFire = nodeAcc[v];
    debitFire(v, clampedAmt);
    const ScaledPos accAfterFire = nodeAcc[v];
    if (auto* existing = findOpenNodeLeak(m0, v)) {
        existing->pendingAcc.add(accBeforeFire);
        existing->pendingAcc.sub(clampedAmt);
        if (!accAfterFire.isZero()) existing->pendingAcc.sub(accAfterFire);
        existing->pendingAmt = existing->pendingAcc.finishDown();
    }
    if (!isLifReady(v)) {
        nodeFireRemDt[v] = std::nullopt;
    }
    routeAllocated(m0, locus, false, skIdx, dTau, allocs, 0u, clampedAmt,
                   emitClean, &zeroRejPool, &sparePools, std::nullopt, nullptr,
                   ScaledPos::one(), remDtNum, remDtDen);
    emitUnhandled(m0, dTau, rem, locus, std::nullopt, v);
}

void OgmrExecutionImpl::fireWhileReady(uint32_t v, double theta, const ScaledPos& remDt, uint32_t& fuel,
                                 const ScaledPos& remDtNum, const ScaledPos& remDtDen) {
    const ScaledPos thetaS = ScaledPos::fromDouble(theta);
    while (fuel > 0u && isLifReady(v)) {
        const AlignedLocusBuf fireLoc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
        fireFromNode(v, thetaS, remDt, fireLoc, remDtNum, remDtDen);
        --fuel;
    }
}

void OgmrExecutionImpl::dropHeadUnhandled(const ScaledPos& dTau, std::optional<uint32_t> pKeyIdx) {
    if (pendingTokens.empty()) return;
    const auto& head = pendingTokens.front();
    const ScaledPos effAmt = head.effectiveAmount();
    reserveChannelSlots(needsNewUnhandledSlot(head.measureIdx, effAmt, pKeyIdx) ? 1u : 0u);
    RuntimeToken t = std::move(pendingTokens.front());
    pendingTokens.erase(pendingTokens.begin());
    emitUnhandled(t.measureIdx, dTau, effAmt, t.locus, pKeyIdx, t.targetNode);
}

void OgmrExecutionImpl::dropBlockedOutHead(double tickDt) {
    const auto& head = pendingTokens.front();
    const ScaledPos avail0 = ScaledPos::minVal(head.remDt, ScaledPos::fromDouble(clampNonneg(tickDt)));
    const ScaledPos sinkDt = head.terminalDtS(avail0);
    std::optional<uint32_t> key;
    if (head.isContinuous) {
        key = internUnhandledKey(UnhandledKey{UnhandledKeyKind::RestSpill, head.targetNode, 0u, 0u, head.streamKeyIdx});
    }
    dropHeadUnhandled(sinkDt, key);
}

void OgmrExecutionImpl::routeHeadInternal(const ScaledPos& dTau) {
    if (pendingTokens.empty()) return;
    const auto& head = pendingTokens.front();
    const uint32_t v = head.targetNode;
    const uint32_t m0 = head.measureIdx;

    if (head.zeroHops >= graph->nCV && isBelowQuantumCutoff(head.effectiveAmount(), quantumEpsilon, head.refScale)) {
        std::optional<uint32_t> pKey;
        if (head.isContinuous) {
            pKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::RouterSpill, v, 0u, 0u, head.streamKeyIdx});
        }
        dropHeadUnhandled(head.terminalDtS(dTau), pKey);
        return;
    }

    const auto& outgoing = graph->outEdgeIndices[v];
    EdgeShares allocs(alloc);
    prepareEdgeShares(allocs, outgoing);
    ScaledPos rem = ScaledPos::zero();
    distributeEdgesNoAlloc(*graph, outgoing, graph->outFullSplit[v] != 0u, graph->outRemWeight[v],
                           head.amount, allocs, rem, scratchScaledPos.data(), scratchScaledPos.size());
    const ScaledPos denom = head.amountDenom;
    const ScaledPos remEff = (ScaledPos::cmpExact(denom, ScaledPos::one()) == 0) ? rem : rem.divDown(denom);

    std::optional<uint32_t> pKey;
    if (head.isContinuous && !remEff.isZero()) {
        pKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::RouterSpill, v, 0u, 0u, head.streamKeyIdx});
    }
    const auto [infCount, finCount] = countInfFinShares(*graph, allocs);
    reserveChannelSlots(needsNewUnhandledSlot(m0, remEff, pKey) ? 1u : 0u);
    ZeroVisitPool zeroRejPool(alloc);
    if (infCount > 0) {
        pendingTokens.reserve(checkedAddSize(pendingTokens.size(), infCount));
        if (!pendingTokens.front().zeroRejected.empty()) {
            zeroRejPool.assign(infCount, pendingTokens.front().zeroRejected);
        }
    }
    CoreVec<IntBufState> sparePools(alloc);
    if (finCount > 0) {
        intBufs.reserve(checkedAddSize(intBufs.size(), finCount));
        reserveIntBuffers(*this, sparePools, outgoing, m0);
    }

    RuntimeToken t = std::move(pendingTokens.front());
    pendingTokens.erase(pendingTokens.begin());
    const bool keepRemRat = (ScaledPos::cmpExact(t.remDt, dTau) == 0);
    routeAllocated(m0, t.locus, t.isContinuous, t.streamKeyIdx, dTau, allocs,
                   t.zeroHops + 1u, t.refScale, t.creditsClean(),
                   &zeroRejPool, &sparePools, ScaledPos::minVal(t.spanDt, dTau), nullptr, t.amountDenom,
                   keepRemRat ? t.remDtNum : ScaledPos::zero(),
                   keepRemRat ? t.remDtDen : ScaledPos::one());
    emitUnhandled(m0, t.terminalDtS(dTau), remEff, t.locus, pKey, v);
}

/* ========================================================================= */
/* Stage 2 Internal Buffers & World OUT Channel Settlement                   */
/* ========================================================================= */

void OgmrExecutionImpl::stepOneIntBuf(uint32_t targetEdgeId) {
    for (auto& b : intBufs) {
        if (b.edgeId != targetEdgeId) continue;
        const size_t arrScratchNeed = checkedAddSize(b.arrivals.size(), 2u);
        ensureScratchSize(scratchScaledPos, arrScratchNeed);
        ensureScratchSize(scratchPairs, arrScratchNeed);
        const ScaledPos dtS = b.availDt;
        const ScaledPos bqVal = b.effectiveQ(scratchPairs.data(), scratchPairs.size());
        if (b.isPos() && !dtS.isZero() && b.bandwidth > 0.0) {
            bool causalAllDrained = false;
            CoreVec<RuntimeToken> tokens(alloc);
            ScaledPos total = ScaledPos::zero();
            if (b.arrivals.empty()) {
                const ScaledPos dqRaw = sliceQtyScaled(bqVal, dtS, b.bandwidth);
                causalAllDrained = isInfPositive(b.bandwidth) ||
                    ScaledPos::cmpExact(bqVal, ScaledPos::fromDouble(b.bandwidth).mulDown(dtS)) <= 0;
                // V40-R1 + V42-B1: Use `finishExactScaledSplit(..., true)` on partial drains so exact dyadic
                // `<= 106`-bit capacities pass through untouched while repeating 159-bit fractions snap to
                // 106 bits, guaranteeing `exact(emit + carry) == exact(before)` with 53-bit headroom!
                ScaledPos dq = dqRaw;
                if (!causalAllDrained && !dqRaw.isZero() && ScaledPos::cmpExact(dqRaw, bqVal) < 0) {
                    const auto [emitAmt, nextCarry] = finishExactScaledSplit(bqVal, dqRaw, true);
                    (void)nextCarry;
                    if (!emitAmt.isZero()) {
                        dq = emitAmt;
                    }
                }
                ScaledPos spanS = dtS;
                ScaledPos spanNum = ScaledPos::zero();
                ScaledPos spanDen = ScaledPos::one();
                ScaledPos rateN = ScaledPos::zero();
                ScaledPos rateD = ScaledPos::one();
                if (std::isfinite(b.bandwidth)) {
                    const ScaledPos bwS = ScaledPos::fromDouble(b.bandwidth);
                    const ScaledPos cap = bwS.mulDown(dtS);
                    rateN = bwS;
                    rateD = ScaledPos::one();
                    if (ScaledPos::cmpExact(dq, cap) < 0) {
                        spanS = ScaledPos::minVal(dtS, dq.divUp(bwS));
                        spanNum = dq;
                        spanDen = bwS;
                    }
                }
                if (!dq.isZero() || (!b.qNum.isZero() && causalAllDrained)) {
                    auto& tok = tokens.emplace_back(alloc);
                    tok.targetNode = b.targetNode;
                    tok.measureIdx = b.measureIdx;
                    tok.amount = dq;
                    tok.refScale = dq;
                    tok.isContinuous = true;
                    tok.cleanCredit = true;
                    tok.remDt = dtS;
                    tok.spanDt = ScaledPos::minVal(dtS, spanS);
                    tok.spanDtNum = spanNum;
                    tok.spanDtDen = spanDen;
                    tok.rateNum = rateN;
                    tok.rateDen = rateD;
                    total = dq;
                }
            } else {
                auto pieces = pipeSupport(b.arrivals, bqVal, dtS, b.bandwidth, &causalAllDrained,
                                          scratchPairs.data(), scratchPairs.size());
                total = boundPieces(pieces, bqVal);
                tokens.reserve(pieces.size());
                ScaledPos splitTotal = ScaledPos::zero();
                ScaledPos remCarry = bqVal;
                bool allSplitsOk = !pieces.empty();
                const bool isFinBw = std::isfinite(b.bandwidth);
                const ScaledPos bwSLocal = isFinBw ? ScaledPos::fromDouble(b.bandwidth) : ScaledPos::inf();
                for (size_t i = 0; i < pieces.size(); ++i) {
                    const auto& p = pieces[i];
                    ScaledPos amt = ScaledPos::zero();
                    ScaledPos spDt = ScaledPos::minVal(p.remDt, p.spanDt);
                    ScaledPos spNum = p.spanDtNum;
                    ScaledPos spDen = p.spanDtDen;
                    ScaledPos rNum = p.rateNum;
                    ScaledPos rDen = p.rateDen;
                    if (causalAllDrained && i + 1u == pieces.size() &&
                        (!isFinBw || ScaledPos::cmpExact(remCarry, bwSLocal.mulDown(p.remDt)) <= 0)) {
                        amt = remCarry;
                        remCarry = ScaledPos::zero();
                        if (isFinBw && ScaledPos::cmpExact(amt, p.amount) != 0) {
                            spDt = ScaledPos::maxVal(spDt, ScaledPos::minVal(p.remDt, amt.divUp(bwSLocal)));
                            spNum = ScaledPos::zero();
                            spDen = ScaledPos::one();
                            rNum = ScaledPos::zero();
                            rDen = ScaledPos::one();
                        }
                    } else {
                        const auto [emitAmt, nextCarry] = finishExactScaledSplit(remCarry, p.amount, true);
                        amt = emitAmt;
                        remCarry = nextCarry;
                        if (ScaledPos::cmpExact(amt, p.amount) != 0) {
                            spNum = ScaledPos::zero();
                            spDen = ScaledPos::one();
                            rNum = ScaledPos::zero();
                            rDen = ScaledPos::one();
                        }
                    }
                    if (amt.isZero()) {
                        if (!p.amount.isZero()) allSplitsOk = false;
                        continue;
                    }
                    splitTotal = splitTotal + amt;
                    auto& tok = tokens.emplace_back(alloc);
                    tok.targetNode = b.targetNode;
                    tok.measureIdx = b.measureIdx;
                    tok.amount = amt;
                    tok.refScale = amt;
                    tok.isContinuous = true;
                    tok.cleanCredit = true;
                    tok.remDt = p.remDt;
                    tok.spanDt = spDt;
                    tok.spanDtNum = spNum;
                    tok.spanDtDen = spDen;
                    tok.rateNum = rNum;
                    tok.rateDen = rDen;
                }
                if (allSplitsOk && !tokens.empty()) {
                    total = splitTotal;
                } else {
                    tokens.clear();
                    ScaledPos remTotal = total;
                    for (size_t i = 0; i < pieces.size(); ++i) {
                        const auto& p = pieces[i];
                        const ScaledPos amt = (i + 1 == pieces.size())
                            ? remTotal
                            : ScaledPos::minVal(p.amount, remTotal);
                        remTotal = remTotal.sub(amt).value_or(ScaledPos::zero());
                        if (amt.isZero()) continue;
                        auto& tok = tokens.emplace_back(alloc);
                        tok.targetNode = b.targetNode;
                        tok.measureIdx = b.measureIdx;
                        tok.amount = amt;
                        tok.refScale = amt;
                        tok.isContinuous = true;
                        tok.cleanCredit = true;
                        tok.remDt = p.remDt;
                        tok.spanDt = ScaledPos::minVal(p.remDt, p.spanDt);
                    }
                }
            }
            const ScaledPos dustTol = ScaledPos::fromDouble(std::ldexp(1.0, -90)).mulDown(bqVal);
            // B2 + C2 + V3-B1: Authorize deferred full drain ONLY when causal pipeSupport drained the entire buffer,
            // all deferred parts share a single non-1 denominator, AND restored amounts satisfy every causal slot bound.
            const bool fullDrain = causalAllDrained &&
                (ScaledPos::cmpExact(bqVal.sub(total).value_or(ScaledPos::zero()), dustTol) <= 0);
            ScaledPos::ShewchukPosAcc totAcc{};
            ScaledPos totDenom = ScaledPos::one();
            bool deferredFullDrain = fullDrain && !tokens.empty() &&
                b.extractSingleDeferredAcc(totAcc, totDenom, scratchScaledPos.data(), scratchScaledPos.size());
            const ScaledPos totNum = deferredFullDrain ? totAcc.finishDown() : ScaledPos::zero();
            const ScaledPos totEff = deferredFullDrain
                ? (totDenom.isOneExact() ? totNum : totAcc.finishDivDown(totDenom))
                : ScaledPos::zero();
            bool deferredExactCollapse = false;
            if (deferredFullDrain && !totDenom.isOneExact()) {
                ScaledPos::ShewchukPosAcc chk = totAcc;
                chk.subExactProd(totEff, totDenom);
                deferredExactCollapse = chk.isExactZero();
            }
            if (deferredFullDrain && std::isfinite(b.bandwidth)) {
                const ScaledPos bwS = ScaledPos::fromDouble(b.bandwidth);
                if (ScaledPos::cmpExact(totEff, bwS.mulDown(dtS)) > 0) {
                    deferredFullDrain = false;
                } else if (tokens.size() == 1u) {
                    if (ScaledPos::cmpExact(totEff, bwS.mulDown(tokens[0].remDt)) > 0) {
                        deferredFullDrain = false;
                    }
                } else {
                    ScaledPos remCheck = totNum;
                    for (size_t i = 0; i < tokens.size(); ++i) {
                        const ScaledPos partNum = (i + 1u == tokens.size())
                            ? remCheck
                            : (!total.isZero()
                                ? ScaledPos::minVal(totNum.mulDown(tokens[i].amount.divDown(total)), remCheck)
                                : ScaledPos::zero());
                        remCheck = remCheck.sub(partNum).value_or(ScaledPos::zero());
                        const ScaledPos partEff = totDenom.isOneExact() ? partNum : partNum.divDown(totDenom);
                        const ScaledPos slotLim = (i + 1u < tokens.size())
                            ? tokens[i].remDt.sub(tokens[i + 1u].remDt).value_or(tokens[i].spanDt)
                            : tokens[i].remDt;
                        if (ScaledPos::cmpExact(partEff, bwS.mulDown(slotLim)) > 0) {
                            deferredFullDrain = false;
                            break;
                        }
                    }
                }
            }
            if ((!total.isZero() || deferredFullDrain) && !tokens.empty()) {
                const uint32_t key = internStreamKey(StreamKey{StreamKeyKind::IntEdge, static_cast<uint64_t>(b.edgeId), 0u, 0u});
                pendingTokens.reserve(checkedAddSize(pendingTokens.size(), tokens.size()));
                b.pendingLoci.reserve(1u);
                AlignedLocusBuf loc = resolvePoolLocus(b.locus, nullptr, ScaledPos::zero(), b.pendingLoci);
                for (auto& tok : tokens) {
                    tok.streamKeyIdx = key;
                    tok.locus = loc;
                }
                if (deferredFullDrain) {
                    // A4 + B2 + C2 + V35-R3: Causally verified full buffer drain with deferred MATCH denominator --
                    // collapse directly to exact (totEff, 1) when unrounded totAcc / totDenom is certified exact;
                    // otherwise propagate (totNum, totDenom) and restore certified upward causal duration spanDt >= effAmt / B.
                    const bool isFin = std::isfinite(b.bandwidth);
                    const ScaledPos bwS = isFin ? ScaledPos::fromDouble(b.bandwidth) : ScaledPos::inf();
                    if (tokens.size() == 1u) {
                        tokens[0].amount = deferredExactCollapse ? totEff : totNum;
                        tokens[0].amountDenom = deferredExactCollapse ? ScaledPos::one() : totDenom;
                        tokens[0].refScale = bqVal;
                        tokens[0].rateNum = ScaledPos::zero();
                        tokens[0].rateDen = ScaledPos::one();
                        if (isFin) {
                            const ScaledPos minDur = ScaledPos::minVal(
                                tokens[0].remDt, tokens[0].effectiveAmount().divUp(bwS));
                            if (ScaledPos::cmpExact(tokens[0].spanDt, minDur) < 0) {
                                tokens[0].spanDt = minDur;
                                tokens[0].spanDtNum = ScaledPos::zero();
                                tokens[0].spanDtDen = ScaledPos::one();
                            }
                        }
                    } else {
                        ScaledPos remNum = totNum;
                        for (size_t i = 0; i < tokens.size(); ++i) {
                            const ScaledPos partNum = (i + 1u == tokens.size())
                                ? remNum
                                : (!total.isZero()
                                    ? ScaledPos::minVal(totNum.mulDown(tokens[i].amount.divDown(total)), remNum)
                                    : ScaledPos::zero());
                            remNum = remNum.sub(partNum).value_or(ScaledPos::zero());
                            tokens[i].amount = partNum;
                            tokens[i].amountDenom = totDenom;
                            tokens[i].rateNum = ScaledPos::zero();
                            tokens[i].rateDen = ScaledPos::one();
                            if (isFin) {
                                const ScaledPos slotLim = (i + 1u < tokens.size())
                                    ? tokens[i].remDt.sub(tokens[i + 1u].remDt).value_or(tokens[i].spanDt)
                                    : tokens[i].remDt;
                                const ScaledPos minDur = ScaledPos::minVal(
                                    slotLim, tokens[i].effectiveAmount().divUp(bwS));
                                if (ScaledPos::cmpExact(tokens[i].spanDt, minDur) < 0) {
                                    tokens[i].spanDt = minDur;
                                    tokens[i].spanDtNum = ScaledPos::zero();
                                    tokens[i].spanDtDen = ScaledPos::one();
                                }
                            }
                        }
                    }
                    b.clearQty();
                } else {
                    ScaledPos singleNum = ScaledPos::zero(), singleDen = ScaledPos::one();
                    if (b.q.isZero() && b.extractSingleDeferred(singleNum, singleDen,
                                                                scratchScaledPos.data(), scratchScaledPos.size())) {
                        // B2 + V42-B1: Causal partial drain on pure single-denominator deferred MATCH buffer
                        // (conserving any positive remainder without `dustTol` deletion!).
                        const ScaledPos debitNum = ScaledPos::minVal(total.mulUp(singleDen), singleNum);
                        b.qNum = singleNum.sub(debitNum).value_or(ScaledPos::zero());
                        b.qDenom = b.qNum.isZero() ? ScaledPos::one() : singleDen;
                        b.arrivals.clear();
                    } else {
                        // V40-R1 + V41-R1 + V41-R3: Subtract each emitted token individually from the
                        // persistent 48-limb `b.q.acc` accumulator WITHOUT deleting positive conserved
                        // remainders via `dustTol`!
                        b.materializeToQ(scratchScaledPos.data(), scratchScaledPos.size(),
                                         scratchPairs.data(), scratchPairs.size());
                        for (const auto& tok : tokens) {
                            b.q.sub(tok.effectiveAmount());
                        }
                    }
                }
                b.locus = std::move(loc);
                b.pendingLoci.clear();
                if (b.isPos()) b.pendingLoci.emplace_back(alloc, b.locus, b.effectiveQ(scratchPairs.data(), scratchPairs.size()));
                pendingTokens.insert(pendingTokens.begin(), std::make_move_iterator(tokens.begin()),
                                     std::make_move_iterator(tokens.end()));
            }
        }
        b.foldArrivalsToCarry(scratchScaledPos.data(), scratchScaledPos.size(),
                              scratchPairs.data(), scratchPairs.size());
        if (b.isZero()) b.pendingLoci.clear();
        b.availDt = ScaledPos::zero();
        return;
    }
}

void OgmrExecutionImpl::feedHeadToOutCh(uint32_t nodeIdx, double tickDt) {
    if (pendingTokens.empty()) return;
    if (pendingTokens.front().blockedAt(nodeIdx)) {
        dropBlockedOutHead(tickDt);
        return;
    }
    const auto& cn = graph->nodes[nodeIdx];
    const uint32_t m0 = pendingTokens.front().measureIdx;

    // 1. Try refilling an existing open continuous OUT channel with matching (nodeIdx, measureIdx, streamKey).
    // Locus Fiber Separation (x_in _|_ x_out): ONLY c.inLocus merges upstream arrivals;
    // c.outLocus and c.hasCustomOutLocus are NEVER modified!
    if (pendingTokens.front().isContinuous) {
        const uint32_t headSk = pendingTokens.front().streamKeyIdx;
        for (auto& c : outChannels) {
            if (!c.closed && c.nodeIdx == nodeIdx && c.measureIdx == m0 &&
                c.hasStreamKey && c.streamKeyIdx == headSk) {
                const auto& incTok = pendingTokens.front();
                const ScaledPos cqVal = c.q.value();
                const bool hadQ = !cqVal.isZero();
                if (hadQ && !incTok.amount.isZero() && !c.zeroRejected.empty()) {
                    c.zeroRejected.reserve(checkedAddSize(c.zeroRejected.size(), incTok.zeroRejected.size()));
                }
                auto inc = tokenWeightedLoci(incTok, ScaledPos::one(), alloc);
                AlignedLocusBuf nextInLoc = resolvePoolLocus(
                    hadQ ? c.inLocus : incTok.locus, hadQ ? &c.inLocus : nullptr, cqVal, inc);

                RuntimeToken t = std::move(pendingTokens.front());
                pendingTokens.erase(pendingTokens.begin());
                c.inLocus = std::move(nextInLoc);
                c.q.add(t.amount);
                if (hadQ) {
                    c.refScale = ScaledPos::maxVal(c.refScale, t.refScale);
                    if (t.zeroHops > c.zeroHops) c.zeroHops = t.zeroHops;
                    if (!t.amount.isZero()) {
                        if (c.zeroRejected.empty() || t.zeroRejected.empty()) c.zeroRejected.clear();
                        else appendVisits(c.zeroRejected, t.zeroRejected);
                    }
                } else {
                    c.refScale     = t.refScale;
                    c.zeroHops     = t.zeroHops;
                    c.zeroRejected = std::move(t.zeroRejected);
                }
                c.fedThisTick = true;
                const ScaledPos availCandS = ScaledPos::minVal(t.remDt, ScaledPos::fromDouble(clampNonneg(tickDt)));
                if (ScaledPos::cmpExact(availCandS, c.availDt) > 0) c.availDt = availCandS;
                const ScaledPos spanS = ScaledPos::minVal(t.effSpan(), availCandS);
                c.activeSpan = hadQ ? ScaledPos::maxVal(c.activeSpan, spanS) : spanS;
                return;
            }
        }
    }

    // 2. Open a new OUT(concept) channel -- pre-stage ALL fallible resources (including REST close path)
    //    before allocating channel ID or invoking openOut.
    const auto& restEdgeIds = graph->exitEdgesOf(nodeIdx, OGMR_EXIT_KIND_REST);
    EdgeShares restAllocs(alloc);
    prepareEdgeShares(restAllocs, restEdgeIds);
    const auto [restInf, restFin] = countInfFinEdges(*graph, restEdgeIds);
    const auto& dispatch = adapter->dispatch;
    const bool restCanSpill = !graph->exitFullSplit[nodeIdx][2] ||
                              dispatch.canBypassRest(cn.measureId, cn.conceptId);

    const OgmrChannelId candidateId = nextChannelId;
    const bool headCont = pendingTokens.front().isContinuous;
    const ScaledPos avail0S = ScaledPos::minVal(pendingTokens.front().remDt, ScaledPos::fromDouble(clampNonneg(tickDt)));
    const ScaledPos span0S = headCont ? ScaledPos::minVal(pendingTokens.front().effSpan(), avail0S) : ScaledPos::zero();
    const uint32_t fskIdx = headCont
        ? pendingTokens.front().streamKeyIdx
        : internStreamKey(StreamKey{StreamKeyKind::OutFlow, candidateId, 0u, 0u});

    std::optional<uint32_t> restPKeyIdxOpt;
    if (headCont && restCanSpill) {
        restPKeyIdxOpt = internUnhandledKey(UnhandledKey{UnhandledKeyKind::RestSpill, nodeIdx, 0u, 0u, fskIdx});
    }
    reserveChannelSlots(restCanSpill ? 1u : 0u, 1u);
    growReserve(outChannels, checkedAddSize(outChannels.size(), 1u));
    if (restInf > 0u) {
        pendingTokens.reserve(checkedAddSize(pendingTokens.size(), restInf));
    }
    CoreVec<IntBufState> restSparePools(alloc);
    if (restFin > 0u) {
        intBufs.reserve(checkedAddSize(intBufs.size(), restFin));
        reserveIntBuffers(*this, restSparePools, restEdgeIds, m0, 1u);
    }
    ZeroVisitPool restZeroRejPool(alloc);
    prepareVisits(restZeroRejPool, restInf, checkedAddSize(pendingTokens.front().zeroRejected.size(), 1u));

    auto inc = tokenWeightedLoci(pendingTokens.front(), ScaledPos::one(), alloc);
    AlignedLocusBuf openInLoc = resolvePoolLocus(pendingTokens.front().locus, nullptr, ScaledPos::zero(), inc);

    const OgmrChannelId cid = allocateChannelId();
    RuntimeToken t = std::move(pendingTokens.front());
    pendingTokens.erase(pendingTokens.begin());

    const OgmrFlowKind fk = t.isContinuous ? OGMR_FLOW_KIND_CONTINUOUS : OGMR_FLOW_KIND_PULSE;
    const auto tag = classify(openInLoc.view());
    const auto* handler = dispatch.resolveOutConcept(tag, cn.measureId, cn.conceptId);
    OpenReplyLocal rep(alloc);
    if (handler) {
        rep = dispatchOpenOut(*handler, cid, fk, m0, cn.conceptId, &cn.clampedParams,
                              cn.topoB, openInLoc, nodeIdx);
    } else {
        emitDiagnostic(OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS, cid, static_cast<double>(tag), 0.0);
        if (dispatch.policy == OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE) {
            emitUnhandled(m0, headCont ? span0S : avail0S, t.amount, openInLoc, restPKeyIdxOpt, nodeIdx);
            return;
        }
        // Share the immediate-close REST split without opening a world channel.
        rep.shouldClose = true;
    }
    double bEff = kInf;
    if (std::isnan(rep.bandwidth) || rep.bandwidth < 0.0) {
        bEff = 0.0;
        emitDiagnostic(OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED, cid, rep.bandwidth, 0.0);
    } else if (isInfPositive(rep.bandwidth)) {
        bEff = kInf;
    } else {
        bEff = (rep.bandwidth == 0.0) ? 0.0 : rep.bandwidth;
    }

    const bool hasCustom = rep.hasNewOutLocus;
    const AlignedLocusBuf& emitLoc = hasCustom ? rep.newOutLocus : openInLoc;

    if (rep.shouldClose) {
        ScaledPos restRem = ScaledPos::zero();
        distributeEdgesNoAlloc(*graph, restEdgeIds, graph->exitFullSplit[nodeIdx][2] != 0u,
                               graph->exitRemWeight[nodeIdx][2], t.amount, restAllocs, restRem,
                               scratchScaledPos.data(), scratchScaledPos.size());
        for (auto& visits : restZeroRejPool) {
            appendVisit(visits, ZeroVisit::node(nodeIdx));
            appendVisits(visits, t.zeroRejected);
        }
        const ScaledPos restRef = ScaledPos::maxVal(t.refScale, t.amount);
        routeAllocated(m0, emitLoc, t.isContinuous, fskIdx, avail0S, restAllocs,
                       t.zeroHops + 1u, restRef, /*cleanCredit=*/false,
                       &restZeroRejPool, &restSparePools,
                       t.isContinuous ? std::optional<ScaledPos>(span0S) : std::nullopt);
        const std::optional<uint32_t> restPKey =
            (t.isContinuous && !restRem.isZero()) ? restPKeyIdxOpt : std::nullopt;
        const ScaledPos spillDt = t.isContinuous ? span0S : avail0S;
        emitUnhandled(m0, spillDt, restRem, emitLoc, restPKey, nodeIdx);
        if (handler) {
            dispatchCloseOut(*handler, cid, m0, cn.conceptId, OGMR_CLOSE_REASON_BY_WORLD,
                             &cn.clampedParams, openInLoc, emitLoc);
        }
        return;
    }

    OutChState newCh(alloc);
    newCh.handler           = handler;
    newCh.channelId         = cid;
    newCh.nodeIdx           = nodeIdx;
    newCh.measureIdx        = m0;
    newCh.conceptId         = cn.conceptId;
    newCh.flowKind          = fk;
    newCh.bandwidth         = bEff;
    newCh.q.set(t.amount);
    newCh.refScale          = t.refScale;
    newCh.inLocus           = openInLoc;
    newCh.outLocus          = hasCustom ? std::move(rep.newOutLocus) : openInLoc;
    newCh.hasCustomOutLocus = hasCustom;
    newCh.hasStreamKey      = t.isContinuous;
    newCh.streamKeyIdx      = t.isContinuous ? t.streamKeyIdx : 0u;
    newCh.flowStreamKeyIdx  = fskIdx;
    newCh.fedThisTick       = true;
    newCh.steppedThisTick   = false;
    newCh.closed            = false;
    newCh.availDt           = avail0S;
    newCh.activeSpan        = span0S;
    newCh.zeroHops          = t.zeroHops;
    newCh.zeroRejected      = std::move(t.zeroRejected);
    outChannels.push_back(std::move(newCh));
}

void OgmrExecutionImpl::settleOutChAt(OgmrChannelId targetChId, const ScaledPos& dTau) {
    size_t idx = outChannels.size();
    for (size_t i = 0; i < outChannels.size(); ++i) {
        if (outChannels[i].channelId == targetChId && !outChannels[i].closed) {
            idx = i;
            break;
        }
    }
    if (idx == outChannels.size()) return;

    const uint32_t v                  = outChannels[idx].nodeIdx;
    const uint32_t m0                 = outChannels[idx].measureIdx;
    const OgmrConceptId cId           = outChannels[idx].conceptId;
    const OgmrChannelId cid           = outChannels[idx].channelId;
    const OgmrFlowKind chFlowKind     = outChannels[idx].flowKind;
    const double chBandwidth          = outChannels[idx].bandwidth;
    const ScaledBal qBal              = outChannels[idx].q;
    const ScaledPos Q                 = qBal.value();
    const bool hasStreamKey           = outChannels[idx].hasStreamKey;
    const uint32_t skIdx              = outChannels[idx].flowStreamKeyIdx;
    const bool fedThisTick            = outChannels[idx].fedThisTick;
    const ScaledPos chRefScale        = outChannels[idx].refScale;
    const ScaledPos chActiveSpan      = outChannels[idx].activeSpan;
    const uint32_t chZeroHops         = outChannels[idx].zeroHops;
    const AlignedLocusBuf chInLoc     = outChannels[idx].inLocus;
    const AlignedLocusBuf chOutLoc    = outChannels[idx].outLocus;
    const bool chHasCustomOut         = outChannels[idx].hasCustomOutLocus;
    const AlignedLocusBuf chEffOutLoc = outChannels[idx].effOutLocus();
    const auto& paramsVec             = graph->nodes[v].clampedParams;

    const ScaledPos dtS = dTau;
    const double dtD = dtS.toDoubleDown();

    const auto& flowEdgeIds  = graph->exitEdgesOf(v, OGMR_EXIT_KIND_FLOW);
    const auto& matchEdgeIds = graph->exitEdgesOf(v, OGMR_EXIT_KIND_MATCH);
    const auto& restEdgeIds  = graph->exitEdgesOf(v, OGMR_EXIT_KIND_REST);

    // Phase 1: Pre-step bandwidth-sliced geometry (exact mirror of mkSettleOutPre in Step.lean)
    const bool isPulse = (chFlowKind == OGMR_FLOW_KIND_PULSE) && isInfPositive(chBandwidth);

    const ScaledPos kDblMaxS = ScaledPos::fromDouble(std::numeric_limits<double>::max());
    ScaledPos dq = ScaledPos::zero();
    if (isInfPositive(chBandwidth)) {
        dq = Q;
    } else if (chBandwidth > 0.0 && !dtS.isZero()) {
        const ScaledPos cap = remainingFiniteOutCap(outChannels[idx], dtS);
        dq = ScaledPos::minVal(Q, cap);
        // V40-R2: Enforce the aggregate published capacity invariant
        // `exact(sum_i dq_i) <= exact(chBandwidth * dtD)` over the published binary64 pair
        // `(dtD, budgetD)` for all representable `dtD > 0.0`. Rounding a throttled partial-drain
        // cap down to binary64 BEFORE computing `qAfterBal` keeps any sub-ULP excess inside
        // `outChannels[idx].q` for exact cross-tick conservation.
        if (dtD > 0.0) {
            const ScaledPos pubCapExact = remainingFiniteOutCap(outChannels[idx], ScaledPos::fromDouble(dtD));
            if (ScaledPos::cmpExact(Q, pubCapExact) > 0) {
                const double pubCapD = pubCapExact.toDoubleDown();
                const ScaledPos pubCap = (pubCapD > 0.0 && ScaledPos::cmpExact(pubCapExact, kDblMaxS) <= 0)
                    ? ScaledPos::fromDouble(pubCapD) : pubCapExact;
                if (ScaledPos::cmpExact(dq, pubCap) > 0) {
                    dq = pubCap;
                }
            }
        }
    }
    ScaledBal qAfterBal = qBal;
    qAfterBal.sub(dq);
    const ScaledPos qAfterInit = qAfterBal.value();

    // Phase 2: Pre-reserve ALL post-callback storage so commit() is 100% noexcept & zero-alloc!
    constexpr size_t kMaxSparsePoolChunks = 3u;
    const bool qExceedsDblMax = qBal.exceedsValue(kDblMaxS);
    const size_t poolChunkFactor = (qExceedsDblMax || !qBal.subPreviewDown(Q).isZero())
        ? kMaxSparsePoolChunks : 1u;

    EdgeShares flowAllocs(alloc);
    EdgeShares restAllocs(alloc);
    prepareEdgeShares(flowAllocs, flowEdgeIds);
    prepareEdgeShares(restAllocs, restEdgeIds);

    ScaledPos budget = ScaledPos::zero();
    distributeEdgesNoAlloc(*graph, flowEdgeIds, graph->exitFullSplit[v][0] != 0u,
                           graph->exitRemWeight[v][0], dq, flowAllocs, budget,
                           scratchScaledPos.data(), scratchScaledPos.size());
    const double budgetD = budget.toDoubleDown();

    const auto [flowInf, flowFin]   = countInfFinEdges(*graph, flowEdgeIds);
    const auto [restInf, restFin]   = countInfFinEdges(*graph, restEdgeIds);
    const auto [matchInf, matchFin] = countInfFinEdges(*graph, matchEdgeIds);

    const uint32_t restPKeyIdx = internUnhandledKey(UnhandledKey{UnhandledKeyKind::RestSpill, v, 0u, 0u, skIdx});
    const bool restCanSpill  = (graph->exitFullSplit[v][2] == 0u);
    const bool matchCanSpill = (graph->exitFullSplit[v][1] == 0u);
    const size_t baseSpills  = restCanSpill ? poolChunkFactor : 0u;

    CoreVec<StepMatchPrealloc::StagedSlot> stagedMatches(alloc);
    CoreVec<RuntimeToken> allMatchToks(alloc);
    CoreVec<RuntimeToken> slotToks(alloc);
    CoreVec<double> matchGainExp(alloc);
    CoreVec<double> matchGainDiff(alloc);
    slotToks.reserve(matchInf);

    const size_t basePending = checkedAddSize(
        pendingTokens.size(), checkedAddSize(flowInf, checkedMulSize(restInf, poolChunkFactor)));
    const size_t baseIntBufs = checkedAddSize(intBufs.size(), checkedAddSize(flowFin, restFin));
    pendingTokens.reserve(basePending);
    intBufs.reserve(baseIntBufs);

    CoreVec<IntBufState> flowRestSparePools(alloc);
    flowRestSparePools.reserve(checkedAddSize(flowFin, restFin));
    if (flowFin > 0u) reserveIntBuffers(*this, flowRestSparePools, flowEdgeIds, m0, 1u);
    if (restFin > 0u) reserveIntBuffers(*this, flowRestSparePools, restEdgeIds, m0, poolChunkFactor);

    CoreVec<size_t> matchExistingBufIdx(alloc);
    if (matchFin > 0u) {
        matchExistingBufIdx.reserve(matchFin);
        for (size_t k = 0; k < intBufs.size(); ++k) {
            auto& ib = intBufs[k];
            if (ib.measureIdx == m0 && !isInfPositive(ib.bandwidth) && vecContainsU32(matchEdgeIds, ib.edgeId)) {
                matchExistingBufIdx.push_back(k);
            }
        }
    }
    CoreVec<IntBufState> matchSparePools(alloc);
    const ZeroVisits chZeroRejSnap = outChannels[idx].zeroRejected;
    ZeroVisitPool flowZeroRejPool(alloc), restZeroRejPool(alloc);
    const size_t rejCap = checkedAddSize(chZeroRejSnap.size(), 3u);
    prepareVisits(flowZeroRejPool, flowInf, rejCap);
    prepareVisits(restZeroRejPool, checkedMulSize(restInf, poolChunkFactor), rejCap);
    reserveChannelSlots(baseSpills);

    StepMatchPrealloc matchPre{};
    matchPre.exec                = this;
    matchPre.nodeIdx             = v;
    matchPre.channelId           = cid;
    matchPre.skIdx               = skIdx;
    matchPre.measureIdx          = m0;
    matchPre.matchEdgeIds        = &matchEdgeIds;
    matchPre.matchExistingBufIdx = &matchExistingBufIdx;
    matchPre.matchInfTokens      = matchInf;
    matchPre.matchFinEdges       = matchFin;
    matchPre.chZeroRejSize       = chZeroRejSnap.size();
    matchPre.basePending         = basePending;
    matchPre.baseIntBufs         = baseIntBufs;
    matchPre.baseSpills          = baseSpills;
    matchPre.newMatchSpills      = 0;
    matchPre.poolChunkFactor     = poolChunkFactor;
    matchPre.matchCanSpill       = matchCanSpill;
    matchPre.stagedMatches       = &stagedMatches;
    matchPre.allMatchToks        = &allMatchToks;
    matchPre.matchSparePools     = &matchSparePools;
    matchPre.matchGainExp        = &matchGainExp;
    matchPre.matchGainDiff       = &matchGainDiff;

    const auto& handler = *outChannels[idx].handler;
    OutStepReplyLocal stepRep = isPulse
        ? dispatchStepPulse(handler, cid, m0, cId, &paramsVec, budgetD, chInLoc, chEffOutLoc, &matchPre)
        : dispatchStepStream(handler, cid, m0, cId, &paramsVec, dtD, budgetD, chInLoc, chEffOutLoc, &matchPre);

    // Phase 3: Strictly noexcept zero-alloc control-volume settlement (mirroring sanitizedControlVolumeStep & mkSettleOutPost)
    const auto commit = [&]() noexcept {
        // 1. Sanitize consumed into [0, budget]
        const double rawC = stepRep.consumed;
        double consumed = 0.0;
        bool consumedClampedHigh = false;
        if (!std::isfinite(rawC) || rawC < 0.0) {
            consumed = 0.0;
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED, cid, rawC, 0.0);
        } else if (rawC > budgetD) {
            consumed = budgetD;
            consumedClampedHigh = true;
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED, cid, rawC, budgetD);
        } else {
            consumed = rawC;
        }

        const ScaledPos consumedS = ScaledPos::fromDouble(consumed);
        bool consumedFullBudget = false;
        if (((consumed == budgetD && budgetD > 0.0) || consumedClampedHigh) &&
            ScaledPos::cmpExact(budget, kDblMaxS) <= 0) {
            const ScaledPos remGap = budget.sub(consumedS).value_or(ScaledPos::zero());
            const double nextUp = std::nextafter(budgetD, kInf);
            const ScaledPos ulpS = std::isfinite(nextUp)
                ? ScaledPos::fromDouble(nextUp).sub(consumedS).value_or(ScaledPos::zero())
                : ScaledPos::fromDouble(std::ldexp(1.0, 971));
            if (ScaledPos::cmpExact(remGap, ulpS) < 0) {
                consumedFullBudget = true;
            }
        }
        const ScaledPos absorbedAmt = consumedFullBudget ? budget : ScaledPos::minVal(consumedS, budget);
        const ScaledPos rSlice = consumedFullBudget
            ? ScaledPos::zero() : budget.sub(consumedS).value_or(ScaledPos::zero());

        const bool closing = isPulse || stepRep.shouldClose;
        const OgmrCloseReason closeReason = isPulse ? OGMR_CLOSE_REASON_DEPLETED : OGMR_CLOSE_REASON_BY_WORLD;
        ScaledBal poolBal{};
        poolBal.set(rSlice);
        if (closing) poolBal.addAcc(qAfterBal.acc);

        ScaledPos poolChunks[kMaxSparsePoolChunks];
        size_t poolChunkCount = 0u;
        {
            ScaledBal remPoolBal = poolBal;
            while (poolChunkCount < poolChunkFactor) {
                const ScaledPos chunk = remPoolBal.value();
                if (chunk.isZero()) break;
                poolChunks[poolChunkCount++] = chunk;
                remPoolBal.sub(chunk);
            }
        }

        // 2. Normalize MATCH gains across all three regimes (sum > 1, sum == 1, sum < 1)
        matchGainExp.clear();
        bool hasPosGain = false;
        bool rawOverflow = false;
        for (size_t i = 0; i < stagedMatches.size(); ++i) {
            const double g = clampNonneg(stepRep.matches[i].gain);
            if (g > 0.0) {
                hasPosGain = true;
                if (!growExpansionNoAlloc(matchGainExp, g)) rawOverflow = true;
            }
        }
        const int cmpOne = rawOverflow ? 1
                         : (hasPosGain ? cmpExpansionTargetNoAlloc(matchGainExp, 1.0, matchGainDiff) : -1);
        const bool sumExceedsOne = (cmpOne > 0);
        const bool fullMatch = (cmpOne >= 0);
        const ScaledPos gainSumUp = sumExceedsOne
            ? ScaledPos::sumExactOrderedUp(stagedMatches.size(), [&](size_t i) noexcept {
                  const double g = clampNonneg(stepRep.matches[i].gain);
                  return (g > 0.0) ? ScaledPos::fromDouble(g) : ScaledPos::zero();
              }, scratchScaledPos.data(), scratchScaledPos.size())
            : ScaledPos::zero();
        const ScaledPos wRest = (!fullMatch && poolChunkCount > 0u)
            ? ScaledPos::subSumExactOrderedDown(ScaledPos::one(), stagedMatches.size(), [&](size_t i) noexcept {
                  const double g = clampNonneg(stepRep.matches[i].gain);
                  return (g > 0.0) ? ScaledPos::fromDouble(g) : ScaledPos::zero();
              }, scratchScaledPos.data(), scratchScaledPos.size())
            : ScaledPos::zero();
        if (sumExceedsOne) {
            const double reportedSum = rawOverflow ? kInf : sumExpansionNoAlloc(matchGainExp);
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED, cid, reportedSum, 1.0);
        }

        // 3. Locus fiber update (inLocus untouched; outLocus updated iff SetOutLocus called)
        const bool hasCustom1 = stepRep.hasNewOutLocus || chHasCustomOut;
        const AlignedLocusBuf& outLoc1 = stepRep.hasNewOutLocus ? stepRep.newOutLocus : chOutLoc;
        const AlignedLocusBuf& emitLoc = hasCustom1 ? outLoc1 : chInLoc;

        // 4. Control-volume timing, continuity, and zero-visit tags (exact 1:1 mirror of Step.lean mkSettleOutPost)
        const bool isDelayed = !isPulse && !dtS.isZero() && !dq.isZero() && (!qAfterInit.isZero() || !fedThisTick);
        const bool flowCont  = !isPulse && (chFlowKind == OGMR_FLOW_KIND_CONTINUOUS || !dtS.isZero());
        const bool matchCont = !isPulse && (!closing || (qAfterInit.isZero() && chFlowKind == OGMR_FLOW_KIND_CONTINUOUS));
        const bool restCont  = matchCont;
        const ScaledPos exitSpanS = (hasStreamKey && !chActiveSpan.isZero())
            ? ScaledPos::minVal(chActiveSpan, dtS) : dtS;
        const ScaledPos exitRemDtS = (closing && isDelayed) ? ScaledPos::zero() : dtS;
        const ScaledPos spillDtS   = matchCont ? exitSpanS : exitRemDtS;
        const uint32_t exitZeroHops = isDelayed ? 0u : (chZeroHops + 1u);
        const ScaledPos outRef = isDelayed ? dq : ScaledPos::maxVal(chRefScale, Q);

        bool hasPosMatch = false;
        if (poolChunkCount > 0u && hasPosGain) {
            for (size_t ci = 0u; ci < poolChunkCount && !hasPosMatch; ++ci) {
                for (size_t i = 0u; i < stagedMatches.size(); ++i) {
                    const double g = clampNonneg(stepRep.matches[i].gain);
                    if (g > 0.0 && !poolChunks[ci].mulDown(ScaledPos::fromDouble(g)).isZero()) {
                        hasPosMatch = true;
                        break;
                    }
                }
            }
        }
        const bool zeroTime = !isDelayed && absorbedAmt.isZero();
        const bool exitIsZeroProgress = zeroTime && !hasPosMatch;
        const bool trackMatches = zeroTime && hasPosMatch;
        auto tagExits = [&](ZeroVisitPool& exits) noexcept {
            for (auto& visits : exits) {
                if (exitIsZeroProgress) {
                    appendVisit(visits, ZeroVisit::node(v));
                } else {
                    appendVisit(visits, ZeroVisit::matchVisit(v, chInLoc));
                    appendVisit(visits, ZeroVisit::matchVisit(v, chEffOutLoc));
                    appendVisit(visits, ZeroVisit::matchVisit(v, emitLoc));
                }
                appendVisits(visits, chZeroRejSnap);
            }
        };
        if (zeroTime) {
            tagExits(flowZeroRejPool);
            tagExits(restZeroRejPool);
        }
        for (size_t i = 0; i < stagedMatches.size(); ++i) {
            auto& sm = stagedMatches[i];
            sm.hitLocus = std::move(stepRep.matches[i].hitLocus);
            if (trackMatches) tagExits(sm.zeroRejPool);
        }

        if (closing) {
            outChannels[idx].q.clear();
        } else {
            outChannels[idx].q                 = qAfterBal;
            outChannels[idx].outLocus          = outLoc1;
            outChannels[idx].hasCustomOutLocus = hasCustom1;
        }
        if (!dq.isZero()) {
            outChannels[idx].dischargedThisTick.add(dq);
            outChannels[idx].hasDischargedThisTick = true;
        }
        outChannels[idx].closed            = closing;
        outChannels[idx].steppedThisTick   = !closing && outChannels[idx].q.isPos();
        if (closing || outChannels[idx].q.isZero()) outChannels[idx].zeroRejected.clear();

        routeAllocated(m0, emitLoc, flowCont, skIdx, dtS, flowAllocs, exitZeroHops, outRef,
                       !zeroTime, zeroTime ? &flowZeroRejPool : nullptr, &flowRestSparePools,
                       flowCont ? std::optional<ScaledPos>(exitSpanS) : std::nullopt);

        const bool matchFull = (graph->exitFullSplit[v][1] != 0u);
        const bool restFull  = (graph->exitFullSplit[v][2] != 0u);
        const ScaledPos kMinSub = ScaledPos::fromDouble(std::numeric_limits<double>::denorm_min());

        for (size_t ci = 0u; ci < poolChunkCount; ++ci) {
            const ScaledPos& pool = poolChunks[ci];
            ScaledPos remPool = pool;
            if (sumExceedsOne) {
                for (size_t i = 0; i < stagedMatches.size(); ++i) {
                    const double g = clampNonneg(stepRep.matches[i].gain);
                    if (!(g > 0.0) || pool.isZero()) {
                        stagedMatches[i].quantity = ScaledPos::zero();
                        stagedMatches[i].denom    = ScaledPos::one();
                        continue;
                    }
                    stagedMatches[i].quantity = pool.mulDown(ScaledPos::fromDouble(g));
                    stagedMatches[i].denom    = gainSumUp;
                }
                remPool = ScaledPos::zero();
            } else {
                for (size_t i = 0; i < stagedMatches.size(); ++i) {
                    const double g = clampNonneg(stepRep.matches[i].gain);
                    stagedMatches[i].denom = ScaledPos::one();
                    stagedMatches[i].quantity = (!(g > 0.0) || pool.isZero())
                        ? ScaledPos::zero()
                        : pool.mulDown(ScaledPos::fromDouble(g));
                }
                if (fullMatch || pool.isZero()) {
                    remPool = ScaledPos::zero();
                } else {
                    const ScaledPos restEntitle = pool.mulDown(wRest);
                    const ScaledPos restGlobal  = ScaledPos::subSumExactOrderedDown(pool, stagedMatches.size(), [&](size_t i) noexcept {
                        return stagedMatches[i].quantity;
                    }, scratchScaledPos.data(), scratchScaledPos.size());
                    remPool = ScaledPos::minVal(restEntitle, restGlobal);
                }
            }
            const ScaledPos muRest = fullMatch ? ScaledPos::zero() : remPool;

            for (size_t i = 0; i < stagedMatches.size(); ++i) {
                auto& sm = stagedMatches[i];
                distributeEdgesNoAlloc(*graph, matchEdgeIds, matchFull, graph->exitRemWeight[v][1],
                                       sm.quantity, sm.allocs, sm.rem,
                                       scratchScaledPos.data(), scratchScaledPos.size());
            }
            ScaledPos restRem = ScaledPos::zero();
            distributeEdgesNoAlloc(*graph, restEdgeIds, restFull, graph->exitRemWeight[v][2],
                                   muRest, restAllocs, restRem,
                                   scratchScaledPos.data(), scratchScaledPos.size());

            // C5 row 5: When a closing OUT leaves a sub-DBL_TRUE_MIN residual and an open persistent
            // RestSpill channel for the same stream already carries sub-DBL_TRUE_MIN mass, accumulate into it
            // so 0.5m + 0.5m emits exact m.
            bool reuseSubnormalRest = false;
            if (!restCont && !restRem.isZero() && ScaledPos::cmpExact(restRem, kMinSub) < 0) {
                if (const auto* existingU = findOpenUnhandled(m0, restPKeyIdx)) {
                    if (!existingU->pendingAmt.isZero() &&
                        ScaledPos::cmpExact(existingU->pendingAmt, kMinSub) < 0) {
                        reuseSubnormalRest = true;
                    }
                }
            }
            const std::optional<uint32_t> restPKey =
                (!restRem.isZero() && (restCont || reuseSubnormalRest))
                    ? std::optional<uint32_t>(restPKeyIdx) : std::nullopt;

            allMatchToks.clear();
            for (auto& sm : stagedMatches) {
                slotToks.clear();
                routeAllocated(m0, sm.hitLocus, matchCont, sm.slotSkIdx, exitRemDtS, sm.allocs,
                               exitZeroHops, outRef, !zeroTime,
                               trackMatches ? &sm.zeroRejPool : nullptr, &matchSparePools,
                               matchCont ? std::optional<ScaledPos>(exitSpanS) : std::nullopt,
                               &slotToks, sm.denom);
                for (auto& tk : slotToks) allMatchToks.push_back(std::move(tk));
            }
            if (!allMatchToks.empty()) {
                pendingTokens.insert(pendingTokens.begin(),
                                     std::make_move_iterator(allMatchToks.begin()),
                                     std::make_move_iterator(allMatchToks.end()));
            }

            routeAllocated(m0, emitLoc, restCont, skIdx, exitRemDtS, restAllocs, exitZeroHops, outRef,
                           !zeroTime, zeroTime ? &restZeroRejPool : nullptr, &flowRestSparePools,
                           restCont ? std::optional<ScaledPos>(exitSpanS) : std::nullopt);

            for (auto& sm : stagedMatches) {
                const ScaledPos smRemEff = (ScaledPos::cmpExact(sm.denom, ScaledPos::one()) == 0)
                    ? sm.rem : sm.rem.divDown(sm.denom);
                const std::optional<uint32_t> matchPKey =
                    (!smRemEff.isZero() && matchCont) ? std::optional<uint32_t>(sm.pKeyIdx) : std::nullopt;
                emitUnhandled(m0, spillDtS, smRemEff, sm.hitLocus, matchPKey, v);
            }
            emitUnhandled(m0, spillDtS, restRem, emitLoc, restPKey, v);
        }
        ledger[m0].absorbed = ledger[m0].absorbed + absorbedAmt;

        if (closing) {
            dispatchCloseOut(handler, cid, m0, cId, closeReason, &paramsVec, chInLoc, emitLoc);
            outChannels[idx].inLocus           = AlignedLocusBuf(alloc);
            outChannels[idx].outLocus          = AlignedLocusBuf(alloc);
            outChannels[idx].hasCustomOutLocus = false;
            outChannels[idx].zeroRejected      = ZeroVisits(alloc);
        }
    };
    commit();
}

/* ========================================================================= */
/* LIF Exact-Substep Scheduling, Alignment, Coalescing & Decay               */
/* ========================================================================= */

std::optional<uint32_t> OgmrExecutionImpl::firstReadyLif() const noexcept {
    std::optional<uint32_t> best;
    ScaledPos earliest = ScaledPos::zero();
    const ScaledPos activeTickDtS = ScaledPos::fromDouble(clampNonneg(activeTickDt));
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        if (!isLifReady(v)) continue;
        const ScaledPos rem = nodeFireRemDt[v].value_or(activeTickDtS);
        if (!best || ScaledPos::cmpExact(rem, earliest) > 0) {
            earliest = rem;
            best = v;
        }
    }
    return best;
}

bool OgmrExecutionImpl::hasReadyLifNode() const noexcept {
    return firstReadyLif().has_value();
}

bool OgmrExecutionImpl::upstreamLiveFor(uint32_t v) const noexcept {
    for (const auto& c : inChannels) {
        if (!c.closed && coreReach(*graph, c.targetNode, v)) return true;
    }
    for (const auto& b : intBufs) {
        if (b.isPos() && coreReach(*graph, b.targetNode, v)) return true;
    }
    for (const auto& t : pendingTokens) {
        if (coreReach(*graph, t.targetNode, v)) return true;
    }
    for (const auto& c : outChannels) {
        if (!c.closed && c.q.isPos()) {
            for (uint32_t ei : graph->outEdgeIndices[c.nodeIdx]) {
                if (graph->edges[ei].weight > 0.0 && coreReach(*graph, graph->edges[ei].toNode, v)) {
                    return true;
                }
            }
        }
    }
    for (uint32_t u = 0; u < graph->nCV; ++u) {
        if (u == v) continue;
        if (isLifReady(u) && coreReach(*graph, u, v)) {
            return true;
        }
    }
    return false;
}

void OgmrExecutionImpl::decayAllNodes(double dTau, bool useRemaining) {
    if (!(dTau > 0.0)) {
        if (!useRemaining) fixedDecayCursor = graph->nCV;
        return;
    }
    const ScaledPos dTauS = ScaledPos::fromDouble(dTau);
    const double qEps = clampNonneg(quantumEpsilon);
    const uint32_t startV = useRemaining ? 0u : fixedDecayCursor;
    for (uint32_t v = startV; v < graph->nCV; ++v) {
        const auto& cn = graph->nodes[v];
        if (cn.kind != CoreNodeKind::Lif) {
            if (!useRemaining) fixedDecayCursor = v + 1u;
            continue;
        }
        const ScaledPos effDt = useRemaining
            ? dTauS.sub(nodeDecayedDt[v]).value_or(ScaledPos::zero())
            : dTauS;
        const ScaledPos curA = nodeAcc[v];
        const ScaledPos thetaS = ScaledPos::fromDouble(cn.threshold);
        if (effDt.isZero()) {
            if (cn.leak > 0.0 && !curA.isZero() && ScaledPos::cmpExact(curA, thetaS) < 0 &&
                !upstreamLiveFor(v) && isBelowQuantumCutoff(curA, qEps, thetaS)) {
                leakNode(v, curA, ScaledPos::zero(), true);
            }
            if (!useRemaining) fixedDecayCursor = v + 1u;
            continue;
        }
        if (cn.leak > 0.0 && !curA.isZero() && ScaledPos::cmpExact(curA, thetaS) < 0) {
            const DecaySplit ds = computeDecaySplit(curA, cn.leak, effDt);
            const bool belowQ = isBelowQuantumCutoff(ds.rem, qEps, thetaS);
            const bool flushAll = !upstreamLiveFor(v) && belowQ;
            const ScaledPos delta = flushAll ? curA : ds.loss;
            const ScaledPos targetAcc = flushAll ? ScaledPos::zero() : ds.rem;
            leakNodeTo(v, delta, targetAcc, effDt, true);
            nodeDecayedDt[v] = dTauS;
        }
        if (!useRemaining) fixedDecayCursor = v + 1u;
    }
}

bool OgmrExecutionImpl::hasUpstreamReadyStage2(const CoreVec<uint32_t>& steppedEdges, double tickDt, uint32_t v) const noexcept {
    if (tickDt > 0.0) {
        for (const auto& b : intBufs) {
            if (b.isPos() && !b.availDt.isZero() && !vecContainsU32(steppedEdges, b.edgeId) &&
                coreReach(*graph, b.targetNode, v)) {
                return true;
            }
        }
    }
    for (const auto& c : outChannels) {
        if (outChReadyForStage2(c) && coreReach(*graph, c.nodeIdx, v)) {
            return true;
        }
    }
    for (const auto& t : pendingTokens) {
        if (graph->nodes[t.targetNode].kind == CoreNodeKind::WorldOut &&
            coreReach(*graph, t.targetNode, v)) {
            return true;
        }
    }
    return false;
}

bool OgmrExecutionImpl::isDeferredExactLifToken(const CoreVec<uint32_t>& steppedEdges, double tickDt,
                                                const RuntimeToken& tok) const noexcept {
    const auto& nd = graph->nodes[tok.targetNode];
    return (tok.measureIdx == nd.measureIdx) &&
           (nd.kind == CoreNodeKind::Lif) &&
           hasUpstreamReadyStage2(steppedEdges, tickDt, tok.targetNode);
}

bool OgmrExecutionImpl::hasStrictUpstreamPendingTok(const RuntimeToken& tok) const noexcept {
    const auto& nd = graph->nodes[tok.targetNode];
    if (tok.measureIdx != nd.measureIdx || nd.kind != CoreNodeKind::Lif) return false;
    for (const auto& other : pendingTokens) {
        if (coreReach(*graph, other.targetNode, tok.targetNode) &&
            !coreReach(*graph, tok.targetNode, other.targetNode)) {
            return true;
        }
    }
    return false;
}

std::optional<ScaledPos> OgmrExecutionImpl::findNextLifRemDt(uint32_t v, uint32_t m, const ScaledPos& curRemDt,
                                                       const CoreVec<RuntimeToken>* toks) const noexcept {
    const auto& list = toks ? *toks : pendingTokens;
    std::optional<ScaledPos> best;
    for (const auto& x : list) {
        if (x.targetNode != v || x.measureIdx != m) continue;
        const ScaledPos boundary = (x.isContinuous && ScaledPos::cmpExact(x.remDt, curRemDt) == 0)
            ? x.remDt.sub(x.effSpan()).value_or(ScaledPos::zero()) : x.remDt;
        if (!boundary.isZero() && ScaledPos::cmpExact(boundary, curRemDt) < 0) {
            if (!best || ScaledPos::cmpExact(boundary, *best) > 0) best = boundary;
        }
    }
    return best;
}

std::optional<OgmrExecutionImpl::LifEventInfo> OgmrExecutionImpl::lifNextEventOpt(
    const RuntimeToken& tok, double tickDt) const noexcept {
    const uint32_t v = tok.targetNode, m = tok.measureIdx;
    const auto& nd = graph->nodes[v];
    if (nd.kind != CoreNodeKind::Lif || m != nd.measureIdx || !(nd.threshold > 0.0)) return std::nullopt;

    ScaledPos maxRem = tok.remDt;
    for (const auto& x : pendingTokens) {
        if (x.targetNode == v && x.measureIdx == m && ScaledPos::cmpExact(x.remDt, maxRem) > 0) maxRem = x.remDt;
    }
    using TD = ScaledPos::ScaledTD;
    const ScaledPos tickDtS = ScaledPos::fromDouble(clampNonneg(tickDt));
    const ScaledPos tStart = tickDtS.sub(maxRem).value_or(ScaledPos::zero());
    const TD tickDtTD = TD::fromScaledPos(tickDtS);
    const TD maxRemTD = TD::fromScaledPos(maxRem);
    const TD tStartRawTD = TD::sub(tickDtTD, maxRemTD);
    const TD tStartTD = tStartRawTD.isPos() ? tStartRawTD : TD{};
    // V37-R3: Carried history reflects actual prior numerical state on node `v` (non-zero accumulator
    // or prior decay/substep activity), NOT merely a nonzero first-arrival start time `tStart > 0`!
    const bool histBase = !nodeAcc[v].isZero() || !nodeDecayedDt[v].isZero();
    if (isLifReady(v)) {
        return LifEventInfo{maxRem, tStart, true, ScaledPos::zero(), ScaledPos::zero(), false,
                            tStartTD, maxRemTD, false, histBase};
    }

    bool hasDisc = false;
    for (const auto& x : pendingTokens) {
        if (x.targetNode == v && x.measureIdx == m &&
            ScaledPos::cmpExact(x.remDt, maxRem) == 0 && !x.isContinuous) {
            hasDisc = true;
            break;
        }
    }
    if (hasDisc) {
        return LifEventInfo{maxRem, tStart, true, ScaledPos::zero(), ScaledPos::zero(), false,
                            tStartTD, maxRemTD, false, histBase};
    }

    const ScaledPos thetaS = ScaledPos::fromDouble(nd.threshold);
    const ScaledPos preDecay = tStart.sub(nodeDecayedDt[v]).value_or(ScaledPos::zero());
    const ScaledPos stepPre = ScaledPos::minVal(preDecay, tickDtS.sub(nodeDecayedDt[v]).value_or(ScaledPos::zero()));
    const ScaledPos aPre = (nd.leak > 0.0 && !nodeAcc[v].isZero() &&
                            ScaledPos::cmpExact(nodeAcc[v], thetaS) < 0 && !stepPre.isZero())
        ? computeDecayRetained(nodeAcc[v], nd.leak, stepPre)
        : nodeAcc[v];

    ScaledPos minSpan = ScaledPos::inf();
    for (const auto& x : pendingTokens) {
        if (x.targetNode == v && x.measureIdx == m &&
            ScaledPos::cmpExact(x.remDt, maxRem) == 0 && x.isContinuous) {
            minSpan = ScaledPos::minVal(minSpan, x.effSpan());
        }
    }
    const auto nextOpt = findNextLifRemDt(v, m, maxRem);
    const ScaledPos rNext = nextOpt.value_or(ScaledPos::zero());
    const ScaledPos rawWinDt = maxRem.sub(rNext).value_or(ScaledPos::zero());
    const ScaledPos winDt = !minSpan.isInf ? ScaledPos::minVal(minSpan, rawWinDt) : rawWinDt;
    // V3-B1 + V3-B2: Shared exact window contribution + unlimited zero-heap common-denominator aggregation.
    const ScaledPos winAmt = sumDeferredGroups(pendingTokens.size(), [&](size_t i) noexcept -> std::pair<ScaledPos, ScaledPos> {
        const auto& x = pendingTokens[i];
        if (x.targetNode == v && x.measureIdx == m &&
            ScaledPos::cmpExact(x.remDt, maxRem) == 0 && x.isContinuous && !x.effSpan().isZero()) {
            return {computeExactLifWindowAmount(x.amount, winDt, x.effSpan()), x.amountDenom};
        }
        return {ScaledPos::zero(), ScaledPos::one()};
    }, scratchPairs.data(), scratchPairs.size());
    const TD rNextTD = TD::fromScaledPos(rNext);
    const TD bndElRawTD = TD::sub(tickDtTD, rNextTD);
    const TD bndElTD = bndElRawTD.isPos() ? bndElRawTD : TD{};
    const auto boundary = !rNext.isZero()
        ? std::make_optional(LifEventInfo{rNext, tickDtS.sub(rNext).value_or(ScaledPos::zero()), false, winDt,
                                          ScaledPos::zero(), false, bndElTD, rNextTD, false, histBase})
        : std::nullopt;
    if (ScaledPos::cmpExact(aPre, thetaS) < 0 && !maxRem.isZero() && !winAmt.isZero()) {
        const ScaledPos availDecay = tickDtS.sub(nodeDecayedDt[v] + stepPre).value_or(ScaledPos::zero());
        const ScaledPos effWinDecay = ScaledPos::minVal(winDt, availDecay);
        if (const auto sol = solveLifCrossing(effWinDecay, thetaS, nd.leak, aPre, winAmt, maxRem, winDt, winDt,
                                              ScaledPos::zero(), ScaledPos::one(), ScaledPos::zero(), ScaledPos::one(),
                                              ScaledPos::zero(), ScaledPos::one(),
                                              nd.leak > 0.0 ? nullptr : &nodeAccExact[v])) {
            const ScaledPos need = thetaS.sub(aPre).value_or(ScaledPos::zero());
            const ScaledPos needUp = thetaS.subUp(aPre).value_or(need);
            // V32-R2 + V35-R4 + V36-R3: Retain full 159-bit ScaledTD ordering endpoints, explicit carried-history
            // provenance, and exact monotonic ratio (for zero-leak exact-need AND fresh zero-state positive-leak!).
            const ScaledPos evElapsed = ScaledPos::minVal(tStart + sol->orderTau0, tickDtS);
            const TD sumElTD = TD::add(tStartTD, sol->orderTauTD);
            const TD evElTD  = TD::sub(sumElTD, tickDtTD).isPos() ? tickDtTD : sumElTD;
            const bool isZeroLk = !(nd.leak > 0.0);
            const bool exactMono = !need.isZero() && (ScaledPos::cmpExact(need, needUp) == 0) &&
                                   (isZeroLk ? (aPre.lo == 0.0 && aPre.lo2 == 0.0) : aPre.isZero());
            const bool carried = histBase || !aPre.isZero();
            return LifEventInfo{sol->orderRemAfter, evElapsed, true, sol->tau0, need, isZeroLk,
                                evElTD, sol->orderRemTD, exactMono, carried, nd.leak, maxRem, winDt, need, winAmt};
        }
    }
    return boundary;
}

void OgmrExecutionImpl::promotePassThrough() noexcept {
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& t = pendingTokens[i];
        const auto& nd = graph->nodes[t.targetNode];
        if (t.measureIdx != nd.measureIdx || nd.kind == CoreNodeKind::Router) {
            if (i > 0) std::rotate(pendingTokens.begin(), pendingTokens.begin() + i, pendingTokens.begin() + i + 1);
            return;
        }
    }
}

void OgmrExecutionImpl::promoteEarliestLifEvent(const CoreVec<uint32_t>* deferStepped, double tickDt) noexcept {
    if (pendingTokens.size() < 2u) return;
    const auto& head = pendingTokens.front();
    const auto& nd = graph->nodes[head.targetNode];
    if (nd.kind != CoreNodeKind::Lif || nd.measureIdx != head.measureIdx ||
        (deferStepped && isDeferredExactLifToken(*deferStepped, tickDt, head))) {
        return;
    }
    using TD = ScaledPos::ScaledTD;
    auto compareLifEv = [](const LifEventInfo& a, const LifEventInfo& b) noexcept -> int {
        // V35-R4 + V36-R3: Certified exact cross-multiplication for simultaneous-window crossings with
        // equal leak (both zero-leak exact-need AND fresh zero-state equal positive-leak where
        // tau = -(1/gamma)*ln(1 - gamma*theta*winDt/amt) is strictly monotone in theta/amt!).
        if (a.hasExactMonoRatio && b.hasExactMonoRatio &&
            a.monoLeak == b.monoLeak &&
            ScaledPos::cmpExact(a.linMaxRem, b.linMaxRem) == 0 &&
            ScaledPos::cmpExact(a.linWinDt, b.linWinDt) == 0) {
            return ScaledPos::exactProdDiffSign(a.linNeed, b.linAmt, b.linNeed, a.linAmt);
        }
        // Dual-endpoint 159-bit ScaledTD comparison with explicit history-grounded tie tolerance (V36-R3 + V37-R3):
        // - Only events carrying prior-tick/prior-substep historical state on node `v` use 2^-103;
        // - Fresh cross-gamma positive-leak roots use 2^-144 (strictly separating delayed first-arrival
        //   races through gamma ~ 2^-130 while retaining >10 bits of safety margin over 159-bit ScaledTD);
        // - Fresh exact/zero-leak comparisons use 2^-148.
        const bool aTransc = a.direct && !a.isZeroLeakCross && !a.cutSpan.isZero();
        const bool bTransc = b.direct && !b.isZeroLeakCross && !b.cutSpan.isZero();
        const double tol = (a.hasCarriedHistory || b.hasCarriedHistory)
            ? std::ldexp(1.0, -103)
            : ((aTransc || bTransc) ? std::ldexp(1.0, -144) : std::ldexp(1.0, -148));
        if (TD::cmpRel(a.orderElapsedTD, b.orderElapsedTD, tol) == 0 &&
            TD::cmpRel(a.orderRemTD, b.orderRemTD, tol) == 0) {
            return 0;
        }
        const TD minEl = TD::minVal(a.orderElapsedTD, b.orderElapsedTD);
        const TD minRm = TD::minVal(a.orderRemTD, b.orderRemTD);
        if (TD::cmpExact(minEl, minRm) <= 0) {
            const int ec = TD::cmpExact(a.orderElapsedTD, b.orderElapsedTD);
            if (ec != 0) return ec;
            return TD::cmpExact(b.orderRemTD, a.orderRemTD);
        }
        const int rc = TD::cmpExact(b.orderRemTD, a.orderRemTD);
        if (rc != 0) return rc;
        return TD::cmpExact(a.orderElapsedTD, b.orderElapsedTD);
    };

    size_t bestIdx = 0;
    bool hasBest = false;
    LifEventInfo bestEv{};
    bool bestIndep = false;
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& t = pendingTokens[i];
        if (deferStepped && isDeferredExactLifToken(*deferStepped, tickDt, t)) continue;
        const auto ev = lifNextEventOpt(t, tickDt);
        if (!ev) continue;
        const bool indep = !hasStrictUpstreamPendingTok(t);
        int cmp = -1;
        if (hasBest) cmp = compareLifEv(*ev, bestEv);
        const bool curEarlier = hasBest && (cmp < 0);
        const bool tie = hasBest && (cmp == 0);
        if (!hasBest || curEarlier ||
            (tie && ((indep && !bestIndep) || (indep == bestIndep && ev->direct && !bestEv.direct)))) {
            hasBest = true;
            bestIdx = i;
            bestEv = *ev;
            bestIndep = indep;
        }
    }
    if (hasBest && bestIdx > 0) {
        std::rotate(pendingTokens.begin(), pendingTokens.begin() + bestIdx, pendingTokens.begin() + bestIdx + 1);
    }
}

void OgmrExecutionImpl::promoteEarliestLifWindow(const CoreVec<uint32_t>* deferStepped, double tickDt) noexcept {
    if (stepMode != OGMR_STEP_MODE_EXACT_SUBSTEP || pendingTokens.empty()) return;
    const auto& head = pendingTokens.front();
    if (deferStepped && isDeferredExactLifToken(*deferStepped, tickDt, head)) return;
    const uint32_t v = head.targetNode, m = head.measureIdx;
    const auto& nd = graph->nodes[v];
    if (nd.kind != CoreNodeKind::Lif || m != nd.measureIdx) return;

    ScaledPos maxRem = head.remDt;
    for (size_t i = 1; i < pendingTokens.size(); ++i) {
        const auto& x = pendingTokens[i];
        if (x.targetNode == v && x.measureIdx == m && ScaledPos::cmpExact(x.remDt, maxRem) > 0) maxRem = x.remDt;
    }
    bool hasDisc = false;
    for (const auto& x : pendingTokens) {
        if (x.targetNode == v && x.measureIdx == m &&
            ScaledPos::cmpExact(x.remDt, maxRem) == 0 && !x.isContinuous) {
            hasDisc = true;
            break;
        }
    }
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& x = pendingTokens[i];
        if (x.targetNode == v && x.measureIdx == m &&
            ScaledPos::cmpExact(x.remDt, maxRem) == 0 && (!hasDisc || !x.isContinuous)) {
            if (i > 0) std::rotate(pendingTokens.begin(), pendingTokens.begin() + i, pendingTokens.begin() + i + 1);
            return;
        }
    }
}

CoreVec<RuntimeToken> OgmrExecutionImpl::stageAlignedLifTokens(const CoreVec<RuntimeToken>& src,
                                                         std::optional<LifEventInfo> mixedEv) {
    if (stepMode != OGMR_STEP_MODE_EXACT_SUBSTEP || src.size() < 2u) return src;
    const auto& head = src.front();
    const auto& nd = graph->nodes[head.targetNode];
    if (!head.isContinuous || nd.kind != CoreNodeKind::Lif || head.measureIdx != nd.measureIdx) return src;

    ScaledPos width = head.effSpan();
    for (size_t i = 1; i < src.size(); ++i) {
        const auto& x = src[i];
        if (x.isContinuous && x.targetNode == head.targetNode && x.measureIdx == head.measureIdx &&
            ScaledPos::cmpExact(x.remDt, head.remDt) == 0) {
            width = ScaledPos::minVal(width, x.effSpan());
        }
    }
    const ScaledPos span = (mixedEv && !mixedEv->cutSpan.isZero())
        ? ScaledPos::minVal(width, mixedEv->cutSpan)
        : (mixedEv ? ScaledPos::minVal(width, head.remDt.sub(mixedEv->rem).value_or(ScaledPos::zero())) : width);
    if (span.isZero()) return src;

    const auto needsSplit = [&](const RuntimeToken& x) noexcept {
        return x.isContinuous && x.targetNode == head.targetNode && x.measureIdx == head.measureIdx &&
               ScaledPos::cmpExact(x.remDt, head.remDt) == 0 &&
               ScaledPos::cmpExact(span, x.effSpan()) < 0;
    };
    size_t splits = 0;
    for (const auto& x : src) {
        if (needsSplit(x)) ++splits;
    }
    if (splits == 0u) return src;

    CoreVec<RuntimeToken> aligned(alloc);
    aligned.reserve(checkedAddSize(src.size(), splits));
    CoreVec<uint8_t> part1Mask(alloc);
    part1Mask.reserve(checkedAddSize(src.size(), splits));
    ScaledPos maxAmt1 = ScaledPos::zero();
    size_t maxPart1Idx = SIZE_MAX;
    size_t maxPart2Idx = SIZE_MAX;
    for (const auto& x : src) {
        if (!needsSplit(x)) {
            // C1: Preserve deferred MATCH denominators through alignment so stageCoalescedTokens and
            // complementary merge aggregate compatible numerators over their shared denominator BEFORE dividing.
            aligned.push_back(x);
            part1Mask.push_back(0u);
            continue;
        }
        const ScaledPos fS = ScaledPos::minVal(span / x.effSpan(), ScaledPos::one());
        // B1 + C1 + H18 + V38-R1: Split raw numerator directly by exact ratio (span / x.effSpan()) without
        // pre-rounding fS so exact cancellations like (3/8)*(1/8)/(3/4) = 1/16 remain bit-exact while
        // preserving exact(amt1 + amt2) == exact(x.amount) and amountDenom!
        const auto [amt1, amt2] = exactScaledSplitRatio(x.amount, span, x.effSpan());
        const ScaledPos effAmt1 = x.amountDenom.isOneExact() ? amt1 : amt1.divDown(x.amountDenom);
        const ScaledPos fRemS = ScaledPos::one().sub(fS).value_or(ScaledPos::zero());
        auto makePortion = [&](const ScaledPos& a, const ScaledPos& frac,
                               const ScaledPos& rem, const ScaledPos& sp) {
            RuntimeToken p(alloc);
            p.targetNode   = x.targetNode;
            p.measureIdx   = x.measureIdx;
            p.amount       = a;
            p.amountDenom  = x.amountDenom;
            p.refScale     = frac * x.refScale;
            p.locus        = x.locus;
            p.isContinuous = x.isContinuous;
            p.cleanCredit  = x.cleanCredit;
            p.streamKeyIdx = x.streamKeyIdx;
            p.remDt        = rem;
            p.spanDt       = sp;
            p.zeroHops     = x.zeroHops;
            p.zeroRejected = x.zeroRejected;
            p.lociWeights.reserve(x.lociWeights.size());
            for (const auto& wl : x.lociWeights) p.lociWeights.emplace_back(alloc, wl.locus, frac * wl.weight);
            return p;
        };
        const size_t idx1 = aligned.size();
        if (!amt1.isZero()) {
            aligned.push_back(makePortion(amt1, fS, x.remDt, span));
            part1Mask.push_back(1u);
        }
        const size_t idx2 = aligned.size();
        if (!amt2.isZero()) {
            aligned.push_back(makePortion(amt2, fRemS,
                                          x.remDt.sub(span).value_or(ScaledPos::zero()),
                                          x.effSpan().sub(span).value_or(ScaledPos::zero())));
            part1Mask.push_back(0u);
            if (ScaledPos::cmpExact(effAmt1, maxAmt1) > 0) {
                maxAmt1 = effAmt1;
                maxPart1Idx = idx1;
                maxPart2Idx = idx2;
            }
        }
    }
    ensureScratchSize(scratchPairs, aligned.size());
    const ScaledPos splitAmt1Total = sumDeferredGroups(aligned.size(), [&](size_t i) noexcept -> std::pair<ScaledPos, ScaledPos> {
        if (!part1Mask[i]) return {ScaledPos::zero(), ScaledPos::one()};
        return {aligned[i].amount, aligned[i].amountDenom};
    }, scratchPairs.data(), scratchPairs.size());
    // H8 + H18: Exact-complement mass transfer so complementary zero-leak pieces hit theta without losing mass.
    if (mixedEv && mixedEv->isZeroLeakCross && !mixedEv->crossingNeed.isZero() &&
        maxPart1Idx < aligned.size() && maxPart2Idx < aligned.size() &&
        ScaledPos::cmpExact(splitAmt1Total, mixedEv->crossingNeed) < 0) {
        const ScaledPos deficit = mixedEv->crossingNeed.sub(splitAmt1Total).value_or(ScaledPos::zero());
        const ScaledPos maxCorr = ScaledPos::fromDouble(
            8.0 * static_cast<double>(splits) * std::numeric_limits<double>::epsilon()) * mixedEv->crossingNeed;
        aligned[maxPart1Idx].materializeAmount();
        aligned[maxPart2Idx].materializeAmount();
        const ScaledPos old2 = aligned[maxPart2Idx].amount;
        if (ScaledPos::cmpExact(deficit, maxCorr) <= 0 && ScaledPos::cmpExact(deficit, old2) < 0) {
            const ScaledPos old1 = aligned[maxPart1Idx].amount;
            const auto [actualTransfer, new2] = finishExactScaledSplit(old2, deficit, true);
            if (!actualTransfer.isZero()) {
                const ScaledPos new1 = old1 + actualTransfer;
                if (ScaledPos::cmpExact(new1, old1) > 0 &&
                    ScaledPos::cmpExact(new2, old2) < 0 &&
                    ScaledPos::cmpExactSumVs(old1, actualTransfer, new1) == 0) {
                    aligned[maxPart1Idx].amount = new1;
                    aligned[maxPart2Idx].amount = new2;
                }
            }
        }
    }
    return aligned;
}

void OgmrExecutionImpl::promoteCascadeReady(const CoreVec<uint32_t>* deferStepped, double tickDt) noexcept {
    promotePassThrough();
    if (stepMode != OGMR_STEP_MODE_EXACT_SUBSTEP || pendingTokens.empty()) return;
    if (deferStepped) {
        for (size_t i = 0; i < pendingTokens.size(); ++i) {
            if (!isDeferredExactLifToken(*deferStepped, tickDt, pendingTokens[i])) {
                if (i > 0) std::rotate(pendingTokens.begin(), pendingTokens.begin() + i, pendingTokens.begin() + i + 1);
                break;
            }
        }
    }
    for (size_t i = 0; i < pendingTokens.size(); ++i) {
        const auto& tok = pendingTokens[i];
        const bool isDef = (deferStepped != nullptr) && isDeferredExactLifToken(*deferStepped, tickDt, tok);
        if (!isDef && !hasStrictUpstreamPendingTok(tok)) {
            if (i > 0) std::rotate(pendingTokens.begin(), pendingTokens.begin() + i, pendingTokens.begin() + i + 1);
            break;
        }
    }
    promoteEarliestLifEvent(deferStepped, tickDt);
    promoteEarliestLifWindow(deferStepped, tickDt);
}

CoreVec<RuntimeToken> OgmrExecutionImpl::stageCoalescedTokens(const CoreVec<RuntimeToken>& src) {
    if (src.size() <= 1u) return src;
    const auto& h = src.front();
    const auto& nd = graph->nodes[h.targetNode];
    if (nd.kind == CoreNodeKind::Router) return src;

    const uint32_t hNode = h.targetNode, hMeas = h.measureIdx, hSk = h.streamKeyIdx, hZh = h.zeroHops;
    const bool hCont = h.isContinuous, hClean = h.cleanCredit, hUnm = h.zeroRejected.empty();
    const ScaledPos hRem = h.remDt, hSpan = h.spanDt;
    const bool hSelfRej = (nd.kind == CoreNodeKind::WorldOut) && h.blockedAt(hNode);

    auto canCoalesce = [&](const RuntimeToken& x) noexcept -> bool {
        if (x.cleanCredit != hClean || x.zeroRejected.empty() != hUnm) return false;
        if (nd.kind == CoreNodeKind::Lif) {
            return x.targetNode == hNode && x.measureIdx == hMeas && x.isContinuous == hCont &&
                   ScaledPos::cmpExact(x.remDt, hRem) == 0 && ScaledPos::cmpExact(x.spanDt, hSpan) == 0;
        }
        return hCont && x.isContinuous && x.targetNode == hNode && x.measureIdx == hMeas &&
               x.streamKeyIdx == hSk && ScaledPos::cmpExact(x.remDt, hRem) == 0 &&
               ScaledPos::cmpExact(x.spanDt, hSpan) == 0 &&
               x.blockedAt(hNode) == hSelfRej && (x.zeroHops >= graph->nCV) == (hZh >= graph->nCV);
    };

    CoreVec<uint8_t> mergedMask(src.size(), 0u, alloc);
    bool any = false;
    ScaledPos runningAmt = h.effectiveAmount();
    for (size_t i = 1; i < src.size(); ++i) {
        if (!canCoalesce(src[i])) continue;
        // Preserve >1015-bit sparse tokens targeting WorldOut so OutChState::q (48-limb ShewchukPosAcc)
        // absorbs both without 3-limb ScaledPos truncation (e.g. DBL_MAX + 128).
        if (nd.kind == CoreNodeKind::WorldOut) {
            const ScaledPos xEff = src[i].effectiveAmount();
            if (runningAmt.isFinitePos() && xEff.isFinitePos()) {
                const ScaledPos sumCand = runningAmt + xEff;
                if (ScaledPos::cmpExact(sumCand, runningAmt) == 0 ||
                    ScaledPos::cmpExact(sumCand, xEff) == 0) {
                    continue;
                }
                runningAmt = sumCand;
            }
        }
        // H36: ScaledPos never overflows on simultaneous 2^1023 streams, so coalescing is always preserved.
        mergedMask[i] = 1u;
        any = true;
    }
    if (!any) return src;

    CoreVec<WeightedLocus> allLoci(alloc);
    auto appendLoci = [&](const RuntimeToken& tok) {
        if (tok.lociWeights.empty()) allLoci.emplace_back(alloc, tok.locus, tok.effectiveAmount());
        else for (const auto& wl : tok.lociWeights) allLoci.emplace_back(alloc, wl.locus, wl.weight);
    };
    appendLoci(h);

    ScaledPos maxRef   = h.refScale;
    uint32_t maxZh     = h.zeroHops;
    ScaledPos maxRem   = h.remDt;
    ScaledPos maxSpan  = h.spanDt;
    ZeroVisits mergedZr = h.zeroRejected;

    for (size_t i = 1; i < src.size(); ++i) {
        if (!mergedMask[i]) continue;
        const auto& x = src[i];
        mergedZr.reserve(checkedAddSize(mergedZr.size(), x.zeroRejected.size()));
        appendVisits(mergedZr, x.zeroRejected);
        maxRef   = ScaledPos::maxVal(maxRef, x.refScale);
        maxZh    = std::max(maxZh, x.zeroHops);
        maxRem   = ScaledPos::maxVal(maxRem, x.remDt);
        maxSpan  = ScaledPos::maxVal(maxSpan, x.spanDt);
        appendLoci(x);
    }
    // V3-B1: Unlimited zero-heap common-denominator aggregation across head + all merged tokens.
    ensureScratchSize(scratchPairs, src.size());
    const ScaledPos totalAmt = sumDeferredGroups(src.size(), [&](size_t i) noexcept -> std::pair<ScaledPos, ScaledPos> {
        if (i == 0u || mergedMask[i]) return {src[i].amount, src[i].amountDenom};
        return {ScaledPos::zero(), ScaledPos::one()};
    }, scratchPairs.data(), scratchPairs.size());
    AlignedLocusBuf bestLoc = maxWeightLocusRef(h.locus, allLoci);

    CoreVec<RuntimeToken> rest(alloc);
    rest.reserve(src.size());
    RuntimeToken merged = src.front();
    merged.amount       = totalAmt;
    merged.amountDenom  = ScaledPos::one();
    merged.refScale     = maxRef;
    merged.zeroHops     = maxZh;
    merged.remDt        = maxRem;
    merged.spanDt       = maxSpan;
    merged.rateNum      = ScaledPos::zero();
    merged.rateDen      = ScaledPos::one();
    merged.locus        = std::move(bestLoc);
    merged.lociWeights  = std::move(allLoci);
    merged.zeroRejected = std::move(mergedZr);
    rest.push_back(std::move(merged));
    for (size_t i = 1; i < src.size(); ++i) {
        if (!mergedMask[i]) rest.push_back(src[i]);
    }
    return rest;
}

void OgmrExecutionImpl::coalesceWithHead() {
    if (pendingTokens.size() <= 1u) return;
    CoreVec<RuntimeToken> next = stageCoalescedTokens(pendingTokens);
    pendingTokens = std::move(next);
}

void OgmrExecutionImpl::resolveLifExactStep(uint32_t v, double theta, double gamma,
                                      double tickDt, uint32_t& fuel) {
    if (isLifReady(v)) {
        const ScaledPos rem = pendingTokens.front().remDt;
        if (fuel > 0u) --fuel;
        fireWhileReady(v, theta, rem, fuel);
        return;
    }

    const ScaledPos tickDtS = ScaledPos::fromDouble(clampNonneg(tickDt));
    const ScaledPos tRem = pendingTokens.front().remDt;
    const ScaledPos tStart = tickDtS.sub(tRem).value_or(ScaledPos::zero());
    const ScaledPos preDecay = tStart.sub(nodeDecayedDt[v]).value_or(ScaledPos::zero());
    decaySingleLifNode(v, theta, gamma, preDecay, tickDt);

    // H17: Stage mixed-stream alignment + coalescing into local workToks WITHOUT mutating pendingTokens
    // until all downstream allocations succeed inside applyLifExactWindow/accumulateHeadToNode commit.
    std::optional<LifEventInfo> mixedEv;
    {
        const auto& head0 = pendingTokens.front();
        if (head0.isContinuous) {
            for (size_t i = 1; i < pendingTokens.size(); ++i) {
                const auto& x = pendingTokens[i];
                if (x.isContinuous && x.targetNode == head0.targetNode && x.measureIdx == head0.measureIdx &&
                    ScaledPos::cmpExact(x.remDt, head0.remDt) == 0 &&
                    (x.cleanCredit != head0.cleanCredit || x.zeroRejected.empty() != head0.zeroRejected.empty())) {
                    mixedEv = lifNextEventOpt(head0, tickDt);
                    break;
                }
            }
        }
    }
    CoreVec<RuntimeToken> alignedToks = stageAlignedLifTokens(pendingTokens, mixedEv);
    CoreVec<RuntimeToken> workToks = stageCoalescedTokens(alignedToks);
    workToks.front().materializeAmount();

    const auto& tC = workToks.front();
    const ScaledPos aPre = nodeAcc[v];
    const ScaledPos thetaS = ScaledPos::fromDouble(theta);
    const ScaledPos availDecay = tickDtS.sub(nodeDecayedDt[v]).value_or(ScaledPos::zero());
    const uint32_t m0 = tC.measureIdx;
    const ScaledPos effSpan = tC.effSpan();
    const bool hClean = tC.cleanCredit;
    const bool hZrEmpty = tC.zeroRejected.empty();

    auto recordNearThresh = [&](const ScaledPos& val) noexcept {
        if (!(theta > 0.0)) return;
        const int cmp = ScaledPos::cmpExact(val, thetaS);
        const ScaledPos diff = (cmp >= 0) ? val.sub(thetaS).value_or(ScaledPos::zero())
                                          : thetaS.sub(val).value_or(ScaledPos::zero());
        if (gamma > 0.0) {
            if (ScaledPos::cmpExact(diff, ScaledPos::fromDouble(0.05) * ScaledPos::maxVal(thetaS, val)) <= 0) {
                sawPadeThreshold = true;
            }
        } else if (cmp != 0) {
            const ScaledPos tol = ScaledPos::fromDouble(32.0 * std::numeric_limits<double>::epsilon()) * thetaS;
            if (ScaledPos::cmpExact(diff, tol) <= 0) {
                sawNearThresholdUlp = true;
            }
        }
    };

    if (tC.isContinuous && theta > 0.0 && ScaledPos::cmpExact(aPre, thetaS) < 0 &&
        !tRem.isZero() && !tC.amount.isZero()) {
        const auto nextOpt = findNextLifRemDt(v, m0, tRem, &workToks);
        const ScaledPos rNext = nextOpt.value_or(ScaledPos::zero());
        const ScaledPos rawWinDt = tRem.sub(rNext).value_or(ScaledPos::zero());
        const ScaledPos winDt = nextOpt ? ScaledPos::minVal(effSpan, rawWinDt) : effSpan;
        // V3-B2: Shared exact window contribution matching `lifNextEventOpt` (ZERO 16*eps full-window promotion!).
        const bool coversFullSpan = !nextOpt || effSpan.isZero() || (ScaledPos::cmpExact(winDt, effSpan) >= 0);
        const ScaledPos winAmt = coversFullSpan ? tC.amount : computeExactLifWindowAmount(tC.amount, winDt, effSpan);
        const ScaledPos effWinDecay = ScaledPos::minVal(winDt, availDecay);
        const ScaledPos aAfterWin = (!effWinDecay.isZero() && gamma > 0.0)
            ? computeDecayRetained(aPre, gamma, effWinDecay) : aPre;
        const ScaledPos aEnd = aAfterWin + computeKeptGain(winAmt, gamma, winDt);

        recordNearThresh(aEnd);

        // V38-R2: Always pass the original active support `effSpan` (NEVER `winDt`!) so zero-leak
        // crossings on a sub-window `winDt < effSpan` preserve `remSpanAfter = (effSpan - winDt) + remWinCoupled`
        // matching Lean `Token.tailSpan` instead of compressing future stream mass into the current window!
        const ScaledPos winDtNum = coversFullSpan ? tC.spanDtNum : ScaledPos::zero();
        const ScaledPos winDtDen = coversFullSpan ? tC.spanDtDen : ScaledPos::one();
        const auto sol = (gamma > 0.0)
            ? solveLifCrossing(effWinDecay, thetaS, gamma, aPre, tC.amount, tRem, winDt, effSpan)
            : solveLifCrossing(effWinDecay, thetaS, gamma, aPre, winAmt, tRem, winDt, effSpan,
                               tC.remDtNum, tC.remDtDen, winDtNum, winDtDen,
                               tC.rateNum, tC.rateDen, &nodeAccExact[v]);
        if (sol) {
            ScaledPos tau0 = sol->tau0;
            ScaledPos remAfter = sol->remAfter;
            ScaledPos remSpanAfter = sol->remSpanAfter;
            ScaledPos remAfterNum = sol->remAfterNum;
            ScaledPos remAfterDen = sol->remAfterDen;
            ScaledPos amt1 = ScaledPos::zero();
            if (gamma <= 0.0) {
                ScaledPos::ShewchukPosAcc needAcc{};
                needAcc.add(thetaS);
                needAcc.subAcc(nodeAccExact[v]);
                amt1 = ScaledPos::minVal(needAcc.finishUp(), winAmt);
            } else if (effSpan.isZero()) {
                amt1 = tC.amount;
            } else {
                using TD = ScaledPos::ScaledTD;
                const TD amtTD     = TD::fromScaledPos(tC.amount);
                const TD effSpanTD = TD::fromScaledPos(effSpan);
                // V33-R2: For late crossings (tau0 >= effSpan/2) with positive remaining span, compute the
                // residual quantity amt2Down directly from remSpanAfter in 159-bit ScaledTD and derive the
                // conservative prefix amt1 = subUp(tC.amount, amt2Down) to avoid 3rd-limb cancellation within
                // the 106-bit operational domain (for sub-pad remainders where amt1 rounds to tC.amount,
                // sol->tau0 and sol->remAfter are still preserved independently below).
                if (!remSpanAfter.isZero() &&
                    ScaledPos::cmpExact(tau0, effSpan.mulDown(ScaledPos::fromDouble(0.5))) >= 0) {
                    const ScaledPos amt2Down = TD::div(
                        TD::mul(amtTD, TD::fromScaledPos(remSpanAfter)), effSpanTD).toScaledPosDown();
                    amt1 = amt2Down.isZero()
                        ? tC.amount
                        : ScaledPos::minVal(tC.amount.subUp(amt2Down).value_or(tC.amount), tC.amount);
                } else {
                    amt1 = ScaledPos::minVal(
                        TD::div(TD::mul(amtTD, TD::fromScaledPos(tau0)), effSpanTD).toScaledPosUp(),
                        tC.amount);
                }
            }
            // B5: Enforce positive-progress invariant (never accept a zero-mass split that stalls head token).
            if (amt1.isZero()) {
                amt1 = winAmt;
                tau0 = winDt;
                remAfter = tRem.sub(winDt).value_or(ScaledPos::zero());
                remSpanAfter = effSpan.sub(winDt).value_or(ScaledPos::zero());
                remAfterNum = ScaledPos::zero();
                remAfterDen = ScaledPos::one();
            }
            // V33-R2: Strictly separate token-quantity exhaustion (amt1 == tC.amount -> optT2 empty, no stall)
            // from crossing-time exhaustion (NEVER overwrite sol->tau0 or sol->remAfter > 0 with effSpan / 0!).
            amt1 = ScaledPos::minVal(amt1, tC.amount);
            applyLifExactWindow(workToks, v, theta, gamma, tickDt, true, amt1, tau0, remAfter,
                                tau0, false, ScaledPos::zero(), ScaledPos::zero(),
                                hClean, hZrEmpty, remAfter, fuel, gamma > 0.0, remSpanAfter,
                                remAfterNum, remAfterDen);
        } else if (nextOpt) {
            // V38-R1: Use exact-complement ratio split so non-crossing sub-window splits preserve
            // `exact(amt1 + amt2) == exact(tC.amount)` without 3rd-limb truncation on staggered streams!
            const ScaledPos splitAmt1 = coversFullSpan
                ? tC.amount
                : exactScaledSplitRatio(tC.amount, winDt, effSpan).first;
            const ScaledPos passAmt1 = (!splitAmt1.isZero()) ? splitAmt1 : winAmt;
            applyLifExactWindow(workToks, v, theta, gamma, tickDt, true, passAmt1, winDt, rNext,
                                winDt, true, tRem, effSpan, hClean, hZrEmpty, rNext, fuel);
        } else {
            const ScaledPos remAfter = tRem.sub(effSpan).value_or(ScaledPos::zero());
            applyLifExactWindow(workToks, v, theta, gamma, tickDt, false, ScaledPos::zero(),
                                ScaledPos::zero(), ScaledPos::zero(), tRem, true, tRem, effSpan,
                                hClean, hZrEmpty, remAfter, fuel);
        }
    } else {
        accumulateHeadToNode(gamma, &workToks);
        if (fuel > 0u) --fuel;
        recordNearThresh(nodeAcc[v]);
        if (isLifReady(v) && !nodeFireRemDt[v].has_value()) nodeFireRemDt[v] = tRem;
        fireWhileReady(v, theta, tRem, fuel);
    }
}

/* ========================================================================= */
/* Cascade, Stage-2 Causal Wave, Drain & Termination                         */
/* ========================================================================= */

void OgmrExecutionImpl::resolveCascade(double tickDt, uint32_t& fuel, const CoreVec<uint32_t>* deferStepped) {
    const ScaledPos tickDtS = ScaledPos::fromDouble(clampNonneg(tickDt));
    while (fuel > 0u) {
        if (const auto ready = firstReadyLif()) {
            const uint32_t v = *ready;
            const ScaledPos fireDt = nodeFireRemDt[v].value_or(tickDtS);
            const AlignedLocusBuf fireLoc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
            fireFromNode(v, ScaledPos::fromDouble(graph->nodes[v].threshold), fireDt, fireLoc);
            --fuel;
            continue;
        }
        if (pendingTokens.empty()) return;
        ensureScratchSize(scratchPairs, pendingTokens.size());
        promoteCascadeReady(deferStepped, tickDt);

        if (stepMode == OGMR_STEP_MODE_EXACT_SUBSTEP && deferStepped != nullptr &&
            isDeferredExactLifToken(*deferStepped, tickDt, pendingTokens.front())) {
            return;
        }

        const uint32_t v = pendingTokens.front().targetNode;
        const uint32_t tokM = pendingTokens.front().measureIdx;
        const ScaledPos tokRemDt = pendingTokens.front().remDt;
        const ScaledPos effRemDt = ScaledPos::minVal(tokRemDt, tickDtS);
        const auto& nd = graph->nodes[v];

        if (tokM != nd.measureIdx) {
            if (const CompiledConvRoute* rt = graph->lexicon->getRoute(tokM, nd.measureIdx)) {
                convertHeadAlong(*rt, effRemDt);
            } else {
                dropHeadUnhandled(pendingTokens.front().terminalDtS(effRemDt), std::nullopt);
            }
            --fuel;
            continue;
        }

        if (nd.kind == CoreNodeKind::Router) {
            routeHeadInternal(effRemDt);
            --fuel;
        } else if (nd.kind == CoreNodeKind::Lif) {
            // C1: Do NOT materialize deferred MATCH denominator before coalescing compatible shares!
            if (stepMode == OGMR_STEP_MODE_FIXED) {
                CoreVec<RuntimeToken> workToks = stageCoalescedTokens(pendingTokens);
                const ScaledPos remDt = workToks.front().remDt;
                accumulateHeadToNode(nd.leak, &workToks);
                --fuel;
                if (nd.threshold > 0.0) {
                    const ScaledPos thetaS = ScaledPos::fromDouble(nd.threshold);
                    const int cmp = ScaledPos::cmpExact(nodeAcc[v], thetaS);
                    const ScaledPos diff = (cmp >= 0) ? nodeAcc[v].sub(thetaS).value_or(ScaledPos::zero())
                                                      : thetaS.sub(nodeAcc[v]).value_or(ScaledPos::zero());
                    if (nd.leak > 0.0) {
                        if (ScaledPos::cmpExact(diff, ScaledPos::fromDouble(0.05) * ScaledPos::maxVal(thetaS, nodeAcc[v])) <= 0) {
                            sawPadeThreshold = true;
                        }
                    } else if (cmp != 0) {
                        const ScaledPos tol = ScaledPos::fromDouble(32.0 * std::numeric_limits<double>::epsilon()) * thetaS;
                        if (ScaledPos::cmpExact(diff, tol) <= 0) {
                            sawNearThresholdUlp = true;
                        }
                    }
                }
                if (isLifReady(v) && !nodeFireRemDt[v].has_value()) {
                    nodeFireRemDt[v] = remDt;
                }
                fireWhileReady(v, nd.threshold, remDt, fuel);
            } else {
                resolveLifExactStep(v, nd.threshold, nd.leak, tickDt, fuel);
            }
        } else {
            coalesceWithHead();
            pendingTokens.front().materializeAmount();
            const auto& tC = pendingTokens.front();
            if (tC.blockedAt(v)) {
                dropBlockedOutHead(tickDt);
            } else if (tC.zeroHops >= graph->nCV &&
                       isBelowQuantumCutoff(tC.amount, quantumEpsilon, tC.refScale)) {
                std::optional<uint32_t> pKey;
                if (tC.isContinuous) {
                    pKey = internUnhandledKey(UnhandledKey{UnhandledKeyKind::RouterSpill, v, 0u, 0u, tC.streamKeyIdx});
                }
                dropHeadUnhandled(tC.terminalDtS(ScaledPos::minVal(tC.remDt, tickDtS)), pKey);
            } else {
                feedHeadToOutCh(v, tickDt);
            }
            --fuel;
        }
    }
}

void OgmrExecutionImpl::runStage2Wave(double tickDt, uint32_t& fuel, CoreVec<uint32_t>& steppedEdges) {
    if (!pendingTokens.empty() || hasReadyLifNode()) {
        resolveCascade(tickDt, fuel, &steppedEdges);
    }
    const uint64_t waveBound = static_cast<uint64_t>(intBufs.size()) + graph->edges.size() + fuel + 16u;
    for (uint64_t iter = 0; iter < waveBound; ++iter) {
        if (fuel == 0u) return;

        bool found = false;
        uint32_t bestRank = 0u, bestPrio = 0u, bestEdgeId = 0u;
        OgmrChannelId bestChId = OGMR_CHANNEL_ID_NONE;
        bool bestIsOut = false;

        auto considerInt = [&](uint32_t rk, uint32_t edgeId) noexcept {
            if (!found || rk < bestRank || (rk == bestRank && 1u < bestPrio)) {
                found = true; bestRank = rk; bestPrio = 1u; bestIsOut = false; bestEdgeId = edgeId;
            }
        };
        auto considerOut = [&](uint32_t rk, OgmrChannelId cid) noexcept {
            if (!found || rk < bestRank || (rk == bestRank && 0u < bestPrio)) {
                found = true; bestRank = rk; bestPrio = 0u; bestIsOut = true; bestChId = cid;
            }
        };

        if (tickDt > 0.0) {
            for (const auto& b : intBufs) {
                if (b.isZero() || b.availDt.isZero() || vecContainsU32(steppedEdges, b.edgeId)) continue;
                const uint32_t rk = (b.edgeId < graph->edges.size())
                    ? coreEdgeStage2Rank(*graph, graph->edges[b.edgeId]) : 0u;
                considerInt(rk, b.edgeId);
            }
        }
        for (const auto& c : outChannels) {
            if (!outChReadyForStage2(c)) continue;
            considerOut(coreNodeStage2Rank(*graph, c.nodeIdx), c.channelId);
        }
        if (!found) return;

        if (!bestIsOut) {
            if (!(tickDt > 0.0)) return;
            steppedEdges.reserve(checkedAddSize(steppedEdges.size(), 1u));
            stepOneIntBuf(bestEdgeId);
            steppedEdges.push_back(bestEdgeId);
            resolveCascade(tickDt, fuel, &steppedEdges);
        } else {
            ScaledPos avail = ScaledPos::zero();
            for (const auto& c : outChannels) {
                if (c.channelId == bestChId && !c.closed) { avail = c.availDt; break; }
            }
            settleOutChAt(bestChId, avail);
            --fuel;
            resolveCascade(tickDt, fuel, &steppedEdges);
        }
    }
}

void OgmrExecutionImpl::flushPersistentUnhandled() {
    constexpr uint32_t kMaxOverflowChunks  = 16u;
    constexpr uint32_t kMaxResidualParts   = 4u;
    constexpr uint32_t kMaxPayoutCallbacks = kMaxOverflowChunks + kMaxResidualParts;
    const ScaledPos kMinSub = ScaledPos::fromDouble(std::numeric_limits<double>::denorm_min());
    const ScaledPos kDblMax = ScaledPos::fromDouble(std::numeric_limits<double>::max());
    for (auto& u : unhandledChs) {
        if (u.closed || u.steppedThisTick || u.pendingCarryOnly || u.pendingAmt.isZero()) continue;
        // H34-A: Carry sub-DBL_TRUE_MIN pending leakage forward without emitting 0 or inflating.
        if (ScaledPos::cmpExact(u.pendingAmt, kMinSub) < 0) continue;
        const double dt = u.pendingDt.toDoubleDown();
        ScaledPos::ShewchukPosAcc workAcc = u.pendingAcc;
        ScaledPos rem = workAcc.finishDown();
        u.pendingAcc.clear();
        u.pendingAmt = ScaledPos::zero();
        u.pendingLogicalAcc.clear();
        u.pendingLogicalAmt = ScaledPos::zero();
        u.pendingDt = ScaledPos::zero();
        u.pendingCarryOnly = false;
        u.steppedThisTick = true;
        const auto* handler = resolveNone(u.measureIdx, u.locus);
        if (!handler) continue;
        // H2 + N3 / T1(c): Emit <= 16 full DBL_MAX chunks; saturate ONLY when original amount > 16 * DBL_MAX.
        const uint32_t originNode = unhandledKeys[u.keyIdx].a;
        uint32_t dblMaxChunks = 0u;
        bool saturated = false;
        while (ScaledPos::cmpExact(rem, kDblMax) > 0 &&
               dblMaxChunks < kMaxOverflowChunks &&
               u.tickCallbacksEmitted < kMaxOverflowChunks) {
            workAcc.sub(kDblMax);
            const ScaledPos next = workAcc.finishDown();
            dispatchStepStreamNone(*handler, u.channelId, u.measureIdx, dt,
                                   std::numeric_limits<double>::max(), u.locus, originNode);
            ++dblMaxChunks;
            ++u.tickCallbacksEmitted;
            if (ScaledPos::cmpExact(next, rem) >= 0) {
                workAcc.clear();
                rem = ScaledPos::zero();
                saturated = true;
                break;
            }
            rem = next;
        }
        if (dblMaxChunks >= kMaxOverflowChunks) {
            workAcc.clear();
            rem = ScaledPos::zero();
            saturated = true;
        }
        if (!saturated) {
            const bool isSubnormal = rem.isFinitePos() && (rem.exp2 < -1021);
            const bool wasOverflow = (dblMaxChunks > 0u);
            if (wasOverflow) {
                for (uint32_t part = 0u; part < kMaxResidualParts &&
                                         u.tickResidualPartsEmitted < kMaxResidualParts &&
                                         u.tickCallbacksEmitted < kMaxPayoutCallbacks &&
                                         ScaledPos::cmpExact(rem, kMinSub) >= 0; ++part) {
                    const double emitAmt = rem.toDoubleDown();
                    if (!(emitAmt > 0.0)) break;
                    dispatchStepStreamNone(*handler, u.channelId, u.measureIdx, dt, emitAmt, u.locus, originNode);
                    ++u.tickCallbacksEmitted;
                    ++u.tickResidualPartsEmitted;
                    workAcc.sub(ScaledPos::fromDouble(emitAmt));
                    rem = workAcc.finishDown();
                }
                // A7: Align persistent overflow tail policy with transient emitUnhandled (<= 4 residual parts total).
                if (u.tickResidualPartsEmitted >= kMaxResidualParts) {
                    workAcc.clear();
                    rem = ScaledPos::zero();
                }
            } else {
                const double finalAmt = rem.toDoubleDown();
                if (finalAmt > 0.0 && u.tickResidualPartsEmitted < kMaxResidualParts &&
                    u.tickCallbacksEmitted < kMaxPayoutCallbacks) {
                    dispatchStepStreamNone(*handler, u.channelId, u.measureIdx, dt, finalAmt, u.locus, originNode);
                    ++u.tickCallbacksEmitted;
                    ++u.tickResidualPartsEmitted;
                    workAcc.sub(ScaledPos::fromDouble(finalAmt));
                    rem = workAcc.finishDown();
                }
            }
            // H2 + N4 + H42 + V33-R3: Carry ALL positive unemitted persistent residuals across ticks in >1,200-bit
            // telescoping ShewchukPosAcc. Normal-range <1 ULP remainders set pendingCarryOnly so they merge cleanly
            // into the next fed tick without emitting phantom standalone callbacks on idle ticks.
            if (!rem.isZero()) {
                u.pendingAcc = workAcc;
                u.pendingAmt = rem;
                u.pendingDt = ScaledPos::zero();
                u.pendingCarryOnly = !(isSubnormal || wasOverflow);
            }
        }
    }
}

bool OgmrExecutionImpl::emitMaxActDiag(const CoreVec<uint32_t>& steppedEdges, double dt, uint32_t fuelFinal) {
    if (fuelFinal != 0u) return false;
    bool hasUnfinished = !pendingTokens.empty() || hasReadyLifNode();
    if (!hasUnfinished && dt > 0.0) {
        for (const auto& b : intBufs) {
            if (b.isPos() && !b.availDt.isZero() && !vecContainsU32(steppedEdges, b.edgeId)) {
                hasUnfinished = true;
                break;
            }
        }
    }
    if (!hasUnfinished) {
        for (const auto& c : outChannels) {
            if (outChReadyForStage2(c)) {
                hasUnfinished = true;
                break;
            }
        }
    }
    if (hasUnfinished) {
        const double lim = static_cast<double>(maxActivationsPerStep);
        emitDiagnostic(OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT, OGMR_CHANNEL_ID_NONE, lim, lim);
        return true;
    }
    return false;
}

void OgmrExecutionImpl::closeDrainedChannels(double dt, bool hitLimit) {
    const auto anyOpenIn = [&]() noexcept {
        return std::any_of(inChannels.begin(), inChannels.end(), [](const auto& c) noexcept { return !c.closed; });
    };
    const auto anyIntBuf = [&]() noexcept {
        return std::any_of(intBufs.begin(), intBufs.end(), [](const auto& b) noexcept { return b.isPos(); });
    };
    const bool hasActiveOutQ = std::any_of(outChannels.begin(), outChannels.end(),
        [](const auto& c) noexcept { return !c.closed && c.q.isPos(); });
    const bool truncatedUpstream = hitLimit || !pendingTokens.empty() || hasReadyLifNode();
    const bool canFeedMore = anyOpenIn() || anyIntBuf() || hasActiveOutQ || truncatedUpstream;
    const bool timeElapsed = (dt > 0.0);

    // Close drained OUT(concept) channels directly (zero step call, zero allocation).
    // Continuous OUT(concept) channels close ONLY when timeElapsed (preserving channels across step(0)).
    for (auto& c : outChannels) {
        if (!c.closed && c.q.isZero() &&
            (!c.hasStreamKey || (timeElapsed && (!canFeedMore || (!c.fedThisTick && !truncatedUpstream))))) {
            c.closed = true;
            c.zeroRejected.clear();
            dispatchCloseOut(*c.handler, c.channelId, c.measureIdx, c.conceptId,
                             OGMR_CLOSE_REASON_DEPLETED,
                             &graph->nodes[c.nodeIdx].clampedParams,
                             c.inLocus, c.effOutLocus());
            c.inLocus           = AlignedLocusBuf(alloc);
            c.outLocus          = AlignedLocusBuf(alloc);
            c.hasCustomOutLocus = false;
            c.zeroRejected      = ZeroVisits(alloc);
        }
    }

    const bool hasOpenOut1 = std::any_of(outChannels.begin(), outChannels.end(),
        [](const auto& c) noexcept { return !c.closed; });
    const bool truncated1 = hitLimit || !pendingTokens.empty() || hasReadyLifNode();
    bool hasLeaking1 = false;
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        const auto& cn = graph->nodes[v];
        if (cn.kind == CoreNodeKind::Lif && cn.leak > 0.0 && !nodeAcc[v].isZero()) {
            hasLeaking1 = true;
            break;
        }
    }
    const bool anyActiveSource = anyOpenIn() || hasOpenOut1 || anyIntBuf() || truncated1 || hasLeaking1;

    constexpr uint32_t kMaxOverflowChunks  = 16u;
    constexpr uint32_t kMaxResidualParts   = 4u;
    constexpr uint32_t kMaxPayoutCallbacks = kMaxOverflowChunks + kMaxResidualParts;
    const ScaledPos kMinSub = ScaledPos::fromDouble(std::numeric_limits<double>::denorm_min());
    const ScaledPos kDblMax = ScaledPos::fromDouble(std::numeric_limits<double>::max());
    // Persistent OUT(NONE) streams retire internally without closeOut callbacks (matching Step.lean closeUnhandledStep).
    for (auto& u : unhandledChs) {
        if (!u.closed && (!anyActiveSource || (timeElapsed && !u.fedThisTick && !truncated1))) {
            if (!u.pendingAmt.isZero()) {
                if (u.pendingCarryOnly) {
                    if (anyActiveSource && !(timeElapsed && !u.fedThisTick && !truncated1)) continue;
                    // Normal-range <1 ULP carry dust on final drain retires cleanly without phantom callbacks.
                    u.pendingAcc.clear();
                    u.pendingAmt = ScaledPos::zero();
                    u.pendingLogicalAcc.clear();
                    u.pendingLogicalAmt = ScaledPos::zero();
                    u.pendingDt = ScaledPos::zero();
                    u.pendingCarryOnly = false;
                } else {
                    if (anyActiveSource) continue;
                    const uint32_t originNode = unhandledKeys[u.keyIdx].a;
                    ScaledPos::ShewchukPosAcc workAcc = u.pendingAcc;
                    ScaledPos rem = workAcc.finishDown();
                    const double uDt = u.pendingDt.toDoubleDown();
                    u.pendingAcc.clear();
                    u.pendingAmt = ScaledPos::zero();
                    u.pendingLogicalAcc.clear();
                    u.pendingLogicalAmt = ScaledPos::zero();
                    u.pendingDt = ScaledPos::zero();
                    const auto* handler = ScaledPos::cmpExact(rem, kMinSub) >= 0
                        ? resolveNone(u.measureIdx, u.locus) : nullptr;
                    uint32_t dblMaxChunks = 0u;
                    bool saturated = false;
                    while (handler && ScaledPos::cmpExact(rem, kDblMax) > 0 &&
                           dblMaxChunks < kMaxOverflowChunks &&
                           u.tickCallbacksEmitted < kMaxOverflowChunks) {
                        workAcc.sub(kDblMax);
                        const ScaledPos next = workAcc.finishDown();
                        u.steppedThisTick = true;
                        dispatchStepStreamNone(*handler, u.channelId, u.measureIdx, uDt,
                                               std::numeric_limits<double>::max(), u.locus, originNode);
                        ++dblMaxChunks;
                        ++u.tickCallbacksEmitted;
                        if (ScaledPos::cmpExact(next, rem) >= 0) {
                            workAcc.clear();
                            rem = ScaledPos::zero();
                            saturated = true;
                            break;
                        }
                        rem = next;
                    }
                    if (dblMaxChunks >= kMaxOverflowChunks) {
                        workAcc.clear();
                        rem = ScaledPos::zero();
                        saturated = true;
                    }
                    if (handler && !saturated) {
                        // H2 + N3 + A7 + B1: Share <= 4 residual-part budget across flush and close within the 20-callback ceiling.
                        for (uint32_t step = 0u; step < kMaxResidualParts &&
                                                 u.tickResidualPartsEmitted < kMaxResidualParts &&
                                                 u.tickCallbacksEmitted < kMaxPayoutCallbacks &&
                                                 ScaledPos::cmpExact(rem, kMinSub) >= 0; ++step) {
                            const double emitAmt = rem.toDoubleDown();
                            if (!(emitAmt > 0.0)) break;
                            u.steppedThisTick = true;
                            dispatchStepStreamNone(*handler, u.channelId, u.measureIdx, uDt, emitAmt, u.locus, originNode);
                            ++u.tickCallbacksEmitted;
                            ++u.tickResidualPartsEmitted;
                            workAcc.sub(ScaledPos::fromDouble(emitAmt));
                            rem = workAcc.finishDown();
                        }
                    }
                }
            }
            removeOpenUnhandled(u);
            u.closed = true;
            u.pendingCarryOnly = false;
            u.locus = AlignedLocusBuf(alloc);
        }
    }
}

void OgmrExecutionImpl::compactClosedChannels() noexcept {
    size_t outWrite = 0u;
    for (size_t i = 0u; i < outChannels.size(); ++i) {
        if (!outChannels[i].closed) {
            if (outWrite != i) outChannels[outWrite] = std::move(outChannels[i]);
            ++outWrite;
        }
    }
    while (outChannels.size() > outWrite) outChannels.pop_back();

    bool hasClosedUnhandled = false;
    for (const auto& u : unhandledChs) {
        if (u.closed) {
            hasClosedUnhandled = true;
            break;
        }
    }
    if (hasClosedUnhandled) {
        openUnhandledIndex.clear();
        size_t unWrite = 0u;
        for (size_t i = 0u; i < unhandledChs.size(); ++i) {
            if (!unhandledChs[i].closed) {
                if (unWrite != i) unhandledChs[unWrite] = std::move(unhandledChs[i]);
                unhandledChs[unWrite].stateIndex = static_cast<uint32_t>(unWrite);
                openUnhandledIndex.insert(
                    keyHash(unhandledChs[unWrite].measureIdx, unhandledChs[unWrite].keyIdx),
                    static_cast<uint32_t>(unWrite));
                ++unWrite;
            }
        }
        while (unhandledChs.size() > unWrite) unhandledChs.pop_back();
    }

    // Reclaim obsolete StreamKey & UnhandledKey intern entries in place (noexcept, ZERO heap allocations).
    if (streamKeys.size() > 65u || unhandledKeys.size() > 65u) {
        const size_t oldSkCount = streamKeys.size();
        const size_t oldUkCount = unhandledKeys.size();
        const bool canCompactSk = (oldSkCount <= 1u) || (compactSkRemap.capacity() >= oldSkCount);
        const bool canCompactUk = (oldUkCount <= 1u) || (compactUkRemap.capacity() >= oldUkCount);
        if (canCompactSk && canCompactUk) {
            compactSkRemap.clear();
            if (oldSkCount > 1u) {
                for (size_t i = 0u; i < oldSkCount; ++i) compactSkRemap.push_back(0u);
            }
            compactUkRemap.clear();
            if (oldUkCount > 1u) {
                for (size_t i = 0u; i < oldUkCount; ++i) compactUkRemap.push_back(0u);
            }

            auto markSk = [&](uint32_t idx) noexcept {
                while (idx != 0u && idx < compactSkRemap.size() && compactSkRemap[idx] == 0u) {
                    compactSkRemap[idx] = 1u;
                    idx = streamKeys[idx].parentIdx;
                }
            };

            // 1. Mark live UnhandledKey entries (surviving open unhandled channels) and their StreamKeys.
            for (const auto& u : unhandledChs) {
                if (u.keyIdx != 0u && u.keyIdx < compactUkRemap.size()) {
                    compactUkRemap[u.keyIdx] = 1u;
                    markSk(unhandledKeys[u.keyIdx].skIdx);
                }
            }

            // 2. Mark live StreamKey roots across open inChannels, surviving outChannels, and pendingTokens.
            for (auto& c : inChannels) {
                if (!c.closed) {
                    markSk(c.streamKeyIdx);
                } else {
                    c.streamKeyIdx = 0u;
                }
            }
            for (const auto& c : outChannels) {
                if (c.hasStreamKey) markSk(c.streamKeyIdx);
                markSk(c.flowStreamKeyIdx);
            }
            for (const auto& t : pendingTokens) {
                markSk(t.streamKeyIdx);
            }

            // 3. Compact StreamKeys in place (preserving index 0 sentinel) and remap all live references.
            uint32_t newSkCount = 1u;
            for (size_t i = 1u; i < oldSkCount; ++i) {
                if (compactSkRemap[i] != 0u) {
                    compactSkRemap[i] = newSkCount++;
                }
            }
            const bool skChanged = (newSkCount < oldSkCount);
            if (skChanged) {
                streamKeyIndex.clear();
                for (size_t i = 1u; i < oldSkCount; ++i) {
                    const uint32_t dst = compactSkRemap[i];
                    if (dst == 0u) continue;
                    StreamKey sk = streamKeys[i];
                    if (sk.parentIdx != 0u) sk.parentIdx = compactSkRemap[sk.parentIdx];
                    streamKeys[dst] = sk;
                }
                while (streamKeys.size() > newSkCount) streamKeys.pop_back();
                for (uint32_t i = 1u; i < newSkCount; ++i) {
                    streamKeyIndex.insert(keyHash(streamKeys[i]), i);
                }

                for (auto& c : inChannels) {
                    if (!c.closed && c.streamKeyIdx != 0u) {
                        c.streamKeyIdx = compactSkRemap[c.streamKeyIdx];
                    }
                }
                for (auto& c : outChannels) {
                    if (c.hasStreamKey && c.streamKeyIdx != 0u) {
                        c.streamKeyIdx = compactSkRemap[c.streamKeyIdx];
                    }
                    if (c.flowStreamKeyIdx != 0u) {
                        c.flowStreamKeyIdx = compactSkRemap[c.flowStreamKeyIdx];
                    }
                }
                for (auto& t : pendingTokens) {
                    if (t.streamKeyIdx != 0u) {
                        t.streamKeyIdx = compactSkRemap[t.streamKeyIdx];
                    }
                }
            }

            // 4. Compact UnhandledKeys in place (preserving index 0 sentinel) and rebuild indices.
            uint32_t newUkCount = 1u;
            for (size_t i = 1u; i < oldUkCount; ++i) {
                if (compactUkRemap[i] != 0u) {
                    compactUkRemap[i] = newUkCount++;
                }
            }
            const bool ukChanged = (newUkCount < oldUkCount);
            if ((ukChanged || skChanged) && oldUkCount > 1u) {
                unhandledKeyIndex.clear();
                for (size_t i = 1u; i < oldUkCount; ++i) {
                    const uint32_t dst = compactUkRemap[i];
                    if (dst == 0u) continue;
                    UnhandledKey uk = unhandledKeys[i];
                    if (skChanged && uk.skIdx != 0u) uk.skIdx = compactSkRemap[uk.skIdx];
                    unhandledKeys[dst] = uk;
                }
                while (unhandledKeys.size() > newUkCount) unhandledKeys.pop_back();
                for (uint32_t i = 1u; i < newUkCount; ++i) {
                    unhandledKeyIndex.insert(keyHash(unhandledKeys[i]), i);
                }

                if (ukChanged && !unhandledChs.empty()) {
                    openUnhandledIndex.clear();
                    for (uint32_t i = 0u; i < static_cast<uint32_t>(unhandledChs.size()); ++i) {
                        auto& u = unhandledChs[i];
                        u.keyIdx = compactUkRemap[u.keyIdx];
                        u.stateIndex = i;
                        openUnhandledIndex.insert(keyHash(u.measureIdx, u.keyIdx), i);
                    }
                }
            }
        }
    }
}

void OgmrExecutionImpl::checkTerminationAndFlush() {
    if (status == OGMR_EXECUTION_STATE_CANCELLED) return;
    for (const auto& c : inChannels) if (!c.closed) return;
    for (const auto& c : outChannels) if (!c.closed) return;
    for (const auto& u : unhandledChs) if (!u.closed) return;
    for (const auto& b : intBufs) if (b.isPos()) return;
    if (!pendingTokens.empty() || hasReadyLifNode()) return;
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        const auto& cn = graph->nodes[v];
        if (cn.kind == CoreNodeKind::Lif && cn.leak > 0.0 && !nodeAcc[v].isZero()) return;
    }

    size_t count = 0;
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        if (!nodeAcc[v].isZero()) ++count;
    }
    reserveChannelSlots(count);
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        if (nodeAcc[v].isZero()) continue;
        const ScaledPos balance = nodeAcc[v];
        nodeAcc[v] = ScaledPos::zero();
        nodeAccExact[v].clear();
        nodeCleanAcc[v] = ScaledPos::zero();
        nodeZeroRejected[v].clear();
        const AlignedLocusBuf& loc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
        emitUnhandled(graph->nodes[v].measureIdx, ScaledPos::zero(), balance, loc, std::nullopt, v);
    }
    status = OGMR_EXECUTION_STATE_FINISHED;
}

/* ========================================================================= */
/* Stage 0 & Stage 1 Drivers + Public Step / Cancel                          */
/* ========================================================================= */

void OgmrExecutionImpl::ensureInEntriesOpened() {
    if (nextAutoInIdx >= graph->inEntries.size()) return;
    reserveChannelSlots(0u, graph->inEntries.size() - nextAutoInIdx);
    inChannels.reserve(graph->inEntries.size());
    const uint32_t entryCount = static_cast<uint32_t>(graph->inEntries.size());
    while (nextAutoInIdx < graph->inEntries.size()) {
        const uint32_t entryIndex = static_cast<uint32_t>(nextAutoInIdx);
        const auto& entry = graph->inEntries[nextAutoInIdx];
        const uint32_t stateIdx = static_cast<uint32_t>(inChannels.size());
        const OgmrChannelId cid = allocateChannelId();

        InChState provisional(alloc);
        provisional.channelId         = cid;
        provisional.targetNode        = entry.targetNode;
        provisional.measureIdx        = entry.measureIdx;
        provisional.topoB             = entry.topoB;
        provisional.bandwidth         = kInf;
        provisional.inLocus           = initLocus;
        provisional.outLocus          = initLocus;
        provisional.hasCustomOutLocus = false;
        provisional.closed            = false;
        ++nextAutoInIdx;
        inChannels.push_back(std::move(provisional));

        auto& ch = inChannels[stateIdx];
        const auto tag = classify(ch.inLocus.view());
        ch.handler = adapter->dispatch.resolveIn(tag, entry.measureId);
        if (!ch.handler) {
            ch.closed = true;
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS, cid, static_cast<double>(tag), 0.0);
            continue;
        }
        OpenReplyLocal rep = dispatchOpenIn(*ch.handler, cid, entryIndex, entryCount, entry.measureIdx,
                                            entry.topoB, ch.inLocus, entry.targetNode);
        double bEff = kInf;
        if (std::isnan(rep.bandwidth) || rep.bandwidth < 0.0) {
            bEff = 0.0;
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED, cid, rep.bandwidth, 0.0);
        } else if (isInfPositive(rep.bandwidth)) {
            bEff = kInf;
        } else {
            bEff = (rep.bandwidth == 0.0) ? 0.0 : rep.bandwidth;
        }
        ch.bandwidth = bEff;
        if (rep.hasNewOutLocus) {
            ch.outLocus          = std::move(rep.newOutLocus);
            ch.hasCustomOutLocus = true;
        }
        if (rep.shouldClose) {
            ch.closed = true;
            dispatchCloseIn(*ch.handler, cid, entry.measureIdx, OGMR_CLOSE_REASON_BY_WORLD,
                            ch.inLocus, ch.effOutLocus());
            ch.inLocus           = AlignedLocusBuf(alloc);
            ch.outLocus          = AlignedLocusBuf(alloc);
            ch.hasCustomOutLocus = false;
        }
    }
}

void OgmrExecutionImpl::resetTickFlags(double dt) {
    if (lastStepOom && dt >= activeTickDt) return;
    activeTickDt = dt;
    const ScaledPos dtS = ScaledPos::fromDouble(clampNonneg(dt));
    for (auto& t : pendingTokens) {
        if (ScaledPos::cmpExact(t.remDt, dtS) > 0) {
            t.remDt = dtS;
            t.remDtNum = ScaledPos::zero();
            t.remDtDen = ScaledPos::one();
        }
        if (ScaledPos::cmpExact(t.spanDt, t.remDt) > 0) {
            t.spanDt = t.remDt;
            t.spanDtNum = ScaledPos::zero();
            t.spanDtDen = ScaledPos::one();
            t.rateNum = ScaledPos::zero();
            t.rateDen = ScaledPos::one();
        }
    }
    if (lastStepOom) {
        for (auto& b : intBufs) {
            b.availDt = ScaledPos::minVal(b.availDt, dtS);
            for (auto& a : b.arrivals) {
                if (ScaledPos::cmpExact(a.remDt, dtS) > 0) {
                    a.remDt = dtS;
                    a.remDtNum = ScaledPos::zero();
                    a.remDtDen = ScaledPos::one();
                }
                a.spanDt = ScaledPos::minVal(a.spanDt, a.remDt);
            }
        }
        for (auto& c : outChannels) {
            c.availDt = ScaledPos::minVal(c.availDt, dtS);
            c.activeSpan = ScaledPos::minVal(c.activeSpan, c.availDt);
        }
        for (auto& u : unhandledChs) u.pendingDt = ScaledPos::minVal(u.pendingDt, dtS);
        for (auto& d : nodeDecayedDt) d = ScaledPos::minVal(d, dtS);
        for (auto& r : nodeFireRemDt) if (r) r = ScaledPos::minVal(*r, dtS);
        return;
    }
    activeTickFuel = maxActivationsPerStep;
    tickSteppedEdges.clear();
    inputsStepped = false;
    maxActDiagEmitted = false;
    tickHitLimit = false;
    tickPhase = TickPhase::Init;
    fixedDecayCursor = 0u;
    for (auto& d : nodeDecayedDt) d = ScaledPos::zero();
    for (auto& b : intBufs) {
        const size_t arrScratchNeed = checkedAddSize(b.arrivals.size(), 2u);
        ensureScratchSize(scratchScaledPos, arrScratchNeed);
        ensureScratchSize(scratchPairs, arrScratchNeed);
        b.foldArrivalsToCarry(scratchScaledPos.data(), scratchScaledPos.size(),
                              scratchPairs.data(), scratchPairs.size());
        b.availDt = b.isPos() ? dtS : ScaledPos::zero();
    }
    for (auto& c : outChannels) {
        c.activeSpan = ScaledPos::zero();
        c.fedThisTick = false;
        c.steppedThisTick = false;
        c.dischargedThisTick.clear();
        c.hasDischargedThisTick = false;
        c.availDt = (!c.closed && c.q.isPos()) ? dtS : ScaledPos::zero();
    }
    for (auto& u : unhandledChs) {
        u.steppedThisTick = false;
        u.tickCallbacksEmitted = 0u;
        u.tickResidualPartsEmitted = 0u;
        u.pendingLogicalAcc.clear();
        u.pendingLogicalAmt = ScaledPos::zero();
        u.fedThisTick = !u.pendingAmt.isZero() && !u.pendingCarryOnly;
    }
}

void OgmrExecutionImpl::stepInChannels(double dt) {
    size_t openInCount = 0u;
    for (auto& ch : inChannels) {
        if (ch.closed) continue;
        ++openInCount;
        if (!ch.streamKeyIdx) {
            ch.streamKeyIdx = internStreamKey(StreamKey{StreamKeyKind::InCh, ch.channelId, 0u, 0u});
        }
    }
    if (openInCount == 0u) return;
    pendingTokens.reserve(checkedAddSize(pendingTokens.size(), openInCount));

    // Step EVERY open IN channel regardless of dt (including dt == 0.0).
    // budget = 0.0 when dt == 0.0; else +INFINITY when B_eff == +INFINITY; else downward-safe B_eff * dt.
    // IN channels are strictly continuous (always emit isContinuous = true).
    for (auto& ch : inChannels) {
        if (ch.closed) continue;
        double budgetD = 0.0;
        if (dt > 0.0) {
            if (isInfPositive(ch.bandwidth)) {
                budgetD = kInf;
            } else if (ch.bandwidth > 0.0) {
                budgetD = ScaledPos::fromDouble(ch.bandwidth).mulDown(ScaledPos::fromDouble(dt)).toDoubleDown();
            }
        }
        InStepReplyLocal rep = dispatchStepIn(
            *ch.handler, ch.channelId, ch.measureIdx, dt, budgetD, ch.inLocus, ch.effOutLocus());

        double supplied = 0.0;
        if (!std::isfinite(rep.supply) || rep.supply < 0.0) {
            supplied = 0.0;
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED, ch.channelId, rep.supply, 0.0);
        } else if (rep.supply > budgetD) {
            supplied = budgetD;
            emitDiagnostic(OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED, ch.channelId, rep.supply, budgetD);
        } else {
            supplied = rep.supply;
        }
        if (rep.hasNewOutLocus) {
            ch.outLocus          = std::move(rep.newOutLocus);
            ch.hasCustomOutLocus = true;
        }
        const AlignedLocusBuf& emitLoc = ch.effOutLocus();
        if (rep.shouldClose) {
            ch.closed = true;
            dispatchCloseIn(*ch.handler, ch.channelId, ch.measureIdx, OGMR_CLOSE_REASON_BY_WORLD,
                            ch.inLocus, emitLoc);
        }

        if (supplied > 0.0) {
            injectInflow(ch.targetNode, ch.measureIdx, supplied, emitLoc, /*isCont=*/true, ch.streamKeyIdx, dt);
        }
        if (rep.shouldClose) {
            ch.inLocus           = AlignedLocusBuf(alloc);
            ch.outLocus          = AlignedLocusBuf(alloc);
            ch.hasCustomOutLocus = false;
        }
    }
}

OgmrStatus OgmrExecutionImpl::step(double dTau, void* userdata) {
    if (activeCallbackDepth > 0u) return OGMR_STATUS_REENTRANT_CALL;
    if (!std::isfinite(dTau) || dTau < 0.0) return OGMR_STATUS_INVALID_ARGUMENT;
    if (status != OGMR_EXECUTION_STATE_ACTIVE) return OGMR_STATUS_INVALID_STATE;

    CallbackGuard opGuard(*this);
    UserdataGuard udGuard(*this, userdata);
    struct TickGuard {
        OgmrExecutionImpl& exec;
        int exceptions = std::uncaught_exceptions();
        ~TickGuard() noexcept {
            exec.lastStepOom = std::uncaught_exceptions() > exceptions;
            if (!exec.lastStepOom) {
                for (auto& r : exec.nodeFireRemDt) r = std::nullopt;
            }
        }
    } tickGuard{*this};

    resetTickFlags(clampNonneg(dTau));
    const double dt = activeTickDt;
    auto& fuel = activeTickFuel;

    auto& steppedEdges = tickSteppedEdges;
    if (tickPhase == TickPhase::Init) {
        if (!inputsStepped) {
            ensureInEntriesOpened();
            resolveCascade(dt, fuel, stepMode == OGMR_STEP_MODE_EXACT_SUBSTEP ? &steppedEdges : nullptr);
            stepInChannels(dt);
            inputsStepped = true;
        }
        tickPhase = (stepMode == OGMR_STEP_MODE_FIXED) ? TickPhase::FixedDecay : TickPhase::MainCascade;
    }
    if (tickPhase == TickPhase::FixedDecay) {
        decayAllNodes(dt, false);
        tickPhase = TickPhase::MainCascade;
    }
    if (tickPhase == TickPhase::MainCascade) {
        resolveCascade(dt, fuel, stepMode == OGMR_STEP_MODE_FIXED ? nullptr : &steppedEdges);
        tickPhase = TickPhase::Stage2Wave;
    }
    if (tickPhase == TickPhase::Stage2Wave) {
        runStage2Wave(dt, fuel, steppedEdges);
        tickPhase = TickPhase::FinalCascade;
    }
    if (tickPhase == TickPhase::FinalCascade) {
        resolveCascade(dt, fuel, nullptr);
        tickPhase = (stepMode == OGMR_STEP_MODE_EXACT_SUBSTEP) ? TickPhase::ExactTailDecay : TickPhase::FlushAndClose;
    }
    if (tickPhase == TickPhase::ExactTailDecay) {
        decayAllNodes(dt, true);
        tickPhase = TickPhase::FlushAndClose;
    }
    flushPersistentUnhandled();
    if (!maxActDiagEmitted) {
        tickHitLimit = emitMaxActDiag(steppedEdges, dt, fuel);
        maxActDiagEmitted = true;
    }

    closeDrainedChannels(dt, tickHitLimit);
    checkTerminationAndFlush();
    compactClosedChannels();
    return OGMR_STATUS_OK;
}

OgmrStatus OgmrExecutionImpl::cancel(void* userdata) {
    if (activeCallbackDepth > 0u) return OGMR_STATUS_REENTRANT_CALL;
    if (status != OGMR_EXECUTION_STATE_ACTIVE) return OGMR_STATUS_INVALID_STATE;

    CallbackGuard opGuard(*this);
    UserdataGuard udGuard(*this, userdata);
    status = OGMR_EXECUTION_STATE_CANCELLED;
    for (auto& c : inChannels) {
        if (!c.closed) {
            c.closed = true;
            dispatchCloseIn(*c.handler, c.channelId, c.measureIdx, OGMR_CLOSE_REASON_CANCELLED,
                            c.inLocus, c.effOutLocus());
            c.inLocus           = AlignedLocusBuf(alloc);
            c.outLocus          = AlignedLocusBuf(alloc);
            c.hasCustomOutLocus = false;
        }
    }
    for (auto& c : outChannels) {
        if (!c.closed) {
            c.closed = true;
            dispatchCloseOut(*c.handler, c.channelId, c.measureIdx, c.conceptId,
                             OGMR_CLOSE_REASON_CANCELLED,
                             &graph->nodes[c.nodeIdx].clampedParams,
                             c.inLocus, c.effOutLocus());
        }
    }
    for (auto& u : unhandledChs) {
        if (!u.closed) {
            removeOpenUnhandled(u);
            u.closed = true;
            u.pendingCarryOnly = false;
            u.pendingAcc.clear();
            u.pendingAmt = ScaledPos::zero();
            u.pendingLogicalAcc.clear();
            u.pendingLogicalAmt = ScaledPos::zero();
            u.pendingDt = ScaledPos::zero();
            u.tickCallbacksEmitted = 0u;
            u.tickResidualPartsEmitted = 0u;
            u.locus = AlignedLocusBuf(alloc);
        }
    }

    // 4-Pass Canonical Residual Drain (1:1 mirror of cancelRunCore in Step.lean):
    // Pass A (`outChannels`), Pass B (`nodeAcc`), Pass C (`intBufs`), Pass D (`pendingTokens`).
    // Accumulates exact drained mass per measure into preallocated 1,400-bit `cancelDrainScratch`
    // (order-independent, zero heap allocation), zeros all physical stores, and delivers optional
    // `cancelResidual` per positive item with bounded DBL_MAX overflow chunking.
    for (auto& acc : cancelDrainScratch) acc.clear();

    // Pass A (`outChannels`): vector/creation order
    for (auto& c : outChannels) {
        const bool hadMass = c.q.isPos();
        ScaledPos::ShewchukPosAcc itemAcc{};
        if (hadMass) {
            itemAcc = c.q.acc;
            cancelDrainScratch[c.measureIdx].addAcc(itemAcc);
        }
        c.q.clear();
        c.refScale = ScaledPos::zero();
        c.dischargedThisTick.clear();
        c.hasDischargedThisTick = false;
        c.zeroRejected.clear();
        if (hadMass) {
            dispatchCancelResidualChunks(c.measureIdx, itemAcc, c.effOutLocus());
        }
        c.inLocus           = AlignedLocusBuf(alloc);
        c.outLocus          = AlignedLocusBuf(alloc);
        c.hasCustomOutLocus = false;
    }

    // Pass B (`nodeAcc`): canonical node index order (`0 .. nCV - 1`)
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        ScaledPos::ShewchukPosAcc itemAcc{};
        if (!(graph->nodes[v].leak > 0.0) && nodeAccExact[v].hasAnyState()) {
            itemAcc = nodeAccExact[v];
        } else if (!nodeAcc[v].isZero()) {
            itemAcc.add(nodeAcc[v]);
        }
        const bool hadMass = !itemAcc.finishDown().isZero();
        nodeAcc[v] = ScaledPos::zero();
        nodeAccExact[v].clear();
        nodeCleanAcc[v] = ScaledPos::zero();
        nodeZeroRejected[v].clear();
        if (hadMass) {
            const uint32_t m = graph->nodes[v].measureIdx;
            cancelDrainScratch[m].addAcc(itemAcc);
            const AlignedLocusBuf& loc = nodeHasLocus[v] ? nodeLocus[v] : initLocus;
            dispatchCancelResidualChunks(m, itemAcc, loc);
        }
        nodeHasLocus[v] = false;
        nodeLocus[v]    = AlignedLocusBuf(alloc);
    }

    // Pass C (`intBufs`): vector/creation order
    for (auto& b : intBufs) {
        ScaledPos::ShewchukPosAcc itemAcc{};
        if (b.isPos()) {
            b.addEffectiveQToAcc(itemAcc, scratchPairs.data(), scratchPairs.size());
        }
        const bool hadMass = !itemAcc.finishDown().isZero();
        b.clearQty();
        b.availDt = ScaledPos::zero();
        b.pendingLoci.clear();
        if (hadMass) {
            cancelDrainScratch[b.measureIdx].addAcc(itemAcc);
            dispatchCancelResidualChunks(b.measureIdx, itemAcc, b.locus);
        }
        b.locus = AlignedLocusBuf(alloc);
    }

    // Pass D (`pendingTokens`): head-to-tail order
    for (auto& t : pendingTokens) {
        const ScaledPos qVal = t.effectiveAmount();
        t.amount      = ScaledPos::zero();
        t.amountDenom = ScaledPos::one();
        if (!qVal.isZero()) {
            cancelDrainScratch[t.measureIdx].add(qVal);
            ScaledPos::ShewchukPosAcc itemAcc{};
            itemAcc.add(qVal);
            dispatchCancelResidualChunks(t.measureIdx, itemAcc, t.locus);
        }
    }
    pendingTokens.clear();

    // Commit ONE final order-independent exact accumulation per measure into `ledger[m].cancelledExact` / `cancelled`.
    const uint32_t nM = static_cast<uint32_t>(ledger.size());
    for (uint32_t m = 0; m < nM; ++m) {
        if (cancelDrainScratch[m].hasAnyState()) {
            ledger[m].cancelledExact.addAcc(cancelDrainScratch[m]);
            ledger[m].cancelled = ledger[m].cancelledExact.finishDown();
            cancelDrainScratch[m].clear();
        }
    }

    return OGMR_STATUS_OK;
}
