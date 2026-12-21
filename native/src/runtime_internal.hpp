#pragma once

#include "runtime.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <limits>
#include <optional>
#include <stdexcept>
#include <tuple>
#include <type_traits>
#include <utility>

namespace ogmr::detail {
using EdgeShares = CoreVec<std::pair<uint32_t, ExactScalar>>;
using PieceShares = CoreVec<EdgeShares>;
using Rat = ExactPosRat;
} // namespace ogmr::detail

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

struct DrainChoice {
    size_t index = SIZE_MAX;
    std::array<uint32_t, 2> key{UINT32_MAX, UINT32_MAX};
    bool found(size_t count) const noexcept { return index < count; }
};

struct CycleRoutingCtx {
    const CoreVec<ExactScalar>* nodeAcc = nullptr;
    const CoreVec<RuntimeToken>* pendingTokens = nullptr;
    double headRemDt = 0.0;
    size_t pendingBegin = 0;
    CoreVec<ExactPosRat>* routerPlan = nullptr;
    uint32_t contingentTurn = 0u;
    bool* usedContingent = nullptr;
    const CoreVec<IntBufState>* intBufs = nullptr;
    const CoreVec<OutChState>* outChannels = nullptr;
    const ExactScalar* srcAccOverride = nullptr;
    uint64_t globalTurn = 0u;
    const ZeroRevisitCtx* zr = nullptr;
};

/* ========================================================================= */
/* Shared Inline Helpers                                                     */
/* ========================================================================= */

inline void prepareShares(EdgeShares& shares, const CoreVec<uint32_t>& edges, uint64_t words) {
    shares.clear();
    shares.reserve(edges.size());
    for (uint32_t ei : edges) {
        shares.emplace_back(ei, ExactScalar(shares.allocState()));
        shares.back().second.reserveWords(words);
    }
}

inline void preparePrefixes(PieceShares& prefixes, size_t count,
                            const CoreVec<uint32_t>& edges, uint64_t words) {
    if (edges.empty()) return;
    prefixes.reserve(count - 1);
    for (size_t i = 1; i < count; ++i) {
        prepareShares(prefixes.emplace_back(prefixes.allocState()), edges, words);
    }
}

inline void prepareVisits(ZeroVisitPool& pool, size_t count, size_t capacity) {
    pool.reserve(count);
    for (size_t i = 0; i < count; ++i) pool.emplace_back(pool.allocState()).reserve(capacity);
}

inline void prepareRefs(CoreVec<ExactScalar>& copies, size_t count, const ExactScalar& ref) {
    if (!ref.hasExt()) return;
    copies.reserve(count);
    for (size_t i = 0; i < count; ++i) copies.push_back(ref);
}

inline void assignRef(ExactScalar& dst, const ExactScalar& ref, CoreVec<ExactScalar>* copies) noexcept {
    if (ref.hasExt()) {
        dst = std::move(copies->back());
        copies->pop_back();
    } else {
        dst.assignNoAlloc(ref);
    }
}

inline bool isInfPositive(double x) noexcept {
    return std::isinf(x) && x > 0.0;
}

inline std::pair<size_t, size_t> countInfFinShares(const OgmrGraphImpl& g,
                                                   const EdgeShares& shares) noexcept {
    size_t infCount = 0;
    size_t finCount = 0;
    for (const auto& [ei, share] : shares) {
        if (!share.isPositive()) continue;
        if (isInfPositive(g.edges[ei].bandwidth)) ++infCount;
        else ++finCount;
    }
    return {infCount, finCount};
}

inline std::pair<size_t, size_t> countInfFinEdges(const OgmrGraphImpl& g,
                                                  const CoreVec<uint32_t>& edgeIds) noexcept {
    size_t infCount = 0;
    size_t finCount = 0;
    for (uint32_t ei : edgeIds) {
        if (isInfPositive(g.edges[ei].bandwidth)) ++infCount;
        else ++finCount;
    }
    return {infCount, finCount};
}

inline ExactScalar positiveEdgeWeightSum(const OgmrGraphImpl& g,
                                         const CoreVec<uint32_t>& edgeIds,
                                         bool stopAtOne = false,
                                         AllocState a = AllocState{}) noexcept {
    ExactScalar sum(a);
    for (uint32_t ei : edgeIds) {
        const auto& w = g.edges[ei].weight;
        if (!w.isPositive()) continue;
        sum.addNoAlloc(w);
        if (stopAtOne && sum.cmp(1.0) >= 0) break;
    }
    return sum;
}

inline double clampFiniteBudget(const ExactScalar& x) noexcept {
    const double kMaxD = std::numeric_limits<double>::max();
    if (!x.isPositive()) return 0.0;
    const double d = x.toDouble();
    return std::isfinite(d) ? d : kMaxD;
}

inline uint64_t mixContingentTurn(uint64_t z) noexcept {
    z += 0x9e3779b97f4a7c15ull;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

// Sub-grid amounts can still be recovered by conversion on a path to an
// exit. Floor them only in a zero-delay cycle or a closed component.
inline bool useCycleFloor(const OgmrGraphImpl& g, uint32_t v) noexcept {
    return g.zeroActiveReaches(v, v) || (g.reaches(v, v) && g.exitDist[v] == UINT32_MAX);
}

inline int64_t cycleGridExponent(const OgmrGraphImpl& graph, uint32_t node) {
    return checkedExponent(-ExactScalar::kFracBits, -graph.nodeExitConvShift[node]);
}

inline bool coreReach(const OgmrGraphImpl& g, uint32_t u, uint32_t v) noexcept {
    return (u == v) || g.reaches(u, v);
}

inline bool vecContainsU32(const CoreVec<uint32_t>& xs, uint32_t v) noexcept {
    for (uint32_t x : xs) {
        if (x == v) return true;
    }
    return false;
}

inline uint32_t coreNodeStage2Rank(const OgmrGraphImpl& g, uint32_t v) noexcept {
    return 2u * g.topoRank(v);
}

inline uint32_t coreEdgeStage2Rank(const OgmrGraphImpl& g, const CoreEdge& ce) noexcept {
    return 2u * g.topoRank(ce.fromNode) + 1u;
}

// All callers reserve the sum of the input sizes before updating live state.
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

inline Rat pipeDifference(const Rat& a, const Rat& b) {
    if (Rat::cmp(a, b) <= 0) return Rat::zero(a.allocState());
    auto result = Rat::subGt(a, b);
    result.reduce();
    return result;
}

inline bool isBelowQuantumCutoff(const ExactScalar& value, double qEps,
                                 const ExactScalar& refScale, AllocState alloc) {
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

inline CoreVec<WeightedLocus> tokenWeightedLoci(const RuntimeToken& t, ScaledPos scale, AllocState a) {
    CoreVec<WeightedLocus> out{a};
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

inline const AlignedLocusBuf& maxWeightLocusRef(const AlignedLocusBuf& fallback,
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

/* ========================================================================= */
/* Cycle Routing & Allocation Declarations (runtime_cycle_routing.cpp)       */
/* ========================================================================= */

CoreVec<ExactPosRat> effectiveAccumulators(
    const OgmrGraphImpl& g,
    const CoreVec<ExactScalar>* nodeAcc, const CoreVec<RuntimeToken>* pendingTokens,
    double headRemDt, size_t pendingBegin, AllocState a,
    uint32_t overrideNode = UINT32_MAX, const ExactScalar* overrideAcc = nullptr);

CoreVec<ExactPosRat> projectedLifAccumulators(
    const OgmrGraphImpl& g,
    const CoreVec<ExactScalar>* nodeAcc, const CoreVec<ExactPosRat>& instantAcc,
    const CoreVec<RuntimeToken>* pendingTokens, size_t pendingBegin,
    const CoreVec<IntBufState>* intBufs, const CoreVec<OutChState>* outChannels,
    uint32_t excludeOutNode, AllocState a,
    uint32_t overrideNode = UINT32_MAX, const ExactScalar* overrideAcc = nullptr);

void addEdgePartDeliveries(
    const OgmrGraphImpl& g, uint32_t src, const CoreVec<uint32_t>& edges,
    const CoreVec<ExactPosRat>& parts, CoreVec<ExactPosRat>& instantDest,
    CoreVec<ExactPosRat>& eventualDest, AllocState a);

DrainChoice findBestDrainingEdge(
    const OgmrGraphImpl& g, uint32_t v,
    const CoreVec<uint32_t>& edgeIds, AllocState a,
    uint32_t turn = 0u,
    const CoreVec<ExactPosRat>* lifAcc = nullptr,
    const ExactPosRat* atom = nullptr,
    bool tier4WorldOutOnly = false,
    uint64_t globalTurn = 0u,
    const ZeroRevisitCtx* zr = nullptr);

void distributePreparedEdges(
    const OgmrGraphImpl& g, uint32_t srcNode, const CoreVec<uint32_t>& edges,
    const ExactScalar& amt, EdgeShares& shares, ExactScalar& rem,
    int64_t floorBit = INT64_MIN, size_t preferredIdx = SIZE_MAX) noexcept;

ExactScalar distributeMatchGains(
    const ExactScalar& pool, const CoreVec<MatchReportItem>& matches,
    CoreVec<OgmrRunImpl::StepMatchPrealloc::StagedSlot>& staged,
    ExactScalar& muRest, int64_t floorBit,
    const ExactMatchNormCtx& matchNorm) noexcept;

void allocateEdgesExact(
    const OgmrGraphImpl& g, uint32_t srcNode, const CoreVec<uint32_t>& edges,
    const ExactScalar& amt, EdgeShares& shares, ExactScalar& rem,
    bool exactCycleFloor = false, const CycleRoutingCtx* ctx = nullptr);

void reserveBuffers(
    OgmrRunImpl& run, CoreVec<IntBufState>& spares,
    const EdgeShares& shares, uint32_t m,
    const ExactScalar* upper = nullptr, int64_t base = ExactScalar::kDefaultBaseWord,
    size_t additions = 1);

} // namespace ogmr::detail
