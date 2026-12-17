#pragma once

#include "graph.hpp"

#include <cmath>
#include <cstring>
#include <limits>
#include <optional>
#include <utility>

struct OgmrRunImpl;

struct OgmrChannelImpl {
    OgmrRunImpl* ownerRun = nullptr;
    uint32_t channelId = 0; // 1-based monotonic per-Run channel ID
    ogmr::detail::ChannelRole role = ogmr::detail::ChannelRole::In;
    uint32_t stateIndex = 0; // index into inChannels / outChannels / unhandledChs (UINT32_MAX for transient)
    bool isOpen = false;
};

struct OgmrOpenContextImpl {
    ogmr::detail::ChannelRole role = ogmr::detail::ChannelRole::In;
    bool hasNewLocus = false;
    bool shouldClose = false;
    ogmr::detail::AlignedLocusBuf newLocus;

    explicit OgmrOpenContextImpl(ogmr::detail::AllocState a, ogmr::detail::ChannelRole r) noexcept
        : role(r), newLocus(a) {}
};

struct MatchReportItem {
    ogmr::detail::AlignedLocusBuf hitLocus;
    double gain = 0.0;

    MatchReportItem(ogmr::detail::AllocState a, OgmrBytesView view, double g)
        : hitLocus(a), gain(g) {
        hitLocus.assign(view);
    }
};

struct OgmrStepContextImpl {
    ogmr::detail::AllocState alloc;
    ogmr::detail::ChannelRole role = ogmr::detail::ChannelRole::In;
    bool hasNewLocus = false;
    bool shouldClose = false;
    ogmr::detail::AlignedLocusBuf newLocus;
    ogmr::detail::CoreVec<MatchReportItem> matches;

    explicit OgmrStepContextImpl(ogmr::detail::AllocState a, ogmr::detail::ChannelRole r) noexcept
        : alloc(a),
          role(r),
          newLocus(a),
          matches(ogmr::detail::CoreAllocator<MatchReportItem>{a}) {}
};

struct OgmrLocusSinkImpl {
    bool hasWritten = false;
    ogmr::detail::AlignedLocusBuf written;

    explicit OgmrLocusSinkImpl(ogmr::detail::AllocState a) noexcept : written(a) {}
};

namespace ogmr::detail {

// Non-dereferencing monotonic-cookie lookup & guarded scoped mutators into current thread's active callback stack.
// Rejects expired tokens, foreign tokens, AND reentrant allocator-hook calls targeting the suspended frame.
OgmrStatus scopedOpenSetLocus(OgmrOpenContext ctx, OgmrBytesView locus) noexcept;
OgmrStatus scopedOpenClose(OgmrOpenContext ctx) noexcept;
OgmrStatus scopedStepSetLocus(OgmrStepContext ctx, OgmrBytesView locus) noexcept;
OgmrStatus scopedStepAddMatch(OgmrStepContext ctx, OgmrBytesView hitLocus, double gain) noexcept;
OgmrStatus scopedStepClose(OgmrStepContext ctx) noexcept;
OgmrStatus scopedLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus) noexcept;

// Non-dereferencing Run-destruction reentrancy firewall (protects custom allocator deallocate() hooks).
bool isRunInRelease(const OgmrRunImpl* run) noexcept;
void clearRunReleaseFrames(const OgmrRunImpl* run) noexcept;
void releaseRunGuarded(OgmrRunImpl* run) noexcept;

struct MeasureLedger {
    ExactScalar inflow;
    ExactScalar convIn;
    ExactScalar convOut;
    ExactScalar absorbed;
    ExactScalar unhandled;
    explicit MeasureLedger(AllocState a = {}) noexcept
        : inflow(a), convIn(a), convOut(a), absorbed(a), unhandled(a) {}
};

struct WeightedLocus {
    AlignedLocusBuf locus;
    ScaledPos weight = ScaledPos::zero();

    WeightedLocus(AllocState, const AlignedLocusBuf& src, ScaledPos w)
        : locus(src), weight(w) {}
    WeightedLocus(AllocState a, OgmrBytesView v, ScaledPos w)
        : locus(a), weight(w) {
        locus.assign(v);
    }
};

struct ZeroVisit {
    uint32_t nodeIdx;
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

using ZeroVisits = CoreVec<ZeroVisit>;
using ZeroVisitPool = CoreVec<ZeroVisits>;

struct RuntimeToken {
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    ExactScalar amount;
    ExactScalar refScale;
    AlignedLocusBuf locus;
    CoreVec<WeightedLocus> lociWeights;
    bool isContinuous = false;
    bool cleanCredit = true;
    bool fromDelay = false;
    uint32_t streamKeyIdx = 0;
    double remDt = 0.0;
    double spanDt = 0.0;
    // A cut at a scheduled event can lose its coordinate in remDt - spanDt.
    double endRemDt = -1.0;
    double effSpan() const noexcept { return spanDt > 0.0 ? std::min(spanDt, remDt) : remDt; }
    double effEndRemDt() const noexcept {
        return endRemDt >= 0.0 ? endRemDt : clampNonneg(remDt - effSpan());
    }
    double terminalDt(double availDt) const noexcept {
        const double avail = clampNonneg(availDt);
        return isContinuous ? std::min(effSpan(), avail) : avail;
    }
    bool creditsClean() const noexcept { return cleanCredit && zeroRejected.empty(); }
    uint32_t zeroHops = 0;
    uint32_t indivisiblePlanIdx = UINT32_MAX;
    ZeroVisits zeroRejected;

    bool blockedAt(uint32_t v) const noexcept {
        const auto here = ZeroVisit::matchVisit(v, locus);
        for (const auto& visit : zeroRejected)
            if (visit == v || visit == here) return true;
        return false;
    }

    explicit RuntimeToken(AllocState a) noexcept
        : amount(a), refScale(a), locus(a),
          lociWeights(CoreAllocator<WeightedLocus>{a}),
          zeroRejected(a) {}
};
static_assert(std::is_nothrow_move_constructible_v<RuntimeToken> &&
              std::is_nothrow_move_assignable_v<RuntimeToken>,
              "RuntimeToken must be nothrow-movable so pre-reserved pendingTokens.insert is noexcept");

struct IntArrival {
    double remDt = 0.0;
    double spanDt = 0.0;
    ExactScalar amount;
};

struct IntBufState {
    uint32_t edgeId = 0;
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    double bandwidth = std::numeric_limits<double>::infinity();
    ExactScalar q;
    AlignedLocusBuf locus;
    CoreVec<WeightedLocus> pendingLoci;
    double availDt = 0.0;
    CoreVec<IntArrival> arrivals;

    explicit IntBufState(AllocState a) noexcept
        : q(a), locus(a), pendingLoci(a), arrivals(a) {}
};

struct InChState {
    uint32_t channelId = 0;
    uint32_t streamKeyIdx = 0;
    OgmrChannelImpl* handle = nullptr;
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    double effB = std::numeric_limits<double>::infinity();
    AlignedLocusBuf locus;
    bool closed = false;
    bool woken = false;

    explicit InChState(AllocState a) noexcept : locus(a) {}
};

struct OutChState {
    uint32_t channelId = 0;
    OgmrChannelImpl* handle = nullptr;
    uint32_t nodeIdx = 0;
    uint32_t measureIdx = 0;
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_NONE;
    double effB = std::numeric_limits<double>::infinity();
    ExactScalar q;
    ExactScalar flowFreeCarry; // Portion of q whose FLOW share was already routed.
    ExactScalar refScale;
    AlignedLocusBuf openLocus;
    AlignedLocusBuf locus;
    bool hasStreamKey = false;
    uint32_t streamKeyIdx = 0;
    uint32_t flowStreamKeyIdx = 0;
    bool fedThisTick = false;
    bool steppedThisTick = false;
    bool closed = false;
    bool woken = false;
    bool fromDelay = false;
    double availDt = 0.0;
    double activeSpan = 0.0;
    CoreVec<IntArrival> arrivals;
    uint32_t zeroHops = 0;
    ZeroVisits zeroRejected;

    explicit OutChState(AllocState a) noexcept
        : q(a), flowFreeCarry(a), refScale(a), openLocus(a), locus(a), arrivals(a), zeroRejected(a) {}
};

struct UnhandledChState {
    uint32_t channelId = 0;
    OgmrChannelImpl* handle = nullptr;
    uint32_t keyIdx = 0; // interned UnhandledKey index (UINT32_MAX for discrete > DBL_MAX carryover)
    uint32_t measureIdx = 0;
    AlignedLocusBuf locus;
    bool fedThisTick = false;
    bool steppedThisTick = false;
    bool isDiscreteCarryover = false;
    bool closed = false;
    ExactScalar pendingAmt;
    double pendingDt = 0.0;

    explicit UnhandledChState(AllocState a) noexcept : locus(a), pendingAmt(a) {}
};

// Stable-address chunked arena for OgmrChannelImpl handles (zero pointer invalidation until Run destruction).
// Supports pre-reservation via reserve(count) so subsequent allocate() calls are strictly noexcept.
class ChannelArena {
public:
    static constexpr size_t kBlockSize = 64;

    explicit ChannelArena(AllocState a) noexcept
        : alloc_(a),
          blocks_(CoreAllocator<OgmrChannelImpl*>{a}),
          spareBlocks_(CoreAllocator<OgmrChannelImpl*>{a}) {}

    ~ChannelArena() noexcept {
        for (OgmrChannelImpl* blk : blocks_) {
            alloc_.deallocate(blk, kBlockSize * sizeof(OgmrChannelImpl), alignof(OgmrChannelImpl));
        }
        for (OgmrChannelImpl* blk : spareBlocks_) {
            alloc_.deallocate(blk, kBlockSize * sizeof(OgmrChannelImpl), alignof(OgmrChannelImpl));
        }
    }

    ChannelArena(const ChannelArena&) = delete;
    ChannelArena& operator=(const ChannelArena&) = delete;

    void reserve(size_t count) {
        if (count == 0) return;
        const size_t curFree = blocks_.empty() ? 0u : (kBlockSize - usedInLast_);
        size_t avail = curFree + spareBlocks_.size() * kBlockSize;
        while (avail < count) {
            growReserve(blocks_, checkedAddSize(blocks_.size(), spareBlocks_.size() + 1u));
            growReserve(spareBlocks_, spareBlocks_.size() + 1u);
            void* mem = alloc_.allocate(kBlockSize * sizeof(OgmrChannelImpl), alignof(OgmrChannelImpl));
            if (!mem) throw std::bad_alloc();
            spareBlocks_.push_back(static_cast<OgmrChannelImpl*>(mem));
            avail += kBlockSize;
        }
    }

    OgmrChannelImpl* allocate(OgmrRunImpl* run, uint32_t channelId, ChannelRole role,
                              uint32_t stateIndex, bool isOpen) noexcept {
        if (usedInLast_ == kBlockSize || blocks_.empty()) {
            // reserve() has staged both the block and its entry in blocks_.
            blocks_.push_back(spareBlocks_.back());
            spareBlocks_.pop_back();
            usedInLast_ = 0;
        }
        OgmrChannelImpl* slot = ::new (static_cast<void*>(&blocks_.back()[usedInLast_++]))
            OgmrChannelImpl{run, channelId, role, stateIndex, isOpen};
        return slot;
    }

private:
    AllocState alloc_;
    CoreVec<OgmrChannelImpl*> blocks_;
    CoreVec<OgmrChannelImpl*> spareBlocks_;
    size_t usedInLast_ = kBlockSize;
};

// Linear probing over stable vector indices. Rehash only during preparation.
// A half-full table always has an empty slot to terminate unsuccessful probes.
class RunIndex {
    CoreVec<uint32_t> slots_;
public:
    explicit RunIndex(AllocState a) noexcept : slots_(a) {}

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
        // Reinsert the rest of the cluster so lookups cannot stop at the hole.
        for (k = (k + 1) & mask; slots_[k] != UINT32_MAX; k = (k + 1) & mask) {
            const auto i = std::exchange(slots_[k], UINT32_MAX);
            insert(hash(i), i);
        }
    }
};

} // namespace ogmr::detail

struct OgmrRunImpl {
    ogmr::detail::AllocState alloc;
    ogmr::detail::IntrusivePtr<OgmrGraphImpl> graph;
    OgmrAdapter adapter{};
    OgmrStepMode stepMode = OGMR_STEP_MODE_FIXED;
    uint64_t sourceTag = 0;
    uint32_t maxActivationsPerStep = ogmr::detail::kDefaultMaxActivationsPerStep;
    double quantumEpsilon = ogmr::detail::kDefaultQuantumEpsilon;

    OgmrRunState status = OGMR_RUN_STATE_ACTIVE;
    size_t nextAutoInIdx = 0;
    bool lastStepOom = false;
    bool inputsStepped = false;
    uint32_t activeTickFuel = 0u;
    double activeTickDt = 0.0;
    uint32_t activeCallbackDepth = 0;
    uint64_t nextChannelId = 1;

    ogmr::detail::AlignedLocusBuf initLocus;
    ogmr::detail::ChannelArena channelArena;

    // Intern tables for StreamKey & UnhandledKey (index 0 = invalid sentinel; valid indices start at 1)
    ogmr::detail::CoreVec<ogmr::detail::StreamKey> streamKeys;
    ogmr::detail::CoreVec<ogmr::detail::UnhandledKey> unhandledKeys;
    ogmr::detail::RunIndex streamKeyIndex;
    ogmr::detail::RunIndex unhandledKeyIndex;
    ogmr::detail::RunIndex openUnhandledIndex;

    // Core runtime state (ExactScalar balances eliminate binary64 non-decreasing debit & sub-ULP deadlock)
    ogmr::detail::CoreVec<ogmr::detail::ExactScalar> nodeAcc;
    ogmr::detail::CoreVec<ogmr::detail::ExactScalar> nodeCleanAcc;
    ogmr::detail::ZeroVisitPool nodeZeroRejected;
    ogmr::detail::CoreVec<bool> nodeHasLocus;
    ogmr::detail::CoreVec<ogmr::detail::AlignedLocusBuf> nodeLocus;
    ogmr::detail::CoreVec<double> nodeRemDecayDt;
    // Read-only elapsed time for internal diagnostics. Scheduling always
    // uses the countdown directly, including after an interrupted tick.
    struct ElapsedDecayView {
        const OgmrRunImpl& run;
        double operator[](size_t v) const noexcept { return run.activeTickDt - run.nodeRemDecayDt[v]; }
    } nodeDecayedDt{*this};
    ogmr::detail::CoreVec<ogmr::detail::ExactScalar> fixedBeforeDecay;
    ogmr::detail::CoreVec<double> fixedBeforeDecayDt;
    ogmr::detail::CoreVec<double> nodeFireRemDt;
    ogmr::detail::CoreVec<uint32_t> nodeContingentTurn;
    ogmr::detail::CoreVec<uint8_t> nodeBrokeZeroTime;
    static constexpr uint8_t kBrokeZeroFlow = 1u;
    static constexpr uint8_t kBrokeZeroRest = 2u;
    static constexpr uint8_t kBrokeZeroAll  = 3u;
    uint64_t globalContingentTurn = 0u;
    uint64_t zeroRevisitEpoch = 0u;
    bool activeEpochChain = false;

    bool preferZeroRevisit(bool hasZeroHistory) const noexcept {
        const uint64_t effEpoch = (!hasZeroHistory && activeEpochChain)
            ? (zeroRevisitEpoch + 1u) : zeroRevisitEpoch;
        return (effEpoch & 1u) == 0u;
    }

    void finishZeroEpochChain() noexcept {
        if (activeEpochChain) {
            ++zeroRevisitEpoch;
            activeEpochChain = false;
        }
    }

    void advanceContingentTurn(uint32_t v, bool hasZeroHistory, bool usedProbe) noexcept {
        ++nodeContingentTurn[v];
        ++globalContingentTurn;
        if (!hasZeroHistory && activeEpochChain) finishZeroEpochChain();
        if (usedProbe || ((zeroRevisitEpoch & 1u) != 0u)) {
            activeEpochChain = true;
        }
    }

    ogmr::detail::CoreVec<ogmr::detail::IntBufState> intBufs;
    ogmr::detail::CoreVec<ogmr::detail::InChState> inChannels;
    ogmr::detail::CoreVec<ogmr::detail::OutChState> outChannels;
    ogmr::detail::CoreVec<ogmr::detail::UnhandledChState> unhandledChs;
    ogmr::detail::CoreVec<ogmr::detail::RuntimeToken> pendingTokens;
    ogmr::detail::CoreVec<ogmr::detail::CoreVec<ogmr::detail::ExactPosRat>> indivisiblePlans;
    ogmr::detail::CoreVec<ogmr::detail::MeasureLedger> ledger;
    ogmr::detail::CoreVec<uint32_t> tickSteppedEdges;

    OgmrRunImpl(ogmr::detail::AllocState a,
                ogmr::detail::IntrusivePtr<OgmrGraphImpl> g,
                const OgmrAdapter& adp,
                const OgmrRunDesc* desc,
                OgmrStepMode validatedStepMode);

    OgmrStatus step(double dTau);
    OgmrStatus cancel();
    OgmrStatus wakeChannel(OgmrChannelImpl* ch);

    void checkChannelIdRoom(size_t count) const;
    uint32_t allocateChannelId() noexcept;
    void reserveChannelSlots(size_t spills, size_t other = 0);

    // Interning helpers
    uint32_t internStreamKey(ogmr::detail::StreamKey sk);
    uint32_t internUnhandledKey(ogmr::detail::UnhandledKey uk);
    void reserveUnhandledChannels(size_t count);
    ogmr::detail::UnhandledChState* findOpenUnhandled(uint32_t measure, uint32_t key) noexcept;
    void removeOpenUnhandled(const ogmr::detail::UnhandledChState& u) noexcept;

    struct StepMatchPrealloc;

    // Internal ledger verification helpers (strictly reject NaN / +-Inf)
    ogmr::detail::ExactScalar physicalHeldExact(uint32_t m) const {
        ogmr::detail::ExactScalar total(alloc);
        for (uint32_t v = 0; v < graph->nCV; ++v) {
            if (graph->nodes[v].measureIdx == m) total.add(nodeAcc[v]);
        }
        for (const auto& b : intBufs) {
            if (b.measureIdx == m) total.add(b.q);
        }
        for (const auto& c : outChannels) {
            if (c.measureIdx == m) total.add(c.q);
        }
        for (const auto& t : pendingTokens) {
            if (t.measureIdx == m) total.add(t.amount);
        }
        return total;
    }

    double physicalHeld(uint32_t m) const {
        return physicalHeldExact(m).toDouble();
    }

    bool isLedgerBalanced(double absTol = 1e-9) const {
        if (!std::isfinite(absTol) || absTol < 0.0) return false;
        const uint32_t nM = static_cast<uint32_t>(ledger.size());
        for (uint32_t m = 0; m < nM; ++m) {
            const auto& L = ledger[m];
            const ogmr::detail::ExactScalar held = physicalHeldExact(m);
            if (!L.inflow.isFinite() || !L.convIn.isFinite() ||
                !L.convOut.isFinite() || !L.absorbed.isFinite() ||
                !L.unhandled.isFinite() || !held.isFinite() ||
                L.inflow.isNegative() || L.convIn.isNegative() || L.convOut.isNegative() ||
                L.absorbed.isNegative() || L.unhandled.isNegative() || held.isNegative()) {
                return false;
            }
            ogmr::detail::ExactScalar lhs = L.inflow;
            lhs.add(L.convIn);
            ogmr::detail::ExactScalar rhs = L.convOut;
            rhs.add(L.absorbed);
            rhs.add(L.unhandled);
            rhs.add(held);
            if (!lhs.isFinite() || !rhs.isFinite()) {
                return false;
            }
            ogmr::detail::ExactScalar diff = lhs;
            diff.sub(rhs);
            const ogmr::detail::ScaledPos lhsS  = lhs.absToScaledPos();
            const ogmr::detail::ScaledPos rhsS  = rhs.absToScaledPos();
            const ogmr::detail::ScaledPos diffS = diff.absToScaledPos();
            if (lhsS.isInf || rhsS.isInf || diffS.isInf) {
                return false;
            }
            const ogmr::detail::ScaledPos scale = ogmr::detail::ScaledPos::max(
                ogmr::detail::ScaledPos::fromDouble(1.0),
                ogmr::detail::ScaledPos::max(lhsS, rhsS));
            const ogmr::detail::ScaledPos limit = ogmr::detail::ScaledPos::mul(
                ogmr::detail::ScaledPos::fromDouble(absTol), scale);
            if (ogmr::detail::ScaledPos::cmp(diffS, limit) > 0) {
                return false;
            }
        }
        return true;
    }

private:
    struct CallbackGuard {
        OgmrRunImpl& run;
        explicit CallbackGuard(OgmrRunImpl& r) noexcept : run(r) { ++run.activeCallbackDepth; }
        ~CallbackGuard() noexcept { --run.activeCallbackDepth; }
    };

    struct OpenReplyLocal {
        double effB = std::numeric_limits<double>::infinity();
        bool hasNewLocus = false;
        ogmr::detail::AlignedLocusBuf newLocus;
        bool shouldClose = false;
        explicit OpenReplyLocal(ogmr::detail::AllocState a) noexcept : newLocus(a) {}
    };

    struct StepReplyLocal {
        double amount = 0.0;
        bool hasNewLocus = false;
        ogmr::detail::AlignedLocusBuf newLocus;
        ogmr::detail::CoreVec<MatchReportItem> matches;
        bool shouldClose = false;
        explicit StepReplyLocal(ogmr::detail::AllocState a) noexcept
            : newLocus(a), matches(ogmr::detail::CoreAllocator<MatchReportItem>{a}) {}
    };

    // Guarded callback dispatchers
    void emitDiagnostic(OgmrDiagnosticCode code, OgmrChannelImpl* ch, double reported, double clamped);

    OpenReplyLocal dispatchOpen(OgmrChannelImpl* ch, OgmrChannelDirection dir, uint32_t measureIdx,
                                OgmrConceptId conceptId, const ogmr::detail::CoreVec<double>* params,
                                double topoB, const ogmr::detail::AlignedLocusBuf& locus);
    StepReplyLocal dispatchStep(OgmrChannelImpl* ch, OgmrChannelDirection dir, uint32_t measureIdx,
                                OgmrConceptId conceptId, const ogmr::detail::CoreVec<double>* params,
                                double dTau, double budget, const ogmr::detail::AlignedLocusBuf& locus,
                                StepMatchPrealloc* matchPre = nullptr);
    void dispatchClose(OgmrChannelImpl* ch, OgmrChannelDirection dir, uint32_t measureIdx,
                       OgmrConceptId conceptId, OgmrCloseReason reason,
                       const ogmr::detail::CoreVec<double>* params,
                       const ogmr::detail::AlignedLocusBuf& locus);
    ogmr::detail::AlignedLocusBuf resolvePoolLocus(
        const ogmr::detail::AlignedLocusBuf& fallback,
        const ogmr::detail::AlignedLocusBuf* existingLocus,
        ogmr::detail::ScaledPos existingWeight,
        const ogmr::detail::CoreVec<ogmr::detail::WeightedLocus>& incoming,
        ogmr::detail::CoreVec<OgmrLocusMergeEntry>* scratchViews = nullptr);
    ogmr::detail::AlignedLocusBuf mergeTwoLoci(
        const ogmr::detail::AlignedLocusBuf& a, ogmr::detail::ScaledPos wa,
        const ogmr::detail::AlignedLocusBuf& b, ogmr::detail::ScaledPos wb) noexcept;

    // Core invariant-preserving primitives (1:1 mirror of Step.lean)
    [[nodiscard]] bool reserveUnhandled(uint32_t measureIdx, const ogmr::detail::ExactScalar& bound,
                                        std::optional<uint32_t> key);
    void emitUnhandled(uint32_t measureIdx, double dTau, ogmr::detail::ExactScalar&& amt,
                       const ogmr::detail::AlignedLocusBuf& locus,
                       std::optional<uint32_t> persistKeyIdx) noexcept;
    void injectInflow(uint32_t targetNode, uint32_t measureIdx, double supplied,
                      const ogmr::detail::AlignedLocusBuf& locus, bool isCont,
                      uint32_t streamKeyIdx, double remDt) noexcept;
    void convertHeadAlong(const ogmr::detail::CompiledConvRoute& route, double dTau);
    void accumulateHeadToNode(double gamma, double arrival = 0.0, double windowDecay = 0.0,
                              double remAfter = 0.0, ogmr::detail::RuntimeToken* prefix = nullptr,
                              const ogmr::detail::ExactScalar& pulseSpill = {},
                              ogmr::detail::ZeroVisitPool* fireRejections = nullptr,
                              size_t fireCount = 0, ogmr::detail::RuntimeToken* companion = nullptr);
    void accumulateHeadToNodePrestaged(
        const ogmr::detail::ExactScalar& keptAmt, ogmr::detail::ExactScalar&& leakAmt,
        ogmr::detail::CoreVec<ogmr::detail::WeightedLocus>&& inc1,
        ogmr::detail::CoreVec<ogmr::detail::WeightedLocus>&& incKeep,
        std::optional<uint32_t> preLeakKey,
        ogmr::detail::CoreVec<OgmrLocusMergeEntry>& scratchViews) noexcept;
    void debitLeak(uint32_t v, const ogmr::detail::ExactScalar& amount) noexcept;
    void debitFire(uint32_t v, const ogmr::detail::ExactScalar& amount) noexcept;
    void leakNode(uint32_t v, const ogmr::detail::ExactScalar& delta, double dTau, bool isCont);
    void addToIntBufNoMerge(uint32_t edgeId, uint32_t targetNode, uint32_t measureIdx,
                            double bandwidth, ogmr::detail::ExactScalar&& share,
                            const ogmr::detail::AlignedLocusBuf& locus, double remDt,
                            ogmr::detail::CoreVec<ogmr::detail::IntBufState>* spareBuffers,
                            double spanDt = 0.0) noexcept;
    void routeAllocated(uint32_t measureIdx, const ogmr::detail::AlignedLocusBuf& locus,
                        bool isCont, uint32_t skIdx, double remDt,
                        ogmr::detail::CoreVec<std::pair<uint32_t, ogmr::detail::ExactScalar>>& allocs,
                        uint32_t nextZeroHops, const ogmr::detail::ExactScalar& refScale,
                        bool cleanCredit,
                        ogmr::detail::ZeroVisitPool* zeroRejPool,
                        ogmr::detail::CoreVec<ogmr::detail::ExactScalar>* refCopies,
                        ogmr::detail::CoreVec<ogmr::detail::IntBufState>* spareBuffers,
                        std::optional<double> spanDt = std::nullopt,
                        ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>* slotTokens = nullptr,
                        bool fromDelay = false) noexcept;
    void fireFromNode(uint32_t v, const ogmr::detail::ExactScalar& amt, double dTau,
                      const ogmr::detail::AlignedLocusBuf& locus);
    void dropHeadUnhandled(double dTau, std::optional<uint32_t> pKeyIdx);
    void dropBlockedOutHead(double tickDt);
    void releaseIndivisiblePlan(uint32_t index) noexcept;
    void routeHeadInternal(double dTau);
    void stepOneIntBuf(uint32_t targetEdgeId);
    void feedHeadToOutCh(uint32_t nodeIdx, double tickDt);
    void settleOutChAt(uint32_t targetChId, double dTau, bool forceCloseIfEmpty,
                       bool isWakeAtZero, double closeRemDt);

    // Stage helpers
    bool hasReadyLifNode() const noexcept;
    bool upstreamLiveFor(uint32_t v) const noexcept;
    bool hasUpstreamReadyStage2(const ogmr::detail::CoreVec<uint32_t>& steppedEdges, uint32_t v) const noexcept;
    bool isDeferredExactLifToken(const ogmr::detail::CoreVec<uint32_t>& steppedEdges,
                                 const ogmr::detail::RuntimeToken& tok) const noexcept;
    bool hasStrictUpstreamPendingTok(const ogmr::detail::RuntimeToken& tok) const noexcept;
    double findNextLifRemDt(uint32_t v, uint32_t m, double curRemDt) const noexcept;
    void decayAllNodes(double dTau);
    struct LifNextEvent {
        double rem = 0.0;
        double tau = 0.0;
        double startRem = 0.0;
        ogmr::detail::ExactPosRat exactRem;
        bool direct = false;
        bool zeroWidth = false;
    };
    std::optional<LifNextEvent> lifNextEventOpt(const ogmr::detail::RuntimeToken& tok, double tickDt) const;
    void alignLifInputs(ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>& aligned,
                        bool forDeferred = false) const;
    void promoteEarliestLifEvent(const ogmr::detail::CoreVec<uint32_t>* deferStepped, double tickDt);
    std::optional<uint32_t> firstReadyLif() const noexcept;
    void promotePassThrough() noexcept;
    void promoteEarliestLifWindow(const ogmr::detail::CoreVec<uint32_t>* deferStepped) noexcept;
    void promoteCascadeReady(const ogmr::detail::CoreVec<uint32_t>* deferStepped, double tickDt);
    void coalesceWithHead(ogmr::detail::CoreVec<ogmr::detail::RuntimeToken>* original = nullptr);
    void resolveLifExactStep(uint32_t v, double theta, double gamma, double tickDt, uint32_t& fuel);
    void resolveCascade(double tickDt, uint32_t& fuel,
                            const ogmr::detail::CoreVec<uint32_t>* deferStepped = nullptr);
    void runStage2Wave(double tickDt, uint32_t& fuel, ogmr::detail::CoreVec<uint32_t>& steppedEdges);
    void flushPersistentUnhandled();
    bool emitMaxActDiag(const ogmr::detail::CoreVec<uint32_t>& steppedEdges, uint32_t fuelFinal);
    void closeDrainedChannels(double dt, bool hitLimit);
    void checkTerminationAndFlush();
    void ensureInEntriesOpened();
    void resetTickFlags(double dt);
    void wakeInChannels();
    void wakeOutChannels(double dt);
    void stepInChannels(double dt);
};
