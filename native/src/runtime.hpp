#pragma once

#include "graph.hpp"

#include <cmath>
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
void releaseRunGuarded(OgmrRunImpl* run) noexcept;

struct MeasureLedger {
    ExactScalar inflow;
    ExactScalar convIn;
    ExactScalar convOut;
    ExactScalar absorbed;
    ExactScalar unhandled;
};

struct WeightedLocus {
    AlignedLocusBuf locus;
    double weight = 0.0;

    WeightedLocus(AllocState, const AlignedLocusBuf& src, double w)
        : locus(src), weight(w) {}
    WeightedLocus(AllocState a, OgmrBytesView v, double w)
        : locus(a), weight(w) {
        locus.assign(v);
    }
};

struct RuntimeToken {
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    ExactScalar amount;
    ExactScalar refScale;
    AlignedLocusBuf locus;
    CoreVec<WeightedLocus> lociWeights;
    bool isContinuous = false;
    uint32_t streamKeyIdx = 0;
    double remDt = 0.0;
    uint32_t zeroHops = 0;

    explicit RuntimeToken(AllocState a) noexcept
        : locus(a), lociWeights(CoreAllocator<WeightedLocus>{a}) {}
};
static_assert(std::is_nothrow_move_constructible_v<RuntimeToken> &&
              std::is_nothrow_move_assignable_v<RuntimeToken>,
              "RuntimeToken must be nothrow-movable so pre-reserved pendingTokens.insert is noexcept");

struct IntBufState {
    uint32_t edgeId = 0;
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    double bandwidth = std::numeric_limits<double>::infinity();
    ExactScalar q;
    AlignedLocusBuf locus;
    double availDt = 0.0;

    explicit IntBufState(AllocState a) noexcept : locus(a) {}
};

struct InChState {
    uint32_t channelId = 0;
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
    ExactScalar refScale;
    AlignedLocusBuf locus;
    bool hasStreamKey = false;
    uint32_t streamKeyIdx = 0;
    uint32_t flowStreamKeyIdx = 0;
    bool fedThisTick = false;
    bool steppedThisTick = false;
    bool closed = false;
    bool woken = false;
    double availDt = 0.0;
    uint32_t zeroHops = 0;

    explicit OutChState(AllocState a) noexcept : locus(a) {}
};

struct UnhandledChState {
    uint32_t channelId = 0;
    OgmrChannelImpl* handle = nullptr;
    uint32_t keyIdx = 0; // interned UnhandledKey index
    uint32_t measureIdx = 0;
    AlignedLocusBuf locus;
    bool fedThisTick = false;
    bool closed = false;
    ExactScalar pendingAmt;
    double pendingDt = 0.0;

    explicit UnhandledChState(AllocState a) noexcept : locus(a) {}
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
            blocks_.reserve(blocks_.size() + spareBlocks_.size() + 1u);
            spareBlocks_.reserve(spareBlocks_.size() + 1u);
            void* mem = alloc_.allocate(kBlockSize * sizeof(OgmrChannelImpl), alignof(OgmrChannelImpl));
            if (!mem) throw std::bad_alloc();
            spareBlocks_.push_back(static_cast<OgmrChannelImpl*>(mem));
            avail += kBlockSize;
        }
    }

    OgmrChannelImpl* allocate(OgmrRunImpl* run, uint32_t channelId, ChannelRole role,
                              uint32_t stateIndex, bool isOpen) {
        if (usedInLast_ == kBlockSize || blocks_.empty()) {
            if (!spareBlocks_.empty()) {
                blocks_.reserve(blocks_.size() + 1u);
                OgmrChannelImpl* blk = spareBlocks_.back();
                spareBlocks_.pop_back();
                blocks_.push_back(blk);
                usedInLast_ = 0;
            } else {
                void* mem = alloc_.allocate(kBlockSize * sizeof(OgmrChannelImpl), alignof(OgmrChannelImpl));
                if (!mem) throw std::bad_alloc();
                auto* blk = static_cast<OgmrChannelImpl*>(mem);
                try {
                    blocks_.push_back(blk);
                } catch (...) {
                    alloc_.deallocate(blk, kBlockSize * sizeof(OgmrChannelImpl), alignof(OgmrChannelImpl));
                    throw;
                }
                usedInLast_ = 0;
            }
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
    uint32_t activeCallbackDepth = 0;
    uint32_t nextChannelId = 1;

    ogmr::detail::AlignedLocusBuf initLocus;
    ogmr::detail::ChannelArena channelArena;

    // Intern tables for StreamKey & UnhandledKey (index 0 = invalid sentinel; valid indices start at 1)
    ogmr::detail::CoreVec<ogmr::detail::StreamKey> streamKeys;
    ogmr::detail::CoreVec<ogmr::detail::UnhandledKey> unhandledKeys;

    // Core runtime state (ExactScalar balances eliminate binary64 non-decreasing debit & sub-ULP deadlock)
    ogmr::detail::CoreVec<ogmr::detail::ExactScalar> nodeAcc;
    ogmr::detail::CoreVec<bool> nodeHasLocus;
    ogmr::detail::CoreVec<ogmr::detail::AlignedLocusBuf> nodeLocus;
    ogmr::detail::CoreVec<double> nodeDecayedDt;

    ogmr::detail::CoreVec<ogmr::detail::IntBufState> intBufs;
    ogmr::detail::CoreVec<ogmr::detail::InChState> inChannels;
    ogmr::detail::CoreVec<ogmr::detail::OutChState> outChannels;
    ogmr::detail::CoreVec<ogmr::detail::UnhandledChState> unhandledChs;
    ogmr::detail::CoreVec<ogmr::detail::RuntimeToken> pendingTokens;
    ogmr::detail::CoreVec<ogmr::detail::MeasureLedger> ledger;

    OgmrRunImpl(ogmr::detail::AllocState a,
                ogmr::detail::IntrusivePtr<OgmrGraphImpl> g,
                const OgmrAdapter& adp,
                const OgmrRunDesc* desc,
                OgmrStepMode validatedStepMode);

    OgmrStatus step(double dTau);
    OgmrStatus cancel();
    OgmrStatus wakeChannel(OgmrChannelImpl* ch);

    // Interning helpers
    uint32_t internStreamKey(ogmr::detail::StreamKey sk);
    uint32_t internUnhandledKey(ogmr::detail::UnhandledKey uk);

    struct StepMatchPrealloc;

    // Internal ledger verification helpers (strictly reject NaN / +-Inf)
    ogmr::detail::ExactScalar physicalHeldExact(uint32_t m) const noexcept {
        ogmr::detail::ExactScalar total;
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

    double physicalHeld(uint32_t m) const noexcept {
        return physicalHeldExact(m).toDouble();
    }

    bool isLedgerBalanced(double absTol = 1e-9) const noexcept {
        if (!std::isfinite(absTol) || absTol < 0.0) return false;
        const uint32_t nM = static_cast<uint32_t>(ledger.size());
        for (uint32_t m = 0; m < nM; ++m) {
            const auto& L = ledger[m];
            const ogmr::detail::ExactScalar held = physicalHeldExact(m);
            if (!L.inflow.isFinite() || !L.convIn.isFinite() ||
                !L.convOut.isFinite() || !L.absorbed.isFinite() ||
                !L.unhandled.isFinite() || !held.isFinite()) {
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
        double existingWeight,
        const ogmr::detail::CoreVec<ogmr::detail::WeightedLocus>& incoming);
    ogmr::detail::AlignedLocusBuf mergeTwoLoci(
        const ogmr::detail::AlignedLocusBuf& a, double wa,
        const ogmr::detail::AlignedLocusBuf& b, double wb) noexcept;

    // Core invariant-preserving primitives (1:1 mirror of Step.lean)
    void emitUnhandled(uint32_t measureIdx, double dTau, const ogmr::detail::ExactScalar& amt,
                       const ogmr::detail::AlignedLocusBuf& locus,
                       std::optional<uint32_t> persistKeyIdx);
    void injectInflow(uint32_t targetNode, uint32_t measureIdx, double supplied,
                      const ogmr::detail::AlignedLocusBuf& locus, bool isCont,
                      uint32_t streamKeyIdx, double remDt);
    void convertHeadAlong(const ogmr::detail::CompiledConvRoute& route, double dTau);
    void accumulateHeadToNode(double gamma);
    void leakNode(uint32_t v, const ogmr::detail::ExactScalar& delta, double dTau, bool isCont);
    void routeAllocated(uint32_t measureIdx, const ogmr::detail::AlignedLocusBuf& locus,
                        bool isCont, uint32_t skIdx, double remDt,
                        const ogmr::detail::CoreVec<std::pair<uint32_t, ogmr::detail::ExactScalar>>& allocs,
                        uint32_t nextZeroHops, const ogmr::detail::ExactScalar& refScale);
    void fireFromNode(uint32_t v, const ogmr::detail::ExactScalar& amt, double dTau,
                      const ogmr::detail::AlignedLocusBuf& locus);
    void dropHeadUnhandled(double dTau, std::optional<uint32_t> pKeyIdx);
    void routeHeadInternal(double dTau);
    void stepOneIntBuf(uint32_t targetEdgeId);
    void feedHeadToOutCh(uint32_t nodeIdx, double tickDt);
    void settleOutChAt(uint32_t targetChId, double dTau, bool forceCloseIfEmpty,
                       bool isWakeAtZero, double closeRemDt);

    // Stage helpers
    bool hasReadyLifNode() const noexcept;
    bool upstreamLiveFor(uint32_t v) const noexcept;
    void decayAllNodes(double dTau, bool useRemaining);
    void decaySingleLifNode(uint32_t v, double theta, double gamma, double tau, double tickDt);
    void splitHeadToken(const ogmr::detail::ExactScalar& amt1Raw, double tau0, double remDt2);
    void fireWhileReady(uint32_t v, double theta, double remDt, uint32_t& fuel);
    void promotePassThrough();
    void coalesceWithHead();
    void resolveLifExactStep(uint32_t v, double theta, double gamma, double tickDt, uint32_t& fuel);
    uint32_t resolveCascade(double tickDt, uint32_t fuel);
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
