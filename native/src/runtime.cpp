#include "runtime_internal.hpp"

#include <atomic>
#include <exception>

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

template<class State>
struct ScopedCallbackFrame {
    uintptr_t cookie = 0;
    bool suspended = false;
    State state;
    ScopedCallbackFrame* prev = nullptr;

    static thread_local ScopedCallbackFrame* top;

    template<class... Args>
    explicit ScopedCallbackFrame(Args&&... args) noexcept
        : cookie(nextUniqueScopeCookie()),
          state(std::forward<Args>(args)...),
          prev(top) {
        top = this;
    }

    ~ScopedCallbackFrame() noexcept { top = prev; }

    ScopedCallbackFrame(const ScopedCallbackFrame&) = delete;
    ScopedCallbackFrame& operator=(const ScopedCallbackFrame&) = delete;

    template<class Handle>
    static ScopedCallbackFrame* find(Handle h) noexcept {
        const uintptr_t target = reinterpret_cast<uintptr_t>(h);
        for (ScopedCallbackFrame* f = top; f != nullptr; f = f->prev) {
            if (f->cookie == target) return f->suspended ? nullptr : f;
        }
        return nullptr;
    }
};

template<class State>
thread_local ScopedCallbackFrame<State>* ScopedCallbackFrame<State>::top = nullptr;

struct StepFrameState {
    OgmrStepContextImpl ctx;
    OgmrRunImpl::StepMatchPrealloc* matchPre = nullptr;

    StepFrameState(AllocState a, ChannelRole r, OgmrRunImpl::StepMatchPrealloc* pre = nullptr) noexcept
        : ctx(a, r), matchPre(pre) {}
};

using ActiveOpenFrame  = ScopedCallbackFrame<OgmrOpenContextImpl>;
using ActiveStepFrame  = ScopedCallbackFrame<StepFrameState>;
using ActiveMergeFrame = ScopedCallbackFrame<OgmrLocusSinkImpl>;

struct ActiveReleaseRunFrame {
    const OgmrRunImpl* run = nullptr;
    ActiveReleaseRunFrame* prev = nullptr;

    static thread_local ActiveReleaseRunFrame* top;

    explicit ActiveReleaseRunFrame(const OgmrRunImpl* r) noexcept
        : run(r), prev(top) {
        top = this;
    }
    ~ActiveReleaseRunFrame() noexcept { top = prev; }

    ActiveReleaseRunFrame(const ActiveReleaseRunFrame&) = delete;
    ActiveReleaseRunFrame& operator=(const ActiveReleaseRunFrame&) = delete;
};

thread_local ActiveReleaseRunFrame* ActiveReleaseRunFrame::top = nullptr;

struct SuspendFlagGuard {
    bool& flag;
    explicit SuspendFlagGuard(bool& f) noexcept : flag(f) { flag = true; }
    ~SuspendFlagGuard() noexcept { flag = false; }
};

template<class Frame, class Handle, class GetCtx>
OgmrStatus scopedChannelSetLocus(Handle h, OgmrBytesView locus, GetCtx&& getCtx) noexcept {
    if (!h) return OGMR_STATUS_INVALID_ARGUMENT;
    Frame* frame = Frame::find(h);
    if (!frame || getCtx(*frame).role == ChannelRole::OutNone) {
        return OGMR_STATUS_INVALID_STATE;
    }
    if (!isValidBytesView(locus)) return OGMR_STATUS_INVALID_ARGUMENT;
    SuspendFlagGuard sg(frame->suspended);
    try {
        auto& st = getCtx(*frame);
        st.newLocus.assign(locus);
        st.hasNewLocus = true;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

template<class Frame, class Handle, class GetCtx>
OgmrStatus scopedChannelClose(Handle h, GetCtx&& getCtx) noexcept {
    if (!h) return OGMR_STATUS_INVALID_ARGUMENT;
    Frame* frame = Frame::find(h);
    if (!frame || getCtx(*frame).role == ChannelRole::OutNone) {
        return OGMR_STATUS_INVALID_STATE;
    }
    getCtx(*frame).shouldClose = true;
    return OGMR_STATUS_OK;
}

} // namespace

OgmrStatus scopedOpenSetLocus(OgmrOpenContext ctx, OgmrBytesView locus) noexcept {
    return scopedChannelSetLocus<ActiveOpenFrame>(ctx, locus, [](ActiveOpenFrame& f) noexcept -> auto& {
        return f.state;
    });
}

OgmrStatus scopedOpenClose(OgmrOpenContext ctx) noexcept {
    return scopedChannelClose<ActiveOpenFrame>(ctx, [](ActiveOpenFrame& f) noexcept -> auto& {
        return f.state;
    });
}

OgmrStatus scopedStepSetLocus(OgmrStepContext ctx, OgmrBytesView locus) noexcept {
    return scopedChannelSetLocus<ActiveStepFrame>(ctx, locus, [](ActiveStepFrame& f) noexcept -> auto& {
        return f.state.ctx;
    });
}

OgmrStatus scopedStepAddMatch(OgmrStepContext ctx, OgmrBytesView hitLocus, double gain) noexcept {
    if (!ctx) return OGMR_STATUS_INVALID_ARGUMENT;
    ActiveStepFrame* frame = ActiveStepFrame::find(ctx);
    if (!frame || frame->state.ctx.role != ChannelRole::OutConcept) {
        return OGMR_STATUS_INVALID_STATE;
    }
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

        if (OgmrRunImpl::StepMatchPrealloc* pre = frame->state.matchPre) {
            const size_t nextM = static_cast<size_t>(slot) + 1u;
            OgmrRunImpl::StepMatchPrealloc::StagedSlot sm(st.alloc);
            const auto words = expDistance(pre->shareEnd, pre->shareBase);
            sm.rem.reserveWords(words);
            sm.quantity.reserveWords(words);
            std::optional<ExactPosRat> nextGainTotal;
            if (gain > 0.0) {
                sm.gainRat.emplace(ExactPosRat::fromPositiveDouble(st.alloc, gain));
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
                        IntBufState spare(st.alloc);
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

        st.matches.push_back(std::move(item));
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INVALID_STATE;
    }
}

OgmrStatus scopedStepClose(OgmrStepContext ctx) noexcept {
    return scopedChannelClose<ActiveStepFrame>(ctx, [](ActiveStepFrame& f) noexcept -> auto& {
        return f.state.ctx;
    });
}

OgmrStatus scopedLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus) noexcept {
    if (!sink) return OGMR_STATUS_INVALID_ARGUMENT;
    ActiveMergeFrame* frame = ActiveMergeFrame::find(sink);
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
    for (auto* f = ActiveReleaseRunFrame::top; f; f = f->prev)
        if (f->run == run) f->run = nullptr;
}

bool isRunInRelease(const OgmrRunImpl* run) noexcept {
    for (ActiveReleaseRunFrame* f = ActiveReleaseRunFrame::top; f != nullptr; f = f->prev) {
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
      streamKeys(a),
      unhandledKeys(a),
      streamKeyIndex(a), unhandledKeyIndex(a), openUnhandledIndex(a),
      nodeAcc(graph->nCV, ExactScalar(a), a),
      nodeCleanAcc(graph->nCV, ExactScalar(a), a),
      nodeZeroRejected(graph->nCV, ZeroVisits(a), a),
      nodeHasLocus(graph->nCV, false, a),
      nodeLocus(a),
      nodeRemDecayDt(graph->nCV, 0.0, a),
      fixedBeforeDecay(validatedStepMode == OGMR_STEP_MODE_FIXED ? graph->nCV : 0u,
                       ExactScalar(a), a),
      fixedBeforeDecayDt(validatedStepMode == OGMR_STEP_MODE_FIXED ? graph->nCV : 0u, 0.0, a),
      nodeFireRemDt(graph->nCV, -1.0, a),
      nodeContingentTurn(graph->nCV, 0u, a),
      nodeBrokeZeroTime(graph->nCV, 0u, a),
      intBufs(a),
      inChannels(a),
      outChannels(a),
      unhandledChs(a),
      pendingTokens(a),
      indivisiblePlans(a),
      ledger(graph->lexicon->measures.size(), MeasureLedger(a), a),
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
            rep.hasNewLocus = frame.state.ctx.hasNewLocus;
            if (rep.hasNewLocus) {
                rep.newLocus = std::move(frame.state.ctx.newLocus);
            }
            rep.shouldClose = frame.state.ctx.shouldClose;
            rep.matches = std::move(frame.state.ctx.matches);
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
    CoreVec<OgmrLocusMergeEntry> localHeapViews{alloc};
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

    CoreVec<ExactScalar> hopMidInExacts{alloc};
    CoreVec<ExactScalar> hopWasteExacts{alloc};
    hopMidInExacts.reserve(nHops);
    hopWasteExacts.reserve(nHops);

    CoreVec<std::optional<uint32_t>> pKeys(nHops, std::nullopt, alloc);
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
        if (isInfPositive(ce.bandwidth)) {
            RuntimeToken tok(alloc);
            tok.targetNode   = ce.toNode;
            tok.measureIdx   = measureIdx;
            tok.amount       = std::move(share);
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
    const CycleRoutingCtx lifCycle{
        &nodeAcc, &pendingTokens, dTau, 0u, nullptr,
        nodeContingentTurn[v], &lifUsedContingent, &intBufs, &outChannels,
        postSrcAcc ? &*postSrcAcc : nullptr, globalContingentTurn, nullptr
    };
    allocateEdgesExact(*graph, v, graph->outEdgeIndices[v], clampedAmt, allocs, rem,
                       cycleFloor, &lifCycle);

    // Pre-reserve ALL containers + spare pendingLoci pools + channelArena BEFORE debiting nodeAcc[v]
    const auto [infCount, finCount] = countInfFinShares(*graph, allocs);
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
    const CycleRoutingCtx routerCycle{
        &nodeAcc, &pendingTokens, head.remDt, 1u, &plan,
        nodeContingentTurn[v], &routerUsedContingent, &intBufs, &outChannels,
        nullptr, globalContingentTurn, routerHasZero ? &routerZr : nullptr
    };
    allocateEdgesExact(*graph, v, outgoing, head.amount, allocs, rem,
                       exactCycleFloor, &routerCycle);

    std::optional<uint32_t> pKey;
    if (head.isContinuous && rem.isPositive()) {
        pKey = internUnhandledKey(UnhandledKey{
            UnhandledKeyKind::RouterSpill, v, 0u, 0u, head.streamKeyIdx});
    }

    // A unit-weight forwarder also carries the whole atom, even if its
    // sole share fit the grid and distribution had no residual to assign.
    const auto [infCount, finCount] = countInfFinShares(*graph, allocs);
    bool forwardPlan = false;
    if (!plan.empty() && infCount == 1u && finCount == 0u) {
        for (const auto& [ei, share] : allocs) {
            if (!share.isPositive()) continue;
            const auto& ce = graph->edges[ei];
            if (isInfPositive(ce.bandwidth) &&
                graph->nodes[ce.toNode].kind == CoreNodeKind::Router &&
                share.cmp(head.amount) == 0) {
                forwardPlan = true;
            }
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

/* ========================================================================= */
/* Cascade, Stage-2 Wave, Drain & Termination                                */
/* ========================================================================= */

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
            if (isInfPositive(c.effB)) {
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
            if (!c.closed && !c.steppedThisTick && c.q.isPositive() &&
                (isInfPositive(c.effB) || (c.availDt > 0.0 && c.effB != 0.0))) {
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
    const auto anyOpenIn = [&]() noexcept {
        return std::any_of(inChannels.begin(), inChannels.end(),
                           [](const auto& c) noexcept { return !c.closed; });
    };
    const auto anyIntBuf = [&]() noexcept {
        return std::any_of(intBufs.begin(), intBufs.end(),
                           [](const auto& b) noexcept { return b.q.isPositive(); });
    };
    const bool hasActiveOutQ = std::any_of(outChannels.begin(), outChannels.end(),
        [](const auto& c) noexcept { return !c.closed && c.q.isPositive(); });
    const bool truncatedUpstream = hitLimit || !pendingTokens.empty() || hasReadyLifNode();
    const bool canFeedMore = anyOpenIn() || anyIntBuf() || hasActiveOutQ || truncatedUpstream;
    const bool timeElapsed = (dt > 0.0);

    CoreVec<uint32_t> toCloseIds{alloc};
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
    const bool hasOpenOut1 = std::any_of(outChannels.begin(), outChannels.end(),
        [](const auto& c) noexcept { return !c.closed; });
    const bool truncated1 = hitLimit || !pendingTokens.empty() || hasReadyLifNode();
    bool hasLeaking1 = false;
    for (uint32_t v = 0; v < graph->nCV; ++v) {
        const auto& cn = graph->nodes[v];
        if (cn.kind == CoreNodeKind::Lif && cn.leak > 0.0 && nodeAcc[v].isPositive()) {
            hasLeaking1 = true;
            break;
        }
    }
    const bool anyActiveSource = anyOpenIn() || hasOpenOut1 || anyIntBuf() || truncated1 || hasLeaking1;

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
    CoreVec<uint32_t> wokenOutIds{alloc};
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
        const bool isInf = isInfPositive(ch.effB);

        if (isInf || (ch.effB > 0.0 && dt > 0.0)) {
            // Even a capacity below denorm_min receives a zero-budget callback.
            const double cap = isInf ? kInf : exactDoubleProduct(ch.effB, dt).toDoubleFloor();
            StepReplyLocal rep = dispatchStep(ch.handle, OGMR_CHANNEL_DIRECTION_IN, ch.measureIdx,
                                              OGMR_CONCEPT_ID_NONE, nullptr, dt, cap, ch.locus);
            if (!std::isfinite(rep.amount) || rep.amount < 0.0) {
                supplied = 0.0;
                emitDiagnostic(OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED, ch.handle, rep.amount, 0.0);
            } else if (!isInf && rep.amount > cap) {
                supplied = cap;
                emitDiagnostic(OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED, ch.handle, rep.amount, cap);
            } else {
                supplied = rep.amount;
            }
            if (rep.hasNewLocus) ch.locus = std::move(rep.newLocus);
            isClosing = rep.shouldClose;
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
