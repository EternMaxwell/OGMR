#include "runtime_internal.hpp"

namespace {

using namespace ogmr::detail;

ExactScalar sliceQtyExact(const ExactScalar& q, double dt, double bw) {
    if (!q.isPositive()) return ExactScalar{};
    if (isInfPositive(bw)) return q;
    if (!(bw > 0.0) || !(dt > 0.0)) return ExactScalar{};
    ExactScalar cap(q.allocState());
    cap.assignNoAlloc(exactDoubleProduct(bw, dt));
    return q.cmp(cap) <= 0 ? q : cap;
}

// Keep times and rates rational until all boundaries, drain points and joins
// are known. Working in queue units cancels Lean's common normalization by q.
struct PipePiece {
    Rat remDt;
    Rat spanDt;
    Rat amount;
};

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

struct OutServicePlan {
    CoreVec<PipePiece> pieces;
    ExactScalar dq;
    double dtActual = 0.0;
    bool earlyDeplete = false;
    double earlyCloseRem = 0.0;

    explicit OutServicePlan(AllocState a) noexcept : pieces(a), dq(a) {}
};

OutServicePlan computeOutServiceWindow(const OutChState& ch, const ExactScalar& Q,
                                       double dt, bool isWakeAtZero, bool effBIsInf,
                                       double effBStep, AllocState alloc) {
    OutServicePlan plan(alloc);
    if (ch.hasStreamKey && Q.isPositive() && effBStep > 0.0 && dt > 0.0) {
        plan.pieces = pipeSupport(ch.arrivals, Q, dt, effBStep);
    }

    if (!plan.pieces.empty()) {
        // Service volume can differ from bandwidth times active duration.
        const auto limit = sliceQtyExact(Q, dt, effBStep);
        if (effBIsInf) {
            // Infinite-bandwidth settlement always serves the full queue Q (matching
            // Step.lean `serviceDuration ... .infinite` / `sliceQty Q dt .infinite = Q`),
            // even when a carried zero-time arrival is absent from positive-duration pieces.
            // Rescale piece amounts uniformly to Q so downstream fraction/cap/carry splits stay exact.
            plan.dq = limit;
            auto pieceTotal = Rat::zero(alloc);
            for (const auto& piece : plan.pieces) {
                pieceTotal = Rat::add(pieceTotal, piece.amount);
                pieceTotal.reduce();
            }
            const auto qRat = plan.dq.toExactPosRat(alloc);
            if (!pieceTotal.isZero() && Rat::cmp(pieceTotal, qRat) != 0) {
                auto scale = Rat::div(qRat, pieceTotal);
                scale.reduce();
                for (auto& piece : plan.pieces) {
                    piece.amount = Rat::mul(piece.amount, scale);
                    piece.amount.reduce();
                }
            }
        } else {
            const auto volume = boundOutSupport(plan.pieces, limit);
            plan.dq = Rat::cmp(volume, limit.toExactPosRat(alloc)) >= 0
                ? limit : ExactScalar::fromPipePrefix(volume);
            if (plan.dq.cmp(limit) > 0) plan.dq = limit;
        }
    } else if (!isWakeAtZero) {
        const double span = ch.activeSpan;
        const double spanCap = ch.hasStreamKey && span > 0.0 ? std::min(span, dt) : dt;
        plan.dtActual = effBIsInf ? spanCap : dt;
        if (!effBIsInf && ch.effB > 0.0 && dt > 0.0) {
            const auto capacity = exactDoubleProduct(ch.effB, dt);
            if (ch.hasStreamKey && ch.fedThisTick && span > 0.0 && span < dt &&
                Q.cmp(exactDoubleProduct(ch.effB, spanCap)) <= 0) {
                plan.dtActual = spanCap;
            } else if ((!ch.hasStreamKey || !ch.fedThisTick || span < dt) && Q.cmp(capacity) < 0) {
                const auto duration = Rat::div(Q.toExactPosRat(alloc), Rat::fromPositiveDouble(alloc, ch.effB));
                plan.dtActual = positiveDuration(duration, dt);
                plan.earlyCloseRem = pipeDifference(Rat::fromPositiveDouble(alloc, dt), duration).toDouble();
                plan.earlyDeplete = true;
            }
        }
        plan.dq = plan.earlyDeplete ? Q : sliceQtyExact(Q, plan.dtActual, effBStep);
    }
    return plan;
}

struct OutSupportWindows {
    CoreVec<OutWindow> windows;
    CoreVec<OutWindow> flowWindows;
    PieceShares flowPrefixes;

    explicit OutSupportWindows(AllocState a) noexcept
        : windows(a), flowWindows(a), flowPrefixes(a) {}
};

// MATCH and REST span all service. FLOW only spans volume that has
// not already paid its FLOW share on an earlier tick.
OutSupportWindows buildOutSupportWindows(const CoreVec<PipePiece>& pieces,
                                         double dt, bool isWakeAtZero, bool effBIsInf,
                                         double chEffB, const ExactScalar& flowFree,
                                         const ExactScalar& freshDq, const EdgeShares& flowAllocs,
                                         double& dtActual, double& earlyCloseRem, AllocState alloc) {
    OutSupportWindows sw(alloc);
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
        sw.windows.reserve(pieces.size());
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
            sw.windows.push_back({rem, positiveDuration(p.spanDt, rem), std::move(fraction)});
        }

        auto carryRem = flowFree.toExactPosRat(alloc);
        const auto freshTotal = pipeDifference(total, carryRem);
        auto cumFresh = Rat::zero(alloc);
        sw.flowWindows.reserve(pieces.size());
        sw.flowPrefixes.reserve(pieces.size() - 1);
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
            sw.flowWindows.push_back({rem, positiveDuration(freshSpan, rem), std::nullopt});
            if (&p != &pieces.back()) {
                cumFresh = Rat::add(cumFresh, freshAmt);
                cumFresh.reduce();
                auto fraction = Rat::div(cumFresh, freshTotal);
                fraction.reduce();
                prepareFlowPrefix(sw.flowPrefixes, flowAllocs, fraction);
            }
        }
    } else if (!isWakeAtZero && !effBIsInf && chEffB > 0.0 && dt > 0.0 &&
               flowFree.isPositive() && freshDq.isPositive()) {
        // An impulse has no arrival pieces. Fresh FLOW starts after servicing carry.
        const auto bw = Rat::fromPositiveDouble(alloc, chEffB);
        const auto carryDt = Rat::div(flowFree.toExactPosRat(alloc), bw);
        const auto freshDur = Rat::div(freshDq.toExactPosRat(alloc), bw);
        const double rem = positiveDuration(pipeDifference(Rat::fromPositiveDouble(alloc, dt), carryDt), dt);
        sw.flowWindows.push_back({rem, positiveDuration(freshDur, rem), std::nullopt});
    }
    return sw;
}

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
template<class TagExits>
void distributeMatchColumnsNoAlloc(
    const OgmrGraphImpl& graph, const CoreVec<uint32_t>& matchEdgeIds,
    const ExactScalar& pool, const ExactPosRat& tot, int64_t matchEdgeBase,
    const CoreVec<MatchReportItem>& matches,
    CoreVec<OgmrRunImpl::StepMatchPrealloc::StagedSlot>& stagedMatches,
    bool trackMatches, TagExits&& tagExits,
    ExactScalar& poolEdgeTmp, ExactScalar& spillPoolTmp, ExactScalar& colRemTmp,
    const ExactScalar& matchUnitTmp, CoreVec<size_t>& matchInexactIdx,
    ExactScalar::PipePrefixScratch& matchNormScratch) noexcept {
    for (size_t slot = 0; slot < stagedMatches.size(); ++slot) {
        auto& sm = stagedMatches[slot];
        sm.hitLocus = matches[slot].hitLocus; // noexcept COW copy
        if (trackMatches) tagExits(sm.zeroRejPool);
        sm.matchBias = 0.0;
        sm.rem.clear();
    }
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
                 matches[slot].gain > matches[bestSlot].gain)) {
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
                if (matches[a].gain != matches[b].gain)
                    return matches[a].gain > matches[b].gain;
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
        const auto& w = graph.edges[matchEdgeIds[j]].weight;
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
                    c.openLocus    = c.locus;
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
    const CycleRoutingCtx rejectCycle{
        &nodeAcc, &pendingTokens, pendingTokens.front().remDt, 0u, nullptr,
        nodeContingentTurn[nodeIdx], &rejectUsedContingent, &intBufs, &outChannels,
        nullptr, globalContingentTurn, &rejectZr
    };
    allocateEdgesExact(*graph, nodeIdx, graph->exitEdgesOf(nodeIdx, OGMR_EXIT_KIND_REST),
                       pendingTokens.front().amount, rejectAllocs, rejectRem,
                       rejectCycleFloor, &rejectCycle);
    const auto [rejectInfCount, rejectFinCount] = countInfFinShares(*graph, rejectAllocs);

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

    const uint32_t v              = outChannels[idx].nodeIdx;
    const uint32_t m0             = outChannels[idx].measureIdx;
    const OgmrConceptId cId       = outChannels[idx].conceptId;
    const uint32_t cid            = outChannels[idx].channelId;
    OgmrChannelImpl* handle       = outChannels[idx].handle;
    const ExactScalar Q           = outChannels[idx].q;
    const ExactScalar chFlowFree  = outChannels[idx].flowFreeCarry;
    assert(!chFlowFree.isNegative() && chFlowFree.cmp(Q) <= 0);
    const double chEffB           = outChannels[idx].effB;
    const bool hasStreamKey       = outChannels[idx].hasStreamKey;
    const uint32_t skIdx          = outChannels[idx].flowStreamKeyIdx;
    const bool fedThisTick        = outChannels[idx].fedThisTick;
    const ExactScalar chRefScale  = outChannels[idx].refScale;
    const uint32_t chZeroHops     = outChannels[idx].zeroHops;
    const bool     chFromDelay    = outChannels[idx].fromDelay;
    const AlignedLocusBuf chOpenLoc = outChannels[idx].openLocus;
    const AlignedLocusBuf chLoc   = outChannels[idx].locus;
    const auto& paramsVec         = graph->nodes[v].clampedParams;

    const double dt = clampNonneg(dTau);
    const bool effBIsInf = isInfPositive(chEffB);
    const double effBStep = isWakeAtZero ? 0.0 : chEffB;

    const auto& flowEdgeIds  = graph->exitEdgesOf(v, OGMR_EXIT_KIND_FLOW);
    const auto& matchEdgeIds = graph->exitEdgesOf(v, OGMR_EXIT_KIND_MATCH);
    const auto& restEdgeIds  = graph->exitEdgesOf(v, OGMR_EXIT_KIND_REST);
    const bool hasPosFlowSelfCycle = std::any_of(flowEdgeIds.begin(), flowEdgeIds.end(), [&](uint32_t ei) {
        const auto& ce = graph->edges[ei];
        return ce.weight.isPositive() && coreReach(*graph, ce.toNode, v);
    });

    // Phase 1: Compute exact service window and raw service volume dq.
    OutServicePlan svc = computeOutServiceWindow(outChannels[idx], Q, dt, isWakeAtZero, effBIsInf, effBStep, alloc);
    auto& pieces = svc.pieces;
    auto& dq = svc.dq;
    double& dtActual = svc.dtActual;
    bool& earlyDeplete = svc.earlyDeplete;
    double& earlyCloseRem = svc.earlyCloseRem;
    bool hasCappedCloseRem = false;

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
    const uint32_t groupTurn = turn / 3u;
    const uint32_t groupSlot = (turn < 3u)
        ? (turn % 3u)
        : static_cast<uint32_t>(mixContingentTurn(globalContingentTurn ^ 0x517cc1b727220a95ull) % 3u);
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
    bool evaluatedMatchAndRest = false;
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
        evaluatedMatchAndRest = true;
        bestMatchDrain = SIZE_MAX;
        bestRestDrain = SIZE_MAX;
        restEffectiveKey = {0u, 0u};
        matchEffectiveKey = {0u, 0u};
        budgetEffectiveKey = {0u, 0u};
        restChoiceContingent = false;
        matchChoiceContingent = false;
        restUsedZeroProbe = false;
        matchCanDrain = false;
        if (matchSum.cmp(1.0) >= 0) {
            const auto matchChoice = findBestDrainingEdge(*graph, v, matchEdgeIds, alloc, groupTurn,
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
        const bool flowCycleFloor = onCycle && freshDq.cmp(cycleAtom) <= 0;
        const ZeroRevisitCtx flowZr{
            &outChannels[idx].zeroRejected, &nodeBrokeZeroTime, outZeroTimeCapable,
            outPreferZero && outZeroTimeCapable, &flowUsedZeroProbe
        };
        const CycleRoutingCtx flowCycle{
            &nodeAcc, &pendingTokens, dt, 0u, nullptr,
            groupTurn, &flowChoiceContingent, &intBufs, &outChannels,
            nullptr, globalContingentTurn, outZeroTimeCapable ? &flowZr : nullptr
        };
        allocateEdgesExact(*graph, v, flowEdgeIds, freshDq, flowAllocs, budgetExact,
                           flowCycleFloor, &flowCycle);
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
        const ExactScalar wFlow = positiveEdgeWeightSum(*graph, flowEdgeIds, false, alloc);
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
        const bool anyFlowShare = std::any_of(flowAllocs.begin(), flowAllocs.end(), [](const auto& p) noexcept {
            return p.second.isPositive();
        });
        if (anyFlowShare) {
            CoreVec<ExactPosRat> flowParts(alloc);
            flowParts.reserve(flowAllocs.size());
            for (const auto& [ei, sh] : flowAllocs)
                flowParts.push_back(sh.isPositive() ? sh.toExactPosRat(alloc) : ExactPosRat::zero(alloc));
            addEdgePartDeliveries(*graph, v, flowEdgeIds, flowParts, outInstAcc, outLifAcc, alloc);
        }
        if (anyFlowShare || !evaluatedMatchAndRest) {
            evaluateMatchAndRest(outLifAcc);
        }
    }
    const double budgetD = budgetExact.toDoubleFloor();

    // Phase 2: Build piecewise temporal support windows for MATCH/REST and FLOW.
    OutSupportWindows sw = buildOutSupportWindows(pieces, dt, isWakeAtZero, effBIsInf, chEffB,
                                                  flowFree, freshDq, flowAllocs,
                                                  dtActual, earlyCloseRem, alloc);
    auto& windows = sw.windows;
    auto& flowWindows = sw.flowWindows;
    auto& flowPrefixes = sw.flowPrefixes;
    const size_t pieceCount = std::max<size_t>(1u, windows.size());

    // Pre-reserve ALL FLOW + REST targets, keys, and scratch containers BEFORE dispatchStep, and wire
    // StepMatchPrealloc into ActiveStepFrame so each accepted ogmrStepAddMatch pre-reserves its MATCH
    // slot resources while still inside stepChannel (returning OGMR_STATUS_OUT_OF_MEMORY cleanly on OOM).
    // Once dispatchStep returns, Core's settlement & commit executes strictly noexcept without throwing
    // (any user mergeLoci ogmrLocusSinkWrite OOM is caught locally with max-weight fallback), so
    // consumed/shouldClose/newLocus/matches can NEVER be lost on OOM!
    auto [flowInf, flowFin] = countInfFinShares(*graph, flowAllocs);
    auto [restInf, restFin] = countInfFinEdges(*graph, restEdgeIds);
    const auto [matchInf, matchFin] = countInfFinEdges(*graph, matchEdgeIds);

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
    CoreVec<RuntimeToken> allMatchToks{alloc};
    CoreVec<RuntimeToken> slotToks{alloc};

    slotToks.reserve(matchInfTokens);
    const size_t basePending = checkedAddSize(pendingTokens.size(), staticTokens);
    const size_t baseIntBufs = checkedAddSize(intBufs.size(), checkedAddSize(flowFin, restFin));
    // A fully allocated exit has no deficit, including after normalization.
    const auto canSpill = [&](const CoreVec<uint32_t>& edges) noexcept {
        return positiveEdgeWeightSum(*graph, edges, true).cmp(1.0) < 0;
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
    matchPre.run                 = this;
    matchPre.nodeIdx             = v;
    matchPre.channelId           = cid;
    matchPre.skIdx               = skIdx;
    matchPre.matchEdgeIds        = &matchEdgeIds;
    matchPre.matchExistingBufIdx = &matchExistingBufIdx;
    matchPre.measureIdx          = m0;
    matchPre.shareBase           = shareBase;
    matchPre.shareEnd            = shareEnd;
    matchPre.matchNormRangeWords = matchNormRangeWords;
    matchPre.matchNormSrcWords   = poolEdgeSrcWords;
    matchPre.outRef              = &outRef;
    matchPre.pieceCount          = pieceCount;
    matchPre.chZeroRejSize       = chZeroRejSnap.size();
    matchPre.matchInfTokens      = matchInfTokens;
    matchPre.matchFinEdges       = matchFin;
    matchPre.basePending         = basePending;
    matchPre.baseIntBufs         = baseIntBufs;
    matchPre.baseSpills          = baseSpills;
    matchPre.alwaysContinuous    = alwaysContinuous;
    matchPre.newMatchSpills      = 0;
    matchPre.matchCanSpill       = canHavePool && canSpill(matchEdgeIds);
    std::optional<ExactPosRat> matchGainTotal;
    ExactScalar::PipePrefixScratch matchNormScratch(alloc);
    matchPre.stagedMatches       = &stagedMatches;
    matchPre.allMatchToks        = &allMatchToks;
    matchPre.matchSparePools     = &matchSparePools;
    matchPre.matchGainTotal      = &matchGainTotal;
    matchPre.matchNormScratch    = &matchNormScratch;
    matchPre.matchInexactIdx     = &matchInexactIdx;

    StepReplyLocal stepRep(alloc);
    ExactScalar consumedExact;

    if (didStep) {
        stepRep = dispatchStep(handle, OGMR_CHANNEL_DIRECTION_OUT, m0, cId,
                               &paramsVec, dtActual, budgetD, chLoc, &matchPre);
    }

    // Phase 3: Strictly noexcept zero-alloc commit of callback decisions.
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
        const auto gainSum = distributeMatchGains(pool, stepRep.matches, stagedMatches,
                                                  muRest, matchPoolFloor, matchNorm);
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
            distributeMatchColumnsNoAlloc(
                *graph, matchEdgeIds, pool, *matchGainTotal, matchEdgeBase,
                stepRep.matches, stagedMatches, trackMatches, tagExits,
                poolEdgeTmp, spillPoolTmp, colRemTmp, matchUnitTmp,
                matchInexactIdx, matchNormScratch);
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

        // Emit unhandled deficits (MATCH spills first, then REST spill)
        const double matchSpillDt = matchCont ? dtStream : exitRemDt;
        const double restSpillDt = restCont ? dtStream : exitRemDt;
        for (auto& sm : stagedMatches) {
            const std::optional<uint32_t> matchPKey =
                (sm.rem.isPositive() && matchCont) ? std::optional<uint32_t>(sm.pKeyIdx) : std::nullopt;
            emitUnhandled(m0, matchSpillDt, std::move(sm.rem), sm.hitLocus, matchPKey);
        }
        emitUnhandled(m0, restSpillDt, std::move(restRem), finalLoc, restPKey);
        ledger[m0].absorbed.addNoAlloc(consumedExact);

        // Close callback if closing
        if (closing) {
            dispatchClose(handle, OGMR_CHANNEL_DIRECTION_OUT, m0, cId, closeReason, &paramsVec, finalLoc);
        }
    };
    commit();
}
