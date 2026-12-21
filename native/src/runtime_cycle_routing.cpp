#include "runtime_internal.hpp"

#include <exception>

namespace ogmr::detail {

namespace {

inline void addRatReduced(ExactPosRat& dst, const ExactPosRat& add) {
    if (add.isZero()) return;
    dst = ExactPosRat::add(dst, add);
    dst.reduce();
}

ExactPosRat convertForRouting(const OgmrGraphImpl& g, uint32_t fromMeasure, uint32_t dst,
                              const ExactPosRat& amount) {
    const auto toMeasure = g.nodes[dst].measureIdx;
    if (fromMeasure == toMeasure) return amount;
    const auto* route = g.lexicon->getRoute(fromMeasure, toMeasure);
    if (!route) return ExactPosRat::zero(amount.allocState());
    return ExactPosRat::mul(amount, route->exactRateProd);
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
        if (!trySolveExactMMatrix(matrix, rhs, &failure)) {
            if (failure) std::rethrow_exception(failure);
            if (includeFinite) return false;
            throw std::logic_error("Invalid zero-delay router pivot");
        }
        for (size_t j = 0; j < k; ++j) {
            assert(!rhs[j].isNeg());
            if (!rhs[j].isPos()) continue;
            distribute(j, CoreNodeKind::Lif, rhs[j].mag, [&](uint32_t v, const ExactPosRat& part) {
                if (onlyNonLeakingLif && g.nodes[v].leak != 0.0) return;
                addRatReduced(deliveries[v], part);
            });
        }
        return true;
    }
};

void deliverDualHorizon(const OgmrGraphImpl& g, RouterVisits& instantVisits,
                        RouterVisits& finiteVisits, CoreVec<ExactPosRat>* instantDest,
                        CoreVec<ExactPosRat>& eventualDest, AllocState a,
                        bool onlyNonLeakingLif = false, bool forceFinite = true,
                        bool checkFinitePresent = false,
                        CoreVec<uint8_t>* markInfluenced = nullptr) {
    if (instantVisits.routers.empty() && finiteVisits.routers.empty()) return;
    CoreVec<ExactPosRat> instantFromR(g.nCV, ExactPosRat::zero(a), a);
    if (!instantVisits.routers.empty()) {
        instantVisits.deliver(instantFromR, false, onlyNonLeakingLif);
    }
    if (instantDest) {
        for (uint32_t u = 0; u < g.nCV; ++u) addRatReduced((*instantDest)[u], instantFromR[u]);
    }
    CoreVec<ExactPosRat> eventualFromR(g.nCV, ExactPosRat::zero(a), a);
    bool usedFinite = false;
    const bool shouldRunFinite = !finiteVisits.routers.empty() &&
        (!checkFinitePresent || forceFinite ||
         instantVisits.hasFiniteRouterEdge || instantVisits.hasFiniteLifEdge);
    if (shouldRunFinite) {
        usedFinite = finiteVisits.deliver(eventualFromR, true, true, forceFinite);
    }
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (g.nodes[u].kind != CoreNodeKind::Lif) continue;
        if (onlyNonLeakingLif && g.nodes[u].leak != 0.0) continue;
        const auto& add = (usedFinite && g.nodes[u].leak == 0.0 &&
                           ExactPosRat::cmp(eventualFromR[u], instantFromR[u]) > 0)
            ? eventualFromR[u] : instantFromR[u];
        if (!add.isZero()) {
            addRatReduced(eventualDest[u], add);
            if (markInfluenced) (*markInfluenced)[u] = 1u;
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
        const ExactScalar outSum = positiveEdgeWeightSum(g, g.outEdgeIndices[x]);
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
                addRatReduced(incoming[y], part);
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
        deliverDualHorizon(g, instV, finV, nullptr, incoming, a,
                           /*onlyNonLeakingLif=*/false, /*forceFinite=*/true,
                           /*checkFinitePresent=*/false, stepInf ? &influenced : nullptr);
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
                addRatReduced(spentPulse[y], fireAmt);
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

template<bool ExactCycle, class Weight, class Share>
ExactScalar distributeShares(const ExactScalar& amt, size_t count, Weight weight, Share share,
                             ExactScalar& rem, const CoreVec<uint32_t>* edges = nullptr,
                             const OgmrGraphImpl* graph = nullptr, uint32_t srcNode = 0,
                             const CycleRoutingCtx* cycle = nullptr,
                             int64_t floorBit = INT64_MIN,
                             size_t preferredIdx = SIZE_MAX,
                             const ExactMatchNormCtx* matchNorm = nullptr) noexcept(!ExactCycle) {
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
            const CycleRoutingCtx emptyCtx{};
            const CycleRoutingCtx& cc = cycle ? *cycle : emptyCtx;
            const auto instantAcc = effectiveAccumulators(*graph, cc.nodeAcc, cc.pendingTokens,
                                                          cc.headRemDt, cc.pendingBegin, a,
                                                          cc.srcAccOverride ? srcNode : UINT32_MAX,
                                                          cc.srcAccOverride);
            const uint32_t excludeOut =
                graph->nodes[srcNode].kind == CoreNodeKind::WorldOut ? srcNode : UINT32_MAX;
            const auto eventualAcc = projectedLifAccumulators(*graph, cc.nodeAcc, instantAcc, cc.pendingTokens,
                                                              cc.pendingBegin, cc.intBufs, cc.outChannels,
                                                              excludeOut, a,
                                                              cc.srcAccOverride ? srcNode : UINT32_MAX,
                                                              cc.srcAccOverride);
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
                    const auto drain = findBestDrainingEdge(*graph, srcNode, *edges, a, cc.contingentTurn,
                                                            &postEventualAcc, &residue, true,
                                                            cc.globalTurn, cc.zr);
                    if (drain.found(count) && drain.key[0] == 4u) {
                        if (cc.usedContingent) *cc.usedContingent = true;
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
                    assert(cc.routerPlan);
                    if (cc.routerPlan->empty())
                        *cc.routerPlan = exactIndivisibleLifDeliveries(*graph, srcNode, residue, a);
                    lifDel = cc.routerPlan;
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
                const auto drain = findBestDrainingEdge(*graph, srcNode, *edges, a, cc.contingentTurn,
                                                        &postEventualAcc, &residue, false,
                                                        cc.globalTurn, cc.zr);
                if (drain.found(count)) {
                    if (cc.usedContingent && drain.key[0] == 4u) *cc.usedContingent = true;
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

} // namespace

// Predict arrivals at this event, stopping at the first LIF on each path.
CoreVec<ExactPosRat> effectiveAccumulators(
    const OgmrGraphImpl& g,
    const CoreVec<ExactScalar>* nodeAcc, const CoreVec<RuntimeToken>* pendingTokens,
    double headRemDt, size_t pendingBegin, AllocState a,
    uint32_t overrideNode, const ExactScalar* overrideAcc) {
    CoreVec<ExactPosRat> effectiveAcc(a);
    effectiveAcc.reserve(g.nCV);
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (overrideAcc && u == overrideNode) effectiveAcc.push_back(overrideAcc->toExactPosRat(a));
        else effectiveAcc.push_back(nodeAcc ? (*nodeAcc)[u].toExactPosRat(a) : ExactPosRat::zero(a));
    }
    if (!pendingTokens || pendingBegin >= pendingTokens->size()) return effectiveAcc;

    RouterVisits visits(g, a);
    for (size_t i = pendingBegin; i < pendingTokens->size(); ++i) {
        const auto& t = (*pendingTokens)[i];
        if (t.remDt != headRemDt || !t.amount.isPositive()) continue;
        const auto u = t.targetNode;
        const auto kind = g.nodes[u].kind;
        if (kind == CoreNodeKind::WorldOut) continue;
        auto amount = convertForRouting(g, t.measureIdx, u, t.amount.toExactPosRat(a));
        if (amount.isZero()) continue;
        if (kind == CoreNodeKind::Lif) addRatReduced(effectiveAcc[u], amount);
        else visits.inject(u, std::move(amount));
    }
    if (!visits.routers.empty()) visits.deliver(effectiveAcc);
    return effectiveAcc;
}

// Project eventual balances for non-leaking LIFs directly from base accumulators,
// ALL pending tokens (including delayed exits of equal-remDt pending routers),
// finite internal queues, and unconditional open-channel FLOW shares.
CoreVec<ExactPosRat> projectedLifAccumulators(
    const OgmrGraphImpl& g,
    const CoreVec<ExactScalar>* nodeAcc, const CoreVec<ExactPosRat>& instantAcc,
    const CoreVec<RuntimeToken>* pendingTokens, size_t pendingBegin,
    const CoreVec<IntBufState>* intBufs, const CoreVec<OutChState>* outChannels,
    uint32_t excludeOutNode, AllocState a,
    uint32_t overrideNode, const ExactScalar* overrideAcc) {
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
            addRatReduced(projected[u], amount);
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
            const ExactScalar flowSum = positiveEdgeWeightSum(g, flowEdges);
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
    deliverDualHorizon(g, instantVisits, finiteVisits, nullptr, projected, a,
                       /*onlyNonLeakingLif=*/true, /*forceFinite=*/true,
                       /*checkFinitePresent=*/false);
    return projected;
}

void addEdgePartDeliveries(
    const OgmrGraphImpl& g, uint32_t src, const CoreVec<uint32_t>& edges,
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
                addRatReduced(instantDest[dst], conv);
                addRatReduced(eventualDest[dst], conv);
            } else if (g.nodes[dst].leak == 0.0) {
                addRatReduced(eventualDest[dst], conv);
            }
        } else {
            if (infBw) instantVisits.inject(dst, conv);
            finiteVisits.inject(dst, conv);
        }
    }
    deliverDualHorizon(g, instantVisits, finiteVisits, &instantDest, eventualDest, a,
                       /*onlyNonLeakingLif=*/false, /*forceFinite=*/anyFiniteEdge,
                       /*checkFinitePresent=*/true);
}

// Return the best positive-weight edge in `edgeIds` that can drain, contract, or trap
// an indivisible atom without first returning to `v`, ranked by unconditional-first tier.
// A WorldOut inside v's SCC is unconditional iff NONE of its FLOW/MATCH/REST groups can
// return 100% of an atom to v's SCC. A LIF inside v's SCC is an unconditional trap/drain
// only when the candidate atom cannot replenish it to firing threshold.
// When only callback-contingent (Tier 4) edges exist, alternate shortest unbroken zero-time
// revisit sweeps (O(|V|^2) worst-case drop on arbitrary-length rejection rings) with
// deterministic 2-sweep + aperiodic global-turn rotation.
DrainChoice findBestDrainingEdge(
    const OgmrGraphImpl& g, uint32_t v,
    const CoreVec<uint32_t>& edgeIds, AllocState a,
    uint32_t turn,
    const CoreVec<ExactPosRat>* lifAcc,
    const ExactPosRat* atom,
    bool tier4WorldOutOnly,
    uint64_t globalTurn,
    const ZeroRevisitCtx* zr) {
    if (edgeIds.empty()) return {};
    CoreVec<uint8_t> worldCanLoop(g.nCV, 0u, a);
    CoreVec<uint8_t> worldFlowLtOne(g.nCV, 0u, a);
    CoreVec<uint8_t> lifCanRefire(g.nCV, 0u, a);
    for (uint32_t u = 0; u < g.nCV; ++u) {
        if (g.nodes[u].kind == CoreNodeKind::WorldOut) {
            if (worldCanLoopInScc(g, u, v)) worldCanLoop[u] = 1u;
            if (positiveEdgeWeightSum(g, g.exitEdgesOf(u, OGMR_EXIT_KIND_FLOW), true).cmp(1.0) < 0) {
                worldFlowLtOne[u] = 1u;
            }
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
                if (!contSeed &&
                    positiveEdgeWeightSum(g, g.exitEdgesOf(u, OGMR_EXIT_KIND_REST), true).cmp(1.0) < 0) {
                    contSeed = true;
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

// MATCH and REST quantities are unknown until the callback returns. All
// storage, including the maximum possible residual, is reserved beforehand.
void distributePreparedEdges(
    const OgmrGraphImpl& g, uint32_t srcNode, const CoreVec<uint32_t>& edges,
    const ExactScalar& amt, EdgeShares& shares, ExactScalar& rem,
    int64_t floorBit, size_t preferredIdx) noexcept {
    distributeShares<false>(amt, edges.size(),
        [&](size_t i) -> const ExactScalar& { return g.edges[edges[i]].weight; },
        [&](size_t i) -> ExactScalar& { return shares[i].second; },
        rem, &edges, &g, srcNode, nullptr, floorBit, preferredIdx, nullptr);
}

ExactScalar distributeMatchGains(
    const ExactScalar& pool, const CoreVec<MatchReportItem>& matches,
    CoreVec<OgmrRunImpl::StepMatchPrealloc::StagedSlot>& staged,
    ExactScalar& muRest, int64_t floorBit,
    const ExactMatchNormCtx& matchNorm) noexcept {
    return distributeShares<false>(pool, staged.size(),
        [&](size_t i) { return matches[i].gain; },
        [&](size_t i) -> ExactScalar& { return staged[i].quantity; },
        muRest, nullptr, nullptr, 0, nullptr, floorBit, SIZE_MAX, &matchNorm);
}

void allocateEdgesExact(
    const OgmrGraphImpl& g, uint32_t srcNode, const CoreVec<uint32_t>& edges,
    const ExactScalar& amt, EdgeShares& shares, ExactScalar& rem,
    bool exactCycleFloor, const CycleRoutingCtx* ctx) {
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
            [&](size_t i) -> ExactScalar& { return shares[i].second; },
            rem, &edges, &g, srcNode, ctx, INT64_MIN, SIZE_MAX, nullptr);
    } else {
        distributePreparedEdges(g, srcNode, edges, amt, shares, rem);
    }
}

// Stage both metadata vectors and the independent queue balance. The share
// itself moves into the arrival after its contribution to q has been read.
void reserveBuffers(
    OgmrRunImpl& run, CoreVec<IntBufState>& spares,
    const EdgeShares& shares, uint32_t m,
    const ExactScalar* upper, int64_t base, size_t additions) {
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

} // namespace ogmr::detail
