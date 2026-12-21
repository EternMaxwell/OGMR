#include "conformance_harness.hpp"

namespace {

using namespace ogmr::test;
void runRound19_CyclesAndDrainers() {
    using ogmr::detail::ExactScalar;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto finished = OGMR_RUN_STATE_FINISHED;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;

    // 19.1a (T3-R16-H1). Two-router delayed deficit cycle: A -> B (B=1), B -> A (w=0.5, inf).
    // B has delayDist == 1 and must still floor once the recirculating atom hits 2^-1088.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto in = w.node(), a = w.node(), b = w.node();
        w.edge(in, a);
        w.edge(a, b, 1.0, 1.0);
        w.edge(b, a, 0.5);
        const int start = mode == fixed ? 0 : -1070;
        w.amount = std::ldexp(1.0, start);
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_EQ(w.graph->delayDist[a - 1], 0u);
        ASSERT_EQ(w.graph->delayDist[b - 1], 1u);
        for (int exponent = start - 1; exponent >= -1088; --exponent) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            ASSERT_EQ(w.run->intBufs.front().q.cmp(ExactScalar::fromPow2(exponent)), 0) << exponent;
        }
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        EXPECT_TRUE(w.run->intBufs.front().q.isZero());
        w.single(w.amount, 0.0, w.amount, 0.0);
    }

    // 19.1b. Three-router delayed deficit cycle: A -> B (B=1), B -> C (inf), C -> A (w=0.5, inf).
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto in = w.node(), a = w.node(), b = w.node(), c = w.node();
        w.edge(in, a);
        w.edge(a, b, 1.0, 1.0);
        w.edge(b, c);
        w.edge(c, a, 0.5);
        constexpr int start = -1070;
        w.amount = std::ldexp(1.0, start);
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        for (int exponent = start - 1; exponent >= -1088; --exponent) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            ASSERT_EQ(w.run->intBufs.front().q.cmp(ExactScalar::fromPow2(exponent)), 0) << exponent;
        }
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        EXPECT_TRUE(w.run->intBufs.front().q.isZero());
        w.single(w.amount, 0.0, w.amount, 0.0);
    }

    // 19.1c. Delayed contractive-conversion cycle (twin of T3-R16-H1):
    // m0 -> m1 (rate 1.0), m1 -> m0 (rate 0.5), unit edge weights throughout.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(2);
        w.convert(0, 1, 1.0);
        w.convert(1, 0, 0.5);
        const auto in = w.node(0), a = w.node(0), b = w.node(1);
        w.edge(in, a);
        w.edge(a, b, 1.0, 1.0);
        w.edge(b, a);
        constexpr int start = -1070;
        w.amount = std::ldexp(1.0, start);
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        for (int exponent = start - 1; exponent >= -1088; --exponent) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            ASSERT_EQ(w.run->intBufs.front().q.cmp(ExactScalar::fromPow2(exponent)), 0) << exponent;
        }
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        EXPECT_TRUE(w.run->intBufs.front().q.isZero());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->physicalHeldExact(1).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }

    // 19.2 (T3-R16-M1). L crosses threshold at t=0.6 (rem=0.4) before C's impulse
    // at t=0.9 (rem=0.1). Parallel equal-span pipes coalesce before splitting so
    // the post-fire cut [0.4, 0.1] uses exact 0.1/0.4 = 1/4 identically to a single pipe.
    std::vector<ChannelEvent> singlePipe;
    for (bool parallel : {false, true}) {
        SCOPED_TRACE(parallel);
        ConformanceGraph w(1, 10);
        const auto in = w.node(), c = w.node(0, 9.0), lif = w.node(0, 18.0);
        w.edge(in, c, 10.0 / 64.0, 10.0);
        const size_t count = parallel ? 2u : 1u;
        for (size_t i = 0; i < count; ++i)
            w.edge(in, lif, (parallel ? 15.0 : 30.0) / 64.0, parallel ? 15.0 : 30.0);
        w.edge(c, lif);
        w.amount = 64.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        ASSERT_EQ(w.run->tickSteppedEdges.size(), count + 1);
        EXPECT_TRUE(w.fired(c));
        EXPECT_TRUE(w.fired(lif));
        w.single(64.0, 0.0, 64.0, 0.0);
        w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2 O3 S3 C3 O4 S4 C4 O5 S5 C5");
        w.channel(1, 0, {{1.0, 24.0}}, depleted);
        w.channel(2, 0, {{0.4, 18.0}}, depleted);
        w.channel(3, 0, {{0.1, 18.0}}, depleted);
        w.channel(4, 0, {{0.0, 1.0}}, depleted);
        w.channel(5, 0, {{0.0, 3.0}}, depleted);
        if (parallel) EXPECT_EQ(w.trace, singlePipe);
        else singlePipe = w.trace;
    }

    // 19.3. WorldOut delayed deficit feedback cycles (FLOW, REST, MATCH gain,
    // and immediate-rejection REST) must all floor at 2^-1088 and terminate cleanly.
    for (int kind = 0; kind < 4; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            const auto in = w.node(), out = w.sink();
            w.edge(in, out);
            if (kind == 0) {
                w.edge(out, out, 0.5, 1.0, OGMR_EXIT_KIND_FLOW);
                w.consumeZero = true;
            } else if (kind == 1) {
                w.edge(out, out, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.consumeZero = true;
            } else if (kind == 2) {
                w.edge(out, out, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 0.5), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    return world.originalStep(ud, info, sc);
                };
            } else {
                w.edge(out, out, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    world.record('O', *info, 0.0, info->topologyBandwidth);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                        EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                    }
                    return kInf;
                };
            }
            constexpr int start = -1070;
            w.amount = std::ldexp(1.0, start);
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            for (int exponent = start - 2; exponent >= -1088; --exponent) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                ASSERT_EQ(w.run->intBufs.size(), 1u);
                ASSERT_EQ(w.run->intBufs.front().q.cmp(ExactScalar::fromPow2(exponent)), 0) << exponent;
            }
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            w.checkState(finished);
            EXPECT_TRUE(w.run->intBufs.front().q.isZero());
            w.single(w.amount, 0.0, w.amount, 0.0);
        }
    }

    // 19.4. A finite-bandwidth concept channel preserves an InCh stream key while
    // resetting zeroHops. Contractive conversion feedback through it must still floor.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(2);
        w.convert(0, 1, 1.0);
        w.convert(1, 0, 0.5);
        const auto in = w.node(0), out = w.sink(0), b = w.node(1);
        w.edge(in, out);
        w.edge(out, b, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(b, out);
        w.consumeZero = true;
        w.inB = 1.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            return 1.0;
        };
        constexpr int start = -1070;
        w.amount = std::ldexp(1.0, start);
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        // Tick 1 refills ch 0 at 2^-1071 (fromDelay=true, InCh). Each later tick
        // closes the prior channel and steps its newly opened successor (-2/tick).
        for (int exponent = start - 1; exponent >= -1087; exponent -= 2) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            ASSERT_FALSE(w.run->outChannels.empty());
            const auto& ch = w.run->outChannels.back();
            EXPECT_FALSE(ch.closed);
            EXPECT_TRUE(ch.fromDelay);
            EXPECT_EQ(w.run->streamKeys[ch.streamKeyIdx].kind,
                      ogmr::detail::StreamKeyKind::InCh);
            ASSERT_EQ(ch.q.cmp(ExactScalar::fromPow2(exponent)), 0) << exponent;
        }
        // Final halving: 2^-1087 -> 2^-1088 -> floor(2^-1089) == 0, then drain close.
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        ASSERT_EQ(w.run->outChannels.size(), 10u);
        for (const auto& ch : w.run->outChannels) {
            EXPECT_TRUE(ch.closed);
            EXPECT_TRUE(ch.q.isZero());
            EXPECT_EQ(w.run->streamKeys[ch.streamKeyIdx].kind,
                      ogmr::detail::StreamKeyKind::InCh);
        }
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->physicalHeldExact(1).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }

    // 19.5. Unequal spans [1.0, 0.25] and [1.0, 0.0] with laterStart = 0.25 + 2^-54:
    // 1.0 - laterStart rounds to 0.75 == minSpan. Exact prefix is 0.9375 - 5*2^-56 > theta1
    // (0.9375 - 8*2^-56), whereas double-cutting with endRem=0.25 yields 0.9375 - 10*2^-56 < theta1.
    // Even with L2 queued first at `later`, L1 crosses strictly earlier at nextafter(later, 1.0).
    {
        ConformanceGraph w;
        const double later = std::nextafter(0.25, 1.0); // 0.25 + 2^-54
        const double earlier = std::nextafter(later, 1.0); // 0.25 + 2*2^-54
        ASSERT_EQ(1.0 - later, 0.75);
        const double theta1 = std::nextafter(0.9375, 0.0); // 0.9375 - 8*2^-56
        const auto l1 = w.node(0, theta1), l2 = w.node(0, 0.5);
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        w.inject(l2, later, 0.0, 0.5);
        w.inject(l1, 1.0, 0.75, 0.75);
        w.inject(l1, 1.0, 1.0, 0.25);
        w.inject(l1, later, 0.0, 0.5);
        ExactScalar total(2.0);
        w.single(total, 0.0, 0.0, total);
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        EXPECT_TRUE(w.fired(l1));
        EXPECT_TRUE(w.fired(l2));
        w.single(total, 0.0, total, 0.0);
        w.channel(2, 0, {{earlier, theta1}}, depleted);
        w.channel(3, 0, {{later, 0.5}}, depleted);
    }

    // 19.6 (T3-R17-H1). A draining FLOW or MATCH path must absorb the final grid
    // atom instead of flooring to 0 and looping forever through a unit-weight REST self-edge.
    for (int variant = 0; variant < 3; ++variant) {
        SCOPED_TRACE(variant);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            if (variant != 1) w.relay = w.addConcept("drain");
            const auto in = w.node(), out = w.sink();
            w.edge(in, out);
            w.edge(out, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
            OgmrNodeId routerNode = 0u;
            if (variant == 0) {
                // Direct FLOW exit (T3-R17-H1 exact witness): 100% drains to sink s.
                const auto s = w.node(0, 0, 0, w.relay);
                w.edge(out, s, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                w.consumeZero = true;
            } else if (variant == 1) {
                // Indirect FLOW drain via deficit router R -> W (w=0.5). Earlier continuous
                // zero-time returns are blocked to RestSpill; the final grid atom drains at R.
                routerNode = w.node();
                w.edge(out, routerNode, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(routerNode, out, 0.5);
                w.consumeZero = true;
            } else {
                // MATCH gain deficit (0.5) on a draining MATCH exit vs unit-weight REST self-edge.
                const auto s = w.node(0, 0, 0, w.relay);
                w.edge(out, s, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 0.5), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    return world.originalStep(ud, info, sc);
                };
            }
            constexpr int start = -1070;
            w.amount = std::ldexp(1.0, start);
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            if (variant != 1) {
                // Variants 0 and 2 halve on each step (twice on tick 1 -> start - 2 .. -1088).
                for (int exponent = start - 2; exponent >= -1088; --exponent) {
                    ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                    ASSERT_EQ(w.run->intBufs.size(), 1u);
                    ASSERT_EQ(w.run->intBufs.front().q.cmp(ExactScalar::fromPow2(exponent)), 0) << exponent;
                }
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            } else {
                int ticks = 0;
                while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 256) {
                    ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                    ++ticks;
                }
                EXPECT_LT(ticks, 64);
            }
            w.checkState(finished);
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            EXPECT_TRUE(w.run->intBufs.front().q.isZero());
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            if (variant == 1) {
                w.single(w.amount, 0.0, w.amount, 0.0);
                // Verify both RouterSpill at routerNode and RestSpill at out actually opened.
                bool sawRouterSpill = false;
                bool sawRestSpill = false;
                for (const auto& u : w.run->unhandledChs) {
                    if (u.keyIdx == UINT32_MAX) continue;
                    const auto& k = w.run->unhandledKeys[u.keyIdx];
                    if (k.kind == ogmr::detail::UnhandledKeyKind::RouterSpill && k.a == routerNode - 1)
                        sawRouterSpill = true;
                    if (k.kind == ogmr::detail::UnhandledKeyKind::RestSpill && k.a == out - 1)
                        sawRestSpill = true;
                }
                EXPECT_TRUE(sawRouterSpill);
                EXPECT_TRUE(sawRestSpill);
            } else {
                // 100% of input reaches relay sink s (none spills at out): every emitted
                // persistent unhandled channel belongs to relay sink s.
                ExactScalar outTotal = w.run->ledger[0].absorbed;
                outTotal.add(w.run->ledger[0].unhandled);
                EXPECT_EQ(outTotal.cmp(w.amount), 0);
                size_t relaySteps = 0u;
                for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, w.relay))
                    if (ev.event == 'S') ++relaySteps;
                EXPECT_GE(relaySteps, 18u);
                for (const auto& u : w.run->unhandledChs) {
                    if (u.keyIdx == UINT32_MAX) continue;
                    const auto& k = w.run->unhandledKeys[u.keyIdx];
                    EXPECT_EQ(k.kind, ogmr::detail::UnhandledKeyKind::RestSpill);
                    EXPECT_EQ(w.graph->nodes[k.a].conceptId, w.relay);
                }
            }
        }
    }

    // 19.7 (T3-R18-H1, T3-R18-H2, T3-R19-H1). Generalized WorldOut drainer search:
    //  0-1) Downstream WorldOut X with REST deficit (0.5) via FLOW and via MATCH gain deficit;
    //  2)   Fully allocated sum(FLOW)==1.0 with finite self-edge vs router drainer R;
    //  3)   Non-leaking LIF FLOW trap vs unit REST self-edge;
    //  4)   Lossless WorldOut Y vs deficit R on sum(REST)==1.0;
    //  5-6) T3-R19-H1: lossless WorldOut Y with unused contingent MATCH exit vs deficit R
    //       in both candidate insertion orders (starting directly at q = 2^-1088 via 2^-18 weight);
    //  7)   Lossless WorldOut Y with flowSum==1.0 masking a dead REST exit vs deficit R;
    //  8)   Cross-group inversion guard: contingent MATCH behind FLOW (Tier 4) must not
    //       divert the final atom away from an unconditional deficit router on REST (Tier 2);
    //  9)   T3-R20-H1: A <-> B (FLOW, 0.5, B=1) with local REST deficit (0.5) and non-returning MATCH;
    //  10)  T3-R20-H2: W -> Y (REST, 0.75, B=1) with Y -> S (REST) + looping Y -> W (MATCH, 1.0) vs R (0.25);
    //  11)  Pure Tier-4 dual-contingent symmetry (no unconditional drainer): Y1 loops via MATCH, Y2 drains via MATCH;
    //  12)  T3-R21-H1: unequal Tier-4 distances (FLOW->{4,0} vs REST->Z->Y2 {4,1}) still rotate;
    //  13)  T3-R21-H2: immediate open rejection at W still rotates contingent REST targets Y1 -> Y2;
    //  14)  T3-R21-H3: plain Router W -> looping WorldOut Y (0.75) vs deficit Router R (0.25) picks R;
    //  15)  T3-R21-H4: downstream WorldOut Y with FLOW->S + REST->W (rejects on open) loses to deficit Router R;
    //  16)  Non-indivisible (2*2^-1088) Router W with zero-delay cycle, looping WorldOut Y (0.625), and deficit R (0.25);
    //  17)  Self-looping MATCH gain=1.0 on W still advances contingent turn so FLOW rotates Y1 -> Y2;
    //  18)  Tier-4 FLOW vs empty MATCH + self-looping REST still yields to budget so adapter MATCH deficit drains.
    for (int kind = 0; kind < 19; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            if (kind == 0 || kind == 1 || kind >= 4) w.relay = w.addConcept("aux");
            if (kind == 11 || kind == 12 || kind == 13 || kind == 17) w.delay = w.addConcept("aux2");
            const auto in = w.node(), out = (kind == 14 || kind == 16) ? w.node() : w.sink();
            w.edge(in, out, (kind >= 5) ? 0x1p-18 : 1.0);
            if (kind == 0) {
                // T3-R18-H1 (FLOW): W -> X (FLOW, 0.5), X -> W (REST, 0.5), W -> W (REST, 1.0, B=1).
                const auto x = w.node(0, 0, 0, w.relay);
                w.edge(out, x, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(x, out, 0.5, kInf, OGMR_EXIT_KIND_REST);
                w.edge(out, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 1) {
                // T3-R18-H1 (MATCH): W -> X (MATCH, 1.0) with gain 0.5, X -> W (REST, 0.5), W -> W (REST, 1.0, B=1).
                const auto x = w.node(0, 0, 0, w.relay);
                w.edge(out, x, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.edge(x, out, 0.5, kInf, OGMR_EXIT_KIND_REST);
                w.edge(out, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 0.5), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay)
                        return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 2) {
                // T3-R18-H2: sum(FLOW)==1.0 with W -> W (FLOW, 0.5, B=1) vs W -> R (FLOW, 0.5, inf), R -> W (0.5).
                const auto r = w.node();
                w.edge(out, out, 0.5, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(out, r, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(r, out, 0.5);
                w.edge(out, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.consumeZero = true;
            } else if (kind == 3) {
                // Non-leaking LIF trap on FLOW vs unit-weight REST self-edge.
                const auto lif = w.node(0, 1.0);
                w.edge(out, lif, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(lif, out, 1.0);
                w.edge(out, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.consumeZero = true;
            } else if (kind == 4) {
                // sum(REST)==1.0 inside noexcept commit: lossless WorldOut Y (B=1) vs deficit Router R (inf).
                const auto y = w.node(0, 0, 0, w.relay), r = w.node();
                w.edge(out, y, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(y, out, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(out, r, 0.5, kInf, OGMR_EXIT_KIND_REST);
                w.edge(r, out, 0.5);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 5 || kind == 6) {
                // T3-R19-H1 exact witness in both candidate edge insertion orders:
                // lossless WorldOut Y with unused contingent MATCH exit Y -> S must not beat deficit R.
                const auto y = w.node(0, 0, 0, w.relay), r = w.node(), s = w.node();
                if (kind == 5) {
                    w.edge(out, y, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                    w.edge(out, r, 0.5, kInf, OGMR_EXIT_KIND_REST);
                } else {
                    w.edge(out, r, 0.5, kInf, OGMR_EXIT_KIND_REST);
                    w.edge(out, y, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                }
                w.edge(y, out, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(r, out, 0.5);
                w.edge(y, s, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 7) {
                // Lossless WorldOut Y with flowSum==1.0 masking a dead REST exit Y -> S must not beat deficit R.
                const auto y = w.node(0, 0, 0, w.relay), r = w.node(), s = w.node();
                w.edge(out, y, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(out, r, 0.5, kInf, OGMR_EXIT_KIND_REST);
                w.edge(y, out, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(y, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(r, out, 0.5);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 8) {
                // Cross-group guard: contingent MATCH behind FLOW (Y) must not preempt unconditional REST (R).
                const auto y = w.node(0, 0, 0, w.relay), r = w.node(), s = w.node();
                w.edge(out, y, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(y, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(y, s, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.edge(out, r, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(r, out, 0.5);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 9) {
                // T3-R20-H1: A <-> B (FLOW, 0.5, B=1), local REST deficit (0.5, B=1), non-returning MATCH -> S.
                const auto b = w.node(0, 0, 0, w.relay), s = w.node();
                w.edge(out, b, 0.5, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(b, out, 0.5, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(out, out, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(b, b, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(out, s, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.edge(b, s, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 10) {
                // T3-R20-H2: W -> Y (REST, 0.75, B=1) with Y -> S (REST) + looping Y -> W (MATCH, 1.0, B=1)
                // must NOT beat unconditional deficit router W -> R (REST, 0.25, inf).
                const auto y = w.node(0, 0, 0, w.relay), r = w.node(), s = w.node();
                w.edge(out, y, 0.75, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(out, r, 0.25, kInf, OGMR_EXIT_KIND_REST);
                w.edge(r, out, 0.5);
                w.edge(y, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(y, out, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 1.0), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 11) {
                // Pure Tier-4 dual-contingent symmetry: Y1 loops on MATCH gain=1, Y2 drains on MATCH gain=1.
                // Round-robin contingent turn tries Y1 then Y2 and terminates cleanly.
                const auto y1 = w.node(0, 0, 0, w.relay), y2 = w.node(0, 0, 0, w.delay), s = w.node();
                w.edge(out, y1, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(out, y2, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(y1, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(y1, out, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.edge(y2, s, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.edge(y2, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT &&
                        (info->conceptId == world.relay || info->conceptId == world.delay)) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 1.0), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 12) {
                // T3-R21-H1: unequal Tier-4 distances: FLOW -> Y1 ({4,0}, loops) vs REST -> Z -> Y2 ({4,1}, drains).
                const auto y1 = w.node(0, 0, 0, w.relay), z = w.node(), y2 = w.node(0, 0, 0, w.delay), s = w.node();
                w.edge(out, y1, 0.5, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(out, z, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(z, y2, 1.0, kInf);
                w.edge(y1, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(y1, out, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.edge(y2, s, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.edge(y2, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT &&
                        (info->conceptId == world.relay || info->conceptId == world.delay)) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 1.0), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 13) {
                // T3-R21-H2: immediate open rejection at W must still rotate Tier-4 REST targets Y1 -> Y2.
                const auto y1 = w.node(0, 0, 0, w.relay), y2 = w.node(0, 0, 0, w.delay), s = w.node();
                w.edge(out, y1, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(out, y2, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(y1, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(y1, out, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.edge(y2, s, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.edge(y2, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    world.record('O', *info, 0.0, info->topologyBandwidth);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out)
                        EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                    return kInf;
                };
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT &&
                        (info->conceptId == world.relay || info->conceptId == world.delay)) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 1.0), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 14) {
                // T3-R21-H3: plain Router W -> looping WorldOut Y (0.75) vs deficit Router R (0.25) picks R.
                const auto y = w.node(0, 0, 0, w.relay), r = w.node(), s = w.node();
                w.edge(out, y, 0.75, kInf);
                w.edge(out, r, 0.25, kInf);
                w.edge(r, out, 0.5);
                w.edge(y, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(y, out, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 1.0), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 15) {
                // T3-R21-H4: downstream WorldOut Y with FLOW->S (1.0) + REST->W (1.0, B=1) rejecting on open
                // must NOT beat unconditional deficit Router R (0.25).
                const auto y = w.node(0, 0, 0, w.relay), r = w.node(), s = w.node();
                w.edge(out, y, 0.75, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(out, r, 0.25, kInf, OGMR_EXIT_KIND_REST);
                w.edge(r, out, 0.5);
                w.edge(y, s, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(y, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    world.record('O', *info, 0.0, info->topologyBandwidth);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay)
                        EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                    return kInf;
                };
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 16) {
                // Non-indivisible (2*2^-1088) Router W with zero-delay cycle, looping WorldOut Y (0.625),
                // and deficit Router R (0.25): residue must route to R instead of compounding into Y.
                const auto y = w.node(0, 0, 0, w.relay), r = w.node(), z = w.node(), s = w.node();
                w.edge(out, y, 0.625, 1.0);
                w.edge(out, r, 0.25, 1.0);
                w.edge(out, z, 0.125, kInf);
                w.edge(z, out, 1.0, kInf);
                w.edge(r, out, 0.5, 1.0);
                w.edge(y, out, 1.0, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(y, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 17) {
                // Self-looping MATCH gain=1.0 on W still advances contingent turn so FLOW rotates Y1 -> Y2.
                const auto y1 = w.node(0, 0, 0, w.relay), y2 = w.node(0, 0, 0, w.delay), s = w.node();
                w.edge(out, y1, 0.25, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(out, y2, 0.25, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(out, out, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.edge(out, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(y1, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(y1, out, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.edge(y2, s, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
                w.edge(y2, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT &&
                        (info->conceptId == world.out || info->conceptId == world.relay ||
                         info->conceptId == world.delay)) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 1.0), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else {
                // Tier-4 FLOW vs empty MATCH + self-looping REST still yields to budget so MATCH deficit drains.
                const auto y1 = w.node(0, 0, 0, w.relay), s = w.node();
                w.edge(out, y1, 0.5, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(out, out, 1.0, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(y1, s, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(y1, out, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 0.5), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 1.0), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            }
            w.amount = (kind == 16) ? std::ldexp(1.0, -1069) : std::ldexp(1.0, -1070);
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 256) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                ++ticks;
            }
            w.checkState(finished);
            EXPECT_LT(ticks, 64);
            if ((kind >= 5 && kind <= 10) || kind == 14 || kind == 15) EXPECT_EQ(ticks, 1);
            if (kind >= 11 && kind <= 18 && kind != 14 && kind != 15) EXPECT_LE(ticks, 16);
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
        }
    }

    // 19.8 (T3-R22-H1..H4 + queued-intBufs & 2-LIF ping-pong variants):
    // LIF residue ranking must evaluate against post-debit / projected non-leaking LIF balances
    // (including floored shares, pendingTokens, and intBufs), treat finite-bandwidth non-leaking LIF
    // refires as unsafe escapes, exclude replenishable LIFs from Tier-3 trap priority, and apply
    // unified WorldOut-loop + Router-escape priority to LIF-originated cycle residues.
    for (int kind = 0; kind < 7; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            if (kind >= 5) w.relay = w.addConcept("aux");
            const double T = std::numeric_limits<double>::denorm_min();
            constexpr double a = 0x1p-14;
            constexpr double halfA = 0x1p-15;
            const auto in = w.node();
            const auto L = w.node(0, T);
            OgmrNodeId A = 0;
            if (kind == 0 || kind == 1) {
                A = w.node(0, T);
                w.edge(in, L, 0.5);
                w.edge(in, A, 0.5 - halfA);
                w.edge(L, L, 1.0 - halfA);
                w.edge(L, A, halfA, (kind == 1) ? 1.0 : kInf);
                if (kind == 1) {
                    w.edge(A, A, 1.0 - halfA);
                    w.edge(A, L, halfA, 1.0);
                }
                w.amount = 2.0 * T;
            } else if (kind == 2 || kind == 3) {
                const auto W = w.node(), R = w.node();
                w.edge(in, L, 1.0);
                w.edge(L, L, 1.0 - a, (kind == 3) ? 1.0 : kInf);
                w.edge(L, W, a, (kind == 3) ? kInf : 1.0);
                w.edge(W, L, 0.5, 1.0);
                w.edge(W, R, 0.5);
                w.edge(R, W, 0.5);
                w.amount = T;
            } else if (kind == 4) {
                const auto W = w.sink();
                w.edge(in, L, 1.0);
                w.edge(L, L, 1.0 - a);
                w.edge(L, W, a, 1.0);
                w.edge(W, L, 0.5, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(W, W, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.consumeZero = true;
                w.amount = T;
            } else {
                const auto Y = w.node(0, 0, 0, w.relay), R = w.node();
                w.edge(in, L, 1.0);
                w.edge(L, L, 1.0 - a);
                w.edge(L, Y, 3.0 * 0x1p-16, 1.0);
                w.edge(L, R, 0x1p-16);
                w.edge(R, L, 0.5);
                w.edge(Y, L, 1.0, 1.0, (kind == 5) ? OGMR_EXIT_KIND_FLOW : OGMR_EXIT_KIND_REST);
                if (kind == 6) {
                    w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                        auto& world = *static_cast<ConformanceGraph*>(ud);
                        world.record('O', *info, 0.0, info->topologyBandwidth);
                        if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay)
                            EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                        return kInf;
                    };
                }
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
                w.amount = T;
            }
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 256) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                ++ticks;
            }
            w.checkState(finished);
            EXPECT_LE(ticks, (kind == 0 || kind == 1 || kind >= 5) ? 1 : 2);
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->pendingTokens.empty());
            for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
            if (kind >= 5) {
                EXPECT_TRUE(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.relay).empty());
            }
        }
    }

    // 19.9 (T3-R23-H1..H4 + T3-R23-H3 reverse edge-order control):
    //  0-1) T3-R23-H1: in-SCC non-leaking LIF with surplus (T + 4u and 1.5T) yields to deficit Router R;
    //  2)   T3-R23-H2: finite first hop L -> P (B=1) -> L (inf) projected into eventual balance;
    //  3-4) T3-R23-H3: equal-remDt pending Router P -> L (B=1) in both insertion orders;
    //  5)   T3-R23-H4: same-settlement FLOW (1-a) projected into LIF balance before WorldOut REST selection.
    for (int kind = 0; kind < 6; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            if (kind == 5) w.relay = w.addConcept("aux");
            const double T = 0x1p-1073;
            constexpr double a = 0x1p-15;
            const auto in = w.node();
            const auto L = w.node(0, T);
            if (kind == 0 || kind == 1) {
                const auto R = w.node();
                w.edge(in, L, (kind == 0) ? (0.5 + 0x1p-14) : 1.0);
                w.edge(L, L, 1.0 - 0.5 * a);
                w.edge(L, R, 0.5 * a);
                w.edge(R, L, 0.5);
                w.amount = (kind == 0) ? (2.0 * T) : (1.5 * T);
            } else if (kind == 2) {
                const auto P = w.node(), R = w.node();
                w.edge(in, L, 1.0);
                w.edge(L, L, 1.0 - 1.5 * a);
                w.edge(L, P, 1.25 * a, 1.0);
                w.edge(L, R, 0.25 * a);
                w.edge(P, L, 1.0);
                w.edge(R, L, 0.5);
                w.amount = T;
            } else if (kind == 3 || kind == 4) {
                const auto P = w.node(), U = w.node(), R = w.node();
                w.edge(in, L, 1.0);
                if (kind == 3) {
                    w.edge(L, P, 1.0 - a);
                    w.edge(L, U, a);
                } else {
                    w.edge(L, U, a);
                    w.edge(L, P, 1.0 - a);
                }
                w.edge(P, L, 1.0, 1.0);
                w.edge(U, L, 0.75);
                w.edge(U, R, 0.25);
                w.edge(R, L, 0.5);
                w.amount = T;
            } else {
                const auto W = w.sink(), Y = w.node(0, 0, 0, w.relay);
                w.edge(in, L, 1.0);
                w.edge(L, W, 1.0, 1.0);
                w.edge(W, L, 1.0 - a, 1.0, OGMR_EXIT_KIND_FLOW);
                w.edge(W, L, 0.75, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(W, Y, 0.25, 1.0, OGMR_EXIT_KIND_REST);
                w.edge(Y, W, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
                w.amount = T;
            }
            if (kind == 0) {
                // Verify zero ACTIVATION_LIMIT_HIT diagnostics on the near-surplus H1 case.
                w.adapter.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
                    if (d && d->code == OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT) {
                        ADD_FAILURE() << "Unexpected ACTIVATION_LIMIT_HIT on H1 surplus case";
                    }
                    (void)ud;
                };
            }
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            const int maxTicks = (kind == 1) ? 512 : 64;
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < maxTicks) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                ++ticks;
            }
            if (kind == 1) {
                EXPECT_EQ(ogmrRunGetState(w.run), finished);
                EXPECT_LT(ticks, 512);
            } else {
                w.checkState(finished);
                EXPECT_LE(ticks, (kind == 0) ? 1 : 4);
            }
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->pendingTokens.empty());
            for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
            if (kind == 5) {
                EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.relay).empty());
            }
        }
    }

    // 19.10 (T3-R24-H1..H3 + Router-source twin of H1 + both insertion orders of H3):
    //  0)   T3-R24-H1: indirect exact-fire reconstruction A -> B -> A with surplus B=1u vs deficit C;
    //  1)   Router-source twin of H1: A -> P -> B -> A with surplus B=1u vs deficit C;
    //  2)   T3-R24-H2: divisible router P -> L (1-a) + W (3a/4, B=T) + R (a/4, inf) selects strict deficit R;
    //  3-4) T3-R24-H3: router P -> looping WorldOut Y vs WorldOut X -> strict deficit R in both edge orders.
    for (int kind = 0; kind < 5; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            if (kind == 3 || kind == 4) w.relay = w.addConcept("aux");
            const double T = std::numeric_limits<double>::denorm_min();
            constexpr double a = 0x1p-14;
            constexpr double halfA = 0x1p-15;
            const auto in = w.node();
            if (kind == 0 || kind == 1) {
                const auto A = w.node(0, T), B = w.node(0, T), C = w.node(0, T);
                w.edge(in, A, 0.5);
                w.edge(in, B, halfA);
                w.edge(in, C, 0.5 - halfA);
                if (kind == 0) {
                    w.edge(A, B, 1.0 - halfA);
                    w.edge(A, C, halfA);
                } else {
                    const auto P = w.node();
                    w.edge(A, P, 1.0);
                    w.edge(P, B, 1.0 - halfA);
                    w.edge(P, C, halfA);
                }
                w.edge(B, A, 1.0);
                w.edge(C, A, 0.5);
                w.amount = 2.0 * T;
            } else if (kind == 2) {
                const auto P = w.node(), L = w.node(0, T), W = w.sink(), R = w.node();
                w.edge(in, L, 1.0);
                w.edge(L, P, 1.0);
                w.edge(P, L, 1.0 - a);
                w.edge(P, W, 0.75 * a, T);
                w.edge(P, R, 0.25 * a);
                w.edge(W, L, 1.0, T, OGMR_EXIT_KIND_FLOW);
                w.edge(R, P, 0.5);
                w.consumeZero = true;
                w.amount = T;
            } else {
                const auto P = w.node(), Y = w.sink(), X = w.node(0, 0, 0, w.relay), R = w.node();
                w.edge(in, P, a);
                if (kind == 3) {
                    w.edge(P, Y, 0.5);
                    w.edge(P, X, 0.5);
                } else {
                    w.edge(P, X, 0.5);
                    w.edge(P, Y, 0.5);
                }
                w.edge(Y, P, 1.0, T, OGMR_EXIT_KIND_REST);
                w.edge(X, R, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(X, R, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(R, P, 0.5);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
                w.amount = T;
            }
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 64) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                ++ticks;
            }
            w.checkState(finished);
            EXPECT_LE(ticks, (kind <= 2) ? 1 : 4);
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->pendingTokens.empty());
            for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
            if (kind == 2) {
                EXPECT_TRUE(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.out).empty());
            }
            if (kind == 3 || kind == 4) {
                EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.relay).empty());
            }
        }
    }

    // 19.11 (T3-R25-H1, T3-R25-H2, T3-R25-M1):
    //  0)   T3-R25-H1: multi-firing intermediate LIF D (threshold T/2) reconstructing A=T via B -> D -> A;
    //  1-2) T3-R25-H2: WorldOut X -> dissipative armed in-SCC LIF L (outSum=0.5) vs looping Y in both edge orders;
    //  3)   T3-R25-M1: infinite-bandwidth WorldOut with carried zero-time arrival (1.0) + new stream (0.125)
    //       must offer exact callback budget 1.125 and drain queue to 0.0 on full consumption.
    for (int kind = 0; kind < 3; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            if (kind >= 1) w.relay = w.addConcept("aux");
            const auto in = w.node();
            if (kind == 0) {
                const double T = 0x1p-1073;
                w.amount = 2.0 * T;
                const auto A = w.node(0, T), B = w.node(0, T), C = w.node(0, T), D = w.node(0, 0.5 * T);
                w.edge(in, A, 0.5);
                w.edge(in, B, 0x1p-17);
                w.edge(in, C, 0.5 - 0x1p-16);
                w.edge(A, B, 1.0 - 0x1p-16);
                w.edge(A, C, 0x1p-16);
                w.edge(B, D, 1.0);
                w.edge(D, A, 1.0);
                w.edge(C, A, 0.5);
            } else {
                const double T = std::numeric_limits<double>::denorm_min();
                constexpr double a = 0x1p-14;
                w.amount = T;
                const auto P = w.node(), Y = w.sink(), X = w.node(0, 0, 0, w.relay), L = w.node(0, T);
                w.edge(in, P, a);
                w.edge(in, L, 1.0 - a);
                if (kind == 1) {
                    w.edge(P, Y, 0.5);
                    w.edge(P, X, 0.5);
                } else {
                    w.edge(P, X, 0.5);
                    w.edge(P, Y, 0.5);
                }
                w.edge(Y, P, 1.0, T, OGMR_EXIT_KIND_REST);
                w.edge(X, L, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(X, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(L, P, 0.5);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            }
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 64) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                ++ticks;
            }
            w.checkState(finished);
            // kind 1/2: once X fires L (tick 2 / tick 1), L emits 0.5*T = 2^13 u to P,
            // which halves across (Y, X) over 12 ticks (4096u..2u) before the final 1u
            // drains to X->L on tick 15 / tick 14.
            EXPECT_EQ(ticks, (kind == 0) ? 1 : ((kind == 1) ? 15 : 14));
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->pendingTokens.empty());
            for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
            if (kind >= 1) {
                EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.relay).empty());
            }
        }
    }

    // 19.11d (T3-R25-M1): infinite-bandwidth WorldOut carrying zero-time arrival (1.0)
    // alongside new stream arrival (0.125) must offer exact budget 1.125 and drain q to 0.
    {
        ConformanceGraph w(1, 6, 1e-9);
        const auto in = w.node(), W = w.sink(), D = w.node(0, 0.25);
        w.edge(in, W, 0.5);
        w.edge(in, D, 0.5);
        w.keepInputs = true;
        w.amount = 2.0;
        double observedBudget = -1.0;
        double observedDt = -1.0;
        ASSERT_NO_FATAL_FAILURE(w.start(fixed));
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        EXPECT_TRUE(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.out).empty());
        ASSERT_EQ(w.run->pendingTokens.size(), 1u);
        EXPECT_EQ(w.run->pendingTokens[0].remDt, 0.0);
        EXPECT_EQ(w.run->pendingTokens[0].amount.cmp(1.0), 0);

        w.amount = 0.25;
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        const auto outEvs = w.events(OGMR_CHANNEL_DIRECTION_OUT, w.out);
        for (const auto& ev : outEvs) {
            if (ev.event == 'S') {
                observedDt = ev.dt;
                observedBudget = ev.budget;
            }
        }
        EXPECT_EQ(observedDt, 1.0);
        EXPECT_EQ(observedBudget, 1.125);
        ASSERT_EQ(w.run->outChannels.size(), 1u);
        EXPECT_TRUE(w.run->outChannels[0].q.isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }

    // 19.12 (T3-R26-H1, T3-R26-H2, T3-R26-H3):
    //  0)   T3-R26-H1: already-ready sibling LIF D combining with exact-firing B to reconstruct A=T;
    //  1-2) T3-R26-H2: WorldOut X -> armed LIF chain L(outSum=1) -> M(outSum=0.5) vs looping Y;
    //  3-4) T3-R26-H3: WorldOut source P (FLOW exits) -> Y vs X -> dissipative armed LIF L(outSum=0.5).
    for (int kind = 0; kind < 5; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            OgmrConceptId hubConcept = 0;
            if (kind >= 1) w.relay = w.addConcept("aux");
            if (kind >= 3) hubConcept = w.addConcept("hub");
            const auto in = w.node();
            if (kind == 0) {
                const double T = 0x1p-1073;
                w.amount = 2.0 * T;
                const auto A = w.node(0, T), B = w.node(0, 0.5 * T), C = w.node(0, T), D = w.node(0, 0.5 * T);
                w.edge(in, A, 0.5);
                w.edge(in, B, 0x1p-17);
                w.edge(in, C, 0.5 - 0x1p-16);
                w.edge(A, B, 0.5 - 0x1p-16);
                w.edge(A, C, 0x1p-16);
                w.edge(A, D, 0.5);
                w.edge(B, A, 1.0);
                w.edge(D, A, 1.0);
                w.edge(C, A, 0.5);
            } else if (kind == 1 || kind == 2) {
                const double T = std::numeric_limits<double>::denorm_min();
                w.amount = 2.0 * T;
                const auto P = w.node(), Y = w.sink(), X = w.node(0, 0, 0, w.relay);
                const auto L = w.node(0, T), M = w.node(0, T);
                w.edge(in, P, 0x1p-15);
                w.edge(in, L, 0.5 - 0x1p-15);
                w.edge(in, M, 0.5 - 0x1p-15);
                if (kind == 1) {
                    w.edge(P, Y, 0.5);
                    w.edge(P, X, 0.5);
                } else {
                    w.edge(P, X, 0.5);
                    w.edge(P, Y, 0.5);
                }
                w.edge(Y, P, 1.0, T, OGMR_EXIT_KIND_REST);
                w.edge(X, L, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(X, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(L, M, 1.0);
                w.edge(M, P, 0.5);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else {
                const double T = std::numeric_limits<double>::denorm_min();
                constexpr double a = 0x1p-14;
                w.amount = T;
                const auto P = w.node(0, 0, 0, hubConcept), Y = w.sink();
                const auto X = w.node(0, 0, 0, w.relay), L = w.node(0, T);
                w.edge(in, P, a);
                w.edge(in, L, 1.0 - a);
                if (kind == 3) {
                    w.edge(P, Y, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                    w.edge(P, X, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                } else {
                    w.edge(P, X, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                    w.edge(P, Y, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                }
                w.edge(Y, P, 1.0, T, OGMR_EXIT_KIND_REST);
                w.edge(X, L, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(X, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.edge(L, P, 0.5);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            }
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 64) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                ++ticks;
            }
            w.checkState(finished);
            const int expectTicks = (kind == 0) ? 1 : (kind == 1 ? 15 : (kind == 2 ? 14 : (kind == 3 ? 16 : 13)));
            EXPECT_EQ(ticks, expectTicks);
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->pendingTokens.empty());
            for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
            if (kind >= 1) {
                EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.relay).empty());
            }
        }
    }

    // 19.13 (T3-R27-H1, T3-R27-H2 + positive control):
    //  0-1) T3-R27-H1: WorldOut X with full FLOW/REST but zero-time REST self-revisit drop vs Y (both orders);
    //  2)   T3-R27-H2: WorldOut P -> R(0.75, false-fire external LIF L) vs D(0.25, sum=0.5) must pick D, not R;
    //  3)   Positive control: WorldOut P -> Y(0.5, looping) vs R(0.5, true-fire external LIF L) must reach R and fire L.
    for (int kind = 0; kind < 4; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            OgmrConceptId hubConcept = 0;
            if (kind <= 1) w.relay = w.addConcept("aux");
            if (kind == 3) hubConcept = w.addConcept("hub");
            const double T = std::numeric_limits<double>::denorm_min();
            constexpr double a = 0x1p-14;
            const auto in = w.node();
            OgmrNodeId lifL = 0;
            if (kind <= 1) {
                w.amount = T;
                const auto P = w.node(), Y = w.sink(), X = w.node(0, 0, 0, w.relay);
                w.edge(in, P, a);
                if (kind == 0) {
                    w.edge(P, Y, 0.5);
                    w.edge(P, X, 0.5);
                } else {
                    w.edge(P, X, 0.5);
                    w.edge(P, Y, 0.5);
                }
                w.edge(Y, P, 1.0, T, OGMR_EXIT_KIND_FLOW);
                w.edge(X, P, 1.0, T, OGMR_EXIT_KIND_FLOW);
                w.edge(X, X, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    world.record('O', *info, 0.0, info->topologyBandwidth);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay) {
                        EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                    }
                    return kInf;
                };
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else if (kind == 2) {
                w.amount = T;
                const auto P = w.sink(), R = w.node(), D = w.node();
                lifL = w.node(0, T);
                w.edge(in, P, a);
                w.edge(in, lifL, 1.0 - a);
                w.edge(P, R, 0.75, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(P, D, 0.25, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(R, lifL, 0.5, kInf);
                w.edge(R, P, 0.5, T);
                w.edge(D, P, 0.5, kInf);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            } else {
                const double T2 = 4.0 * T;
                w.amount = 2.0 * T2;
                const auto P = w.node(0, 0, 0, hubConcept), Y = w.sink(), R = w.node();
                lifL = w.node(0, T2);
                // in delivers u to P and T2 - u/4 to L (R's exact 0.5*u share genuinely fires L).
                w.edge(in, P, 0x1p-17);
                w.edge(in, lifL, 0.5 - 0x1p-19);
                w.edge(P, Y, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(P, R, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(Y, P, 1.0, T2, OGMR_EXIT_KIND_REST);
                w.edge(R, lifL, 0.5, kInf);
                w.edge(R, P, 0.5, T2);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            }
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 64) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                ++ticks;
            }
            w.checkState(finished);
            if (kind <= 2) EXPECT_EQ(ticks, 1);
            else EXPECT_LE(ticks, 4);
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->pendingTokens.empty());
            for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
            if (kind == 0) EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.out).empty());
            if (kind <= 1) EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.relay).empty());
            if (kind == 2) EXPECT_FALSE(w.fired(lifL));
            if (kind == 3) EXPECT_TRUE(w.fired(lifL));
        }
    }

    // 19.14 (T3-R28-H1, T3-R28-H2):
    //  0)   T3-R28-H1: WorldOut X parallel finite (0.75) + infinite (0.25) REST self-edges must pick inf revisit drop;
    //  1)   T3-R28-H1 multi-hop twin: X -> X (0.75, T, REST) vs X -> R (0.25, inf, REST) -> X (1.0, inf);
    //  2)   T3-R28-H2: WorldOut P -> R (0.75) -> S (external Router) -> L (armed LIF) vs D (0.25, sum=0.5).
    for (int kind = 0; kind < 3; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            const double T = std::numeric_limits<double>::denorm_min();
            constexpr double a = 0x1p-14;
            const auto in = w.node();
            OgmrNodeId lifL = 0;
            w.amount = T;
            if (kind <= 1) {
                const auto X = w.sink();
                w.edge(in, X, a);
                w.edge(X, X, 0.75, T, OGMR_EXIT_KIND_REST);
                if (kind == 0) {
                    w.edge(X, X, 0.25, kInf, OGMR_EXIT_KIND_REST);
                } else {
                    const auto R = w.node();
                    w.edge(X, R, 0.25, kInf, OGMR_EXIT_KIND_REST);
                    w.edge(R, X, 1.0, kInf);
                }
                w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    world.record('O', *info, 0.0, info->topologyBandwidth);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                        EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                    }
                    return kInf;
                };
            } else {
                const auto P = w.sink(), R = w.node(), S = w.node(), D = w.node();
                lifL = w.node(0, T);
                w.edge(in, P, a);
                w.edge(in, lifL, 1.0 - a);
                w.edge(P, R, 0.75, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(P, D, 0.25, kInf, OGMR_EXIT_KIND_FLOW);
                w.edge(R, S, 0.5, kInf);
                w.edge(S, lifL, 1.0, kInf);
                w.edge(R, P, 0.5, T);
                w.edge(D, P, 0.5, kInf);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                    return world.originalStep(ud, info, sc);
                };
            }
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 64) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                ++ticks;
            }
            w.checkState(finished);
            EXPECT_EQ(ticks, 1);
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->pendingTokens.empty());
            for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
            if (kind <= 1) EXPECT_EQ(w.events(OGMR_CHANNEL_DIRECTION_OUT, w.out).size(), 2u);
            if (kind == 2) EXPECT_FALSE(w.fired(lifL));
        }
    }

    // 19.14d (T3-R28-M1): EXACT_SUBSTEP must deduct spent window decay (`dt2`) from
    // `nodeRemDecayDt[v]` after a carried event has already advanced the node's clock
    // past a newly supplied stream's arrival (`Step.lean:2656, 2660, 3183`).
    {
        ConformanceGraph w(1, 3, 0.0);
        const auto A = w.node(), B = w.node(), W = w.sink(), L = w.node(0, 2.0, 1.0);
        w.edge(A, W, 1.0, kInf);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(B, L, 1.0, 1.0);
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) return 2.0;
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (info->channel == world.handles.at(0)) {
                    EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return 1.0;
                }
                ++world.inSteps;
                if (world.inSteps == 1) return 0.0;
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 0.25;
            }
            return 0.0;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        ASSERT_EQ(w.run->pendingTokens.size(), 1u);
        EXPECT_EQ(w.run->pendingTokens[0].remDt, 0.5);

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        // Carried impulse advances clock by 0.5; B's 0.25s continuous window spends 0.25s;
        // final decay must spend only 0.25s (not 0.5s), leaving nodeAcc[L] = exp(-0.25).
        std::vector<std::pair<double, double>> leakSteps;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S') leakSteps.emplace_back(ev.dt, ev.budget);
        }
        ASSERT_EQ(leakSteps.size(), 1u);
        EXPECT_EQ(leakSteps[0].first, 0.25);
        expectWithinTwoUlps(leakSteps[0].second, 1.25 - std::exp(-0.25));
        expectWithinTwoUlps(w.run->nodeAcc[L - 1].toDouble(), std::exp(-0.25));
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
        w.expectLimit(1);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }
}

void runRound19_SubstepAndAlignment() {
    using ogmr::detail::ExactScalar;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto finished = OGMR_RUN_STATE_FINISHED;

    // 19.15 (T3-R29-H1):
    //  0) Parallel-edge phase-locked ring A->B->C->A with [F,I], [I,F], [F,I] REST edges (all rejected on open);
    //  1) Non-parallel equal-degree ring where only A->B1(I)->C2(I)->A(I) is zero-time (tests global-turn mixing).
    for (int kind = 0; kind < 2; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            const auto cB = w.addConcept("b");
            const auto cC = w.addConcept("c");
            OgmrConceptId cB2 = 0, cC2 = 0;
            if (kind == 1) {
                cB2 = w.addConcept("b2");
                cC2 = w.addConcept("c2");
            }
            const double T = std::numeric_limits<double>::denorm_min();
            constexpr double a = 0x1p-14;
            w.amount = T;
            const auto in = w.node();
            const auto A = w.sink();
            if (kind == 0) {
                const auto B = w.node(0, 0, 0, cB), C = w.node(0, 0, 0, cC);
                w.edge(in, A, a);
                w.edge(A, B, 0.5, T, OGMR_EXIT_KIND_REST);
                w.edge(A, B, 0.5, kInf, OGMR_EXIT_KIND_REST);
                w.edge(B, C, 0.5, kInf, OGMR_EXIT_KIND_REST);
                w.edge(B, C, 0.5, T, OGMR_EXIT_KIND_REST);
                w.edge(C, A, 0.5, T, OGMR_EXIT_KIND_REST);
                w.edge(C, A, 0.5, kInf, OGMR_EXIT_KIND_REST);
            } else {
                const auto B1 = w.node(0, 0, 0, cB), B2 = w.node(0, 0, 0, cB2);
                const auto C1 = w.node(0, 0, 0, cC), C2 = w.node(0, 0, 0, cC2);
                w.edge(in, A, a);
                w.edge(A, B2, 0.5, T, OGMR_EXIT_KIND_REST);
                w.edge(A, B1, 0.5, kInf, OGMR_EXIT_KIND_REST);
                w.edge(B1, C2, 0.5, kInf, OGMR_EXIT_KIND_REST);
                w.edge(B1, C1, 0.5, T, OGMR_EXIT_KIND_REST);
                w.edge(B2, C1, 0.5, T, OGMR_EXIT_KIND_REST);
                w.edge(B2, C2, 0.5, kInf, OGMR_EXIT_KIND_REST);
                w.edge(C1, A, 0.5, T, OGMR_EXIT_KIND_REST);
                w.edge(C1, B2, 0.5, T, OGMR_EXIT_KIND_REST);
                w.edge(C2, B2, 0.5, T, OGMR_EXIT_KIND_REST);
                w.edge(C2, A, 0.5, kInf, OGMR_EXIT_KIND_REST);
            }
            w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                world.record('O', *info, 0.0, info->topologyBandwidth);
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) {
                    EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                }
                return kInf;
            };
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 64) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                ++ticks;
            }
            w.checkState(finished);
            if (kind == 0) EXPECT_EQ(ticks, 1);
            else EXPECT_LT(ticks, 64);
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->pendingTokens.empty());
            for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
        }
    }

    // 19.15d (T3-R29-M1): same-history unequal-span streams must align at minSpan (0.5),
    // not prematurely at a later impulse (0.75), matching Step.lean:3383, 3399, 3182.
    {
        ConformanceGraph w(1, 4, 0.0);
        const auto R = w.node(), C = w.node(0, 8.0), L = w.node(0, 39.0);
        w.edge(R, L, 0.5, 32.0);
        w.edge(R, L, 0.25, 32.0);
        w.edge(R, C, 0.125, 32.0);
        w.edge(C, L, 1.0, kInf);
        w.amount = 64.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(16.0), 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);

        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        double pulseDt = -1.0;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 39.0) pulseDt = ev.dt;
        }
        EXPECT_EQ(pulseDt, 0.34375);
        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        w.checkState(finished, 2);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(64.0, 0.0, 64.0, 0.0);
    }

    // 19.16 (T3-R30-H1 + decoy twin):
    //  0) 40-node alternating [I,F]/[F,I] rejection ring W0..W39 with intervening Routers R0..R39
    //     must complete its 40-hop zero-time revisit drop on tick 1 (O(|V|), not 2^40);
    //  1) Same 40-node ring plus a shorter 2-node finite-effB decoy W0 -> W_decoy -> W0 must
    //     mark W_decoy as zero-time-breaking and drop along the 40-node ring within <= 4 ticks.
    for (int kind = 0; kind < 2; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            constexpr int N = 40;
            std::vector<OgmrConceptId> wConcepts(N);
            wConcepts[0] = w.out;
            for (int i = 1; i < N; ++i) wConcepts[i] = w.addConcept(("w" + std::to_string(i)).c_str());
            if (kind == 1) w.relay = w.addConcept("decoy");
            const double T = std::numeric_limits<double>::denorm_min();
            constexpr double a = 0x1p-14;
            w.amount = T;
            const auto in = w.node();
            std::vector<OgmrNodeId> W(N), R(N);
            for (int i = 0; i < N; ++i) W[i] = w.node(0, 0, 0, wConcepts[i]);
            for (int i = 0; i < N; ++i) R[i] = w.node();
            OgmrNodeId decoy = 0;
            if (kind == 1) decoy = w.node(0, 0, 0, w.relay);
            w.edge(in, W[0], a);
            for (int i = 0; i < N; ++i) {
                const int nxt = (i + 1) % N;
                if (kind == 1 && i == 0) {
                    w.edge(W[0], decoy, 0.25, kInf, OGMR_EXIT_KIND_REST);
                    w.edge(W[0], R[0], 0.5, T, OGMR_EXIT_KIND_REST);
                    w.edge(W[0], W[1], 0.25, kInf, OGMR_EXIT_KIND_REST);
                    w.edge(decoy, W[0], 1.0, kInf, OGMR_EXIT_KIND_REST);
                } else if ((i & 1) == 0) {
                    w.edge(W[i], W[nxt], 0.5, kInf, OGMR_EXIT_KIND_REST);
                    w.edge(W[i], R[i], 0.5, T, OGMR_EXIT_KIND_REST);
                } else {
                    w.edge(W[i], R[i], 0.5, T, OGMR_EXIT_KIND_REST);
                    w.edge(W[i], W[nxt], 0.5, kInf, OGMR_EXIT_KIND_REST);
                }
                w.edge(R[i], W[nxt], 1.0, kInf);
            }
            w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                world.record('O', *info, 0.0, info->topologyBandwidth);
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) {
                    if (world.relay != 0 && info->conceptId == world.relay) {
                        return std::numeric_limits<double>::denorm_min();
                    }
                    EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                }
                return kInf;
            };
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) return 0.0;
                return world.originalStep(ud, info, sc);
            };
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            int ticks = 0;
            while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 16) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0));
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                ++ticks;
            }
            w.checkState(finished);
            if (kind == 0) EXPECT_EQ(ticks, 1);
            else EXPECT_LE(ticks, 4);
            for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
            EXPECT_TRUE(w.run->pendingTokens.empty());
            for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(w.amount, 0.0, w.amount, 0.0);
        }
    }

    // 19.16d (T3-R30-M1): when unequal-span same-history streams cross threshold strictly BEFORE
    // a later impulse, alignment must keep the remaining common support as one interval (Step.lean:3170, 3399),
    // yielding second pulse callback dTau == 0.4609375 (not 0.4765625) after a shorter tick.
    {
        ConformanceGraph w(1, 4, 0.0);
        const auto R = w.node(), C = w.node(0, 8.0), L = w.node(0, 11.75);
        w.edge(R, C, 0.125, 32.0);
        w.edge(R, L, 0.5, 32.0);
        w.edge(R, L, 0.25, 32.0);
        w.edge(C, L, 1.0, kInf);
        w.amount = 64.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(11.75), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        std::vector<double> pulseDts;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 11.75) pulseDts.push_back(ev.dt);
        }
        ASSERT_GE(pulseDts.size(), 2u);
        EXPECT_EQ(pulseDts[0], 0.5);
        EXPECT_EQ(pulseDts[1], 0.4609375);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 8) {
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(64.0, 0.0, 64.0, 0.0);
    }

    // 19.17 (T3-R31-H1): rejecting decoy D has an unavailable FLOW shortcut to W0 and a
    // REST -> R(finite) -> W0 return; W0/W1 must invalidate D's FLOW shortcut on rejection
    // and complete the W0 -> W1 -> W2 -> W3 -> W0 zero-time rejection drop without starvation.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto cW1 = w.addConcept("w1");
        const auto cW2 = w.addConcept("w2");
        const auto cW3 = w.addConcept("w3");
        const auto cD  = w.addConcept("decoy");
        const double T = std::numeric_limits<double>::denorm_min();
        constexpr double a = 0x1p-14;
        w.amount = T;
        const auto in = w.node();
        const auto W0 = w.sink();
        const auto W1 = w.node(0, 0, 0, cW1), W2 = w.node(0, 0, 0, cW2), W3 = w.node(0, 0, 0, cW3);
        const auto D  = w.node(0, 0, 0, cD),  R  = w.node();
        w.edge(in, W0, a);
        w.edge(W0, D,  0.5, kInf, OGMR_EXIT_KIND_REST);
        w.edge(W0, W1, 0.5, kInf, OGMR_EXIT_KIND_REST);
        w.edge(W1, D,  0.5, kInf, OGMR_EXIT_KIND_REST);
        w.edge(W1, W2, 0.5, kInf, OGMR_EXIT_KIND_REST);
        w.edge(W2, W3, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(W3, W0, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(D,  W0, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(D,  R,  1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(R,  W0, 1.0, T);
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        int ticks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 16) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            ++ticks;
        }
        w.checkState(finished);
        EXPECT_LE(ticks, 4);
        EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, cW2).empty());
        EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, cW3).empty());
        for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
        EXPECT_TRUE(w.run->pendingTokens.empty());
        for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(w.amount, 0.0, w.amount, 0.0);
    }

    // 19.17d (T3-R31-M1): mixed-history unequal-span streams (fresh 32/1 + rejected 16/0.5)
    // must align directly at their combined crossing (0.1875, Step.lean:3378, 3402) without an
    // extraneous minSpan boundary at 0.5, yielding second pulse dTau == 5/14 (not 0.375).
    {
        ConformanceGraph w(1, 3, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 12.0);
        w.edge(R, L, 0.5, 32.0);
        w.edge(R, W, 0.25, 32.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 64.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(12.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        std::vector<double> pulseDts;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 12.0) pulseDts.push_back(ev.dt);
        }
        ASSERT_GE(pulseDts.size(), 2u);
        EXPECT_EQ(pulseDts[0], 0.5);
        expectWithinTwoUlps(pulseDts[1], 5.0 / 14.0);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 8) {
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(64.0, 0.0, 64.0, 0.0);
    }

    // 19.18 (T3-R32-H1): accepting FLOW decoy D (FLOW->R(finite)->W0, unused REST->W0)
    // preceded by unit-weight W0->W1 must mark D's REST unavailable and advance the
    // zero-revisit epoch across fresh finite-pipe returns so W1->W2->W3->W0 is never starved.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto cW0 = w.addConcept("w0");
        const auto cW1 = w.addConcept("w1");
        const auto cW2 = w.addConcept("w2");
        const auto cW3 = w.addConcept("w3");
        const double T = std::numeric_limits<double>::denorm_min();
        constexpr double a = 0x1p-14;
        w.amount = T;
        w.consumeZero = true;
        const auto in = w.node();
        const auto W0 = w.node(0, 0, 0, cW0), W1 = w.node(0, 0, 0, cW1);
        const auto W2 = w.node(0, 0, 0, cW2), W3 = w.node(0, 0, 0, cW3);
        const auto D  = w.sink(), R = w.node();
        w.edge(in, W0, a);
        w.edge(W0, W1, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(W1, D,  0.5, kInf, OGMR_EXIT_KIND_REST);
        w.edge(W1, W2, 0.5, kInf, OGMR_EXIT_KIND_REST);
        w.edge(W2, W3, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(W3, W0, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(D,  W0, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(D,  R,  1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(R,  W0, 1.0, T);
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0 &&
                info->conceptId != world.out) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        int ticks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && ticks < 16) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            ++ticks;
        }
        w.checkState(finished);
        EXPECT_LE(ticks, 4);
        EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, cW2).empty());
        EXPECT_FALSE(w.events(OGMR_CHANNEL_DIRECTION_OUT, cW3).empty());
        for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
        EXPECT_TRUE(w.run->pendingTokens.empty());
        for (const auto& c : w.run->outChannels) EXPECT_TRUE(c.closed);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(w.amount, 0.0, w.amount, 0.0);
    }

    // 19.18d (T3-R32-M1): deferred LIF inputs must be aligned during promotion before
    // returning deferred (`Step.lean:3464 -> 3480`), so 3 parallel finite pipes (8/1, 4/0.5,
    // 2/0.25) preserve the 0.5 boundary and yield second-pulse dTau == 7/16 = 0.4375 (not 19/44).
    {
        ConformanceGraph w(1, 3, 0.0);
        const auto R = w.node(), L = w.node(0, 3.0);
        w.edge(R, L, 0.5, 8.0);
        w.edge(R, L, 0.25, 8.0);
        w.edge(R, L, 0.125, 8.0);
        w.amount = 16.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        ASSERT_NO_FATAL_FAILURE(w.step(0.5));

        std::vector<double> pulseDts;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 3.0) pulseDts.push_back(ev.dt);
        }
        ASSERT_GE(pulseDts.size(), 2u);
        EXPECT_DOUBLE_EQ(pulseDts[0], 0.875);
        EXPECT_DOUBLE_EQ(pulseDts[1], 7.0 / 16.0);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 8) {
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(16.0, 0.0, 16.0, 0.0);
    }

    // 19.18e (T3-R32-M2): non-dyadic zero-leak mixed crossing (10/1 + 5/0.5, threshold 3,
    // exact crossing 3/20) must not round up into a spurious 2^-55 suffix activation that
    // postpones the second pulse; Tick 2 must emit pulses at dTau == 0.5 and 7/18.
    {
        ConformanceGraph w(1, 3, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 3.0);
        w.edge(R, L, 0.5, 10.0);
        w.edge(R, W, 0.25, 10.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 20.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(3.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        std::vector<double> pulseDts;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 3.0) pulseDts.push_back(ev.dt);
        }
        ASSERT_GE(pulseDts.size(), 2u);
        EXPECT_EQ(pulseDts[0], 0.5);
        expectWithinTwoUlps(pulseDts[1], 7.0 / 18.0);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 8) {
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(20.0, 0.0, 20.0, 0.0);
    }

    // 19.19a (T3-R33-M1): deferred equal-span mixed-history streams (4/1 fresh + 4/1 rejected)
    // must align at their combined 0.5 crossing before the finite 8/1 pipe arrives (`Step.lean:3383, 3464`),
    // yielding Tick-2 second pulse dTau == 5/14 (not 1/3).
    {
        ConformanceGraph w(1, 3, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 4.0);
        w.edge(R, L, 0.25, kInf);
        w.edge(R, W, 0.25, kInf);
        w.edge(R, L, 0.5, 8.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.inB = 16.0;
        w.amount = 16.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return world.inB;
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(4.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        std::vector<double> pulseDts;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 4.0) pulseDts.push_back(ev.dt);
        }
        ASSERT_GE(pulseDts.size(), 2u);
        EXPECT_EQ(pulseDts[0], 0.5);
        expectWithinTwoUlps(pulseDts[1], 5.0 / 14.0);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 8) {
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(16.0, 0.0, 16.0, 0.0);
    }

    // 19.19b (T3-R33-M2): simultaneous discrete impulse (8) during deferred mixed-history
    // promotion yields a zero-width mixed event (`Step.lean:3248, 3403`), leaving 32/1 intact
    // rather than prematurely cutting at minSpan=0.5; Tick-2 second pulse dTau == 1/3 (not 19/55).
    {
        ConformanceGraph w(1, 4, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 17.0);
        w.edge(R, W, 0.25, 32.0);
        w.edge(R, L, 0.5, 32.0);
        w.edge(R, L, 0.125, 8.0);
        w.edge(R, L, 0.125, kInf);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 64.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(17.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        std::vector<double> pulseDts;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 17.0) pulseDts.push_back(ev.dt);
        }
        ASSERT_GE(pulseDts.size(), 2u);
        EXPECT_EQ(pulseDts[0], 0.5);
        expectWithinTwoUlps(pulseDts[1], 1.0 / 3.0);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 8) {
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(64.0, 0.0, 64.0, 0.0);
    }

    // 19.19c (T3-R33-M3): positive-leak mixed alignment must preserve the solver's accepted
    // upper endpoint `ev->tau` directly instead of reconstructing `remDt - ev->rem`, so
    // the crossing stays >= threshold (ready for Tick-2 carried pulse, not decayed below 3).
    {
        ConformanceGraph w(1, 3, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 3.0, 1.0);
        w.edge(R, L, 0.5, 10.0);
        w.edge(R, W, 0.25, 10.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 20.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_GE(w.run->nodeAcc[L - 1].cmp(3.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        std::vector<double> pulseDts;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 3.0) pulseDts.push_back(ev.dt);
        }
        ASSERT_GE(pulseDts.size(), 1u);
        EXPECT_EQ(pulseDts[0], 0.5);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 64) {
            ASSERT_NO_FATAL_FAILURE(w.step(10.0));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }

    // 19.19d (T3-R33-M4): mathematically simultaneous zero-leak crossings (`1/3 == 1/3` across
    // different spans `D: 3/1, theta=2` vs `U: 9/0.75, theta=8`) must compare exact rational
    // remaining times so upstream `U` wins the tie-break (`Step.lean:3279, 3287`), emitting
    // the first unhandled pulse with budget 4 (not 2).
    {
        ConformanceGraph w(1, 3, 0.0);
        const auto R = w.node(), D = w.node(0, 2.0), U = w.node(0, 8.0);
        w.edge(R, D, 0.25, 3.0);
        w.edge(R, U, 0.75, 12.0);
        w.edge(U, D, 0.5, kInf);
        w.amount = 12.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        std::vector<std::pair<double, double>> pulses;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S') pulses.emplace_back(ev.dt, ev.budget);
        }
        ASSERT_EQ(pulses.size(), 1u);
        EXPECT_DOUBLE_EQ(pulses[0].second, 4.0);
        expectWithinTwoUlps(pulses[0].first, 1.0 / 3.0);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 8) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(12.0, 0.0, 12.0, 0.0);
    }

    // 19.20a (T3-R34-M3): positive-width mixed crossing (2^-55) whose `1 - 2^-55` rounds
    // to 1.0 in binary64 must NOT be treated as a zero-width event; both fresh (2^-53) and
    // rejected (2^-53) histories must align and merge separately (2 merges, cleanAcc == 1 + 2^-53).
    {
        ConformanceGraph w(1, 4, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 1.0 + 0x1p-52);
        w.edge(R, L, 0.5, 4.0);
        w.edge(R, W, 0.25, 4.0);
        w.edge(R, L, 0.125, kInf);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 8.0;
        w.observe(false);
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.merges.size(), 2u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(1.0 + 0x1p-52), 0);
        ConformanceGraph::ExactScalar expectedClean(1.0);
        expectedClean.add(ConformanceGraph::ExactScalar(0x1p-53));
        EXPECT_EQ(w.run->nodeCleanAcc[L - 1].cmp(expectedClean), 0);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 16) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(8.0, 0.0, 8.0, 0.0);
    }

    // 19.20b (T3-R34-M4): exact decay quantum cutoff comparison (not 53-bit ScaledPos) must
    // flush `1 - O(2^-56) < 0.5 * 2 = 1` immediately (EXACT_SUBSTEP on Tick 1, FIXED on Tick 2).
    for (auto mode : {exact, fixed}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 0.5);
        w.node(0, 2.0, 0x1p-56);
        w.amount = 1.0;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        if (mode == exact) {
            EXPECT_EQ(ogmrRunGetState(w.run), finished);
        } else {
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            EXPECT_EQ(ogmrRunGetState(w.run), finished);
        }
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }

    // 19.20c (T3-R34-M5): exact zero-hop dust cutoff comparison (not 53-bit ScaledPos) must
    // drop `(1 - 2^-54) / 32 < 1/32` at Router hop 6 (7 drops total, not 8) and
    // `(1 - 2^-54) / 64 < 1/64` at WorldOut hop 6 (4 OUT(concept) opens, not 5).
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        constexpr double x = 0x1p-27;
        // Router dust drop
        {
            ConformanceGraph w(1, 128, 1.0 / 32.0);
            const auto I = w.node(), A = w.node(), R = w.node();
            w.edge(I, A, 1.0 - x, kInf);
            w.edge(A, R, (1.0 + x) * 0.5, kInf);
            w.edge(R, R, 0.5, kInf);
            w.amount = 1.0;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            EXPECT_EQ(w.run->graph->nCV, 6u);
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            EXPECT_EQ(ogmrRunGetState(w.run), finished);
            size_t unhSteps = 0;
            for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
                if (ev.event == 'S') ++unhSteps;
            }
            EXPECT_EQ(unhSteps, 7u);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.single(1.0, 0.0, 1.0, 0.0);
        }
        // WorldOut dust drop
        {
            ConformanceGraph w(1, 128, 1.0 / 64.0);
            const auto I = w.node(), R = w.node(), W = w.sink();
            w.edge(I, R, 1.0 - x, kInf);
            w.edge(R, R, 0.5, kInf);
            w.edge(R, W, (1.0 + x) * 0.25, kInf);
            w.amount = 1.0;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            EXPECT_EQ(w.run->graph->nCV, 6u);
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            EXPECT_EQ(ogmrRunGetState(w.run), finished);
            EXPECT_EQ(w.outOpens, 4);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        }
    }

    // 19.21a (T3-R35-M1): deferred mixed-history head at remDt=0.75 with an earlier passive
    // boundary at 0.75 has zero alignment width (`clampNonneg(0.75 - 0.75) == 0`, Step.lean:3403)
    // and must NOT prematurely split at minSpan=0.5; Tick-2 first pulse dTau == 97/256 (not 3/8).
    {
        ConformanceGraph w(1, 5, 0.0);
        const auto R = w.node(), C = w.node(0, 8.0), W = w.sink(), L = w.node(0, 15.75);
        w.edge(R, L, 0.5, 32.0);
        w.edge(R, C, 0.125, 32.0);
        w.edge(C, L, 0.375, 4.0);
        w.edge(C, W, 0.25, 4.0);
        w.edge(C, L, 0.375, 4.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 64.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            }
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(8.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        std::vector<double> pulseDts;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 15.75) pulseDts.push_back(ev.dt);
        }
        ASSERT_GE(pulseDts.size(), 1u);
        EXPECT_DOUBLE_EQ(pulseDts[0], 97.0 / 256.0);

        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 16) {
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(64.0, 0.0, 64.0, 0.0);
    }

    // 19.21b (T3-R35-M2): same-history intermediate second cuts must emit post-maxEndRem tails
    // after all `[tailRem..maxEndRem]` siblings so carried merge order matches Lean's
    // `[(A,8),(B,16),(A,16)]` -> default max-weight locus == "B" (not "A") on the 40-unit flush.
    {
        ConformanceGraph w(1, 5, 0.0);
        const auto A = w.node(), B = w.node(), C = w.node(0, 32.0), L = w.node(0, 56.0);
        w.edge(A, L, 0.25, 32.0);
        w.edge(B, C, 0.5, 128.0);
        w.edge(B, L, 0.5, 64.0);
        w.edge(C, L, 1.0, kInf);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++world.inSteps;
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                if (world.inSteps == 1) {
                    EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("A")), OGMR_STATUS_OK);
                    return 128.0;
                }
                EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("B")), OGMR_STATUS_OK);
                return 64.0;
            }
            return 0.0;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_EQ(w.run->graph->inEntries.size(), 2u);
        EXPECT_EQ(w.run->graph->inEntries[0].targetNode, A - 1);
        EXPECT_EQ(w.run->graph->inEntries[1].targetNode, B - 1);

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(24.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(0.25));
        int extraTicks = 0;
        while (ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE && extraTicks < 8) {
            ASSERT_NO_FATAL_FAILURE(w.step(0.25));
            ++extraTicks;
        }
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        std::string flushLocus;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 40.0) flushLocus = ev.locus;
        }
        EXPECT_EQ(flushLocus, "B");
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(192.0, 0.0, 192.0, 0.0);
    }

    // 19.22 (T3-R36-M1): interleaved arrivals (`[A(32,1,1), C(24,7/8,3/8), B(32,1,1/2)]`)
    // during same-history second-cut alignment must keep combined `[tailRem..maxEndRem]`
    // suffixes ahead of `[A_end, C]` (`[(A,12),(B,24),(A,16),(C,24)]`), selecting default
    // max-weight locus "B" (not "C") on the final 88-unit dead-state flush.
    {
        ConformanceGraph w(1, 8, 0.0);
        const auto A = w.node(), B = w.node(), C = w.node();
        const auto D = w.node(), E = w.node(), X = w.node(0, 24.0), L = w.node(0, 128.0);
        w.edge(A, D, 1.0, kInf);
        w.edge(D, E, 1.0, kInf);
        w.edge(E, L, 1.0, 32.0);
        w.edge(B, L, 1.0, 64.0);
        w.edge(C, X, 1.0, 192.0);
        w.edge(X, L, 1.0, 64.0);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                for (const auto& ch : world.run->inChannels) {
                    if (ch.handle == info->channel) {
                        if (ch.targetNode == 0u) {
                            EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("A")), OGMR_STATUS_OK);
                            return 32.0;
                        }
                        if (ch.targetNode == 1u) {
                            EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("B")), OGMR_STATUS_OK);
                            return 32.0;
                        }
                        EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("C")), OGMR_STATUS_OK);
                        return 24.0;
                    }
                }
            }
            return 0.0;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_EQ(w.run->graph->inEntries.size(), 3u);

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(12.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(0.25));
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        std::string flushLocus;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 88.0) flushLocus = ev.locus;
        }
        EXPECT_EQ(flushLocus, "B");
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(88.0, 0.0, 88.0, 0.0);
    }

    // 19.23 (T3-R37-M1): same-history intermediate cuts must materialize their common-window
    // suffix as ONE coalesced token carrying grouped `lociWeights` (`[A12, B24]`), so a
    // subsequent deferred alignment splits it into `[A6, B12], [A6, B12]` and Tick-3's
    // `mergeLoci` payload is `[B12, A4, A6, B12, A6, B12, A16, C12]` (not `...A6, A6, B12, B12...`).
    {
        ConformanceGraph w(1, 8, 0.0);
        const auto A = w.node(), B = w.node(), C = w.node();
        const auto D = w.node(), E = w.node(), X = w.node(0, 12.0), L = w.node(0, 128.0);
        const auto Z = w.node(0, 1.0);
        (void)Z;
        w.edge(A, D, 1.0, kInf);
        w.edge(D, E, 1.0, kInf);
        w.edge(E, L, 1.0, 32.0);
        w.edge(B, L, 1.0, 64.0);
        w.edge(C, X, 1.0, 96.0);
        w.edge(X, L, 1.0, 64.0);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                for (const auto& ch : world.run->inChannels) {
                    if (ch.handle == info->channel) {
                        if (ch.targetNode == 0u) {
                            EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                            EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("A")), OGMR_STATUS_OK);
                            return 36.0;
                        }
                        if (ch.targetNode == 1u) {
                            EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                            EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("B")), OGMR_STATUS_OK);
                            return 32.0;
                        }
                        if (ch.targetNode == 2u) {
                            EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                            EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("C")), OGMR_STATUS_OK);
                            return 12.0;
                        }
                        // Independent LIF Z: 0 (open) on Tick 1, discrete 7 (close) on Tick 2.
                        ++world.inSteps;
                        if (world.inSteps == 1) return 0.0;
                        EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                        return 7.0;
                    }
                }
            }
            return 0.0;
        };
        w.adapter.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries,
                                 OgmrLocusSink) -> OgmrBool {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.merges.emplace_back(world.trace.size(), count);
            for (uint32_t i = 0; i < count; ++i)
                world.merged.emplace_back(strFromView(entries[i].locus), entries[i].weight);
            return OGMR_FALSE;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_EQ(w.run->graph->inEntries.size(), 4u);

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.run->nodeAcc[L - 1].cmp(12.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);

        const size_t beforeTick3 = w.merged.size();
        ASSERT_NO_FATAL_FAILURE(w.step(0.125));
        EXPECT_EQ(ogmrRunGetState(w.run), finished);

        const std::vector<std::pair<std::string, double>> gotTick3(
            w.merged.begin() + static_cast<ptrdiff_t>(beforeTick3), w.merged.end());
        const std::vector<std::pair<std::string, double>> expectedTick3{
            {"B", 12.0}, {"A", 4.0}, {"A", 6.0}, {"B", 12.0},
            {"A", 6.0},  {"B", 12.0}, {"A", 16.0}, {"C", 12.0}
        };
        EXPECT_EQ(gotTick3, expectedTick3);

        std::string flushLocus;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, 0)) {
            if (ev.event == 'S' && ev.budget == 80.0) flushLocus = ev.locus;
        }
        EXPECT_EQ(flushLocus, "A");
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(87.0, 0.0, 87.0, 0.0);
    }
}

void runRound19_MatchNormalization() {
    using ogmr::detail::ExactScalar;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto finished = OGMR_RUN_STATE_FINISHED;

    auto expectMatchClampDiag = [](const ConformanceGraph& w, double reported) {
        ASSERT_EQ(w.diags.size(), 1u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_EQ(w.diags[0].reported, reported);
        EXPECT_EQ(w.diags[0].clamped, 1.0);
    };

    // 19.24a (T3-R38-M1): over-unity MATCH normalization (pool 25, gains 7 and 18) must
    // compute exact dyadic shares 7 and 18 (not 7 + 2^-50 / 18 - 2^-50) inside noexcept commit(),
    // so downstream effB=7 channel for "m1" depletes to 0 and closes on Tick 1.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink(), D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, D, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
        w.amount = 25.0;
        w.otherConceptB = 7.0;
        w.matchPlan = {{"m1", 7.0}, {"m2", 18.0}};
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        // "m1" channel must receive exact 7, consume 7, and close depleted on Tick 1.
        size_t m1Closes = 0, m2OpenCount = 0;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, cDown)) {
            if (ev.event == 'C' && ev.locus == "m1") {
                EXPECT_EQ(ev.reason, OGMR_CLOSE_REASON_DEPLETED);
                ++m1Closes;
            }
        }
        EXPECT_EQ(m1Closes, 1u);
        for (const auto& ch : w.run->outChannels) {
            if (!ch.closed && ch.conceptId == cDown) {
                ++m2OpenCount;
                EXPECT_EQ(ch.q.cmp(11.0), 0);
            }
        }
        EXPECT_EQ(m2OpenCount, 1u);
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(25.0, 25.0, 0.0, 0.0);
    }

    // 19.24b (T3-R38-L1): lifPortion must preserve exact rational refScale so grouped
    // common-window suffix (A: 32/1, B: 22/(22/64), cut at 7/64) retains exact refScale == 15
    // (not 15 - 2^-49).
    {
        ConformanceGraph w(1, 8, 0.0);
        const auto A = w.node(), B = w.node(), C = w.node();
        const auto D = w.node(), E = w.node(), X = w.node(0, 14.0), L = w.node(0, 128.0);
        w.edge(A, D, 1.0, kInf);
        w.edge(D, E, 1.0, kInf);
        w.edge(E, L, 1.0, 32.0);
        w.edge(B, L, 1.0, 64.0);
        w.edge(C, X, 1.0, 128.0);
        w.edge(X, L, 1.0, 64.0);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                for (const auto& ch : world.run->inChannels) {
                    if (ch.handle == info->channel) {
                        if (ch.targetNode == 0u) return 32.0;
                        if (ch.targetNode == 1u) return 22.0;
                        return 14.0;
                    }
                }
            }
            return 0.0;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        ASSERT_FALSE(w.run->pendingTokens.empty());
        EXPECT_EQ(w.run->pendingTokens.front().amount.cmp(22.5), 0);
        EXPECT_EQ(w.run->pendingTokens.front().refScale.cmp(15.0), 0);

        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(68.0, 0.0, 68.0, 0.0);
    }

    // 19.25a (T3-R39-H1 / T4-FINAL-M1 / T4-FINAL-L1): repeating over-unity MATCH gains (1, 2)
    // with fractional MATCH edge weight 0.6 must stay strictly inside reserved storage during
    // noexcept commit() (verified via live zero-allocation commit probe) and route exact
    // downward-safe per-locus budgets with exact absorbed/unhandled partition and diagnostic.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink(), D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, D, 0.6, kInf, OGMR_EXIT_KIND_MATCH);
        w.amount = 25.0;
        w.matchPlan = {{"m1", 1.0}, {"m2", 2.0}};
        w.probeCommitOnOut = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.expectCommitProbeZero();
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        expectMatchClampDiag(w, 3.0);
        // Binary64 0.6 = 5404319552844595 / 2^53 < 3/5; exact downward-safe budgets are
        // nextafter(5.0, 0.0) and nextafter(10.0, 0.0).
        const double expM1 = std::nextafter(5.0, 0.0);
        const double expM2 = std::nextafter(10.0, 0.0);
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        w.collectConceptEvents(cDown, stepByLocus, closeLoci);
        EXPECT_EQ(stepByLocus, (std::vector<std::pair<std::string, double>>{{"m1", expM1}, {"m2", expM2}}));
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m1", "m2"}));
        ExactScalar expAbs(expM1);
        expAbs.add(ExactScalar(expM2));
        ExactScalar expUnh(25.0);
        expUnh.sub(expAbs);
        w.single(25.0, expAbs, expUnh, 0.0);
    }

    // 19.25b (T3-R39-M1 / T4-FINAL-M1 / T4-FINAL-L1): over-unity MATCH gains (1, 2, 3) with pool 2
    // yield exact slot 3 == 1.0 and downward-safe slots 1/3 and 2/3; pin all three loci, depleted
    // closes, absorbed/unhandled partition, MATCH_GAIN_CLAMPED diagnostic, and 0 commit allocations.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink(), D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, D, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
        w.amount = 2.0;
        w.otherConceptB = 1.0;
        w.matchPlan = {{"m1", 1.0}, {"m2", 2.0}, {"m3", 3.0}};
        w.probeCommitOnOut = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.expectCommitProbeZero();
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        expectMatchClampDiag(w, 6.0);
        // Exact downward-safe binary64 projections of 1/3, 2/3, and 1.
        constexpr double expM1 = 0x1.5555555555555p-2;
        constexpr double expM2 = 0x1.5555555555555p-1;
        constexpr double expM3 = 1.0;
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        w.collectConceptEvents(cDown, stepByLocus, closeLoci);
        EXPECT_EQ(stepByLocus, (std::vector<std::pair<std::string, double>>{{"m1", expM1}, {"m2", expM2}, {"m3", expM3}}));
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m1", "m2", "m3"}));
        ExactScalar expAbs(expM1);
        expAbs.add(ExactScalar(expM2));
        expAbs.add(ExactScalar(expM3));
        ExactScalar expUnh(2.0);
        expUnh.sub(expAbs);
        w.single(2.0, expAbs, expUnh, 0.0);
    }

    // 19.25c (T3-R39-M2): pool 8, gains (1, 2), MATCH edge weight 0.75, downstream effB=4
    // must preserve exact rational cancellation (`8 * (1/3) * (3/4) = 2` and `4`), publishing
    // exact per-locus budgets [2.0, 4.0], closing both channels depleted on Tick 1, and 0 commit allocs.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink(), D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, D, 0.75, kInf, OGMR_EXIT_KIND_MATCH);
        w.amount = 8.0;
        w.otherConceptB = 4.0;
        w.matchPlan = {{"m1", 1.0}, {"m2", 2.0}};
        w.probeCommitOnOut = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.expectCommitProbeZero();
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        expectMatchClampDiag(w, 3.0);
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        w.collectConceptEvents(cDown, stepByLocus, closeLoci);
        EXPECT_EQ(stepByLocus, (std::vector<std::pair<std::string, double>>{{"m1", 2.0}, {"m2", 4.0}}));
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m1", "m2"}));
        w.single(8.0, 6.0, 2.0, 0.0);
    }

    // 19.26a (T3-R40-M1 variant 1 / T4-FINAL-M1): pool 8, gains (1, 2), two finite MATCH edges
    // each with weight 0.5 and bandwidth 4 must conserve exact aggregate 4 on BOTH shared finite
    // queues with 0 commit allocations, publishing exact budgets 4.0 and FINISHED on Tick 1.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 0.0);
        const auto cDownA = w.addConcept("downA");
        const auto cDownB = w.addConcept("downB");
        const auto in = w.node(), W = w.sink();
        const auto DA = w.node(0, 0, 0, cDownA);
        const auto DB = w.node(0, 0, 0, cDownB);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, DA, 0.5, 4.0, OGMR_EXIT_KIND_MATCH);
        w.edge(W, DB, 0.5, 4.0, OGMR_EXIT_KIND_MATCH);
        w.amount = 8.0;
        w.matchPlan = {{"m1", 1.0}, {"m2", 2.0}};
        w.probeCommitOnOut = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.expectCommitProbeZero();
        w.expectFinishedDrained();
        expectMatchClampDiag(w, 3.0);
        for (const auto cid : {cDownA, cDownB}) {
            std::vector<std::pair<std::string, double>> stepByLocus;
            std::vector<std::string> closeLoci;
            w.collectConceptEvents(cid, stepByLocus, closeLoci);
            EXPECT_EQ(stepByLocus, (std::vector<std::pair<std::string, double>>{{"m2", 4.0}}));
            EXPECT_EQ(closeLoci, (std::vector<std::string>{"m2"}));
        }
        w.single(8.0, 8.0, 0.0, 0.0);
    }

    // 19.26b (T3-R40-M1 variant 2 / T4-FINAL-M1): pool 8, gains (1, 2), single partially allocated
    // finite MATCH edge (weight 0.5, bandwidth 4) must route exact aggregate 4 and spill exact
    // aggregate 4 with 0 commit allocations, draining completely and finishing on Tick 1.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 0.0);
        const auto cDownA = w.addConcept("downA");
        const auto in = w.node(), W = w.sink(), DA = w.node(0, 0, 0, cDownA);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, DA, 0.5, 4.0, OGMR_EXIT_KIND_MATCH);
        w.amount = 8.0;
        w.matchPlan = {{"m1", 1.0}, {"m2", 2.0}};
        w.probeCommitOnOut = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.expectCommitProbeZero();
        w.expectFinishedDrained();
        expectMatchClampDiag(w, 3.0);
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        w.collectConceptEvents(cDownA, stepByLocus, closeLoci);
        EXPECT_EQ(stepByLocus, (std::vector<std::pair<std::string, double>>{{"m2", 4.0}}));
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m2"}));
        w.single(8.0, 4.0, 4.0, 0.0);
    }

    // 19.26c (T3-R40-M1 cross-edge subset cancellation): pool 8, equal gains (1, 1, 1),
    // two infinite MATCH edges (0.25 and 0.5) converging via distinct routers to downstream effB=2;
    // running-deficit-guided largest-remainder apportionment keeps all three slots at exact 2.0.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink();
        const auto RA = w.node(), RB = w.node();
        const auto D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, RA, 0.25, kInf, OGMR_EXIT_KIND_MATCH);
        w.edge(W, RB, 0.5, kInf, OGMR_EXIT_KIND_MATCH);
        w.edge(RA, D, 1.0, kInf);
        w.edge(RB, D, 1.0, kInf);
        w.inB = 8.0;
        w.amount = 8.0;
        w.otherConceptB = 2.0;
        w.matchPlan = {{"m1", 1.0}, {"m2", 1.0}, {"m3", 1.0}};
        w.probeCommitOnOut = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.expectCommitProbeZero();
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        expectMatchClampDiag(w, 3.0);
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        w.collectConceptEvents(cDown, stepByLocus, closeLoci);
        // Pass-through router promotion drains all RA/RB hops before opening WorldOut D,
        // yielding LIFO slot order {"m3", "m2", "m1"} with exact 2.0 per slot in both modes.
        EXPECT_EQ(stepByLocus, (std::vector<std::pair<std::string, double>>{{"m3", 2.0}, {"m2", 2.0}, {"m1", 2.0}}));
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m3", "m2", "m1"}));
        w.single(8.0, 6.0, 2.0, 0.0);
    }

    // 19.26d (T3-R41-M3 / T4-FINAL-M1): pool 8, extreme gains (2^550, 2^-541), two draining
    // finite MATCH edges (weight 0.5, B=4) plus an unrelated finite REST self-loop must NOT
    // disable column-first exact MATCH aggregation and must commit with 0 allocations.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 0.0);
        const auto cDownA = w.addConcept("downA");
        const auto cDownB = w.addConcept("downB");
        const auto in = w.node(), W = w.sink();
        const auto DA = w.node(0, 0, 0, cDownA);
        const auto DB = w.node(0, 0, 0, cDownB);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, W, 1.0, 4.0, OGMR_EXIT_KIND_REST);
        w.edge(W, DA, 0.5, 4.0, OGMR_EXIT_KIND_MATCH);
        w.edge(W, DB, 0.5, 4.0, OGMR_EXIT_KIND_MATCH);
        w.amount = 8.0;
        w.matchPlan = {{"hi", std::ldexp(1.0, 550)}, {"lo", std::ldexp(1.0, -541)}};
        w.probeCommitOnOut = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.expectCommitProbeZero();
        w.expectFinishedDrained();
        expectMatchClampDiag(w, std::ldexp(1.0, 550));
        for (const auto cid : {cDownA, cDownB}) {
            std::vector<std::pair<std::string, double>> stepByLocus;
            std::vector<std::string> closeLoci;
            w.collectConceptEvents(cid, stepByLocus, closeLoci);
            EXPECT_EQ(stepByLocus, (std::vector<std::pair<std::string, double>>{{"hi", 4.0}}));
            EXPECT_EQ(closeLoci, (std::vector<std::string>{"hi"}));
        }
        w.single(8.0, 8.0, 0.0, 0.0);
    }
}

TEST(RuntimeConformance, Round19_AllRound16AuditCounterexamples) {
    ASSERT_NO_FATAL_FAILURE(runRound19_CyclesAndDrainers());
    ASSERT_NO_FATAL_FAILURE(runRound19_SubstepAndAlignment());
    ASSERT_NO_FATAL_FAILURE(runRound19_MatchNormalization());
}
} // namespace
