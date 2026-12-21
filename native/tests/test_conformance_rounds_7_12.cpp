#include "conformance_harness.hpp"

namespace {

using namespace ogmr::test;
// A unit stream plus 2^-60 over the tick fires the first LIF with
// 2^-60 remaining (rounded to binary64). Its finite pipe starts at that
// crossing and feeds the target only during the short suffix.
void checkShortSuffix(double rate, double gamma) {
    constexpr double q = 0x1p-60;
    ConformanceGraph w(2);
    w.convert(1, 0, 1.0);
    const auto direct = w.node(), base = w.node(), extra = w.node(1);
    const auto gate = w.node(0, 1.0), lif = w.node(0, gamma ? 2 * q : 1.0, gamma);
    w.edge(direct, lif);
    w.edge(base, gate);
    w.edge(extra, gate);
    w.edge(gate, lif, 1.0, rate);
    w.edge(lif, w.sink());
    w.inB = 1.0;
    w.otherInB = w.otherAmount = q;
    ASSERT_NO_FATAL_FAILURE(w.start(OGMR_STEP_MODE_EXACT_SUBSTEP));
    ASSERT_NO_FATAL_FAILURE(w.step());
    ASSERT_EQ(w.inSteps, 3);
    ASSERT_EQ(w.run->intBufs.size(), 1u);
    ogmr::detail::ExactScalar backlog(1.0);
    backlog.sub(rate * q);
    EXPECT_EQ(w.run->intBufs[0].q.cmp(backlog), 0);
    if (gamma == 0.0) {
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 1.0);
        expectWithinTwoUlps(w.outDt, rate == 0.5 ? q / 3.0 : q / 2.0);
    } else {
        EXPECT_EQ(w.outSteps, 0);
        EXPECT_EQ(w.outOpens, 0);
        const auto& acc = w.run->nodeAcc[lif - 1];
        EXPECT_LT(acc.cmp(2 * q), 0);
        const double expected = (2.0 - std::exp(-1.0)) * q;
        EXPECT_NEAR(acc.toDouble(), expected, 2e-15 * expected);
        w.expectSpill(w.m[0], 1.0, 1.0, false);
        ASSERT_NO_FATAL_FAILURE(w.step(2048.0));
        ASSERT_EQ(w.events(OGMR_CHANNEL_DIRECTION_OUT, 0).size(), 7u);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 3, {{1.0, 1.0}, {2047.0, 1.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 4, {{0.0, q}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }
}

TEST(RuntimeConformance, Round7_AllRound4AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();
    constexpr double up = 1.0 + 0x1p-52, down = 1.0 - 0x1p-52;

    // 7.1 (T1-R4-M1). The empty feedback pipe puts the two LIFs in the same SCC.
    {
        ConformanceGraph w;
        const auto direct = w.node(), upstream = w.node();
        const auto a = w.node(0, 0.5), b = w.node(0, 0.75);
        w.edge(direct, b, 0.5);
        w.edge(upstream, a);
        w.edge(a, b, 1.0, 1.0);
        w.edge(b, a, 0.5, 1.0);
        w.edge(b, w.sink(), 0.5);
        w.inB = 1.0;
        ASSERT_NO_FATAL_FAILURE(w.start(OGMR_STEP_MODE_EXACT_SUBSTEP));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.inSteps, 2);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 0.375);
        expectWithinTwoUlps(w.outDt, 1.0 / 6.0);
    }

    // 7.2 (T2-R4-M1). The unfed sink never opens, so inspect its compiled bandwidth too.
    for (bool fed : {false, true}) {
        SCOPED_TRACE(fed);
        ConformanceGraph w;
        const auto in = w.node(), router = w.node(), out = w.sink();
        if (fed) w.edge(in, router, 1.0, 1.0);
        w.edge(router, router, 0.5);
        w.edge(router, out, 0.5);
        ASSERT_NO_FATAL_FAILURE(w.start());
        EXPECT_EQ(w.graph->nodes[out - 1].topoB, fed ? 1.0 : 0.0);
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.outOpens, fed ? 1 : 0);
        EXPECT_EQ(w.outSteps, fed ? 1 : 0);
        EXPECT_EQ(w.topoB, fed ? 1.0 : -1.0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 7.3 (T2-R4-M2). Convert into a terminal router, whose entire balance spills to OUT(NONE).
    // Check callback counts as well as values so the exact midpoint cannot vanish silently.
    for (int variant : {0, 1, 2, 3}) {
        SCOPED_TRACE(variant);
        const bool recover = variant >= 2;
        const bool above = variant == 0 || variant == 3;
        ConformanceGraph w(recover ? 3 : 2);
        w.convert(0, 1, above ? 0x1.0000000000001p-1 : 0.5);
        if (recover) w.convert(1, 2, 2.0);
        const auto in = w.node(), router = w.node(1);
        w.edge(in, router);
        if (recover) w.edge(router, w.node(2));
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        auto intermediate = ExactScalar::fromPow2(-1075);
        if (above) intermediate.add(ExactScalar::fromPow2(-1127));
        const auto& middle = w.run->ledger[1];
        EXPECT_EQ(middle.convIn.cmp(intermediate), 0);
        if (recover) {
            auto recovered = ExactScalar::fromPow2(-1074);
            if (above) recovered.add(ExactScalar::fromPow2(-1126));
            EXPECT_EQ(middle.convOut.cmp(intermediate), 0);
            EXPECT_TRUE(middle.unhandled.isZero());
            EXPECT_EQ(w.run->ledger[2].convIn.cmp(recovered), 0);
            EXPECT_EQ(w.run->ledger[2].unhandled.cmp(recovered), 0);
        } else {
            EXPECT_EQ(middle.unhandled.cmp(intermediate), 0);
        }
        EXPECT_EQ(w.spillSteps, 1);
        EXPECT_EQ(w.spill, variant == 1 ? 0.0 : tiny);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 7.4 (T2-R4-M3, T3-R4-H2). Check every intermediate ledger, including the extended limbs.
    struct Chain { int initial, stride, half; bool direct = false; };
    for (const auto chain : {Chain{1000, 600, 2}, Chain{900, 700, 2},
                             Chain{1000, 900, 3}, Chain{1000, 900, 3, true}}) {
        SCOPED_TRACE(chain.stride);
        SCOPED_TRACE(chain.direct);
        const int hops = 2 * chain.half;
        ConformanceGraph w(hops + 1);
        for (int i = 1; i <= hops; ++i) {
            w.convert(i - 1, i, std::ldexp(1.0, i <= chain.half ? chain.stride : -chain.stride));
        }
        auto prev = w.node();
        for (int i = chain.direct ? hops : 1; i <= hops; ++i) {
            const auto next = i == hops ? w.sink(i) : w.node(i);
            w.edge(prev, next);
            prev = next;
        }
        w.amount = std::ldexp(1.0, chain.initial);
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, w.amount);
        for (int i = 1; i < hops; ++i) {
            const int exponent = chain.initial + chain.stride * std::min(i, hops - i);
            const auto expected = ExactScalar::fromPow2(exponent, w.run->alloc);
            EXPECT_EQ(w.run->ledger[i].convIn.cmp(expected), 0);
            EXPECT_EQ(w.run->ledger[i].convOut.cmp(expected), 0);
            EXPECT_EQ(w.run->ledger[i].convIn.hasExt(), exponent >= 2304);
            EXPECT_EQ(w.run->ledger[i].convOut.hasExt(), exponent >= 2304);
            EXPECT_TRUE(w.run->ledger[i].convIn.allocState().hasCustom);
            EXPECT_TRUE(w.run->ledger[i].convOut.allocState().hasCustom);
        }
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 7.5 (T3-R4-H1a). A single grid unit must take the escape even with dust filtering disabled.
    for (double epsilon : {0.0, 1e-300}) {
        SCOPED_TRACE(epsilon);
        ConformanceGraph w(2, 128u, epsilon);
        w.convert(0, 1, 0x1p-14);
        const auto in = w.node(), router = w.node(1);
        w.edge(in, router);
        w.edge(router, router, 0.75);
        w.edge(router, w.sink(1), 0.25);
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        if (epsilon == 0.0) w.run->quantumEpsilon = 0.0;
        EXPECT_EQ(w.run->quantumEpsilon, epsilon);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(ExactScalar::smallestPositive()), 0);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 7.6 (T3-R4-H1b). Each unit-weight pulse is the sole conversion out of its measure.
    for (double epsilon : {0.0, 1e-300}) {
        SCOPED_TRACE(epsilon);
        ConformanceGraph w(2, 128u, epsilon);
        w.convert(0, 1, up);
        w.convert(1, 0, down);
        const auto in = w.node(), a = w.node(0, 1.0), b = w.node(1, up);
        w.edge(in, a);
        w.edge(a, b);
        w.edge(b, a);
        ASSERT_NO_FATAL_FAILURE(w.start());
        if (epsilon == 0.0) w.run->quantumEpsilon = 0.0;
        EXPECT_EQ(w.run->quantumEpsilon, epsilon);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.run->ledger[0].convOut.cmp(1.0), 0);
        EXPECT_EQ(w.run->ledger[1].convOut.cmp(up), 0);
        ExactScalar returned(1.0);
        returned.sub(0x1p-104);
        EXPECT_EQ(w.run->ledger[0].convIn.cmp(returned), 0);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 7.7 (T3-R4-M3). A zero-duration priming tick charges the leaky LIF without decay.
    // During the next tick an upstream LIF turns the unit stream into a discrete pulse.
    // FIXED decays for the whole tick. Test both sides of its firing boundary.
    struct DecayCase { OgmrStepMode mode; double pulse; const char* property; };
    for (const auto& [mode, pulse, property] : {
             DecayCase{OGMR_STEP_MODE_EXACT_SUBSTEP, 0.7, "exactOomSites"},
             DecayCase{OGMR_STEP_MODE_FIXED, 0.7, "fixedSubthresholdOomSites"},
             DecayCase{OGMR_STEP_MODE_FIXED, 0.75, "fixedOomSites"}}) {
        SCOPED_TRACE(property);
        const bool exact = mode == OGMR_STEP_MODE_EXACT_SUBSTEP;
        const double elapsed = exact ? pulse : 1.0;
        const double charge = 0.75 * std::exp(-elapsed) + pulse;
        const int fires = charge >= 1.0 ? 1 : 0;
        const double expected = (charge - fires) * std::exp(elapsed - 1.0);
        const double leak = -0.75 * std::expm1(-elapsed) - (charge - fires) * std::expm1(elapsed - 1.0);
        std::vector<ChannelEvent> baselineTrace;
        size_t sites = 0, afterDecay = 0;
        ExactScalar baseline, baselineLeak;
        double baselineDt = 0.0;
        for (size_t pass = 0; pass <= sites; ++pass) {
            SCOPED_TRACE(pass);
            ConformanceGraph w(2);
            w.convert(1, 0, 1.0);
            const auto prime = w.node(1), carrier = w.node(0, pulse);
            const auto lif = w.node(0, 1.0, 1.0);
            w.edge(prime, lif);
            w.edge(carrier, lif);
            w.edge(lif, w.sink());
            w.inB = 1.0;
            w.otherAmount = 0.75;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            ASSERT_EQ(w.inSteps, 1);
            ASSERT_EQ(w.run->nodeAcc[lif - 1].cmp(0.75), 0);
            w.amount = 1.0;
            auto& mem = w.memory;
            const size_t before = mem.ops;
            if (pass) mem.failAt = before + pass - 1;
            const auto status = ogmrRunStep(w.run, 1.0);
            mem.failAt = std::numeric_limits<size_t>::max();
            ASSERT_TRUE(w.run->isLedgerBalanced(0.0));
            if (!pass) {
                ASSERT_EQ(status, OGMR_STATUS_OK);
                sites = mem.ops - before;
                baseline.assignNoAlloc(w.run->nodeAcc[lif - 1]);
                baselineLeak.assignNoAlloc(w.run->ledger[0].unhandled);
                baselineDt = w.outDt;
                baselineTrace = w.trace;
            } else {
                ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
                // In exact mode pre-decay and credit commit together. In FIXED,
                // catch the first allocation after decay, before adding the pulse.
                const auto& acc = w.run->nodeAcc[lif - 1];
                if (!afterDecay && w.run->nodeDecayedDt[lif - 1] == elapsed && w.outSteps == 0) {
                    EXPECT_NEAR(acc.toDouble(), exact ? charge : charge - pulse, 1e-14);
                    ++afterDecay;
                }
                ASSERT_NO_FATAL_FAILURE(w.step());
            }
            EXPECT_EQ(w.trace, baselineTrace);
            EXPECT_EQ(w.spillSteps, 1);
            expectWithinTwoUlps(w.spill, leak);
            EXPECT_EQ(w.inSteps, 2);
            EXPECT_EQ(w.outSteps, fires);
            EXPECT_EQ(w.delivered, static_cast<double>(fires));
            EXPECT_EQ(w.outDt, baselineDt);
            if (fires) {
                EXPECT_NEAR(w.outDt, exact ? 0.3 : 1.0, 1e-14);
            }
            EXPECT_NEAR(w.run->nodeAcc[lif - 1].toDouble(), expected, 1e-14);
            EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(baseline), 0);
            EXPECT_EQ(w.run->ledger[0].unhandled.cmp(baselineLeak), 0);
        }
        EXPECT_GT(afterDecay, 0u);
        RecordProperty(property, std::to_string(sites));
    }

    // 7.8a. The finite OUT sends its entire FLOW at the start of the tick.
    {
        ConformanceGraph w(2);
        w.convert(1, 0, 1.0);
        w.delay = w.addConcept("delay");
        const auto direct = w.node(), sibling = w.node(1);
        const auto finite = w.node(0, 0.0, 0.0, w.delay), lif = w.node(0, 1.0);
        w.edge(direct, lif);
        w.edge(sibling, finite);
        w.edge(finite, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(lif, w.sink());
        w.inB = 1.0;
        w.otherAmount = 0x1p-61;
        w.delayB = 0.5;
        ASSERT_NO_FATAL_FAILURE(w.start(OGMR_STEP_MODE_EXACT_SUBSTEP));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.inSteps, 2);
        EXPECT_EQ(w.delayOpens, 1);
        EXPECT_EQ(w.delaySteps, 1);
        EXPECT_EQ(w.delayDt, 0x1p-60);
        EXPECT_EQ(w.delayBudget, 0.0);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 1.0);
        expectWithinTwoUlps(w.outDt, 0x1p-61);
    }

    // 7.8b. At suffix start the deficit is q. Combined rate 3/2 leaves
    // q/3 after crossing, while two unit streams leave q/2.
    ASSERT_NO_FATAL_FAILURE(checkShortSuffix(0.5, 0.0));
    ASSERT_NO_FATAL_FAILURE(checkShortSuffix(1.0, 0.0));

    // 7.9a (T3-R4-M5a). Even if the projected charge rounds to theta, no finite
    // duration reaches the asymptote, including an overflowing gamma * dt.
    for (const auto mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
        for (double gamma : {1.0, 2.0}) {
            SCOPED_TRACE(mode);
            SCOPED_TRACE(gamma);
            ConformanceGraph w;
            const double theta = 1.0 / gamma;
            const auto in = w.node(), lif = w.node(0, theta, gamma);
            w.edge(in, lif);
            w.edge(lif, w.sink());
            w.inB = 1.0;
            w.amount = gamma == 1.0 ? 64.0 : 1e308;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step(w.amount));
            EXPECT_EQ(w.inSteps, 1);
            EXPECT_EQ(w.outSteps, 0);
            EXPECT_EQ(w.run->nodeAcc[lif - 1].toDouble(), theta);
            EXPECT_LT(w.run->nodeAcc[lif - 1].cmp(theta), 0);
            ExactScalar deficit(theta);
            deficit.sub(w.run->nodeAcc[lif - 1]);
            EXPECT_EQ(w.diagnostics, 0);
            w.expectOrder("O0 S0 C0 O1 S1");
            w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{w.amount, w.amount}},
                            OGMR_CLOSE_REASON_BY_WORLD, kInf);
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 1, {{w.amount, w.amount - theta}}, -1, kInf);
            if (gamma == 2.0) {
                EXPECT_EQ(deficit.cmp(ExactScalar::fromPow2(-961)), 0);
            } else {
                const double expected = std::exp(-64.0);
                EXPECT_NEAR(deficit.toDouble(), expected, expected * 1e-13);
            }
        }
    }

    // 7.9b (T3-R4-M5b). The capacity product is exactly 1 - 2^-104.
    for (const auto mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto in = w.node(), lif = w.node(0, 1.0);
        w.edge(in, lif, 1.0, up);
        w.edge(lif, w.sink());
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(down));
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(0x1p-104), 0);
        EXPECT_LT(w.run->nodeAcc[lif - 1].cmp(1.0), 0);
        EXPECT_EQ(w.outSteps, 0);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.inSteps, 1);
        EXPECT_TRUE(w.run->intBufs[0].q.isZero());
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 1.0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 7.10 (T3-R4-M6). Parallel finite edges give 1000 distinct, occupied queues
    // without a large reachability matrix. At dt=0 only the infinite-B OUT settles.
    {
        static constexpr size_t count = 1000;
        ConformanceGraph w;
        const auto in = w.node(), unrelated = w.node(), matcher = w.sink(), target = w.node();
        for (size_t i = 0; i < count; ++i) w.edge(in, unrelated, 0x1p-11, 1.0);
        w.edge(in, matcher, 0.5);
        w.edge(matcher, target, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 1.0;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(world.run->intBufs.size(), count);
                EXPECT_EQ(info->budget, 0.5);
                for (size_t i = 0; i < count; ++i) {
                    const auto st = ogmrStepContextAddMatch(sc, {&i, sizeof(i)}, 0x1p-10);
                    EXPECT_EQ(st, OGMR_STATUS_OK);
                    if (st == OGMR_STATUS_OK) ++world.accepted;
                }
            }
            return 0.0;
        };
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        EXPECT_EQ(w.accepted, count);
        ASSERT_EQ(w.run->intBufs.size(), count + 1);
        for (size_t i = 0; i < count; ++i) {
            const auto& existing = w.run->intBufs[i];
            EXPECT_EQ(existing.targetNode, unrelated - 1);
            EXPECT_EQ(existing.bandwidth, 1.0);
            EXPECT_EQ(existing.q.cmp(0x1p-11), 0);
        }
        const auto& buffer = w.run->intBufs[count];
        EXPECT_EQ(buffer.targetNode, target - 1);
        ASSERT_EQ(buffer.pendingLoci.size(), count);
        for (size_t i = 0; i < count; ++i) {
            const auto& contact = buffer.pendingLoci[i];
            const auto view = contact.locus.view();
            ASSERT_EQ(view.size, sizeof(i));
            ASSERT_NE(view.data, nullptr);
            size_t index = count;
            std::memcpy(&index, view.data, sizeof(index));
            EXPECT_EQ(index, i);
            EXPECT_EQ(contact.weight.toDouble(), 0x1p-11);
        }
        EXPECT_EQ(buffer.q.cmp(1000.0 * 0x1p-11), 0);
        EXPECT_LT(w.memory.peakBytes, 16u * 1024u * 1024u);
        RecordProperty("matchPeakBytes", std::to_string(w.memory.peakBytes));
    }
}

void runRound8_HorizonAndCycles() {
    using ogmr::detail::ExactScalar;
    using ogmr::detail::ScaledPos;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();
    constexpr double belowOne = 1.0 - 0x1p-53;
    constexpr double aboveOne = 1.0 + 0x1p-52;

    // 8.1 (T1-R5-M1). r5HorizonGraph in Examples.lean. The pipe opens at
    // 3/5 and raises the rate at the middle LIF from 1/2 to 3/2.
    for (uint32_t fuel : {6u, 128u}) {
        ConformanceGraph w(1, fuel);
        const auto first = w.node(), second = w.node();
        const auto gate = w.node(0, 3.0 / 5.0), middle = w.node(0, 9.0 / 20.0);
        const auto last = w.node(0, 19.0 / 40.0);
        w.edge(first, gate);
        w.edge(second, middle, 0.5);
        w.edge(second, last, 0.5);
        w.edge(gate, middle, 1.0, 1.0);
        w.edge(middle, last, 1.0 / 3.0);
        w.edge(last, w.sink());
        w.inB = 1.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        ExactScalar backlog(0.6);
        backlog.sub(0.4);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(backlog), 0);
        if (fuel == 6) {
            w.expectLimit(1);
            EXPECT_EQ(w.run->nodeAcc[3].cmp(0.3), 0);
            EXPECT_TRUE(w.run->nodeAcc[4].isZero());
            ASSERT_EQ(w.run->pendingTokens.size(), 3u);
            w.expectToken(0, middle, 0.2, 0.4, 0.4, true);
            w.expectToken(1, middle, 0.4, 0.4, 0.4, true);
            w.expectToken(2, last, 0.5, 1.0, 1.0, true);
            continue;
        }
        EXPECT_EQ(w.inSteps, 2);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 19.0 / 40.0);
        expectWithinTwoUlps(w.outDt, 3.0 / 10.0);
    }

    // 8.2a (T1-R5-M2). Partition at the exact depletion time of OUT1.
    for (auto [fuel, split] : {std::pair{3u, false}, {5u, false}, {128u, false}, {128u, true}}) {
        SCOPED_TRACE(fuel);
        ConformanceGraph w(1, fuel);
        w.delay = w.addConcept("delay");
        const auto in = w.node(), delay = w.node(0, 0.0, 0.0, w.delay), lif = w.node(0, 0.75);
        w.edge(in, delay);
        w.edge(delay, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        const auto sink = w.sink();
        w.edge(lif, sink);
        w.delayB = w.outB = 2.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(split ? 0.5 : 1.0));
        EXPECT_EQ(w.delaySteps, 1);
        EXPECT_EQ(w.delayDt, 0.5);
        EXPECT_EQ(w.delayBudget, 0.0);
        if (fuel < 128) {
            w.expectLimit(1);
            ASSERT_EQ(w.run->pendingTokens.size(), fuel == 3 ? 1u : 2u);
            if (fuel == 3) {
                w.expectToken(0, lif, 1.0, 1.0, 0.5, true);
            } else {
                w.expectToken(0, sink, 0.75, 0.625, 0.0, false);
                w.expectToken(1, lif, 0.25, 0.625, 0.125, true);
            }
            continue;
        }
        if (split) {
            EXPECT_EQ(w.delivered, 0.25);
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        }
        EXPECT_EQ(w.outSteps, split ? 2 : 1);
        EXPECT_EQ(w.outOpens, 1);
        if (split) {
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 2, {{0.125, 0.25}, {0.25, 0.5}},
                            OGMR_CLOSE_REASON_DEPLETED, kInf);
        } else {
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 2, {{0.375, 0.75}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        }
        EXPECT_EQ(w.delivered, 0.75);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.75), 0);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 8.2b. Two unit rates coincide for half the tick. The sink has only
    // 9/16 of a second to serve the pulse of size 7/8.
    {
        ConformanceGraph w(2);
        w.convert(1, 0, 1.0);
        w.delay = w.addConcept("delay");
        const auto in = w.node(), pulse = w.node(1);
        const auto delay = w.node(0, 0.0, 0.0, w.delay), lif = w.node(0, 0.875);
        w.edge(in, lif);
        w.edge(pulse, delay);
        w.edge(delay, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(lif, w.sink());
        w.otherAmount = 0.5;
        w.delayB = w.inB = w.outB = 1.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.inSteps, 2);
        EXPECT_EQ(w.delaySteps, 1);
        EXPECT_EQ(w.delayDt, 0.5);
        EXPECT_EQ(w.delayBudget, 0.0); // The entire debit is committed to FLOW.
        ASSERT_EQ(w.handles.size(), 4u);
        EXPECT_EQ(w.delayOpens, 1);
        EXPECT_EQ(w.outOpens, 1);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, 1.0}}, OGMR_CLOSE_REASON_BY_WORLD, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[1], 0, 1, {{1.0, kInf}}, OGMR_CLOSE_REASON_BY_WORLD, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.delay, 2, {{0.5, 0.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 3, {{0.5625, 0.5625}}, -1, kInf);
        ASSERT_EQ(w.run->outChannels.size(), 2u);
        EXPECT_EQ(w.run->outChannels[1].q.cmp(5.0 / 16.0), 0);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.outDt, 9.0 / 16.0);
        EXPECT_EQ(w.delivered, 9.0 / 16.0);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(9.0 / 16.0), 0);
    }

    // r5OverlapGraph uses a single source and two finite FLOW siblings.
    {
        ConformanceGraph w;
        w.delay = w.addConcept("delay");
        const auto in = w.node(), a = w.node(0, 0, 0, w.delay), b = w.node(0, 0, 0, w.delay);
        const auto lif = w.node(0, 0.875);
        w.edge(in, a, 1.0 / 3.0);
        w.edge(in, b, 2.0 / 3.0);
        w.edge(a, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(b, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(lif, w.sink());
        w.amount = 1.5;
        w.delayB = 1.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.inSteps, 1);
        ASSERT_EQ(w.handles.size(), 6u);
        // The binary64 thirds leave a 3 * 2^-55 router deficit.
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 1, {{1.0, 0x1.8p-54}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 5, {{0.0, std::nextafter(0.625, 0.0)}},
                        OGMR_CLOSE_REASON_DEPLETED, kInf);
        EXPECT_EQ(w.delayOpens, 2);
        EXPECT_EQ(w.delaySteps, 2);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, kInf}}, OGMR_CLOSE_REASON_BY_WORLD, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.delay, 2, {{1.0, 0.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.delay, 3, {{0.5, 0.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 4, {{0.5625, 0.875}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        EXPECT_EQ(w.outOpens, 1);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.outDt, 9.0 / 16.0);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.875), 0);
    }

    // 8.2c. A prefix shorter than one ULP of the tick still leaves the
    // remainder of the decay clock available to decayAllNodes.
    {
        ConformanceGraph w;
        w.delay = w.addConcept("delay");
        const auto in = w.node(), delay = w.node(0, 0.0, 0.0, w.delay);
        const auto lif = w.node(0, 10.0, 1.0);
        w.edge(in, delay);
        w.edge(delay, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(lif, w.sink());
        w.amount = 0x1p-60;
        w.delayB = 1.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        w.run->nodeAcc[lif - 1].add(1.0);
        w.run->ledger[0].inflow.add(1.0);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.delaySteps, 1);
        EXPECT_EQ(w.delayDt, 0x1p-60);
        EXPECT_EQ(w.delayOpens, 1);
        EXPECT_EQ(w.delayBudget, 0.0);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, kInf}}, OGMR_CLOSE_REASON_BY_WORLD, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.delay, 1, {{0x1p-60, 0.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        EXPECT_EQ(w.outSteps, 0);
        expectWithinTwoUlps(w.run->nodeAcc[lif - 1].toDouble(), std::exp(-1.0));
        w.drainLeak(1.0, 1.0 - std::exp(-1.0), std::exp(-1.0));
    }

    // 8.3 (T1-R5-M3). The carry into the next tick cannot spend old time.
    for (auto mode : {OGMR_STEP_MODE_FIXED, exact}) {
        SCOPED_TRACE(mode);
        for (double dt : {0.0, 0.1}) {
            SCOPED_TRACE(dt);
            ConformanceGraph w(1, 2u);
            const auto in = w.node(), a = w.node(), b = w.node();
            w.edge(in, a);
            w.edge(a, b);
            w.edge(b, w.sink(), 1.0, 1.0);
            w.inB = 1.0;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step());
            ASSERT_EQ(w.run->pendingTokens.size(), 1u);
            EXPECT_EQ(w.run->pendingTokens[0].remDt, 1.0);
            EXPECT_EQ(w.diagnostics, 1);
            ASSERT_NO_FATAL_FAILURE(w.step(dt));
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            ExactScalar rest(1.0);
            rest.sub(dt);
            EXPECT_EQ(w.run->intBufs[0].q.cmp(rest), 0);
            if (dt > 0.0) {
                // Router and OUT admission consume both activations. Service
                // the already transferred amount without advancing the pipe.
                ASSERT_EQ(w.run->outChannels.size(), 1u);
                EXPECT_EQ(w.run->outChannels[0].q.cmp(dt), 0);
                EXPECT_EQ(w.outSteps, 0);
                ASSERT_NO_FATAL_FAILURE(w.step(0.0));
                EXPECT_EQ(w.run->intBufs[0].q.cmp(rest), 0);
            }
            EXPECT_EQ(w.outSteps, dt > 0.0 ? 1 : 0);
            EXPECT_EQ(w.delivered, dt);
            EXPECT_EQ(w.outOpens, dt > 0.0 ? 1 : 0);
            EXPECT_EQ(w.handles.size(), dt > 0.0 ? 2u : 1u);
            w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, 1.0}}, OGMR_CLOSE_REASON_BY_WORLD, 1.0);
            if (dt > 0.0) w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 1, {{0.0, dt}}, -1, 1.0);
        }
    }
    // A terminal router publishes the transfer on tick two itself, since
    // OUT(NONE) notification needs no additional settlement activation.
    {
        ConformanceGraph w(1, 2u);
        const auto in = w.node(), a = w.node(), b = w.node(), terminal = w.node();
        w.edge(in, a);
        w.edge(a, b);
        w.edge(b, terminal, 1.0, 1.0);
        w.inB = 1.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        ASSERT_NO_FATAL_FAILURE(w.step(0.1));
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].q.toDouble(), 0.9);
        EXPECT_EQ(w.spillSteps, 1);
        EXPECT_EQ(w.spill, 0.1);
        ExactScalar retained(1.0);
        retained.sub(0.1);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(retained), 0);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, 1.0}}, OGMR_CLOSE_REASON_BY_WORLD, 1.0);
        EXPECT_EQ(w.handles.size(), 2u);
        w.expectSpill(w.m[0], 0.1, 0.1, false);
    }

    // 8.4a/b (T2-R5-M1). Compare a single compiled route with a projection
    // at M2, keeping the low bit of the second input throughout the trip.
    for (int shift : {489, 475}) {
        for (bool direct : {false, true}) {
            SCOPED_TRACE(shift);
            SCOPED_TRACE(direct);
            ConformanceGraph w(5);
            w.convert(0, 1, 0x1p-600);
            w.convert(1, 2, std::ldexp(1.0, -shift));
            w.convert(2, 3, std::ldexp(1.0, shift));
            w.convert(3, 4, 0x1p600);
            auto prev = w.node();
            if (!direct) {
                const auto mid = w.node(2);
                w.edge(prev, mid);
                prev = mid;
            }
            w.edge(prev, w.sink(4));
            w.amount = shift == 489 ? 1.0 : aboveOne;
            ASSERT_NO_FATAL_FAILURE(w.start());
            ASSERT_NO_FATAL_FAILURE(w.step());
            auto midValue = ExactScalar::fromPow2(-600 - shift);
            if (shift == 475) midValue.add(ExactScalar::fromPow2(-1127));
            const double intermediate = std::ldexp(w.amount, -600);
            const auto& ledger = w.run->ledger;
            EXPECT_TRUE(ledger[0].convIn.isZero());
            EXPECT_EQ(ledger[0].convOut.cmp(w.amount), 0);
            for (size_t i : {1u, 3u}) {
                EXPECT_EQ(ledger[i].convIn.cmp(intermediate), 0);
                EXPECT_EQ(ledger[i].convOut.cmp(intermediate), 0);
            }
            EXPECT_EQ(ledger[4].convIn.cmp(w.amount), 0);
            EXPECT_TRUE(ledger[4].convOut.isZero());
            EXPECT_EQ(w.run->ledger[2].convIn.cmp(midValue), 0);
            EXPECT_EQ(w.run->ledger[2].convOut.cmp(midValue), 0);
            EXPECT_EQ(w.outSteps, 1);
            EXPECT_EQ(w.delivered, w.amount);
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        }
    }

    // 8.5a (T2-R5-M2). Amplify a sub-grid pipe debit by its reciprocal.
    {
        ConformanceGraph w(3);
        w.convert(0, 1, 0x1p600);
        w.convert(1, 2, 0x1p500);
        const auto in = w.node();
        w.edge(in, w.sink(2), 1.0, 0x1p-600);
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step(0x1p-500));
        const auto debit = ExactScalar::fromPow2(-1100);
        EXPECT_EQ(w.run->ledger[0].convOut.cmp(debit), 0);
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(0x1p-500), 0);
        EXPECT_EQ(w.run->ledger[1].convOut.cmp(0x1p-500), 0);
        EXPECT_EQ(w.run->ledger[2].convIn.cmp(1.0), 0);
        ExactScalar retained(1.0);
        retained.sub(debit);
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(retained), 0);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 1.0);
    }

    // 8.5b. A terminal OUT(NONE) publishes the nearest representable value.
    {
        ConformanceGraph w;
        const auto in = w.node(), terminal = w.node();
        w.edge(in, terminal, 1.0, tiny);
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step(0x1.0000000000001p-1));
        auto debit = ExactScalar::fromPow2(-1075);
        debit.add(ExactScalar::fromPow2(-1127));
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(debit), 0);
        EXPECT_EQ(w.spillSteps, 1);
        EXPECT_EQ(w.spill, tiny);
        EXPECT_EQ(w.handles.size(), 2u);
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        ExactScalar remaining(tiny);
        remaining.sub(debit);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(remaining), 0);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{0x1.0000000000001p-1, kInf}},
                        OGMR_CLOSE_REASON_BY_WORLD, tiny);
        w.expectSpill(w.m[0], 0x1.0000000000001p-1, tiny, false);
    }

    // 8.6 (T2-R5-M3, T3-R5-M7). IN publishes a lower bound even when
    // round-to-nearest would admit a whole threshold or an extra subnormal.
    struct Cap { double bandwidth, dt, expected; };
    for (auto cap : {Cap{tiny, 0x1.0000000000001p-1, 0.0},
                     Cap{aboveOne, 1.0 - 0x1p-52, belowOne},
                     Cap{0x1p-800, 0x1.8p-275, 0.0},
                     Cap{0x1p-1022, 0x1.8p-52, tiny},
                     Cap{0x1p-800, 0x1p-274, tiny}}) {
        SCOPED_TRACE(cap.dt);
        ConformanceGraph w;
        const auto lif = w.node(0, 1.0);
        w.edge(lif, w.sink());
        w.inB = cap.bandwidth;
        w.supplyBudget = true;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(cap.dt));
        EXPECT_EQ(w.inSteps, 1);
        EXPECT_EQ(w.inBudget, cap.expected);
        EXPECT_EQ(w.events(OGMR_CHANNEL_DIRECTION_IN, 0).size(), 3u);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{cap.dt, cap.expected}}, OGMR_CLOSE_REASON_BY_WORLD, kInf);
        if (cap.expected > 0.0) w.expectSpill(w.m[0], 0.0, cap.expected);
        EXPECT_EQ(w.handles.size(), cap.expected > 0.0 ? 2u : 1u);
        EXPECT_EQ(w.run->ledger[0].inflow.cmp(cap.expected), 0);
        EXPECT_EQ(w.outSteps, 0);
        EXPECT_EQ(w.diagnostics, 0);
    }
    EXPECT_EQ((ScaledPos{false, 0.75, -1074}.toDouble()), tiny);
    EXPECT_EQ((ScaledPos{false, 0.5, -1074}.toDouble()), 0.0);
    EXPECT_EQ((ScaledPos{false, 0.75, -1073}.toDouble()), 2 * tiny);
    EXPECT_EQ((ScaledPos{false, belowOne, -1022}.toDouble()), 0x1p-1022);

    // 8.7a/c. Escape an indirect cycle or reach the LIF in a closed one.
    for (bool closed : {false, true}) {
        SCOPED_TRACE(closed);
        ConformanceGraph w(2);
        w.convert(0, 1, 0x1p-14);
        const auto in = w.node(), a = w.node(1), b = w.node(1);
        const auto target = closed ? w.node(1, 1.0) : w.sink(1);
        w.edge(in, a);
        w.edge(a, a, 0.75);
        w.edge(a, b, 0.25);
        w.edge(b, a, 0.5);
        w.edge(b, target, 0.5);
        if (closed) w.edge(target, a);
        w.amount = tiny;
        if (closed) {
            // Rule 4 rejects an exactly lossless instantaneous component.
            // Lower its contractive counterpart, then exercise the routing
            // algorithm on the closed core graph before creating the run.
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(w.pb, &w.graph), OGMR_STATUS_VALIDATION_FAILED);
            ASSERT_EQ(w.graph, nullptr);
            w.pb->edges.back().weight = 0.5;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(w.pb, &w.graph), OGMR_STATUS_OK);
            w.graph->edges.back().weight = 1.0;
            using ogmr::detail::CoreVec;
            CoreVec<CoreVec<uint32_t>> incoming(w.graph->alloc);
            for (uint32_t i = 0; i < w.graph->nCV; ++i) incoming.emplace_back(w.graph->alloc);
            for (const auto& edge : w.graph->edges) incoming[edge.toNode].push_back(edge.edgeId);
            w.graph->computeRoutingDistances(incoming);
            ASSERT_EQ(ogmrRunCreate(w.graph, &w.adapter, nullptr, &w.run), OGMR_STATUS_OK);
        } else {
            ASSERT_NO_FATAL_FAILURE(w.start());
        }
        EXPECT_EQ(w.graph->exitDist[a - 1], closed ? UINT32_MAX : 1u);
        EXPECT_EQ(w.graph->exitDist[b - 1], closed ? UINT32_MAX : 0u);
        if (closed) {
            EXPECT_EQ(w.graph->fallbackDist[a - 1], 2u);
            EXPECT_EQ(w.graph->fallbackDist[b - 1], 1u);
            EXPECT_EQ(w.graph->fallbackDist[target - 1], 0u);
        }
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(ExactScalar::smallestPositive()), 0);
        w.expectSpill(w.m[1], closed ? 0.0 : 1.0, 0.0);
        EXPECT_EQ(w.outSteps, closed ? 0 : 1);
        if (closed) {
            EXPECT_TRUE(w.run->nodeHasLocus[target - 1]);
            EXPECT_EQ(w.run->ledger[1].unhandled.cmp(ExactScalar::smallestPositive()), 0);
        } else {
            EXPECT_TRUE(w.sawGridUnit);
        }
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 8.7b and 8.8. Both ordinary and prestaged firing must route the
    // grid remainder toward the exit, even when it lies beyond a router.
    for (auto mode : {OGMR_STEP_MODE_FIXED, exact}) {
        for (bool indirect : {false, true}) {
            for (bool continuous : {false, true}) {
                SCOPED_TRACE(mode);
                SCOPED_TRACE(indirect);
                SCOPED_TRACE(continuous);
                ConformanceGraph w;
                const auto in = w.node(), lif = w.node(0, tiny), out = w.sink();
                w.edge(in, lif);
                w.edge(lif, lif, belowOne);
                if (indirect) {
                    const auto router = w.node();
                    w.edge(lif, router, 0x1p-53);
                    w.edge(router, lif, 0.5);
                    w.edge(router, out, 0.5);
                } else {
                    w.edge(lif, out, 0x1p-53);
                }
                w.inB = continuous ? tiny : kInf;
                w.amount = tiny;
                ASSERT_NO_FATAL_FAILURE(w.start(mode));
                EXPECT_EQ(w.graph->exitDist[lif - 1], indirect ? 1u : 0u);
                ASSERT_NO_FATAL_FAILURE(w.step());
                EXPECT_EQ(w.outSteps, 1);
                EXPECT_EQ(w.diagnostics, 0);
                ASSERT_EQ(w.run->outChannels.size(), 1u);
                EXPECT_TRUE(w.sawGridUnit);
                const double pulseDt = continuous && mode == exact ? 0.0 : 1.0;
                EXPECT_EQ(w.spillSteps, 2);
                EXPECT_EQ(w.events(OGMR_CHANNEL_DIRECTION_OUT, 0).size(), 6u);
                w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 2, {{pulseDt, 0.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
                w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 3, {{0.0, tiny}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
                EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
            }
        }
    }

    // 8.7d. The closed SCC must prefer a contractive conversion over
    // the higher-weight self-loop when all shares floor to zero.
    {
        ConformanceGraph w(3);
        w.convert(2, 0, 0x1p-14);
        w.convert(0, 1, 0.5);
        w.convert(1, 0, 1.0);
        const auto in = w.node(2), a = w.node(), b = w.node(1);
        w.edge(in, a);
        w.edge(a, a, 0.75);
        w.edge(a, b, 0.25);
        w.edge(b, a);
        w.otherAmount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        EXPECT_EQ(w.graph->exitDist[a - 1], UINT32_MAX);
        EXPECT_EQ(w.graph->contractDist[a - 1], 0u);
        ASSERT_NO_FATAL_FAILURE(w.step());
        // M0 receives one unit from M2 plus the half and quarter returned by M1.
        auto returned = ExactScalar::fromPow2(-1089);
        returned.add(ExactScalar::fromPow2(-1090));
        auto total = ExactScalar::smallestPositive();
        total.add(returned);
        EXPECT_EQ(w.run->ledger[0].convOut.cmp(total), 0);
        EXPECT_EQ(w.run->ledger[0].convIn.cmp(total), 0);
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(returned), 0);
        EXPECT_EQ(w.run->ledger[1].convOut.cmp(returned), 0);
        EXPECT_TRUE(w.run->ledger[0].unhandled.isZero());
        EXPECT_TRUE(w.run->ledger[1].unhandled.isZero());
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 8.9 (T3-R5-H3). With one activation per tick, the ready pulse
    // must be released before its pending continuous suffix.
    {
        ConformanceGraph w(1, 1u);
        const auto lif = w.node(0, 1.0);
        const auto sink = w.sink();
        w.edge(lif, sink);
        w.inB = w.amount = 2.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(1.0), 0);
        ASSERT_EQ(w.run->pendingTokens.size(), 1u);
        w.expectToken(0, lif, 1.0, 0.5, 0.5, true);
        w.expectLimit(1);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_TRUE(w.run->nodeAcc[lif - 1].isZero());
        ASSERT_EQ(w.run->pendingTokens.size(), 2u);
        w.expectToken(0, sink, 1.0, 1.0, 0.0, false);
        w.expectToken(1, lif, 1.0, 0.5, 0.5, true);
        w.expectLimit(2);
        for (int tick = 3; tick <= 8 && ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE; ++tick) {
            ASSERT_NO_FATAL_FAILURE(w.step());
        }
        EXPECT_EQ(w.inSteps, 1);
        EXPECT_EQ(w.delivered, 2.0);
        EXPECT_EQ(w.outSteps, 2);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 1, {{1.0, 1.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 2, {{1.0, 1.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(2.0), 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 8.10 (T3-R5-M1). The impulse makes A cross at t=1/2. Its half
    // pulse advances B's crossing from 7/8 to that same instant.
    for (bool shared : {false, true}) {
        ConformanceGraph w(2);
        w.convert(1, 0, 1.0);
        const auto impulse = w.node(1), stream = w.node(), parallel = shared ? stream : w.node();
        const auto a = w.node(0, 1.0), b = w.node(0, 0.875);
        w.edge(impulse, a);
        w.edge(stream, a, shared ? 1.0 / 3.0 : 0.5);
        w.edge(parallel, b, shared ? 2.0 / 3.0 : 1.0);
        w.edge(a, b, 0.5);
        w.edge(b, w.sink());
        w.otherAmount = 0.75;
        w.inB = w.amount = shared ? 1.5 : 1.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.inSteps, shared ? 2 : 3);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 0.875);
        expectWithinTwoUlps(w.outDt, 0.5);
    }
}

void runRound8_SubstepAndBounds() {
    using ogmr::detail::ExactScalar;
    using ogmr::detail::ScaledPos;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();
    constexpr double belowOne = 1.0 - 0x1p-53;
    constexpr double aboveOne = 1.0 + 0x1p-52;

    // 8.11a (T3-R5-M2). Locate the allocation boundary by the committed
    // accumulator and pending token, independent of allocator call order.
    {
        size_t sites = 0, interruptedFires = 0, preFire = 0;
        std::vector<ChannelEvent> baseline, complete;
        ExactScalar baselineCharge;
        uint32_t finalFuel = 0;
        for (size_t pass = 0; pass <= sites; ++pass) {
            SCOPED_TRACE(pass);
            ConformanceGraph w(2);
            w.convert(1, 0, 1.0);
            const auto impulse = w.node(1), continuous = w.node();
            const auto a = w.node(0, 1.0), b = w.node(0, 1.5, 1.0);
            w.edge(impulse, a);
            w.edge(continuous, b);
            w.edge(a, b);
            w.edge(b, w.sink());
            w.inB = 1.0;
            ASSERT_NO_FATAL_FAILURE(w.start(exact));
            const size_t before = w.memory.ops;
            if (pass) w.memory.failAt = before + pass - 1;
            const auto status = ogmrRunStep(w.run, 1.0);
            w.memory.failAt = std::numeric_limits<size_t>::max();
            const size_t calls = w.memory.ops - before;
            ASSERT_TRUE(w.run->isLedgerBalanced(0.0));
            if (pass == 0) {
                ASSERT_EQ(status, OGMR_STATUS_OK);
                sites = calls;
                baseline = w.trace;
                finalFuel = w.run->activeTickFuel;
                baselineCharge = w.run->nodeAcc[b - 1];
                EXPECT_LT(finalFuel, w.run->maxActivationsPerStep);
            } else {
                ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
                ASSERT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
                const auto& pending = w.run->pendingTokens;
                const uint32_t fuel = w.run->activeTickFuel;
                const bool interrupted = w.run->nodeAcc[a - 1].cmp(1.0) == 0;
                ASSERT_LE(w.trace.size(), baseline.size());
                EXPECT_TRUE(std::equal(w.trace.begin(), w.trace.end(), baseline.begin()));
                if (interrupted) {
                    ++interruptedFires;
                    ASSERT_EQ(pending.size(), 1u);
                    w.expectToken(0, b, 1.0, 1.0, 1.0, true);
                    EXPECT_EQ(w.run->nodeFireRemDt[a - 1], 1.0);
                    EXPECT_TRUE(w.run->nodeAcc[b - 1].isZero());
                    EXPECT_LT(fuel, w.run->maxActivationsPerStep);
                } else {
                    EXPECT_TRUE(w.run->nodeAcc[a - 1].isZero());
                    EXPECT_EQ(w.run->nodeFireRemDt[a - 1], -1.0);
                    if (fuel > finalFuel + 3u) {
                        ++preFire;
                        EXPECT_TRUE(w.run->nodeAcc[b - 1].isZero());
                        EXPECT_EQ(w.spillSteps, 0);
                    } else {
                        EXPECT_EQ(w.inSteps, 2);
                        EXPECT_LE(fuel, finalFuel + 2u);
                    }
                }
                ASSERT_NO_FATAL_FAILURE(w.step());
                if (interrupted) EXPECT_EQ(w.run->activeTickFuel + 3u, fuel);
                EXPECT_EQ(w.run->activeTickFuel, finalFuel);
                EXPECT_EQ(w.trace, baseline);
            }
            EXPECT_EQ(w.inSteps, 2);
            EXPECT_EQ(w.outOpens, 0);
            EXPECT_EQ(w.outSteps, 0);
            EXPECT_TRUE(w.run->nodeAcc[a - 1].isZero());
            EXPECT_EQ(w.run->nodeAcc[b - 1].cmp(baselineCharge), 0);
            EXPECT_NEAR(w.run->nodeAcc[b - 1].toDouble(), 1.0, 2e-15);
            EXPECT_EQ(w.diagnostics, 0);
            ASSERT_NO_FATAL_FAILURE(w.step(2048.0));
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
            if (!pass) complete = w.trace;
            EXPECT_EQ(w.trace, complete);
        }
        EXPECT_GT(preFire, 0u);
        EXPECT_GT(interruptedFires, 0u);
    }

    // 8.11b (T3-R5-M3). Prime both queues without allowing finite service,
    // interrupt after input processing and request a wake between attempts.
    for (double retryDt : {0.0, 0.5, 1.0}) {
        SCOPED_TRACE(retryDt);
        size_t sites = 0;
        size_t exercised = 0;
        for (size_t pass = 0; pass <= sites; ++pass) {
            SCOPED_TRACE(pass);
            ConformanceGraph w;
            const auto first = w.node(), second = w.node(), out = w.sink(), terminal = w.node();
            w.edge(first, out);
            w.edge(second, terminal, 1.0, 1.0);
            w.outB = 1.0;
            ASSERT_NO_FATAL_FAILURE(w.start(exact));
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            ASSERT_EQ(w.run->outChannels.size(), 1u);
            ASSERT_EQ(w.run->intBufs[0].q.cmp(1.0), 0);
            ASSERT_EQ(w.run->outChannels[0].q.cmp(1.0), 0);
            ASSERT_EQ(w.outSteps, 0);
            const size_t before = w.memory.ops;
            if (pass) w.memory.failAt = before + pass - 1;
            const auto status = ogmrRunStep(w.run, 1.0);
            w.memory.failAt = std::numeric_limits<size_t>::max();
            const size_t calls = w.memory.ops - before;
            ASSERT_TRUE(w.run->isLedgerBalanced(0.0));
            if (!pass) {
                ASSERT_EQ(status, OGMR_STATUS_OK);
                sites = calls;
                EXPECT_EQ(w.delivered, 1.0);
                EXPECT_EQ(w.spill, 1.0);
                continue;
            }
            ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
            ASSERT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
            ASSERT_TRUE(w.run->inputsStepped);
            ASSERT_EQ(w.outSteps, 0);
            ASSERT_EQ(w.run->outChannels[0].availDt, 1.0);
            ASSERT_EQ(w.run->outChannels[0].q.cmp(1.0), 0);
            const bool transferred = w.run->intBufs[0].q.isZero();
            if (transferred) {
                ASSERT_EQ(w.run->unhandledChs.size(), 1u);
                EXPECT_EQ(w.run->unhandledChs[0].pendingAmt.cmp(1.0), 0);
            } else {
                EXPECT_EQ(w.run->intBufs[0].availDt, 1.0);
                EXPECT_EQ(w.run->intBufs[0].q.cmp(1.0), 0);
            }
            ++exercised;
            ASSERT_EQ(ogmrChannelWake(w.run->outChannels[0].handle), OGMR_STATUS_OK);
            const size_t start = w.trace.size();
            ASSERT_NO_FATAL_FAILURE(w.step(retryDt));
            ASSERT_GT(w.trace.size(), start);
            const auto& wake = w.trace[start];
            EXPECT_EQ(wake.event, 'S');
            EXPECT_EQ(wake.conceptId, w.out);
            EXPECT_EQ(wake.dt, 0.0);
            EXPECT_EQ(wake.budget, 0.0);
            EXPECT_EQ(w.outSteps, retryDt == 0.0 ? 1 : 2);
            EXPECT_EQ(w.delivered, retryDt);
            EXPECT_EQ(w.spill, transferred ? 1.0 : retryDt);
            EXPECT_EQ(w.run->intBufs[0].q.cmp(transferred ? 0.0 : 1.0 - retryDt), 0);
            EXPECT_EQ(w.run->outChannels[0].q.cmp(1.0 - retryDt), 0);
            if (retryDt < 1.0) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0 - retryDt));
                EXPECT_EQ(w.outSteps, retryDt == 0.0 ? 2 : 3);
                EXPECT_EQ(w.delivered, 1.0);
                EXPECT_EQ(w.spill, 1.0);
            }
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_EQ(w.diagnostics, 0);
            constexpr auto inDir = OGMR_CHANNEL_DIRECTION_IN;
            constexpr auto outDir = OGMR_CHANNEL_DIRECTION_OUT;
            constexpr auto byWorld = OGMR_CLOSE_REASON_BY_WORLD;
            constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
            const auto m = w.m[0];
            std::vector<ChannelEvent> expected{
                {'O', 0, inDir, m, 0, 0, kInf, 0}, {'O', 1, inDir, m, 0, 0, 1, 0},
                {'S', 0, inDir, m, 0, 0, kInf, 0}, {'C', 0, inDir, m, 0, 0, 0, byWorld},
                {'S', 1, inDir, m, 0, 0, kInf, 0}, {'C', 1, inDir, m, 0, 0, 0, byWorld},
                {'O', 2, outDir, m, w.out, 0, kInf, 0}};
            const ChannelEvent openSpill{'O', 3, outDir, m, 0, 0, kInf, 0};
            if (transferred) expected.push_back(openSpill);
            expected.push_back({'S', 2, outDir, m, w.out, 0, 0, 0});
            if (!transferred) expected.push_back(openSpill);
            if (retryDt < 1.0) {
                if (retryDt > 0.0) expected.push_back({'S', 2, outDir, m, w.out, retryDt, retryDt, 0});
                if (transferred || retryDt > 0.0) {
                    expected.push_back({'S', 3, outDir, m, 0, retryDt, transferred ? 1.0 : retryDt, 0});
                }
            }
            const double lastDt = retryDt == 0.5 ? 0.5 : 1.0;
            expected.push_back({'S', 2, outDir, m, w.out, lastDt, lastDt, 0});
            expected.push_back({'C', 2, outDir, m, w.out, 0, 0, depleted});
            if (!transferred || retryDt == 1.0) expected.push_back({'S', 3, outDir, m, 0, lastDt, lastDt, 0});
            expected.push_back({'C', 3, outDir, m, 0, 0, 0, depleted});
            EXPECT_EQ(w.trace, expected);
        }
        EXPECT_GT(exercised, 0u);
        EXPECT_EQ(exercised, sites);
    }

    // 8.12 (T3-R5-M4). One full decay time constant remains on the suffix.
    ASSERT_NO_FATAL_FAILURE(checkShortSuffix(1.0, 0x1p60));

    // 8.13a (T3-R5-M5). A finite interval cannot reach the asymptote.
    for (auto mode : {OGMR_STEP_MODE_FIXED, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(2);
        w.convert(1, 0, 1.0);
        const auto prime = w.node(1), stream = w.node(), lif = w.node(0, 1.0, 1.0);
        w.edge(prime, lif);
        w.edge(stream, lif);
        w.edge(lif, w.sink());
        w.inB = 1.0;
        w.otherAmount = belowOne;
        w.amount = 0.875;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        ASSERT_EQ(w.run->nodeAcc[lif - 1].cmp(belowOne), 0);
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.step(0.875));
        EXPECT_EQ(w.inSteps, 2);
        EXPECT_EQ(w.outOpens, 0);
        EXPECT_EQ(w.outSteps, 0);
        ExactScalar deficit(1.0);
        deficit.sub(w.run->nodeAcc[lif - 1]);
        EXPECT_TRUE(deficit.isPositive());
        const double expected = 0x1p-53 * std::exp(-0.875);
        EXPECT_NEAR(deficit.toDouble(), expected, 2e-15 * expected);
        w.drainLeak(0.875, std::nextafter(0.875, 0.0), 1.0);
    }

    // 8.13b (T3-R5-M6). A rate of 1 + 2^-60 reaches threshold at
    // log(1 + 2^60). Separately projecting the sum to double loses the pulse.
    {
        ConformanceGraph w(2);
        w.convert(1, 0, 1.0);
        const auto first = w.node(), second = w.node(1), lif = w.node(0, 1.0, 1.0);
        w.edge(first, lif);
        w.edge(second, lif);
        w.edge(lif, w.sink());
        w.inB = 1.0;
        w.otherInB = 0x1p-60;
        w.supplyBudget = true;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(64.0));
        EXPECT_EQ(w.inSteps, 2);
        EXPECT_EQ(w.run->ledger[0].inflow.cmp(64.0), 0);
        EXPECT_EQ(w.run->ledger[0].convIn.cmp(0x1p-54), 0);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 1.0);
        const double expectedRem = 64.0 - std::log1p(0x1p60);
        const double remUlp = std::nextafter(expectedRem, kInf) - expectedRem;
        EXPECT_NEAR(w.outDt, expectedRem, 4 * remUlp);
    }

    // 8.14 (T3-R5-M8). The active duration rounds up to the whole tick.
    // The exact excess still supplies almost a unit to the finite REST edge.
    {
        ConformanceGraph w;
        w.delay = w.addConcept("delay");
        const auto in = w.node(), delay = w.node(0, 0.0, 0.0, w.delay);
        w.edge(in, delay);
        w.edge(delay, w.sink(), 1.0, 0x1p53, OGMR_EXIT_KIND_REST);
        w.delayB = belowOne;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(aboveOne));
        EXPECT_EQ(w.delaySteps, 1);
        EXPECT_EQ(w.delayBudget, 1.0);
        EXPECT_EQ(w.outSteps, 1);
        const double transfer = (1.0 - 0x1p-52) / belowOne;
        expectWithinTwoUlps(w.outDt, transfer * 0x1p-53);
        EXPECT_EQ(w.delivered, belowOne);
        EXPECT_EQ(w.delayDt, aboveOne);
        EXPECT_EQ(w.diagnostics, 0);
        ASSERT_EQ(w.handles.size(), 3u);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{aboveOne, kInf}}, OGMR_CLOSE_REASON_BY_WORLD, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.delay, 1, {{aboveOne, 1.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 2, {{belowOne * 0x1p-53, belowOne}}, -1, 0x1p53);
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(1.0 - transfer), 0);
    }

    // 8.15a (T2-R5-L2). Move both the sign and the high limbs.
    {
        ConformanceGraph w;
        const auto magnitude = ExactScalar::fromPow2(3700, w.ctx->alloc);
        ExactScalar negative(w.ctx->alloc);
        negative.sub(magnitude);
        ASSERT_TRUE(negative.hasExt());
        ASSERT_EQ(negative.sign(), -1);
        ExactScalar moved(std::move(negative));
        EXPECT_TRUE(negative.isZero());
        EXPECT_EQ(negative.sign(), 0);
        EXPECT_EQ(negative.cmp(0.0), 0);
        EXPECT_EQ(moved.sign(), -1);
        moved.add(magnitude);
        EXPECT_TRUE(moved.isZero());

        auto mixed = magnitude;
        mixed.add(1.0);
        mixed.add(ExactScalar::fromPow2(-1100, w.ctx->alloc));
        negative.sub(mixed);
        ExactScalar constructed(std::move(negative));
        EXPECT_TRUE(negative.isZero());
        auto checkMixed = [&](const ExactScalar& value) {
            EXPECT_TRUE(value.hasExt());
            EXPECT_EQ(value.sign(), -1);
            auto sum = value;
            sum.add(mixed);
            EXPECT_TRUE(sum.isZero());
        };
        checkMixed(constructed);
        auto populated = ExactScalar::fromPow2(3850, w.ctx->alloc);
        populated = std::move(constructed);
        EXPECT_TRUE(constructed.isZero());
        checkMixed(populated);
    }

    // 8.15b (T3-R5-L1). Count cumulative bytes as well as calls. Repeated
    // exact-size growth can be linear in calls yet quadratic in total bytes.
    {
        size_t smallerCalls = 0, smallerBytes = 0;
        for (size_t count : {500u, 1000u}) {
            SCOPED_TRACE(count);
            ConformanceGraph w;
            w.contacts = 1;
            const auto in = w.node(), matcher = w.sink(), target = w.node();
            w.edge(in, matcher);
            w.edge(matcher, target, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                world.record('S', *info, info->dTau, info->budget);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    if (world.outSteps) {
                        EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    }
                    return 1.0;
                }
                if (info->conceptId == world.out) {
                    ++world.outSteps;
                    for (size_t i = 0; i < world.contacts; ++i) {
                        const size_t payload = world.outSteps == 1 ? SIZE_MAX : i;
                        const auto status = ogmrStepContextAddMatch(sc, {&payload, sizeof(payload)}, 0x1p-10);
                        EXPECT_EQ(status, OGMR_STATUS_OK);
                        if (status == OGMR_STATUS_OK) ++world.accepted;
                    }
                }
                return 0.0;
            };
            ASSERT_NO_FATAL_FAILURE(w.start());
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            ASSERT_EQ(w.run->intBufs[0].pendingLoci.size(), 1u);
            ASSERT_EQ(w.run->intBufs[0].q.cmp(0x1p-10), 0);
            const auto originalEdge = w.run->intBufs[0].edgeId;
            w.contacts = count;
            const size_t before = w.memory.ops, bytesBefore = w.memory.totalBytes;
            ASSERT_EQ(ogmrRunStep(w.run, 0.0), OGMR_STATUS_OK);
            const size_t calls = w.memory.ops - before;
            const size_t bytes = w.memory.totalBytes - bytesBefore;
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            EXPECT_EQ(w.accepted, count + 1);
            EXPECT_EQ(w.outSteps, 2);
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            const auto& pipe = w.run->intBufs[0];
            EXPECT_EQ(pipe.edgeId, originalEdge);
            ASSERT_EQ(pipe.pendingLoci.size(), count + 1);
            for (size_t i = 0; i <= count; ++i) {
                const auto view = pipe.pendingLoci[i].locus.view();
                ASSERT_EQ(view.size, sizeof(size_t));
                size_t payload = 0;
                std::memcpy(&payload, view.data, sizeof(payload));
                EXPECT_EQ(payload, i == 0 ? SIZE_MAX : i - 1);
                EXPECT_EQ(pipe.pendingLoci[i].weight.toDouble(), 0x1p-10);
            }
            EXPECT_EQ(w.run->intBufs[0].q.cmp(static_cast<double>(count + 1) * 0x1p-10), 0);
            EXPECT_LT(w.memory.peakBytes, 16u * 1024u * 1024u);
            EXPECT_LT(calls, 16u * count);
            if (count == 500u) {
                smallerCalls = calls;
                smallerBytes = bytes;
            } else {
                EXPECT_GT(calls, smallerCalls);
                EXPECT_GT(bytes, smallerBytes);
                EXPECT_LE(4 * calls, 9 * smallerCalls);
                EXPECT_LE(4 * bytes, 9 * smallerBytes);
                ::testing::Test::RecordProperty("matchCalls", std::to_string(calls));
                ::testing::Test::RecordProperty("matchBytes", std::to_string(bytes));
                ::testing::Test::RecordProperty("matchPeak", std::to_string(w.memory.peakBytes));
            }
        }
    }

    // 8.15c. A six-hop conversion peaks at 2^3700 and leaves 2^2000 in
    // the second finite MATCH pipe. Exercise the normalized edge bound
    // directly on the core graph since public channel weights are <= 1.
    {
        ConformanceGraph w(7);
        for (size_t i = 1; i <= 6; ++i) {
            w.convert(i - 1, i, i <= 3 ? 0x1p900 : (i == 6 ? 0x1p-500 : 0x1p-600));
        }
        const auto prime = w.node(), small = w.node(6), matcher = w.sink(6);
        const auto largeEdgeTarget = w.node(6), smallEdgeTarget = w.node(6);
        w.edge(prime, matcher);
        w.edge(small, matcher);
        w.edge(matcher, largeEdgeTarget, 0.0, 1.0, OGMR_EXIT_KIND_MATCH);
        w.edge(matcher, smallEdgeTarget, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (info->measureId == world.m[0]) {
                    EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return 0x1p1000;
                }
                if (!world.accepted) return 0.0;
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return std::numeric_limits<double>::denorm_min();
            }
            if (info->conceptId != world.out) return 0.0;
            ++world.outSteps;
            if (world.outSteps == 1) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, {}, 1.0), OGMR_STATUS_OK);
                ++world.accepted;
            } else {
                EXPECT_EQ(info->budget, std::numeric_limits<double>::denorm_min());
                for (double gain : {std::numeric_limits<double>::max(), std::numeric_limits<double>::denorm_min()}) {
                    const auto status = ogmrStepContextAddMatch(sc, {&gain, sizeof(gain)}, gain);
                    EXPECT_EQ(status, OGMR_STATUS_OK);
                    if (status == OGMR_STATUS_OK) ++world.accepted;
                }
            }
            return 0.0;
        };
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        ASSERT_TRUE(w.run->ledger[3].convIn.hasExt());
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        ASSERT_EQ(w.run->intBufs[0].edgeId, 3u);
        const auto initial = ExactScalar::fromPow2(2000, w.run->alloc);
        ASSERT_EQ(w.run->intBufs[0].q.cmp(initial), 0);
        w.graph->edges[2].weight = std::numeric_limits<double>::max();
        w.graph->edges[3].weight = tiny;
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        EXPECT_EQ(w.outSteps, 2);
        EXPECT_EQ(w.accepted, 3u);
        ASSERT_EQ(w.run->intBufs.size(), 2u);
        ASSERT_EQ(w.diags.size(), 1u);
        ASSERT_EQ(w.handles.size(), 4u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_EQ(w.diags[0].reported, std::numeric_limits<double>::max());
        EXPECT_EQ(w.diags[0].clamped, 1.0);
        EXPECT_EQ(w.diags[0].channel, w.handles.back());
        // tiny / max rounds to (1 + 2^-52) * 2^-2098. Apply it once
        // for the small gain and once more for its small edge.
        auto smallPart = ExactScalar::fromPow2(-3172);
        smallPart.add(ExactScalar::fromPow2(-3224));
        auto twiceSmall = ExactScalar::fromPow2(-5270);
        twiceSmall.add(ExactScalar::fromPow2(-5321));
        auto smallQueue = initial;
        smallQueue.add(smallPart);
        smallQueue.add(twiceSmall);
        ExactScalar largeQueue(tiny);
        largeQueue.sub(smallPart);
        largeQueue.sub(twiceSmall);
        const auto& pipe = w.run->intBufs[0];
        const auto& large = w.run->intBufs[1];
        EXPECT_EQ(pipe.edgeId, 3u);
        EXPECT_EQ(pipe.targetNode, smallEdgeTarget - 1);
        EXPECT_EQ(pipe.q.cmp(smallQueue), 0);
        EXPECT_EQ(large.edgeId, 2u);
        EXPECT_EQ(large.targetNode, largeEdgeTarget - 1);
        EXPECT_EQ(large.q.cmp(largeQueue), 0);
        ASSERT_EQ(large.pendingLoci.size(), 2u);
        EXPECT_TRUE(pipe.q.hasExt());
        EXPECT_GT(pipe.q.cmp(initial), 0);
        ASSERT_EQ(pipe.pendingLoci.size(), 3u);
        EXPECT_EQ(pipe.pendingLoci[0].locus.view().size, 0u);
        EXPECT_EQ(pipe.pendingLoci[0].weight.mant, 0.5);
        EXPECT_EQ(pipe.pendingLoci[0].weight.exp2, 2001);
        auto checkContact = [](const ogmr::detail::WeightedLocus& entry, double gain, double mant, int exp) {
            const auto view = entry.locus.view();
            ASSERT_EQ(view.size, sizeof(double));
            EXPECT_EQ(std::memcmp(view.data, &gain, sizeof(gain)), 0);
            EXPECT_FALSE(entry.weight.isInf);
            EXPECT_EQ(entry.weight.mant, mant);
            EXPECT_EQ(entry.weight.exp2, exp);
        };
        const double maxGain = std::numeric_limits<double>::max();
        checkContact(large.pendingLoci[0], maxGain, 0.5, -1073);
        checkContact(large.pendingLoci[1], tiny, 0.5 + 0x1p-53, -3171);
        checkContact(pipe.pendingLoci[1], maxGain, 0.5 + 0x1p-53, -3171);
        checkContact(pipe.pendingLoci[2], tiny, 0.5 + 0x1p-52, -5269);
        const auto& last = pipe.pendingLoci[2].weight;
        EXPECT_EQ(last.exp2, -5269);
        EXPECT_GE(last.mant, 0.5);
        EXPECT_LT(last.mant, 1.0);
        EXPECT_EQ(w.run->ledger[6].inflow.cmp(tiny), 0);
        EXPECT_TRUE(w.run->ledger[6].unhandled.isZero());
    }

    // 8.16 (T1-R5-L1, L3, L4). The upstream supply limits the topology
    // bandwidth. A unit conversion cycle preserves it. A threshold outside
    // the active window cannot fire at the clamped endpoint.
    {
        ConformanceGraph w(2);
        w.convert(0, 1, 1.0);
        w.convert(1, 0, 1.0);
        const auto in = w.node(), router = w.node(1);
        w.edge(in, router, 1.0, 1.0);
        w.edge(router, w.sink(), 0.5, 10.0);
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        w.expectSpill(w.m[1], 1.0, 0.5);
        EXPECT_EQ(w.topoB, 0.5);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 0.5);
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(1.0), 0);
        EXPECT_EQ(w.run->ledger[0].convIn.cmp(0.5), 0);
        EXPECT_EQ(w.run->ledger[1].unhandled.cmp(0.5), 0);
    }
    {
        ConformanceGraph w;
        const auto lif = w.node(0, 2.0);
        w.edge(lif, w.sink());
        w.inB = 1.0;
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(1.0), 0);
        EXPECT_EQ(w.outOpens, 0);
        w.keepInputs = false;
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 2.0);
        EXPECT_EQ(w.outDt, 0.0);
        EXPECT_TRUE(w.events(OGMR_CHANNEL_DIRECTION_OUT, 0).empty());
    }

    // 8.17 (T1-R5-L2, L5). An immediate rejection reports the clamp
    // between open and close, then dispatches one terminal spill.
    {
        ConformanceGraph w;
        const auto in = w.node();
        w.edge(in, w.sink());
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->conceptId != world.out) return kInf;
            EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            return -1.0;
        };
        w.adapter.onDiagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            EXPECT_EQ(diag->code, OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED);
            EXPECT_EQ(diag->reported, -1.0);
            EXPECT_EQ(diag->clamped, 0.0);
            EXPECT_EQ(world.trace.size(), 4u);
            EXPECT_EQ(world.handles.back(), diag->channel);
            ++world.diagnostics;
        };
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        std::string events;
        for (const auto& event : w.trace) events += event.event;
        ASSERT_EQ(events, "OSCOCOSC");
        EXPECT_EQ(w.trace[3].conceptId, w.out);
        EXPECT_EQ(w.trace[4].ordinal, w.trace[3].ordinal);
        EXPECT_EQ(w.trace[4].reason, OGMR_CLOSE_REASON_BY_WORLD);
        EXPECT_EQ(w.diagnostics, 1);
        EXPECT_EQ(w.outSteps, 0);
        EXPECT_EQ(w.spillSteps, 1);
        EXPECT_EQ(w.spill, 1.0);
        ASSERT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, kInf}}, OGMR_CLOSE_REASON_BY_WORLD, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 1, {}, OGMR_CLOSE_REASON_BY_WORLD, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 2, {{1.0, 1.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        const auto before = w.trace;
        EXPECT_EQ(ogmrRunStep(w.run, -1.0), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrChannelWake(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrRunStep(w.run, 0.0), OGMR_STATUS_INVALID_STATE);
        EXPECT_EQ(ogmrChannelWake(w.handles.front()), OGMR_STATUS_INVALID_STATE);
        EXPECT_EQ(w.trace, before);
        EXPECT_EQ(w.diagnostics, 1);
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }

    // 8.18 (T2-R5-L1, L3, L4). Exercise index and count limits without
    // allocating billions of edges or a half-gigabyte significand.
    {
        using ogmr::detail::ExactPosRat;
        using ogmr::detail::checkedWordCount;
        ConformanceGraph w;
        const auto in = w.node(), out = w.sink();
        w.edge(in, out, 0.0);
        OgmrPattern pattern = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuild(w.pb, &pattern), OGMR_STATUS_OK);
        const OgmrChannelDesc extra{in, out, OGMR_EXIT_KIND_NONE, 0.5, 1.0};
        w.pb->edgeLimit = 1;
        const auto* edge = w.pb->edges.data();
        EXPECT_EQ(ogmrPatternBuilderAddChannel(w.pb, &extra), OGMR_STATUS_OUT_OF_MEMORY);
        ASSERT_EQ(w.pb->edges.size(), 1u);
        EXPECT_EQ(w.pb->edges.data(), edge);
        EXPECT_EQ(w.pb->edges[0].weight, 0.0);
        w.pb->edgeLimit = UINT32_MAX;
        EXPECT_EQ(ogmrPatternBuilderAddChannel(w.pb, &extra), OGMR_STATUS_OK);

        OgmrCompositionBuilder cb = nullptr;
        ASSERT_EQ(ogmrCompositionBuilderCreate(w.lex, &cb), OGMR_STATUS_OK);
        OgmrInstanceId first = 0, second = 0;
        ASSERT_EQ(ogmrCompositionBuilderAddInstance(cb, pattern, &first), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrCompositionBuilderAddInstance(cb, pattern, &second), OGMR_STATUS_OK);
        OgmrWireDesc wire{first, in, OGMR_EXIT_KIND_NONE, second, out, 0.25, kInf};
        cb->edgeLimit = 1;
        ASSERT_EQ(ogmrCompositionBuilderAddWire(cb, &wire), OGMR_STATUS_OK);
        const auto* original = cb->wires.data();
        wire.weight = 0.5;
        EXPECT_EQ(ogmrCompositionBuilderAddWire(cb, &wire), OGMR_STATUS_OUT_OF_MEMORY);
        ASSERT_EQ(cb->wires.size(), 1u);
        EXPECT_EQ(cb->wires.data(), original);
        EXPECT_EQ(cb->wires[0].weight, 0.25);
        EXPECT_EQ(cb->instances.size(), 2u);
        cb->edgeLimit = UINT32_MAX;
        EXPECT_EQ(ogmrCompositionBuilderAddWire(cb, &wire), OGMR_STATUS_OK);
        ogmrCompositionBuilderRelease(cb);
        ogmrPatternRelease(pattern);
        EXPECT_TRUE(ogmr::detail::canAppendEdge(UINT32_MAX - 1u));
        EXPECT_FALSE(ogmr::detail::canAppendEdge(UINT32_MAX));
        constexpr uint64_t largeBit = (uint64_t{1} << 32) + 1036;
        const auto [word, bit] = ogmr::detail::BigUint::bitPosition(largeBit);
        EXPECT_EQ(word, 134217760u);
        EXPECT_EQ(bit, 12u);
        EXPECT_THROW(checkedWordCount(static_cast<uint64_t>(INT64_MAX / 32) + 1ull), std::bad_alloc);
        EXPECT_EQ(checkedWordCount(largeBit / 32), 134217760u);
        EXPECT_THROW(checkedWordCount(SIZE_MAX / sizeof(uint32_t) + 1ull), std::bad_alloc);
        auto low = ExactPosRat::one(w.ctx->alloc), high = ExactPosRat::one(w.ctx->alloc);
        low.exp2 = INT64_MIN;
        high.exp2 = INT64_MAX;
        EXPECT_LT(low.cmpOne(), 0);
        EXPECT_GT(high.cmpOne(), 0);
        EXPECT_LT(ExactPosRat::cmp(low, high), 0);
        EXPECT_GT(ExactPosRat::cmp(high, low), 0);
        EXPECT_THROW((void)ExactScalar::fromExactPosRatFloor(high), std::bad_alloc);
        high.exp2 = -1;
        EXPECT_GT(ExactPosRat::cmp(high, low), 0);
        low.exp2 = INT64_MAX;
        EXPECT_GT(ExactPosRat::cmp(low, high), 0);
    }
}

TEST(RuntimeConformance, Round8_AllRound5AuditCounterexamples) {
    ASSERT_NO_FATAL_FAILURE(runRound8_HorizonAndCycles());
    ASSERT_NO_FATAL_FAILURE(runRound8_SubstepAndBounds());
}

TEST(RuntimeConformance, Round9_AllRound6AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();
    constexpr double belowOne = 1.0 - 0x1p-53;
    constexpr double aboveOne = 1.0 + 0x1p-52;

    // 9.1 (T1-R6-H1). A thresholded concept must remember zero progress
    // across its lowered LIF and WorldOut nodes.
    for (auto mode : {exact, OGMR_STEP_MODE_FIXED}) {
        for (bool reject : {false, true}) {
            SCOPED_TRACE(mode);
            SCOPED_TRACE(reject);
            ConformanceGraph w(1, 12);
            const auto in = w.node(), target = w.node(0, 1.0, 0.0, w.out);
            w.edge(in, target);
            w.edge(target, target, 1.0, kInf, OGMR_EXIT_KIND_REST);
            w.rejectOut = reject;
            w.consumeZero = !reject;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step());
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_EQ(w.run->ledger[0].unhandled.cmp(1.0), 0);
            EXPECT_EQ(w.run->outChannels.size(), 1u);
            EXPECT_EQ(w.outOpens, 1);
            EXPECT_EQ(w.outSteps, reject ? 0 : 1);
            EXPECT_EQ(w.diagnostics, 0);
            w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, kInf}},
                            OGMR_CLOSE_REASON_BY_WORLD, kInf);
            if (reject) {
                w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 1, {},
                                OGMR_CLOSE_REASON_BY_WORLD, kInf);
            } else {
                w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 1, {{1.0, 1.0}},
                                OGMR_CLOSE_REASON_DEPLETED, kInf);
            }
            w.expectSpill(w.m[0], 1.0, 1.0);
            ASSERT_EQ(w.trace.size(), reject ? 8u : 9u);
            EXPECT_EQ(w.trace[w.trace.size() - 3].ordinal, 2u);
            if (reject) {
                EXPECT_EQ(w.trace[4].event, 'C');
                EXPECT_EQ(w.trace[4].reason, OGMR_CLOSE_REASON_BY_WORLD);
                EXPECT_EQ(w.trace[5].event, 'O');
            }
        }
    }

    // 9.2 (T1-R6-M1). Pending upstream FLOW contributes to the first
    // crossing regardless of the order in which the three edges were added.
    for (bool reverse : {false, true}) {
        ConformanceGraph w;
        const auto in = w.node(), upstream = w.sink(), a = w.node(0, 0.75), b = w.node(0, 2.0);
        const auto sink = w.sink();
        w.edge(in, reverse ? b : upstream, 1.0 / 3.0);
        w.edge(in, a, 1.0 / 3.0);
        w.edge(in, reverse ? upstream : b, 1.0 / 3.0);
        w.edge(upstream, a, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(a, sink, 1.0, 1.0);
        w.amount = w.inB = 3.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.outSteps, 2);
        std::vector<double> durations;
        for (const auto& e : w.events(OGMR_CHANNEL_DIRECTION_OUT, w.out)) {
            if (e.event == 'S') durations.push_back(e.dt);
        }
        EXPECT_EQ(durations, (std::vector<double>{1.0, 0.625}));
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.625), 0);
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(0.875), 0);
    }

    // 9.3 (T1-R6-M2). Relaying a FLOW preserves the depleted prefix.
    for (double bandwidth : {kInf, 3.0}) {
        for (bool split : {false, true}) {
            ConformanceGraph w;
            w.delay = w.addConcept("delay");
            w.relay = w.addConcept("relay");
            const auto in = w.node(), delay = w.node(0, 0, 0, w.delay);
            const auto relay = w.node(0, 0, 0, w.relay), lif = w.node(0, 0.75);
            w.edge(in, delay);
            w.edge(delay, relay, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
            w.edge(relay, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
            w.edge(lif, w.sink());
            w.outB = w.delayB = 2.0;
            w.relayB = bandwidth;
            ASSERT_NO_FATAL_FAILURE(w.start(exact));
            ASSERT_NO_FATAL_FAILURE(w.step(split ? 0.5 : 1.0));
            if (split) {
                ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            }
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.delay, 1, {{0.5, 0.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.relay, 2, {{0.5, 0.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
            EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.75), 0);
            EXPECT_EQ(w.delivered, 0.75);
            EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        }
    }

    // 9.4 (T1-R6-M3). The pulse arriving at the endpoint cannot use
    // capacity from the preceding half of the tick.
    for (bool split : {false, true}) {
        ConformanceGraph w;
        const auto a = w.node(0, 0.5), b = w.node(0, 0.75);
        w.edge(a, b, 1.0, 2.0);
        w.edge(b, w.sink());
        w.inB = 1.0;
        w.supplyBudget = w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(split ? 0.5 : 1.0));
        if (split) {
            ASSERT_NO_FATAL_FAILURE(w.step(0.25));
            ASSERT_NO_FATAL_FAILURE(w.step(0.25));
        }
        EXPECT_EQ(w.outSteps, 0);
        EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(0.5), 0);
        EXPECT_EQ(w.run->nodeAcc[b - 1].cmp(0.5), 0);
        EXPECT_EQ(w.run->physicalHeldExact(0).cmp(1.0), 0);
    }

    // 9.5 (T1-R6-M5). Dust becomes terminal when the source closes.
    {
        ConformanceGraph w(1, 128, 0.1);
        w.node(0, 1.0, 1.0);
        w.inB = 1.0;
        w.keepInputs = true;
        w.amount = 0.2;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_GT(w.run->nodeAcc[0].cmp(0.1), 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
        const double leak1 = 0x1.2d5de91bd8c2dp-4;
        const double leak2 = 0x1.176586535b4cbp-3;
        EXPECT_EQ(leak1, 0.2 * std::exp(-1.0));
        expectWithinTwoUlps(leak2, 0.21 - 0.2 * std::exp(-1.0));
        w.expectSpill(w.m[0], 1.0, leak1, false);
        w.amount = 0.01;
        w.keepInputs = false;
        ASSERT_NO_FATAL_FAILURE(w.step());
        ExactScalar total(0.2);
        total.add(0.01);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(total), 0);
        EXPECT_TRUE(w.run->nodeAcc[0].isZero());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 O1 S1 S0 C0 S1 C1");
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, 1.0}, {1.0, 1.0}},
                        OGMR_CLOSE_REASON_BY_WORLD, kInf);
        // One persistent leak channel, one step in each tick.
        EXPECT_EQ(w.spillSteps, 2);
        ASSERT_EQ(w.handles.size(), 2u);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 1,
                        {{1.0, leak1}, {1.0, leak2}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
    }

    // 9.6 (T1-R6-M6). Isolated zero loops keep the same two entry nodes
    // while WL refinement sees two identical parallel self-loops.
    for (auto [reverse, isolated] : {std::pair{false, false}, {true, false}, {false, true}, {true, true}}) {
        size_t prevCalls = 0, prevBytes = 0;
        for (uint32_t n : {10u, 30u, 60u}) {
            SCOPED_TRACE(n);
            SCOPED_TRACE(reverse);
            SCOPED_TRACE(isolated);
            ConformanceGraph w;
            for (uint32_t i = 0; i < n; ++i) w.node();
            std::vector<OgmrChannelDesc> edges{{1, 3, OGMR_EXIT_KIND_NONE, 1, kInf},
                                               {2, 3, OGMR_EXIT_KIND_NONE, 1, kInf},
                                               {3, 3, OGMR_EXIT_KIND_NONE, 0.25, kInf},
                                               {3, 3, OGMR_EXIT_KIND_NONE, 0.25, kInf}};
            if (!isolated) {
                for (uint32_t i = 4; i <= n; ++i) edges.push_back({i, i, OGMR_EXIT_KIND_NONE, 0, kInf});
            }
            if (reverse) std::reverse(edges.begin(), edges.end());
            for (const auto& e : edges) {
                ASSERT_EQ(ogmrPatternBuilderAddChannel(w.pb, &e), OGMR_STATUS_OK);
            }
            const size_t before = w.memory.ops, bytesBefore = w.memory.totalBytes;
            const auto begin = std::chrono::steady_clock::now();
            ASSERT_NO_FATAL_FAILURE(w.start());
            const auto elapsed = std::chrono::steady_clock::now() - begin;
            EXPECT_LT(std::chrono::duration<double>(elapsed).count(), 0.5);
            const size_t calls = w.memory.ops - before, bytes = w.memory.totalBytes - bytesBefore;
            if (prevCalls) {
                const size_t scale = n == 30 ? 3u : 2u;
                EXPECT_LE(4 * calls, 5 * scale * prevCalls);
                EXPECT_LE(4 * bytes, 5 * scale * prevBytes);
            }
            prevCalls = calls;
            prevBytes = bytes;
            ASSERT_EQ(w.graph->inEntries.size(), isolated ? n - 1 : 2u);
            const size_t offset = isolated ? n - 3 : 0;
            for (size_t i = 0; i < offset; ++i) EXPECT_EQ(w.graph->inEntries[i].targetNode, i + 3);
            EXPECT_EQ(w.graph->inEntries[offset].targetNode, 0u);
            EXPECT_EQ(w.graph->inEntries[offset + 1].targetNode, 1u);
        }
    }

    // 9.7 (T2-R6-H1) is exercised by CApiTcb.Round9_BuilderAllocatorReentrancy.

    // 9.8a (T2-R6-M1). One grid unit cannot split. The shorter lossless
    // cycle must yield to a route with a strictly contracting conversion.
    {
        ConformanceGraph w(4);
        w.convert(0, 1, 1.0);
        w.convert(1, 0, 1.0);
        w.convert(0, 2, 0.5);
        w.convert(2, 3, 1.0);
        w.convert(3, 0, 1.0);
        const auto in = w.node(), u = w.node(), v = w.node(1), sink = w.node(2), x = w.node(3);
        w.edge(in, u, 0x1p-14);
        w.edge(u, v, 0.75);
        w.edge(v, u);
        w.edge(u, sink, 0.25);
        w.edge(sink, x);
        w.edge(x, u);
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        EXPECT_EQ(w.graph->contractDist[u - 1], 0u);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_TRUE(w.run->ledger[1].convIn.isZero());
        // X -> U reaches the ten-hop boundary on the third lap.
        auto returned = ExactScalar::fromPow2(-1089);
        returned.add(ExactScalar::fromPow2(-1090));
        auto sent = ExactScalar::smallestPositive();
        sent.add(returned);
        auto contracted = returned;
        contracted.add(ExactScalar::fromPow2(-1091));
        EXPECT_EQ(w.run->ledger[0].convOut.cmp(sent), 0);
        EXPECT_EQ(w.run->ledger[0].convIn.cmp(returned), 0);
        for (size_t i : {2u, 3u}) {
            EXPECT_EQ(w.run->ledger[i].convIn.cmp(contracted), 0);
            EXPECT_EQ(w.run->ledger[i].convOut.cmp(contracted), 0);
        }
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 9.8b,d (T3-R6-H1). Both contraction and finite delay outrank
    // immediate LIF fallback. All routes are lowered by the public builder.
    for (bool finite : {false, true}) {
        ConformanceGraph w(finite ? 1 : 2);
        if (!finite) {
            w.convert(0, 1, 0.5);
            w.convert(1, 0, 1.0);
        }
        const auto in = w.node(), a = w.node(0, tiny), b = w.node(0, tiny);
        const auto c = w.node(), d = w.node(finite ? 0 : 1);
        w.edge(in, a);
        w.edge(a, b, belowOne);
        w.edge(b, a);
        w.edge(a, c, 0x1p-53);
        w.edge(c, d, 1.0, finite ? 1.0 : kInf);
        w.edge(d, a);
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        const auto viaB = w.graph->edgeExitDist(a - 1, w.graph->edges[1]);
        const auto viaC = w.graph->edgeExitDist(a - 1, w.graph->edges[3]);
        EXPECT_LT(viaC, viaB);
        EXPECT_EQ(viaC[0], UINT32_MAX);
        EXPECT_EQ(viaB[0], UINT32_MAX);
        EXPECT_LT(viaB[3], viaC[3]);
        if (finite) {
            EXPECT_EQ(viaC[1], UINT32_MAX);
            EXPECT_EQ(viaB[1], UINT32_MAX);
            EXPECT_EQ(viaC[2], 1u);
            EXPECT_EQ(viaB[2], 3u);
        } else {
            EXPECT_EQ(viaC[1], 1u);
            EXPECT_EQ(viaB[1], 3u);
        }
        ASSERT_NO_FATAL_FAILURE(w.step(finite ? 0.0 : 1.0));
        w.expectOrder(finite ? "O0 S0 C0" : "O0 S0 C0 O1 S1 C1");
        if (!finite) w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 1, {{0.0, tiny}},
                                    OGMR_CLOSE_REASON_DEPLETED, kInf);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{finite ? 0.0 : 1.0, kInf}},
                        OGMR_CLOSE_REASON_BY_WORLD, kInf);
        EXPECT_EQ(w.diagnostics, 0);
        if (finite) {
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            EXPECT_EQ(w.run->intBufs[0].targetNode, d - 1);
            EXPECT_EQ(w.run->intBufs[0].q.cmp(ExactScalar::smallestPositive()), 0);
            ASSERT_NO_FATAL_FAILURE(w.step());
            w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2");
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 1, {{0.0, 0.0}},
                            OGMR_CLOSE_REASON_DEPLETED, kInf);
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 2, {{0.0, tiny}},
                            OGMR_CLOSE_REASON_DEPLETED, kInf);
            EXPECT_TRUE(w.run->intBufs[0].q.isZero());
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
            EXPECT_EQ(w.diagnostics, 0);
        } else {
            EXPECT_EQ(w.run->ledger[0].convOut.cmp(ExactScalar::smallestPositive()), 0);
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        }
    }

    // 9.8c (T3-R6-H2). A real exit outranks a finite self-loop.
    {
        ConformanceGraph w;
        const auto in = w.node(), r = w.node();
        w.edge(in, r, 0x1p-14);
        w.edge(r, r, belowOne, 1.0);
        w.edge(r, w.sink(), 0x1p-53);
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_TRUE(w.sawGridUnit);
        EXPECT_TRUE(w.run->intBufs.empty());
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 9.9a (T2-R6-M2). The unused REST return makes the component
    // cyclic without putting the forward conversion on a zero-time cycle.
    {
        ConformanceGraph w(5);
        w.convert(0, 1, 0x1p-600);
        w.convert(1, 2, 0x1p-489);
        w.convert(2, 3, 0x1p489);
        w.convert(3, 4, 0x1p600);
        w.convert(4, 3, 0x1p-600);
        w.convert(3, 2, 0x1p-489);
        const auto in = w.node(), mid = w.node(2), out = w.sink(4);
        w.edge(in, mid);
        w.edge(mid, out);
        w.edge(out, mid, 0.5, 1.0, OGMR_EXIT_KIND_REST);
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        const auto q = ExactScalar::fromPow2(-1089);
        EXPECT_EQ(w.run->ledger[2].convIn.cmp(q), 0);
        EXPECT_EQ(w.run->ledger[2].convOut.cmp(q), 0);
        EXPECT_TRUE(w.run->ledger[4].convOut.isZero());
        EXPECT_EQ(w.delivered, 1.0);
        EXPECT_EQ(w.outSteps, 1);
    }

    // 9.9b (T3-R6-H3). Loss and conversion debit share the same exact
    // intermediate amount, even below the ordinary cycle grid.
    {
        ConformanceGraph w(3);
        w.convert(0, 1, 0x1p-100);
        w.convert(1, 2, 0x1p100, 0.5);
        const auto in = w.node(), r = w.node(2);
        w.edge(in, r);
        w.edge(r, r, 0.5);
        w.amount = 0x1p-1000;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        auto& l = w.run->ledger[1];
        EXPECT_EQ(l.convIn.cmp(ExactScalar::fromPow2(-1100)), 0);
        EXPECT_EQ(l.convOut.cmp(ExactScalar::fromPow2(-1101)), 0);
        EXPECT_EQ(l.unhandled.cmp(ExactScalar::fromPow2(-1101)), 0);
        EXPECT_EQ(w.run->ledger[2].convIn.cmp(w.amount), 0);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, kInf}},
                        OGMR_CLOSE_REASON_BY_WORLD, kInf);
        // The conversion loss is observable even though its ABI budget rounds to zero.
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[1], OGMR_CONCEPT_ID_NONE, 1,
                        {{1.0, 0.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        // Thirty halvings and the remaining tail at the hop limit.
        for (int i = 1; i <= 31; ++i) {
            const double budget = std::ldexp(w.amount, -std::min(i, 30));
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[2], OGMR_CONCEPT_ID_NONE, i + 1,
                            {{1.0, budget}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        }
        EXPECT_EQ(w.spillSteps, 32);
        EXPECT_EQ(w.trace.size(), 99u);
        const auto saved = l;
        // Both sides must still agree below binary64 resolution, even when
        // every column is finite and non-negative.
        for (auto* column : {&l.inflow, &l.convIn, &l.convOut, &l.absorbed, &l.unhandled}) {
            column->add(ExactScalar::fromPow2(-1101));
            EXPECT_FALSE(w.run->isLedgerBalanced(0.0));
            l = saved;
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        }
        // Keep each side exactly zero while isolating a single negative column.
        for (auto* column : {&l.inflow, &l.convIn, &l.convOut, &l.absorbed, &l.unhandled}) {
            l = ogmr::detail::MeasureLedger(w.run->alloc);
            column->sub(1.0);
            if (column == &l.inflow) l.convIn.add(1.0);
            else if (column == &l.convIn) l.inflow.add(1.0);
            else if (column == &l.convOut) l.absorbed.add(1.0);
            else l.convOut.add(1.0);
            EXPECT_FALSE(w.run->isLedgerBalanced(0.0));
        }
        l = saved;
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }

    // 9.10a (T2-R6-M3). Only the exact complement of the FLOW sum
    // is available for publication to the channel.
    for (bool two : {false, true}) {
        ConformanceGraph w;
        const auto in = w.node(), out = w.sink(), end = w.node();
        w.edge(in, out);
        w.edge(out, end, belowOne, kInf, OGMR_EXIT_KIND_FLOW);
        if (two) w.edge(out, end, 0x1p-53 - 0x1p-106, kInf, OGMR_EXIT_KIND_FLOW);
        w.amount = 1.5;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, two ? 0x1.8p-106 : 0x1.8p-53);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 1, {{1.0, two ? 0x1.8p-106 : 0x1.8p-53}},
                        OGMR_CLOSE_REASON_DEPLETED, kInf);
        if (!two) {
            EXPECT_EQ(std::bit_cast<uint64_t>(w.delivered), 0x3ca8000000000000ull);
        }
    }

    // 9.10b,c (T3-R6-M6,M7). (1 + e)(1 - e) is strictly below one.
    for (bool pipe : {false, true}) {
        ConformanceGraph w(pipe ? 2 : 1);
        if (pipe) w.convert(0, 1, 1.0);
        const size_t m = pipe ? 1 : 0;
        const auto in = w.node(), lif = w.node(m, 1.0);
        w.edge(in, lif, pipe ? 1.0 : 1.0 - 0x1p-52, pipe ? aboveOne : kInf);
        w.edge(lif, w.sink(m));
        w.amount = aboveOne;
        w.keepInputs = !pipe;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(pipe ? 1.0 - 0x1p-52 : 1.0));
        ExactScalar charge(1.0);
        charge.sub(ExactScalar::fromPow2(-104));
        EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(charge), 0);
        EXPECT_EQ(w.outSteps, 0);
        EXPECT_TRUE(w.run->ledger[m].absorbed.isZero());
        if (pipe) {
            EXPECT_EQ(w.run->ledger[0].convOut.cmp(charge), 0);
            EXPECT_EQ(w.run->ledger[1].convIn.cmp(charge), 0);
            ASSERT_NO_FATAL_FAILURE(w.step());
            EXPECT_EQ(w.outSteps, 1);
            EXPECT_EQ(w.delivered, 1.0);
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        }
    }

    // 9.11a (T3-R6-M1). D depletes after a very short prefix. U's
    // discrete pulse arrives at t = 3/4, after an idle interval.
    for (double gamma : {0.0, 1.0}) {
        ConformanceGraph w(2);
        w.convert(1, 0, 1.0);
        w.delay = w.addConcept("D");
        const auto in = w.node(), u = w.node(1, 0.375);
        const auto d = w.node(0, 0, 0, w.delay), lif = w.node(0, 1.0, gamma);
        w.edge(in, d);
        w.edge(d, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(u, lif);
        w.edge(lif, w.sink());
        w.amount = 1.625;
        w.delayB = std::ldexp(w.amount, 53);
        w.otherInB = w.otherAmount = 0.5;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.delayDt, 0x1p-53);
        EXPECT_EQ(w.diagnostics, 0);
        if (gamma == 0.0) {
            EXPECT_EQ(w.outSteps, 2);
            EXPECT_EQ(w.outDt, 0.25);
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 3, {{belowOne, 1.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
            w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 4, {{0.25, 1.0}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
            EXPECT_EQ(w.delivered, 2.0);
        } else {
            EXPECT_EQ(w.outSteps, 1);
            EXPECT_EQ(w.delivered, 1.0);
            const double expected = (0.625 * std::exp(-(0.75 - 0x1p-53)) + 0.375) * std::exp(-0.25);
            EXPECT_NEAR(w.run->nodeAcc[lif - 1].toDouble(), expected, 8 * 0x1p-53);
        }
    }

    // 9.11b (T3-R6-M2). A split of width 2^-60 has a suffix whose
    // start rounds back to 1. A failed commit must restore both originals.
    {
        size_t sites = 0, interrupted = 0;
        std::vector<std::pair<std::string, double>> baseline;
        std::string locus;
        for (size_t pass = 0; pass <= sites; ++pass) {
            SCOPED_TRACE(pass);
            ConformanceGraph w;
            const auto lif = w.node(0, 3.0);
            w.edge(lif, w.sink());
            w.inB = 0.0;
            w.adapter.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries,
                                     OgmrLocusSink) -> OgmrBool {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                EXPECT_EQ(count, 2u);
                for (uint32_t i = 0; i < count; ++i) {
                    world.merged.emplace_back(strFromView(entries[i].locus), entries[i].weight);
                }
                return OGMR_FALSE; // Exercise the deterministic maximum-weight fallback.
            };
            ASSERT_NO_FATAL_FAILURE(w.start(exact));
            for (double span : {0x1p-60, 1.0}) {
                ogmr::detail::RuntimeToken tok(w.run->alloc);
                tok.targetNode = lif - 1;
                tok.amount.set(1.0);
                tok.refScale.set(1.0);
                tok.remDt = 1.0;
                tok.spanDt = span;
                tok.isContinuous = true;
                tok.locus.assign(bvStr(span == 1.0 ? "long" : "short"));
                w.run->pendingTokens.push_back(std::move(tok));
                w.run->ledger[0].inflow.add(1.0);
            }
            const size_t before = w.memory.ops;
            if (pass) w.memory.failAt = before + pass - 1;
            const auto status = ogmrRunStep(w.run, 1.0);
            w.memory.failAt = SIZE_MAX;
            const auto calls = w.memory.ops - before;
            ASSERT_TRUE(w.run->isLedgerBalanced(0.0));
            if (pass == 0) {
                ASSERT_EQ(status, OGMR_STATUS_OK);
                sites = calls;
                baseline = w.merged;
                locus = strFromView(w.run->nodeLocus[lif - 1].view());
                EXPECT_EQ(locus, "short");
                ASSERT_EQ(baseline.size(), 4u);
                EXPECT_EQ(baseline[0], (std::pair<std::string, double>{"short", 1.0}));
                EXPECT_EQ(baseline[1], (std::pair<std::string, double>{"long", 0x1p-60}));
                // Both the existing 1 + 2^-60 and the suffix 1 - 2^-60 round to 1.
                EXPECT_EQ(baseline[2], (std::pair<std::string, double>{"short", 1.0}));
                EXPECT_EQ(baseline[3], (std::pair<std::string, double>{"long", 1.0}));
            } else {
                ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
                ASSERT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
                if (w.merged.empty()) {
                    ++interrupted;
                    ASSERT_EQ(w.run->pendingTokens.size(), 2u);
                    w.expectToken(0, lif, 1.0, 1.0, 0x1p-60, true);
                    w.expectToken(1, lif, 1.0, 1.0, 1.0, true);
                }
                ASSERT_NO_FATAL_FAILURE(w.step());
            }
            EXPECT_EQ(w.merged, baseline);
            EXPECT_EQ(strFromView(w.run->nodeLocus[lif - 1].view()), locus);
            EXPECT_EQ(w.run->ledger[0].unhandled.cmp(2.0), 0);
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        }
        EXPECT_GT(interrupted, 0u);
    }

    // 9.11c (T3-R6-M3). A committed router spill retains its amount
    // across OOM but its callback window is clamped by the shorter retry.
    {
        size_t sites = 0, pending = 0;
        for (size_t pass = 0; pass <= sites; ++pass) {
            ConformanceGraph w;
            const auto in = w.node();
            w.edge(in, w.sink(), 0.5);
            w.inB = 1.0;
            ASSERT_NO_FATAL_FAILURE(w.start(exact));
            const size_t before = w.memory.ops;
            if (pass) w.memory.failAt = before + pass - 1;
            const auto status = ogmrRunStep(w.run, 1.0);
            w.memory.failAt = SIZE_MAX;
            const auto calls = w.memory.ops - before;
            ASSERT_TRUE(w.run->isLedgerBalanced(0.0));
            if (!pass) {
                ASSERT_EQ(status, OGMR_STATUS_OK);
                sites = calls;
                w.expectSpill(w.m[0], 1.0, 0.5);
            } else {
                ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
                ASSERT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
                const bool committed = !w.run->unhandledChs.empty() && !w.spillSteps;
                if (committed) {
                    ++pending;
                    EXPECT_EQ(w.run->unhandledChs[0].pendingDt, 1.0);
                    EXPECT_EQ(w.run->unhandledChs[0].pendingAmt.cmp(0.5), 0);
                }
                ASSERT_NO_FATAL_FAILURE(w.step(committed ? 0.0 : 1.0));
                w.expectSpill(w.m[0], committed ? 0.0 : 1.0, 0.5);
            }
            EXPECT_EQ(w.delivered, 0.5);
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        }
        EXPECT_GT(pending, 0u);
    }

    // 9.11d (T3-R6-M4). Rounding the combined input to one before
    // applying the intermediate-duration leaky gain would fire early.
    {
        ConformanceGraph w(2);
        w.convert(1, 0, 1.0);
        constexpr double theta = 0.7869386805747332;
        const auto a = w.node(), b = w.node(1), lif = w.node(0, theta, 1.0);
        w.edge(a, lif);
        w.edge(b, lif);
        w.edge(lif, w.sink());
        w.inB = w.otherInB = 2.0;
        w.amount = belowOne;
        w.otherAmount = 0x1p-54;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        EXPECT_EQ(w.outSteps, 0);
        EXPECT_LT(w.run->nodeAcc[lif - 1].cmp(theta), 0);
        EXPECT_GT(w.run->nodeAcc[lif - 1].cmp(std::nextafter(theta, 0.0)), 0);
    }

    // 9.11e (T3-R6-M5). The exact steady state is just above threshold.
    // 2^46 mod 3 is one, so 193/192 rounds down to its binary64 floor.
    for (bool rational : {false, true}) {
        ConformanceGraph w;
        const double dt = rational ? 64.0 : 128.0 * (1.0 - 0x1p-52);
        const double theta = rational ? 193.0 / 192.0 : 1.0;
        const auto lif = w.node(0, theta, rational ? 3.0 : aboveOne);
        w.edge(lif, w.sink());
        w.inB = rational ? 4.0 : 2.0;
        w.amount = rational ? 193.0 : 128.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(dt));
        EXPECT_GT(w.outSteps, 0);
        EXPECT_EQ(w.diagnostics, 0);
        if (rational) {
            EXPECT_EQ(w.outSteps, 5);
            EXPECT_EQ(w.delivered, 5.0 * theta);
        } else {
            EXPECT_EQ(w.outSteps, 1);
            EXPECT_NEAR(w.outDt, dt - 72.08730677823429, 1e-12);
            EXPECT_EQ(w.delivered, 1.0);
        }
    }

    // 9.12 (T2-R6-L1..L6,L8). Arithmetic boundaries, allocation
    // rollback, and aliases whose original storage is about to disappear.
    {
        using namespace ogmr::detail;
        ConformanceGraph w;
        const auto alloc = w.ctx->alloc;
        auto big = [&](uint64_t n) { return BigUint::fromU64(alloc, n); };
        const ExactPosRat maxRatio(big(2), big(2), INT64_MAX);
        EXPECT_EQ(maxRatio.num, big(1));
        EXPECT_EQ(maxRatio.den, big(1));
        EXPECT_EQ(maxRatio.exp2, INT64_MAX);
        const ExactPosRat two(big(1), big(1), 1);
        EXPECT_THROW((void)ExactPosRat::mul(maxRatio, two), std::bad_alloc);
        const auto product = ScaledPos::mul({false, 0.5, INT64_MAX}, {false, 0.5, 1});
        EXPECT_FALSE(product.isInf);
        EXPECT_EQ(product.mant, 0.5);
        EXPECT_EQ(product.exp2, INT64_MAX);
        const auto quotient = ScaledPos::divPos({false, 0.5, INT64_MIN}, {false, 0.5, 1});
        EXPECT_FALSE(quotient.isInf);
        EXPECT_EQ(quotient.mant, 0.5);
        EXPECT_EQ(quotient.exp2, INT64_MIN);

        const ExactPosRat subGrid(big(1), big(1), -1089);
        const auto rounded = ExactScalar::fromExactPosRatRne(subGrid, -1089);
        EXPECT_TRUE(rounded.isPositive());
        EXPECT_EQ(rounded.cmp(ExactScalar::fromPow2(-1089)), 0);

        constexpr uint32_t limb = UINT32_MAX;
        auto value = BigUint::fromLimbs(alloc, &limb, 1);
        w.memory.failAt = w.memory.ops;
        EXPECT_THROW(value.addU64(1), std::bad_alloc);
        w.memory.failAt = SIZE_MAX;
        EXPECT_FALSE(value.isZero());
        EXPECT_EQ(value, big(UINT32_MAX));
        EXPECT_EQ(value.bitLength(), 32u);

        auto sticky = BigUint::pow2(alloc, 64);
        sticky.addU64(2049);
        const auto [mant, exponent] = sticky.toScaledDouble();
        EXPECT_EQ(mant, 0.5 + 0x1p-53);
        EXPECT_EQ(exponent, 65);

        CoreVec<uint32_t> vec(alloc);
        vec.reserve(1);
        vec.push_back(37u);
        ASSERT_EQ(vec.size(), vec.capacity());
        vec.insert(vec.begin(), vec[0]);
        ASSERT_EQ(vec.size(), 2u);
        EXPECT_EQ(vec[0], 37u);
        EXPECT_EQ(vec[1], 37u);

        struct Owner : RefCounted<Owner> {
            IntrusivePtr<Owner> child;
            explicit Owner(AllocState a) : RefCounted(a) {}
        };
        for (bool reset : {false, true}) {
            const auto before = w.memory.live;
            IntrusivePtr<Owner> p(alloc.create<Owner>(alloc));
            auto* child = alloc.create<Owner>(alloc);
            p->child.reset(child);
            if (reset) p.reset(p->child.get(), true);
            else p = p->child;
            ASSERT_EQ(p.get(), child);
            EXPECT_EQ(p->refCount.load(), 1u);
            EXPECT_EQ(w.memory.live, before + 1);
            p.reset();
            EXPECT_EQ(w.memory.live, before);
        }
        EXPECT_EQ(AllocState::normalizeAlign(SIZE_MAX), 0u);
        const auto calls = w.memory.ops;
        EXPECT_EQ(alloc.allocate(16, SIZE_MAX), nullptr);
        EXPECT_EQ(w.memory.ops, calls);
    }

    // 9.12 (T2-R6-L7). Parallel edges always sum to exactly one half.
    // The final half unit makes the same SCC lossless at every size.
    {
        size_t prevCalls = 0, prevBytes = 0;
        double prevTime = 0.0;
        for (size_t count : {256u, 1024u, 2048u}) {
            SCOPED_TRACE(count);
            double best = kInf;
            size_t calls = 0, bytes = 0;
            for (int trial = 0; trial < 3; ++trial) {
                ConformanceGraph w;
                const auto in = w.node(), a = w.node(), b = w.node();
                w.edge(in, a);
                const double weight = 0.5 / static_cast<double>(count);
                for (size_t i = 0; i < count; ++i) w.edge(a, b, weight);
                w.edge(b, a);
                const size_t before = w.memory.ops, bytesBefore = w.memory.totalBytes;
                const auto begin = std::chrono::steady_clock::now();
                ASSERT_EQ(ogmrPatternBuilderBuildGraph(w.pb, &w.graph), OGMR_STATUS_OK);
                const auto elapsed = std::chrono::steady_clock::now() - begin;
                best = std::min(best, std::chrono::duration<double>(elapsed).count());
                EXPECT_EQ(w.pb->edges.size(), count + 2);
                ASSERT_EQ(w.graph->edges.size(), 3u);
                const auto& exits = w.graph->outEdgeIndices[a - 1];
                ASSERT_EQ(exits.size(), 1u);
                const auto& merged = w.graph->edges[exits.front()];
                EXPECT_EQ(merged.fromNode, a - 1);
                EXPECT_EQ(merged.toNode, b - 1);
                EXPECT_EQ(merged.bandwidth, kInf);
                EXPECT_EQ(merged.weight.cmp(0.5), 0);
                calls = w.memory.ops - before;
                bytes = w.memory.totalBytes - bytesBefore;
                if (trial == 0) {
                    w.edge(a, b, 0.5);
                    OgmrGraph invalid = nullptr;
                    EXPECT_EQ(ogmrPatternBuilderBuildGraph(w.pb, &invalid), OGMR_STATUS_VALIDATION_FAILED);
                    EXPECT_EQ(invalid, nullptr);
                }
            }
            ASSERT_GT(best, 0.0);
            if (prevCalls) {
                const size_t scale = count == 1024 ? 4u : 2u;
                EXPECT_LE(4 * calls, 5 * scale * prevCalls);
                EXPECT_LE(4 * bytes, 5 * scale * prevBytes);
                EXPECT_LT(best, (scale == 4 ? 9.0 : 3.5) * prevTime);
            }
            prevCalls = calls;
            prevBytes = bytes;
            prevTime = best;
        }
    }

    // 9.12 (T3-R6-L1 / T4-FINAL-L2). Measure the AddMatch loop itself across
    // interleaved trials so transient OS/ASan bursts affect sizes symmetrically.
    // Doubling twice must stay well below the sixteenfold cost of scanning all earlier contacts.
    {
        constexpr size_t kSizes[3] = {1024u, 2048u, 4096u};
        size_t calls[3] = {0u, 0u, 0u};
        size_t bytes[3] = {0u, 0u, 0u};
        double best[3] = {kInf, kInf, kInf};
        for (int trial = 0; trial < 7; ++trial) {
            for (size_t si = 0; si < 3; ++si) {
                const size_t count = kSizes[si];
                SCOPED_TRACE(count);
                ConformanceGraph w;
                w.contacts = count;
                const auto in = w.node(), matcher = w.sink();
                w.edge(in, matcher);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<ConformanceGraph*>(ud);
                    world.record('S', *info, info->dTau, info->budget);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                        EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                        return 1.0;
                    }
                    if (info->conceptId == world.out) {
                        const auto begin = std::chrono::steady_clock::now();
                        for (size_t i = 0; i < world.contacts; ++i) {
                            if (ogmrStepContextAddMatch(sc, {}, 0.0) != OGMR_STATUS_OK) break;
                            ++world.accepted;
                        }
                        const auto elapsed = std::chrono::steady_clock::now() - begin;
                        world.matchSeconds = std::chrono::duration<double>(elapsed).count();
                    }
                    return info->budget;
                };
                ASSERT_NO_FATAL_FAILURE(w.start());
                const size_t before = w.memory.ops, bytesBefore = w.memory.totalBytes;
                ASSERT_NO_FATAL_FAILURE(w.step());
                EXPECT_EQ(w.accepted, count);
                EXPECT_EQ(w.run->ledger[0].absorbed.cmp(1.0), 0);
                EXPECT_EQ(w.diagnostics, 0);
                calls[si] = w.memory.ops - before;
                bytes[si] = w.memory.totalBytes - bytesBefore;
                best[si] = std::min(best[si], w.matchSeconds);
            }
        }
        for (size_t si = 0; si < 3; ++si) {
            SCOPED_TRACE(kSizes[si]);
            ASSERT_GT(best[si], 0.0);
            if (si > 0) {
                EXPECT_LE(2 * calls[si], 5 * calls[si - 1]);
                EXPECT_LE(2 * bytes[si], 5 * bytes[si - 1]);
                EXPECT_LT(best[si], 3.5 * best[si - 1]);
            }
        }
        EXPECT_LT(best[2], 9.0 * best[0]);
        RecordProperty("zeroGainTimeRatio", std::to_string(best[2] / best[0]));
    }
}

TEST(RuntimeConformance, Round10_AllRound7AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto inDir = OGMR_CHANNEL_DIRECTION_IN;
    constexpr auto outDir = OGMR_CHANNEL_DIRECTION_OUT;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
    constexpr auto byWorld = OGMR_CLOSE_REASON_BY_WORLD;
    constexpr int open = -1;

    // The one-shot input feeds a two-unit-per-second FLOW for half a tick.
    auto expectSource = [&](const ConformanceGraph& w, int parts) {
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0 / parts, kInf}}, byWorld, kInf);
        if (parts == 4) {
            w.expectChannel(outDir, w.m[0], w.delay, 1, {{0.25, 0.0}, {0.25, 0.0}}, depleted, kInf);
        } else {
            w.expectChannel(outDir, w.m[0], w.delay, 1, {{0.5, 0.0}}, depleted, kInf);
        }
    };
    // 10.1 (T1-R7-H1). The fractional tail and rejected pulses must all
    // escape, even when the adapter accepts the open and consumes zero.
    for (auto mode : {OGMR_STEP_MODE_FIXED, exact}) {
        SCOPED_TRACE(mode);
        for (bool reject : {false, true}) {
            for (double amount : {1.5, 2.5}) {
                SCOPED_TRACE(amount);
                SCOPED_TRACE(reject);
                ConformanceGraph w(1, 24);
                const auto in = w.node(), target = w.node(0, 1.0, 0.0, w.out);
                w.edge(in, target);
                w.edge(target, target, 1.0, kInf, OGMR_EXIT_KIND_REST);
                w.rejectOut = reject;
                w.consumeZero = !reject;
                w.amount = amount;
                ASSERT_NO_FATAL_FAILURE(w.start(mode));
                for (int tick = 0; tick < 4 && ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE; ++tick) {
                    ASSERT_NO_FATAL_FAILURE(w.step());
                }
                EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
                EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
                EXPECT_EQ(w.run->ledger[0].unhandled.cmp(amount), 0);
                EXPECT_EQ(w.spill, amount);
                EXPECT_EQ(w.diagnostics, 0);
                const size_t pulses = amount == 1.5 ? 1u : 2u;
                const size_t attempts = pulses + 1;
                EXPECT_EQ(w.trace.size(), 3 + attempts * (reject ? 2 : 3) + (pulses + 1) * 3);
                w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf);
                // In FIXED the second whole pulse can open before either
                // spill. Immediate rejection returns its REST synchronously.
                const bool earlyRetry = pulses == 2 && !reject && mode == OGMR_STEP_MODE_FIXED;
                for (size_t i = 1; i <= attempts; ++i) {
                    const size_t ordinal = i == 3 && !earlyRetry ? 4u : i;
                    if (reject) w.expectChannel(outDir, w.m[0], w.out, ordinal, {}, byWorld, kInf);
                    else w.expectChannel(outDir, w.m[0], w.out, ordinal, {{1.0, 1.0}}, depleted, kInf);
                }
                w.expectChannel(outDir, w.m[0], 0, earlyRetry ? 4u : 3u, {{1.0, 1.0}}, depleted, kInf);
                if (pulses == 2) w.expectChannel(outDir, w.m[0], 0, 5, {{1.0, 1.0}}, depleted, kInf);
                w.expectChannel(outDir, w.m[0], 0, 2 * attempts, {{0.0, 0.5}}, depleted, kInf);
            }
        }

        ConformanceGraph w(1, 24);
        const auto in = w.node(), target = w.node(0, 1.0, 0.0, w.out);
        w.edge(in, target);
        w.edge(target, target, 0.4, kInf, OGMR_EXIT_KIND_REST);
        w.keepInputs = w.rejectOut = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
        EXPECT_EQ(w.run->nodeAcc[target - 1].cmp(0.4), 0);
        EXPECT_TRUE(w.run->nodeCleanAcc[target - 1].isZero());
        const auto& rejected = w.run->nodeZeroRejected[target - 1];
        ASSERT_EQ(rejected.size(), 1u);
        ASSERT_EQ(w.run->outChannels.size(), 1u);
        EXPECT_EQ(rejected[0], 3u);
        EXPECT_EQ(rejected[0], w.run->outChannels[0].nodeIdx);
        w.keepInputs = w.rejectOut = false;
        w.amount = 0.6;
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(1.0), 0);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(0.6), 0);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.spill, 0.6);
        w.expectOrder("O0 S0 O1 C1 O2 S2 C2 S0 C0 O3 S3 C3");
        EXPECT_EQ(w.trace.size(), 12u);
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}, {1.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 1, {}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], 0, 2, {{mode == exact ? 0.0 : 1.0, 0.6}}, depleted, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 3, {{1.0, 1.0}}, depleted, kInf);
    }

    // 10.2 (T1-R7-M1). A unit arriving over half a tick takes 2/3
    // of a tick to drain through the relay. The LIF fires at t = 1/2.
    for (int parts : {1, 2, 4}) {
        SCOPED_TRACE(parts);
        ConformanceGraph w;
        w.delay = w.addConcept("delay");
        w.relay = w.addConcept("relay");
        const auto in = w.node(), delay = w.node(0, 0, 0, w.delay);
        const auto relay = w.node(0, 0, 0, w.relay), lif = w.node(0, 0.75);
        w.edge(in, delay);
        w.edge(delay, relay, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(relay, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(lif, w.sink());
        w.delayB = w.outB = 2.0;
        w.relayB = 1.5;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        for (int i = 0; i < parts; ++i) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.0 / parts));
        }
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.75), 0);
        EXPECT_EQ(w.diagnostics, 0);
        expectSource(w, parts);
        if (parts == 1) {
            w.expectChannel(outDir, w.m[0], w.relay, 2, {{2.0 / 3.0, 0.0}}, depleted, kInf);
        } else if (parts == 2) {
            w.expectChannel(outDir, w.m[0], w.relay, 2, {{0.5, 0.0}, {1.0 / 6, 0.0}}, depleted, kInf);
        } else {
            w.expectChannel(outDir, w.m[0], w.relay, 2,
                            {{0.25, 0.0}, {0.25, 0.0}, {1.0 / 6, 0.0}}, depleted, kInf);
        }
        if (parts == 4) {
            w.expectChannel(outDir, w.m[0], w.out, 3, {{0.25, 0.5}, {0.125, 0.25}}, depleted, kInf);
        } else {
            w.expectChannel(outDir, w.m[0], w.out, 3, {{0.375, 0.75}}, depleted, kInf);
        }
        w.expectChannel(outDir, w.m[0], 0, 4, {{0.0, 0.25}}, depleted, kInf);
        EXPECT_EQ(w.handles.size(), 5u);
    }

    // 10.3 (T1-R7-M2, T3-R7-M1). The two half-unit pulses start at
    // t = 1/2 and 1. Only 1/4 of the second pulse is needed at rate 2.
    for (bool relay : {false, true}) {
        SCOPED_TRACE(relay);
        {
            ConformanceGraph w;
            w.relay = w.addConcept("relay");
            const auto a = w.node(0, 0.5), b = w.node(0, 0.75);
            if (relay) {
                const auto mid = w.node(0, 0, 0, w.relay);
                w.edge(a, mid, 1.0, 2.0);
                w.edge(mid, b, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
            } else {
                w.edge(a, b, 1.0, 2.0);
            }
            w.edge(b, w.sink());
            w.inB = 1.0;
            w.keepInputs = w.supplyBudget = true;
            ASSERT_NO_FATAL_FAILURE(w.start(exact));
            ASSERT_NO_FATAL_FAILURE(w.step(1.25));
            EXPECT_EQ(w.outDt, 0.125);
            EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.75), 0);
            EXPECT_EQ(w.diagnostics, 0);
            w.expectChannel(inDir, w.m[0], 0, 0, {{1.25, 1.25}}, open, 2.0);
            if (relay) w.expectChannel(outDir, w.m[0], w.relay, 1, {{0.5, 0.0}}, open, 2.0);
            w.expectChannel(outDir, w.m[0], w.out, relay ? 2 : 1, {{0.125, 0.75}}, depleted, kInf);
            EXPECT_EQ(w.handles.size(), relay ? 3u : 2u);
        }
        for (int parts : {1, 2, 4}) {
            SCOPED_TRACE(parts);
            ConformanceGraph w;
            w.relay = w.addConcept("relay");
            const auto a = w.node(0, 0.25), mid = w.node(0, 0, 0, relay ? w.relay : 0);
            const auto b = w.node(0, 0.5);
            w.edge(a, mid, 1.0, 2.0);
            w.edge(mid, b, 1.0, kInf, relay ? OGMR_EXIT_KIND_FLOW : OGMR_EXIT_KIND_NONE);
            w.edge(b, w.sink(), 1.0, 1.0);
            w.inB = 1.0;
            w.keepInputs = w.supplyBudget = true;
            ASSERT_NO_FATAL_FAILURE(w.start(exact));
            for (int i = 0; i < parts; ++i) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0 / parts));
            }
            EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.375), 0);
            ASSERT_EQ(w.run->intBufs.size(), 2u);
            EXPECT_EQ(w.run->intBufs[0].q.cmp(0.25), 0);
            EXPECT_EQ(w.run->intBufs[1].q.cmp(0.125), 0);
            EXPECT_EQ(w.diagnostics, 0);
            const size_t sink = relay ? 2u : 1u;
            EXPECT_EQ(w.handles.size(), sink + 1);
            if (parts == 1) {
                w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, 1.0}}, open, 2.0);
                if (relay) w.expectChannel(outDir, w.m[0], w.relay, 1, {{0.375, 0.0}}, open, 2.0);
            } else if (parts == 2) {
                w.expectChannel(inDir, w.m[0], 0, 0, {{0.5, 0.5}, {0.5, 0.5}}, open, 2.0);
                if (relay) w.expectChannel(outDir, w.m[0], w.relay, 1, {{0.125, 0.0}, {0.25, 0.0}}, open, 2.0);
            } else {
                w.expectChannel(inDir, w.m[0], 0, 0,
                                {{0.25, 0.25}, {0.25, 0.25}, {0.25, 0.25}, {0.25, 0.25}}, open, 2.0);
                if (relay) w.expectChannel(outDir, w.m[0], w.relay, 1,
                                           {{0.125, 0.0}, {0.125, 0.0}, {0.125, 0.0}}, open, 2.0);
            }
            if (parts == 4) {
                w.expectChannel(outDir, w.m[0], w.out, sink, {{0.125, 0.125}, {0.25, 0.25}}, open, 1.0);
            } else {
                w.expectChannel(outDir, w.m[0], w.out, sink, {{0.375, 0.375}}, open, 1.0);
            }
        }
    }

    // 10.4 (T1-R7-M3). All three exits preserve the half-tick input
    // window. At rate 2 the LIF crosses 3/4 at t = 3/8.
    for (auto kind : {OGMR_EXIT_KIND_FLOW, OGMR_EXIT_KIND_MATCH, OGMR_EXIT_KIND_REST}) {
        for (int parts : {1, 2, 4}) {
            SCOPED_TRACE(kind);
            SCOPED_TRACE(parts);
            ConformanceGraph w;
            w.delay = w.addConcept("delay");
            w.relay = w.addConcept("relay");
            const auto in = w.node(), delay = w.node(0, 0, 0, w.delay);
            const auto relay = w.node(0, 0, 0, w.relay), lif = w.node(0, 0.75);
            w.edge(in, delay);
            w.edge(delay, relay, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
            w.edge(relay, lif, 1.0, kInf, kind);
            w.edge(lif, w.sink(), 1.0, 1.0);
            w.delayB = 2.0;
            w.contacts = kind == OGMR_EXIT_KIND_MATCH ? 1u : 0u;
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                world.record('S', *info, info->dTau, info->budget);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return 1.0;
                }
                if (info->conceptId == world.relay && world.contacts) {
                    EXPECT_EQ(ogmrStepContextAddMatch(sc, info->locus, 1.0), OGMR_STATUS_OK);
                }
                return info->conceptId == world.out ? info->budget : 0.0;
            };
            ASSERT_NO_FATAL_FAILURE(w.start(exact));
            for (int i = 0; i < parts; ++i) {
                ASSERT_NO_FATAL_FAILURE(w.step(1.0 / parts));
            }
            EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.625), 0);
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            EXPECT_EQ(w.run->intBufs[0].q.cmp(0.125), 0);
            EXPECT_EQ(w.diagnostics, 0);
            expectSource(w, parts);
            EXPECT_EQ(w.handles.size(), 4u);
            const double offer = kind == OGMR_EXIT_KIND_FLOW ? 0.0 : 1.0;
            if (parts == 4) {
                w.expectChannel(outDir, w.m[0], w.relay, 2,
                                {{0.25, offer / 2}, {0.25, offer / 2}}, depleted, kInf);
                w.expectChannel(outDir, w.m[0], w.out, 3,
                                {{0.125, 0.125}, {0.25, 0.25}, {0.25, 0.25}}, open, 1.0);
            } else {
                w.expectChannel(outDir, w.m[0], w.relay, 2, {{0.5, offer}}, parts == 1 ? open : depleted, kInf);
                if (parts == 1) w.expectChannel(outDir, w.m[0], w.out, 3, {{0.625, 0.625}}, open, 1.0);
                else w.expectChannel(outDir, w.m[0], w.out, 3, {{0.125, 0.125}, {0.5, 0.5}}, open, 1.0);
            }
        }
    }

    // 10.5 (T1-R7-M4). The first twelve activations are routers.
    // Resumption must include upstream FLOW before firing the first LIF.
    for (bool rev : {false, true}) {
        SCOPED_TRACE(rev);
        ConformanceGraph w(1, 12);
        auto last = w.node();
        for (int i = 1; i < 12; ++i) {
            const auto next = w.node();
            w.edge(last, next);
            last = next;
        }
        const auto upstream = w.sink(), a = w.node(0, 0.75), b = w.node(0, 2.0);
        w.edge(last, rev ? b : upstream, 1.0 / 3.0);
        w.edge(last, a, 1.0 / 3.0);
        w.edge(last, rev ? upstream : b, 1.0 / 3.0);
        w.edge(upstream, a, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(a, w.sink(), 1.0, 1.0);
        w.inB = w.amount = 3.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        ASSERT_EQ(w.run->pendingTokens.size(), 3u);
        EXPECT_EQ(w.outSteps, 0);
        w.expectLimit(1);
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, 3.0}}, byWorld, kInf);
        // The three binary64 thirds leave a deficit of 3 * 2^-54.
        w.expectSpill(w.m[0], 1.0, 0x1.8p-53, false);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.625), 0);
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(0.875), 0);
        w.expectLimit(1);
        EXPECT_EQ(w.outSteps, 2);
        EXPECT_EQ(w.trace.size(), 10u);
        w.expectChannel(outDir, w.m[0], 0, 1, {{1.0, 0x1.8p-53}}, depleted, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 2, {{1.0, 0.0}}, open, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 3, {{0.625, 0.625}}, open, 1.0);
    }

    // T1-R7-M5. Contexts can reuse a channel ID. Each run accepts
    // only its own live handle, even when the numeric slots match.
    {
        ConformanceGraph x, y;
        for (auto* w : {&x, &y}) {
            w->node(0, 1.0);
            w->keepInputs = true;
            w->inB = 1.0;
            w->amount = 0.0;
            ASSERT_NO_FATAL_FAILURE(w->start());
            ASSERT_NO_FATAL_FAILURE(w->step());
            ASSERT_EQ(w->handles.size(), 1u);
            w->expectChannel(inDir, w->m[0], 0, 0, {{1.0, 1.0}}, open, kInf);
            EXPECT_EQ(w->diagnostics, 0);
        }
        const auto a = x.handles[0], b = y.handles[0];
        EXPECT_NE(a, b);
        EXPECT_EQ(a->channelId, b->channelId);
        EXPECT_EQ(ogmrChannelGetRun(a), x.run);
        EXPECT_EQ(ogmrChannelGetRun(b), y.run);
        EXPECT_NE(ogmrChannelGetRun(a), y.run);
        EXPECT_NE(ogmrChannelGetRun(b), x.run);
#ifdef OGMR_STATIC
        EXPECT_EQ(x.run->wakeChannel(b), OGMR_STATUS_INVALID_STATE);
        EXPECT_EQ(y.run->wakeChannel(a), OGMR_STATUS_INVALID_STATE);
        EXPECT_FALSE(x.run->inChannels[0].woken);
        EXPECT_FALSE(y.run->inChannels[0].woken);
#endif
        EXPECT_EQ(ogmrChannelWake(a), OGMR_STATUS_OK);
        EXPECT_TRUE(x.run->inChannels[0].woken);
        EXPECT_FALSE(y.run->inChannels[0].woken);
        EXPECT_EQ(ogmrChannelWake(b), OGMR_STATUS_OK);
        EXPECT_TRUE(y.run->inChannels[0].woken);
    }

    // T1-R7-M6. Propagate a finite cap through a chain of sixteen routers.
    {
        ConformanceGraph w;
        auto last = w.node();
        for (int i = 1; i < 16; ++i) {
            const auto next = w.node();
            w.edge(last, next, 1.0, 2.0);
            last = next;
        }
        w.edge(last, w.sink());
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(1.0), 0);
        EXPECT_EQ(w.trace.size(), 6u);
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, 2.0);
        w.expectChannel(outDir, w.m[0], w.out, 1, {{0.5, 1.0}}, depleted, 2.0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    }

    // 10.6 (T2-R7-M1). The inactive REST edge makes the component
    // cyclic. Half of the exact intermediate quantity still converts back.
    {
        ConformanceGraph w(5);
        w.convert(0, 1, 0x1p-600);
        w.convert(1, 2, 0x1p-489);
        w.convert(2, 3, 0x1p489);
        w.convert(3, 4, 0x1p600);
        w.convert(4, 3, 0x1p-600);
        w.convert(3, 2, 0x1p-489);
        const auto in = w.node(), mid = w.node(2), out = w.sink(4);
        w.edge(in, mid);
        w.edge(mid, out, 0.5);
        w.edge(out, mid, 0.5, 1.0, OGMR_EXIT_KIND_REST);
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        const auto half = ExactScalar::fromPow2(-1090);
        const auto& l = w.run->ledger;
        EXPECT_EQ(l[0].convOut.cmp(1.0), 0);
        EXPECT_EQ(l[1].convIn.cmp(0x1p-600), 0);
        EXPECT_EQ(l[1].convOut.cmp(0x1p-600), 0);
        EXPECT_EQ(l[2].convIn.cmp(ExactScalar::fromPow2(-1089)), 0);
        EXPECT_EQ(l[2].convOut.cmp(half), 0);
        EXPECT_EQ(l[2].unhandled.cmp(half), 0);
        EXPECT_EQ(l[3].convIn.cmp(0x1p-601), 0);
        EXPECT_EQ(l[3].convOut.cmp(0x1p-601), 0);
        EXPECT_EQ(l[4].convIn.cmp(0.5), 0);
        EXPECT_EQ(l[4].absorbed.cmp(0.5), 0);
        EXPECT_TRUE(l[4].convOut.isZero());
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.delivered, 0.5);
        EXPECT_EQ(w.trace.size(), 9u);
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[2], 0, 1, {{1.0, 0.0}}, depleted, kInf);
        w.expectChannel(outDir, w.m[4], w.out, 2, {{1.0, 0.5}}, depleted, kInf);
    }

    // 10.7 (T2-R7-M2). Rounding the subnormal share before conversion
    // would lose 2^-1076 and cause a spurious half-unit firing.
    {
        ConformanceGraph w(2);
        w.convert(0, 1, 0x1p1022);
        w.relay = w.addConcept("relay");
        const auto in = w.node(), relay = w.node(0, 0, 0, w.relay), lif = w.node(1, 0.5);
        w.edge(in, relay, 1.0 - 0x1p-53);
        w.edge(relay, lif, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(lif, w.sink(1));
        w.amount = 0x1p-1022;
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        ExactScalar share(0x1p-1023);
        share.sub(ExactScalar::fromPow2(-1076));
        ExactScalar charge(0.5);
        charge.sub(0x1p-54);
        EXPECT_EQ(w.run->ledger[0].convOut.cmp(share), 0);
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(charge), 0);
        EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(charge), 0);
        EXPECT_TRUE(w.run->ledger[1].absorbed.isZero());
        EXPECT_EQ(w.outSteps, 0);
        EXPECT_EQ(w.diagnostics, 0);
        const double offer = std::nextafter(0x1p-1023, 0.0);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(offer), 0);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(ExactScalar::fromPow2(-1075)), 0);
        ASSERT_EQ(w.run->outChannels.size(), 1u);
        auto retained = share;
        retained.sub(offer);
        EXPECT_EQ(w.run->outChannels[0].q.cmp(retained), 0);
        EXPECT_EQ(w.trace.size(), 6u);
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, open, kInf);
        w.expectChannel(outDir, w.m[0], 0, 1, {{1.0, 0.0}}, open, kInf);
        w.expectChannel(outDir, w.m[0], w.relay, 2, {{1.0, offer}}, open, kInf);
    }

    // 10.8 (T3-R7-H1). Q = 2^1024 and a small positive FLOW force
    // a non-dyadic cap just below Q.
    {
        ConformanceGraph w(2);
        w.convert(0, 1, 2.0);
        w.delay = w.addConcept("rest");
        const auto in = w.node(), out = w.sink(1);
        w.edge(in, out);
        w.edge(out, w.node(1), 3.0 * 0x1p-55, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(out, w.node(1, 0, 0, w.delay), 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 0x1p1023;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        ASSERT_EQ(w.outSteps, 1);
        EXPECT_TRUE(std::isfinite(w.delivered));
        EXPECT_LE(w.delivered, std::numeric_limits<double>::max());
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(ExactScalar::fromPow2(1024)), 0);
        ASSERT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
        // Q * (1 - 3 * 2^-55) exceeds DBL_MAX by 2^969. The
        // non-dyadic cap rounds down, so the offer is DBL_MAX's predecessor.
        constexpr double first = 0x1.ffffffffffffep+1023;
        EXPECT_EQ(w.delivered, first);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, first}}, open, kInf);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
        // In units of 2^969 the FLOW share is three and the remaining
        // parent offer is exactly five, including the unpublished carry.
        constexpr double second = 0x1.4000000000000p+971;
        const ExactScalar flow(0x1.8p+970);
        auto parent = ExactScalar::fromPow2(1024);
        parent.sub(flow);
        EXPECT_EQ(w.run->ledger[1].unhandled.cmp(flow), 0);
        EXPECT_EQ(w.run->ledger[1].absorbed.cmp(parent), 0);
        EXPECT_TRUE(w.events(outDir, w.delay).empty());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, first}, {1.0, second}}, depleted, kInf);
        w.expectChannel(outDir, w.m[1], 0, 2, {{1.0, 0x1.7ffffffffffffp+970}}, depleted, kInf);
        w.expectChannel(outDir, w.m[1], 0, 3, {{1.0, 0x1.e000000000001p+917}}, depleted, kInf);
        w.expectOrder("O0 S0 C0 O1 S1 O2 S2 C2 S1 C1 O3 S3 C3");
    }

    // 10.9 (T3-R7-H2). A finite cycle must give up a grid unit to
    // the LIF on every lap, even when the exit passes through a router.
    for (bool indirect : {false, true}) {
        for (double gamma : {0.0, 1.0}) {
            for (auto [shift, prime] : {std::pair{-14, false}, {-12, false}, {0, false}, {0, true}}) {
                SCOPED_TRACE(prime);
                SCOPED_TRACE(indirect);
                SCOPED_TRACE(gamma);
                SCOPED_TRACE(shift);
                const double weight = std::ldexp(1.0, shift);
                ConformanceGraph w;
                const auto in = w.node(), r = w.node(), lif = w.node(0, 1.0, gamma);
                const auto p = indirect ? w.node() : r;
                const auto mid = indirect ? w.node() : lif;
                w.edge(in, r, weight);
                w.edge(r, p, 1.0 - 0x1p-53, 1.0);
                if (indirect) w.edge(p, r);
                w.edge(r, mid, 0x1p-53);
                if (indirect) w.edge(mid, lif);
                w.edge(lif, r);
                w.amount = tiny;
                ASSERT_NO_FATAL_FAILURE(w.start());
                const auto unit = ExactScalar::fromPow2(-1088);
                auto expected = ExactScalar::fromPow2(-1074); // 16,384 grid units
                // A zero-duration first tick isolates the initial route.
                // Starting at dt=1 also traverses the finite edge on tick 1,
                // so both topologies give up one additional unit in that run.
                if (!prime) expected.sub(unit);
                const double firstDt = prime ? 0.0 : 1.0;
                const int limit = shift == 0 ? 8 : shift == -14 ? 2 : 4;
                int ticks = 0;
                do {
                    ASSERT_NO_FATAL_FAILURE(w.step(ticks == 0 ? firstDt : 1.0));
                    ++ticks;
                    if (shift == 0) {
                        ASSERT_EQ(w.run->intBufs.size(), 1u);
                        expected.sub(unit);
                        const auto& q = w.run->intBufs[0].q;
                        EXPECT_EQ(q.cmp(expected), 0) << ticks;
                    }
                } while (ticks < limit && ogmrRunGetState(w.run) == OGMR_RUN_STATE_ACTIVE);
                EXPECT_EQ(w.diagnostics, 0);
                const double topo = std::ldexp(std::nextafter(1.0, kInf), -shift);
                w.expectChannel(inDir, w.m[0], 0, 0, {{firstDt, kInf}}, byWorld, topo);
                if (shift == 0) {
                    EXPECT_EQ(ticks, 8);
                    EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
                    if (prime && gamma > 0.0) {
                        w.expectChannel(outDir, w.m[0], 0, 1,
                                        {{1.0, 0.0}, {1.0, 0.0}, {1.0, 0.0}, {1.0, 0.0},
                                         {1.0, 0.0}, {1.0, 0.0}, {1.0, 0.0}}, open, kInf);
                    } else if (gamma > 0.0) {
                        w.expectChannel(outDir, w.m[0], 0, 1,
                                        {{tiny, 0.0}, {1.0, 0.0}, {1.0, 0.0}, {1.0, 0.0},
                                         {1.0, 0.0}, {1.0, 0.0}, {1.0, 0.0}, {1.0, 0.0}}, open, kInf);
                    }
                    EXPECT_EQ(w.handles.size(), gamma > 0.0 ? 2u : 1u);
                } else {
                    EXPECT_EQ(ticks, (shift == -14 ? 1 : 3) + (gamma > 0.0 ? 1 : 0));
                    EXPECT_TRUE(w.run->nodeAcc[lif - 1].isZero());
                    EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
                    EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
                    EXPECT_EQ(w.run->ledger[0].unhandled.cmp(tiny), 0);
                    EXPECT_EQ(w.handles.size(), 3u);
                    w.expectChannel(outDir, w.m[0], 0, 1, {{1.0, tiny}}, depleted, kInf);
                    if (gamma > 0.0 && shift == -12) {
                        w.expectChannel(outDir, w.m[0], 0, 2,
                                        {{tiny, 0.0}, {1.0, 0.0}, {1.0, 0.0}, {1.0, 0.0}}, depleted, kInf);
                    } else {
                        w.expectChannel(outDir, w.m[0], 0, 2, {{gamma, 0.0}}, depleted, kInf);
                    }
                }
            }
        }
    }

    // 10.10 (T3-R7-M2). The positive 2^-2000 duration projects to the
    // smallest ABI duration. Stretching it to a second would prevent firing.
    {
        ConformanceGraph w;
        w.delay = w.addConcept("delay");
        w.amount = 0x1p-1000;
        w.delayB = 0x1p1000;
        const double theta = 0.75 * w.amount;
        const auto in = w.node(), delay = w.node(0, 0, 0, w.delay), lif = w.node(0, theta, 1.0);
        w.edge(in, delay);
        w.edge(delay, lif, 1.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.edge(lif, w.sink());
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.delayDt, tiny);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(theta), 0);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.trace.size(), 11u);
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], w.delay, 1, {{tiny, 0.0}}, depleted, kInf);
        const double leak = (w.amount - theta) * (1.0 - std::exp(-1.0));
        w.expectChannel(outDir, w.m[0], 0, 2, {{1.0, leak}}, open, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 3, {{1.0, theta}}, depleted, kInf);
    }

    // 10.11 (T3-R7-M3). Keep the unpublished excess in the open OUT.
    {
        ConformanceGraph w;
        w.relay = w.addConcept("flow");
        const auto in = w.node(), out = w.sink(), child = w.node(0, 0, 0, w.relay);
        w.edge(in, out);
        w.edge(out, child, 0x1p-53, kInf, OGMR_EXIT_KIND_FLOW);
        w.amount = 1.5;
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        ASSERT_EQ(w.run->outChannels.size(), 2u);
        EXPECT_EQ(w.run->outChannels[0].q.cmp(0x1p-54), 0);
        EXPECT_EQ(w.run->outChannels[0].flowFreeCarry.cmp(0x1p-54), 0);
        EXPECT_EQ(w.delivered, 0x1.7ffffffffffffp+0);
        EXPECT_EQ(w.spillSteps, 0);
        EXPECT_TRUE(w.run->ledger[0].unhandled.isZero());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
        w.keepInputs = false;
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.spillSteps, 0);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(1.5), 0);
        ExactScalar flow;
        for (const auto& e : w.events(outDir, w.relay))
            if (e.event == 'S') flow.add(e.budget);
        EXPECT_EQ(flow.cmp(0x1.8p-53), 0);
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.expectOrder("O0 S0 O1 S1 O2 S2 S0 C0 S1 C1 C2");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}, {1.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 1,
                        {{1.0, 0x1.7ffffffffffffp+0}, {1.0, 0x1p-54}}, depleted, kInf);
        w.expectChannel(outDir, w.m[0], w.relay, 2, {{1.0, 0x1.8p-53}}, depleted, kInf);
    }
    for (bool zeroEdge : {false, true}) {
        ConformanceGraph w(2);
        w.amount = 1.0 + 0x1p-52;
        w.convert(0, 1, w.amount);
        const auto in = w.node(), out = w.sink(1);
        w.edge(in, out);
        if (zeroEdge) w.edge(out, w.node(1), 0.0, kInf, OGMR_EXIT_KIND_FLOW);
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        ASSERT_EQ(w.run->outChannels.size(), 1u);
        EXPECT_EQ(w.run->outChannels[0].q.cmp(0x1p-104), 0);
        EXPECT_EQ(w.spillSteps, 0);
        EXPECT_TRUE(w.run->ledger[1].unhandled.isZero());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
        w.keepInputs = false;
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.spillSteps, 0);
        ExactScalar square(1.0 + 0x1p-51);
        square.add(0x1p-104);
        EXPECT_EQ(w.run->ledger[1].absorbed.cmp(square), 0);
        EXPECT_EQ(w.trace.size(), 8u);
        w.expectOrder("O0 S0 O1 S1 S0 C0 S1 C1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}, {1.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, 1.0 + 0x1p-51}, {1.0, 0x1p-104}}, depleted, kInf);
    }

    // 10.12 (T3-R7-M4,M5). The rounded thresholds lie on opposite
    // sides of the true continuous gain (1 - exp(-gamma)) / gamma.
    for (auto mode : {OGMR_STEP_MODE_FIXED, exact}) {
        for (double gamma : {0.125, 1.0}) {
            SCOPED_TRACE(mode);
            SCOPED_TRACE(gamma);
            const bool fires = gamma == 1.0;
            const double theta = fires ? 0.6321205588285577 : 0.9400247793232368;
            ConformanceGraph w;
            const auto lif = w.node(0, theta, gamma);
            w.edge(lif, w.sink());
            w.inB = 1.0;
            w.keepInputs = true;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step());
            EXPECT_EQ(w.outSteps, fires ? 1 : 0);
            EXPECT_EQ(w.run->ledger[0].absorbed.cmp(fires ? theta : 0.0), 0);
            EXPECT_LT(w.run->nodeAcc[lif - 1].cmp(theta), 0);
            EXPECT_EQ(w.diagnostics, 0);
            EXPECT_TRUE(w.run->nodeAcc[lif - 1].isPositive());
            EXPECT_EQ(w.trace.size(), fires ? 7u : 4u);
            w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, 1.0}}, open, kInf);
            // Binary64 projection of 1 - (1 - exp(-gamma)) / gamma.
            const double lost = fires ? std::exp(-1.0) : 0x1.eb51276c110c4p-5;
            w.expectChannel(outDir, w.m[0], 0, 1, {{1.0, lost}}, open, kInf);
            if (fires) {
                w.expectChannel(outDir, w.m[0], w.out, 2, {{mode == exact ? 0.0 : 1.0, theta}}, depleted, kInf);
            } else {
                EXPECT_GT(w.run->nodeAcc[lif - 1].cmp(std::nextafter(theta, 0.0)), 0);
            }
        }
    }

    // T3-R7-M6. No decay or dust flush can occur at zero elapsed time.
    {
        ConformanceGraph w(1, 128, 0.1);
        w.node(0, 1.0, 1.0);
        w.amount = 0.05;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        EXPECT_EQ(w.run->nodeAcc[0].cmp(0.05), 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
        EXPECT_TRUE(w.run->ledger[0].unhandled.isZero());
        EXPECT_EQ(w.spillSteps, 0);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_TRUE(w.run->nodeAcc[0].isZero());
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(0.05), 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.trace.size(), 6u);
        w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], 0, 1, {{1.0, 0.05}}, depleted, kInf);
    }

    // Two half-unit pulses arrive in disjoint quarter-tick windows.
    // With eight activations, OUT settlement is the last operation with
    // fuel. With more fuel, the first downstream allocation fails instead.
    for (uint32_t fuel : {8u, 128u}) {
        SCOPED_TRACE(fuel);
        ConformanceGraph w(1, fuel);
        const auto lif = w.node(0, 0.5), matcher = w.sink();
        w.edge(lif, matcher, 1.0, 2.0);
        const auto matchPipe = w.node(0, 2.0), matchNow = w.node(0, 2.0);
        const auto restPipe = w.node(0, 2.0), restNow = w.node(0, 2.0);
        w.edge(matcher, matchPipe, 0.5, 1.0, OGMR_EXIT_KIND_MATCH);
        w.edge(matcher, matchNow, 0.5, kInf, OGMR_EXIT_KIND_MATCH);
        w.edge(matcher, restPipe, 0.5, 1.0, OGMR_EXIT_KIND_REST);
        w.edge(matcher, restNow, 0.5, kInf, OGMR_EXIT_KIND_REST);
        w.inB = 1.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget;
            if (info->conceptId != world.out) {
                ADD_FAILURE() << "Unexpected spill";
                return 0.0;
            }
            ++world.outSteps;
            const auto& ch = world.run->outChannels[info->channel->stateIndex];
            EXPECT_EQ(ch.arrivals.size(), 2u);
            EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("rest")), OGMR_STATUS_OK);
            for (const char* hit : {"first", "second", "third"}) {
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr(hit), 0.25), OGMR_STATUS_OK);
            }
            world.memory.failAt = world.memory.ops;
            return 0.25;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        const auto status = ogmrRunStep(w.run, 1.25);
        const size_t armedAt = w.memory.failAt;
        w.memory.failAt = SIZE_MAX;
        ASSERT_NE(armedAt, SIZE_MAX);
        if (fuel == 8) {
            EXPECT_EQ(w.memory.ops, armedAt);
            ASSERT_EQ(status, OGMR_STATUS_OK);
            w.expectLimit(1);
        } else {
            EXPECT_EQ(w.memory.ops, armedAt + 1);
            ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
            EXPECT_EQ(w.diagnostics, 0);
        }
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.25), 0);
        EXPECT_TRUE(w.run->ledger[0].unhandled.isZero());
        EXPECT_EQ(w.run->physicalHeldExact(0).cmp(1.0), 0);
        // 3/4 unconsumed, four equal groups, two edges and two windows.
        constexpr double piece = 0.75 / 16;
        constexpr const char* hits[] = {"first", "second", "third"};
        ASSERT_EQ(w.run->pendingTokens.size(), 8u);
        for (size_t i = 0; i < 8; ++i) {
            w.expectToken(i, i < 2 ? restNow : matchNow, piece, i % 2 ? 0.25 : 0.75, 0.25, true);
            const auto& token = w.run->pendingTokens[i];
            EXPECT_EQ(strFromView(token.locus.view()), i < 2 ? "rest" : hits[i / 2 - 1]);
        }
        for (size_t i : {2u, 4u, 6u}) {
            const auto key = w.run->pendingTokens[i].streamKeyIdx;
            EXPECT_NE(key, 0u);
            EXPECT_EQ(key, w.run->pendingTokens[i + 1].streamKeyIdx);
            for (size_t j = 2; j < i; j += 2) EXPECT_NE(key, w.run->pendingTokens[j].streamKeyIdx);
        }
        ASSERT_EQ(w.run->intBufs.size(), 3u);
        EXPECT_TRUE(w.run->intBufs[0].q.isZero());
        for (size_t i : {1u, 2u}) {
            const auto& buf = w.run->intBufs[i];
            const size_t count = i == 1 ? 6u : 2u;
            EXPECT_EQ(buf.targetNode, (i == 1 ? matchPipe : restPipe) - 1);
            EXPECT_EQ(buf.q.cmp(piece * static_cast<double>(count)), 0);
            ASSERT_EQ(buf.arrivals.size(), count);
            ASSERT_EQ(buf.pendingLoci.size(), count);
            for (size_t j = 0; j < count; ++j) {
                const auto& contact = buf.pendingLoci[j];
                EXPECT_EQ(strFromView(contact.locus.view()), i == 1 ? hits[j / 2] : "rest");
                EXPECT_EQ(contact.weight.toDouble(), piece);
                EXPECT_EQ(buf.arrivals[j].amount.cmp(piece), 0);
                EXPECT_EQ(buf.arrivals[j].spanDt, 0.25);
                EXPECT_EQ(buf.arrivals[j].remDt, j % 2 ? 0.75 : 0.25);
            }
        }
        if (fuel == 128) {
            ASSERT_NO_FATAL_FAILURE(w.step(1.25));
            EXPECT_EQ(w.diagnostics, 0);
            EXPECT_TRUE(w.run->pendingTokens.empty());
            EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(0.25), 0);
            for (auto id : {matchPipe, matchNow}) EXPECT_EQ(w.run->nodeAcc[id - 1].cmp(6 * piece), 0);
            for (auto id : {restPipe, restNow}) EXPECT_EQ(w.run->nodeAcc[id - 1].cmp(2 * piece), 0);
        }
        EXPECT_EQ(w.outSteps, 1);
        w.expectOrder("O0 S0 O1 S1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.25, 1.25}}, open, 2.0);
        w.expectChannel(outDir, w.m[0], w.out, 1, {{0.5, 1.0}}, open, 2.0);
    }
}

TEST(RuntimeConformance, Round11_AllRound8AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto inDir = OGMR_CHANNEL_DIRECTION_IN;
    constexpr auto outDir = OGMR_CHANNEL_DIRECTION_OUT;
    constexpr auto byWorld = OGMR_CLOSE_REASON_BY_WORLD;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
    constexpr int open = -1;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();

    auto terminal = [](const ConformanceGraph& w, double absorbed, double unhandled) {
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(absorbed), 0);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(unhandled), 0);
        EXPECT_EQ(w.diagnostics, 0);
    };

    // 11.1 (T1-R8-H1). Both rejected branches reconverge at the LIF.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (bool reject : {true, false}) {
            SCOPED_TRACE(reject);
            ConformanceGraph w;
            const auto in = w.node(), lif = w.node(0, 1.0);
            w.edge(in, lif);
            for (int i = 0; i < 2; ++i) {
                const auto child = w.sink();
                w.edge(lif, child, 0.5);
                w.edge(child, lif, 1.0, kInf, OGMR_EXIT_KIND_REST);
            }
            w.rejectOut = reject;
            w.consumeZero = !reject;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step());
            terminal(w, 0.0, 1.0);
            w.expectOrder(reject ? "O0 S0 C0 O1 C1 O2 C2 O3 S3 C3 O4 S4 C4"
                                 : "O0 S0 C0 O1 O2 S1 C1 S2 C2 O3 S3 C3 O4 S4 C4");
            w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf);
            for (size_t i : {1u, 2u}) {
                if (reject) w.expectChannel(outDir, w.m[0], w.out, i, {}, byWorld, kInf);
                else w.expectChannel(outDir, w.m[0], w.out, i, {{1.0, 0.5}}, depleted, kInf);
                w.expectChannel(outDir, w.m[0], 0, i + 2, {{1.0, 0.5}}, depleted, kInf);
            }
        }
    }
    for (bool stopBeforeFire : {false, true}) {
        SCOPED_TRACE(stopBeforeFire);
        // The clean half authorizes a fresh attempt at the rejected OUT.
        // Both halves are continuous, so the full pulse is due only at t = 1.
        ConformanceGraph w(1, stopBeforeFire ? 4u : 128u);
        const auto in = w.node(), lif = w.node(0, 1.0), out = w.sink();
        w.edge(in, lif, 0.5);
        w.edge(in, out, 0.5);
        w.edge(out, lif, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(lif, out);
        w.inB = 1.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 1.0;
            }
            return ++world.outSteps == 1 ? 0.0 : info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step());
        if (stopBeforeFire) {
            // With no fuel to prestage the pulse, inspect both credits
            // before the firing consumes the clean balance.
            w.expectLimit(1);
            EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(1.0), 0);
            EXPECT_EQ(w.run->nodeCleanAcc[lif - 1].cmp(0.5), 0);
            w.expectOrder("O0 S0 C0 O1 S1");
            w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, 1.0}}, byWorld, kInf);
            w.expectChannel(outDir, w.m[0], w.out, 1, {{1.0, 0.5}}, open, kInf);
            continue;
        }
        terminal(w, 1.0, 0.0);
        w.expectOrder("O0 S0 C0 O1 S1 O2 S2 C2 C1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, 1.0}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 1, {{1.0, 0.5}}, depleted, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 2, {{0.0, 1.0}}, depleted, kInf);
    }

    // 11.2 (T1-R8-H2). Only a repeated (node, locus) is a zero-time cycle.
    enum class Path { Self, Alternating, Chain, Mirror, HitFinal, HitIncoming };
    struct MatchGraph : ConformanceGraph { Path path = Path::Self; };
    for (auto mode : {fixed, exact}) {
        for (auto path : {Path::Self, Path::Alternating, Path::Chain, Path::Mirror,
                          Path::HitFinal, Path::HitIncoming}) {
            SCOPED_TRACE(mode);
            SCOPED_TRACE(static_cast<int>(path));
            MatchGraph w;
            const bool chain = path == Path::Chain, alternating = path == Path::Alternating;
            const bool progress = chain || path == Path::Mirror;
            const auto in = w.node(), a = w.sink();
            const auto b = chain || alternating ? w.sink() : a;
            w.edge(in, a);
            w.edge(a, b, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
            if (b != a) w.edge(b, chain ? w.sink() : a, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
            w.path = path;
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                world.record('S', *info, info->dTau, info->budget);
                const auto route = static_cast<MatchGraph&>(world).path;
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    if (route != Path::Chain) EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("A")), OGMR_STATUS_OK);
                    EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return 1.0;
                }
                if (!info->conceptId) {
                    if (route == Path::HitFinal || route == Path::HitIncoming)
                        EXPECT_EQ(strFromView(info->locus), route == Path::HitFinal ? "B" : "A");
                    return 0.0;
                }
                const int i = world.outSteps++;
                const auto loc = strFromView(info->locus);
                EXPECT_EQ(loc, route == Path::Chain ? "" : i == 0 ? "A" : "B");
                if ((route == Path::Chain && i == 2) || (route == Path::Mirror && loc == "B"))
                    return info->budget;
                if (route == Path::HitFinal || route == Path::HitIncoming) {
                    EXPECT_EQ(ogmrStepContextSetLocus(sc, bvStr("B")), OGMR_STATUS_OK);
                    const auto hit = route == Path::HitFinal ? "B" : "A";
                    EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr(hit), 1.0), OGMR_STATUS_OK);
                } else if (route == Path::Chain || route == Path::Self) {
                    EXPECT_EQ(ogmrStepContextAddMatch(sc, info->locus, 1.0), OGMR_STATUS_OK);
                } else {
                    EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr(i ? "A" : "B"), 1.0), OGMR_STATUS_OK);
                }
                return 0.0;
            };
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step());
            terminal(w, progress ? 1.0 : 0.0, progress ? 0.0 : 1.0);
            EXPECT_EQ(w.outSteps, chain ? 3 : alternating || progress ? 2 : 1);
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            const size_t count = chain || alternating ? 3 : 2;
            w.expectOrder(count == 3 ? "O0 S0 C0 O1 S1 C1 O2 S2 C2 O3 S3 C3" : "O0 S0 C0 O1 S1 C1 O2 S2 C2");
            w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf, "", "", chain ? "" : "A");
            for (size_t i = 1; i <= count; ++i) {
                const bool spill = !progress && i == count;
                const bool changed = path == Path::HitFinal || path == Path::HitIncoming;
                const bool atB = i == 2 && (alternating || path == Path::Mirror || path == Path::HitFinal);
                const char* locus = chain ? "" : atB ? "B" : "A";
                w.expectChannel(outDir, w.m[0], spill ? 0 : w.out, i, {{1.0, 1.0}}, depleted, kInf,
                                locus, locus, changed && !spill ? "B" : locus);
            }
        }
    }

    // 11.3 (T1-R8-M1). A discrete source and a timed LIF pulse share
    // a finite pipe. The relay must retain the gap between discharges.
    struct RelayGraph : ConformanceGraph {
        OgmrExitKind kind;
        bool closeRelay = false, checkAlloc = false;
        size_t afterDispatch = SIZE_MAX;
        OgmrNodeId lif = 0;
        explicit RelayGraph(OgmrExitKind exit, uint32_t fuel = 128) : ConformanceGraph(2, fuel), kind(exit) {
            relay = addConcept("relay");
            convert(1, 0, 1.0);
            adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& w = *static_cast<RelayGraph*>(static_cast<ConformanceGraph*>(ud));
                w.record('S', *info, info->dTau, info->budget);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return info->measureId == w.m[0] ? w.amount : w.otherAmount;
                }
                if (info->conceptId == w.relay) {
                    if (w.kind == OGMR_EXIT_KIND_MATCH)
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, info->locus, 1.0), OGMR_STATUS_OK);
                    if (w.closeRelay) EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    if (w.checkAlloc) w.afterDispatch = w.memory.failAt = w.memory.ops;
                    return 0.0;
                }
                return info->budget;
            };
        }
        void build(double rate, double first, double second, double sourceRate, double threshold) {
            const auto early = node(), late = node(1, second), merge = node();
            const auto channel = node(0, 0, 0, relay);
            lif = node(0, threshold);
            edge(early, merge);
            edge(late, merge);
            edge(merge, channel, 1.0, rate);
            edge(channel, lif, 1.0, kInf, kind);
            edge(lif, sink(), 1.0, 1.0);
            amount = first;
            otherInB = sourceRate;
            otherAmount = 1.0;
            start(OGMR_STEP_MODE_EXACT_SUBSTEP);
        }
        void expectSources(double rate, double dt, double budget) const {
            expectChannel(OGMR_CHANNEL_DIRECTION_IN, m[0], 0, 0, {{dt, kInf}}, OGMR_CLOSE_REASON_BY_WORLD, rate);
            expectChannel(OGMR_CHANNEL_DIRECTION_IN, m[1], 0, 1, {{dt, budget}}, OGMR_CLOSE_REASON_BY_WORLD, rate);
        }
    };
    for (auto kind : {OGMR_EXIT_KIND_REST, OGMR_EXIT_KIND_MATCH, OGMR_EXIT_KIND_FLOW}) {
        SCOPED_TRACE(kind);
        for (bool close : {false, true}) {
            if (close && kind == OGMR_EXIT_KIND_FLOW) continue;
            SCOPED_TRACE(close);
            RelayGraph w(kind);
            w.closeRelay = close;
            ASSERT_NO_FATAL_FAILURE(w.build(4.0, 0.25, 0.75, 1.0, 0.5));
            ASSERT_NO_FATAL_FAILURE(w.step());
            // 1/4 by t=1/16, then a further 1/4 at t=3/4+1/16.
            EXPECT_EQ(w.diagnostics, 0);
            EXPECT_EQ(w.run->ledger[0].absorbed.cmp(3.0 / 16), 0);
            ASSERT_EQ(w.run->intBufs.size(), 2u);
            EXPECT_TRUE(w.run->intBufs[0].q.isZero());
            EXPECT_EQ(w.run->intBufs[1].q.cmp(13.0 / 16), 0);
            w.expectOrder(close ? "O0 O1 S0 C0 S1 C1 O2 S2 C2 O3 S3" : "O0 O1 S0 C0 S1 C1 O2 S2 O3 S3");
            w.expectSources(4.0, 1.0, 1.0);
            w.expectChannel(outDir, w.m[0], w.relay, 2, {{0.25, kind == OGMR_EXIT_KIND_FLOW ? 0.0 : 1.0}},
                            close ? byWorld : open, 4.0);
            w.expectChannel(outDir, w.m[0], w.out, 3, {{3.0 / 16, 3.0 / 16}}, open, 1.0);
        }
    }
    // Add an arrival at the tick endpoint. It cannot be served, so a
    // world close flushes the pool as a discrete pulse at t = 15/16.
    {
        RelayGraph w(OGMR_EXIT_KIND_REST);
        w.closeRelay = true;
        w.inB = 0.0;
        w.relayB = 4.0;
        const auto in = w.node(), relay = w.node(0, 0, 0, w.relay), lif = w.node(0, 1.5);
        w.edge(in, relay);
        w.edge(relay, lif, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(lif, w.sink());
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        for (auto [rem, amount] : {std::pair{1.0, 0.25}, {0.25, 0.75}, {0.0, 0.5}}) {
            auto& token = w.run->pendingTokens.emplace_back(w.run->alloc);
            token.targetNode = relay - 1;
            token.amount.set(amount);
            token.refScale.set(amount);
            token.isContinuous = true;
            token.remDt = rem;
            token.spanDt = rem ? amount / 4.0 : 0.0;
            w.run->ledger[0].inflow.add(amount);
        }
        ASSERT_NO_FATAL_FAILURE(w.step());
        terminal(w, 1.5, 0.0);
        w.expectOrder("O0 C0 O1 S1 C1 O2 S2 C2");
        w.expectChannel(inDir, w.m[0], 0, 0, {}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], w.relay, 1, {{0.25, 1.0}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 2, {{1.0 / 16, 1.5}}, depleted, kInf);
    }


    // 11.4 (T2-R7-M1). A finite, inactive REST return must not
    // quantize the forward half-share, even below the 2^-1088 grid.
    for (int n = 1; n <= 6; ++n) {
        SCOPED_TRACE(n);
        ConformanceGraph w(5);
        w.convert(0, 1, 0x1p-600);
        w.convert(1, 2, 0x1p-489);
        w.convert(2, 3, 0x1p489);
        w.convert(3, 4, 0x1p600);
        w.convert(4, 3, 0x1p-600);
        w.convert(3, 2, 0x1p-489);
        const auto in = w.node(), mid = w.node(2), out = w.sink(4);
        w.edge(in, mid);
        w.edge(mid, out, 0.5);
        w.edge(out, mid, 0.5, 1.0, OGMR_EXIT_KIND_REST);
        w.amount = n;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        ExactScalar half;
        for (int i = 0; i < n; ++i) half.add(ExactScalar::fromPow2(-1090));
        auto whole = half;
        whole.add(half);
        const auto& l = w.run->ledger;
        EXPECT_EQ(l[0].convOut.cmp(n), 0);
        EXPECT_EQ(l[1].convIn.cmp(n * 0x1p-600), 0);
        EXPECT_EQ(l[1].convOut.cmp(n * 0x1p-600), 0);
        EXPECT_EQ(l[2].convIn.cmp(whole), 0);
        EXPECT_EQ(l[2].convOut.cmp(half), 0);
        EXPECT_EQ(l[2].unhandled.cmp(half), 0);
        EXPECT_EQ(l[3].convIn.cmp(n * 0x1p-601), 0);
        EXPECT_EQ(l[3].convOut.cmp(n * 0x1p-601), 0);
        EXPECT_EQ(l[4].convIn.cmp(0.5 * n), 0);
        EXPECT_EQ(l[4].absorbed.cmp(0.5 * n), 0);
        EXPECT_TRUE(l[4].convOut.isZero());
        EXPECT_EQ(w.delivered, 0.5 * n);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[2], 0, 1, {{1.0, 0.0}}, depleted, kInf);
        w.expectChannel(outDir, w.m[4], w.out, 2, {{1.0, 0.5 * n}}, depleted, kInf);
    }
    // Both firing paths partition the smallest binary64 pulse before
    // recovery. Its 2^-16 share is 2^-1090, worth exactly 1/2 at exit.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(3);
        w.convert(0, 1, 0x1p489);
        w.convert(1, 2, 0x1p600);
        w.convert(2, 1, 0x1p-600);
        w.convert(1, 0, 0x1p-489);
        const auto in = w.node(), lif = w.node(0, tiny), out = w.sink(2);
        w.edge(in, lif);
        w.edge(lif, out, 0x1p-16);
        w.edge(out, lif, 0.5, 1.0, OGMR_EXIT_KIND_REST);
        w.amount = w.inB = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step());
        auto residual = ExactScalar(tiny);
        residual.sub(ExactScalar::fromPow2(-1090));
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(residual), 0);
        EXPECT_EQ(w.run->ledger[0].convOut.cmp(ExactScalar::fromPow2(-1090)), 0);
        EXPECT_EQ(w.run->ledger[2].absorbed.cmp(0.5), 0);
        EXPECT_EQ(w.delivered, 0.5);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        const double rem = mode == exact ? 0.0 : 1.0;
        w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, tiny}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], 0, 1, {{rem, tiny}}, depleted, kInf);
        w.expectChannel(outDir, w.m[2], w.out, 2, {{rem, 0.5}}, depleted, kInf);
    }
    {
        // At dt=0 only the initial split is observable. Half stays queued,
        // one quarter is unhandled and the last quarter recovers to 1/2.
        ConformanceGraph w(3);
        w.convert(0, 1, 0x1p489);
        w.convert(1, 2, 0x1p600);
        const auto in = w.node(), r = w.node();
        w.edge(in, r, 0x1p-14);
        w.edge(r, r, 0.5, 1.0);
        w.edge(r, w.sink(2), 0.25);
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(ExactScalar::fromPow2(-1089)), 0);
        EXPECT_EQ(w.run->ledger[0].convOut.cmp(ExactScalar::fromPow2(-1090)), 0);
        EXPECT_EQ(w.run->ledger[2].absorbed.cmp(0.5), 0);
        EXPECT_EQ(w.delivered, 0.5);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2 O3 S3 C3");
        w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}}, byWorld, 32768.0);
        w.expectChannel(outDir, w.m[0], 0, 1, {{0.0, tiny}}, depleted, kInf);
        w.expectChannel(outDir, w.m[0], 0, 2, {{0.0, 0.0}}, depleted, kInf);
        w.expectChannel(outDir, w.m[2], w.out, 3, {{0.0, 0.5}}, depleted, kInf);
    }

    // 11.5 (T2-R8-M1, T3-R8-M4). Keep the exact-mode suffix pending
    // after the first pulse. The unused REST edge makes the output an
    // upstream dependency, so activation five settles that pulse first.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        double firstDt = 0, firstAmount = 0;
        for (int i = 0; i < 5; ++i) {
            SCOPED_TRACE(i);
            const bool twin = i < 2, fires = i != 4;
            const int shift = i == 1 ? 1021 : 0;
            const double gamma = twin ? 0x1.0000000000001p+10 : i == 3 ? 32768.0 : 65536.0;
            const double amount = twin ? std::ldexp(0x1p-1011, shift) : (gamma + fires) * tiny;
            const double theta = twin ? std::ldexp(0x1.ffffffffffffep-1022, shift) : tiny;
            ConformanceGraph w(1, 5);
            const auto in = w.node(), lif = w.node(0, theta, gamma), out = w.sink();
            w.edge(in, lif);
            w.edge(lif, out);
            w.edge(out, lif, 1.0, kInf, OGMR_EXIT_KIND_REST);
            w.amount = w.inB = amount;
            w.keepInputs = true;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step());
            EXPECT_EQ(w.outSteps, fires ? 1 : 0);
            EXPECT_EQ(w.delivered, fires ? theta : 0.0);
            EXPECT_EQ(w.run->ledger[0].absorbed.cmp(fires ? theta : 0.0), 0);
            w.expectOrder(fires ? "O0 S0 O1 O2 S2 C2 S1" : "O0 S0 O1 S1");
            if (mode == exact && fires) w.expectLimit(1);
            else EXPECT_EQ(w.diagnostics, 0);
            // In exact mode only the prefix has been charged. Its lost
            // amount is rate * ceil_binary64(tau) - theta. At subnormal
            // scale this rounds to 10 or 9 units, respectively.
            // 1 - gamma*theta/amount is exactly 2^-104 or 1/(gamma+1) for the positive cases.
            const double tau = (twin ? 104 * std::log(2.0) : std::log1p(gamma)) / gamma;
            const bool split = mode == exact && fires;
            const double dt = split ? 1.0 - tau : 1.0;
            const double prefixLeak = twin ? std::ldexp(0x1.1c5966f2b4f12p-1015, shift)
                                           : (i == 3 ? 9.0 : 10.0) * tiny;
            w.expectChannel(outDir, w.m[0], 0, 1, {{dt, split ? prefixLeak : amount - theta}}, open, kInf);
            w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, amount}}, open, kInf);
            if (fires) {
                w.expectChannel(outDir, w.m[0], w.out, 2, {{dt, theta}}, depleted, kInf);
                if (i == 0) {
                    firstDt = w.outDt;
                    firstAmount = w.delivered;
                } else if (i == 1) {
                    EXPECT_EQ(w.outDt, firstDt);
                    EXPECT_EQ(w.delivered, std::ldexp(firstAmount, 1021));
                }
            } else {
                EXPECT_LT(w.run->nodeAcc[lif - 1].cmp(theta), 0);
            }
        }
    }

    // 11.6 (T3-R8-H1). In B the remaining gap is one grid unit.
    // The final unit in A is worth half a unit in B, so it cannot refire.
    for (bool indirect : {false, true}) {
        SCOPED_TRACE(indirect);
        ConformanceGraph w(2);
        w.convert(0, 1, 0.5);
        w.convert(1, 0, 2.0);
        const auto in = w.node(), prime = w.node(1), r = w.node(), lif = w.node(1, tiny);
        const auto mid = indirect ? w.node() : lif;
        w.edge(in, r, 0x1p-14);
        w.edge(prime, lif, 1.0 - 0x1p-14);
        w.edge(r, r, 1.0 - 0x1p-53, 1.0);
        w.edge(r, mid, 0x1p-53);
        if (indirect) w.edge(mid, lif);
        w.edge(lif, r);
        w.amount = 0.0;
        w.otherAmount = tiny;
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step());
        auto trapped = ExactScalar(tiny);
        const auto unit = ExactScalar::fromPow2(-1088);
        const auto half = ExactScalar::fromPow2(-1089);
        trapped.sub(unit);
        EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(trapped), 0);
        w.expectOrder("O0 O1 S0 S1 O2 S2");
        w.keepInputs = false;
        w.amount = tiny;
        w.otherAmount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.step());
        trapped.add(half);
        // Remove the prime source's unused unit from the final flush.
        auto flushed = w.run->ledger[1].unhandled;
        flushed.sub(unit);
        EXPECT_EQ(flushed.cmp(trapped), 0);
        EXPECT_LT(trapped.cmp(tiny), 0);
        EXPECT_EQ(w.run->ledger[0].convOut.cmp(unit), 0);
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(half), 0);
        EXPECT_TRUE(w.run->ledger[1].convOut.isZero());
        EXPECT_TRUE(w.run->intBufs.empty());
        EXPECT_TRUE(w.run->nodeAcc[lif - 1].isZero());
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        w.expectOrder("O0 O1 S0 S1 O2 S2 S0 C0 S1 C1 O3 S3 C3 C2 O4 S4 C4");
        const double topo = std::nextafter(1.0, kInf);
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}, {1.0, kInf}}, byWorld, topo * 16384);
        w.expectChannel(inDir, w.m[1], 0, 1, {{1.0, kInf}, {1.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[1], 0, 2, {{1.0, 0.0}}, depleted, kInf);
        w.expectChannel(outDir, w.m[0], 0, 3, {{1.0, tiny}}, depleted, kInf);
        w.expectChannel(outDir, w.m[1], 0, 4, {{0.0, tiny}}, depleted, kInf);
    }

    // 11.7 (T3-R8-M1). A third of the volume has passed by t=1/8.
    // Stop at dispatch in the allocation probe and inspect both pieces
    // before any downstream activation can allocate.
    for (auto kind : {OGMR_EXIT_KIND_FLOW, OGMR_EXIT_KIND_MATCH, OGMR_EXIT_KIND_REST}) {
        SCOPED_TRACE(kind);
        for (bool probe : {false, true}) {
            SCOPED_TRACE(probe);
            RelayGraph w(kind, probe ? 10u : 128u);
            w.checkAlloc = probe;
            ASSERT_NO_FATAL_FAILURE(w.build(8.0, 1.0, 2.0, 4.0, 1.0));
            w.otherAmount = 3.0;
            if (probe) {
                const auto status = ogmrRunStep(w.run, 0.75);
                w.memory.failAt = SIZE_MAX;
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                EXPECT_NE(w.afterDispatch, SIZE_MAX);
                EXPECT_EQ(w.memory.ops, w.afterDispatch);
                ASSERT_EQ(status, OGMR_STATUS_OK);
                w.expectLimit(1);
                ASSERT_EQ(w.run->pendingTokens.size(), 2u);
                w.expectToken(0, w.lif, 1.0, 0.75, 0.125, true);
                w.expectToken(1, w.lif, 2.0, 0.25, 0.25, true);
                w.expectOrder("O0 O1 S0 C0 S1 C1 O2 S2");
            } else {
                ASSERT_NO_FATAL_FAILURE(w.step(0.75));
                EXPECT_EQ(w.diagnostics, 0);
                EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.625), 0);
                ASSERT_EQ(w.run->intBufs.size(), 2u);
                EXPECT_TRUE(w.run->intBufs[0].q.isZero());
                EXPECT_EQ(w.run->intBufs[1].q.cmp(2.375), 0);
                w.expectOrder("O0 O1 S0 C0 S1 C1 O2 S2 O3 S3");
                w.expectChannel(outDir, w.m[0], w.out, 3, {{0.625, 0.625}}, open, 1.0);
            }
            w.expectSources(8.0, 0.75, 3.0);
            w.expectChannel(outDir, w.m[0], w.relay, 2, {{0.375, kind == OGMR_EXIT_KIND_FLOW ? 0.0 : 3.0}},
                            open, 8.0);
        }
    }

    // 11.8 (T3-R8-M2). Count up to ordinary dispatch in a control run.
    // Fail its last preparation allocation in the identical retry graph.
    size_t dispatchAt = 0;
    for (bool interrupt : {false, true}) {
        SCOPED_TRACE(interrupt);
        ConformanceGraph w;
        w.relay = w.addConcept("relay");
        const auto a = w.node(0, 0.5), relay = w.node(0, 0, 0, w.relay), b = w.node(0, 0.75);
        w.edge(a, relay, 1.0, 2.0);
        w.edge(relay, b, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(b, w.sink());
        w.inB = 1.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->conceptId != world.relay) return info->budget;
            const auto& ch = world.run->outChannels[info->channel->stateIndex];
            EXPECT_EQ(ch.arrivals.size(), 2u);
            if (info->dTau > 0.0) world.accepted = world.memory.ops;
            return 0.0;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        if (interrupt) {
            ASSERT_GT(dispatchAt, w.memory.ops);
            w.memory.failAt = dispatchAt - 1;
            const auto status = ogmrRunStep(w.run, 1.25);
            w.memory.failAt = SIZE_MAX;
            ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            w.expectOrder("O0 S0 O1");
            ASSERT_EQ(w.run->outChannels.size(), 1u);
            const auto& ch = w.run->outChannels[0];
            ASSERT_EQ(ch.arrivals.size(), 2u);
            for (size_t i : {0u, 1u}) {
                EXPECT_EQ(ch.arrivals[i].amount.cmp(0.5), 0);
                EXPECT_EQ(ch.arrivals[i].remDt, i ? 0.25 : 0.75);
                EXPECT_EQ(ch.arrivals[i].spanDt, 0.25);
            }
            ASSERT_EQ(ogmrChannelWake(ch.handle), OGMR_STATUS_OK);
        }
        ASSERT_NO_FATAL_FAILURE(w.step(1.25));
        if (!interrupt) dispatchAt = w.accepted;
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(0.75), 0);
        EXPECT_EQ(w.run->nodeAcc[b - 1].cmp(0.25), 0);
        w.expectOrder(interrupt ? "O0 S0 O1 S1 S1 O2 S2 C2" : "O0 S0 O1 S1 O2 S2 C2");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.25, 1.25}}, open, 2.0);
        if (interrupt) w.expectChannel(outDir, w.m[0], w.relay, 1, {{0.0, 0.0}, {0.5, 1.0}}, open, 2.0);
        else w.expectChannel(outDir, w.m[0], w.relay, 1, {{0.5, 1.0}}, open, 2.0);
        w.expectChannel(outDir, w.m[0], w.out, 2, {{0.125, 0.75}}, depleted, kInf);
    }


    // 11.9 (T3-R8-M3). Build both sides independently from dyadic
    // summands. No individual callback can publish 1 - 2^-120.
    for (auto mode : {fixed, exact}) {
        for (bool shortTick : {false, true}) {
            for (bool falling : {false, true}) {
                SCOPED_TRACE(mode);
                SCOPED_TRACE(shortTick);
                SCOPED_TRACE(falling);
                const double gamma = shortTick ? 1.0 + 0x1p-27 : 1.0;
                const double dt = shortTick ? 0x1p-60 * gamma : 1.0;
                ExactScalar a0(1.0 - 0x1p-53);
                if (shortTick) {
                    a0.add(0x1p-53 - 0x1p-106);
                    a0.add(0x1p-106 - 0x1p-120);
                } else {
                    a0.add(0x1p-53 - 0x1p-60);
                }
                struct Equilibrium : ConformanceGraph { std::vector<double> parts; } w;
                if (shortTick) {
                    // (1 - 2^-120) * (2^-60 + 2^-86 + 2^-114), optionally
                    // minus 2^-120, split into nonoverlapping binary64 chunks.
                    w.parts = {0x10000004000000p-112, falling ? 0x1f7fffffffffffp-167 : 0x1fffffffffffffp-167,
                               0x1ffeffffffbfffp-220, 0x3fffp-234};
                } else {
                    w.parts = {1.0 - 0x1p-53, 0x1p-53 - 0x1p-60 - (falling ? 0x1p-80 : 0.0)};
                }
                const auto lif = w.node(0, 1.0, gamma);
                for (size_t i = 0; i < w.parts.size(); ++i) w.edge(w.node(), lif);
                w.edge(lif, w.sink());
                w.inB = 2.0;
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) {
                    auto& world = *static_cast<Equilibrium*>(static_cast<ConformanceGraph*>(ud));
                    world.record('S', *info, info->dTau, info->budget);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return world.parts.at(world.inSteps++);
                    return info->budget;
                };
                ASSERT_NO_FATAL_FAILURE(w.start(mode));
                w.run->nodeAcc[lif - 1].add(a0);
                w.run->nodeCleanAcc[lif - 1].add(a0);
                w.run->ledger[0].inflow.add(a0);
                ASSERT_NO_FATAL_FAILURE(w.step(dt));
                EXPECT_EQ(w.diagnostics, 0);
                EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
                EXPECT_EQ(w.outOpens, 0);
                const auto& acc = w.run->nodeAcc[lif - 1];
                if (falling) {
                    // The missing input volume divided by gamma * dt gives
                    // the gap between the initial and equilibrium charges.
                    const double x = gamma * dt;
                    const double deficit = (shortTick ? 0x1p-120 : 0x1p-80) / x;
                    ExactScalar drop = a0;
                    drop.sub(acc);
                    expectWithinTwoUlps(drop.toDouble(), -std::expm1(-x) * deficit);
                } else {
                    EXPECT_EQ(acc.cmp(a0), 0);
                }
                w.expectOrder(shortTick ? "O0 O1 O2 O3 S0 S1 S2 S3 O4 S4" : "O0 O1 S0 S1 O2 S2");
                for (size_t i = 0; i < w.parts.size(); ++i)
                    w.expectChannel(inDir, w.m[0], 0, i, {{dt, 2.0 * dt}}, open, kInf);
                w.expectChannel(outDir, w.m[0], 0, w.parts.size(),
                                {{dt, shortTick ? 0x1.0000004000000p-60 : 1.0}}, open, kInf);
            }
        }
    }

    // 11.10 (T3-R8-M5). With complement 3/4, both published offers
    // are divisible by three. Each FLOW share is exactly one third of
    // its parent offer and their sum is Q/4.
    {
        ConformanceGraph w(3);
        w.convert(0, 1, 4.0);
        w.convert(1, 2, 1.0); // isolate the child's absorption in measure 2
        w.relay = w.addConcept("flow");
        const auto in = w.node(), out = w.sink(1), child = w.node(2, 0, 0, w.relay);
        w.edge(in, out);
        w.edge(out, child, 0.25, kInf, OGMR_EXIT_KIND_FLOW);
        w.amount = 0x1p1023;
        ASSERT_NO_FATAL_FAILURE(w.start());
        constexpr double first = 0x1.ffffffffffffep+1023, second = 0x1.0000000000002p+1023;
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(ExactScalar::fromPow2(1025)), 0);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 C0 O1 S1 O2 S2 C2");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, first}}, open, kInf);
        w.expectChannel(outDir, w.m[2], w.relay, 2, {{1.0, first / 3}}, depleted, kInf);
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 C0 O1 S1 O2 S2 C2 S1 C1 O3 S3 C3");
        w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, first}, {1.0, second}}, depleted, kInf);
        w.expectChannel(outDir, w.m[2], w.relay, 3, {{1.0, second / 3}}, depleted, kInf);
        ExactScalar delivered, absorbed;
        for (const auto& e : w.trace) {
            if (e.event != 'S' || e.direction != outDir) continue;
            if (e.conceptId == w.relay) delivered.add(e.budget);
            if (e.conceptId == w.out) absorbed.add(e.budget);
        }
        EXPECT_EQ(delivered.cmp(0x1p1023), 0);
        auto threeQuarters = ExactScalar::fromPow2(1024);
        threeQuarters.add(0x1p1023);
        EXPECT_EQ(absorbed.cmp(threeQuarters), 0);
        EXPECT_TRUE(w.run->ledger[1].unhandled.isZero());
        EXPECT_EQ(w.run->ledger[1].absorbed.cmp(threeQuarters), 0);
        EXPECT_EQ(w.run->ledger[1].convOut.cmp(0x1p1023), 0);
        EXPECT_EQ(w.run->ledger[2].absorbed.cmp(0x1p1023), 0);
    }
}

TEST(RuntimeConformance, Round12_AllRound9AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto inDir = OGMR_CHANNEL_DIRECTION_IN;
    constexpr auto outDir = OGMR_CHANNEL_DIRECTION_OUT;
    constexpr auto byWorld = OGMR_CLOSE_REASON_BY_WORLD;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
    constexpr int open = -1;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();

    // 12.1 (T1-R9-H1). The threshold requires both siblings. Either
    // sibling losing the rejection history would authorize another attempt.
    for (auto mode : {fixed, exact}) {
        for (double gain : {0.5, 1.0 / 3.0, 1.0}) {
            SCOPED_TRACE(mode);
            SCOPED_TRACE(gain);
            struct Feedback : ConformanceGraph { double gain; } w;
            w.gain = gain;
            const bool flow = gain == 1.0;
            const auto in = w.node(), action = w.sink(), lif = w.node(0, 1.0);
            w.edge(in, action);
            w.edge(action, lif, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
            w.edge(action, lif, flow ? 0.5 : 1.0, kInf, flow ? OGMR_EXIT_KIND_FLOW : OGMR_EXIT_KIND_REST);
            w.edge(lif, action);
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<Feedback*>(static_cast<ConformanceGraph*>(ud));
                world.record('S', *info, info->dTau, info->budget);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return 1.0;
                }
                if (info->conceptId == world.out) {
                    ++world.outSteps;
                    EXPECT_EQ(ogmrStepContextAddMatch(sc, info->locus, world.gain), OGMR_STATUS_OK);
                }
                return 0.0;
            };
            // Both exits are visible at close, before the LIF can combine them.
            w.adapter.closeChannel = [](void* ud, const OgmrChannelClose* info) {
                auto& world = *static_cast<Feedback*>(static_cast<ConformanceGraph*>(ud));
                world.record('C', *info, 0.0, 0.0, info->reason);
                if (info->conceptId != world.out) return;
                const auto& pending = world.run->pendingTokens;
                ASSERT_EQ(pending.size(), 2u);
                for (const auto& token : pending) {
                    EXPECT_FALSE(token.zeroRejected.empty());
                    EXPECT_TRUE(token.blockedAt(world.run->outChannels.front().nodeIdx));
                }
                const double match = world.gain == 1.0 ? 0.5 : world.gain;
                ExactScalar sibling(1.0);
                sibling.sub(match);
                EXPECT_EQ(pending[0].amount.cmp(sibling), 0);
                EXPECT_EQ(pending[1].amount.cmp(match), 0);
            };
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step());
            EXPECT_EQ(w.outSteps, 1);
            EXPECT_EQ(w.outOpens, 1);
            EXPECT_TRUE(w.run->nodeCleanAcc[lif - 1].isZero());
            EXPECT_TRUE(w.run->nodeAcc[lif - 1].isZero());
            EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
            EXPECT_EQ(w.run->ledger[0].unhandled.cmp(1.0), 0);
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
            EXPECT_EQ(w.diagnostics, 0);
            w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2");
            w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf);
            w.expectChannel(outDir, w.m[0], w.out, 1, {{1.0, flow ? 0.5 : 1.0}}, depleted, kInf);
            w.expectChannel(outDir, w.m[0], 0, 2, {{1.0, 1.0}}, depleted, kInf);
        }
    }

    // 12.2 (T1-R9-M1). Keep the input open at dt=0 to queue one
    // continuous unit. No new volume arrives during either drain schedule.
    for (auto kind : {OGMR_EXIT_KIND_FLOW, OGMR_EXIT_KIND_MATCH, OGMR_EXIT_KIND_REST}) {
        SCOPED_TRACE(kind);
        std::vector<double> whole;
        for (bool subdivide : {false, true}) {
            SCOPED_TRACE(subdivide);
            struct Drain : ConformanceGraph {
                OgmrExitKind kind;
                OgmrNodeId target;
            } w;
            w.kind = kind;
            w.relay = w.addConcept("relay");
            w.relayB = 2.0;
            const auto in = w.node(), relay = w.node(0, 0, 0, w.relay), lif = w.node(0, 0.5);
            w.target = lif;
            w.edge(in, relay);
            w.edge(relay, lif, 1.0, kInf, kind);
            w.edge(lif, w.sink());
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<Drain*>(static_cast<ConformanceGraph*>(ud));
                world.record('S', *info, info->dTau, info->budget);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    if (!world.keepInputs) EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return world.amount;
                }
                if (info->conceptId == world.relay) {
                    if (world.kind == OGMR_EXIT_KIND_MATCH)
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, info->locus, 1.0), OGMR_STATUS_OK);
                    return 0.0;
                }
                return info->budget;
            };
            w.adapter.closeChannel = [](void* ud, const OgmrChannelClose* info) {
                auto& world = *static_cast<Drain*>(static_cast<ConformanceGraph*>(ud));
                world.record('C', *info, 0.0, 0.0, info->reason);
                if (info->conceptId != world.relay) return;
                EXPECT_FALSE(world.run->outChannels.front().fedThisTick);
                ASSERT_EQ(world.run->pendingTokens.size(), 1u);
                world.expectToken(0, world.target, 1.0, world.run->activeTickDt, 0.5, true);
            };
            w.keepInputs = true;
            ASSERT_NO_FATAL_FAILURE(w.start(exact));
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            w.expectOrder("O0 S0 O1");
            ASSERT_EQ(w.run->outChannels.size(), 1u);
            EXPECT_TRUE(w.run->outChannels[0].hasStreamKey);
            EXPECT_EQ(w.run->outChannels[0].q.cmp(1.0), 0);
            w.amount = 0.0;
            w.keepInputs = subdivide;
            const double dt = subdivide ? 0.5 : 1.0;
            ASSERT_NO_FATAL_FAILURE(w.step(dt));
            EXPECT_EQ(w.run->ledger[0].absorbed.cmp(1.0), 0);
            EXPECT_TRUE(w.run->nodeAcc[lif - 1].isZero());
            if (subdivide) {
                w.keepInputs = false;
                ASSERT_NO_FATAL_FAILURE(w.step(0.5));
                w.expectOrder("O0 S0 O1 S0 S1 C1 O2 O3 S2 C2 S3 C3 S0 C0");
                w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}, {0.5, kInf}, {0.5, kInf}}, byWorld, kInf);
            } else {
                w.expectOrder("O0 S0 O1 S0 C0 S1 C1 O2 O3 S2 C2 S3 C3");
                w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}, {1.0, kInf}}, byWorld, kInf);
            }
            w.expectChannel(outDir, w.m[0], w.relay, 1,
                            {{0.5, kind == OGMR_EXIT_KIND_FLOW ? 0.0 : 1.0}}, depleted, kInf);
            w.expectChannel(outDir, w.m[0], w.out, 2, {{dt - 0.25, 0.5}}, depleted, kInf);
            w.expectChannel(outDir, w.m[0], w.out, 3, {{dt - 0.5, 0.5}}, depleted, kInf);
            std::vector<double> crossings;
            for (const auto& e : w.events(outDir, w.out))
                if (e.event == 'S') crossings.push_back(dt - e.dt);
            if (subdivide) EXPECT_EQ(crossings, whole);
            else whole = crossings;
            EXPECT_TRUE(w.run->ledger[0].unhandled.isZero());
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
            EXPECT_EQ(w.diagnostics, 0);
        }
    }

    // 12.3 (T1-R9-M2). A finite input retains its full [0,1] support
    // through open rejection. Only the instantaneous input reaches theta.
    for (auto mode : {fixed, exact}) {
        enum class Support { Full, FirstHalf, Impulse };
        for (auto support : {Support::Full, Support::FirstHalf, Support::Impulse}) {
            SCOPED_TRACE(mode == fixed ? "12.3 FIXED" : "12.3 EXACT_SUBSTEP");
            const bool clipped = support == Support::FirstHalf;
            const bool continuous = support != Support::Impulse;
            SCOPED_TRACE(clipped ? "pipe active on [0, 0.5], dt=1" : continuous ? "full tick" : "impulse");
            const double pipe = clipped ? 2.0 : kInf;
            ConformanceGraph w;
            w.relay = w.addConcept("pulse");
            const auto in = w.node(), action = w.sink(), lif = w.node(0, 1.0, 1.0);
            w.edge(in, action, 1.0, pipe);
            w.edge(action, lif, 1.0, kInf, OGMR_EXIT_KIND_REST);
            w.edge(lif, w.node(0, 0, 0, w.relay));
            w.rejectOut = true;
            w.inB = support == Support::Full ? 1.0 : kInf;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step());
            w.expectOrder(continuous ? "O0 S0 C0 O1 C1 O2 S2" : "O0 S0 C0 O1 C1 O2 S2 C2");
            w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, w.inB}}, byWorld, pipe);
            w.expectChannel(outDir, w.m[0], w.out, 1, {}, byWorld, pipe);
            const auto& retained = w.run->nodeAcc[lif - 1];
            const auto& ledger = w.run->ledger[0];
            if (continuous) {
                EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
                // EXACT_SUBSTEP decays the clipped stream across the idle second half [0.5, 1];
                // FIXED performs Stage-1 decay before Stage-2 pipe delivery, retaining (1 - e^-0.5)/0.5.
                // Both strictly distinguish clipped [0, 0.5] support from full-tick [0, 1] (1 - e^-1).
                const double expectedRetained = clipped
                    ? (mode == exact ? std::exp(-0.5) * -std::expm1(-0.5) / 0.5 : -std::expm1(-0.5) / 0.5)
                    : -std::expm1(-1.0);
                if (clipped) {
                    expectWithinTwoUlps(retained.toDouble(), expectedRetained);
                } else {
                    EXPECT_EQ(retained.toDouble(), expectedRetained);
                }
                EXPECT_LT(retained.cmp(1.0), 0);
                const double expectedLeak = clipped
                    ? (mode == exact ? 0.5226975629176178 : 0.21306131942526685)
                    : std::exp(-1.0);
                EXPECT_EQ(ledger.unhandled.toDouble(), expectedLeak);
                ExactScalar lost(1.0);
                lost.sub(retained);
                EXPECT_EQ(ledger.unhandled.cmp(lost), 0);
                EXPECT_TRUE(ledger.absorbed.isZero());
                w.expectChannel(outDir, w.m[0], 0, 2, {{clipped ? 0.5 : 1.0, lost.toDouble()}}, open, kInf);
            } else {
                EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
                EXPECT_TRUE(retained.isZero());
                EXPECT_TRUE(ledger.unhandled.isZero());
                EXPECT_EQ(ledger.absorbed.cmp(1.0), 0);
                w.expectChannel(outDir, w.m[0], w.relay, 2, {{1.0, 1.0}}, depleted, kInf);
            }
            EXPECT_EQ(w.diagnostics, 0);
        }
        // T4-R10-L2. Split at the pipe's exhaustion time to check the
        // contribution of each half to the same end-of-tick balance.
        {
            SCOPED_TRACE("12.3 split at t=0.5");
            SCOPED_TRACE(mode);
            ConformanceGraph w;
            const auto in = w.node(), action = w.sink(), lif = w.node(0, 1.0, 1.0);
            w.edge(in, action, 1.0, 2.0);
            w.edge(action, lif, 1.0, kInf, OGMR_EXIT_KIND_REST);
            w.rejectOut = true;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            const auto& retained = w.run->nodeAcc[lif - 1];
            const auto& ledger = w.run->ledger[0];
            const auto mid = retained;
            expectWithinTwoUlps(mid.toDouble(), -std::expm1(-0.5) / 0.5);
            ExactScalar first(1.0);
            first.sub(mid);
            EXPECT_EQ(ledger.unhandled.cmp(first), 0);
            w.expectOrder("O0 S0 C0 O1 C1 O2 S2");
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            expectWithinTwoUlps(retained.toDouble(), std::exp(-0.5) * -std::expm1(-0.5) / 0.5);
            auto second = mid;
            second.sub(retained);
            auto lost = first;
            lost.add(second);
            EXPECT_EQ(ledger.unhandled.cmp(lost), 0);
            EXPECT_TRUE(ledger.absorbed.isZero());
            EXPECT_EQ(w.diagnostics, 0);
            w.expectOrder("O0 S0 C0 O1 C1 O2 S2 S2");
            w.expectChannel(inDir, w.m[0], 0, 0, {{0.5, kInf}}, byWorld, 2.0);
            w.expectChannel(outDir, w.m[0], w.out, 1, {}, byWorld, 2.0);
            w.expectChannel(outDir, w.m[0], 0, 2, {{0.5, first.toDouble()}, {0.5, second.toDouble()}}, open, kInf);
        }
    }

    // 12.4 (T2-R9-M1). Scale down before entering the loop, then
    // recover the exit via two exact powers of two. Tick zero isolates
    // the first split from the first service of the finite return.
    for (int scale : {0, 1}) {
        SCOPED_TRACE(scale);
        ConformanceGraph w(4);
        w.convert(0, 1, 0x1p-14);
        w.convert(1, 2, 0x1p489);
        w.convert(2, 3, 0x1p600);
        const auto in = w.node(), r = w.node(1);
        w.edge(in, r);
        w.edge(r, r, 0.75, 1.0);
        w.edge(r, w.sink(3), 0.25);
        w.amount = std::ldexp(tiny, scale);
        ASSERT_NO_FATAL_FAILURE(w.start());
        const auto initial = ExactScalar::fromPow2(scale - 1088);
        auto held = initial;
        double pulse = scale ? 1.0 : 0.5;
        ExactScalar total;
        for (int tick = 0; tick <= 4; ++tick) {
            SCOPED_TRACE(tick);
            ASSERT_NO_FATAL_FAILURE(w.step(tick ? 1.0 : 0.0));
            total.add(pulse);
            ExactScalar debit;
            ogmr::detail::exactMulDouble(held, 0.25, debit);
            held.sub(debit);
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            EXPECT_EQ(w.run->intBufs[0].q.cmp(held), 0);
            EXPECT_EQ(w.run->ledger[1].convIn.cmp(initial), 0);
            EXPECT_EQ(w.run->ledger[3].absorbed.cmp(total), 0);
            EXPECT_EQ(w.delivered, total.toDouble());
            EXPECT_EQ(w.diagnostics, 0);
            for (const auto& l : w.run->ledger) EXPECT_TRUE(l.unhandled.isZero());
            pulse *= 0.75;
        }
        w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 S2 S2 S2");
        w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}}, byWorld, 0x1p14 / 0.75);
        const double first = scale ? 1.0 : 0.5;
        w.expectChannel(outDir, w.m[3], w.out, 1, {{0.0, first}}, depleted, kInf);
        w.expectChannel(outDir, w.m[3], w.out, 2,
                        {{tiny, first * 0.75}, {tiny, first * 0.5625},
                         {tiny, first * 0.421875}, {tiny, first * 0.31640625}}, open, kInf);
    }

    // 12.5 (T2-R9-M2). At rate 4 theta / 3 the first threshold
    // crossing solves exp(-tau) = 1/4. Scale before projecting the tail.
    double smallTau = 0.0;
    for (double theta : {tiny, 0x1p-53}) {
        SCOPED_TRACE(theta);
        ConformanceGraph w;
        const auto lif = w.node(0, theta, 1.0);
        w.edge(lif, w.sink());
        w.amount = w.inB = 2.0 * theta;
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(1.5));
        ASSERT_EQ(w.outSteps, 1);
        const double tau = 1.5 - w.outDt;
        expectWithinTwoUlps(tau, std::log(4.0));
        if (theta == tiny) smallTau = tau;
        else expectWithinTwoUlps(tau, smallTau);
        // The first binary64 time at or above ln(4) is the upper
        // endpoint of its adjacent-double bracket.
        constexpr double crossing = 0x1.62e42fefa39f0p+0;
        constexpr double rem = 1.5 - crossing;
        EXPECT_EQ(w.outDt, rem);
        const auto& ledger = w.run->ledger[0];
        EXPECT_EQ(ledger.absorbed.cmp(theta), 0);
        auto lost = ExactScalar(theta);
        lost.sub(w.run->nodeAcc[lif - 1]);
        EXPECT_EQ(ledger.unhandled.cmp(lost), 0);
        ExactScalar scaledTail, scaledLoss;
        const double factor = theta == tiny ? 0x1p1021 : 1.0;
        ogmr::detail::exactMulDouble(w.run->nodeAcc[lif - 1], factor, scaledTail);
        ogmr::detail::exactMulDouble(lost, factor, scaledLoss);
        // Single rounding of (4/3) * (1 - exp(-rem)) * 2^-53.
        constexpr double tail = 0x1.257d84918bf5cp-56;
        expectWithinTwoUlps(scaledTail.toDouble(), tail);
        expectWithinTwoUlps(scaledLoss.toDouble(), 0x1p-53 - tail);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 C0 O1 O2 S2 C2 S1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.5, 3.0 * theta}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], 0, 1, {{crossing, theta == tiny ? tiny : 0x1p-53 - tail}}, open, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 2, {{rem, theta}}, depleted, kInf);
    }

    // 12.6 (T3-R9-H1). D is one quantum short of firing. With no
    // dissipative exit the only trap is T, two hops away through P.
    {
        ConformanceGraph w;
        const auto in = w.node(), r = w.node(), p = w.node();
        const auto d = w.node(0, tiny), t = w.node(0, tiny);
        w.edge(in, r, 0x1p-14);
        w.edge(r, d, 0.5);
        w.edge(r, p, 0.5, 1.0);
        w.edge(p, r, 0.75, 1.0);
        w.edge(p, t, 0.25);
        w.edge(d, r);
        w.edge(t, r);
        w.amount = tiny;
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start());
        const auto unit = ExactScalar::fromPow2(-1088);
        ExactScalar armed(tiny);
        armed.sub(unit);
        w.run->nodeAcc[d - 1].add(armed);
        w.run->nodeCleanAcc[d - 1].add(armed);
        w.run->ledger[0].inflow.add(armed);
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        EXPECT_EQ(w.run->nodeAcc[d - 1].cmp(armed), 0);
        EXPECT_TRUE(w.run->nodeAcc[t - 1].isZero());
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].targetNode, p - 1);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(unit), 0);
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.run->nodeAcc[d - 1].cmp(armed), 0);
        EXPECT_EQ(w.run->nodeAcc[t - 1].cmp(unit), 0);
        EXPECT_EQ(w.run->physicalHeldExact(0).cmp(tiny), 0);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(armed), 0);
        EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
        EXPECT_TRUE(w.run->pendingTokens.empty());
        for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 O1 S1 S0 C1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}, {1.0, kInf}}, open, 32768.0);
        w.expectChannel(outDir, w.m[0], 0, 1, {{0.0, tiny}}, depleted, kInf);
    }

    // 12.6 (T4-R10-M1). Both finite successors are one hop from a LIF.
    // Only Y leads to a LIF that can retain the quantum without firing.
    {
        ConformanceGraph w;
        const auto in = w.node(), r = w.node(), x = w.node(), y = w.node();
        const auto d = w.node(0, tiny), t = w.node(0, tiny);
        w.edge(in, r, 0x1p-14);
        w.edge(r, x, 0.75, 1.0);
        w.edge(r, y, 0.25, 1.0);
        w.edge(x, d);
        w.edge(y, t);
        w.edge(d, r);
        w.edge(t, r);
        w.amount = tiny;
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start());
        EXPECT_EQ(w.graph->fallbackDist[x - 1], 1u);
        EXPECT_EQ(w.graph->fallbackDist[y - 1], 1u);
        const auto unit = ExactScalar::fromPow2(-1088);
        ExactScalar armed(tiny);
        armed.sub(unit);
        w.run->nodeAcc[d - 1].add(armed);
        w.run->nodeCleanAcc[d - 1].add(armed);
        w.run->ledger[0].inflow.add(armed);
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs[0].targetNode, y - 1);
        EXPECT_EQ(w.run->intBufs[0].q.cmp(unit), 0);
        EXPECT_EQ(w.run->nodeAcc[d - 1].cmp(armed), 0);
        EXPECT_TRUE(w.run->nodeAcc[t - 1].isZero());
        w.expectOrder("O0 S0 O1 S1");
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.step());
        EXPECT_EQ(w.run->nodeAcc[d - 1].cmp(armed), 0);
        EXPECT_EQ(w.run->nodeAcc[t - 1].cmp(unit), 0);
        EXPECT_EQ(w.run->physicalHeldExact(0).cmp(tiny), 0);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(armed), 0);
        EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
        EXPECT_TRUE(w.run->pendingTokens.empty());
        for (const auto& b : w.run->intBufs) EXPECT_TRUE(b.q.isZero());
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 O1 S1 S0 C1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}, {1.0, kInf}}, open, 0x1p14 / 0.75);
        w.expectChannel(outDir, w.m[0], 0, 1, {{0.0, tiny}}, depleted, kInf);
    }

    // 12.7 (T3-R9-M1). The initial charge decays below the grid.
    // The surviving stream charge is bounded by its equilibrium 1/4096.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto lif = w.node(0, 0x1p1001, 4096.0);
        w.edge(lif, w.sink());
        w.inB = 1.0;
        w.keepInputs = true; // Prevent the terminal subthreshold flush.
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        w.run->nodeAcc[lif - 1].add(0x1p1000);
        w.run->nodeCleanAcc[lif - 1].add(0x1p1000);
        w.run->ledger[0].inflow.add(0x1p1000);
        ASSERT_NO_FATAL_FAILURE(w.step());
        const auto& acc = w.run->nodeAcc[lif - 1];
        ExactScalar lower(0x1p-12);
        lower.sub(0x1p-912);
        EXPECT_GT(acc.cmp(lower), 0);
        EXPECT_LE(acc.cmp(0x1p-12), 0);
        EXPECT_EQ(acc.toDouble(), 0x1p-12);
        ExactScalar lost(0x1p1000);
        lost.add(1.0);
        lost.sub(acc);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(lost), 0);
        EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 O1 S1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, 1.0}}, open, kInf);
        w.expectChannel(outDir, w.m[0], 0, 1, {{1.0, 0x1p1000}}, open, kInf);
    }

    // 12.8 (T3-R9-M2). The finite pipe spreads a 49-unit impulse
    // over [0,49]. The other source supplies exactly two over [0,98].
    {
        // Two routers, one aligned prefix, one firing, its OUT
        // activation and settlement, and one suffix exhaust the fuel.
        ConformanceGraph w(1, 7u);
        const auto a = w.node(), b = w.node(), lif = w.node(0, 50.0);
        w.edge(a, lif);
        w.edge(b, lif, 1.0, 1.0);
        w.edge(lif, w.sink());
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (info->channel == world.handles.front()) return 2.0;
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 49.0;
            }
            ++world.outSteps;
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(98.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(50.0), 0);
        EXPECT_TRUE(w.run->ledger[0].unhandled.isZero());
        EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(1.0), 0);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        w.expectOrder("O0 O1 S0 S1 C1 O2 S2 C2");
        w.expectChannel(inDir, w.m[0], 0, 0, {{98.0, kInf}}, open, kInf);
        w.expectChannel(inDir, w.m[0], 0, 1, {{98.0, kInf}}, byWorld, 1.0);
        w.expectChannel(outDir, w.m[0], w.out, 2, {{49.0, 50.0}}, depleted, kInf);
    }

    // 12.9 (T3-R9-M3). Parent and child use different measures so
    // the exact child tails cannot conceal even one bit of parent REST.
    for (bool cancel : {false, true}) {
        SCOPED_TRACE(cancel);
        ConformanceGraph w(3);
        w.convert(0, 1, 16.0);
        w.convert(1, 2, 1.0);
        w.relay = w.addConcept("flow");
        const auto in = w.node(), parent = w.sink(1), child = w.node(2, 0, 0, w.relay);
        w.edge(in, parent);
        w.edge(parent, child, 0.3, kInf, OGMR_EXIT_KIND_FLOW);
        w.amount = 0x1p1023;
        ASSERT_NO_FATAL_FAILURE(w.start());
        constexpr double cap = 0x1.ffffffffffffep+1023;
        constexpr double last = 0x1.333333333333ep+1023;
        const auto q = ExactScalar::fromPow2(1027);
        ExactScalar expectedFlow;
        for (int i = 0; i < 16; ++i) expectedFlow.add(std::ldexp(0.3, 1023));
        auto expectedParent = q;
        expectedParent.sub(expectedFlow);
        // 1 - w = D / 2^54. Rounding each fresh debit up to a multiple
        // of 2^-64 leaves a credit in units of 2^-118. In those units
        // the new credit is (old credit - cap) mod D.
        constexpr uint64_t d = (uint64_t{1} << 54) - 5404319552844595ULL;
        uint64_t capMod = (uint64_t{1} << 53) - 2;
        for (int bit = 0; bit < 971 + 118; ++bit) capMod = (2 * capMod) % d;
        uint64_t credit = 0;
        ExactScalar offered;
        const auto& ledger = w.run->ledger;
        for (size_t tick = 0; tick < 6; ++tick) {
            SCOPED_TRACE(tick);
            ASSERT_NO_FATAL_FAILURE(w.step());
            const bool finalTick = tick == 5;
            offered.add(finalTick ? last : cap);
            EXPECT_EQ(ledger[1].convIn.cmp(q), 0);
            EXPECT_EQ(ledger[1].absorbed.cmp(offered), 0);
            EXPECT_TRUE(ledger[1].unhandled.isZero());
            EXPECT_EQ(ledger[1].convOut.cmp(ledger[2].convIn), 0);
            EXPECT_EQ(w.diagnostics, 0);
            const size_t ordinal = 2 + 2 * tick;
            w.expectChannel(outDir, w.m[2], w.relay, ordinal,
                            {{1.0, finalTick ? 0x1.0750750750759p+1022 : 0x1.b6db6db6db6d9p+1022}}, depleted, kInf);
            w.expectChannel(outDir, w.m[2], 0, ordinal + 1,
                            {{1.0, finalTick ? 0x1.e0a72f053977ap+968 : 0x1.397829cbc14e8p+968}}, depleted, kInf);
            ASSERT_FALSE(w.run->outChannels.empty());
            const auto& ch = w.run->outChannels.front();
            if (finalTick) {
                EXPECT_TRUE(ch.closed);
                EXPECT_TRUE(ch.q.isZero());
                EXPECT_TRUE(ch.flowFreeCarry.isZero());
                EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
                break;
            }
            ASSERT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
            ASSERT_FALSE(ch.closed);
            ASSERT_TRUE(ch.flowFreeCarry.isPositive());
            EXPECT_LT(ch.flowFreeCarry.cmp(ch.q), 0);
            credit = (credit + d - capMod) % d;
            ExactScalar delta(std::ldexp(static_cast<double>(credit >> 1), -117));
            if (credit & 1) delta.add(0x1p-118);
            EXPECT_EQ(ch.flowFreeCarry.cmp(delta), 0);
            if (cancel) {
                const auto before = w.memory.ops;
                w.memory.failAt = before;
                const auto status = ogmrRunCancel(w.run);
                w.memory.failAt = SIZE_MAX;
                EXPECT_EQ(w.memory.ops, before);
                ASSERT_EQ(status, OGMR_STATUS_OK);
                EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_CANCELLED);
                EXPECT_TRUE(ch.closed);
                EXPECT_TRUE(ch.flowFreeCarry.isZero());
                EXPECT_EQ(w.diagnostics, 0);
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
                break;
            }
        }
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf);
        if (cancel) {
            w.expectOrder("O0 S0 C0 O1 S1 O2 S2 O3 S3 C3 C2 C1");
            w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, cap}}, OGMR_CLOSE_REASON_CANCELLED, kInf);
        } else {
            w.expectOrder("O0 S0 C0 O1 S1 O2 S2 O3 S3 C3 C2 S1 O4 S4 O5 S5 C5 C4 "
                          "S1 O6 S6 O7 S7 C7 C6 S1 O8 S8 O9 S9 C9 C8 "
                          "S1 O10 S10 O11 S11 C11 C10 S1 C1 O12 S12 O13 S13 C13 C12");
            w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, cap}, {1.0, cap}, {1.0, cap},
                                                      {1.0, cap}, {1.0, cap}, {1.0, last}}, depleted, kInf);
            ExactScalar childOffers;
            for (const auto& e : w.events(outDir, w.relay))
                if (e.event == 'S') childOffers.add(e.budget);
            EXPECT_EQ(ledger[2].absorbed.cmp(childOffers), 0);
            auto expectedChildUnhandled = expectedFlow;
            expectedChildUnhandled.sub(childOffers);
            EXPECT_EQ(ledger[2].unhandled.cmp(expectedChildUnhandled), 0);
            EXPECT_EQ(ledger[1].convOut.cmp(expectedFlow), 0);
            EXPECT_EQ(ledger[1].absorbed.cmp(expectedParent), 0);
            EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        }
    }
}
} // namespace
