#include "conformance_harness.hpp"

namespace {

using namespace ogmr::test;
TEST(RuntimeConformance, Round13_AllRound10AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto inDir = OGMR_CHANNEL_DIRECTION_IN;
    constexpr auto outDir = OGMR_CHANNEL_DIRECTION_OUT;
    constexpr auto byWorld = OGMR_CLOSE_REASON_BY_WORLD;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
    constexpr int open = -1;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();
    constexpr double maxD = std::numeric_limits<double>::max();
    const auto unit = ExactScalar::fromPow2(-1088);

    // 13.1 (T1-R9-H1). The larger sibling brings A back to the action.
    // Both siblings must remember the incoming A and the replacement B.
    enum class Feedback { Rest, Flow, Distinct };
    for (auto mode : {fixed, exact}) {
        for (auto path : {Feedback::Rest, Feedback::Flow, Feedback::Distinct}) {
            SCOPED_TRACE(mode);
            SCOPED_TRACE(static_cast<int>(path));
            struct FeedbackGraph : ConformanceGraph {
                Feedback path;
                int probes = 0;
                void probeCommit() {
                    // A fuel debit ends the current activation. Subsequent
                    // activations may allocate while staging their callbacks.
                    ++probes;
                    memory.watchFuel = &run->activeTickFuel;
                    memory.dispatchFuel = run->activeTickFuel;
                }
            } w;
            w.path = path;
            const bool distinct = path == Feedback::Distinct;
            const bool flow = path == Feedback::Flow;
            const auto in = w.node(), action = w.sink(), lif = w.node(0, 1.0);
            w.edge(in, action);
            w.edge(action, lif, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
            if (!distinct)
                w.edge(action, lif, flow ? 1.0 / 3.0 : 1.0, kInf, flow ? OGMR_EXIT_KIND_FLOW : OGMR_EXIT_KIND_REST);
            w.edge(lif, action);
            w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                auto& world = *static_cast<FeedbackGraph*>(static_cast<ConformanceGraph*>(ud));
                world.record('O', *info, 0.0, info->topologyBandwidth);
                if (info->conceptId == world.out) {
                    if (++world.outOpens == 1)
                        EXPECT_EQ(ogmrOpenContextSetLocus(oc, bvStr("B")), OGMR_STATUS_OK);
                    world.probeCommit();
                }
                return kInf;
            };
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<FeedbackGraph*>(static_cast<ConformanceGraph*>(ud));
                world.record('S', *info, info->dTau, info->budget);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return 1.0;
                }
                if (!info->conceptId) return 0.0;
                const bool accept = ++world.outSteps == 2 && world.path == Feedback::Distinct;
                if (!accept) {
                    const auto* hit = world.path == Feedback::Distinct ? "C" : "A";
                    const double gain = world.path == Feedback::Rest ? 2.0 / 3.0 : 1.0;
                    EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr(hit), gain), OGMR_STATUS_OK);
                }
                world.probeCommit();
                return accept ? info->budget : 0.0;
            };
            w.adapter.closeChannel = [](void* ud, const OgmrChannelClose* info) {
                auto& world = *static_cast<FeedbackGraph*>(static_cast<ConformanceGraph*>(ud));
                world.record('C', *info, 0.0, 0.0, info->reason);
                if (info->conceptId != world.out || world.path == Feedback::Distinct) return;
                const auto& pending = world.run->pendingTokens;
                ASSERT_EQ(pending.size(), 2u);
                ExactScalar matched(1.0);
                if (world.path == Feedback::Flow) matched.sub(1.0 / 3.0);
                else matched.set(2.0 / 3.0);
                ExactScalar sibling(1.0);
                sibling.sub(matched);
                const size_t hit = world.path == Feedback::Flow ? 0 : 1;
                EXPECT_EQ(pending[1 - hit].amount.cmp(sibling), 0);
                EXPECT_EQ(pending[hit].amount.cmp(matched), 0);
                EXPECT_EQ(strFromView(pending[1 - hit].locus.view()), "B");
                EXPECT_EQ(strFromView(pending[hit].locus.view()), "A");
                const auto node = world.run->outChannels.front().nodeIdx;
                for (const auto& token : pending) {
                    for (auto locus : {"A", "B"}) {
                        auto visit = ogmr::detail::ZeroVisit::matchVisit(node, token.locus);
                        visit.locus->assign(bvStr(locus));
                        EXPECT_NE(std::find(token.zeroRejected.begin(), token.zeroRejected.end(), visit),
                                  token.zeroRejected.end());
                    }
                }
            };
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("A")));
            ASSERT_NO_FATAL_FAILURE(w.step());
            w.memory.watchFuel = nullptr;
            EXPECT_EQ(w.probes, distinct ? 4 : 2);
            EXPECT_EQ(w.memory.commitAllocations, 0u);
            EXPECT_EQ(w.outOpens, distinct ? 2 : 1);
            EXPECT_EQ(w.outSteps, w.outOpens);
            EXPECT_TRUE(w.run->pendingTokens.empty());
            EXPECT_TRUE(w.run->nodeAcc[lif - 1].isZero());
            ASSERT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
            for (int i = 0; i < 2; ++i) {
                EXPECT_EQ(ogmrRunStep(w.run, 1.0), OGMR_STATUS_INVALID_STATE);
                EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
                EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
            }
            EXPECT_EQ(w.run->ledger[0].absorbed.cmp(distinct ? 1.0 : 0.0), 0);
            EXPECT_EQ(w.run->ledger[0].unhandled.cmp(distinct ? 0.0 : 1.0), 0);
            EXPECT_EQ(w.diagnostics, 0);
            w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2");
            w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, kInf, "A", "A", "A");
            w.expectChannel(outDir, w.m[0], w.out, 1, {{1.0, flow ? 2.0 / 3.0 : 1.0}}, depleted, kInf, "A", "B", "B");
            const char* final = distinct ? "C" : "A";
            w.expectChannel(outDir, w.m[0], distinct ? w.out : 0, 2, {{1.0, 1.0}}, depleted, kInf, final, final, final);
        }
    }

    // 13.2 (T1-R10-M1). The final half unit drains from backlog alone.
    // The terminal duration must follow service even when the relay closes.
    for (auto mode : {fixed, exact}) {
        for (double dt : {0.5, 1.0, 2.0}) {
            for (bool match : {false, true}) {
                for (bool close : {false, true}) {
                    SCOPED_TRACE(mode);
                    SCOPED_TRACE(dt);
                    SCOPED_TRACE(match);
                    SCOPED_TRACE(close);
                    struct Drain : ConformanceGraph { bool match, close; } w;
                    w.match = match;
                    w.close = close;
                    const auto in = w.node();
                    w.edge(in, w.sink(), 1.0, 2.0);
                    w.outB = 1.0;
                    w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                        auto& world = *static_cast<Drain*>(static_cast<ConformanceGraph*>(ud));
                        world.record('S', *info, info->dTau, info->budget);
                        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                            EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                            return 1.5;
                        }
                        if (!info->conceptId) return 0.0;
                        if (++world.outSteps == 1) return info->budget;
                        if (world.match)
                            EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("hit"), 1.0), OGMR_STATUS_OK);
                        if (world.close) EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                        return 0.0;
                    };
                    ASSERT_NO_FATAL_FAILURE(w.start(mode));
                    ASSERT_NO_FATAL_FAILURE(w.step());
                    w.expectOrder("O0 S0 C0 O1 S1");
                    ASSERT_EQ(w.run->outChannels.size(), 1u);
                    EXPECT_TRUE(w.run->outChannels.front().hasStreamKey);
                    EXPECT_EQ(w.run->outChannels.front().q.cmp(0.5), 0);
                    EXPECT_EQ(w.run->ledger[0].absorbed.cmp(1.0), 0);
                    EXPECT_TRUE(w.run->ledger[0].unhandled.isZero());
                    ASSERT_NO_FATAL_FAILURE(w.step(dt));
                    ASSERT_EQ(w.run->outChannels.size(), 1u);
                    EXPECT_FALSE(w.run->outChannels.front().fedThisTick);
                    EXPECT_TRUE(w.run->outChannels.front().q.isZero());
                    EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
                    EXPECT_EQ(w.run->ledger[0].absorbed.cmp(1.0), 0);
                    EXPECT_EQ(w.run->ledger[0].unhandled.cmp(0.5), 0);
                    EXPECT_EQ(w.diagnostics, 0);
                    w.expectOrder("O0 S0 C0 O1 S1 S1 O2 C1 S2 C2");
                    w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, 2.0);
                    w.expectChannel(outDir, w.m[0], w.out, 1, {{1.0, 1.0}, {0.5, 0.5}}, close ? byWorld : depleted, 2.0);
                    const char* locus = match ? "hit" : "";
                    w.expectChannel(outDir, w.m[0], 0, 2, {{0.5, 0.5}}, depleted, kInf, locus, locus, locus);
                }
            }
        }
    }

    // 13.3 (T1-R10-M2). Keep the source alive to distinguish a persistent
    // terminal channel from a discrete three-callback notification.
    enum class Rejection { Settle, Immediate, Clipped, Impulse };
    for (auto mode : {fixed, exact}) {
        for (auto path : {Rejection::Settle, Rejection::Immediate, Rejection::Clipped, Rejection::Impulse}) {
            SCOPED_TRACE(mode);
            SCOPED_TRACE(static_cast<int>(path));
            const bool settle = path == Rejection::Settle;
            const bool clipped = path == Rejection::Clipped;
            const bool impulse = path == Rejection::Impulse;
            const double pipe = clipped ? 2.0 : kInf;
            ConformanceGraph w;
            const auto in = w.node();
            w.edge(in, w.sink(), 1.0, pipe);
            w.inB = clipped || impulse ? kInf : 1.0;
            w.keepInputs = !impulse && !clipped;
            w.consumeZero = settle;
            w.rejectOut = !settle;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step());
            EXPECT_EQ(w.run->ledger[0].unhandled.cmp(1.0), 0);
            if (impulse || clipped) {
                w.expectOrder("O0 S0 C0 O1 C1 O2 S2 C2");
                w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, kInf}}, byWorld, pipe);
                w.expectChannel(outDir, w.m[0], w.out, 1, {}, byWorld, pipe);
                w.expectSpill(w.m[0], clipped ? 0.5 : 1.0, 1.0);
                EXPECT_EQ(w.run->unhandledChs.size(), clipped ? 1u : 0u);
            } else {
                w.expectOrder(settle ? "O0 S0 O1 S1 O2 S2" : "O0 S0 O1 C1 O2 S2");
                w.expectSpill(w.m[0], 1.0, 1.0, false);
                ASSERT_EQ(w.run->unhandledChs.size(), 1u);
                EXPECT_FALSE(w.run->unhandledChs.front().closed);
                w.keepInputs = false;
                ASSERT_NO_FATAL_FAILURE(w.step());
                w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, w.inB}, {1.0, w.inB}}, byWorld, pipe);
                if (settle) {
                    w.expectOrder("O0 S0 O1 S1 O2 S2 S0 C0 S1 S2 C1 C2");
                    w.expectChannel(outDir, w.m[0], w.out, 1, {{1.0, 1.0}, {1.0, 1.0}}, depleted, kInf);
                } else {
                    w.expectOrder("O0 S0 O1 C1 O2 S2 S0 C0 O3 C3 S2 C2");
                    w.expectChannel(outDir, w.m[0], w.out, 1, {}, byWorld, kInf);
                    w.expectChannel(outDir, w.m[0], w.out, 3, {}, byWorld, kInf);
                }
                w.expectChannel(outDir, w.m[0], 0, 2, {{1.0, 1.0}, {1.0, 1.0}}, depleted, kInf);
            }
            EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
            EXPECT_EQ(w.run->ledger[0].unhandled.cmp(impulse || clipped ? 1.0 : 2.0), 0);
            EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
            EXPECT_EQ(w.diagnostics, 0);
        }
    }

    // 13.4 (T2-R10-M1). The dormant LIF closes a structural cycle even
    // though this tick only the finite self edge carries feedback.
    {
        ConformanceGraph w(4);
        w.convert(0, 1, 0x1p-14);
        w.convert(1, 2, 0x1p489);
        w.convert(2, 3, 0x1p600);
        const auto in = w.node(), r = w.node(1), lif = w.node(1, 1.0);
        w.edge(in, r);
        w.edge(r, r, 0.5, 1.0);
        w.edge(r, lif, 0.25);
        w.edge(lif, r);
        w.edge(r, w.sink(3), 0.25);
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        EXPECT_EQ(w.graph->nodeExitConvShift[r - 1], 1090);
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs.front().targetNode, r - 1);
        EXPECT_EQ(w.run->intBufs.front().q.cmp(ExactScalar::fromPow2(-1089)), 0);
        const auto quarter = ExactScalar::fromPow2(-1090);
        EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(quarter), 0);
        EXPECT_EQ(w.run->ledger[1].convIn.cmp(unit), 0);
        EXPECT_EQ(w.run->ledger[1].convOut.cmp(quarter), 0);
        EXPECT_EQ(w.run->ledger[3].absorbed.cmp(0.5), 0);
        EXPECT_EQ(w.delivered, 0.5);
        for (const auto& l : w.run->ledger) EXPECT_TRUE(l.unhandled.isZero());
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 C0 O1 S1 C1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}}, byWorld, 32768.0);
        w.expectChannel(outDir, w.m[3], w.out, 1, {{0.0, 0.5}}, depleted, kInf);
    }

    // 13.5 (T2-R10-M2). The entry split supplies one grid unit.
    // No conversion is on the path to the exit.
    for (double rate : {0.0, 1.0, 0x1p-100, 0x1p500}) {
        SCOPED_TRACE(rate);
        ConformanceGraph w(rate ? 2 : 1);
        if (rate) w.convert(0, 1, rate);
        const auto in = w.node(), r = w.node();
        w.edge(in, r, 0x1p-14);
        w.edge(r, r, 1.0 - 0x1p-53, 1.0);
        w.edge(r, w.sink(), 0x1p-53);
        w.amount = tiny;
        ASSERT_NO_FATAL_FAILURE(w.start());
        EXPECT_EQ(w.graph->nodeExitConvShift[r - 1], 0);
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        EXPECT_TRUE(w.run->intBufs.empty());
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.sawGridUnit);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(tiny), 0);
        EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
        EXPECT_TRUE(w.run->ledger[0].convOut.isZero());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 O3 S3 C3 C2");
        w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}}, byWorld, 0x1p14 / (1.0 - 0x1p-53));
        w.expectChannel(outDir, w.m[0], 0, 1, {{0.0, tiny}}, depleted, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 2, {{0.0, 0.0}}, depleted, kInf);
        w.expectChannel(outDir, w.m[0], 0, 3, {{0.0, 0.0}}, depleted, kInf);
    }

    // 13.6 (T3-R10-H1). A path to the only retaining LIF crosses a
    // firing LIF. Choosing P instead would spend the tick cycling back to R.
    {
        ConformanceGraph w;
        const auto in = w.node(), r = w.node(), p = w.node();
        const auto d = w.node(0, tiny), t = w.node(0, 2 * tiny);
        w.edge(in, r, 0x1p-14);
        w.edge(r, p, 0.5);
        w.edge(r, d, 0.5);
        w.edge(p, r);
        w.edge(d, t);
        w.edge(t, r, 1.0, 1.0);
        w.amount = tiny;
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start());
        ExactScalar armed(tiny);
        armed.sub(unit);
        w.run->nodeAcc[d - 1].add(armed);
        w.run->nodeCleanAcc[d - 1].add(armed);
        w.run->ledger[0].inflow.add(armed);
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        EXPECT_TRUE(w.run->nodeAcc[d - 1].isZero());
        EXPECT_TRUE(w.run->nodeCleanAcc[d - 1].isZero());
        EXPECT_EQ(w.run->nodeAcc[t - 1].cmp(tiny), 0);
        EXPECT_EQ(w.run->nodeCleanAcc[t - 1].cmp(tiny), 0);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(armed), 0);
        EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_TRUE(w.run->intBufs.empty());
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 O1 S1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{0.0, kInf}}, open, kInf);
        w.expectChannel(outDir, w.m[0], 0, 1, {{0.0, tiny}}, open, kInf);
    }

    // 13.7 (T3-R10-M1). Opening the leak observes the committed decay.
    // Fail the next allocation, before crediting any of the input.
    {
        ConformanceGraph w;
        const auto lif = w.node(0, 1.25, 1.0);
        w.edge(lif, w.sink());
        w.inB = 1.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return world.inB;
            if (!info->conceptId) world.memory.failAt = world.memory.ops;
            return kInf;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(fixed));
        w.run->nodeAcc[lif - 1].add(1.0);
        w.run->nodeCleanAcc[lif - 1].add(1.0);
        w.run->ledger[0].inflow.add(1.0);
        const auto status = ogmrRunStep(w.run, 1.0);
        w.memory.failAt = SIZE_MAX;
        ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        EXPECT_EQ(w.run->nodeRemDecayDt[lif - 1], 0.0);
        const auto& retained = w.run->nodeAcc[lif - 1];
        expectWithinTwoUlps(retained.toDouble(), std::exp(-1.0));
        ExactScalar decay(1.0);
        decay.sub(retained);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(decay), 0);
        ASSERT_EQ(w.run->pendingTokens.size(), 1u);
        w.expectToken(0, lif, 1.0, 1.0, 1.0, true);
        w.expectOrder("O0 S0 C0 O1");
        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        expectWithinTwoUlps(retained.toDouble(), std::exp(-1.0) - std::expm1(-0.5) / 0.5);
        EXPECT_LT(retained.cmp(1.25), 0);
        EXPECT_EQ(w.outSteps, 0);
        EXPECT_TRUE(w.run->ledger[0].absorbed.isZero());
        ExactScalar leak(2.0);
        leak.sub(retained);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(leak), 0);
        expectWithinTwoUlps(leak.toDouble(), 2.0 * std::exp(-0.5) - std::exp(-1.0));
        EXPECT_TRUE(w.run->pendingTokens.empty());
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 S0 C0 O1 S1");
        w.expectChannel(inDir, w.m[0], 0, 0, {{1.0, 1.0}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], 0, 1, {{0.5, leak.toDouble()}}, open, kInf);
    }

    // 13.8 (T3-R10-M2). The rational prefixes must add to exactly one
    // before the two-unit pipe discharge brings the LIF to threshold.
    for (bool mixed : {false, true}) {
        SCOPED_TRACE(mixed);
        ConformanceGraph w(1, 8u);
        if (mixed) w.relay = w.addConcept("reject");
        const auto a = w.node(), b = w.node(), c = w.node();
        const auto lif = w.node(0, 3.0);
        w.edge(a, lif);
        if (mixed) {
            const auto reject = w.node(0, 0, 0, w.relay);
            w.edge(b, reject);
            w.edge(reject, lif, 1.0, kInf, OGMR_EXIT_KIND_REST);
        } else {
            w.edge(b, lif);
        }
        w.edge(c, lif, 1.0, 2.0);
        w.edge(lif, w.sink());
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (world.relay && info->direction == OGMR_CHANNEL_DIRECTION_IN && world.handles.size() <= 2)
                return 1.0;
            if (world.relay && info->conceptId == world.relay)
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (info->channel == world.handles.at(2)) EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return info->channel == world.handles.front() ? 1.0 : 2.0;
            }
            ++world.outSteps;
            world.outDt = info->dTau;
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        if (mixed) {
            // Stage the impulse at t=0. This moves one router activation
            // before the measured tick to make room for the rejecting OUT.
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            w.expectOrder("O0 O1 O2 S2 C2");
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            EXPECT_EQ(w.run->intBufs.front().q.cmp(2.0), 0);
        }
        ASSERT_NO_FATAL_FAILURE(w.step(3.0));
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_EQ(w.diagnostics, 0);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.outDt, 2.0);
        EXPECT_EQ(w.run->ledger[0].inflow.cmp(5.0), 0);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(3.0), 0);
        EXPECT_TRUE(w.run->ledger[0].unhandled.isZero());
        EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(2.0), 0);
        EXPECT_TRUE(w.run->pendingTokens.empty());
        w.expectOrder(mixed ? "O0 O1 O2 S2 C2 S0 S1 O3 C3 O4 S4 C4" : "O0 O1 O2 S0 S1 S2 C2 O3 S3 C3");
        for (size_t i : {0u, 1u})
            w.expectChannel(inDir, w.m[0], 0, i, {{3.0, mixed ? 3.0 : kInf}}, open, kInf);
        w.expectChannel(inDir, w.m[0], 0, 2, {{mixed ? 0.0 : 3.0, kInf}}, byWorld, 2.0);
        if (mixed) w.expectChannel(outDir, w.m[0], w.relay, 3, {}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], w.out, mixed ? 4 : 3, {{2.0, 3.0}}, depleted, kInf);
    }

    // 13.9 (T3-R10-M3). The excess rate disappears if the streams
    // are added in binary64. At gamma 3000 a quarter tick isolates the
    // first crossing and the equilibrium excess has an odd denominator.
    for (double gamma : {1024.0, 3000.0}) {
        SCOPED_TRACE(gamma);
        ConformanceGraph w;
        const auto a = w.node(), b = w.node(), lif = w.node(0, 1.0, gamma);
        w.edge(a, lif);
        w.edge(b, lif);
        w.edge(lif, w.sink());
        const double dt = gamma == 1024.0 ? 1.0 : 0.25;
        constexpr double initial = 1.0 - 0x1p-53;
        constexpr double extra = 0x1p-1020;
        w.inB = gamma;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return ++world.inSteps == 1 ? info->budget : extra * info->dTau;
            }
            if (info->conceptId == world.out) {
                ++world.outSteps;
                world.outDt = info->dTau;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        w.run->nodeAcc[lif - 1].add(initial);
        w.run->nodeCleanAcc[lif - 1].add(initial);
        w.run->ledger[0].inflow.add(initial);
        ASSERT_NO_FATAL_FAILURE(w.step(dt));
        EXPECT_EQ(w.outSteps, 1);
        // ln(1 + gamma * (theta - A0) / extra) / gamma.
        const double tau = std::log1p(std::ldexp(gamma, 967)) / gamma;
        expectWithinTwoUlps(dt - w.outDt, tau);
        // Upper endpoints of the adjacent binary64 brackets for these roots.
        const double crossing = gamma == 1024.0 ? 0x1.529a36bc63dc7p-1 : 0x1.cf09f7b2f75b6p-3;
        const auto& ledger = w.run->ledger[0];
        EXPECT_EQ(ledger.absorbed.cmp(1.0), 0);
        ExactScalar volume(initial);
        volume.add(gamma * dt);
        volume.add(extra * dt);
        EXPECT_EQ(ledger.inflow.cmp(volume), 0);
        const auto& tail = w.run->nodeAcc[lif - 1];
        EXPECT_LT(tail.cmp(1.0), 0);
        // After the reset, exp(-gamma * remaining time) dominates
        // the equilibrium excess. The exponents in base two lie in
        // (-501, -500) and (-104, -103), respectively.
        ExactScalar deficit(1.0);
        deficit.sub(tail);
        const int lower = gamma == 1024.0 ? -501 : -104;
        EXPECT_GT(deficit.cmp(ExactScalar::fromPow2(lower)), 0);
        EXPECT_LT(deficit.cmp(ExactScalar::fromPow2(lower + 1)), 0);
        expectWithinTwoUlps(tail.toDouble(), -std::expm1(-gamma * w.outDt));
        auto lost = volume;
        lost.sub(1.0);
        lost.sub(tail);
        EXPECT_EQ(ledger.unhandled.cmp(lost), 0);
        EXPECT_EQ(w.diagnostics, 0);
        w.expectOrder("O0 O1 S0 C0 S1 C1 O2 O3 S3 C3 S2");
        for (size_t i : {0u, 1u})
            w.expectChannel(inDir, w.m[0], 0, i, {{dt, gamma * dt}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[0], 0, 2, {{crossing, gamma * dt - 1.0}}, open, kInf);
        w.expectChannel(outDir, w.m[0], w.out, 3, {{dt - crossing, 1.0}}, depleted, kInf);
    }

    // 13.10 (T3-R10-M4). The ABI can publish just one DBL_MAX per
    // callback. Closing must leave one second for the downstream pipe.
    for (int variant : {-1, 0, 1}) {
        SCOPED_TRACE(variant);
        ConformanceGraph w(2);
        const double rate = variant > 0 ? 3.0 : 2.0;
        w.convert(0, 1, rate);
        w.relay = w.addConcept("downstream");
        const auto in = w.node(), action = w.sink(1), child = w.node(1, 0, 0, w.relay);
        w.edge(in, action);
        w.edge(action, child, 1.0, maxD, OGMR_EXIT_KIND_REST);
        w.outB = maxD;
        w.amount = variant < 0 ? std::nextafter(maxD, 0.0) : maxD;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return world.amount;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return maxD;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start());
        ASSERT_NO_FATAL_FAILURE(w.step(2.0));
        const double downstream = variant < 0 ? 0x1.ffffffffffffdp+1023 : maxD;
        const double span = variant < 0 ? 1.0 - 0x1p-52 : 1.0;
        ExactScalar q(w.amount);
        q.add(w.amount);
        if (variant > 0) q.add(maxD);
        ExactScalar absorbed(maxD);
        absorbed.add(downstream);
        EXPECT_EQ(w.run->ledger[0].convOut.cmp(w.amount), 0);
        const auto& ledger = w.run->ledger[1];
        EXPECT_EQ(ledger.convIn.cmp(q), 0);
        EXPECT_EQ(ledger.absorbed.cmp(absorbed), 0);
        EXPECT_TRUE(ledger.unhandled.isZero());
        ASSERT_EQ(w.run->intBufs.size(), 1u);
        EXPECT_EQ(w.run->intBufs.front().targetNode, child - 1);
        EXPECT_EQ(w.run->intBufs.front().q.cmp(variant > 0 ? maxD : 0.0), 0);
        w.expectChannel(inDir, w.m[0], 0, 0, {{2.0, kInf}}, byWorld, kInf);
        w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, maxD}}, byWorld, kInf);
        if (variant > 0) {
            w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2");
            w.expectChannel(outDir, w.m[1], w.relay, 2, {{1.0, maxD}}, open, maxD);
            ASSERT_NO_FATAL_FAILURE(w.step());
            w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 S2 C2");
            w.expectChannel(outDir, w.m[1], w.relay, 2, {{1.0, maxD}, {1.0, maxD}}, depleted, maxD);
        } else {
            w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2");
            w.expectChannel(outDir, w.m[1], w.relay, 2, {{span, downstream}}, depleted, maxD);
        }
        EXPECT_EQ(ledger.absorbed.cmp(q), 0);
        EXPECT_TRUE(ledger.unhandled.isZero());
        EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.diagnostics, 0);
    }
}

// In 14.8 and 15.4 the first window has rate 768 + 2^-1088 / 1.5.
// The crossing occurs before the end of either window.
constexpr double kCrossingUpper = 0x1.fb76568d9009fp-1;

void expectSurplusCrossing(const ConformanceGraph& w) {
    // 768*tau = 1098*ln(2) + ln(9/8) + ln(1 + 2^-1088/1152).
    // For ln((k+1)/(k-1)), sum 2/(j*k^j) for odd j through 63,
    // rounding down in units of 2^-96. Each sum loses <32 units
    // to rounding and <1 to its geometric tail (k >= 3). The last
    // log is positive and smaller than a single unit.
    using ogmr::detail::BigUint;
    const auto alloc = w.run->alloc;
    const auto integer = [&](uint64_t n) { return BigUint::fromU64(alloc, n); };
    const auto logFloor = [&](uint64_t k) {
        auto sum = integer(0), power = integer(k);
        const auto numerator = BigUint::pow2(alloc, 97);
        for (uint64_t j = 1; j <= 63; j += 2) {
            sum.addInPlace(BigUint::divMod(numerator, BigUint::mul(integer(j), power)).first);
            power = BigUint::mul(power, integer(k * k));
        }
        return sum;
    };
    const auto scaledTime = [&](double t) {
        auto units = integer(static_cast<uint64_t>(std::ldexp(t, 53)) * 768);
        units.shlInPlace(43);
        return units;
    };
    auto bound = BigUint::mul(integer(1098), logFloor(3));
    bound.addInPlace(logFloor(17));
    constexpr double lower = 0x1.fb76568d9009ep-1;
    constexpr double upper = kCrossingUpper;
    EXPECT_GT(BigUint::cmp(bound, scaledTime(lower)), 0);
    bound.addInPlace(integer(1099 * 33 + 1));
    EXPECT_LT(BigUint::cmp(bound, scaledTime(upper)), 0);
    EXPECT_EQ(std::nextafter(lower, kInf), upper);
    EXPECT_EQ(1.5 - w.outDt, upper) << std::hexfloat << 1.5 - w.outDt;
    EXPECT_EQ(w.outDt, 1.5 - upper);
    EXPECT_EQ(std::nextafter(w.outDt, kInf), 1.5 - lower);
    EXPECT_LT(1.5 - w.outDt, 1.0);
}

struct FlowGraph : ConformanceGraph {
    double remaining = 0.0, span = 0.0, flow = 0.0;
    int receipts = 0;
    void receive(const OgmrChannelStep& info) {
        ++receipts;
        ASSERT_LT(info.channel->stateIndex, run->outChannels.size());
        const auto& ch = run->outChannels[info.channel->stateIndex];
        ASSERT_EQ(ch.arrivals.size(), 1u);
        const auto& arrival = ch.arrivals.front();
        EXPECT_EQ(arrival.remDt, remaining);
        EXPECT_EQ(arrival.spanDt, span);
        EXPECT_EQ(arrival.amount.cmp(flow), 0);
        EXPECT_EQ(ch.q.cmp(flow), 0);
        EXPECT_EQ(info.dTau, span);
        EXPECT_EQ(info.budget, flow);
    }
};

TEST(RuntimeConformance, Round14_AllRound11AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    using Kind = ConformanceGraph::Kind;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto byWorld = OGMR_CLOSE_REASON_BY_WORLD;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
    constexpr auto active = OGMR_RUN_STATE_ACTIVE;
    constexpr auto finished = OGMR_RUN_STATE_FINISHED;
    constexpr int open = -1;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();

    // 14.1 (T1-R11-H1). Only the first self-return has clean credit.
    // The third pulse splits between a blocked visit and a dead balance.
    enum class Return { Reject, Rest, Match };
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (auto path : {Return::Reject, Return::Rest, Return::Match}) {
            SCOPED_TRACE(static_cast<int>(path));
            for (double dt : {0.0, 1.0}) {
                SCOPED_TRACE(dt);
                for (uint32_t fuel : {4u, 24u}) {
                    SCOPED_TRACE(fuel);
                    ConformanceGraph w(1, fuel);
                    const bool reject = path == Return::Reject;
                    const bool match = path == Return::Match;
                    const auto in = w.node(), lif = w.node(0, 1.0), out = w.sink();
                    w.edge(in, lif);
                    w.edge(lif, lif, 0.5);
                    w.edge(lif, out, 0.5);
                    w.edge(out, lif, 1.0, kInf, match ? OGMR_EXIT_KIND_MATCH : OGMR_EXIT_KIND_REST);
                    w.rejectOut = reject;
                    w.returnAll(match);
                    ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
                    const unsigned ticks = fuel == 4 ? 4 : 1;
                    for (unsigned tick = 1; tick <= ticks; ++tick) {
                        ASSERT_NO_FATAL_FAILURE(w.step(dt));
                        if (tick < ticks) {
                            EXPECT_EQ(ogmrRunGetState(w.run), active);
                            EXPECT_EQ(w.run->activeTickFuel, 0u);
                            w.expectLimit(tick);
                        }
                    }
                    w.checkState(finished, ticks - 1);
                    w.single(1.0, 0.0, 1.0, 0.0);
                    EXPECT_EQ(w.outOpens, 2);
                    EXPECT_EQ(w.outSteps, reject ? 0 : 2);
                    EXPECT_TRUE(w.run->nodeAcc[lif - 1].isZero());
                    EXPECT_TRUE(w.run->nodeCleanAcc[lif - 1].isZero());
                    EXPECT_EQ(w.run->outChannels.size(), 2u);
                    for (const auto& ch : w.run->outChannels) EXPECT_TRUE(ch.closed);
                    w.expectOrder(reject ? "O0 S0 C0 O1 C1 O2 C2 O3 S3 C3 O4 S4 C4"
                                         : "O0 S0 C0 O1 S1 C1 O2 S2 C2 O3 S3 C3 O4 S4 C4");
                    w.channel(0, 0, {{dt, kInf}}, byWorld);
                    for (size_t i : {1u, 2u}) {
                        if (reject) w.channel(i, w.out, {}, byWorld);
                        else w.channel(i, w.out, {{dt, 0.5}}, depleted);
                    }
                    w.channel(3, 0, {{dt, 0.5}}, depleted);
                    w.channel(4, 0, {{0.0, 0.5}}, depleted);
                }
            }
        }
    }

    // 14.2 (T1-R11-M1). A unit impulse drains in exactly half a second.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (double dt : {0.5, 1.0, 2.0}) {
            SCOPED_TRACE(dt);
            ConformanceGraph w;
            const auto in = w.node(), r = w.node(), out = w.sink();
            w.edge(in, r, 1.0, 2.0);
            w.edge(r, out, 0.5);
            w.rejectOut = true;
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            ASSERT_NO_FATAL_FAILURE(w.step(dt));
            w.checkState(finished);
            w.single(1.0, 0.0, 1.0, 0.0);
            EXPECT_EQ(w.run->unhandledChs.size(), 2u);
            w.terminal(0, 1, Kind::RouterSpill, r, true);
            w.terminal(1, 3, Kind::RestSpill, out, true);
            w.expectOrder("O0 S0 C0 O1 O2 C2 O3 S1 S3 C1 C3");
            w.channel(0, 0, {{dt, kInf}}, byWorld, 2.0);
            w.channel(2, w.out, {}, byWorld, 1.0);
            for (size_t i : {1u, 3u}) w.channel(i, 0, {{0.5, 0.5}}, depleted);
        }
        {
            ConformanceGraph w(1, 128, 1.0 / 3.0);
            const auto in = w.node(), r = w.node();
            w.edge(in, r, 1.0, 2.0);
            w.edge(r, r, 0.5);
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            ASSERT_NO_FATAL_FAILURE(w.step(2.0));
            w.checkState(finished);
            w.single(1.0, 0.0, 1.0, 0.0);
            EXPECT_EQ(w.run->unhandledChs.size(), 1u);
            w.terminal(0, 1, Kind::RouterSpill, r, true);
            w.expectOrder("O0 S0 C0 O1 S1 C1");
            w.channel(0, 0, {{2.0, kInf}}, byWorld, 2.0);
            w.channel(1, 0, {{0.5, 1.0}}, depleted);
        }
        {
            ConformanceGraph w(3);
            w.convert(0, 1, 0.5, 0.3);
            w.convert(1, 2, 0.8, 0.1);
            const auto in = w.node(), ice = w.sink(2);
            w.edge(in, ice, 1.0, 2.0);
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            ASSERT_NO_FATAL_FAILURE(w.step(2.0));
            w.checkState(finished);
            ExactScalar fire(1.0), mana(0.5);
            fire.sub(0.3);
            mana.sub(0.05);
            w.balance(0, 1.0, 0.0, 0.3, 0.0, 0.0, fire);
            w.balance(1, 0.0, 0.0, 0.05, 0.0, 0.5, mana);
            w.balance(2, 0.0, 0.4, 0.0, 0.0, 0.4, 0.0);
            EXPECT_EQ(w.run->unhandledChs.size(), 2u);
            w.terminal(0, 1, Kind::ConvLoss, ice, true);
            w.terminal(1, 2, Kind::ConvLoss, ice, true);
            w.expectOrder("O0 S0 C0 O1 O2 O3 S3 S1 S2 C3 C1 C2");
            w.channel(0, 0, {{2.0, kInf}}, byWorld, 2.0);
            w.channel(1, 0, {{0.5, 0.3}}, depleted);
            w.channel(2, 0, {{0.5, 0.05}}, depleted, kInf, "L", 1);
            w.channel(3, w.out, {{0.5, 0.4}}, depleted, 0.8, "L", 2);
        }
    }

    // 14.3 (T1-R11-M2). The repeated visit to the relay is blocked.
    // In the two-tick case the pipe serves half the input each tick.
    enum class Feed { Single, Twice, Impulse };
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (bool match : {false, true}) {
            SCOPED_TRACE(match);
            for (auto feed : {Feed::Single, Feed::Twice, Feed::Impulse}) {
                SCOPED_TRACE(static_cast<int>(feed));
                ConformanceGraph w;
                const bool twice = feed == Feed::Twice, impulse = feed == Feed::Impulse;
                const double pipe = twice ? 0.5 : impulse ? kInf : 2.0;
                const auto in = w.node(), relay = w.sink();
                w.edge(in, relay, 1.0, pipe);
                w.edge(relay, relay, 1.0, kInf, match ? OGMR_EXIT_KIND_MATCH : OGMR_EXIT_KIND_REST);
                w.returnAll(match);
                if (twice) {
                    w.inB = 1.0;
                    w.amount = 0.5;
                    w.keepInputs = true;
                }
                ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
                ASSERT_NO_FATAL_FAILURE(w.step(twice ? 0.5 : 2.0));
                if (twice) {
                    w.checkState(active);
                    w.single(0.5, 0.0, 0.25, 0.25);
                    w.expectOrder("O0 S0 O1 S1 O2 S2");
                    w.terminal(0, 2, Kind::RestSpill, relay, false);
                    ASSERT_EQ(w.run->outChannels.size(), 1u);
                    ASSERT_EQ(w.run->unhandledChs.size(), 1u);
                    const auto relayHandle = w.run->outChannels[0].handle;
                    const auto sinkHandle = w.run->unhandledChs[0].handle;
                    ASSERT_NE(relayHandle, nullptr);
                    ASSERT_NE(sinkHandle, nullptr);
                    const auto relayId = w.run->outChannels[0].channelId;
                    const auto sinkId = w.run->unhandledChs[0].channelId;
                    EXPECT_EQ(relayId, 2u);
                    EXPECT_EQ(sinkId, 3u);
                    w.amount = 0.0;
                    w.keepInputs = false;
                    ASSERT_NO_FATAL_FAILURE(w.step(2.0));
                    ASSERT_EQ(w.run->outChannels.size(), 1u);
                    ASSERT_EQ(w.run->unhandledChs.size(), 1u);
                    EXPECT_EQ(w.run->outChannels[0].handle, relayHandle);
                    EXPECT_EQ(w.run->unhandledChs[0].handle, sinkHandle);
                    EXPECT_EQ(relayHandle->channelId, relayId);
                    EXPECT_EQ(sinkHandle->channelId, sinkId);
                    EXPECT_EQ(w.run->outChannels[0].channelId, relayId);
                    EXPECT_EQ(w.run->unhandledChs[0].channelId, sinkId);
                    w.expectOrder("O0 S0 O1 S1 O2 S2 S0 C0 S1 S2 C1 C2");
                    w.channel(0, 0, {{0.5, 0.5}, {2.0, 2.0}}, byWorld, pipe);
                    for (size_t i : {1u, 2u})
                        w.channel(i, i == 1 ? w.out : 0, {{0.5, 0.25}, {0.5, 0.25}}, depleted);
                    w.single(0.5, 0.0, 0.5, 0.0);
                } else {
                    const double span = impulse ? 2.0 : 0.5;
                    w.expectOrder(impulse ? "O0 S0 C0 O1 S1 C1 O2 S2 C2" : "O0 S0 C0 O1 S1 O2 S2 C1 C2");
                    w.channel(0, 0, {{2.0, kInf}}, byWorld, pipe);
                    w.channel(1, w.out, {{span, 1.0}}, depleted);
                    w.channel(2, 0, {{span, 1.0}}, depleted);
                    w.single(1.0, 0.0, 1.0, 0.0);
                }
                w.checkState(finished);
                ASSERT_EQ(w.run->outChannels.size(), 1u);
                EXPECT_TRUE(w.run->outChannels[0].closed);
                EXPECT_EQ(w.outOpens, 1);
                EXPECT_EQ(w.outSteps, twice ? 2 : 1);
                EXPECT_EQ(w.run->unhandledChs.size(), impulse ? 0u : 1u);
                if (!impulse) w.terminal(0, 2, Kind::RestSpill, relay, true);
            }
        }
    }

    // 14.4 (T2-R11-M1). The two halves in B are below the ordinary
    // cycle grid. Only the half bound for C is amplified back to 0.5.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(5);
        w.convert(0, 1, 0x1p-600);
        w.convert(1, 2, 0x1p-500);
        w.convert(2, 3, 0x1p500);
        w.convert(3, 4, 0x1p600);
        const auto entry = w.node(0, 1.0), r = w.node(2), d = w.node(2, 1.0);
        w.edge(entry, r);
        w.edge(r, d, 0.5);
        w.edge(d, r);
        w.edge(r, w.sink(4), 0.5);
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
        EXPECT_EQ(w.graph->nodeExitConvShift[r - 1], 1101);
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        const auto half = ExactScalar::fromPow2(-1101);
        w.checkState(active);
        EXPECT_TRUE(w.run->nodeAcc[entry - 1].isZero());
        EXPECT_EQ(w.run->nodeAcc[d - 1].cmp(half), 0);
        w.balance(0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0);
        w.balance(1, 0.0, 0.0, 0.0, 0.0, 0x1p-600, 0x1p-600);
        w.balance(2, 0.0, 0.0, 0.0, half, ExactScalar::fromPow2(-1100), half);
        w.balance(3, 0.0, 0.0, 0.0, 0.0, 0x1p-601, 0x1p-601);
        w.balance(4, 0.0, 0.5, 0.0, 0.0, 0.5, 0.0);
        EXPECT_EQ(w.delivered, 0.5);
        w.expectOrder("O0 S0 O1 S1 C1");
        w.channel(0, 0, {{0.0, kInf}}, open);
        w.channel(1, w.out, {{0.0, 0.5}}, depleted, kInf, "L", 4);
    }

    // 14.5 (T2-R11-M2). Keep the input open for one observation before
    // flushing. Both retained amounts round up to integers at the ABI.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ExactScalar originalY, originalD;
        for (int shift : {0, 1}) {
            SCOPED_TRACE(shift);
            ConformanceGraph w;
            const double scale = shift ? 2.0 : 1.0;
            w.amount = 32768.0 * scale;
            w.keepInputs = true;
            w.relay = w.addConcept("debit");
            const auto in = w.node(), a = w.node(0, 0, 0, w.relay), r = w.node();
            const auto d = w.node(0, w.amount), y = w.node(0, scale);
            w.edge(in, a);
            w.edge(a, r, 1.0, kInf, OGMR_EXIT_KIND_REST);
            w.edge(r, d, 1.0 - 0x1p-15);
            w.edge(d, r);
            w.edge(r, y, 0x1p-15);
            w.edge(y, w.sink());
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                world.record('S', *info, info->dTau, info->budget);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    if (!world.keepInputs) EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return world.keepInputs ? world.amount : 0.0;
                }
                if (info->conceptId == world.relay) return tiny * (world.amount / 32768.0);
                if (info->conceptId == world.out) ++world.outSteps;
                return info->budget;
            };
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            const double debit = scale * tiny;
            const auto shortfall = ExactScalar::fromPow2(-1089 + shift);
            ExactScalar expectY(scale), expectD(32767.0 * scale), rest(w.amount);
            expectY.sub(shortfall);
            expectD.sub(debit);
            expectD.add(shortfall);
            rest.sub(debit);
            const auto& qY = w.run->nodeAcc[y - 1];
            const auto& qD = w.run->nodeAcc[d - 1];
            EXPECT_EQ(qY.cmp(expectY), 0);
            EXPECT_LT(qY.cmp(scale), 0);
            EXPECT_EQ(qD.cmp(expectD), 0);
            if (!shift) {
                originalY = qY;
                originalD = qD;
            } else {
                auto twiceY = originalY, twiceD = originalD;
                twiceY.add(originalY);
                twiceD.add(originalD);
                EXPECT_EQ(qY.cmp(twiceY), 0);
                EXPECT_EQ(qD.cmp(twiceD), 0);
            }
            w.checkState(active);
            w.single(w.amount, debit, 0.0, rest);
            w.expectOrder("O0 S0 O1 S1");
            w.keepInputs = false;
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            w.checkState(finished);
            w.single(w.amount, debit, rest, 0.0);
            EXPECT_TRUE(qY.isZero());
            EXPECT_TRUE(qD.isZero());
            EXPECT_EQ(w.outOpens, 0);
            EXPECT_EQ(w.outSteps, 0);
            w.expectOrder("O0 S0 O1 S1 S0 C0 C1 O2 S2 C2 O3 S3 C3");
            w.channel(0, 0, {{0.0, kInf}, {0.0, kInf}}, byWorld);
            w.channel(1, w.relay, {{0.0, w.amount}}, depleted);
            w.channel(2, 0, {{0.0, 32767.0 * scale}}, depleted);
            w.channel(3, 0, {{0.0, scale}}, depleted);
        }
    }

    // 14.6 (T3-R11-H1). D's queued return leaves it exactly one unit
    // short. Sending the last unit to D would immediately rearm the loop.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (bool interposed : {false, true}) {
            SCOPED_TRACE(interposed);
            ConformanceGraph w;
            const auto in = w.node(), d = w.node(0, tiny), r = w.node(), p = w.node();
            const auto t = w.node(0, 2 * tiny);
            w.edge(in, d);
            if (interposed) {
                const auto q = w.node();
                w.edge(d, r, 0x1p-14);
                w.edge(d, q, 1.0 - 0x1p-14);
                w.edge(q, d);
            } else {
                w.edge(d, d, 1.0 - 0x1p-14);
                w.edge(d, r, 0x1p-14);
            }
            w.edge(r, d, 0.5);
            w.edge(r, p, 0.5);
            w.edge(p, t);
            w.edge(t, r, 1.0, 1.0);
            // A silent, finite-bandwidth input keeps the balances observable
            // at dt=0 while the impulse input closes in this same tick.
            w.node(0, 1.0);
            w.amount = tiny;
            w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                world.record('O', *info, 0.0, info->topologyBandwidth);
                return world.handles.size() == 1 ? kInf : 1.0;
            };
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            auto u = ExactScalar::fromPow2(-1088);
            ExactScalar retained(tiny);
            retained.sub(u);
            EXPECT_EQ(w.run->nodeAcc[d - 1].cmp(retained), 0);
            EXPECT_EQ(w.run->nodeAcc[t - 1].cmp(u), 0);
            EXPECT_TRUE(w.run->intBufs.empty());
            w.checkState(active);
            w.single(tiny, 0.0, 0.0, tiny);
            w.expectOrder("O0 O1 S0 C0");
            w.channel(0, 0, {{0.0, kInf}}, byWorld);
            w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 1, {}, open, kInf, "L");
        }
    }

    // 14.7 (T3-R11-M1). At 1.5 seconds B contributes 1.5 and A
    // contributes 0.5. The first four units from C arrive at the tie.
    {
        ConformanceGraph w;
        const auto a = w.node(), b = w.node(), c = w.node(0, 4.0);
        const auto target = w.node(0, 2.0);
        w.edge(a, target);
        w.edge(b, target, 1.0, 1.0);
        w.edge(c, target);
        w.edge(target, w.sink());
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                const char tag = static_cast<char>('A' + world.handles.size() - 1);
                EXPECT_EQ(ogmrOpenContextSetLocus(oc, {&tag, 1u}), OGMR_STATUS_OK);
            }
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT) return info->budget;
            const auto locus = strFromView(info->locus);
            if (locus == "B") {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 2.0;
            }
            return locus == "A" ? 1.0 : 8.0;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact));
        ASSERT_NO_FATAL_FAILURE(w.step(3.0));
        w.checkState(active);
        w.single(11.0, 10.0, 0.0, 1.0);
        EXPECT_EQ(w.run->nodeAcc[target - 1].cmp(1.0), 0);
        EXPECT_TRUE(w.run->nodeAcc[c - 1].isZero());
        EXPECT_EQ(w.run->maxActivationsPerStep - w.run->activeTickFuel, 26u);
        w.expectOrder("O0 O1 O2 S0 S1 C1 S2 O3 O4 O5 O6 O7 S3 C3 S4 C4 S5 C5 S6 C6 S7 C7");
        for (size_t i = 0; i < 3; ++i) {
            const std::string label(1, static_cast<char>('A' + i));
            w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, i, {{3.0, kInf}},
                            i == 1 ? byWorld : open, i == 1 ? 1.0 : kInf, "", label, label);
        }
        w.channel(3, w.out, {{1.5, 2.0}}, depleted, kInf, "B");
        for (size_t i : {4u, 5u, 6u, 7u})
            w.channel(i, w.out, {{i < 6 ? 1.5 : 0.0, 2.0}}, depleted, kInf, "C");
    }

    // 14.8 (T3-R11-M2). Only the weighted part of the smaller input
    // reaches the LIF. The residual goes directly to the router sink.
    {
        ConformanceGraph w;
        const auto a = w.node(), b = w.node(), lif = w.node(0, 1.0, 768.0);
        w.edge(a, lif);
        w.edge(b, lif, 0x1p-88);
        w.edge(lif, w.sink());
        w.inB = 1024.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return ++world.inSteps == 1 ? 0x1p-1000 : 1152.0;
            }
            if (info->conceptId == world.out) {
                ++world.outSteps;
                world.outDt = info->dTau;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        ASSERT_EQ(w.graph->inEntries.size(), 2u);
        EXPECT_EQ(w.graph->inEntries[0].targetNode, b - 1);
        EXPECT_EQ(w.graph->inEntries[1].targetNode, a - 1);
        ASSERT_NO_FATAL_FAILURE(w.step(1.5));
        w.checkState(active);
        EXPECT_EQ(w.outSteps, 1);
        expectSurplusCrossing(w);
        const auto& tail = w.run->nodeAcc[lif - 1];
        ExactScalar deficit(1.0);
        deficit.sub(tail);
        EXPECT_GT(deficit.cmp(ExactScalar::fromPow2(-564)), 0);
        EXPECT_LT(deficit.cmp(ExactScalar::fromPow2(-563)), 0);
        ExactScalar total(1152.0);
        total.add(0x1p-1000);
        auto lost = total;
        lost.sub(1.0);
        lost.sub(tail);
        w.single(total, 1.0, lost, tail);
        EXPECT_EQ(w.run->unhandledChs.size(), 2u);
        w.terminal(0, 2, Kind::RouterSpill, b, false);
        w.terminal(1, 3, Kind::NodeLeak, lif, false);
        w.expectOrder("O0 O1 S0 C0 S1 C1 O2 O3 O4 S4 C4 S2 S3");
        w.channel(0, 0, {{1.5, 1536.0}}, byWorld);
        w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 1, {{1.5, 1536.0}}, byWorld, kInf, "L", "L", "L");
        w.channel(2, 0, {{1.5, 0x1p-1000}}, open);
        w.channel(3, 0, {{kCrossingUpper, 1150.0}}, open);
        w.channel(4, w.out, {{1.5 - kCrossingUpper, 1.0}}, depleted);
    }

    // 14.9 (T3-R11-M3). Observe the receiver before settlement clears
    // its arrivals. Even an arbitrarily small FLOW on carry would add a
    // second arrival or change the start of the only service window.
    for (bool straddling : {false, true}) {
        SCOPED_TRACE(straddling);
        FlowGraph w;
        w.relay = w.addConcept("receiver");
        const auto in = w.node(0, straddling ? 0.0 : 1.5), relay = w.sink();
        w.edge(in, relay, 1.0, straddling ? kInf : 4.0);
        w.edge(relay, w.node(0, 0, 0, w.relay), 0x1p-53, kInf, OGMR_EXIT_KIND_FLOW);
        w.inB = straddling ? 4.0 : 1.0;
        w.outB = 4.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) {
            auto& world = *static_cast<FlowGraph*>(static_cast<ConformanceGraph*>(ud));
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return world.amount;
            if (info->conceptId == world.relay) world.receive(*info);
            return info->budget;
        };
        constexpr double carry = 0x1p-54, share = 3 * carry;
        constexpr double offer = 0x1.7ffffffffffffp+0;
        const double dt = straddling ? 0.375 : 2.0;
        const double pipe = straddling ? kInf : 4.0;
        w.amount = straddling ? 1.5 : 2.0;
        w.remaining = straddling ? 0.375 : 0.5;
        w.span = 0.375;
        w.flow = share;
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        ASSERT_NO_FATAL_FAILURE(w.step(dt));
        w.checkState(active);
        w.expectOrder("O0 S0 O1 S1 O2 S2");
        ASSERT_EQ(w.run->outChannels.size(), 2u);
        EXPECT_EQ(w.receipts, 1);
        EXPECT_EQ(w.run->outChannels[0].flowFreeCarry.cmp(carry), 0);
        EXPECT_EQ(w.run->outChannels[0].q.cmp(carry), 0);
        ExactScalar paid(1.5), held(straddling ? 0.0 : 0.5);
        paid.sub(carry);
        held.add(carry);
        w.single(w.amount, paid, 0.0, held);

        // In the control, carry and a fresh input of the same size exactly
        // fill 2^-55 seconds at B=4. The transition is at 2^-56.
        const double dt2 = straddling ? 0x1p-55 : 2.0;
        const double next = straddling ? carry : 2.0;
        const double secondOffer = straddling ? 0x1.fffffffffffffp-54 : offer;
        ExactScalar total(w.amount);
        total.add(next);
        w.amount = next;
        w.remaining = straddling ? 0x1p-56 : 1.0;
        w.span = straddling ? 0x1p-56 : 0.375;
        w.flow = straddling ? 0x1p-107 : share;
        ASSERT_NO_FATAL_FAILURE(w.step(dt2));
        w.checkState(active);
        EXPECT_EQ(w.receipts, 2);
        ASSERT_EQ(w.run->outChannels.size(), 2u);
        const double residual = straddling ? 0x1p-107 : 0x1p-53;
        EXPECT_EQ(w.run->outChannels[0].flowFreeCarry.cmp(residual), 0);
        EXPECT_EQ(w.run->outChannels[0].q.cmp(residual), 0);
        EXPECT_TRUE(w.run->outChannels[1].q.isZero());
        EXPECT_EQ(w.run->nodeAcc[in - 1].cmp(straddling ? 0.0 : 1.0), 0);
        paid.add(secondOffer);
        paid.add(w.flow);
        held.set(straddling ? 0.0 : 1.0);
        held.add(residual);
        w.single(total, paid, 0.0, held);
        w.expectOrder("O0 S0 O1 S1 O2 S2 S0 S1 S2");
        w.channel(0, 0, {{dt, dt * w.inB}, {dt2, dt2 * w.inB}}, open, pipe);
        w.channel(1, w.out, {{0.375, offer}, {straddling ? dt2 : 0.375, secondOffer}}, open, pipe);
        w.channel(2, w.relay, {{0.375, share}, {w.span, w.flow}}, open);
    }

    // 14.10 (T2-R11-L2). The final 32-bit ID is usable. The next
    // value is an exhaustion sentinel and must survive interrupted ticks.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        constexpr uint64_t exhausted = uint64_t{UINT32_MAX} + 1;
        {
            ConformanceGraph w;
            w.node(0, 1.0);
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            w.run->nextChannelId = exhausted;
            ASSERT_EQ(ogmrRunStep(w.run, 1.0), OGMR_STATUS_OUT_OF_MEMORY);
            EXPECT_EQ(w.run->nextChannelId, exhausted);
            EXPECT_EQ(w.run->nextAutoInIdx, 0u);
            EXPECT_TRUE(w.run->inChannels.empty());
            EXPECT_TRUE(w.handles.empty());
            EXPECT_TRUE(w.trace.empty());
            w.checkState(active);
            w.single(0.0, 0.0, 0.0, 0.0);
        }
        {
            ConformanceGraph w;
            const auto router = w.node();
            w.keepInputs = true;
            w.amount = 0.0;
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            ASSERT_NO_FATAL_FAILURE(w.step());
            w.expectOrder("O0 S0");
            w.run->nextChannelId = UINT32_MAX;
            w.amount = 1.0;
            ASSERT_NO_FATAL_FAILURE(w.step());
            w.checkState(active);
            w.single(1.0, 0.0, 1.0, 0.0);
            ASSERT_EQ(w.run->nextChannelId, exhausted);
            ASSERT_EQ(w.handles.size(), 2u);
            const auto sink = w.handles[1];
            ASSERT_NE(sink, nullptr);
            EXPECT_EQ(sink->channelId, UINT32_MAX);
            w.terminal(0, 1, Kind::RouterSpill, router, false);

            // A second continuous deposit needs no ID.
            ASSERT_NO_FATAL_FAILURE(w.step(0.5));
            w.checkState(active);
            w.single(2.0, 0.0, 2.0, 0.0);
            EXPECT_EQ(w.run->nextChannelId, exhausted);
            w.terminal(0, 1, Kind::RouterSpill, router, false);
            w.expectOrder("O0 S0 S0 O1 S1 S0 S1");

            // Closing the infinite-bandwidth input makes the next deposit
            // discrete. Retry must neither replay the IN nor lose the token.
            w.keepInputs = false;
            for (int attempt = 0; attempt < 2; ++attempt) {
                SCOPED_TRACE(attempt);
                ASSERT_EQ(ogmrRunStep(w.run, 2.0), OGMR_STATUS_OUT_OF_MEMORY);
                EXPECT_EQ(ogmrRunGetState(w.run), active);
                EXPECT_EQ(w.run->nextChannelId, exhausted);
                EXPECT_TRUE(w.run->lastStepOom);
                ASSERT_EQ(w.run->pendingTokens.size(), 1u);
                w.expectToken(0, router, 1.0, 2.0, 0.0, false);
                EXPECT_EQ(strFromView(w.run->pendingTokens[0].locus.view()), "L");
                w.single(3.0, 0.0, 2.0, 1.0);
                EXPECT_EQ(w.diagnostics, 0);
                ASSERT_EQ(w.handles.size(), 2u);
                EXPECT_EQ(w.handles[1], sink);
                EXPECT_EQ(sink->channelId, UINT32_MAX);
                EXPECT_EQ(w.run->unhandledChs.size(), 1u);
                w.terminal(0, 1, Kind::RouterSpill, router, false);
                w.expectOrder("O0 S0 S0 O1 S1 S0 S1 S0 C0");
                w.channel(0, 0, {{1.0, kInf}, {1.0, kInf}, {0.5, kInf}, {2.0, kInf}}, byWorld);
                w.channel(1, 0, {{1.0, 1.0}, {0.5, 1.0}}, open);
            }
        }
    }
}

TEST(RuntimeConformance, Round15_AllRound12AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    using Kind = ConformanceGraph::Kind;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto byWorld = OGMR_CLOSE_REASON_BY_WORLD;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
    constexpr auto active = OGMR_RUN_STATE_ACTIVE;
    constexpr auto finished = OGMR_RUN_STATE_FINISHED;
    constexpr int open = -1;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();

    // 15.1 (T1-R12-M1). At epsilon 1/8 the first five exits sum
    // to 31/32. Subdivision must preserve every callback, including
    // the separate router and OUT dust sinks.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (auto [dt, small] : {std::pair{0.5, false}, {1.0, false}, {2.0, false}, {2.0, true}}) {
            SCOPED_TRACE(dt);
            SCOPED_TRACE(small);
            std::vector<ChannelEvent> baseline;
            for (bool split : {false, true}) {
                SCOPED_TRACE(split);
                ConformanceGraph w(1, 128, small ? 0.0 : 0.125);
                const auto in = w.node(), r = w.node(), out = w.sink();
                w.edge(in, r, 1.0, 2.0);
                w.edge(r, r, 0.5);
                const double weight = small ? 1.0 / 50000000 : 0.5;
                if (split) {
                    w.edge(r, out, weight / 2);
                    w.edge(r, out, weight / 2);
                } else {
                    w.edge(r, out, weight);
                }
                ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
                EXPECT_EQ(w.run->quantumEpsilon, small ? 1e-9 : 0.125);
                ASSERT_NO_FATAL_FAILURE(w.step(dt));
                w.checkState(finished);
                EXPECT_EQ(w.outOpens, 1);
                EXPECT_EQ(w.outSteps, 1);
                EXPECT_GT(w.delivered, 0.0);
                ASSERT_EQ(w.run->outChannels.size(), 1u);
                EXPECT_TRUE(w.run->outChannels[0].closed);
                EXPECT_EQ(w.run->outChannels[0].refScale.cmp(1.0), 0);
                if (split) EXPECT_EQ(w.trace, baseline);
                else baseline = w.trace;
                ASSERT_EQ(w.run->unhandledChs.size(), 2u);
                w.terminal(0, 1, Kind::RouterSpill, r, true);
                w.channel(0, 0, {{dt, kInf}}, byWorld, 2.0);
                if (!small) {
                    w.single(1.0, 31.0 / 32, 1.0 / 32, 0.0);
                    w.terminal(1, 2, Kind::RouterSpill, out, true);
                    w.expectOrder("O0 S0 C0 O1 O2 O3 S3 S1 S2 C3 C1 C2");
                    for (size_t i : {1u, 2u}) w.channel(i, 0, {{0.5, 1.0 / 64}}, depleted);
                    w.channel(3, w.out, {{0.5, 31.0 / 32}}, depleted, 2.0);
                } else {
                    // 2^-29 >= 1e-9 > 2^-30. Thirty visits deliver
                    // 2w(1 - 2^-30). Round only the concept offer down.
                    ExactScalar gross(2 * weight);
                    gross.sub(weight * 0x1p-29);
                    constexpr double offer = 0x1.5798ee1daa5fep-25;
                    EXPECT_GE(gross.cmp(offer), 0);
                    EXPECT_LT(gross.cmp(std::nextafter(offer, kInf)), 0);
                    ExactScalar lost(1.0), router(1.0);
                    lost.sub(offer);
                    router.sub(gross);
                    gross.sub(offer);
                    w.single(1.0, offer, lost, 0.0);
                    w.terminal(1, 3, Kind::RestSpill, out, true);
                    w.expectOrder("O0 S0 C0 O1 O2 S2 O3 S1 S3 C2 C1 C3");
                    w.channel(1, 0, {{0.5, router.toDouble()}}, depleted);
                    w.channel(2, w.out, {{0.5, offer}}, depleted, 4 * weight);
                    w.channel(3, 0, {{0.5, gross.toDouble()}}, depleted);
                }
            }
        }
    }

    // 15.2 (T2-R12-H1). All mass returning through a lossless
    // router component must ultimately reach its sole real exit.
    enum class Return { Self, Unit, Branch, Double };
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (auto path : {Return::Self, Return::Unit, Return::Branch, Return::Double}) {
            SCOPED_TRACE(static_cast<int>(path));
            ConformanceGraph w(1, 4096);
            w.amount = path == Return::Double ? 2 * tiny : tiny;
            const auto in = w.node(), r = w.node(), y = w.node(0, w.amount);
            w.edge(in, r);
            if (path == Return::Unit || path == Return::Branch) {
                const auto p = w.node();
                w.edge(r, p, 0.5);
                w.edge(p, r, path == Return::Unit ? 1.0 : 0.5);
                if (path == Return::Branch) w.edge(p, p, 0.5);
            } else {
                w.edge(r, r, 0.5);
            }
            w.edge(r, y, 0.5);
            w.edge(y, w.sink());
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            EXPECT_EQ(w.run->quantumEpsilon, 1e-9);
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            w.checkState(finished);
            w.single(w.amount, w.amount, 0.0, 0.0);
            EXPECT_TRUE(w.run->nodeAcc[y - 1].isZero());
            EXPECT_TRUE(w.run->unhandledChs.empty());
            w.expectOrder("O0 S0 C0 O1 S1 C1");
            w.channel(0, 0, {{0.0, kInf}}, byWorld);
            w.channel(1, w.out, {{0.0, w.amount}}, depleted);
        }
    }

    // 15.3 (T3-R12-H1). Q eventually returns all 16383 units to D,
    // so sending R's last unit to D would rearm the feedback loop.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        constexpr OgmrNodeId target = 6;
        for (double leak : {0.0, 1.0}) {
            SCOPED_TRACE(leak);
            ConformanceGraph w;
            const auto in = w.node(), d = w.node(0, tiny), q = w.node();
            const auto r = w.node(), p = w.node(), t = w.node(0, 2 * tiny, leak);
            w.edge(in, d);
            w.edge(d, q, 1.0 - 0x1p-14);
            w.edge(d, r, 0x1p-14);
            w.edge(q, d, 0.5);
            w.edge(q, q, 0.5);
            w.edge(r, d, 0.5);
            w.edge(r, p, 0.5);
            w.edge(p, t);
            w.edge(t, r, 1.0, 1.0);
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<ConformanceGraph*>(ud);
                world.record('S', *info, info->dTau, info->budget);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                    return tiny;
                }
                // At D's dead-state flush the ledger already contains its
                // exact debit, while T still holds the last unit.
                if (++world.spillSteps == 1) {
                    const auto unit = ExactScalar::fromPow2(-1088);
                    ExactScalar debit(tiny);
                    debit.sub(unit);
                    EXPECT_EQ(world.run->ledger[0].unhandled.cmp(debit), 0);
                    EXPECT_EQ(world.run->physicalHeldExact(0).cmp(unit), 0);
                    EXPECT_EQ(world.run->nodeAcc[target - 1].cmp(unit), 0);
                    EXPECT_TRUE(world.run->pendingTokens.empty());
                    EXPECT_TRUE(world.run->isLedgerBalanced(0.0));
                }
                return info->budget;
            };
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            ASSERT_EQ(t, target);
            const auto& exits = w.graph->outEdgeIndices[d - 1];
            ASSERT_EQ(exits.size(), 2u);
            EXPECT_EQ(w.graph->edges[exits[0]].toNode, q - 1);
            EXPECT_EQ(w.graph->edges[exits[1]].toNode, r - 1);
            EXPECT_EQ(w.run->quantumEpsilon, 1e-9);
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            const auto u = ExactScalar::fromPow2(-1088);
            ExactScalar retained(tiny);
            retained.sub(u);
            EXPECT_TRUE(w.run->intBufs.empty());
            w.channel(0, 0, {{0.0, kInf}}, byWorld);
            if (leak > 0) {
                // At dt=0 a positive leak keeps both balances observable
                // without changing either amount or adding a seventh node.
                w.checkState(active);
                w.single(tiny, 0.0, 0.0, tiny);
                EXPECT_EQ(w.run->nodeAcc[d - 1].cmp(retained), 0);
                EXPECT_EQ(w.run->nodeAcc[t - 1].cmp(u), 0);
                w.expectOrder("O0 S0 C0");
            } else {
                w.checkState(finished);
                w.single(tiny, 0.0, tiny, 0.0);
                w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2");
                w.channel(1, 0, {{0.0, tiny}}, depleted);
                w.channel(2, 0, {{0.0, 0.0}}, depleted);
            }
        }
    }

    // 15.4 (T3-R12-M1). The unit window gets 512 from A, 256
    // from the pipe and a two-thirds share of B's grid unit.
    {
        ConformanceGraph w;
        const auto a = w.node(), b = w.node(), c = w.node(), lif = w.node(0, 1.0, 768.0);
        w.edge(a, lif);
        w.edge(b, lif, 0x1p-88);
        w.edge(c, lif, 1.0, 256.0);
        w.edge(lif, w.sink());
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN)
                return info->channel->stateIndex == 2 ? kInf : 1024.0;
            if (info->conceptId == world.out) ++world.outOpens;
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                constexpr double amounts[] = {0x1p-1000, 768.0, 256.0};
                const auto i = info->channel->stateIndex;
                EXPECT_LT(i, 3u);
                return i < 3 ? amounts[i] : 0.0;
            }
            if (info->conceptId == world.out) {
                ++world.outSteps;
                world.outDt = info->dTau;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        ASSERT_EQ(w.graph->inEntries.size(), 3u);
        EXPECT_EQ(w.graph->inEntries[0].targetNode, b - 1);
        EXPECT_EQ(w.graph->inEntries[1].targetNode, a - 1);
        EXPECT_EQ(w.graph->inEntries[2].targetNode, c - 1);
        ASSERT_NO_FATAL_FAILURE(w.step(1.5));
        w.checkState(active);
        EXPECT_EQ(w.outOpens, 1);
        EXPECT_EQ(w.outSteps, 1);
        expectSurplusCrossing(w);
        const auto& tail = w.run->nodeAcc[lif - 1];
        ExactScalar total(1024.0);
        total.add(0x1p-1000);
        auto lost = total;
        lost.sub(1.0);
        lost.sub(tail);
        w.single(total, 1.0, lost, tail);
        // The last half second has equilibrium 2/3 up to the tiny
        // surplus. Thus 3*tail - 2 is (1 - 3*exp(-768*(1-tau)))
        // times exp(-384), with a surplus correction below 2^-1088.
        // At the upper bracket this rounds to the value below.
        auto delta = tail;
        delta.add(tail);
        delta.add(tail);
        delta.sub(2.0);
        EXPECT_EQ(delta.toDouble(), 0x1.000df9625562dp-554);
        ASSERT_EQ(w.run->unhandledChs.size(), 2u);
        w.terminal(0, 3, Kind::RouterSpill, b, false);
        w.terminal(1, 4, Kind::NodeLeak, lif, false);
        w.expectOrder("O0 O1 O2 S0 C0 S1 C1 S2 C2 O3 O4 O5 S5 C5 S3 S4");
        for (size_t i : {0u, 1u, 2u})
            w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, i, {{1.5, i == 2 ? kInf : 1536.0}},
                            byWorld, i == 2 ? 256.0 : kInf, "L", "L", "L");
        w.channel(3, 0, {{1.5, 0x1p-1000}}, open);
        w.channel(4, 0, {{kCrossingUpper, 1024.0 - 1.0 - 2.0 / 3}}, open);
        w.channel(5, w.out, {{1.5 - kCrossingUpper, 1.0}}, depleted);
    }

    // 15.5 (T3-R12-M2). An impulse has no parent arrival windows.
    // Carry occupies the first half of tick two and pays no FLOW again.
    {
        FlowGraph w;
        w.relay = w.addConcept("receiver");
        const auto in = w.node(), parent = w.sink(), receiver = w.node(0, 0, 0, w.relay);
        w.edge(in, parent);
        w.edge(parent, receiver, 0x1p-53, kInf, OGMR_EXIT_KIND_FLOW);
        w.outB = 4.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<FlowGraph*>(static_cast<ConformanceGraph*>(ud));
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 3.0;
            }
            if (info->conceptId == world.relay) world.receive(*info);
            return info->budget;
        };
        constexpr double dt1 = 0.375, dt2 = 0x1p-55, carry = 0x1p-54;
        constexpr double firstOffer = 0x1.7ffffffffffffp+0, nextOffer = 0x1.fffffffffffffp-54;
        w.remaining = w.span = dt1;
        w.flow = 3 * carry;
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        ASSERT_NO_FATAL_FAILURE(w.step(dt1));
        w.checkState(active);
        w.expectOrder("O0 S0 C0 O1 S1 O2 S2");
        EXPECT_EQ(w.receipts, 1);
        ASSERT_EQ(w.run->outChannels.size(), 2u);
        EXPECT_FALSE(w.run->outChannels[0].hasStreamKey);
        EXPECT_EQ(w.run->outChannels[0].flowFreeCarry.cmp(carry), 0);
        ExactScalar paid(1.5), held(1.5);
        paid.sub(carry);
        held.add(carry);
        EXPECT_EQ(w.run->outChannels[0].q.cmp(held), 0);
        EXPECT_TRUE(w.run->outChannels[1].q.isZero());
        w.single(3.0, paid, 0.0, held);

        w.remaining = w.span = 0x1p-56;
        w.flow = 0x1p-107;
        ASSERT_NO_FATAL_FAILURE(w.step(dt2));
        w.checkState(active);
        EXPECT_EQ(w.receipts, 2);
        ASSERT_EQ(w.run->outChannels.size(), 2u);
        EXPECT_EQ(w.run->outChannels[0].flowFreeCarry.cmp(0x1p-107), 0);
        paid.add(nextOffer);
        paid.add(0x1p-107);
        held.sub(nextOffer);
        held.sub(0x1p-107);
        EXPECT_EQ(w.run->outChannels[0].q.cmp(held), 0);
        EXPECT_TRUE(w.run->outChannels[1].q.isZero());
        w.single(3.0, paid, 0.0, held);
        w.expectOrder("O0 S0 C0 O1 S1 O2 S2 S1 S2");
        w.channel(0, 0, {{dt1, kInf}}, byWorld);
        w.channel(1, w.out, {{dt1, firstOffer}, {dt2, nextOffer}}, open);
        w.channel(2, w.relay, {{dt1, 3 * carry}, {0x1p-56, 0x1p-107}}, open);
    }

    // 15.6 (T3-R12-L1). A full REST exit needs no spill reservation.
    // Slot zero owns the last ID. A rejected slot one must neither
    // dilute its gain nor replace its locus or create another channel.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto in = w.node(), out = w.sink(), rest = w.node(0, 4.0);
        w.edge(in, out);
        w.edge(out, rest, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<ConformanceGraph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return world.amount;
            if (info->conceptId == world.out) {
                const bool again = ++world.outSteps == 2;
                EXPECT_EQ(world.run->nextChannelId, uint64_t{UINT32_MAX} + again);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr(again ? "again" : "first"), 1.0), OGMR_STATUS_OK);
                if (again) {
                    EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("rejected"), 1.0), OGMR_STATUS_OUT_OF_MEMORY);
                    EXPECT_EQ(world.run->nextChannelId, uint64_t{UINT32_MAX} + 1);
                }
                return 0.0;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
        w.run->nextChannelId = UINT32_MAX - 2u;
        const auto checkSink = [&](const char* locus) {
            w.checkState(active);
            EXPECT_FALSE(w.run->lastStepOom);
            EXPECT_EQ(w.run->nextChannelId, uint64_t{UINT32_MAX} + 1);
            ASSERT_EQ(w.handles.size(), 3u);
            ASSERT_EQ(w.run->inChannels.size(), 1u);
            EXPECT_FALSE(w.run->inChannels[0].closed);
            ASSERT_EQ(w.run->outChannels.size(), 1u);
            const auto& parent = w.run->outChannels[0];
            EXPECT_FALSE(parent.closed);
            EXPECT_TRUE(parent.hasStreamKey);
            EXPECT_TRUE(parent.q.isZero());
            EXPECT_TRUE(w.run->nodeAcc[rest - 1].isZero());
            ASSERT_EQ(w.run->unhandledChs.size(), 1u);
            ASSERT_NO_FATAL_FAILURE(w.terminal(0, 2, Kind::MatchSpill, out, false));
            const auto& sink = w.run->unhandledChs[0];
            EXPECT_EQ(sink.channelId, UINT32_MAX);
            EXPECT_EQ(strFromView(sink.locus.view()), locus);
            EXPECT_EQ(sink.pendingDt, 0.0);
            const auto& key = w.run->unhandledKeys[sink.keyIdx];
            EXPECT_EQ(key.b, 0u);
            EXPECT_EQ(key.skIdx, parent.flowStreamKeyIdx);
        };
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        ASSERT_NO_FATAL_FAILURE(checkSink("first"));
        w.single(1.0, 0.0, 1.0, 0.0);
        w.expectOrder("O0 S0 O1 S1 O2 S2");
        const auto handle = w.run->unhandledChs[0].handle;
        const auto key = w.run->unhandledChs[0].keyIdx;
        w.amount = 0.25;
        ASSERT_NO_FATAL_FAILURE(w.step(0.5));
        ASSERT_NO_FATAL_FAILURE(checkSink("again"));
        EXPECT_EQ(w.run->unhandledChs[0].handle, handle);
        EXPECT_EQ(w.run->unhandledChs[0].keyIdx, key);
        EXPECT_EQ(handle->channelId, UINT32_MAX);
        w.single(1.25, 0.0, 1.25, 0.0);
        w.expectOrder("O0 S0 O1 S1 O2 S2 S0 S1 S2");
        w.channel(0, 0, {{1.0, kInf}, {0.5, kInf}}, open);
        w.channel(1, w.out, {{1.0, 1.0}, {0.5, 0.25}}, open);
        constexpr auto outDir = OGMR_CHANNEL_DIRECTION_OUT;
        const std::vector<ChannelEvent> spill{
            {'O', 2, outDir, w.m[0], 0, 0.0, kInf, 0, "first"},
            {'S', 2, outDir, w.m[0], 0, 1.0, 1.0, 0, "first"},
            {'S', 2, outDir, w.m[0], 0, 0.5, 0.25, 0, "again"},
        };
        EXPECT_EQ(w.events(outDir, 0), spill);
    }
}

TEST(RuntimeConformance, Round16_AllRound13AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto byWorld = OGMR_CLOSE_REASON_BY_WORLD;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
    constexpr auto active = OGMR_RUN_STATE_ACTIVE;
    constexpr auto finished = OGMR_RUN_STATE_FINISHED;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();
    constexpr double threshold = 0x1p-1022;
    const auto unit = ExactScalar::fromPow2(-1088);
    ExactScalar armed(threshold);
    armed.sub(unit);
    ExactScalar nearTiny(tiny);
    nearTiny.sub(unit);

    // 16.1a-b (T1-R13-M1, T1-R13-M2). Each successful revolution
    // contributes one weight 2^-j. Later batches include the old balance.
    enum class Split { Exit, Middle, Feedback };
    const auto subdivision = [&](OgmrStepMode mode, Split split, double dt, double epsilon,
                                 uint32_t entries, double absorbed, double lost) {
        SCOPED_TRACE(static_cast<int>(split));
        SCOPED_TRACE(dt);
        SCOPED_TRACE(epsilon);
        std::vector<ChannelEvent> baseline;
        std::vector<std::pair<size_t, uint32_t>> mergeCalls;
        std::vector<std::pair<std::string, double>> payload;
        for (uint32_t k : {1u, 2u, 4u}) {
            SCOPED_TRACE(k);
            ConformanceGraph w(1, 128, epsilon);
            w.observe(split == Split::Exit);
            const auto in = w.node(), r = w.node();
            const auto branch = split == Split::Middle ? w.node() : w.sink();
            w.edge(in, r, 1.0, 2.0);
            const auto shares = [&](OgmrNodeId to, uint32_t n) {
                for (uint32_t i = 0; i < n; ++i) w.edge(r, to, 0.5 / n);
            };
            shares(branch, split == Split::Feedback ? 1u : k);
            shares(r, split == Split::Feedback ? k : 1u);
            if (split == Split::Middle) w.edge(branch, w.sink());
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("p")));
            const size_t lowered = split == Split::Middle ? 4u : 3u;
            EXPECT_EQ(w.pb->edges.size(), lowered + k - 1);
            ASSERT_EQ(w.graph->edges.size(), lowered);
            const auto& exits = w.graph->outEdgeIndices[r - 1];
            ASSERT_EQ(exits.size(), 2u);
            for (auto i : exits) EXPECT_EQ(w.graph->edges[i].weight.cmp(0.5), 0);
            ASSERT_NO_FATAL_FAILURE(w.step(dt));
            w.checkState(finished);
            w.single(1.0, absorbed, lost, 0.0);
            ASSERT_EQ(w.merges.size(), split == Split::Exit ? 1u : 2u);
            const uint32_t firstBatch = split == Split::Middle ? 6u :
                                        split == Split::Feedback ? entries - 5u : 5u;
            EXPECT_EQ(w.merges.front().second, firstBatch);
            if (split != Split::Exit) EXPECT_EQ(w.merges.back().second, 1 + entries - firstBatch);
            std::vector<std::pair<std::string, double>> expected;
            double subtotal = 0.0;
            for (uint32_t i = 0; i < entries; ++i) {
                const auto exponent = split == Split::Middle ? i + 1 : entries - i;
                const double part = std::ldexp(1.0, -static_cast<int>(exponent));
                expected.emplace_back("p", part);
                subtotal += part;
                if (split != Split::Exit && i + 1 == firstBatch)
                    expected.emplace_back("p", subtotal);
            }
            EXPECT_EQ(w.merged, expected);
            EXPECT_EQ(subtotal, absorbed);
            EXPECT_EQ(w.outSteps, 1);
            EXPECT_EQ(w.delivered, absorbed);
            EXPECT_EQ(w.outDt, 0.5);
            ASSERT_EQ(w.run->outChannels.size(), 1u);
            EXPECT_TRUE(w.run->outChannels.front().closed);
            EXPECT_EQ(w.run->outChannels.front().refScale.cmp(1.0), 0);
            if (k == 1) {
                baseline = w.trace;
                mergeCalls = w.merges;
                payload = w.merged;
            } else {
                EXPECT_EQ(w.trace, baseline);
                EXPECT_EQ(w.merges, mergeCalls);
                EXPECT_EQ(w.merged, payload);
            }
        }
    };
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (double dt : {0.5, 1.0, 2.0})
            subdivision(mode, Split::Exit, dt, 0.125, 5, 31.0 / 32, 1.0 / 32);
        subdivision(mode, Split::Middle, 2.0, 1.0 / 256, 8, 255.0 / 256, 1.0 / 256);
        subdivision(mode, Split::Middle, 2.0, 1e-9, 29, 536870911.0 / 536870912, 0x1p-29);
        subdivision(mode, Split::Feedback, 2.0, 1.0 / 64, 7, 127.0 / 128, 1.0 / 128);
        subdivision(mode, Split::Feedback, 2.0, 1e-9, 30, 1073741823.0 / 1073741824, 0x1p-30);
    }

    // 16.1c. Keep the input open to inspect the charge one grid unit
    // below threshold. A binary64 projection would fire immediately.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto in = w.node(), a = w.node(0, threshold);
        w.splitWeight(in, a);
        w.amount = 2 * threshold;
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_EQ(w.graph->edges.size(), 1u);
        const auto& edge = w.graph->edges.front();
        EXPECT_EQ(edge.fromNode, in - 1);
        EXPECT_EQ(edge.toNode, a - 1);
        EXPECT_EQ(edge.bandwidth, kInf);
        ExactScalar weight(0.5);
        weight.sub(0x1p-67);
        EXPECT_LT(edge.weight.cmp(0.5), 0);
        EXPECT_EQ(edge.weight.cmp(weight), 0);
        ASSERT_NO_FATAL_FAILURE(w.step());
        w.checkState(active);
        EXPECT_FALSE(w.fired(a));
        EXPECT_EQ(w.run->nodeAcc[a - 1].cmp(armed), 0);
        ExactScalar rest(threshold);
        rest.add(unit);
        w.single(2 * threshold, 0.0, rest, armed);
        w.keepInputs = false;
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.step());
        w.checkState(finished);
        EXPECT_FALSE(w.fired(a));
        w.single(2 * threshold, 0.0, 2 * threshold, 0.0);
    }

    // 16.2a-b (T2-R13-H1, T3-R13-H1). The input leaves one unit
    // unassigned and one for the cycle. Each LIF lacks one unit, while
    // even the larger exact geometric share is only 2/3 of a unit.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (bool pipe : {true, false}) {
            SCOPED_TRACE(pipe);
            ConformanceGraph w(1, 128, 1e-9);
            w.traceDebits();
            const double theta = pipe ? threshold : tiny;
            const auto in = w.node(), x = w.node(0, theta), y = w.node(0, theta);
            const auto r = w.node(), p = w.node();
            if (pipe) {
                w.splitWeight(in, x);
                w.splitWeight(in, y);
                w.edge(in, r, 0x1p-67, threshold);
            } else {
                w.edge(in, x, 16383.0 / 32768);
                w.edge(in, y, 16383.0 / 32768);
                w.edge(in, r, 1.0 / 32768);
            }
            w.edge(r, x, 0.5);
            w.edge(r, p, 0.5);
            w.edge(p, y, 0.5);
            w.edge(p, r, 0.5);
            w.amount = 2 * theta;
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            ASSERT_EQ(w.pb->nodes.size(), 5u);
            ASSERT_EQ(w.graph->edges.size(), 7u);
            ASSERT_NO_FATAL_FAILURE(w.step(pipe ? 1.0 : 0.0));
            w.checkState(finished);
            EXPECT_EQ(w.run->tickSteppedEdges.size(), pipe ? 1u : 0u);
            EXPECT_FALSE(w.fired(x));
            EXPECT_FALSE(w.fired(y));
            EXPECT_EQ(w.run->activeTickFuel, 124u);
            w.single(2 * theta, 0.0, 2 * theta, 0.0);
            ASSERT_EQ(w.debits.size(), 4u);
            ExactScalar expected(unit);
            EXPECT_EQ(w.debits[0].cmp(expected), 0);
            expected.add(unit);
            EXPECT_EQ(w.debits[1].cmp(expected), 0);
            expected.add(pipe ? armed : nearTiny);
            EXPECT_EQ(w.debits[2].cmp(expected), 0);
            EXPECT_EQ(w.debits[3].cmp(2 * theta), 0);
        }
    }

    // 16.2c. Q and C have return edges so the ordinary exit distance
    // favors P -> R over P -> Q. Only C can retain the entire atom.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w(1, 128, 1e-9);
        w.traceDebits();
        const auto in = w.node(), a = w.node(0, tiny), b = w.node(0, tiny);
        const auto r = w.node(), p = w.node(), q = w.node(), c = w.node(0, tiny);
        w.edge(in, a, 16383.0 / 32768);
        w.edge(in, b, 16383.0 / 32768);
        w.edge(in, r, 1.0 / 32768);
        w.edge(r, a, 0.5);
        w.edge(r, p, 0.5);
        w.edge(p, b, 0.5);
        w.edge(p, r, 0.25);
        w.edge(p, q, 0.25);
        w.edge(q, p, 0.5);
        w.edge(q, c, 0.5);
        w.edge(c, q, 0.5);
        w.keepInputs = true;
        w.amount = 2 * tiny;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_LT(w.graph->exitDist[r - 1], w.graph->exitDist[q - 1]);
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        w.checkState(active);
        EXPECT_EQ(w.run->nodeAcc[a - 1].cmp(nearTiny), 0);
        EXPECT_EQ(w.run->nodeAcc[b - 1].cmp(nearTiny), 0);
        EXPECT_EQ(w.run->nodeAcc[c - 1].cmp(unit), 0);
        ExactScalar held(2 * tiny);
        held.sub(unit);
        w.single(2 * tiny, 0.0, unit, held);
        w.keepInputs = false;
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        w.checkState(finished);
        for (auto id : {a, b, c}) {
            EXPECT_FALSE(w.fired(id));
            EXPECT_TRUE(w.run->nodeAcc[id - 1].isZero());
        }
        ASSERT_EQ(w.debits.size(), 4u);
        EXPECT_EQ(w.debits[0].cmp(unit), 0);
        EXPECT_EQ(w.debits[1].cmp(tiny), 0);
        EXPECT_EQ(w.debits[2].cmp(held), 0);
        EXPECT_EQ(w.debits[3].cmp(2 * tiny), 0);
        w.single(2 * tiny, 0.0, 2 * tiny, 0.0);
    }

    // 16.2d. Supply either denomination of the same value. P receives
    // u in M2, enough to fire B or (after conversion) close A's u/2 gap.
    // The exact cycle gives B only 2u/3 and A only u/6 in M1.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (bool reverse : {false, true}) {
            SCOPED_TRACE(reverse);
            ConformanceGraph w(2, 128, 1e-9);
            w.convert(0, 1, 2.0);
            w.convert(1, 0, 0.5);
            const auto in = w.node(reverse ? 1 : 0);
            const auto a = w.node(0, tiny), b = w.node(1, 2 * tiny);
            const auto r = w.node(), p = w.node(1);
            w.edge(in, a, 0.5 - 0x1p-16);
            w.edge(in, b, 0.5 - 0x1p-16);
            w.edge(in, p, 0x1p-16);
            w.edge(r, a, 0.5);
            w.edge(r, p, 0.5);
            w.edge(p, b, 0.5);
            w.edge(p, r, 0.5);
            w.amount = 2 * tiny;
            w.otherAmount = 4 * tiny;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step(0.0));
            w.checkState(finished);
            EXPECT_FALSE(w.fired(a));
            EXPECT_FALSE(w.fired(b));
            if (reverse) {
                ExactScalar first(tiny), converted(2 * tiny), second(2 * tiny);
                first.sub(ExactScalar::fromPow2(-1089));
                converted.sub(unit);
                second.add(unit);
                w.balance(0, 0.0, 0.0, first, 0.0, first, 0.0);
                w.balance(1, 4 * tiny, 0.0, second, 0.0, 0.0, converted);
            } else {
                w.balance(0, 2 * tiny, 0.0, tiny, 0.0, 0.0, tiny);
                w.balance(1, 0.0, 0.0, 2 * tiny, 0.0, 2 * tiny, 0.0);
            }
            auto value = w.run->ledger[0].unhandled;
            value.add(w.run->ledger[0].unhandled);
            value.add(w.run->ledger[1].unhandled);
            EXPECT_EQ(value.cmp(4 * tiny), 0);
        }
    }

    // 16.3a (T3-R13-M1). Routing, accumulation and a terminal LIF
    // pulse consume exactly three activations. No fuel remains for a tail.
    std::vector<ChannelEvent> singlePipe;
    for (bool parallel : {false, true}) {
        SCOPED_TRACE(parallel);
        ConformanceGraph w(1, 3);
        const auto in = w.node(), lif = w.node(0, 2.0);
        const size_t pipes = parallel ? 2u : 1u;
        for (size_t i = 0; i < pipes; ++i)
            w.edge(in, lif, parallel ? 0.5 : 1.0, parallel ? 10.0 : 20.0);
        w.amount = 2.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        ASSERT_EQ(w.graph->edges.size(), pipes);
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        EXPECT_EQ(w.run->tickSteppedEdges.size(), pipes);
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        EXPECT_TRUE(w.fired(lif));
        EXPECT_TRUE(w.run->nodeAcc[lif - 1].isZero());
        w.single(2.0, 0.0, 2.0, 0.0);
        w.expectOrder("O0 S0 C0 O1 S1 C1");
        w.channel(0, 0, {{1.0, kInf}}, byWorld, 20.0);
        w.channel(1, 0, {{0.9, 2.0}}, depleted);
        if (parallel) EXPECT_EQ(w.trace, singlePipe);
        else singlePipe = w.trace;
    }

    // 16.3b. Use two unit-rate streams so each exact prefix amount
    // equals its duration. Only a strictly earlier arrival cuts them.
    for (double arrival : {0.9, 0.95}) {
        SCOPED_TRACE(arrival);
        ConformanceGraph w;
        const auto lif = w.node(0, 0.2);
        w.observe(false);
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        const bool early = arrival > 0.9;
        const double width = early ? 1.0 - arrival : 0.1;
        const double impulse = early ? 0.2 - 2 * width : 0.1;
        const auto inject = [&](double rem, double span, double amount) {
            auto& t = w.run->pendingTokens.emplace_back(w.run->alloc);
            t.targetNode = lif - 1;
            t.isContinuous = span > 0.0;
            t.remDt = rem;
            t.spanDt = span;
            t.amount.set(amount);
            t.refScale.set(amount);
            t.locus.assign(bvStr("L"));
            w.run->ledger[0].inflow.add(amount);
        };
        inject(1.0, 0.1, 0.1);
        inject(1.0, 0.1, 0.1);
        inject(arrival, 0.0, impulse);
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        EXPECT_TRUE(w.fired(lif));
        std::vector<std::pair<std::string, double>> expected{{"L", width}, {"L", width}};
        if (early) {
            expected.emplace_back("p", 2 * width);
            expected.emplace_back("L", impulse);
            expected.emplace_back("L", 0.1 - width);
            expected.emplace_back("L", 0.1 - width);
        }
        EXPECT_EQ(w.merged, expected);
        EXPECT_EQ(w.run->maxActivationsPerStep - w.run->activeTickFuel, early ? 4u : 3u);
        ExactScalar total(0.2);
        total.add(impulse);
        w.single(total, 0.0, total, 0.0);
        w.channel(1, 0, {{arrival, 0.2}}, depleted, kInf, "p");
        w.channel(2, 0, {{0.0, impulse}}, depleted, kInf, early ? "p" : "L");
    }

    // 16.4 (T4-R13-M1). Each traversal delivers half the remainder
    // to Y, so the infinite sum is exactly u. Either local half alone
    // leaves Y below threshold. Both routers have a real exit.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto in = w.node(), r = w.node(), p = w.node(), y = w.node(0, tiny);
        w.edge(in, r);
        w.edge(r, p, 0.5);
        w.edge(r, y, 0.5);
        w.edge(p, r, 0.5);
        w.edge(p, y, 0.5);
        w.edge(y, w.sink());
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
        // The public callback cannot express u. Seed one exact pending
        // input and its ledger credit, with the other 16383 units in Y.
        w.run->nodeAcc[y - 1].add(nearTiny);
        w.run->nodeCleanAcc[y - 1].add(nearTiny);
        auto& atom = w.run->pendingTokens.emplace_back(w.run->alloc);
        atom.targetNode = r - 1;
        atom.amount.add(unit);
        atom.refScale.add(unit);
        atom.locus.assign(bvStr("L"));
        w.run->ledger[0].inflow.add(tiny);
        w.single(tiny, 0.0, 0.0, tiny);
        auto local = nearTiny;
        local.add(ExactScalar::fromPow2(-1089));
        ASSERT_LT(local.cmp(tiny), 0);
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        w.checkState(finished);
        EXPECT_TRUE(w.fired(y));
        EXPECT_EQ(w.outOpens, 1);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, tiny);
        w.channel(1, w.out, {{0.0, tiny}}, depleted);
        EXPECT_TRUE(w.run->nodeAcc[y - 1].isZero());
        EXPECT_TRUE(w.run->nodeCleanAcc[y - 1].isZero());
        EXPECT_EQ(w.spillSteps, 0);
        w.single(tiny, tiny, 0.0, 0.0);
    }

}

TEST(RuntimeConformance, Round17_AllRound14AuditCounterexamples) {
    using namespace ogmr::detail;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto active = OGMR_RUN_STATE_ACTIVE;
    constexpr auto finished = OGMR_RUN_STATE_FINISHED;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
    constexpr double theta = 0x1p-1022;
    constexpr double supply = 2 * theta;
    const auto u = ExactScalar::fromPow2(-1088);
    const auto half = ExactScalar::fromPow2(-1089);
    const auto quarter = ExactScalar::fromPow2(-1090);

    // 17.1a-b (T2-R14-H1). One exit receives u in the geometric
    // limit. Two exits receive u/2 each. Each charge lacks exactly 3u/4.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (bool two : {false, true}) {
            SCOPED_TRACE(two);
            ConformanceGraph w;
            w.traceDebits();
            const auto in = w.node(), r = w.node(), y = w.node(0, theta);
            const auto z = two ? w.node(0, theta) : 0u;
            const auto out = w.sink();
            w.edge(in, r, 0x1p-67);
            w.edge(r, r, 0.5, theta);
            const auto arm = [&](OgmrNodeId lif) {
                w.edge(in, lif, 0.5 - 0x1p-34);
                w.edge(in, lif, 0x1p-34 - 3 * 0x1p-69);
                w.edge(r, lif, two ? 0.25 : 0.5);
                w.edge(lif, out);
            };
            arm(y);
            if (two) arm(z);
            w.amount = supply;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            w.checkState(finished);
            w.emptyLoop(r, theta);
            EXPECT_EQ(w.fired(y), !two);
            if (two) {
                EXPECT_FALSE(w.fired(z));
                w.noOutput();
                // First the unallocated half unit, then the entire atom,
                // then each subthreshold balance in node order.
                ASSERT_EQ(w.debits.size(), 4u);
                EXPECT_EQ(w.debits[0].cmp(half), 0);
                auto lost = half;
                lost.add(u);
                EXPECT_EQ(w.debits[1].cmp(lost), 0);
                lost = ExactScalar(theta);
                lost.add(half);
                lost.add(quarter);
                EXPECT_EQ(w.debits[2].cmp(lost), 0);
                EXPECT_EQ(w.debits[3].cmp(supply), 0);
                w.single(supply, 0.0, supply, 0.0);
            } else {
                EXPECT_EQ(w.outOpens, 1);
                EXPECT_EQ(w.outSteps, 1);
                EXPECT_EQ(w.delivered, theta);
                ASSERT_EQ(w.debits.size(), 2u);
                ExactScalar lost(theta);
                lost.sub(quarter);
                EXPECT_EQ(w.debits[0].cmp(lost), 0);
                EXPECT_EQ(w.debits[1].cmp(theta), 0);
                w.single(supply, theta, theta, 0.0);
            }
        }
    }

    // 17.1c (T4-R14-M1). Observe the exact excess over the threshold
    // before closing the input flushes the remaining charge.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto in = w.node(), lif = w.node(0, 0.5);
        w.splitWeight(in, lif);
        w.edge(lif, w.sink());
        constexpr double amount = 1.0 + 0x1p-32;
        w.amount = amount;
        w.keepInputs = true;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_EQ(w.graph->outEdgeIndices[in - 1].size(), 1u);
        ASSERT_NO_FATAL_FAILURE(w.step());
        w.checkState(active);
        ExactScalar excess(0x1p-33);
        excess.sub(0x1p-67);
        excess.sub(0x1p-99);
        EXPECT_TRUE(w.fired(lif));
        EXPECT_EQ(w.run->nodeAcc[lif - 1].cmp(excess), 0);
        ExactScalar lost(0.5 + 0x1p-32);
        lost.sub(excess);
        w.single(amount, 0.5, lost, excess);
        w.keepInputs = false;
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.step());
        w.checkState(finished);
        EXPECT_EQ(w.outOpens, 1);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.delivered, 0.5);
        w.single(amount, 0.5, amount - 0.5, 0.0);
    }

    // 17.2 (T2-R14-H2). From R each revolution retains 1/8, so the
    // original shares are (4, 2, 1) * u/7. Restarting at P would give Y
    // 4u/7 and incorrectly close its u/2 gap.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (bool pause : {false, true}) {
            SCOPED_TRACE(pause);
            for (bool live : {false, true}) {
                SCOPED_TRACE(live);
                ConformanceGraph w(1, pause ? 2u : 128u);
                w.traceDebits();
                const auto in = w.node(), r = w.node(), p = w.node();
                const auto a = w.node(0, theta), y = w.node(0, theta), c = w.node(0, theta);
                w.edge(in, r, 0x1p-67);
                w.splitWeight(in, a);
                w.edge(in, y, 0.5 - 0x1p-34);
                w.edge(in, y, 0x1p-34 - 0x1p-68);
                w.edge(r, a, 0.5);
                w.edge(r, p, 0.5);
                w.edge(p, r, 0.25);
                w.edge(p, y, 0.5);
                w.edge(p, c, 0.25);
                w.edge(y, w.sink());
                w.amount = supply;
                w.keepInputs = live;
                ASSERT_NO_FATAL_FAILURE(w.start(mode));
                ASSERT_NO_FATAL_FAILURE(w.step(0.0));
                ExactScalar held(supply);
                held.sub(half);
                if (pause) {
                    EXPECT_EQ(ogmrRunGetState(w.run), active);
                    w.expectLimit(1);
                    EXPECT_EQ(w.run->activeTickFuel, 0u);
                    w.single(supply, 0.0, half, held);
                    const auto& pending = w.run->pendingTokens;
                    ASSERT_EQ(pending.size(), 3u);
                    const auto& atom = pending.front();
                    ASSERT_EQ(atom.targetNode, p - 1);
                    EXPECT_EQ(atom.amount.cmp(u), 0);
                    ASSERT_LT(atom.indivisiblePlanIdx, w.run->indivisiblePlans.size());
                    const auto& plan = w.run->indivisiblePlans[atom.indivisiblePlanIdx];
                    ASSERT_EQ(plan.size(), w.graph->nCV);
                    const auto seventh = [&](uint64_t n) {
                        return ExactPosRat(BigUint::fromU64(w.run->alloc, n),
                                           BigUint::fromU64(w.run->alloc, 7), -1088);
                    };
                    EXPECT_EQ(ExactPosRat::cmp(plan[a - 1], seventh(4)), 0);
                    EXPECT_EQ(ExactPosRat::cmp(plan[y - 1], seventh(2)), 0);
                    EXPECT_EQ(ExactPosRat::cmp(plan[c - 1], seventh(1)), 0);
                    w.amount = 0.0;
                    ASSERT_NO_FATAL_FAILURE(w.step(0.0));
                    w.expectLimit(2);
                    ASSERT_EQ(pending.size(), 2u);
                    EXPECT_EQ(w.run->nodeAcc[c - 1].cmp(u), 0);
                    w.single(supply, 0.0, half, held);
                    ASSERT_NO_FATAL_FAILURE(w.step(0.0));
                }
                const size_t limits = pause ? 2u : 0u;
                ExactScalar chargeA(theta), chargeY(theta);
                chargeA.sub(u);
                chargeY.sub(half);
                if (live) {
                    w.checkState(active, limits);
                    EXPECT_EQ(w.run->nodeAcc[a - 1].cmp(chargeA), 0);
                    EXPECT_EQ(w.run->nodeAcc[y - 1].cmp(chargeY), 0);
                    EXPECT_EQ(w.run->nodeAcc[c - 1].cmp(u), 0);
                    w.single(supply, 0.0, half, held);
                    w.keepInputs = false;
                    w.amount = 0.0;
                    ASSERT_NO_FATAL_FAILURE(w.step(0.0));
                }
                w.checkState(finished, limits);
                for (auto v : {a, y, c}) EXPECT_FALSE(w.fired(v));
                w.noOutput();
                w.single(supply, 0.0, supply, 0.0);
                // C flushes last. Its exact debit must be u even though
                // its callback budget rounds to zero.
                ASSERT_EQ(w.debits.size(), 4u);
                EXPECT_EQ(w.debits[0].cmp(half), 0);
                EXPECT_EQ(w.debits[1].cmp(chargeY), 0);
                ExactScalar beforeC(supply);
                beforeC.sub(u);
                EXPECT_EQ(w.debits[2].cmp(beforeC), 0);
                EXPECT_EQ(w.debits[3].cmp(supply), 0);
            }
        }
    }

    // 17.3 (T3-R14-H1). The atom must take R -> P -> S on tick one.
    // At S the exact queue is u, below the smallest binary64 offer.
    // A companion LIF adds the same u to a charge one unit short of
    // denorm_min so that the adapter can consume the full pulse.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (bool aggregate : {false, true}) {
            SCOPED_TRACE(aggregate);
            constexpr double a = 0x1p-544;
            constexpr double tiny = 0x1p-1074;
            ConformanceGraph w;
            w.traceDebits();
            const auto in = w.node(), r = w.node(), p = w.node(), s = w.sink();
            const auto exit = aggregate ? w.node(0, tiny) : s;
            w.edge(in, r, a);
            w.edge(r, r, 0.5, a);
            w.edge(r, p, 0.5);
            w.edge(p, r, 0.5);
            w.edge(p, exit, 0.5);
            if (aggregate) {
                w.edge(in, exit, 0x1p-530 - a);
                w.edge(exit, s);
            }
            w.amount = a;
            ASSERT_NO_FATAL_FAILURE(w.start(mode, bvStr("L")));
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            w.checkState(finished);
            w.emptyLoop(r, a);
            EXPECT_EQ(w.outOpens, 1);
            EXPECT_EQ(w.outSteps, 1);
            ASSERT_EQ(w.run->outChannels.size(), 1u);
            EXPECT_EQ(w.run->outChannels.front().nodeIdx, s - 1);
            EXPECT_TRUE(w.run->outChannels.front().q.isZero());
            ExactScalar lost(a);
            if (aggregate) {
                EXPECT_TRUE(w.fired(exit));
                EXPECT_EQ(w.delivered, tiny);
                lost.sub(tiny);
                w.single(a, tiny, lost, 0.0);
            } else {
                EXPECT_TRUE(w.sawGridUnit);
                w.channel(2, w.out, {{1.0, 0.0}}, depleted);
                lost.sub(u);
                ASSERT_EQ(w.debits.size(), 2u);
                EXPECT_EQ(w.debits.front().cmp(lost), 0);
                EXPECT_EQ(w.debits.back().cmp(a), 0);
                w.single(a, 0.0, a, 0.0);
            }
        }
    }

    // 17.4 (T3-R14-H2). Q forwards to Y without splitting. The exact
    // shares 2u/3 and u/3 both fall short of the two one-unit gaps.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        w.traceDebits();
        const auto in = w.node(), x = w.node(0, theta), y = w.node(0, theta);
        const auto r = w.node(), p = w.node(), q = w.node();
        w.splitWeight(in, x);
        w.splitWeight(in, y);
        w.edge(in, r, 0x1p-67);
        w.edge(r, x, 0.5);
        w.edge(r, p, 0.5);
        w.edge(p, r, 0.5);
        w.edge(p, q, 0.5);
        w.edge(q, y);
        w.edge(y, w.sink());
        w.amount = supply;
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(0.0));
        w.checkState(finished);
        EXPECT_FALSE(w.fired(x));
        EXPECT_FALSE(w.fired(y));
        w.noOutput();
        w.single(supply, 0.0, supply, 0.0);
        ASSERT_EQ(w.debits.size(), 4u);
        EXPECT_EQ(w.debits[0].cmp(u), 0);
        EXPECT_EQ(w.debits[1].cmp(ExactScalar::fromPow2(-1087)), 0);
        ExactScalar afterX(theta);
        afterX.add(u);
        EXPECT_EQ(w.debits[2].cmp(afterX), 0);
        EXPECT_EQ(w.debits[3].cmp(supply), 0);
    }

    // 17.5a (T3-R14-M1). C contributes 9 after 9/10 of the tick.
    // L needs all 2 units from its own pipes. Its final window starts
    // with 0.1 remaining and spans 1.0 - 0.9, leaving exactly 2^-55.
    std::vector<ChannelEvent> singlePipe;
    for (bool parallel : {false, true}) {
        SCOPED_TRACE(parallel);
        ConformanceGraph w(1, 8);
        const auto in = w.node(), c = w.node(0, 9.0), lif = w.node(0, 11.0);
        w.edge(in, c, 0.625, 10.0);
        const size_t count = parallel ? 2u : 1u;
        for (size_t i = 0; i < count; ++i)
            w.edge(in, lif, parallel ? 0.0625 : 0.125, parallel ? 1.0 : 2.0);
        w.edge(c, lif);
        w.amount = 16.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        EXPECT_EQ(w.run->activeTickFuel, 0u);
        ASSERT_EQ(w.run->tickSteppedEdges.size(), count + 1);
        EXPECT_EQ(w.graph->edges[w.run->tickSteppedEdges.front()].toNode, c - 1);
        EXPECT_TRUE(w.fired(c));
        EXPECT_TRUE(w.fired(lif));
        w.single(16.0, 0.0, 16.0, 0.0);
        w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2 O3 S3 C3");
        w.channel(1, 0, {{1.0, 4.0}}, depleted);
        w.channel(2, 0, {{0x1p-55, 11.0}}, depleted);
        w.channel(3, 0, {{0.0, 1.0}}, depleted);
        if (parallel) EXPECT_EQ(w.trace, singlePipe);
        else singlePipe = w.trace;
    }

    // 17.5b (T4-R15-M1). Larger remaining times are earlier.
    const auto compete = [&](double threshold, double firstTime, double secondTime, bool secondHead,
                             double span = 0.1) {
        SCOPED_TRACE(::testing::Message() << std::hexfloat << threshold << " vs " << secondTime);
        ConformanceGraph w;
        const auto l1 = w.node(0, threshold), l2 = w.node(0, 0.5);
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        const auto competitor = [&] { w.inject(l2, 1.0, 1.0 - secondTime, 0.5); };
        if (secondHead) competitor();
        w.inject(l1, 1.0, span, span);
        w.inject(l1, 1.0, span, span);
        w.inject(l1, 1.0 - span, 0.0, 0.0625);
        if (!secondHead) competitor();
        ExactScalar total(2 * span);
        total.add(0.5625);
        w.single(total, 0.0, 0.0, total);
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished);
        EXPECT_TRUE(w.fired(l1));
        EXPECT_TRUE(w.fired(l2));
        w.single(total, 0.0, total, 0.0);
        const double residual = 2 * span - threshold;
        const bool firstWins = firstTime > secondTime || (firstTime == secondTime && !secondHead && residual >= 0.0);
        w.channel(firstWins ? 2u : 3u, 0, {{firstTime, threshold}}, depleted);
        w.channel(firstWins ? 3u : 2u, 0, {{secondTime, 0.5}}, depleted);
        const double leftover = 0.0625 + residual;
        if (leftover > 0.0) w.channel(4, 0, {{0.0, leftover}}, depleted);
        EXPECT_EQ(w.spillSteps, leftover > 0.0 ? 3 : 2);
        EXPECT_EQ(w.run->maxActivationsPerStep - w.run->activeTickFuel, residual > 0.0 ? 6u : 5u);
    };
    // Exact dyadic ties at 0.875. Two direct events preserve queue order.
    // If L1 needs the impulse, its passive boundary loses to L2's direct event.
    compete(0.25, 0.875, 0.875, false, 0.125);
    compete(0.3125, 0.875, 0.875, false, 0.125);
    // The binary64 values 0.1 and 0.9 are not exact complements. Probe
    // both neighbors of the rounded endpoint with the later pulse first.
    const double earlier = std::nextafter(0.9, 1.0);
    const double later = std::nextafter(0.9, 0.0);
    compete(0.2, 0.9, later, true);
    compete(0.2, 0.9, earlier, false);
    // L1's total rate is 2. Five ULPs of excess at 0.2 leave 5/8 of
    // one ULP at 0.9. Reconstructing the span as 1 - (1 - 0.1)
    // discards two of those five ULPs and makes L2 win the rounded tie.
    compete(0.2 - 5 * 0x1p-55, earlier, 0.9, true);

    // Case D. A unit-rate stream has exactly 1 - tiny before the impulse
    // even though that duration rounds to 1. The impulse completes the
    // pulse, leaving the entire tiny suffix with its original histories.
    for (bool mixed : {false, true}) {
        SCOPED_TRACE(mixed);
        constexpr double tiny = 1e-20;
        ConformanceGraph w(1, 3);
        const auto lif = w.node(0, 1.0);
        w.amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(w.start(exact, bvStr("L")));
        w.inject(lif, 1.0, 1.0, mixed ? 0.5 : 1.0);
        if (mixed) w.inject(lif, 1.0, 1.0, 0.5, false);
        w.inject(lif, tiny, 0.0, tiny);
        ExactScalar total(1.0);
        total.add(tiny);
        w.single(total, 0.0, 0.0, total);
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        EXPECT_EQ(ogmrRunGetState(w.run), active);
        w.expectLimit(1);
        EXPECT_TRUE(w.fired(lif));
        w.channel(1, 0, {{tiny, 1.0}}, depleted);
        EXPECT_TRUE(w.run->nodeAcc[lif - 1].isZero());
        const auto& pending = w.run->pendingTokens;
        ASSERT_EQ(pending.size(), mixed ? 2u : 1u);
        for (size_t i = 0; i < pending.size(); ++i) {
            w.expectToken(i, lif, mixed ? tiny * 0.5 : tiny, tiny, tiny, true);
            EXPECT_EQ(pending[i].cleanCredit, i == 0);
            EXPECT_EQ(pending[i].effEndRemDt(), 0.0);
        }
        w.single(total, 0.0, 1.0, tiny);
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.checkState(finished, 1);
        w.channel(2, 0, {{0.0, tiny}}, depleted);
        EXPECT_EQ(w.spillSteps, 2);
        w.single(total, 0.0, total, 0.0);
    }
}

TEST(RuntimeConformance, Round18_AllRound15AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto finished = OGMR_RUN_STATE_FINISHED;
    constexpr double theta = 0x1p-1022;

    // 18.1 (T3-R15-H1). Of 2u, the loop takes u. X lacks u and can
    // receive 4u/3 eventually, but only 4u/7 without the delayed return.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        for (double leak : {0.0, 4096.0}) {
            SCOPED_TRACE(leak);
            ConformanceGraph w;
            const auto in = w.node(), x = w.node(0, theta, leak);
            const auto r = w.node(), p = w.node(), s = w.sink();
            w.splitWeight(in, x);
            w.edge(in, r, 0x1p-66);
            w.edge(r, r, 0.5, theta);
            w.edge(r, p, 0.25);
            w.edge(r, x, 0.25);
            w.edge(p, r, 0.5);
            w.edge(p, s, 0.5);
            w.edge(x, s);
            w.amount = 2 * theta;
            ASSERT_NO_FATAL_FAILURE(w.start(mode));
            ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            ASSERT_EQ(w.run->intBufs.size(), 1u);
            EXPECT_TRUE(w.run->intBufs.front().q.isZero());
            EXPECT_EQ(w.fired(x), leak == 0.0);
            if (leak > 0.0) {
                EXPECT_TRUE(w.sawGridUnit);
                // FIXED decays the retained charge at the start of the next tick.
                if (mode == fixed) ASSERT_NO_FATAL_FAILURE(w.step(1.0));
            }
            w.checkState(finished);
            const double absorbed = leak == 0.0 ? theta : 0.0;
            EXPECT_EQ(w.delivered, absorbed);
            w.single(2 * theta, absorbed, 2 * theta - absorbed, 0.0);
        }
    }

    // 18.2 (T3-R15-H2). The first tick routes twice. The deficit
    // halves the queue each tick until the last grid unit spills.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        ConformanceGraph w;
        const auto in = w.node(), r = w.node(), x = w.node(0, 2.0);
        w.edge(in, r);
        w.edge(r, r, 0.5, 1.0);
        w.edge(r, x, 0.25);
        const int start = mode == fixed ? 0 : -1070;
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
        EXPECT_FALSE(w.fired(x));
        w.single(w.amount, 0.0, w.amount, 0.0);
    }

    // 18.3 (T3-R15-M1, T4-R16-L1). At C's firing, L's pipes contribute exactly
    // 20 - 20 * binary64(0.15) = 17 + 2^-53, enough for a direct pulse.
    std::vector<ChannelEvent> singlePipe;
    for (bool parallel : {false, true}) {
        SCOPED_TRACE(parallel);
        ConformanceGraph w(1, 8);
        const auto in = w.node(), c = w.node(0, 17.0), lif = w.node(0, 34.0);
        w.edge(in, c, 0.3125, 20.0);
        const size_t count = parallel ? 2u : 1u;
        for (size_t i = 0; i < count; ++i)
            w.edge(in, lif, parallel ? 0.15625 : 0.3125, parallel ? 10.0 : 20.0);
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
        w.expectOrder("O0 S0 C0 O1 S1 C1 O2 S2 C2 O3 S3 C3 O4 S4 C4");
        w.channel(1, 0, {{1.0, 24.0}}, OGMR_CLOSE_REASON_DEPLETED);
        w.channel(2, 0, {{0.15, 34.0}}, OGMR_CLOSE_REASON_DEPLETED);
        w.channel(3, 0, {{0.0, 3.0}}, OGMR_CLOSE_REASON_DEPLETED);
        w.channel(4, 0, {{0.0, 3.0}}, OGMR_CLOSE_REASON_DEPLETED);
        if (parallel) EXPECT_EQ(w.trace, singlePipe);
        else singlePipe = w.trace;
    }
}
} // namespace
