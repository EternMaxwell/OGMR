#include "conformance_harness.hpp"

namespace {

using namespace ogmr::test;
void checkHugeFixedPulse() {
    using ogmr::detail::ExactScalar;
    ConformanceGraph w;
    const auto in = w.node(), lif = w.node(0, 0.25, 2.0);
    w.edge(in, lif);
    w.edge(lif, w.sink());
    w.amount = 1e308;
    w.keepInputs = true;
    ASSERT_NO_FATAL_FAILURE(w.start());
    ASSERT_NO_FATAL_FAILURE(w.step(1e308));
    EXPECT_EQ(w.diagnostics, 0);
    EXPECT_EQ(w.outSteps, 1);
    EXPECT_EQ(w.delivered, 0.25);
    const auto& charge = w.run->nodeAcc[lif - 1];
    EXPECT_EQ(charge.toDouble(), 0.25);
    EXPECT_LT(charge.cmp(0.25), 0);
    ExactScalar deficit(0.25);
    deficit.sub(charge);
    EXPECT_EQ(deficit.cmp(ExactScalar::fromPow2(-961)), 0);
    w.expectOrder("O0 S0 O1 O2 S2 C2 S1");
    w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1e308, kInf}}, -1, kInf);
    w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], 0, 1, {{1e308, 1e308}}, -1, kInf);
    w.expectChannel(OGMR_CHANNEL_DIRECTION_OUT, w.m[0], w.out, 2, {{1e308, 0.25}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
}

void checkFractionalFlowCap() {
    using ogmr::detail::ExactScalar;
    constexpr auto outDir = OGMR_CHANNEL_DIRECTION_OUT;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;
    constexpr double offer1 = 0x1.ffffffffffffep+1023, offer2 = 0x1.999999999999ep+1022;
    constexpr double flow1 = 0x1.b6db6db6db6d9p+1022, flow2 = 0x1.5f15f15f15f19p+1021;
    ConformanceGraph w(2);
    w.convert(0, 1, 4.0);
    w.relay = w.addConcept("flow");
    w.delay = w.addConcept("rest");
    const auto in = w.node(), out = w.sink(1);
    w.edge(in, out);
    w.edge(out, w.node(1, 0, 0, w.relay), 0.3, kInf, OGMR_EXIT_KIND_FLOW);
    w.edge(out, w.node(1, 0, 0, w.delay), 1.0, kInf, OGMR_EXIT_KIND_REST);
    w.amount = 0x1p1023;

    // w = N / 2^54. Long-divide offer1 / (1-w) = (2^53-2) * 2^1025 / D
    // through bit -64. Each set bit debits w * 2^bit from the carry.
    constexpr uint64_t d = (uint64_t{1} << 54) - 5404319552844595ULL;
    uint64_t rem = (uint64_t{1} << 53) - 2;
    auto carry = ExactScalar::fromPow2(1025);
    carry.sub(offer1);
    for (int bit = 1024; bit >= -64; --bit) {
        rem *= 2;
        if (rem >= d) {
            rem -= d;
            carry.sub(std::ldexp(0.3, bit));
        }
    }
    if (rem) carry.sub(std::ldexp(0.3, -64)); // round the debit up

    ASSERT_NO_FATAL_FAILURE(w.start());
    ASSERT_NO_FATAL_FAILURE(w.step());
    ASSERT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_ACTIVE);
    EXPECT_EQ(w.diagnostics, 0);
    ASSERT_EQ(w.run->outChannels.size(), 2u);
    EXPECT_EQ(w.run->outChannels[0].q.cmp(carry), 0);
    EXPECT_EQ(w.run->outChannels[0].q.toDoubleFloor(), 0x1.2492492492495p+1023);
    w.expectOrder("O0 S0 C0 O1 S1 O2 S2 O3 S3 C3 C2");
    w.expectChannel(OGMR_CHANNEL_DIRECTION_IN, w.m[0], 0, 0, {{1.0, kInf}}, OGMR_CLOSE_REASON_BY_WORLD, kInf);
    w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, offer1}}, -1, kInf);
    w.expectChannel(outDir, w.m[1], w.relay, 2, {{1.0, flow1}}, depleted, kInf);
    w.expectChannel(outDir, w.m[1], 0, 3, {{1.0, 0x1.397829cbc14e8p+968}}, depleted, kInf);
    EXPECT_TRUE(w.events(outDir, w.delay).empty());

    ASSERT_NO_FATAL_FAILURE(w.step());
    EXPECT_EQ(ogmrRunGetState(w.run), OGMR_RUN_STATE_FINISHED);
    EXPECT_EQ(w.diagnostics, 0);
    w.expectOrder("O0 S0 C0 O1 S1 O2 S2 O3 S3 C3 C2 S1 C1 O4 S4 O5 S5 C5 C4");
    w.expectChannel(outDir, w.m[1], w.out, 1, {{1.0, offer1}, {1.0, offer2}}, depleted, kInf);
    w.expectChannel(outDir, w.m[1], w.relay, 4, {{1.0, flow2}}, depleted, kInf);
    w.expectChannel(outDir, w.m[1], 0, 5, {{1.0, 0x1.8d0fac687d631p+967}}, depleted, kInf);
    EXPECT_TRUE(w.events(outDir, w.delay).empty());

    // The REST sentinel never opened. Both exact unhandled tails belong
    // to the FLOW child, whose binary64 offers alone omit the low bits.
    ExactScalar flow = w.run->ledger[1].unhandled;
    ExactScalar parent;
    for (const auto& e : w.trace) {
        if (e.event != 'S' || e.direction != outDir) continue;
        if (e.conceptId == w.relay) flow.add(e.budget);
        if (e.conceptId == w.out) parent.add(e.budget);
    }
    const ExactScalar expectedFlow(std::ldexp(0.3, 1025));
    auto expectedParent = ExactScalar::fromPow2(1025);
    expectedParent.sub(expectedFlow);
    EXPECT_EQ(flow.cmp(expectedFlow), 0);
    EXPECT_EQ(parent.cmp(expectedParent), 0);
    EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
}

/* ========================================================================= */
/* ROUND 1A / 1B NUMERICAL EXACTNESS & EDGE-CASE REGRESSION SUITE            */
/* ========================================================================= */

TEST(RuntimeConformance, Round1A_LexiconExactApspNoArbOverflowRule4AndOrderBBigUint) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    // 1. Lexicon APSP: approximate tie (1e-13) MUST NOT override maximum-rate rule!
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("A"), &mA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("B"), &mB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 1.0, 0.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 1.0 + 1e-13, 0.5), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        const auto* rt = lex->getRoute(0, 1);
        ASSERT_NE(rt, nullptr);
        EXPECT_EQ(rt->edges.size(), 1u);
        EXPECT_GT(rt->edges[0].rate, 1.0);
        EXPECT_DOUBLE_EQ(rt->edges[0].loss, 0.5);
        ogmrLexiconRelease(lex);
        ogmrLexiconBuilderRelease(lb);
    }

    // 2. Bellman-Ford overflow resistance: rate = 1e308, loss = 0.9 (rate/(1-loss) = 1e309 > DBL_MAX)
    //    paired with rate = 1e-308 -> cycle gain = 10.0 > 1 MUST BE REJECTED!
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("A"), &mA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("B"), &mB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 1e308, 0.9), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mA, 1e-308, 0.0), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(lex, nullptr);
        ogmrLexiconBuilderRelease(lb);
    }

    // 3. Rule 4 exponential ratio overflow/underflow resistance (rate = 1e200 <-> 1e-200)
    //    + Exact sub-Markovian weight sum rejection (0.5 + (0.5 + 5e-13) > 1.0 rejected!)
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("A"), &mA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("B"), &mB), OGMR_STATUS_OK);
        // Exact binary64 powers of 2 at ~10^200 scale (2^664 * 2^-664 == 1.0 to infinite precision)
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, std::ldexp(1.0, 664), 0.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mA, std::ldexp(1.0, -664), 0.0), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        // Lossless B=+Inf cycle across 1e200 <-> 1e-200 MUST be rejected
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, nA = 0, nB = 0;
            OgmrNodeDesc dA{mA, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dB{mB, 0u, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{nA, nB, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e2{nB, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_VALIDATION_FAILED);
            ogmrPatternBuilderRelease(pb);
        }
        // Contractive B=+Inf cycle (w = 0.5) across 1e200 <-> 1e-200 MUST succeed
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, nA = 0, nB = 0;
            OgmrNodeDesc dA{mA, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dB{mB, 0u, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{nA, nB, OGMR_EXIT_KIND_NONE, 0.5, kInf};
            OgmrChannelDesc e2{nB, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrGraphRelease(g);
            ogmrPatternBuilderRelease(pb);
        }
        // Weight sum 0.5 + (0.5 + 5e-13) > 1.0 MUST be rejected (no 1e-12 free-energy loophole!)
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId n0 = 0, n1 = 0;
            OgmrNodeDesc dA{mA, 0u, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n1), OGMR_STATUS_OK);
            OgmrChannelDesc e1{n0, n1, OGMR_EXIT_KIND_NONE, 0.5, kInf};
            OgmrChannelDesc e2{n0, n1, OGMR_EXIT_KIND_NONE, 0.5 + 5e-13, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_VALIDATION_FAILED);
            ogmrPatternBuilderRelease(pb);
        }
        ogmrLexiconRelease(lex);
    }

    // 4. The two entry nodes reach a common four-way ladder of depth 30.
    // The polynomial WL ordering distinguishes their different leaf ranks.
    {
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("A"), &mA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("B"), &mB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 1.0, 0.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mA, 1.0, 0.0), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
        auto buildGraph = [&](bool swapInOrder) -> std::vector<OgmrMeasureId> {
            OgmrPatternBuilder pb = nullptr;
            EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            constexpr int kLayers = 30;
            OgmrNodeDesc dRouterA{mA, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dLeafShort{mA, 0u, 2.0, 0.0, 0u, nullptr}; // larger threshold (2.0 > 1.0), shorter child list
            OgmrNodeDesc dLeafLong{mA, 0u, 1.0, 0.0, 0u, nullptr};  // smaller threshold (1.0 < 2.0), longer child list
            OgmrNodeDesc dTerm{mA, 0u, 0.0, 0.0, 0u, nullptr};

            OgmrNodeId term = 0, leafShort = 0, leafLong = 0;
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dTerm, &term), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dLeafShort, &leafShort), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dLeafLong, &leafLong), OGMR_STATUS_OK);
            // leafShort has 1 edge to term (finite B=1); leafLong has 2 edges to term (finite B=1) -> leafLong strictly longer!
            OgmrChannelDesc ls0{leafShort, term, OGMR_EXIT_KIND_NONE, 0.25, 1.0};
            OgmrChannelDesc ll0{leafLong, term, OGMR_EXIT_KIND_NONE, 0.25, 1.0};
            OgmrChannelDesc ll1{leafLong, term, OGMR_EXIT_KIND_NONE, 0.25, 1.0};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &ls0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &ll0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &ll1), OGMR_STATUS_OK);

            // Shared 4-way branching ladder down to a sink hub -> size ~ 4^30 = 2^60 >> 2^53!
            OgmrNodeId prev = term;
            for (int i = 0; i < kLayers; ++i) {
                OgmrNodeId cur = 0;
                EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dRouterA, &cur), OGMR_STATUS_OK);
                for (int k = 0; k < 4; ++k) {
                    OgmrChannelDesc e{cur, prev, OGMR_EXIT_KIND_NONE, 0.25, 1.0};
                    EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
                }
                prev = cur;
            }
            // hubShort -> 1 edge to prev (huge 2^60) + 1 edge to leafShort
            // hubLong  -> 1 edge to prev (huge 2^60) + 1 edge to leafLong
            // Exact len(hubShort) < Exact len(hubLong), differing only in the low bits (~6 vs 2^60)!
            OgmrNodeId hubShort = 0, hubLong = 0;
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dRouterA, &hubShort), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dRouterA, &hubLong), OGMR_STATUS_OK);
            OgmrChannelDesc hs1{hubShort, prev, OGMR_EXIT_KIND_NONE, 0.5, 1.0};
            OgmrChannelDesc hs2{hubShort, leafShort, OGMR_EXIT_KIND_NONE, 0.5, 1.0};
            OgmrChannelDesc hl1{hubLong, prev, OGMR_EXIT_KIND_NONE, 0.5, 1.0};
            OgmrChannelDesc hl2{hubLong, leafLong, OGMR_EXIT_KIND_NONE, 0.5, 1.0};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &hs1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &hs2), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &hl1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &hl2), OGMR_STATUS_OK);

            // Two auto-IN entries with identical local encoding (both mA), feeding hubShort vs hubLong.
            // Distinguish observed order via downstream measure? Wait: give both same local encoding (mA)
            // and inspect `g->inEntries[0].targetNode` vs `inShort`!
            OgmrNodeId inShort = 0, inLong = 0;
            if (!swapInOrder) {
                EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dRouterA, &inShort), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dRouterA, &inLong), OGMR_STATUS_OK);
            } else {
                EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dRouterA, &inLong), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dRouterA, &inShort), OGMR_STATUS_OK);
            }
            OgmrChannelDesc eiS{inShort, hubShort, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
            OgmrChannelDesc eiL{inLong, hubLong, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &eiS), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &eiL), OGMR_STATUS_OK);

            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);
            std::vector<OgmrMeasureId> orderTag;
            // Record whether inEntries[0] is inShort (1) or inLong (2)
            for (const auto& entry : g->inEntries) {
                if (entry.targetNode == inShort - 1u) orderTag.push_back(1u);
                else if (entry.targetNode == inLong - 1u) orderTag.push_back(2u);
            }
            ogmrGraphRelease(g);
            return orderTag;
        };

        auto ordA = buildGraph(false);
        auto ordB = buildGraph(true);
        ASSERT_EQ(ordA.size(), 2u);
        ASSERT_EQ(ordB.size(), 2u);
        // WL rank compression orders the long hub first in both insertion orders.
        EXPECT_EQ(ordA[0], 2u);
        EXPECT_EQ(ordA[1], 1u);
        EXPECT_EQ(ordB[0], 2u);
        EXPECT_EQ(ordB[1], 1u);

        ogmrLexiconRelease(lex);
    }

    ogmrContextRelease(ctx);
}

TEST(RuntimeConformance, Round1B_ExactDebitMatchOverflowSubstepSubUlpDecayCoalesceAndMultiHop) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mA = 0, mB = 0, mC = 0;
    OgmrConceptId cAct = 0, cMatch = 0, cRest = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("A"), &mA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("B"), &mB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("C"), &mC), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 2.0, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mC, 0.25, 0.0), OGMR_STATUS_OK);
    OgmrConceptDesc cdA{sv("act"), 0u, 0u, nullptr};
    OgmrConceptDesc cdM{sv("match"), 0u, 0u, nullptr};
    OgmrConceptDesc cdR{sv("rest"), 0u, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdA, &cAct), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdM, &cMatch), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdR, &cRest), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 1. High-1B-3: Q = 2^54 with B_eff = 1 -> MUST strictly debit ExactScalar q on every tick!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{mA, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        const double kTwo54 = std::ldexp(1.0, 54);
        double consumed = 0.0;
        OgmrAdapter adp{};
        adp.userdata = &consumed;
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? kInf : 1.0;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return std::ldexp(1.0, 54);
            }
            *static_cast<double*>(ud) += info->budget;
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        for (int step = 1; step <= 5; ++step) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            // ExactScalar balance must equal 2^54 - step strictly!
            ogmr::detail::ExactScalar expected(kTwo54);
            expected.sub(static_cast<double>(step));
            ASSERT_EQ(run->outChannels.size(), 1u);
            EXPECT_EQ(run->outChannels[0].q.cmp(expected), 0);
        }
        EXPECT_DOUBLE_EQ(consumed, 5.0);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 2. Med-1B-3: MATCH normalization with 2 x DBL_MAX, 10 x 1.0 (zero spurious REST!), 9 x 1.0 (exact conservation)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nAct = 0, nM = 0, nR = 0;
        OgmrNodeDesc dIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dAct{mA, cAct, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dM{mA, cMatch, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{mA, cRest, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dAct, &nAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dM, &nM), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nAct, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eM{nAct, nM, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc eR{nAct, nR, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eM), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eR), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        auto runMatchCase = [&](const std::vector<double>& gains) {
            struct MW {
                OgmrConceptId cAct, cMatch, cRest;
                const std::vector<double>* gains;
                std::vector<double> matchBudgets;
                int restCallbacks = 0;
                int matchClampDiags = 0;
            } mw{cAct, cMatch, cRest, &gains, {}, 0, 0};

            OgmrAdapter adp{};
            adp.userdata = &mw;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* w = static_cast<MW*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    return 10.0;
                }
                if (info->conceptId == w->cAct) {
                    for (double gVal : *w->gains) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sctx, OgmrBytesView{nullptr, 0}, gVal), OGMR_STATUS_OK);
                    }
                    return 0.0;
                }
                if (info->conceptId == w->cMatch) {
                    w->matchBudgets.push_back(info->budget);
                    return info->budget;
                }
                if (info->conceptId == w->cRest) {
                    ++w->restCallbacks;
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
                if (d->code == OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED) {
                    ++static_cast<MW*>(ud)->matchClampDiags;
                }
            };

            OgmrRun run = nullptr;
            EXPECT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            ogmrRunRelease(run);
            return std::tuple{mw.matchBudgets, mw.restCallbacks, mw.matchClampDiags};
        };

        // 2 x DBL_MAX -> [5.0, 5.0], 0 REST callbacks, 1 MATCH_GAIN_CLAMPED
        const double kMaxD = std::numeric_limits<double>::max();
        auto [bMax, rMax, dMax] = runMatchCase({kMaxD, kMaxD});
        ASSERT_EQ(bMax.size(), 2u);
        EXPECT_NEAR(bMax[0], 5.0, 1e-12);
        EXPECT_NEAR(bMax[1], 5.0, 1e-12);
        EXPECT_EQ(rMax, 0);
        EXPECT_EQ(dMax, 1);

        // 10 x 1.0 -> exact sum == 10.0, ZERO spurious REST callbacks!
        auto [b10, r10, d10] = runMatchCase(std::vector<double>(10, 1.0));
        ASSERT_EQ(b10.size(), 10u);
        double sum10 = 0.0;
        for (double x : b10) sum10 += x;
        EXPECT_NEAR(sum10, 10.0, 1e-12);
        EXPECT_EQ(r10, 0);
        EXPECT_EQ(d10, 1);

        // 9 x 1.0 -> exact sum == 10.0 (no overshoot), ZERO spurious REST callbacks!
        auto [b9, r9, d9] = runMatchCase(std::vector<double>(9, 1.0));
        ASSERT_EQ(b9.size(), 9u);
        double sum9 = 0.0;
        for (double x : b9) sum9 += x;
        EXPECT_NEAR(sum9, 10.0, 1e-12);
        EXPECT_EQ(r9, 0);
        EXPECT_EQ(d9, 1);

        ogmrGraphRelease(g);
    }

    // 3. Med-1B-4: EXACT_SUBSTEP split-miss (A0=0, theta=4, gamma=0, amt=5, dt=0.1) & dt=1e308 overflow
    {
        auto testExactZeroLeak = [&](double theta, double amt, double dt, double expectedRemDt) {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
            OgmrNodeDesc dIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dLif{mA, 0u, theta, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{mA, cAct, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            struct SW { double amt; std::vector<double> seenOutDts; } sw{amt, {}};
            OgmrAdapter adp{};
            adp.userdata = &sw;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                auto* s = static_cast<SW*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return s->amt; // continuous (no close)
                s->seenOutDts.push_back(info->dTau);
                return info->budget;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};

            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            ASSERT_FALSE(sw.seenOutDts.empty());
            EXPECT_NEAR(sw.seenOutDts[0], expectedRemDt, expectedRemDt * 1e-12 + 1e-15);
            if (amt < 2.0 * theta) {
                EXPECT_EQ(sw.seenOutDts.size(), 1u);
            } else {
                EXPECT_EQ(sw.seenOutDts.size(), 2u);
                EXPECT_DOUBLE_EQ(sw.seenOutDts[1], 0.0);
            }
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
        };

        testExactZeroLeak(4.0, 5.0, 0.1, 0.02);
        testExactZeroLeak(2.0, 4.0, 1e308, 5e307);

        // Positive-leak bisection at dt = 1e308 (std::midpoint avoids lo + hi overflow!)
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
            OgmrNodeDesc dIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dLif{mA, 0u, 2.0, 1e-309, 0u, nullptr};
            OgmrNodeDesc dOut{mA, cAct, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            double firstDt = -1.0;
            OgmrAdapter adp{};
            adp.userdata = &firstDt;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return 3.0;
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    auto* p = static_cast<double*>(ud);
                    if (*p < 0.0) *p = info->dTau;
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};

            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1e308), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_TRUE(std::isfinite(firstDt));
            EXPECT_GT(firstDt, 0.0);
            EXPECT_LT(firstDt, 1e308);
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
        }
    }

    // 4. Med-1B-5: Subthreshold leaky LIF at gamma = 2^-55 MUST strictly decay (never stuck at 1.0!)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
        const double kTinyGamma = std::ldexp(1.0, -55);
        OgmrNodeDesc dIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{mA, 0u, 2.0, kTinyGamma, 0u, nullptr};
        OgmrNodeDesc dOut{mA, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        double leaked = 0.0;
        OgmrAdapter adp{};
        adp.userdata = &leaked;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 1.0;
            }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) += info->budget;
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK); // inject 1.0 and close IN
        for (int i = 0; i < 4; ++i) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_GT(leaked, 0.0);
        EXPECT_LT(run->nodeAcc[1].toDouble(), 1.0); // crossed below 1.0 even in binary64!
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 5. Med-1B-6 (T4-R14-L1). Check both graph-time weight merging and
    // runtime coalescing of three independent arrivals at the same LIF.
    for (bool separate : {false, true}) {
        SCOPED_TRACE(separate);
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
        const double theta = 1.0 + std::ldexp(1.0, -52);
        OgmrNodeDesc dR{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{mA, 0u, theta, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{mA, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        for (double weight : {0.5, 0x1p-54, 0x1p-54}) {
            OgmrNodeId target = nLif;
            if (separate) {
                ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &target), OGMR_STATUS_OK);
                OgmrChannelDesc forward{target, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &forward), OGMR_STATUS_OK);
            }
            OgmrChannelDesc edge{nIn, target, OGMR_EXIT_KIND_NONE, weight, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &edge), OGMR_STATUS_OK);
        }
        OgmrChannelDesc eOut{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eOut), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        EXPECT_EQ(g->edges.size(), separate ? 7u : 2u);
        if (!separate) {
            const auto& edges = g->outEdgeIndices[nIn - 1];
            ASSERT_EQ(edges.size(), 1u);
            EXPECT_EQ(g->edges[edges.front()].weight.cmp(theta * 0.5), 0);
        }

        struct Observation {
            std::vector<double> pulses;
            std::vector<std::vector<double>> batches;
        } observed;
        OgmrAdapter adp{};
        adp.userdata = &observed;
        adp.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries,
                           OgmrLocusSink) -> OgmrBool {
            auto& batch = static_cast<Observation*>(ud)->batches.emplace_back();
            for (uint32_t i = 0; i < count; ++i) batch.push_back(entries[i].weight);
            return OGMR_FALSE;
        };
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 2.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                static_cast<Observation*>(ud)->pulses.push_back(info->budget);
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        EXPECT_TRUE(run->isLedgerBalanced(0.0));
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(observed.pulses, std::vector<double>{theta});
        EXPECT_EQ(run->ledger[0].absorbed.cmp(theta), 0);
        if (separate) {
            EXPECT_EQ(observed.batches, (std::vector<std::vector<double>>{{1.0, 0x1p-53, 0x1p-53}}));
        } else {
            EXPECT_TRUE(observed.batches.empty());
        }
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 6. Med-1B-7: Multi-hop conversion DBL_MAX * 2.0 * 0.25 -> finite DBL_MAX / 2 (NEVER +Inf!)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nOut = 0;
        OgmrNodeDesc dIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{mC, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        double seenBudget = -1.0;
        OgmrAdapter adp{};
        adp.userdata = &seenBudget;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return std::numeric_limits<double>::max();
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) = info->budget;
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_TRUE(std::isfinite(seenBudget));
        EXPECT_NEAR(seenBudget, std::numeric_limits<double>::max() * 0.5,
                    std::numeric_limits<double>::max() * 1e-12);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);

        // 7. Low-1B-2: isLedgerBalanced MUST return false on NaN and +-Infinity!
        run->ledger[0].inflow.set(std::numeric_limits<double>::quiet_NaN());
        EXPECT_FALSE(run->isLedgerBalanced());
        run->ledger[0].inflow.set(std::numeric_limits<double>::infinity());
        EXPECT_FALSE(run->isLedgerBalanced());

        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* ROUND 2 CLOSURE REGRESSIONS (Exact Kulisch, Strict Validation, Runtime)   */
/* ========================================================================= */


TEST(RuntimeConformance, Round2_ExactArithmeticStrictValidationTopoBAndRuntimeEdgeCases) {
    using namespace ogmr::detail;

    // 1. Kulisch ExactScalar: DBL_MAX near-boundary, DBL_MAX+DBL_MAX-DBL_MAX, exact RNE tie-break, self-alias
    {
        const double dmax = std::numeric_limits<double>::max();
        ExactScalar nearMax(dmax);
        nearMax.add(-3.0 * std::ldexp(1.0, 970));
        EXPECT_TRUE(nearMax.isFinite());
        EXPECT_EQ(nearMax.sign(), 1);
        EXPECT_TRUE(std::isfinite(nearMax.toDouble()));
        EXPECT_GT(nearMax.toDouble(), 0.0);

        ExactScalar recov(dmax);
        recov.add(dmax);
        EXPECT_TRUE(recov.isFinite());
        recov.sub(dmax);
        EXPECT_TRUE(recov.isFinite());
        EXPECT_EQ(recov.toDouble(), dmax);

        // Exact RNE tie-break: 1 + 2^-53 + 2^-1074 -> 1 + 2^-52 (NOT 1.0)
        ExactScalar tie(1.0);
        tie.add(std::ldexp(1.0, -53));
        tie.add(std::numeric_limits<double>::denorm_min());
        EXPECT_EQ(tie.toDouble(), 1.0 + std::ldexp(1.0, -52));

        // Self-add / self-sub with no aliasing bug
        ExactScalar sa(1.0);
        sa.add(std::ldexp(1.0, -53));
        sa.add(sa);
        EXPECT_EQ(sa.toDouble(), 2.0 + std::ldexp(1.0, -52));
        sa.sub(sa);
        EXPECT_TRUE(sa.isZero());
        EXPECT_EQ(sa.toDouble(), 0.0);
    }

    // 2. ExactPosRat::toDouble() single-rounding & BigUint::cmpShifted huge-shift non-wrap
    {
        AllocState a;
        // (2^54 + 3) / (2^54 + 1) < 1 + 2^-53 -> MUST round to 1.0 (not 1 + 2^-52!)
        ExactPosRat r1(BigUint::fromU64(a, (1ull << 54) + 3ull),
                       BigUint::fromU64(a, (1ull << 54) + 1ull), 0);
        EXPECT_EQ(r1.toDouble(), 1.0);

        // (2^54 + 5) / (2^54 + 1) > 1 + 2^-53 -> MUST round to 1 + 2^-52
        ExactPosRat r2(BigUint::fromU64(a, (1ull << 54) + 5ull),
                       BigUint::fromU64(a, (1ull << 54) + 1ull), 0);
        EXPECT_EQ(r2.toDouble(), 1.0 + std::ldexp(1.0, -52));

        // BigUint::cmpShifted with UINT64_MAX shift MUST NOT wrap
        BigUint one = BigUint::fromU64(a, 1ull);
        EXPECT_EQ(BigUint::cmpShifted(one, std::numeric_limits<uint64_t>::max(), one, 0ull), 1);
        EXPECT_EQ(BigUint::cmpShifted(one, 0ull, one, std::numeric_limits<uint64_t>::max()), -1);
    }

    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    // 3. Strict exact validateNoArbitrage: reject rate=1,loss=2^-54; 10.0*0.1; 2*5*0.1!
    {
        auto testArb = [&](int mode) {
            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId mA = 0, mB = 0, mC = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("A"), &mA), OGMR_STATUS_OK);
            if (mode == 0) {
                ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mA, 1.0, std::ldexp(1.0, -54)), OGMR_STATUS_OK);
            } else if (mode == 1) {
                ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("B"), &mB), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 10.0, 0.0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mA, 0.1, 0.0), OGMR_STATUS_OK);
            } else {
                ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("B"), &mB), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("C"), &mC), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 2.0, 0.0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mC, 5.0, 0.0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mC, mA, 0.1, 0.0), OGMR_STATUS_OK);
            }
            OgmrLexicon lex = nullptr;
            EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(lex, nullptr);
            ogmrLexiconBuilderRelease(lb);
        };
        testArb(0);
        testArb(1);
        testArb(2);
    }

    // Build a shared lexicon with measure M, concept C, and extreme-rate measure M2
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0, mHi = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m_hi"), &mHi), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m, mHi, std::ldexp(1.0, 1023), 0.0), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("c"), m, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 4. Strict outSum (reject 1 + 2^-53 & Rule 4 self-cycle) AND accept Rule 4 strictly contractive 1 - 2^-54!
    {
        // Reject outSum = 1 + 2^-53
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        OgmrChannelDesc e1{n0, n2, OGMR_EXIT_KIND_NONE, std::ldexp(1.0, -53), 1.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(g, nullptr);
        ogmrPatternBuilderRelease(pb);
    }
    {
        // Accept Rule 4 strictly contractive SCC with exact row sum 0.5 + (0.5 - 2^-54) = 1 - 2^-54
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nA = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nA), OGMR_STATUS_OK);
        OgmrChannelDesc eIn{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eS1{nA, nA, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        OgmrChannelDesc eS2{nA, nA, OGMR_EXIT_KIND_NONE, 0.5 - std::ldexp(1.0, -54), kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eS1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eS2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrGraphRelease(g);
        ogmrPatternBuilderRelease(pb);
    }

    // 5. topoB: edge-order invariance ([1, 2^-53, 2^-53] vs [2^-53, 2^-53, 1]) & finite DBL_MAX/0.5 stays finite!
    {
        auto buildTopoB = [&](bool largeFirst) -> double {
            OgmrPatternBuilder pb = nullptr;
            EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId eA = 0, eB = 0, eC = 0, nOut = 0;
            OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dO{0u, c, 0.0, 0.0, 0u, nullptr};
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &eA), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &eB), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &eC), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &nOut), OGMR_STATUS_OK);
            const double bws[3] = {
                largeFirst ? 1.0 : std::ldexp(1.0, -53),
                std::ldexp(1.0, -53),
                largeFirst ? std::ldexp(1.0, -53) : 1.0
            };
            OgmrChannelDesc c0{eA, nOut, OGMR_EXIT_KIND_NONE, 1.0, bws[0]};
            OgmrChannelDesc c1{eB, nOut, OGMR_EXIT_KIND_NONE, 1.0, bws[1]};
            OgmrChannelDesc c2{eC, nOut, OGMR_EXIT_KIND_NONE, 1.0, bws[2]};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &c0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &c1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &c2), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            const double outB = g->nodes[3].topoB;
            ogmrGraphRelease(g);
            ogmrPatternBuilderRelease(pb);
            return outB;
        };
        const double b1 = buildTopoB(true);
        const double b2 = buildTopoB(false);
        EXPECT_EQ(b1, 1.0 + std::ldexp(1.0, -52));
        EXPECT_EQ(b1, b2);

        // Single entry edge with B = DBL_MAX, w = 0.5 -> finite 2*DBL_MAX clamps to DBL_MAX (NOT +Inf!)
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dO{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 0.5, std::numeric_limits<double>::max()};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        EXPECT_TRUE(std::isfinite(g->inEntries[0].topoB));
        EXPECT_EQ(g->inEntries[0].topoB, std::numeric_limits<double>::max());
        ogmrGraphRelease(g);
        ogmrPatternBuilderRelease(pb);
    }

    // 6. Runtime DBL_MAX + DBL_MAX into LIF(theta = DBL_MAX) fires cleanly without +Inf or ACTIVATION_LIMIT_HIT!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dL{m, 0u, std::numeric_limits<double>::max(), 0.0, 0u, nullptr};
        OgmrNodeDesc dO{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nIn1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nIn2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dL, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct OvState { uint32_t outCalls = 0; uint32_t diagHits = 0; } st;
        OgmrAdapter adp{};
        adp.userdata = &st;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* s = static_cast<OvState*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return std::numeric_limits<double>::max();
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                ++s->outCalls;
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
            if (d->code == OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT) {
                ++static_cast<OvState*>(ud)->diagHits;
            }
        };
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(st.diagHits, 0u);
        EXPECT_EQ(st.outCalls, 2u);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 7. Runtime huge-time LIF (theta=0.25, gamma=2, dt=1e308, amt=1e308):
    //    (a) EXACT_SUBSTEP crosses at tau0 = ln(2)/2, opens OUT with q >= 0.25 & hits maxAct cleanly
    //    (b) FIXED delivers one 0.25 pulse and retains one grid unit less than 0.25.
    {
        OgmrContextDesc smallActDesc{nullptr, 16u, 0.0};
        OgmrContext ctxSmall = nullptr;
        ASSERT_EQ(ogmrContextCreate(&smallActDesc, &ctxSmall), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb2 = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctxSmall, &lb2), OGMR_STATUS_OK);
        OgmrMeasureId ms = 0;
        OgmrConceptId cs = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb2, sv("m"), &ms), OGMR_STATUS_OK);
        OgmrConceptDesc cds{sv("c"), ms, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb2, &cds, &cs), OGMR_STATUS_OK);
        OgmrLexicon lex2 = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb2, &lex2), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb2);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex2, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, nL = 0, nO = 0;
        OgmrNodeDesc d0{ms, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dL{ms, 0u, 0.25, 2.0, 0u, nullptr};
        OgmrNodeDesc dO{0u, cs, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dL, &nL), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &nO), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, nL, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nL, nO, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        // 7a. EXACT_SUBSTEP at dt = 1e308, amt = 1e308
        {
            struct HugeState { uint32_t opens = 0; uint32_t diagLimit = 0; } hs;
            OgmrAdapter adp{};
            adp.userdata = &hs;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    ++static_cast<HugeState*>(ud)->opens;
                }
                return kInf;
            };
            adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return 1e308;
                return (info->conceptId != OGMR_CONCEPT_ID_NONE) ? info->budget : 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
                if (d->code == OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT) {
                    ++static_cast<HugeState*>(ud)->diagLimit;
                }
            };
            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1e308), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_GE(hs.opens, 1u);
            EXPECT_GE(hs.diagLimit, 1u);
            ASSERT_GE(run->outChannels.size(), 1u);
            EXPECT_GE(run->outChannels[0].q.cmp(0.25), 0);
            ogmrRunRelease(run);
        }

        // 7b. The gain 0.5 * (1 - exp(-2e308)) lies strictly between 0.25 and 0.5.
        // One pulse fires and the remaining subthreshold charge rounds to 0.25.
        ASSERT_NO_FATAL_FAILURE(checkHugeFixedPulse());
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex2);
        ogmrContextRelease(ctxSmall);
    }

    // 8. Zero-gain match & zero-weight edge NEVER steal odd residue (2^54 - 1), AND budget clamp matches diag.clamped!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nOut = 0, nZeroDst = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dO{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &nOut), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nZeroDst), OGMR_STATUS_OK);
        OgmrChannelDesc eIn1{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eIn0{nIn, nZeroDst, OGMR_EXIT_KIND_NONE, 0.0, kInf}; // trailing zero-weight edge!
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eIn1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eIn0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        // 8a. Zero-gain trailing match with odd pool (2^54 - 1) receives ZERO spill
        struct ZmState {
            int inTick = 0;
            int outTick = 0;
            std::vector<std::string> terminalEvents;
            int diagnostics = 0;
            void terminal(char event, OgmrBytesView locus) {
                const auto name = strFromView(locus);
                EXPECT_NE(name, "Z");
                terminalEvents.push_back(event + name);
            }
            double lastClamped = -1.0;
            double sinkSum = 0.0;
            bool testBudgetClamp = false;
        };
        auto runCase = [&](bool testBudget) {
            ZmState st;
            st.testBudgetClamp = testBudget;
            OgmrAdapter adp{};
            adp.userdata = &st;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && !info->conceptId)
                    static_cast<ZmState*>(ud)->terminal('O', info->locus);
                return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? kInf : 1.0;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* s = static_cast<ZmState*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    ++s->inTick;
                    if (s->inTick == 1) return std::ldexp(1.0, 54);
                    EXPECT_EQ(ogmrStepContextClose(sctx), OGMR_STATUS_OK);
                    return 0.0;
                }
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    s->terminal('S', info->locus);
                    if (!s->testBudgetClamp) {
                        EXPECT_EQ(info->budget, s->outTick == 1 ? 1.0 : 0x1p54);
                        if (s->outTick == 2) EXPECT_EQ(info->dTau, 0.0);
                    }
                    s->sinkSum += info->budget;
                    return 0.0;
                }
                ++s->outTick;
                if (s->outTick == 1) return 0.0; // leaves q = 2^54 - 1
                if (s->testBudgetClamp) {
                    return std::ldexp(1.0, 54); // > budgetD = 2^54 - 2 -> clamps BOTH consumed & diag to 2^54 - 2!
                }
                EXPECT_EQ(ogmrStepContextAddMatch(sctx, bvStr("P"), 1.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sctx, bvStr("Z"), 0.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextClose(sctx), OGMR_STATUS_OK);
                return 0.0;
            };
            adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && !info->conceptId) {
                    static_cast<ZmState*>(ud)->terminal('C', info->locus);
                    EXPECT_EQ(info->reason, OGMR_CLOSE_REASON_DEPLETED);
                }
            };
            adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
                ++static_cast<ZmState*>(ud)->diagnostics;
                if (d->code == OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED) {
                    static_cast<ZmState*>(ud)->lastClamped = d->clamped;
                }
            };
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            EXPECT_TRUE(run->isLedgerBalanced(0.0));
            const auto firstSpill = run->ledger[0].unhandled;
            EXPECT_EQ(firstSpill.cmp(1.0), 0);
            ASSERT_EQ(ogmrRunStep(run, testBudget ? std::ldexp(1.0, 54) : 1.0), OGMR_STATUS_OK);
            EXPECT_TRUE(run->isLedgerBalanced(0.0));
            if (!testBudget) {
                EXPECT_EQ(st.diagnostics, 0);
                EXPECT_EQ(st.outTick, 2);
                // The first spill stays open until the discrete MATCH settles.
                EXPECT_EQ(st.terminalEvents, (std::vector<std::string>{"O", "S", "OP", "SP", "CP", "C"}));
                // The ABI rounds the odd pool up to 2^54. Subtract the first
                // spill in exact arithmetic to verify all 2^54 - 1 units at P.
                auto settled = run->ledger[0].unhandled;
                settled.sub(firstSpill);
                ogmr::detail::ExactScalar odd(0x1p54);
                odd.sub(1.0);
                EXPECT_EQ(settled.cmp(odd), 0);
                EXPECT_TRUE(run->ledger[0].absorbed.isZero());
                EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            } else {
                const double expectedClamp = std::ldexp(1.0, 54) - 2.0;
                EXPECT_EQ(st.lastClamped, expectedClamp);
                // Ledger absorbed MUST equal diagnostic.clamped (2^54 - 2) to 0 bits!
                EXPECT_EQ(run->ledger[0].absorbed.cmp(expectedClamp), 0);
                EXPECT_EQ(st.sinkSum, 2.0); // 1.0 from tick 1 + 1.0 unrepresentable remainder from tick 2
            }
            ogmrRunRelease(run);
        };
        runCase(false);
        runCase(true);
        ogmrGraphRelease(g);
    }

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

struct ThrowAdlSwap {
    int v = 0;
    explicit ThrowAdlSwap(int x) noexcept : v(x) {}
    ThrowAdlSwap(const ThrowAdlSwap&) noexcept = default;
    ThrowAdlSwap(ThrowAdlSwap&&) noexcept = default;
    ThrowAdlSwap& operator=(const ThrowAdlSwap&) noexcept = default;
    ThrowAdlSwap& operator=(ThrowAdlSwap&&) noexcept = default;
    [[maybe_unused]] friend void swap(ThrowAdlSwap&, ThrowAdlSwap&) {
        throw std::runtime_error("ADL swap should not be called");
    }
};

TEST(RuntimeConformance, Round3_SubnormalScaledPosOverflowDirectSharesLifAndExtremeConversion) {
    using namespace ogmr::detail;
    const double kMaxD = std::numeric_limits<double>::max();
    const double kDenorm = std::numeric_limits<double>::denorm_min();

    // 1. ExactScalar::fromScaledPos full dynamic range [2^-1088, 2^1086], overflow guard, and direct cmp()
    {
        const ExactScalar fromDenorm = ExactScalar::fromScaledPos(ScaledPos::fromDouble(kDenorm));
        EXPECT_TRUE(fromDenorm.isFinite());
        EXPECT_EQ(fromDenorm.cmp(kDenorm), 0);
        EXPECT_EQ(fromDenorm.toDouble(), kDenorm);

        const ExactScalar fromTiny = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, -1087}); // exact 2^-1088
        EXPECT_TRUE(fromTiny.isFinite());
        EXPECT_EQ(fromTiny.cmp(ExactScalar::smallestPositive()), 0);

        const ExactScalar from2_1083 = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, 1084}); // exact 2^1083
        EXPECT_TRUE(from2_1083.isFinite());
        EXPECT_TRUE(from2_1083.isPositive());
        EXPECT_EQ(ScaledPos::cmp(from2_1083.toScaledPos(), ScaledPos{false, 0.5, 1084}), 0);

        const ExactScalar posTop = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, ExactScalar::kMaxExp2}); // exact +2^(kMaxExp2-1)
        EXPECT_TRUE(posTop.isFinite());
        ExactScalar negTop;
        negTop.sub(posTop); // exact -2^(kMaxExp2-1)
        EXPECT_TRUE(negTop.isFinite());
        EXPECT_TRUE(negTop.isNegative());
        // Direct sign/word comparison NEVER wraps (+2^(kMaxExp2-1)) - (-2^(kMaxExp2-1))!
        EXPECT_EQ(posTop.cmp(negTop), 1);
        EXPECT_EQ(negTop.cmp(posTop), -1);

        // Signed overflow guard transitions cleanly to +/-Inf instead of silent two's-complement wrap
        ExactScalar ovf = posTop;
        ovf.add(posTop); // 2^kMaxExp2 > max signed finite bit
        EXPECT_FALSE(ovf.isFinite());
        EXPECT_GT(ovf.toDouble(), 0.0);

        ExactScalar ovfNeg = negTop;
        ovfNeg.sub(posTop); // exact two's-complement minimum -2^kMaxExp2 (still negative!)
        EXPECT_TRUE(ovfNeg.isNegative());
        ovfNeg.sub(1.0); // crosses below -2^kMaxExp2 -> transitions cleanly to -Inf instead of wrapping positive!
        EXPECT_FALSE(ovfNeg.isFinite());
        EXPECT_LT(ovfNeg.toDouble(), 0.0);

        const ExactScalar overTop = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, ExactScalar::kMaxExp2 + 1}); // 2^kMaxExp2 -> +Inf
        EXPECT_FALSE(overTop.isFinite());

        // Extreme ScaledPos exponents (INT64_MAX/MIN) never signed-overflow before range check
        const ExactScalar maxExpS = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, std::numeric_limits<int64_t>::max()});
        EXPECT_FALSE(maxExpS.isFinite());
        EXPECT_GT(maxExpS.toDouble(), 0.0);
        const ExactScalar minExpS = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, std::numeric_limits<int64_t>::min()});
        EXPECT_TRUE(minExpS.isFinite());
        EXPECT_TRUE(minExpS.isZero());

        // Adding/subtracting large finite ExactScalar (+/-2^(kMaxExp2-1)) to +Inf preserves +Inf (NEVER NaN!)
        ExactScalar infPlusFin = overTop;
        infPlusFin.add(negTop);
        EXPECT_FALSE(infPlusFin.isFinite());
        EXPECT_TRUE(std::isinf(infPlusFin.toDouble()) && infPlusFin.toDouble() > 0.0);
        ExactScalar infMinusFin = overTop;
        infMinusFin.sub(posTop);
        EXPECT_FALSE(infMinusFin.isFinite());
        EXPECT_TRUE(std::isinf(infMinusFin.toDouble()) && infMinusFin.toDouble() > 0.0);

        // ScaledPos::expNeg(1600.0) inclusive endpoint stays accurately non-zero (~0.80548776 * 2^-2308)
        const ScaledPos e1600 = ScaledPos::expNeg(1600.0);
        EXPECT_FALSE(e1600.isZero());
        EXPECT_EQ(e1600.exp2, -2308);
        EXPECT_NEAR(e1600.mant, 0.8054877635160037, 1e-12);

        // ExactPosRat::toDouble() handles extreme exp2 == INT64_MAX/MIN without signed overflow UB
        ExactPosRat hugeRat = ExactPosRat::one(AllocState{});
        hugeRat.exp2 = std::numeric_limits<int64_t>::max();
        EXPECT_TRUE(std::isinf(hugeRat.toDouble()) && hugeRat.toDouble() > 0.0);
        ExactPosRat tinyRat = ExactPosRat::one(AllocState{});
        tinyRat.exp2 = std::numeric_limits<int64_t>::min();
        EXPECT_EQ(tinyRat.toDouble(), 0.0);

        // CoreVec::insert exception safety on throwing element type (0 leaked live objects)
        static int gLive = 0;
        static int gFailCountdown = -1;
        struct ThrowElem {
            int val = 0;
            explicit ThrowElem(int v) : val(v) { ++gLive; }
            ThrowElem(const ThrowElem& o) : val(o.val) {
                if (gFailCountdown == 0) throw std::runtime_error("copy boom");
                if (gFailCountdown > 0) --gFailCountdown;
                ++gLive;
            }
            ThrowElem(ThrowElem&& o) : val(o.val) {
                if (gFailCountdown == 0) throw std::runtime_error("move boom");
                if (gFailCountdown > 0) --gFailCountdown;
                ++gLive;
            }
            ThrowElem& operator=(const ThrowElem& o) {
                if (gFailCountdown == 0) throw std::runtime_error("assign boom");
                if (gFailCountdown > 0) --gFailCountdown;
                val = o.val;
                return *this;
            }
            ~ThrowElem() { --gLive; }
        };
        for (int failAt = 0; failAt < 8; ++failAt) {
            gLive = 0;
            gFailCountdown = -1;
            {
                CoreVec<ThrowElem> v;
                v.reserve(8);
                v.emplace_back(1);
                v.emplace_back(2);
                v.emplace_back(3);
                ThrowElem extra[2] = {ThrowElem(10), ThrowElem(20)};
                gFailCountdown = failAt;
                try {
                    v.insert(v.begin() + 1, extra, extra + 2);
                } catch (const std::runtime_error&) {
                }
                gFailCountdown = -1;
                try {
                    v.insert(v.begin() + 1, ThrowElem(99));
                } catch (const std::runtime_error&) {
                }
            }
            EXPECT_EQ(gLive, 0) << "Leaked ThrowElem at failAt=" << failAt;
        }

        // CoreVec::insert with throwing iterator, nothrow-movable + throwing-copy lvalue (zero extra alloc!),
        // and move-only element with potentially throwing move (compiles cleanly & zero leaks)
        {
            static int gMoLive = 0;
            struct ThrowMoveOnly {
                int v = 0;
                explicit ThrowMoveOnly(int x) : v(x) { ++gMoLive; }
                ThrowMoveOnly(const ThrowMoveOnly&) = delete;
                ThrowMoveOnly& operator=(const ThrowMoveOnly&) = delete;
                ThrowMoveOnly(ThrowMoveOnly&& o) : v(o.v) { ++gMoLive; }
                ThrowMoveOnly& operator=(ThrowMoveOnly&& o) { v = o.v; return *this; }
                ~ThrowMoveOnly() { --gMoLive; }
            };
            gMoLive = 0;
            {
                CoreVec<ThrowMoveOnly> dst;
                dst.emplace_back(1);
                dst.emplace_back(4);
                CoreVec<ThrowMoveOnly> src;
                src.emplace_back(2);
                src.emplace_back(3);
                dst.insert(dst.begin() + 1, std::make_move_iterator(src.begin()),
                           std::make_move_iterator(src.end()));
                ASSERT_EQ(dst.size(), 4u);
                EXPECT_EQ(dst[0].v, 1);
                EXPECT_EQ(dst[1].v, 2);
                EXPECT_EQ(dst[2].v, 3);
                EXPECT_EQ(dst[3].v, 4);
            }
            EXPECT_EQ(gMoLive, 0);

            struct ThrowIter {
                int idx = 0;
                int failAt = -1;
                int operator*() const {
                    if (idx == failAt) throw std::runtime_error("iter boom");
                    return idx + 10;
                }
                ThrowIter& operator++() { ++idx; return *this; }
                bool operator!=(const ThrowIter& o) const { return idx != o.idx; }
                ptrdiff_t operator-(const ThrowIter& o) const { return idx - o.idx; }
            };
            CoreVec<int> iv;
            iv.reserve(8);
            iv.push_back(1);
            iv.push_back(2);
            try {
                iv.insert(iv.begin() + 1, ThrowIter{0, 1}, ThrowIter{3, 1});
            } catch (const std::runtime_error&) {
            }
            ASSERT_EQ(iv.size(), 2u);
            EXPECT_EQ(iv[0], 1);
            EXPECT_EQ(iv[1], 2);

            // Growth-throw preserves original buffer address & capacity (strong exception guarantee!)
            const int* origPtr = iv.data();
            const size_t origCap = iv.capacity();
            try {
                iv.insert(iv.begin() + 1, ThrowIter{0, 1}, ThrowIter{16, 1});
            } catch (const std::runtime_error&) {
            }
            EXPECT_EQ(iv.data(), origPtr);
            EXPECT_EQ(iv.capacity(), origCap);
            EXPECT_EQ(iv.size(), 2u);

            // Nothrow-movable type with throwing ADL swap never invokes ADL swap during in-place insert!
            CoreVec<ThrowAdlSwap> sv;
            sv.reserve(8);
            sv.emplace_back(1);
            sv.emplace_back(4);
            ThrowAdlSwap addVals[2] = {ThrowAdlSwap(2), ThrowAdlSwap(3)};
            EXPECT_NO_THROW(sv.insert(sv.begin() + 1, addVals, addVals + 2));
            ASSERT_EQ(sv.size(), 4u);
            EXPECT_EQ(sv[0].v, 1);
            EXPECT_EQ(sv[1].v, 2);
            EXPECT_EQ(sv[2].v, 3);
            EXPECT_EQ(sv[3].v, 4);
        }

        // AlignedLocusBuf reallocate lifetime + unique growth + shared COW integrity
        {
            struct LocalAlloc {
                size_t reallocs = 0;
                size_t live = 0;
                static void* OGMR_CALL doAlloc(void* ud, size_t sz, size_t al) {
                    if (al < alignof(void*)) al = alignof(void*);
                    void* p = ::operator new(sz, std::align_val_t{al}, std::nothrow);
                    if (p) ++static_cast<LocalAlloc*>(ud)->live;
                    return p;
                }
                static void* OGMR_CALL doRealloc(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t al) {
                    if (al < alignof(void*)) al = alignof(void*);
                    void* n = ::operator new(newSz, std::align_val_t{al}, std::nothrow);
                    if (!n) return nullptr;
                    std::memcpy(n, ptr, oldSz < newSz ? oldSz : newSz);
                    ::operator delete(ptr, std::align_val_t{al});
                    ++static_cast<LocalAlloc*>(ud)->reallocs;
                    return n;
                }
                static void OGMR_CALL doDealloc(void* ud, void* ptr, size_t, size_t al) {
                    if (al < alignof(void*)) al = alignof(void*);
                    ::operator delete(ptr, std::align_val_t{al});
                    --static_cast<LocalAlloc*>(ud)->live;
                }
            } la;
            OgmrAllocator ca{&la, LocalAlloc::doAlloc, LocalAlloc::doRealloc, LocalAlloc::doDealloc};
            AllocState as{&ca};
            {
                AlignedLocusBuf buf(as);
                std::vector<uint8_t> d1(48, 0xAAu);
                std::vector<uint8_t> d2(128, 0xBBu);
                buf.assign(d1.data(), d1.size());
                EXPECT_EQ(buf.size(), 48u);
                buf.assign(d2.data(), d2.size()); // unique owner -> reallocate + placement-new SharedBlock
                EXPECT_EQ(la.reallocs, 1u);
                EXPECT_EQ(buf.size(), 128u);
                EXPECT_EQ(buf.data()[0], 0xBBu);
                EXPECT_EQ(buf.data()[127], 0xBBu);
                AlignedLocusBuf sharedCopy = buf; // refCount -> 2 (noexcept COW)
                EXPECT_EQ(sharedCopy.data(), buf.data());
                std::vector<uint8_t> d3(256, 0xCCu);
                buf.assign(d3.data(), d3.size()); // shared owner -> fresh block, sharedCopy intact!
                EXPECT_EQ(sharedCopy.size(), 128u);
                EXPECT_EQ(sharedCopy.data()[0], 0xBBu);
                EXPECT_EQ(buf.size(), 256u);
                EXPECT_EQ(buf.data()[0], 0xCCu);
            }
            EXPECT_EQ(la.live, 0u);
        }
    }

    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mA = 0, mB = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("A"), &mA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("B"), &mB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, std::ldexp(1.0, 60), 0.0), OGMR_STATUS_OK);
    OgmrConceptId cAct = 0, cSink = 0, cSinkB = 0;
    OgmrConceptDesc cdAct{sv("Act"), mA, 0, nullptr};
    OgmrConceptDesc cdSink{sv("Sink"), mA, 0, nullptr};
    OgmrConceptDesc cdSinkB{sv("SinkB"), mB, 0, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdAct, &cAct), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdSink, &cSink), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdSinkB, &cSinkB), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 2. Finite pipe with B = denorm_min (dt = 1.0) drains cleanly instead of stalling at 0!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{mA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dOut{mA, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc ePipe{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kDenorm};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ePipe), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct PipeSt { double delivered = 0.0; int inStep = 0; } ps;
        OgmrAdapter adp{};
        adp.userdata = &ps;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
            return std::numeric_limits<double>::infinity();
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* s = static_cast<PipeSt*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++s->inStep;
                if (s->inStep == 1) {
                    ogmrStepContextClose(sctx);
                    return 3.0 * std::numeric_limits<double>::denorm_min();
                }
                return 0.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                s->delivered += info->budget;
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        EXPECT_EQ(ps.delivered, kDenorm);
        assertLedgerBalanced(run);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        EXPECT_EQ(ps.delivered, 2.0 * kDenorm);
        assertLedgerBalanced(run);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        EXPECT_EQ(ps.delivered, 3.0 * kDenorm);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        assertLedgerBalanced(run);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 3. MATCH normalization [DBL_MAX, 1e-20] & [1e-20, DBL_MAX] with pool = DBL_MAX preserves 1e-20 share in BOTH orders!
    //    AND sub-Markovian MATCH [1 - 2^-53, 2^-54] preserves exact 2^-54 REST!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{mA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dAct{mA, cAct, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dMatch{mA, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dRest{mA, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn = 0, nAct = 0, nMatch = 0, nRest = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dAct, &nAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dMatch, &nMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dRest, &nRest), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nAct, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eM{nAct, nMatch, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc eR{nAct, nRest, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eM), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eR), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        auto runMatchOrder = [&](bool bigFirst) {
            struct MSt {
                bool bigFirst = false;
                double gotBig = 0.0;
                double gotTiny = 0.0;
                double gotRest = 0.0;
                uint32_t diagClamped = 0;
            } st{bigFirst};
            OgmrAdapter adp{};
            adp.userdata = &st;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
                return std::numeric_limits<double>::infinity();
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* s = static_cast<MSt*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    ogmrStepContextClose(sctx);
                    return std::numeric_limits<double>::max();
                }
                if (info->conceptId == 1u) { // cAct
                    const uint32_t tagBig = 0x1111u, tagTiny = 0x2222u;
                    if (s->bigFirst) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sctx, OgmrBytesView{&tagBig, sizeof(tagBig)},
                                                          std::numeric_limits<double>::max()), OGMR_STATUS_OK);
                        EXPECT_EQ(ogmrStepContextAddMatch(sctx, OgmrBytesView{&tagTiny, sizeof(tagTiny)},
                                                          1e-20), OGMR_STATUS_OK);
                    } else {
                        EXPECT_EQ(ogmrStepContextAddMatch(sctx, OgmrBytesView{&tagTiny, sizeof(tagTiny)},
                                                          1e-20), OGMR_STATUS_OK);
                        EXPECT_EQ(ogmrStepContextAddMatch(sctx, OgmrBytesView{&tagBig, sizeof(tagBig)},
                                                          std::numeric_limits<double>::max()), OGMR_STATUS_OK);
                    }
                    return 0.0;
                }
                if (info->conceptId == 2u) { // cSink
                    uint32_t tag = 0;
                    if (info->locus.size == sizeof(tag) && info->locus.data) {
                        std::memcpy(&tag, info->locus.data, sizeof(tag));
                    }
                    if (tag == 0x1111u) s->gotBig += info->budget;
                    else if (tag == 0x2222u) s->gotTiny += info->budget;
                    else s->gotRest += info->budget;
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
                if (d->code == OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED) {
                    ++static_cast<MSt*>(ud)->diagClamped;
                }
            };
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(st.diagClamped, 1u);
            EXPECT_NEAR(st.gotTiny, 1e-20, 1e-32);
            EXPECT_GT(st.gotBig, 0.99 * kMaxD);
            EXPECT_EQ(st.gotRest, 0.0);
            ogmrRunRelease(run);
        };
        runMatchOrder(true);
        runMatchOrder(false);

        // Sub-Markovian MATCH [1 - 2^-53, 2^-54] with pool = 1.0 -> exact 2^-54 REST preserved!
        {
            struct SubSt { double m1 = 0.0, m2 = 0.0, rest = 0.0; } st;
            OgmrAdapter adp{};
            adp.userdata = &st;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
                return std::numeric_limits<double>::infinity();
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* s = static_cast<SubSt*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    ogmrStepContextClose(sctx);
                    return 1.0;
                }
                if (info->conceptId == 1u) {
                    const uint32_t t1 = 1u, t2 = 2u;
                    EXPECT_EQ(ogmrStepContextAddMatch(sctx, OgmrBytesView{&t1, sizeof(t1)},
                                                      1.0 - std::ldexp(1.0, -53)), OGMR_STATUS_OK);
                    EXPECT_EQ(ogmrStepContextAddMatch(sctx, OgmrBytesView{&t2, sizeof(t2)},
                                                      std::ldexp(1.0, -54)), OGMR_STATUS_OK);
                    return 0.0;
                }
                if (info->conceptId == 2u) {
                    uint32_t tag = 0;
                    if (info->locus.size == sizeof(tag) && info->locus.data) {
                        std::memcpy(&tag, info->locus.data, sizeof(tag));
                    }
                    if (tag == 1u) s->m1 += info->budget;
                    else if (tag == 2u) s->m2 += info->budget;
                    else s->rest += info->budget;
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(st.m1, 1.0 - std::ldexp(1.0, -53));
            EXPECT_EQ(st.m2, std::ldexp(1.0, -54));
            EXPECT_EQ(st.rest, std::ldexp(1.0, -54));
            ogmrRunRelease(run);
        }
        ogmrGraphRelease(g);
    }

    // 4. Unit-sum direct edge partition [1 - 2^-53, 2^-54, 2^-54] (W == 1.0) NEVER drops trailing 2^-54 edge!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{mA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dOut{mA, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn = 0, n0 = 0, n1 = 0, n2 = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, n0, OGMR_EXIT_KIND_NONE, 1.0 - std::ldexp(1.0, -53), kInf};
        OgmrChannelDesc e1{nIn, n1, OGMR_EXIT_KIND_NONE, std::ldexp(1.0, -54), kInf};
        OgmrChannelDesc e2{nIn, n2, OGMR_EXIT_KIND_NONE, std::ldexp(1.0, -54), kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        std::vector<double> budgets;
        OgmrAdapter adp{};
        adp.userdata = &budgets;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
            return std::numeric_limits<double>::infinity();
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ogmrStepContextClose(sctx);
                return 1.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                static_cast<std::vector<double>*>(ud)->push_back(info->budget);
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        ASSERT_EQ(budgets.size(), 3u);
        std::sort(budgets.begin(), budgets.end());
        EXPECT_EQ(budgets[0], std::ldexp(1.0, -54));
        EXPECT_EQ(budgets[1], std::ldexp(1.0, -54));
        EXPECT_EQ(budgets[2], 1.0 - std::ldexp(1.0, -53));
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 5. 64 ticks of extreme conversion (rate = 2^60, srcAmt = DBL_MAX) stays finite & balanced (zero 32-tick wrap!)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{mA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dOutB{mB, cSinkB, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn = 0, nOutB = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOutB, &nOutB), OGMR_STATUS_OK);
        OgmrChannelDesc eConv{nIn, nOutB, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eConv), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        OgmrAdapter adp{};
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            // Keep OUT(cSinkB) dormant (B_eff = 0) so all 64 ticks of converted DBL_MAX accumulate in outChannels[0].q!
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN)
                       ? std::numeric_limits<double>::infinity()
                       : 0.0;
        };
        adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return std::numeric_limits<double>::max();
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        for (int t = 0; t < 64; ++t) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            ASSERT_EQ(run->outChannels.size(), 1u);
            EXPECT_TRUE(run->outChannels[0].q.isFinite());
            EXPECT_TRUE(run->outChannels[0].q.isPositive());
            assertLedgerBalanced(run);
        }
        EXPECT_EQ(run->outChannels[0].q.cmp(kMaxD), 1); // accumulated 64 * DBL_MAX > DBL_MAX with zero wrap!
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 6. LIF decay full dynamic range: x=745 preserves curA*exp(-745), tiny x=1e-400 avoids denorm_min wipeout
    {
        auto buildLifGraph = [&](double theta, double gamma) -> OgmrGraph {
            OgmrPatternBuilder pb = nullptr;
            EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc dIn{mA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
            OgmrNodeDesc dLif{mA, OGMR_CONCEPT_ID_NONE, theta, gamma, 0, nullptr};
            OgmrNodeDesc dOut{mA, cSink, 0.0, 0.0, 0, nullptr};
            OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);
            return g;
        };

        // 6a. curA = 0.5 * DBL_MAX at BOTH x = 40.0 (~3.82e290!) AND x = 745.0 (~2.53e-16!) preserve exact residuals!
        //     (Keep IN channel open so upstreamLiveFor == true and quantum floor doesn't flush the live residual.)
        for (int xc = 0; xc < 2; ++xc) {
            const double gamma = (xc == 0) ? 40.0 : 745.0;
            OgmrGraph g = buildLifGraph(kMaxD, gamma);
            int step = 0;
            OgmrAdapter adp{};
            adp.userdata = &step;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
                return std::numeric_limits<double>::infinity();
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                int& s = *static_cast<int*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    ++s;
                    return (s == 1) ? (0.5 * std::numeric_limits<double>::max()) : 0.0;
                }
                return info->budget;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_FIXED};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
            EXPECT_EQ(run->nodeAcc[1].cmp(0.5 * kMaxD), 0);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            const double rem = run->nodeAcc[1].toDouble();
            if (xc == 0) {
                EXPECT_GT(rem, 3.5e290);
                EXPECT_LT(rem, 4.1e290);
            } else {
                EXPECT_GT(rem, 2.0e-16);
                EXPECT_LT(rem, 3.0e-16);
            }
            assertLedgerBalanced(run);
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
        }

        // 6d. Persistent OUT(NONE) flush drains > DBL_MAX accumulated pendingAmt in multiple finite slices (0 discarded!)
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc dIn1{mA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
            OgmrNodeDesc dIn2{mA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
            OgmrNodeDesc dLif{mA, OGMR_CONCEPT_ID_NONE, kMaxD, 100.0, 0, nullptr};
            OgmrNodeDesc dOut{mA, cSink, 0.0, 0.0, 0, nullptr};
            OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn1, &nIn1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn2, &nIn2), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e2{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            struct BigFlushSt { int inStep = 0; ExactScalar notified; int unhSteps = 0; } bfs;
            OgmrAdapter adp{};
            adp.userdata = &bfs;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
                return std::numeric_limits<double>::infinity();
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                auto* s = static_cast<BigFlushSt*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    ++s->inStep;
                    return (s->inStep <= 2) ? (0.75 * std::numeric_limits<double>::max()) : 0.0;
                }
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    s->notified.add(info->budget);
                    ++s->unhSteps;
                }
                return info->budget;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_FIXED};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            // Total continuous inflow = 1.5 * DBL_MAX; 99% leaks via NodeLeak (> 1.4 * DBL_MAX):
            // T3-M5/A3 enforces <= 1 stepChannel per tick capped at DBL_MAX with exact next-tick carryover!
            EXPECT_EQ(bfs.unhSteps, 1);
            EXPECT_EQ(bfs.notified.cmp(kMaxD), 0);
            assertLedgerBalanced(run);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            EXPECT_EQ(bfs.unhSteps, 2);
            EXPECT_GT(bfs.notified.cmp(kMaxD), 0); // Strictly > DBL_MAX delivered across ticks with zero truncation!
            assertLedgerBalanced(run);
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
        }

        // 6b. curA = 1e300, gamma = 1e-200, dt = 1e-200 -> exact decay ~1e-100 (NOT denorm_min!)
        //     and curA = denorm_min, gamma = 1e-200, dt = 1e-200 -> does NOT wipe out denorm_min in 1 step!
        {
            OgmrGraph g = buildLifGraph(kMaxD, 1e-200);
            struct TinyDecaySt { int step = 0; double leaked = 0.0; double supply = 1e300; } st;
            OgmrAdapter adp{};
            adp.userdata = &st;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
                return std::numeric_limits<double>::infinity();
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                auto* s = static_cast<TinyDecaySt*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    ++s->step;
                    return (s->step == 1) ? s->supply : 0.0;
                }
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    s->leaked += info->budget;
                }
                return info->budget;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_FIXED};

            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1e-200), OGMR_STATUS_OK);
            EXPECT_NEAR(st.leaked, 1e-100, 1e-112);
            assertLedgerBalanced(run);
            ogmrRunRelease(run);

            // Sub-Kulisch decay on denorm_min steps by 1 Kulisch LSB (2^-1088), leaving > 0.999 * denorm_min intact!
            st = TinyDecaySt{0, 0.0, kDenorm};
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1e-200), OGMR_STATUS_OK);
            EXPECT_TRUE(run->nodeAcc[1].isPositive());
            EXPECT_EQ(run->nodeAcc[1].cmp(kDenorm), -1); // strictly decreased by 1 Kulisch LSB, not wiped out!
            assertLedgerBalanced(run);
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
        }

        // 6c. EXACT_SUBSTEP tiny-root & tiny-u crossing accuracy (verified directly via nodeDecayedDt + fast fuel cap!)
        {
            OgmrContextDesc fastDesc{nullptr, 4u, 0.0};
            OgmrContext fastCtx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&fastDesc, &fastCtx), OGMR_STATUS_OK);
            OgmrLexiconBuilder flb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(fastCtx, &flb), OGMR_STATUS_OK);
            OgmrMeasureId fmA = 0;
            OgmrConceptId fcSink = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(flb, sv("A"), &fmA), OGMR_STATUS_OK);
            OgmrConceptDesc fcd{sv("Sink"), fmA, 0, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(flb, &fcd, &fcSink), OGMR_STATUS_OK);
            OgmrLexicon flex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(flb, &flex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(flb);

            auto runTinyRoot = [&](double theta, double gamma, double dt, double amt,
                                   double expectMinTau, double expectMaxTau) {
                OgmrPatternBuilder pb = nullptr;
                ASSERT_EQ(ogmrPatternBuilderCreate(flex, &pb), OGMR_STATUS_OK);
                OgmrNodeDesc dIn{fmA, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
                OgmrNodeDesc dLif{fmA, OGMR_CONCEPT_ID_NONE, theta, gamma, 0, nullptr};
                OgmrNodeDesc dOut{fmA, fcSink, 0.0, 0.0, 0, nullptr};
                OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
                ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
                OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                OgmrChannelDesc e1{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
                OgmrGraph g = nullptr;
                ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
                ogmrPatternBuilderRelease(pb);

                struct RootSt { double amt = 0.0; int inStep = 0; } rs{amt, 0};
                OgmrAdapter adp{};
                adp.userdata = &rs;
                adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
                    return std::numeric_limits<double>::infinity();
                };
                adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                    auto* s = static_cast<RootSt*>(ud);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                        ++s->inStep;
                        return (s->inStep == 1) ? s->amt : 0.0;
                    }
                    return info->budget;
                };
                adp.closeChannel = [](void*, const OgmrChannelClose*) {};
                OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
                OgmrRun run = nullptr;
                ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
                // 1st crossing splits off exact amt1 = rate * tau0 and leaves amt2 in pendingTokens[0]
                // (within fuel=4 budget; exact sub-double LIF leak leaves a 2^-52*theta residual which Stage 2b decays!)
                ASSERT_FALSE(run->pendingTokens.empty());
                ExactScalar splitAmt1(amt);
                splitAmt1.sub(run->pendingTokens[0].amount);
                splitAmt1.clampNonneg();
                const ScaledPos rateS = ScaledPos::divPos(ScaledPos::fromDouble(amt), ScaledPos::fromDouble(dt));
                const ScaledPos impliedTauS = ScaledPos::divPos(splitAmt1.toScaledPos(), rateS);
                const double impliedTau = impliedTauS.toDouble();
                EXPECT_GE(impliedTau, expectMinTau);
                EXPECT_LE(impliedTau, expectMaxTau);
                EXPECT_LE(run->nodeAcc[1].toDouble(), 1e-14 * theta);
                ASSERT_GE(run->outChannels.size(), 1u);
                assertLedgerBalanced(run);
                ogmrRunRelease(run);
                ogmrGraphRelease(g);
            };
            // Case A: gamma=1.0, dTau=1.0, amt=1e100, theta=1.0 -> tau0 ≈ 1e-100 (NOT 2^-64 ≈ 5.4e-20!)
            runTinyRoot(1.0, 1.0, 1.0, 1e100, 0.9e-100, 1.1e-100);
            // Case B: gamma=1e-300, dTau=1e200, amt=2e200, theta=1e-100 (u=0.5e-400 underflows double!) -> tau0 ≈ 0.5e-100!
            runTinyRoot(1e-100, 1e-300, 1e200, 2e200, 0.45e-100, 0.55e-100);
            // Case C: gamma=0.0, dTau=1e300, amt=1e300, theta=1e-100 (ratio=1e-400 underflows double!) -> tau0 ≈ 1e-100!
            runTinyRoot(1e-100, 0.0, 1e300, 1e300, 0.9e-100, 1.1e-100);

            ogmrLexiconRelease(flex);
            ogmrContextRelease(fastCtx);
        }
    }

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 12. Round 4: Complete End-to-End 4-Track Audit Closure Regression Suite   */
/* ========================================================================= */

TEST(RuntimeConformance, Round4_E2EAuditClosureAllTracks) {
    using ogmr::detail::ExactScalar;
    const double kMaxD = std::numeric_limits<double>::max();
    const double kDenorm = std::numeric_limits<double>::denorm_min();

    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mA = 0, mB = 0, mC = 0;
    OgmrConceptId cAct = 0, cAct2 = 0, cSink = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("A"), &mA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("B"), &mB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("C"), &mC), OGMR_STATUS_OK);
    // A -> B (rate 2, loss 0), B -> C (rate 0.25, loss 0.75) for A3/T3-M2 exact > DBL_MAX intermediate test
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, 2.0, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mC, 0.25, 0.75), OGMR_STATUS_OK);
    OgmrConceptDesc cdAct{sv("Act"), mA, 0, nullptr};
    OgmrConceptDesc cdAct2{sv("Act2"), mB, 0, nullptr};
    OgmrConceptDesc cdSink{sv("Sink"), mC, 0, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdAct, &cAct), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdAct2, &cAct2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdSink, &cSink), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 4.1 (A1 / T1-M4): Cyclic topologyBandwidth exact piecewise-linear fixed-point & splice invariance (1.0 == 1.0)
    {
        auto buildCyclic = [&](bool spliced) -> OgmrGraph {
            OgmrPatternBuilder pb = nullptr;
            EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, n1 = 0, n2 = 0, nSplice = 0;
            OgmrNodeDesc dR{mA, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dO{0u, cAct, 0.0, 0.0, 0u, nullptr};
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nIn), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &n2), OGMR_STATUS_OK);
            if (!spliced) {
                OgmrChannelDesc e0{nIn, n1, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
                OgmrChannelDesc eLoop{n1, n1, OGMR_EXIT_KIND_NONE, 0.5, 100.0};
                OgmrChannelDesc eOut{n1, n2, OGMR_EXIT_KIND_NONE, 0.5, kInf};
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &eLoop), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &eOut), OGMR_STATUS_OK);
            } else {
                EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nSplice), OGMR_STATUS_OK);
                OgmrChannelDesc e0{nIn, n1, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
                OgmrChannelDesc eLoop1{n1, nSplice, OGMR_EXIT_KIND_NONE, 0.5, kInf};
                OgmrChannelDesc eLoop2{nSplice, n1, OGMR_EXIT_KIND_NONE, 1.0, 100.0};
                OgmrChannelDesc eOut{n1, n2, OGMR_EXIT_KIND_NONE, 0.5, kInf};
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &eLoop1), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &eLoop2), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &eOut), OGMR_STATUS_OK);
            }
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);
            return g;
        };
        OgmrGraph gOrig = buildCyclic(false);
        OgmrGraph gSpliced = buildCyclic(true);
        ASSERT_NE(gOrig, nullptr);
        ASSERT_NE(gSpliced, nullptr);
        // Exact fixed point: X_1 = 2 * 1 = 2 <= 100 -> OUT topoB = 0.5 * 2 = 1.0 (NOT 1.0 vs 0.75!)
        EXPECT_NEAR(gOrig->nodes[2].topoB, 1.0, kTol);
        EXPECT_NEAR(gSpliced->nodes[2].topoB, 1.0, kTol);
        EXPECT_EQ(gOrig->nodes[2].topoB, gSpliced->nodes[2].topoB);
        ogmrGraphRelease(gOrig);
        ogmrGraphRelease(gSpliced);
    }

    // 4.2 (T1-H1): EXACT_SUBSTEP empty IntBuf late LIF refill (exact Lean oracle: absorbed=3/2, held=3/4)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc d0{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{mA, 0u, 1.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d2{0u, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, 3.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        double absorbed = 0.0;
        OgmrAdapter adp{};
        adp.userdata = &absorbed;
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 1.5 : kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget;
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) += info->budget;
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRunDesc rd{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, &rd, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 0.5), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_NEAR(absorbed, 1.5, kTol);
        EXPECT_NEAR(run->physicalHeld(0), 0.75, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 4.3 (T1-H2 / T3-H1): EXACT_SUBSTEP simultaneous direct + piped LIF inflows
    {
        auto runSimul = [&](double pipeB, double inB, double theta) -> std::vector<double> {
            OgmrPatternBuilder pb = nullptr;
            EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
            OgmrNodeDesc dR{mA, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dL{mA, 0u, theta, 0.0, 0u, nullptr};
            OgmrNodeDesc dO{0u, cAct, 0.0, 0.0, 0u, nullptr};
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dL, &n2), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &n3), OGMR_STATUS_OK);
            OgmrChannelDesc e0{n0, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, pipeB};
            OgmrChannelDesc e2{n2, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            struct SW { double inB; std::vector<double> dts; } sw{inB, {}};
            OgmrAdapter adp{};
            adp.userdata = &sw;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? static_cast<SW*>(ud)->inB : kInf;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget;
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    static_cast<SW*>(ud)->dts.push_back(info->dTau);
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRunDesc rd{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
            OgmrRun run = nullptr;
            EXPECT_EQ(ogmrRunCreate(g, &adp, &rd, &run), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
            return sw.dts;
        };
        // Lean T1-H2: B=1 + B=1, theta=1.5 -> remDt = 0.25 on BOTH direct and piped!
        auto dDirect = runSimul(kInf, 1.0, 1.5);
        auto dMixed  = runSimul(1.0,  1.0, 1.5);
        ASSERT_EQ(dDirect.size(), 1u);
        ASSERT_EQ(dMixed.size(), 1u);
        EXPECT_NEAR(dDirect[0], 0.25, kTol);
        EXPECT_NEAR(dMixed[0], 0.25, kTol);
        // Track 3 T3-H1: B=0.75 + B=0.75, theta=1.0 -> remDt = 1/3 (NOT 0.0!)
        auto dT3Direct = runSimul(kInf, 0.75, 1.0);
        auto dT3Mixed  = runSimul(0.75, 0.75, 1.0);
        ASSERT_EQ(dT3Direct.size(), 1u);
        ASSERT_EQ(dT3Mixed.size(), 1u);
        EXPECT_NEAR(dT3Direct[0], 1.0 / 3.0, kTol);
        EXPECT_NEAR(dT3Mixed[0],  1.0 / 3.0, kTol);
    }

    // 4.4 (T1-M5 / T3-M1): finite OUT FLOW self-loop resets zeroHops & empty refill resets refScale
    {
        OgmrContextDesc qd{nullptr, 0u, 0.2};
        OgmrContext qCtx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&qd, &qCtx), OGMR_STATUS_OK);
        OgmrLexiconBuilder qlb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(qCtx, &qlb), OGMR_STATUS_OK);
        OgmrMeasureId qm = 0; OgmrConceptId qc = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(qlb, sv("m"), &qm), OGMR_STATUS_OK);
        OgmrConceptDesc qcd{sv("c"), qm, 0, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(qlb, &qcd, &qc), OGMR_STATUS_OK);
        OgmrLexicon qlex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(qlb, &qlex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(qlb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(qlex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{qm, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, qc, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eF{n1, n1, OGMR_EXIT_KIND_FLOW, 0.1, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eF), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        std::vector<double> budgets;
        OgmrAdapter adp{};
        adp.userdata = &budgets;
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? kInf : 1.0;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) { (void)ogmrStepContextClose(sctx); return 1.0; }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                static_cast<std::vector<double>*>(ud)->push_back(info->budget);
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        ASSERT_EQ(budgets.size(), 4u);
        EXPECT_NEAR(budgets[0], 0.9, kTol);
        EXPECT_NEAR(budgets[1], 0.09, kTol);
        EXPECT_NEAR(budgets[2], 0.009, kTol);
        EXPECT_NEAR(budgets[3], 0.0009, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(qlex);
        ogmrContextRelease(qCtx);
    }

    // 4.5 (A2 / T1-M6 / T3-H2): Zero-progress zero-latency REST self-loop dissipates cleanly on BOTH
    //     openContextClose AND B_eff = +inf, consumed = 0 (FINISHED in 1 tick, diags=0, unhandled=1, 1 OutCh)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eR{n1, n1, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eR), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        for (bool rejectOnOpen : {true, false}) {
            struct RW { bool rej; double unh = 0.0; int diags = 0; } rw{rejectOnOpen, 0.0, 0};
            OgmrAdapter adp{};
            adp.userdata = &rw;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE &&
                    static_cast<RW*>(ud)->rej) {
                    (void)ogmrOpenContextClose(octx);
                }
                return kInf;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) { (void)ogmrStepContextClose(sctx); return 1.0; }
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) { static_cast<RW*>(ud)->unh += info->budget; }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            adp.onDiagnostic = [](void* ud, const OgmrDiagnostic*) { ++static_cast<RW*>(ud)->diags; };

            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            EXPECT_EQ(rw.diags, 0);
            EXPECT_NEAR(rw.unh, 1.0, kTol);
            EXPECT_EQ(run->outChannels.size(), 1u); // Zero unbounded handle growth!
            ogmrRunRelease(run);
        }
        ogmrGraphRelease(g);
    }

    // 4.6 (T1-M7): openContextClose callback order: openC -> closeC -> openU -> stepU -> closeU
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        std::vector<std::string> log;
        OgmrAdapter adp{};
        adp.userdata = &log;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
            auto* l = static_cast<std::vector<std::string>*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    l->push_back("openC");
                    (void)ogmrOpenContextClose(octx);
                } else {
                    l->push_back("openU");
                }
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* l = static_cast<std::vector<std::string>*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) { (void)ogmrStepContextClose(sctx); return 1.0; }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) l->push_back("stepC");
            else l->push_back("stepU");
            return 0.0;
        };
        adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            auto* l = static_cast<std::vector<std::string>*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT) {
                l->push_back(info->conceptId != OGMR_CONCEPT_ID_NONE ? "closeC" : "closeU");
            }
        };
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        const std::vector<std::string> expected = {"openC", "closeC", "openU", "stepU", "closeU"};
        EXPECT_EQ(log, expected);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 4.7 (T1-M8 / T3-M6): Finite pipe N-ary mergeLoci ([2, 3, 4] -> L4, [4, 3, 6] -> L6 in ONE call of count 3!)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0, n4 = 0;
        OgmrNodeDesc dR{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dO{0u, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &n4), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{n2, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eP{n3, n4, OGMR_EXIT_KIND_NONE, 1.0, 100.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eP), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        for (int variant = 0; variant < 2; ++variant) {
            struct NW {
                std::array<double, 3> amts;
                std::array<std::string, 3> labels;
                int inIdx = 0;
                int mergeCalls = 0;
                uint32_t mergeCount = 0;
                std::string seen{};
            } nw = (variant == 0)
                ? NW{{2.0, 3.0, 4.0}, {"L2", "L3", "L4"}}
                : NW{{4.0, 3.0, 6.0}, {"L4", "L3", "L6"}};
            OgmrAdapter adp{};
            adp.userdata = &nw;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
                auto* w = static_cast<NW*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    const int i = w->inIdx++;
                    (void)ogmrOpenContextSetLocus(octx, bvStr(w->labels[static_cast<size_t>(i)]));
                }
                return kInf;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* w = static_cast<NW*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    std::string s = strFromView(info->locus);
                    for (size_t i = 0; i < 3; ++i) {
                        if (w->labels[i] == s) return w->amts[i];
                    }
                    return 0.0;
                }
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    w->seen = strFromView(info->locus);
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            adp.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry*, OgmrLocusSink) -> OgmrBool {
                auto* w = static_cast<NW*>(ud);
                ++w->mergeCalls;
                w->mergeCount = count;
                return OGMR_FALSE; // fallback selects max weight among raw N-ary entries
            };
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(nw.mergeCalls, 1);
            EXPECT_EQ(nw.mergeCount, 3u);
            EXPECT_EQ(nw.seen, (variant == 0) ? "L4" : "L6");
            ogmrRunRelease(run);
        }
        ogmrGraphRelease(g);
    }

    // 4.8 (T3-M7): LIF accumulation opens OUT(NONE) NodeLeak STRICTLY BEFORE mergeLoci on accumulator!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
        OgmrNodeDesc d0{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dL{mA, 0u, 100.0, 1.0, 0u, nullptr};
        OgmrNodeDesc dO{0u, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &nIn1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &nIn2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dL, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct OrderW { int inCalls = 0; std::vector<std::string> ev; } ow;
        OgmrAdapter adp{};
        adp.userdata = &ow;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == OGMR_CONCEPT_ID_NONE) {
                static_cast<OrderW*>(ud)->ev.push_back("openLeak");
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<OrderW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++w->inCalls;
                if (w->inCalls == 1) {
                    // Continuous arrival (pushed first, processed second after LIFO prepend of discrete arrival!)
                    return 10.0;
                }
                // Discrete arrival (closes IN -> isContinuous=false -> seeds nodeAcc=10 with 0 leak!)
                (void)ogmrStepContextClose(sctx);
                return 10.0;
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink) -> OgmrBool {
            static_cast<OrderW*>(ud)->ev.push_back("merge");
            return OGMR_FALSE;
        };
        // Tick 1: discrete token seeds nodeAcc=10 (no leak); then continuous token triggers
        // accumulateHeadToNode with oldA=10 > 0 and leakAmt > 0 -> MUST emit "openLeak" BEFORE "merge"!
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        const std::vector<std::string> expectEv = {"openLeak", "merge"};
        EXPECT_EQ(ow.ev, expectEv);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 4.9 (T3-M8): Zero-weight edge from dormant OUT does NOT block dead-upstream LIF quantum flush
    {
        OgmrContextDesc qd{nullptr, 0u, 0.1};
        OgmrContext qCtx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&qd, &qCtx), OGMR_STATUS_OK);
        OgmrLexiconBuilder qlb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(qCtx, &qlb), OGMR_STATUS_OK);
        OgmrMeasureId qm = 0; OgmrConceptId qc = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(qlb, sv("m"), &qm), OGMR_STATUS_OK);
        OgmrConceptDesc qcd{sv("c"), qm, 0, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(qlb, &qcd, &qc), OGMR_STATUS_OK);
        OgmrLexicon qlex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(qlb, &qlex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(qlb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(qlex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
        OgmrNodeDesc dR{qm, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dO{0u, qc, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dL{qm, 0u, 10.0, 1.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dL, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eZ{n1, n3, OGMR_EXIT_KIND_REST, 0.0, kInf}; // zero-weight!
        OgmrChannelDesc e2{n2, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eZ), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        double unh = 0.0;
        OgmrAdapter adp{};
        adp.userdata = &unh;
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) ? 0.0 : kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) { (void)ogmrStepContextClose(sctx); return 1.0; }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) *static_cast<double*>(ud) += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_TRUE(run->nodeAcc[3].isZero()); // Flushed cleanly to 0 despite dormant OUT with weight-0 edge!
        EXPECT_NEAR(unh, 1.0, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(qlex);
        ogmrContextRelease(qCtx);
    }

    // 4.10 (A3 / T2-M3 / T3-M2): Exact multi-hop conversion A -> B (rate 2, loss 0) -> C (rate 0.25, loss 0.75)
    //      with srcAmt = 1.5 * 2^1023: intermediate 3 * 2^1023 in B (> DBL_MAX), waste 2.25 * 2^1023 in B
    //      (carryover across 2 ticks, <= 1 step/tick!), final 0.75 * 2^1023 absorbed in C, 0-bit exact ledger!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cSink, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct ConvBigW {
            ExactScalar wasteB;
            int wasteBSteps = 0;
            double absC = 0.0;
        } cw;
        OgmrAdapter adp{};
        adp.userdata = &cw;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<ConvBigW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return std::ldexp(1.5, 1023); // exact binary: 1.5 * 2^1023 < DBL_MAX
            }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++w->wasteBSteps;
                w->wasteB.add(info->budget);
                return 0.0;
            }
            w->absC += info->budget;
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        // Discrete OUT(NONE) waste in B is exact 2.25 * 2^1023 > DBL_MAX -> 1 step of DBL_MAX on tick 1, exact remainder on tick 2!
        EXPECT_EQ(cw.wasteBSteps, 1);
        EXPECT_EQ(cw.wasteB.cmp(kMaxD), 0);
        EXPECT_EQ(cw.absC, std::ldexp(0.75, 1023));
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_ACTIVE);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(cw.wasteBSteps, 2);
        ExactScalar expectWasteB(std::ldexp(1.0, 1023));
        expectWasteB.add(std::ldexp(1.25, 1023)); // exact 2.25 * 2^1023
        EXPECT_EQ(cw.wasteB.cmp(expectWasteB), 0);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 4.11 (A3 / T3-M3): Finite IN subnormal underflow NEVER skips stepChannel; finite IN overflow caps at DBL_MAX;
    //      finite IntBuf subnormal floor drains 2^-1088 in 1 tick!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kDenorm};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        // 4.11a: B_eff = denorm_min, dt = 0.5 -> stepChannel STILL fires with budget == 0.0 and closes cleanly!
        struct TinyInW { int inSteps = 0; double seenBudget = -1.0; } tiw;
        OgmrAdapter adpTiny{};
        adpTiny.userdata = &tiw;
        adpTiny.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? std::numeric_limits<double>::denorm_min() : kInf;
        };
        adpTiny.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<TinyInW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++w->inSteps;
                w->seenBudget = info->budget;
                (void)ogmrStepContextClose(sctx);
                return 0.0;
            }
            return info->budget;
        };
        adpTiny.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun rTiny = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adpTiny, nullptr, &rTiny), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(rTiny, 0.5), OGMR_STATUS_OK);
        EXPECT_EQ(tiw.inSteps, 1);
        EXPECT_EQ(tiw.seenBudget, 0.0);
        EXPECT_EQ(ogmrRunGetState(rTiny), OGMR_RUN_STATE_FINISHED);
        ogmrRunRelease(rTiny);

        // 4.11b: B_eff = DBL_MAX, dt = 2.0 -> finite IN budget capped strictly at DBL_MAX (NEVER +INFINITY!)
        struct HugeInW { double seenBudget = 0.0; } hiw;
        OgmrAdapter adpHuge{};
        adpHuge.userdata = &hiw;
        adpHuge.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? std::numeric_limits<double>::max() : kInf;
        };
        adpHuge.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                static_cast<HugeInW*>(ud)->seenBudget = info->budget;
                (void)ogmrStepContextClose(sctx);
                return 0.0;
            }
            return info->budget;
        };
        adpHuge.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun rHuge = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adpHuge, nullptr, &rHuge), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(rHuge, 2.0), OGMR_STATUS_OK);
        EXPECT_TRUE(std::isfinite(hiw.seenBudget));
        EXPECT_EQ(hiw.seenBudget, kMaxD);
        ogmrRunRelease(rHuge);

        // 4.11c. Each tick can transfer exactly 2^-1090, one quarter of the backlog.
        OgmrAdapter adpFloor{};
        adpFloor.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adpFloor.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) { (void)ogmrStepContextClose(sctx); return 0.0; }
            return info->budget;
        };
        adpFloor.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun rFloor = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adpFloor, nullptr, &rFloor), OGMR_STATUS_OK);
        // Seed IntBuf directly with 1 Kulisch LSB (2^-1088) matching ledger inflow
        ogmr::detail::IntBufState ib(rFloor->alloc);
        ib.edgeId = 0u;
        ib.targetNode = 1u;
        ib.measureIdx = 0u;
        ib.bandwidth = kDenorm;
        ib.q = ExactScalar::smallestPositive();
        rFloor->intBufs.push_back(std::move(ib));
        rFloor->ledger[0].inflow.add(ExactScalar::smallestPositive());
        auto remaining = ExactScalar::smallestPositive();
        for (int tick = 1; tick <= 4; ++tick) {
            SCOPED_TRACE(tick);
            ASSERT_EQ(ogmrRunStep(rFloor, 0x1p-16), OGMR_STATUS_OK);
            remaining.sub(ExactScalar::fromPow2(-1090));
            ASSERT_EQ(rFloor->intBufs.size(), 1u);
            EXPECT_EQ(rFloor->intBufs[0].q.cmp(remaining), 0);
            EXPECT_TRUE(rFloor->isLedgerBalanced(0.0));
            EXPECT_EQ(ogmrRunGetState(rFloor), tick < 4 ? OGMR_RUN_STATE_ACTIVE : OGMR_RUN_STATE_FINISHED);
        }
        ogmrRunRelease(rFloor);
        ogmrGraphRelease(g);
    }

    // 4.12 (A3 / T3-M4): OUT(concept) with Q = 2.5 * 2^1023 > DBL_MAX caps debit at DBL_MAX,
    //      leaves exact (2.5 * 2^1023 - DBL_MAX) in ch.q (ZERO spurious REST!), and drains cleanly on tick 2!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cAct2, 0.0, 0.0, 0u, nullptr}; // mB! A -> B has rate 2.0, loss 0.0!
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct BigOutW {
            int outSteps = 0;
            int unhSteps = 0;
            ExactScalar absorbed;
        } bow;
        OgmrAdapter adp{};
        adp.userdata = &bow;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<BigOutW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return std::ldexp(1.25, 1023); // * rate 2.0 => exact 2.5 * 2^1023 in mB!
            }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++w->unhSteps;
                return 0.0;
            }
            ++w->outSteps;
            w->absorbed.add(info->budget);
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(bow.outSteps, 1);
        EXPECT_EQ(bow.unhSteps, 0); // ZERO spurious REST spill!
        EXPECT_EQ(bow.absorbed.cmp(kMaxD), 0);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_ACTIVE);
        ExactScalar expectTotal(std::ldexp(1.25, 1023));
        expectTotal.add(std::ldexp(1.25, 1023)); // exact 2.5 * 2^1023
        ExactScalar expectRem = expectTotal;
        expectRem.sub(kMaxD);
        EXPECT_EQ(run->outChannels[0].q.cmp(expectRem), 0); // Exact carryover retained in ch.q!

        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(bow.outSteps, 2);
        EXPECT_EQ(bow.unhSteps, 0);
        EXPECT_EQ(bow.absorbed.cmp(expectTotal), 0);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 4.13 (T2-M2): Context symbol ID exhaustion at UINT32_MAX returns OUT_OF_MEMORY (never wraps to 0!)
    {
        OgmrContext exCtx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &exCtx), OGMR_STATUS_OK);
        exCtx->nextMeasureId.store(static_cast<uint64_t>(std::numeric_limits<uint32_t>::max()),
                                   std::memory_order_relaxed);
        exCtx->nextConceptId.store(static_cast<uint64_t>(std::numeric_limits<uint32_t>::max()),
                                   std::memory_order_relaxed);
        OgmrLexiconBuilder exLb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(exCtx, &exLb), OGMR_STATUS_OK);
        OgmrMeasureId lastM = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(exLb, sv("last_valid_m"), &lastM), OGMR_STATUS_OK);
        EXPECT_EQ(lastM, std::numeric_limits<uint32_t>::max());

        OgmrMeasureId ovfM = 12345u;
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(exLb, sv("overflow_measure"), &ovfM), OGMR_STATUS_OUT_OF_MEMORY);
        EXPECT_EQ(ovfM, OGMR_MEASURE_ID_NONE);

        OgmrConceptDesc lastCd{sv("last_valid_c"), lastM, 0, nullptr};
        OgmrConceptId lastC = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(exLb, &lastCd, &lastC), OGMR_STATUS_OK);
        EXPECT_EQ(lastC, std::numeric_limits<uint32_t>::max());

        OgmrConceptDesc ovfCd{sv("overflow_concept"), lastM, 0, nullptr};
        OgmrConceptId ovfC = 12345u;
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(exLb, &ovfCd, &ovfC), OGMR_STATUS_OUT_OF_MEMORY);
        EXPECT_EQ(ovfC, OGMR_CONCEPT_ID_NONE);

        ogmrLexiconBuilderRelease(exLb);
        ogmrContextRelease(exCtx);
    }

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 18. Round 5 Closure: ALL Round 2 Codex Counterexamples (Tracks 1-4)       */
/* ========================================================================= */


TEST(RuntimeConformance, Round5_AllRound2AuditCounterexamples) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m0 = 0, m1 = 0;
    OgmrConceptId c0 = 0, c1 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m1"), &m1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m0, m1, 2.0, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m0, 0.375, 0.0), OGMR_STATUS_OK);
    OgmrConceptDesc cd0{sv("act0"), m0, 0u, nullptr};
    OgmrConceptDesc cd1{sv("act1"), m0, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd0, &c0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd1, &c1), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 5.1 (T1-H2): Same-SCC EXACT_SUBSTEP simultaneous direct + finite-pipe inflow MUST coalesce (dTau = 0.25!)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m0, 0u, 1.5, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m0, c0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn0 = 0, nR = 0, nLif = 0, nOut = 0, nIn1 = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn0, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nIn1, nR,   OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{nR,   nLif, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        OgmrChannelDesc e3{nLif, nR,   OGMR_EXIT_KIND_NONE, 0.5, 1.0}; // merges nR & nLif into same SCC!
        OgmrChannelDesc e4{nLif, nOut, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e4), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        std::vector<double> outDts;
        OgmrAdapter adp{};
        adp.userdata = &outDts;
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 1.0 : kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget;
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                static_cast<std::vector<double>*>(ud)->push_back(info->dTau);
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        ASSERT_EQ(outDts.size(), 1u);
        EXPECT_NEAR(outDts[0], 0.25, 1e-12); // Combined inflow rate 2 -> crossing at 3/4 -> remDt = 1/4!
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 5.2 (T1-M4 / Track 2 Low #2): Unfed cyclic router SCC lowers to exact topoB == 0.0 (parity with Lean .finite 0)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m0, c0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nR = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc eLoop{nR, nR, OGMR_EXIT_KIND_NONE, 0.5, 100.0};
        OgmrChannelDesc eOut{nR, nOut, OGMR_EXIT_KIND_NONE, 0.5, 7.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eLoop), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eOut), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        ASSERT_EQ(g->nodes[2].kind, ogmr::detail::CoreNodeKind::WorldOut);
        EXPECT_EQ(g->nodes[2].topoB, 0.0);
        ogmrGraphRelease(g);
    }

    // 5.3 (T1-M6): A --REST(1)--> B --FLOW(1)--> A (open reject & step zero) + zero-gain MATCH self-loop
    {
        // (a) A --REST(1)--> B --FLOW(1)--> A
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{m0, c0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dB{m0, c1, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nA = 0, nB = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nA,  nB, OGMR_EXIT_KIND_REST, 1.0, kInf};
        OgmrChannelDesc e2{nB,  nA, OGMR_EXIT_KIND_FLOW, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        for (int mode = 0; mode < 2; ++mode) {
            struct CycW { OgmrConceptId cA; bool rejectOpen; double unh = 0.0; int diags = 0; } cw{c0, mode == 0};
            OgmrAdapter adp{};
            adp.userdata = &cw;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
                auto* w = static_cast<CycW*>(ud);
                if (w->rejectOpen && info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == w->cA) {
                    (void)ogmrOpenContextClose(octx);
                }
                return kInf;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* w = static_cast<CycW*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    return 1.0;
                }
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) w->unh += info->budget;
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            adp.onDiagnostic = [](void* ud, const OgmrDiagnostic*) { ++static_cast<CycW*>(ud)->diags; };
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            EXPECT_NEAR(cw.unh, 1.0, kTol);
            EXPECT_EQ(cw.diags, 0);
            ogmrRunRelease(run);
        }
        ogmrGraphRelease(g);

        // (b) REST self-loop with single zero-gain MATCH report (gain = 0.0)
        OgmrPatternBuilder pb2 = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb2), OGMR_STATUS_OK);
        OgmrNodeId sIn = 0, sA = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb2, &dIn, &sIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb2, &dA, &sA), OGMR_STATUS_OK);
        OgmrChannelDesc se0{sIn, sA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc se1{sA,  sA, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb2, &se0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb2, &se1), OGMR_STATUS_OK);
        OgmrGraph g2 = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb2, &g2), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb2);

        struct ZmW { double unh = 0.0; int diags = 0; } zmw;
        OgmrAdapter adp2{};
        adp2.userdata = &zmw;
        adp2.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp2.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<ZmW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 1.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                const uint8_t b = 1;
                EXPECT_EQ(ogmrStepContextAddMatch(sctx, OgmrBytesView{&b, 1u}, 0.0), OGMR_STATUS_OK);
                return 0.0;
            }
            w->unh += info->budget;
            return 0.0;
        };
        adp2.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp2.onDiagnostic = [](void* ud, const OgmrDiagnostic*) { ++static_cast<ZmW*>(ud)->diags; };
        OgmrRun run2 = nullptr;
        ASSERT_EQ(ogmrRunCreate(g2, &adp2, nullptr, &run2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run2, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run2);
        EXPECT_EQ(ogmrRunGetState(run2), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(zmw.unh, 1.0, kTol);
        EXPECT_EQ(zmw.diags, 0);
        ogmrRunRelease(run2);
        ogmrGraphRelease(g2);
    }

    // 5.4 (Track 3 High #1): Continuous zero-progress REST return via router with TWO parallel infinite-B edges
    //     back to the rejecting OUT -> coalesceWithHead MUST NOT duplicate or drop quantity!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{m0, c0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nA = 0, nR = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR), OGMR_STATUS_OK);
        OgmrChannelDesc eIn{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eRest{nA, nR, OGMR_EXIT_KIND_REST, 1.0, kInf};
        OgmrChannelDesc ePar1{nR, nA, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        OgmrChannelDesc ePar2{nR, nA, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eRest), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ePar1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ePar2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct CoalW { double unh = 0.0; int inCalls = 0; int diags = 0; } cw;
        OgmrAdapter adp{};
        adp.userdata = &cw;
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 10.0 : kInf; // continuous stream!
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<CoalW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++w->inCalls;
                if (w->inCalls == 1) return 10.0;
                (void)ogmrStepContextClose(sctx);
                return 0.0;
            }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) w->unh += info->budget;
            return 0.0; // reject continuously!
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.onDiagnostic = [](void* ud, const OgmrDiagnostic*) { ++static_cast<CoalW*>(ud)->diags; };
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(cw.unh, 10.0, kTol); // Exact 10.0 (not 15.0 duplicated, not 5.0 dropped!)
        EXPECT_EQ(cw.diags, 0);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 5.5 (Track 3 High #2): DBL_TRUE_MIN into contractive w=0.75 router self-loop AND 2-measure 2*0.375 cycle
    //     MUST contract to 0 and reach FINISHED with 0 ACTIVATION_LIMIT_HIT diagnostics!
    {
        // (a) Same-measure w = 0.75 self-loop
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nR = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nR, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nR,  nR, OGMR_EXIT_KIND_NONE, 0.75, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        int diags = 0;
        OgmrAdapter adp{};
        adp.userdata = &diags;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return std::numeric_limits<double>::denorm_min();
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.onDiagnostic = [](void* ud, const OgmrDiagnostic*) { ++(*static_cast<int*>(ud)); };
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(diags, 0);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);

        // (b) 2-measure contractive conversion cycle m0 --(rate=2)--> m1 --(rate=0.375)--> m0
        OgmrPatternBuilder pb2 = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb2), OGMR_STATUS_OK);
        OgmrNodeDesc dR0{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR1{m1, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId cIn = 0, cR0 = 0, cR1 = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb2, &dR0, &cIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb2, &dR0, &cR0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb2, &dR1, &cR1), OGMR_STATUS_OK);
        OgmrChannelDesc ce0{cIn, cR0, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc ce1{cR0, cR1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc ce2{cR1, cR0, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb2, &ce0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb2, &ce1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb2, &ce2), OGMR_STATUS_OK);
        OgmrGraph g2 = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb2, &g2), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb2);

        diags = 0;
        OgmrRun run2 = nullptr;
        ASSERT_EQ(ogmrRunCreate(g2, &adp, nullptr, &run2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run2, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run2);
        EXPECT_EQ(ogmrRunGetState(run2), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(diags, 0);
        ogmrRunRelease(run2);
        ogmrGraphRelease(g2);
    }

    // 5.6 (Track 3 High #3): Finite OUT(concept) with Q=1, B_eff=DBL_TRUE_MIN, dt=2^-16 MUST invoke stepChannel!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m0, c0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct FinOutW { int outSteps = 0; bool closeOnStep = false; double unh = 0.0; } fw{0, true, 0.0};
        OgmrAdapter adp{};
        adp.userdata = &fw;
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) {
                return std::numeric_limits<double>::denorm_min();
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<FinOutW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 1.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                ++w->outSteps;
                if (w->closeOnStep) (void)ogmrStepContextClose(sctx);
                return 0.0;
            }
            w->unh += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, std::ldexp(1.0, -16)), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(fw.outSteps, 1);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(fw.unh, 1.0, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 5.7 (T4-R7-L2, T3-R8-M5). Check both ticks with the shared trace fixture.
    ASSERT_NO_FATAL_FAILURE(checkFractionalFlowCap());

    // 5.8 (Track 3 Medium #2): Acyclic lossless conversion 2^1000 * 2^200 = exact 2^1200 (ZERO clipping!)
    {
        OgmrLexiconBuilder lbBig = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbBig), OGMR_STATUS_OK);
        OgmrMeasureId bA = 0, bB = 0;
        OgmrConceptId bC = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbBig, sv("bA"), &bA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbBig, sv("bB"), &bB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lbBig, bA, bB, std::ldexp(1.0, 200), 0.0), OGMR_STATUS_OK);
        OgmrConceptDesc bcd{sv("bSink"), bB, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lbBig, &bcd, &bC), OGMR_STATUS_OK);
        OgmrLexicon lexBig = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbBig, &lexBig), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lbBig);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lexBig, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{bA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{bB, bC, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        OgmrAdapter adp{};
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? kInf : 0.0; // dormant OUT holds full 2^1200!
        };
        adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return std::ldexp(1.0, 1000);
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        ASSERT_EQ(run->outChannels.size(), 1u);
        const ogmr::detail::ScaledPos gotQ = run->outChannels[0].q.toScaledPos();
        // Exact 2^1200 = 0.5 * 2^1201 (NOT clipped to 2^1150!)
        EXPECT_EQ(gotQ.mant, 0.5);
        EXPECT_EQ(gotQ.exp2, 1201);
        const ogmr::detail::ScaledPos gotConvIn = run->ledger[1].convIn.toScaledPos();
        EXPECT_EQ(gotConvIn.mant, 0.5);
        EXPECT_EQ(gotConvIn.exp2, 1201);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lexBig);
    }

    // 5.9 (Track 3 Medium #3): Persistent OUT(NONE) receiving 2^-1080 MUST invoke stepChannel(budget = 0.0)!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m0, c0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nR = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nR, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        // Router spills 2^-6 * DBL_TRUE_MIN = 2^-1080 (< 0.5 * DBL_TRUE_MIN) to persistent RouterSpill OUT(NONE)!
        OgmrChannelDesc e1{nR, nOut, OGMR_EXIT_KIND_NONE, 1.0 - std::ldexp(1.0, -6), kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct SubUnhW { int unhOpens = 0; int unhSteps = 0; double lastUnhBudget = -1.0; int inCalls = 0; } sw;
        OgmrAdapter adp{};
        adp.userdata = &sw;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            auto* w = static_cast<SubUnhW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return 1.0; // continuous!
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++w->unhOpens;
                return kInf;
            }
            return 0.0; // Keep concept OUT dormant so ONLY RouterSpill OUT(NONE) fires!
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<SubUnhW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++w->inCalls;
                if (w->inCalls == 1) return std::numeric_limits<double>::denorm_min();
                (void)ogmrStepContextClose(sctx);
                return 0.0;
            }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++w->unhSteps;
                w->lastUnhBudget = info->budget;
                return 0.0;
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(sw.unhOpens, 1);
        EXPECT_EQ(sw.unhSteps, 1); // Callback NOT silently suppressed!
        EXPECT_EQ(sw.lastUnhBudget, 0.0);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 5.10 (Track 3 Medium #4): Finite-pipe IntBuf pooling two 2^-1080 arrivals MUST invoke N-ary mergeLoci!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m0, c0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn0 = 0, nIn1 = 0, nR = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn0, nR,   OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nIn1, nR,   OGMR_EXIT_KIND_NONE, 1.0, kInf};
        // 2^-6 * DBL_TRUE_MIN = 2^-1080 per arrival into finite pipe!
        OgmrChannelDesc e2{nR,   nOut, OGMR_EXIT_KIND_NONE, std::ldexp(1.0, -6), 1.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct SubMergeW {
            int openIdx = 0;
            int mergeCalls = 0;
            uint32_t mergeCount = 0;
            std::vector<double> weights;
            std::vector<std::string> loci;
        } smw;
        OgmrAdapter adp{};
        adp.userdata = &smw;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
            auto* w = static_cast<SubMergeW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                const std::string tag = (w->openIdx++ == 0) ? "L_A" : "L_B";
                (void)ogmrOpenContextSetLocus(octx, bvStr(tag));
            }
            return kInf;
        };
        adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return std::numeric_limits<double>::denorm_min();
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
            auto* w = static_cast<SubMergeW*>(ud);
            ++w->mergeCalls;
            w->mergeCount = count;
            for (uint32_t i = 0; i < count; ++i) {
                w->weights.push_back(entries[i].weight);
                w->loci.push_back(strFromView(entries[i].locus));
            }
            (void)ogmrLocusSinkWrite(sink, entries[0].locus);
            return OGMR_TRUE;
        };
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(smw.mergeCalls, 1);
        ASSERT_EQ(smw.mergeCount, 2u);
        EXPECT_GT(smw.weights[0], 0.0);
        EXPECT_GT(smw.weights[1], 0.0);
        EXPECT_NEAR(smw.weights[0], smw.weights[1], 1e-12); // Rescaled [0.5, 0.5] exact 1:1 ratio!
        // Matches Lean `tok :: pendingTokens` prepend order: IN #1 (L_B) pops before IN #0 (L_A).
        EXPECT_EQ(smw.loci[0], "L_B");
        EXPECT_EQ(smw.loci[1], "L_A");
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 5.11 (Track 3 Medium #5): FIXED LIF with amt=2^100, theta=2^100, gamma=2^-60, dt=1 MUST NOT fire!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        const double k2p100 = std::ldexp(1.0, 100);
        const double kGamma = std::ldexp(1.0, -60);
        OgmrNodeDesc dIn{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m0, 0u, k2p100, kGamma, 0u, nullptr};
        OgmrNodeDesc dOut{m0, c0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct TinyLeakW { int outOpens = 0; double leaked = 0.0; } tlw;
        OgmrAdapter adp{};
        adp.userdata = &tlw;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return std::ldexp(1.0, 100); // continuous!
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) ++static_cast<TinyLeakW*>(ud)->outOpens;
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget;
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) static_cast<TinyLeakW*>(ud)->leaked += info->budget;
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(tlw.outOpens, 0); // Strictly below threshold -> ZERO false pulse!
        EXPECT_LT(run->nodeAcc[1].cmp(k2p100), 0);
        EXPECT_NEAR(tlw.leaked, std::ldexp(1.0, 39), std::ldexp(1.0, 30)); // Analytical leak ≈ 0.5 * 2^-60 * 2^100 = 2^39!
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 5.12 (Track 3 Medium #6): OOM fault sweep around EXACT_SUBSTEP LIF split MUST preserve pulse remDt == 0.5 on retry!
    {
        struct SimpleFaultAlloc {
            size_t ops = 0;
            size_t failAt = std::numeric_limits<size_t>::max();
            size_t live = 0;
            static void* OGMR_CALL allocFn(void* ud, size_t sz, size_t al) {
                auto* s = static_cast<SimpleFaultAlloc*>(ud);
                if (s->ops++ >= s->failAt) return nullptr;
                if (al < alignof(void*)) al = alignof(void*);
                void* p = ::operator new(sz, std::align_val_t{al}, std::nothrow);
                if (p) ++s->live;
                return p;
            }
            static void* OGMR_CALL reallocFn(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t al) {
                auto* s = static_cast<SimpleFaultAlloc*>(ud);
                if (s->ops++ >= s->failAt) return nullptr;
                if (al < alignof(void*)) al = alignof(void*);
                void* np = ::operator new(newSz, std::align_val_t{al}, std::nothrow);
                if (!np) return nullptr;
                std::memcpy(np, ptr, oldSz < newSz ? oldSz : newSz);
                ::operator delete(ptr, std::align_val_t{al});
                return np;
            }
            static void OGMR_CALL freeFn(void* ud, void* ptr, size_t, size_t al) {
                auto* s = static_cast<SimpleFaultAlloc*>(ud);
                if (al < alignof(void*)) al = alignof(void*);
                ::operator delete(ptr, std::align_val_t{al});
                --s->live;
            }
        };

        bool sawPreOpenOom = false;
        bool sawPostOpenOom = false;
        for (size_t faultDelta = 0; faultDelta < 32; ++faultDelta) {
            SimpleFaultAlloc fa;
            OgmrAllocator vt{&fa, &SimpleFaultAlloc::allocFn, &SimpleFaultAlloc::reallocFn, &SimpleFaultAlloc::freeFn};
            OgmrContextDesc cd{&vt, 0u, 0.0};
            OgmrContext fctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cd, &fctx), OGMR_STATUS_OK);
            OgmrLexiconBuilder flb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(fctx, &flb), OGMR_STATUS_OK);
            OgmrMeasureId fm = 0; OgmrConceptId fc = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(flb, sv("m"), &fm), OGMR_STATUS_OK);
            OgmrConceptDesc fcd{sv("out"), fm, 0u, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(flb, &fcd, &fc), OGMR_STATUS_OK);
            OgmrLexicon flex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(flb, &flex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(flb);

            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(flex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc dIn{fm, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dLif{fm, 0u, 1.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{fm, fc, 0.0, 0.0, 0u, nullptr};
            OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            struct SplitOomW { bool outOpened = false; std::vector<double> outDts; double absorbed = 0.0; } sow;
            OgmrAdapter adp{};
            adp.userdata = &sow;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    static_cast<SplitOomW*>(ud)->outOpened = true;
                }
                return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 2.0 : kInf; // finite IN supplying 2.0!
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* w = static_cast<SplitOomW*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    return 2.0;
                }
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    w->outDts.push_back(info->dTau);
                    w->absorbed += info->budget;
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);

            fa.failAt = fa.ops + faultDelta;
            const OgmrStatus st1 = ogmrRunStep(run, 1.0);
            fa.failAt = std::numeric_limits<size_t>::max();
            ASSERT_TRUE(st1 == OGMR_STATUS_OK || st1 == OGMR_STATUS_OUT_OF_MEMORY);
            const bool outOpenedBeforeOom = sow.outOpened;
            if (st1 == OGMR_STATUS_OUT_OF_MEMORY) {
                if (outOpenedBeforeOom) sawPostOpenOom = true;
                else sawPreOpenOom = true;
                ASSERT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_ACTIVE);
                if (outOpenedBeforeOom) {
                    // OOM occurred AFTER nLif already split & fired pulse 1 (remDt = 0.5) and opened OUT!
                    ASSERT_EQ(run->outChannels.size(), 1u);
                    EXPECT_NEAR(run->outChannels[0].availDt, 0.5, 1e-12)
                        << "Opened OUT availDt corrupted before OOM at faultDelta=" << faultDelta;
                }
                ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            }
            assertLedgerBalanced(run);
            EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            EXPECT_NEAR(sow.absorbed, 2.0, kTol);
            ASSERT_GE(sow.outDts.size(), 1u);
            if (!outOpenedBeforeOom) {
                // OOM occurred BEFORE OUT opened (including inside resolveLifExactStep!):
                // retry MUST deliver first pulse with exact remDt == 0.5 (NOT 0.0)!
                EXPECT_NEAR(sow.outDts[0], 0.5, 1e-12)
                    << "First pulse remDt corrupted after OOM retry at faultDelta=" << faultDelta;
            }

            ogmrRunRelease(run);
            ogmrGraphRelease(g);
            ogmrLexiconRelease(flex);
            ogmrContextRelease(fctx);
            EXPECT_EQ(fa.live, 0u);
        }
        EXPECT_TRUE(sawPreOpenOom);
        EXPECT_TRUE(sawPostOpenOom);
    }

    // 5.13 (Track 3 Medium #7): 4,096 parallel finite FLOW edges settle in linear O(E) memory (< 16 MiB peak)!
    {
        struct PeakMemAlloc {
            size_t curBytes = 0;
            size_t peakBytes = 0;
            size_t live = 0;
            static void* OGMR_CALL allocFn(void* ud, size_t sz, size_t al) {
                auto* s = static_cast<PeakMemAlloc*>(ud);
                if (al < alignof(void*)) al = alignof(void*);
                void* p = ::operator new(sz, std::align_val_t{al}, std::nothrow);
                if (p) {
                    ++s->live;
                    s->curBytes += sz;
                    if (s->curBytes > s->peakBytes) s->peakBytes = s->curBytes;
                }
                return p;
            }
            static void* OGMR_CALL reallocFn(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t al) {
                auto* s = static_cast<PeakMemAlloc*>(ud);
                if (al < alignof(void*)) al = alignof(void*);
                void* np = ::operator new(newSz, std::align_val_t{al}, std::nothrow);
                if (!np) return nullptr;
                std::memcpy(np, ptr, oldSz < newSz ? oldSz : newSz);
                ::operator delete(ptr, std::align_val_t{al});
                s->curBytes = (s->curBytes >= oldSz) ? (s->curBytes - oldSz + newSz) : newSz;
                if (s->curBytes > s->peakBytes) s->peakBytes = s->curBytes;
                return np;
            }
            static void OGMR_CALL freeFn(void* ud, void* ptr, size_t sz, size_t al) {
                auto* s = static_cast<PeakMemAlloc*>(ud);
                if (al < alignof(void*)) al = alignof(void*);
                ::operator delete(ptr, std::align_val_t{al});
                --s->live;
                s->curBytes = (s->curBytes >= sz) ? (s->curBytes - sz) : 0u;
            }
        } pma;

        OgmrAllocator vt{&pma, &PeakMemAlloc::allocFn, &PeakMemAlloc::reallocFn, &PeakMemAlloc::freeFn};
        OgmrContextDesc cd{&vt, 0u, 0.0};
        OgmrContext mctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &mctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder mlb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(mctx, &mlb), OGMR_STATUS_OK);
        OgmrMeasureId mm = 0; OgmrConceptId mc0 = 0, mc1 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(mlb, sv("m"), &mm), OGMR_STATUS_OK);
        OgmrConceptDesc mcd0{sv("src"), mm, 0u, nullptr};
        OgmrConceptDesc mcd1{sv("dst"), mm, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(mlb, &mcd0, &mc0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(mlb, &mcd1, &mc1), OGMR_STATUS_OK);
        OgmrLexicon mlex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(mlb, &mlex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(mlb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(mlex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{mm, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dSrc{mm, mc0, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dDst{mm, mc1, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nSrc = 0, nDst = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dSrc, &nSrc), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dDst, &nDst), OGMR_STATUS_OK);
        OgmrChannelDesc eIn{nIn, nSrc, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eIn), OGMR_STATUS_OK);
        constexpr int kParallel = 4096;
        const double wEach = 1.0 / static_cast<double>(kParallel);
        for (int i = 0; i < kParallel; ++i) {
            OgmrChannelDesc eF{nSrc, nDst, OGMR_EXIT_KIND_FLOW, wEach, 10.0};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eF), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        double totalAbs = 0.0;
        OgmrAdapter adp{};
        adp.userdata = &totalAbs;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 4096.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) += info->budget;
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(totalAbs, 4096.0, 1e-6);
        // Quadratic staging would allocate > 4096 * 4098 * 48B ~ 805 MiB! Linear staging stays < 16 MiB!
        EXPECT_LT(pma.peakBytes, 16u * 1024u * 1024u)
            << "Quadratic memory blowup detected: peakBytes=" << pma.peakBytes;

        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(mlex);
        ogmrContextRelease(mctx);
        EXPECT_EQ(pma.live, 0u);
    }

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* ROUND 6: All Round 3 Multi-Track Codex Audit Regressions (Tracks 1-4)     */
/* ========================================================================= */


TEST(RuntimeConformance, Round6_AllRound3AuditCounterexamples) {
    // 6.1 (T1-R3-M1): EXACT_SUBSTEP unequal inflow windows [0, 1] + [1/2, 1] coalesce on shared suffix -> exact dTau = 0.25!
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId cOut = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cd{sv("out"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cOut), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLifUp{m, 0u, 0.5, 0.0, 0u, nullptr};
        OgmrNodeDesc dLifDn{m, 0u, 1.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m, cOut, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId in0 = 0, in1 = 0, lifUp = 0, lifDn = 0, out4 = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &in0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &in1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLifUp, &lifUp), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLifDn, &lifDn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &out4), OGMR_STATUS_OK);
        // Direct [0,1] into lifDn + delayed [0.5,1] from lifUp through finite pipe (bw=1, draining 0.5 over dt=0.5 -> rate 1!)
        OgmrChannelDesc e0{in0, lifDn, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{in1, lifUp, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{lifUp, lifDn, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        OgmrChannelDesc e3{lifDn, out4, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct WinW { std::vector<double> dts; double absorbed = 0.0; } ww;
        OgmrAdapter adp{};
        adp.userdata = &ww;
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 1.0 : kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<WinW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 1.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                w->dts.push_back(info->dTau);
                w->absorbed += info->budget;
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        ASSERT_EQ(ww.dts.size(), 1u);
        EXPECT_NEAR(ww.dts[0], 0.25, 1e-12); // Crossing at t = 0.75 -> remDt = 0.25!
        EXPECT_NEAR(ww.absorbed, 1.0, kTol);
        EXPECT_NEAR(run->nodeAcc[3].toDouble(), 0.5, kTol); // Residual [0.75, 1.0] at combined rate 2 -> 0.5!
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // 6.2 (T1-R3-M2): Positive gain=1.0 on a zero-budget OUT step (W_flow = 1) MUST still tag zeroRejected & break REST/FLOW cycle!
    {
        OgmrContextDesc cd{nullptr, 64u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId cA = 0, cB = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cdA{sv("A"), m, 0u, nullptr};
        OgmrConceptDesc cdB{sv("B"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdA, &cA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdB, &cB), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{m, cA, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dB{m, cB, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nA = 0, nB = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nA, nB, OGMR_EXIT_KIND_REST, 1.0, kInf};
        OgmrChannelDesc e2{nB, nA, OGMR_EXIT_KIND_FLOW, 1.0, kInf}; // W_flow = 1 -> B budget == 0!
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct ZeroBudW { OgmrConceptId cB; double unh = 0.0; int bSteps = 0; int diags = 0; } zbw{cB};
        OgmrAdapter adp{};
        adp.userdata = &zbw;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<ZeroBudW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 1.0;
            }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                w->unh += info->budget;
                return 0.0;
            }
            if (info->conceptId == w->cB) {
                ++w->bSteps;
                EXPECT_EQ(info->budget, 0.0);
                const char hit = 'H';
                EXPECT_EQ(ogmrStepContextAddMatch(sctx, OgmrBytesView{&hit, 1}, 1.0), OGMR_STATUS_OK);
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.onDiagnostic = [](void* ud, const OgmrDiagnostic*) { ++static_cast<ZeroBudW*>(ud)->diags; };

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(zbw.unh, 1.0, kTol);
        EXPECT_GT(zbw.bSteps, 0);
        EXPECT_EQ(zbw.diags, 0);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // 6.3 (T3-R3-1, T4-R4-M2): Isolate conversion loss (2^-104) from router loss (2^-53).
    for (bool routerOnly : {false, true}) {
        OgmrContextDesc cd{nullptr, 64u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("a"), &mA), OGMR_STATUS_OK);
        const double rUp = 1.0 + std::ldexp(1.0, -52);
        const double rDn = 1.0 - std::ldexp(1.0, -52);
        if (routerOnly) {
            mB = mA;
        } else {
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("b"), &mB), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, rUp, 0.0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mA, rDn, 0.0), OGMR_STATUS_OK);
        }
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dA{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dB{mB, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dB, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{n2, n1, OGMR_EXIT_KIND_NONE, routerOnly ? (1.0 - std::ldexp(1.0, -53)) : 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        int spills = 0;
        OgmrAdapter adp{};
        adp.userdata = &spills;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 1.0;
            }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) ++*static_cast<int*>(ud);
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);

        // Measure exact cycling token magnitude on measure A across consecutive ticks: MUST strictly decrease!
        ogmr::detail::ExactScalar prevAmt(1.0);
        for (int tick = 0; tick < 3; ++tick) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            ASSERT_GE(run->pendingTokens.size(), 1u);
            // Find the cycling token (targetNode == 1 or 2)
            ogmr::detail::ExactScalar normAmt;
            bool foundCycleTok = false;
            for (const auto& tk : run->pendingTokens) {
                if (tk.targetNode == 1u || tk.targetNode == 2u) {
                    normAmt = tk.amount;
                    if (tk.measureIdx == 1u) {
                        const auto rA = ogmr::detail::ExactPosRat::div(
                            tk.amount.toExactPosRat(run->alloc),
                            ogmr::detail::ExactPosRat::fromPositiveDouble(run->alloc, rUp));
                        normAmt = ogmr::detail::ExactScalar::fromExactPosRatFloor(rA);
                    }
                    foundCycleTok = true;
                    break;
                }
            }
            ASSERT_TRUE(foundCycleTok);
            EXPECT_LT(normAmt.cmp(prevAmt), 0)
                << "Near-unit cycle failed to strictly contract at tick=" << tick << " routerOnly=" << routerOnly;
            if (routerOnly) {
                // Each pass spills once. For n >= 2, the exact (1-e)^n is strictly
                // above 1-n*e, where repeated binary64 multiplication would land.
                ASSERT_GT(spills, 1);
                const double linear = 1.0 - std::ldexp(static_cast<double>(spills), -53);
                EXPECT_GT(normAmt.cmp(linear), 0);
                EXPECT_EQ(normAmt.toDouble(), linear);
            } else {
                EXPECT_EQ(normAmt.toDouble(), 1.0);
            }
            prevAmt = normAmt;
        }
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // 6.4 (T3-R3-2): mergeLoci with normal boundary weights [2^-1022, 2^1023] MUST NOT rescale!
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0, mM = 0; OgmrConceptId cOut = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("a"), &mA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("b"), &mB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &mM), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mM, 1.0, 0.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mB, mM, 1.0, 0.0), OGMR_STATUS_OK);
        OgmrConceptDesc cd{sv("out"), mM, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cOut), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dA{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dB{mB, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{mM, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{mM, cOut, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nA = 0, nB = 0, nR = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nA, nR, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nB, nR, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{nR, nOut, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        const double kLo = std::ldexp(1.0, -1022);
        const double kHi = std::ldexp(1.0, 1023);
        struct MergeW { int inN = 0; std::vector<double> seen; double lo; double hi; } mw{0, {}, kLo, kHi};
        OgmrAdapter adp{};
        adp.userdata = &mw;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<MergeW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return (++w->inN == 1) ? w->lo : w->hi;
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink) -> OgmrBool {
            auto* w = static_cast<MergeW*>(ud);
            for (uint32_t i = 0; i < count; ++i) w->seen.push_back(entries[i].weight);
            return OGMR_FALSE;
        };
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        ASSERT_EQ(mw.seen.size(), 2u);
        std::sort(mw.seen.begin(), mw.seen.end());
        EXPECT_EQ(mw.seen[0], kLo);
        EXPECT_EQ(mw.seen[1], kHi);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // 6.5 (T3-R3-3): EXACT_SUBSTEP LIF crossing with amt2 == 0 (remAfter = 0.0) under OOM sweep MUST keep dTau == 0.0 (never 1.0)!
    {
        bool sawPreOpenOom = false, sawPostOpenOom = false;
        // The fault-free pass determines the exact number of allocation sites.
        size_t stepOps = 0;
        for (size_t faultDelta = 0; faultDelta <= stepOps; ++faultDelta) {
            SCOPED_TRACE(faultDelta);
            AuditAllocator fa;
            OgmrAllocator vt = fa.vtable();
            OgmrContextDesc cd{&vt, 0u, 0.0};
            OgmrContext fctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cd, &fctx), OGMR_STATUS_OK);
            OgmrLexiconBuilder flb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(fctx, &flb), OGMR_STATUS_OK);
            OgmrMeasureId fm = 0; OgmrConceptId fc = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(flb, sv("m"), &fm), OGMR_STATUS_OK);
            OgmrConceptDesc fcd{sv("out"), fm, 0u, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(flb, &fcd, &fc), OGMR_STATUS_OK);
            OgmrLexicon flex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(flb, &flex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(flb);

            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(flex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc dIn{fm, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dLif{fm, 0u, 1.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{fm, fc, 0.0, 0.0, 0u, nullptr};
            OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            // Force post-open settlement allocation even though the pulse is fully absorbed.
            OgmrNodeId rest = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &rest), OGMR_STATUS_OK);
            OgmrChannelDesc eRest{nOut, rest, OGMR_EXIT_KIND_REST, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eRest), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            struct ExactAmtW { bool outOpened = false; std::vector<double> outDts; double absorbed = 0.0; } eaw;
            OgmrAdapter adp{};
            adp.userdata = &eaw;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    static_cast<ExactAmtW*>(ud)->outOpened = true;
                }
                return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 1.0 : kInf; // amt == theta == 1.0 -> amt2 == 0, remAfter == 0!
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* w = static_cast<ExactAmtW*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    return 1.0;
                }
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    w->outDts.push_back(info->dTau);
                    w->absorbed += info->budget;
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);

            const size_t before = fa.ops;
            if (faultDelta != 0) fa.failAt = before + faultDelta - 1;
            const OgmrStatus st1 = ogmrRunStep(run, 1.0);
            fa.failAt = std::numeric_limits<size_t>::max();
            if (faultDelta == 0) {
                ASSERT_EQ(st1, OGMR_STATUS_OK);
                stepOps = fa.ops - before;
            } else {
                ASSERT_EQ(st1, OGMR_STATUS_OUT_OF_MEMORY);
                if (eaw.outOpened) sawPostOpenOom = true;
                else sawPreOpenOom = true;
                ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            }
            assertLedgerBalanced(run);
            EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            EXPECT_NEAR(eaw.absorbed, 1.0, kTol);
            ASSERT_EQ(eaw.outDts.size(), 1u);
            EXPECT_EQ(eaw.outDts[0], 0.0);
            EXPECT_TRUE(run->isLedgerBalanced(0.0));
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
            ogmrLexiconRelease(flex);
            ogmrContextRelease(fctx);
            EXPECT_EQ(fa.live, 0u);
        }
        EXPECT_TRUE(sawPreOpenOom);
        EXPECT_TRUE(sawPostOpenOom);
    }

    // 6.6 (T3-R3-4 & T2-R3-2): Cumulative 2^1023 * 2^255 = 2^1278 added twice (2^1279) stays finite & exact;
    //     near-cap rational < 2^2175 NEVER rounds up to overflow or cap!
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0; OgmrConceptId cOut = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("a"), &mA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("b"), &mB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mA, mB, std::ldexp(1.0, 255), 0.0), OGMR_STATUS_OK);
        OgmrConceptDesc cd{sv("out"), mB, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cOut), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{mB, cOut, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct BigSumW { int inSteps = 0; OgmrChannel outCh = nullptr; int sinkCalls = 0; } bsw;
        OgmrAdapter adp{};
        adp.userdata = &bsw;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) {
                static_cast<BigSumW*>(ud)->outCh = info->channel;
                return 0.0; // dormant escrow!
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<BigSumW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++w->inSteps;
                if (w->inSteps <= 2) return std::ldexp(1.0, 1023);
                (void)ogmrStepContextClose(sctx);
                return 0.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                (void)ogmrStepContextClose(sctx);
                return 0.0;
            }
            ++w->sinkCalls;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        ASSERT_EQ(run->outChannels.size(), 1u);
        ASSERT_TRUE(run->outChannels[0].q.isFinite());
        EXPECT_EQ(run->outChannels[0].q.cmp(ogmr::detail::ExactScalar::fromPow2(1279)), 0);
        assertLedgerBalanced(run);
        ASSERT_NE(bsw.outCh, nullptr);
        ASSERT_EQ(ogmrChannelWake(bsw.outCh), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        // Carryover unhandled channel MUST remain finite (exact 2^1279 - DBL_MAX, never +INFINITY!)
        ASSERT_FALSE(run->unhandledChs.empty());
        EXPECT_TRUE(run->unhandledChs[0].pendingAmt.isFinite());
        EXPECT_GT(bsw.sinkCalls, 0);

        // T2-R3-2: exact rational strictly < 2^kConvHeadroomExp2 whose 53-bit RNE rounds up to 2^kConvHeadroomExp2
        {
            const ogmr::detail::AllocState alloc{};
            const int capE = ogmr::detail::ExactScalar::kConvHeadroomExp2;
            // (2^54 - 1) * 2^(capE - 54) = 2^capE * (1 - 2^-54) < 2^capE
            ogmr::detail::ExactPosRat nearCap(
                ogmr::detail::BigUint::fromU64(alloc, (1ull << 54) - 1ull),
                ogmr::detail::BigUint::fromU64(alloc, 1ull),
                static_cast<int64_t>(capE) - 54ll);
            const auto capScalar = ogmr::detail::ExactScalar::fromPow2(capE);
            const auto rneVal = ogmr::detail::ExactScalar::fromExactPosRatRne(nearCap, capE);
            const auto flrVal = ogmr::detail::ExactScalar::fromExactPosRatFloor(nearCap, capE);
            EXPECT_TRUE(rneVal.isFinite());
            EXPECT_TRUE(flrVal.isFinite());
            EXPECT_LT(rneVal.cmp(capScalar), 0);
            EXPECT_LT(flrVal.cmp(capScalar), 0);
        }

        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // 6.7 (T2-R3-3): ScaledPos::expNeg covers full expanded Kulisch range [0, 2400], and extreme LIF decay survives accurately!
    {
        const auto e1650 = ogmr::detail::ScaledPos::expNeg(1650.0);
        const auto e2350 = ogmr::detail::ScaledPos::expNeg(2350.0);
        const auto e2401 = ogmr::detail::ScaledPos::expNeg(2401.0);
        EXPECT_FALSE(e1650.isZero());
        EXPECT_FALSE(e1650.isInf);
        EXPECT_EQ(e1650.exp2, -2380ll); // -1650 / ln(2) = -2380.446 -> exp2 in [0.5, 1) is -2380
        EXPECT_FALSE(e2350.isZero());
        EXPECT_FALSE(e2350.isInf);
        EXPECT_TRUE(e2401.isZero());

        // End-to-end LIF decay: curA = 2^1020, theta = 2^1022, gamma = 1400, dt = 1 -> survivor ≈ 2^1020 * exp(-1400) ≈ 2^-999.77 > 0!
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, std::ldexp(1.0, 1022), 1400.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nLif = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        int inCalls = 0;
        OgmrAdapter adp{};
        adp.userdata = &inCalls;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (++(*static_cast<int*>(ud)) == 1) return std::ldexp(1.0, 1020);
                // Keep IN open so upstreamLiveFor(nLif) stays true and quantumEpsilon doesn't flush the survivor!
                return 0.0;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK); // Inject 2^1020 at dt=0 (zero decay!)
        ASSERT_EQ(run->nodeAcc[1].cmp(std::ldexp(1.0, 1020)), 0);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK); // Decay by exp(-1400) -> ≈ 2^-999.77 > 0!
        assertLedgerBalanced(run);
        EXPECT_TRUE(run->nodeAcc[1].isPositive());
        // Exact true mathematical value of 2^1020 * exp(-1400) = exp(2020*ln(2) - 1400) * 2^-1000:
        // Cody-Waite split preserves all 53 bits (naive -1400 + 2020*log(2) loses 11 bits to cancellation!)
        const double expectedSurvivor =
            std::ldexp(std::exp(0.15730473108952502280888), -1000);
        EXPECT_NEAR(run->nodeAcc[1].toDouble(), expectedSurvivor, std::ldexp(1.0, -1048));
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // 6.8 (T2-R3-1): checkedMulSize & checkedAddSize throw std::bad_alloc on wrap!
    {
        const size_t kMaxSz = (std::numeric_limits<size_t>::max)();
        const size_t kHalfBits = size_t{1} << (sizeof(size_t) * 4u);
        EXPECT_THROW((void)ogmr::detail::checkedMulSize(kMaxSz, 2u), std::bad_alloc);
        EXPECT_THROW((void)ogmr::detail::checkedMulSize(kHalfBits, kHalfBits), std::bad_alloc);
        EXPECT_THROW((void)ogmr::detail::checkedAddSize(kMaxSz, 1u), std::bad_alloc);
        EXPECT_EQ(ogmr::detail::checkedMulSize(0u, kMaxSz), 0u);
        EXPECT_EQ(ogmr::detail::checkedMulSize(123u, 456u), 56088u);
        EXPECT_EQ(ogmr::detail::checkedAddSize(100u, 200u), 300u);
    }

    // 6.9 (T1-R3-L1 & T1-R3-M3): Structural Rule 1 rejects unroutable cross-measure edges cleanly,
    //     and cyclic supply-capacity policy iteration converges to an exact verified fixed point!
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m0 = 0, m1 = 0; OgmrConceptId cOut = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m1"), &m1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m0, 10.0, 0.0), OGMR_STATUS_OK);
        OgmrConceptDesc cdOut{sv("out"), m0, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdOut, &cOut), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        // (a) Unroutable cross-measure edge m0 -> m1 rejected cleanly by Structural Rule 1
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc d0{m0, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc d1{m1, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeId nIn = 0, n0 = 0, n1 = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            OgmrChannelDesc eIn{nIn, n0, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e01{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e10{n1, n0, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e01), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e10), OGMR_STATUS_OK);
            OgmrGraph gBad = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &gBad), OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(gBad, nullptr);
            ogmrPatternBuilderRelease(pb);
        }

        // (b) T1-R3-M3: 2-node cyclic router SCC with finite external supply + bottleneck edge -> exact fixed-point topoB!
        //     in0 --(1, B=10)--> rA --(0.5, B=2)--> rB --(0.5, B=inf)--> rA, rA --(0.5, B=inf)--> out
        //     Wait: rA receives min(10, inf) + 0.5*sB; rB receives min(2, 0.5*sA).
        //     At fixed point: sB = 2 -> sA = 10 + 0.5*2 = 11 -> 0.5*sA = 5.5 >= 2 (consistent!) -> topoB(out) = 0.5*11 = 5.5!
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{m0, cOut, 0.0, 0.0, 0u, nullptr};
            OgmrNodeId nIn = 0, rA = 0, rB = 0, nOut = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &rA), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &rB), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc eIn{nIn, rA, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
            OgmrChannelDesc eAB{rA, rB, OGMR_EXIT_KIND_NONE, 0.5, 2.0};
            OgmrChannelDesc eBA{rB, rA, OGMR_EXIT_KIND_NONE, 0.5, kInf};
            OgmrChannelDesc eAO{rA, nOut, OGMR_EXIT_KIND_NONE, 0.5, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eAB), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eBA), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eAO), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            double seenOutTopoB = -1.0;
            OgmrAdapter adp{};
            adp.userdata = &seenOutTopoB;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    *static_cast<double*>(ud) = info->topologyBandwidth;
                }
                return kInf;
            };
            adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    return 1.0;
                }
                return info->budget;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_NEAR(seenOutTopoB, 5.5, 1e-12);
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
        }

        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }
}
} // namespace
