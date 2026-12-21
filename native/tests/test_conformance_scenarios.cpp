#include "conformance_harness.hpp"

namespace {

using namespace ogmr::test;
/* ========================================================================= */
/* SCENARIO 1: WetSensor + HeatResist + Nova + Multi-Hop APSP                */
/* ========================================================================= */

struct Ex1Rig {
    OgmrContext ctx = nullptr;
    OgmrLexicon lex = nullptr;
    OgmrGraph graph = nullptr;
    OgmrMeasureId mMana = 0, mFire = 0, mIce = 0;
    OgmrConceptId cSensor = 0, cShock = 0, cHeat = 0, cNova = 0;

    Ex1Rig() {
        EXPECT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("ice"), &mIce), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, mMana, mIce, 0.8, 0.1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, mMana, mFire, 0.8, 0.1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, mFire, mMana, 0.5, 0.3), OGMR_STATUS_OK);

        OgmrConceptDesc c0{sv("sensor_wet"), mMana, 0u, nullptr};
        OgmrConceptDesc c1{sv("shock"), mIce, 0u, nullptr};
        OgmrConceptDesc c2{sv("heat"), mFire, 0u, nullptr};
        OgmrConceptDesc c3{sv("nova"), mIce, 0u, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &c0, &cSensor), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &c1, &cShock), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &c2, &cHeat), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &c3, &cNova), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nSen = 0, nSh = 0, nHt = 0, nNv = 0;
        OgmrNodeDesc dIn{mMana, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dSen{0u, cSensor, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dSh{0u, cShock, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dHt{0u, cHeat, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dNv{0u, cNova, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dSen, &nSen), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dSh, &nSh), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dHt, &nHt), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &dNv, &nNv), OGMR_STATUS_OK);

        OgmrChannelDesc e0{nIn, nSen, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nSen, nSh, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc e2{nSen, nHt, OGMR_EXIT_KIND_REST, 1.0, kInf};
        OgmrChannelDesc e3{nHt, nNv, OGMR_EXIT_KIND_REST, 1.0, kInf};
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
    }

    ~Ex1Rig() {
        ogmrGraphRelease(graph);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }
};

struct Ex1World {
    const Ex1Rig* rig = nullptr;
    double inB = kInf;
    double sensorB = kInf;
    double downB = kInf;
    bool discretePulse = true;
    double shockDmg = 0, heatDmg = 0, novaDmg = 0;
    double unhMana = 0, unhFire = 0, unhIce = 0;
    double shockRemainder = 0;
    uint32_t shockRemCount = 0, unhCloses = 0;
    std::vector<OgmrMeasureId> unhCloseOrder{};
    uint32_t sensorOpens = 0, shockOpens = 0, heatOpens = 0, novaOpens = 0, unhOpens = 0;
};

OgmrAdapter makeEx1Adapter(Ex1World* w) {
    OgmrAdapter adp{};
    adp.userdata = w;
    adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
        auto* w = static_cast<Ex1World*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return w->inB;
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            ++w->unhOpens;
            return kInf;
        }
        if (info->conceptId == w->rig->cSensor) { ++w->sensorOpens; return w->sensorB; }
        if (info->conceptId == w->rig->cShock)  { ++w->shockOpens;  return w->downB; }
        if (info->conceptId == w->rig->cHeat)   { ++w->heatOpens;   return w->downB; }
        if (info->conceptId == w->rig->cNova)   { ++w->novaOpens;   return w->downB; }
        return w->downB;
    };
    adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        auto* w = static_cast<Ex1World*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            if (w->discretePulse) {
                (void)ogmrStepContextClose(sctx);
                return 100.0;
            }
            return info->budget;
        }
        if (info->conceptId == w->rig->cSensor) {
            std::string hit = "wet_target";
            (void)ogmrStepContextAddMatch(sctx, bvStr(hit), 0.7);
            return 0.0;
        }
        if (info->conceptId == w->rig->cShock) {
            w->shockDmg += info->budget;
            return info->budget;
        }
        if (info->conceptId == w->rig->cHeat) {
            double abs = std::min(info->budget, 14.0);
            w->heatDmg += abs;
            return abs;
        }
        if (info->conceptId == w->rig->cNova) {
            double abs = std::min(info->budget, 3.0);
            w->novaDmg += abs;
            return abs;
        }
        // OUT(NONE)
        if (info->measureId == w->rig->mMana) w->unhMana += info->budget;
        else if (info->measureId == w->rig->mFire) w->unhFire += info->budget;
        else {
            w->unhIce += info->budget;
            if (info->budget < 1e-14) {
                ++w->shockRemCount;
                w->shockRemainder += info->budget;
            }
        }
        return 0.0;
    };
    adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
        auto& s = *static_cast<Ex1World*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == OGMR_CONCEPT_ID_NONE) {
            ++s.unhCloses;
            s.unhCloseOrder.push_back(info->measureId);
            if (s.discretePulse) EXPECT_EQ(info->reason, OGMR_CLOSE_REASON_DEPLETED);
        }
    };
    return adp;
}

TEST(RuntimeConformance, Ex1_DiamondDiscreteContinuousThrottledAndDt0) {
    Ex1Rig rig;

    // 1A: Discrete B=inf == B=1e6 exact parity with Lean oracle
    auto runDisc = [&](double b) {
        Ex1World w{&rig, kInf, b, b, true};
        OgmrAdapter adp = makeEx1Adapter(&w);
        OgmrRun run = nullptr;
        EXPECT_EQ(ogmrRunCreate(rig.graph, &adp, nullptr, &run), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        EXPECT_TRUE(run->isLedgerBalanced(0.0));
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(run->physicalHeld(0), 0.0, kTol);
        EXPECT_NEAR(run->physicalHeld(1), 0.0, kTol);
        EXPECT_NEAR(run->physicalHeld(2), 0.0, kTol);
        ogmrRunRelease(run);
        return w;
    };

    Ex1World wInf = runDisc(kInf);
    Ex1World wBig = runDisc(1e6);
    ogmr::detail::ExactScalar shock;
    ogmr::detail::exactMulDouble(ogmr::detail::exactDoubleProduct(100.0, 0.8), 0.7, shock);
    shock.sub(std::nextafter(56.0, 0.0));
    const double expectedShockRem = shock.toDouble();
    for (const Ex1World* p : {&wInf, &wBig}) {
        // The exact product lies just below 56. Shock spills the ABI remainder.
        EXPECT_EQ(p->shockDmg, std::nextafter(56.0, 0.0));
        EXPECT_EQ(p->shockRemainder, expectedShockRem);
        EXPECT_EQ(p->shockRemCount, 1u);
        EXPECT_NEAR(p->heatDmg, 14.0, kTol);
        EXPECT_NEAR(p->novaDmg, 3.0, kTol);
        EXPECT_NEAR(p->unhMana, 10.5, kTol);
        EXPECT_NEAR(p->unhFire, 3.0, kTol);
        EXPECT_NEAR(p->unhIce, 1.0, 1e-13);
        EXPECT_EQ(p->sensorOpens, 1u);
        EXPECT_EQ(p->shockOpens, 1u);
        EXPECT_EQ(p->heatOpens, 1u);
        EXPECT_EQ(p->novaOpens, 1u);
        EXPECT_EQ(p->unhOpens, 6u);
        EXPECT_EQ(p->unhCloses, 6u);
        EXPECT_EQ(p->unhCloseOrder, (std::vector<OgmrMeasureId>{
            rig.mMana, rig.mMana, rig.mIce, rig.mFire, rig.mMana, rig.mIce}));
    }

    // 1B: Continuous 2x0.5 single persistent channels
    {
        Ex1World w{&rig, 10.0, kInf, kInf, false};
        OgmrAdapter adp = makeEx1Adapter(&w);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(rig.graph, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 0.5), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        ASSERT_EQ(ogmrRunStep(run, 0.5), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_ACTIVE);
        EXPECT_EQ(w.sensorOpens, 1u);
        EXPECT_EQ(w.shockOpens, 1u);
        EXPECT_EQ(w.heatOpens, 1u);
        EXPECT_NEAR(w.shockDmg, 5.6, kTol);
        EXPECT_NEAR(w.heatDmg, 2.4, kTol);
        EXPECT_NEAR(w.unhMana, 1.0, kTol);
        ogmrRunRelease(run);
    }

    // 1C: Throttled sensor B=4 substep invariance (1x1 == 2x0.5 == 4x0.25 == [0.5, 0, 0.5])
    auto runThrot = [&](const std::vector<double>& dts) {
        Ex1World w{&rig, 10.0, 4.0, kInf, false};
        OgmrAdapter adp = makeEx1Adapter(&w);
        OgmrRun run = nullptr;
        EXPECT_EQ(ogmrRunCreate(rig.graph, &adp, nullptr, &run), OGMR_STATUS_OK);
        for (double dt : dts) {
            EXPECT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_NEAR(run->physicalHeld(0), 6.0, kTol);
        ogmrRunRelease(run);
        return w;
    };

    Ex1World t1 = runThrot({1.0});
    Ex1World t2 = runThrot({0.5, 0.5});
    Ex1World t4 = runThrot({0.25, 0.25, 0.25, 0.25});
    Ex1World tz = runThrot({0.5, 0.0, 0.5});
    for (const Ex1World* p : {&t1, &t2, &t4, &tz}) {
        EXPECT_EQ(p->sensorOpens, 1u);
        EXPECT_EQ(p->shockOpens, 1u);
        EXPECT_EQ(p->heatOpens, 1u);
        EXPECT_EQ(p->novaOpens, 0u);
        EXPECT_EQ(p->unhOpens, 2u);
        EXPECT_NEAR(p->shockDmg, 56.0 / 25.0, kTol);
        EXPECT_NEAR(p->heatDmg, 24.0 / 25.0, kTol);
        EXPECT_NEAR(p->novaDmg, 0.0, kTol);
        EXPECT_NEAR(p->unhMana, 0.4, kTol);
        EXPECT_NEAR(p->unhFire, 0.0, kTol);
        EXPECT_NEAR(p->unhIce, 0.0, kTol);
    }
}

/* ========================================================================= */
/* SCENARIO 2: Ballistic Fireball (2A Bare, 2B Pierce, 2C Self-Loop, 2B Max) */
/* ========================================================================= */

enum class BallTag : uint32_t { Flight = 0, Wall = 1, Enemy1 = 2, Enemy2 = 3, MaxRange = 4 };
struct BallLocus { double pos; double dist; BallTag tag; };
enum class Sc2Mode { Bare2A, Pierce2B, MaxRange2B, PartialThresh2B };

TEST(RuntimeConformance, Ex2_BallisticFireballAllVariants) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mFire = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
    OgmrRange ballRanges[2] = {{1.0, 100.0}, {1.0, 1000.0}};
    OgmrConceptDesc cdBall{sv("ballistic"), mFire, 2u, ballRanges};
    OgmrConceptDesc cdHeal{sv("heal_aura"), mFire, 0u, nullptr};
    OgmrConceptDesc cdBoom{sv("boom"), mFire, 0u, nullptr};
    OgmrConceptId cBall = 0, cHeal = 0, cBoom = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdBall, &cBall), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdHeal, &cHeal), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdBoom, &cBoom), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    struct PhysWorld {
        OgmrConceptId cBall, cHeal, cBoom;
        Sc2Mode mode;
        double propConsumed = 0, healTotal = 0, enemy1Dmg = 0, enemy2Dmg = 0;
        double selfDetDmg = 0, sparksTrail = 0, wallExplosion = 0;
        uint32_t boomCount = 0, ballClosed = 0, sparksOpens = 0, healAuraOpens = 0;
    };

    auto makeAdp = [](PhysWorld* w) {
        OgmrAdapter adp{};
        adp.userdata = w;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            auto* w = static_cast<PhysWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return kInf;
            if (info->conceptId == w->cBall) return 10.0;
            if (info->conceptId == w->cHeal) { ++w->healAuraOpens; return kInf; }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                const auto* bl = static_cast<const BallLocus*>(info->locus.data);
                if (bl && bl->tag != BallTag::Wall) ++w->sparksOpens;
                return kInf;
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<PhysWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 100.0;
            }
            const auto* bl = static_cast<const BallLocus*>(info->locus.data);
            if (info->conceptId == w->cBall) {
                const double newPos = bl->pos + 20.0 * info->dTau;
                const double newDist = bl->dist + 20.0 * info->dTau;
                const double propRate = (w->mode == Sc2Mode::PartialThresh2B) ? 2.0 : 6.0;
                const double cons = propRate * info->dTau;
                w->propConsumed += cons;
                BallLocus locNew{newPos, newDist, BallTag::Flight};
                if (w->mode == Sc2Mode::Bare2A) {
                    if (newDist >= 30.0 - 1e-9) {
                        BallLocus hitLoc{30.0, 30.0, BallTag::Wall};
                        (void)ogmrStepContextSetLocus(sctx, OgmrBytesView{&hitLoc, sizeof(hitLoc)});
                        (void)ogmrStepContextAddMatch(sctx, OgmrBytesView{&hitLoc, sizeof(hitLoc)}, 1.0);
                        (void)ogmrStepContextClose(sctx);
                        return cons;
                    }
                    (void)ogmrStepContextSetLocus(sctx, OgmrBytesView{&locNew, sizeof(locNew)});
                    return cons;
                }
                if (w->mode == Sc2Mode::Pierce2B) {
                    if (std::fabs(newDist - 20.0) < 1e-9) {
                        BallLocus h1{20.0, 20.0, BallTag::Enemy1};
                        (void)ogmrStepContextSetLocus(sctx, OgmrBytesView{&locNew, sizeof(locNew)});
                        (void)ogmrStepContextAddMatch(sctx, OgmrBytesView{&h1, sizeof(h1)}, 0.4);
                        (void)ogmrStepContextClose(sctx);
                        return cons;
                    }
                    if (std::fabs(newDist - 40.0) < 1e-9) {
                        BallLocus h2{40.0, 40.0, BallTag::Enemy2};
                        (void)ogmrStepContextSetLocus(sctx, OgmrBytesView{&h2, sizeof(h2)});
                        (void)ogmrStepContextAddMatch(sctx, OgmrBytesView{&h2, sizeof(h2)}, 1.0);
                        (void)ogmrStepContextClose(sctx);
                        return cons;
                    }
                    (void)ogmrStepContextSetLocus(sctx, OgmrBytesView{&locNew, sizeof(locNew)});
                    return cons;
                }
                if (newDist >= 60.0 - 1e-9) {
                    BallLocus endLoc{60.0, 60.0, BallTag::MaxRange};
                    (void)ogmrStepContextSetLocus(sctx, OgmrBytesView{&endLoc, sizeof(endLoc)});
                    (void)ogmrStepContextClose(sctx);
                    return cons;
                }
                (void)ogmrStepContextSetLocus(sctx, OgmrBytesView{&locNew, sizeof(locNew)});
                return cons;
            }
            if (info->conceptId == w->cHeal) {
                w->healTotal += info->budget;
                return info->budget;
            }
            if (info->conceptId == w->cBoom) {
                ++w->boomCount;
                if (bl->tag == BallTag::Enemy1) w->enemy1Dmg += info->budget;
                else if (bl->tag == BallTag::Enemy2) w->enemy2Dmg += info->budget;
                else w->selfDetDmg += info->budget;
                return info->budget;
            }
            if (bl && bl->tag == BallTag::Wall) w->wallExplosion += info->budget;
            else w->sparksTrail += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            auto* w = static_cast<PhysWorld*>(ud);
            if (info->conceptId == w->cBall) ++w->ballClosed;
        };
        adp.mergeLoci = [](void*, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
            for (uint32_t i = 0; i < count; ++i) {
                const auto* bl = static_cast<const BallLocus*>(entries[i].locus.data);
                if (bl && bl->tag == BallTag::MaxRange) {
                    (void)ogmrLocusSinkWrite(sink, entries[i].locus);
                    return OGMR_TRUE;
                }
            }
            if (count > 0) (void)ogmrLocusSinkWrite(sink, entries[0].locus);
            return OGMR_TRUE;
        };
        return adp;
    };

    const double ballParams[2] = {20.0, 60.0};
    const BallLocus initLoc{0.0, 0.0, BallTag::Flight};
    const OgmrRunDesc rdesc{OgmrBytesView{&initLoc, sizeof(initLoc)}, 0u, OGMR_STEP_MODE_FIXED};

    // 2A: Bare fireball
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mFire, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cBall, 0.0, 0.0, 2u, ballParams};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        PhysWorld w{cBall, cHeal, cBoom, Sc2Mode::Bare2A};
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
        for (double dt : {0.0, 0.5, 0.5, 0.5}) {
            ASSERT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.ballClosed, 1u);
        EXPECT_EQ(w.sparksOpens, 1u);
        EXPECT_NEAR(w.propConsumed, 9.0, kTol);
        EXPECT_NEAR(w.sparksTrail, 4.0, kTol);
        EXPECT_NEAR(w.wallExplosion, 87.0, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 2B Pierce (5-node distinct second ballistic node matching Lean `graph2B_pierce`!)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0, n4 = 0;
        OgmrNodeDesc d0{mFire, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cBall, 0.0, 0.0, 2u, ballParams};
        OgmrNodeDesc d2{0u, cHeal, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d3{0u, cBoom, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d3, &n3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n4), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_FLOW, 0.4, kInf};
        OgmrChannelDesc e2{n1, n3, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc e3{n1, n4, OGMR_EXIT_KIND_REST, 1.0, kInf};
        OgmrChannelDesc e4{n4, n2, OGMR_EXIT_KIND_FLOW, 0.4, kInf};
        OgmrChannelDesc e5{n4, n3, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc e6{n4, n3, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e4), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e5), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e6), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        PhysWorld w{cBall, cHeal, cBoom, Sc2Mode::Pierce2B};
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
        for (double dt : {0.0, 0.5, 0.5, 0.5, 0.5}) {
            ASSERT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.ballClosed, 2u);
        EXPECT_NEAR(w.healTotal, 8.0, kTol);
        EXPECT_NEAR(w.propConsumed, 12.0, kTol);
        EXPECT_NEAR(w.enemy1Dmg, 36.0, kTol);
        EXPECT_NEAR(w.enemy2Dmg, 44.0, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 2C: Self-loop pierce (and 2B pierce yield identical exact results: 8 + 12 + 36 + 44 = 100)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
        OgmrNodeDesc d0{mFire, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cBall, 0.0, 0.0, 2u, ballParams};
        OgmrNodeDesc d2{0u, cHeal, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d3{0u, cBoom, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d3, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_FLOW, 0.4, kInf};
        OgmrChannelDesc e2{n1, n3, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc e3{n1, n1, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        PhysWorld w{cBall, cHeal, cBoom, Sc2Mode::Pierce2B};
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
        for (double dt : {0.0, 0.5, 0.5, 0.5, 0.5}) {
            ASSERT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(w.ballClosed, 2u);
        EXPECT_NEAR(w.healTotal, 8.0, kTol);
        EXPECT_NEAR(w.propConsumed, 12.0, kTol);
        EXPECT_NEAR(w.enemy1Dmg, 36.0, kTol);
        EXPECT_NEAR(w.enemy2Dmg, 44.0, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 2B MaxRange (theta=0) & PartialThreshold (theta=50, leak=0.5)
    auto run2B = [&](double theta, double leak, Sc2Mode mode, int steps) {
        OgmrPatternBuilder pb = nullptr;
        EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
        OgmrNodeDesc d0{mFire, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cBall, 0.0, 0.0, 2u, ballParams};
        OgmrNodeDesc d2{0u, cHeal, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d3{0u, cBoom, theta, leak, 0u, nullptr};
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d3, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_FLOW, 0.4, kInf};
        OgmrChannelDesc e2{n1, n3, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc e3{n1, n3, OGMR_EXIT_KIND_REST, 1.0, kInf};
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        PhysWorld w{cBall, cHeal, cBoom, mode};
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = nullptr;
        EXPECT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
        for (int i = 0; i < steps; ++i) {
            EXPECT_EQ(ogmrRunStep(run, 0.5), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        return w;
    };

    PhysWorld wMax = run2B(0.0, 0.0, Sc2Mode::MaxRange2B, 6);
    EXPECT_EQ(wMax.healAuraOpens, 1u);
    EXPECT_NEAR(wMax.healTotal, 12.0, kTol);
    EXPECT_NEAR(wMax.propConsumed, 18.0, kTol);
    EXPECT_NEAR(wMax.selfDetDmg, 70.0, kTol);

    PhysWorld wPartMid = run2B(50.0, 0.5, Sc2Mode::PartialThresh2B, 5);
    EXPECT_EQ(wPartMid.boomCount, 0u);
    PhysWorld wPartEnd = run2B(50.0, 0.5, Sc2Mode::PartialThresh2B, 6);
    EXPECT_EQ(wPartEnd.boomCount, 1u);
    EXPECT_NEAR(wPartEnd.selfDetDmg, 50.0, kTol);
    EXPECT_NEAR(wPartEnd.healTotal, 12.0, kTol);
    EXPECT_NEAR(wPartEnd.propConsumed, 6.0, kTol);

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* SCENARIO 3: Dormant Escrow (B_eff = 0) + Payload-Free ogmrChannelWake     */
/* ========================================================================= */

struct EscrowShares { double a; double b; double c; };

TEST(RuntimeConformance, Ex3_DormantEscrowDealCancelAndUnderfunded) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mGold = 0;
    OgmrConceptId cEsc = 0, cPay = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("gold"), &mGold), OGMR_STATUS_OK);
    OgmrConceptDesc cd0{sv("escrow"), mGold, 0u, nullptr};
    OgmrConceptDesc cd1{sv("pay"), mGold, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd0, &cEsc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd1, &cPay), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nA = 0, nB = 0, nPool = 0, nEsc = 0, nPay = 0;
    OgmrNodeDesc dIn{mGold, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dPool{mGold, 0u, 100.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dEsc{0u, cEsc, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dPay{0u, cPay, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dPool, &nPool), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dEsc, &nEsc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dPay, &nPay), OGMR_STATUS_OK);
    OgmrChannelDesc e0{nA, nPool, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{nB, nPool, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e2{nPool, nEsc, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e3{nEsc, nPay, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    enum class Action { None, Deal, Cancel };
    struct EconWorld {
        OgmrConceptId cEsc, cPay;
        double depA = 60.0, depB = 40.0;
        int seatIdx = 0;
        OgmrChannel chA = nullptr, chB = nullptr, escrowCh = nullptr;
        Action action = Action::None;
        double paidC = 0, refundA = 0, refundB = 0;
        uint32_t escrowSteps = 0, mergeCalls = 0;
    };

    auto runCase = [&](double dA, double dB, Action act) {
        EconWorld w{cEsc, cPay, dA, dB};
        OgmrAdapter adp{};
        adp.userdata = &w;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
            auto* w = static_cast<EconWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (w->seatIdx == 0) {
                    w->chA = info->channel;
                    EscrowShares sh{w->depA, 0.0, 0.0};
                    (void)ogmrOpenContextSetLocus(octx, OgmrBytesView{&sh, sizeof(sh)});
                } else {
                    w->chB = info->channel;
                    EscrowShares sh{0.0, w->depB, 0.0};
                    (void)ogmrOpenContextSetLocus(octx, OgmrBytesView{&sh, sizeof(sh)});
                }
                ++w->seatIdx;
                return kInf;
            }
            if (info->conceptId == w->cEsc) {
                w->escrowCh = info->channel;
                return 0.0; // dormant B_eff = 0
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<EconWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return (info->channel == w->chA) ? w->depA : w->depB;
            }
            if (info->conceptId == w->cEsc) {
                ++w->escrowSteps;
                if (w->action == Action::Deal) {
                    EscrowShares shC{0.0, 0.0, 100.0};
                    (void)ogmrStepContextAddMatch(sctx, OgmrBytesView{&shC, sizeof(shC)}, 1.0);
                    (void)ogmrStepContextClose(sctx);
                } else if (w->action == Action::Cancel) {
                    (void)ogmrStepContextClose(sctx);
                }
                return 0.0;
            }
            if (info->conceptId == w->cPay) {
                w->paidC += info->budget;
                return info->budget;
            }
            const auto* sh = static_cast<const EscrowShares*>(info->locus.data);
            if (sh) {
                const double tot = sh->a + sh->b;
                if (tot > 0.0) {
                    w->refundA += info->budget * (sh->a / tot);
                    w->refundB += info->budget * (sh->b / tot);
                }
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
            auto* w = static_cast<EconWorld*>(ud);
            ++w->mergeCalls;
            EscrowShares sum{0, 0, 0};
            for (uint32_t i = 0; i < count; ++i) {
                const auto* sh = static_cast<const EscrowShares*>(entries[i].locus.data);
                if (sh) { sum.a += sh->a; sum.b += sh->b; sum.c += sh->c; }
            }
            (void)ogmrLocusSinkWrite(sink, OgmrBytesView{&sum, sizeof(sum)});
            return OGMR_TRUE;
        };

        OgmrRun run = nullptr;
        EXPECT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        if (act != Action::None) {
            EXPECT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(w.escrowSteps, 0u);
            EXPECT_EQ(w.mergeCalls, 1u);
            EXPECT_NE(w.escrowCh, nullptr);
            w.action = act;
            EXPECT_EQ(ogmrChannelWake(w.escrowCh), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        ogmrRunRelease(run);
        return w;
    };

    auto wDeal = runCase(60.0, 40.0, Action::Deal);
    EXPECT_NEAR(wDeal.paidC, 100.0, kTol);
    EXPECT_NEAR(wDeal.refundA, 0.0, kTol);

    auto wCan = runCase(60.0, 40.0, Action::Cancel);
    EXPECT_NEAR(wCan.paidC, 0.0, kTol);
    EXPECT_NEAR(wCan.refundA, 60.0, kTol);
    EXPECT_NEAR(wCan.refundB, 40.0, kTol);

    auto wFail = runCase(60.0, 0.0, Action::None);
    EXPECT_NEAR(wFail.refundA, 60.0, kTol);
    EXPECT_NEAR(wFail.paidC, 0.0, kTol);

    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* SCENARIO 4: Charge Laser (topoB = 10, Keep-Alive, BUG-5, EXACT_SUBSTEP)   */
/* ========================================================================= */

TEST(RuntimeConformance, Ex4_ChargeLaserTopoBKeepAliveZeroThrashAndSubstep) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mFire = 0;
    OgmrConceptId cLaser = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("fire_laser"), mFire, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cLaser), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    auto buildLaserGraph = [&](double leak) {
        OgmrPatternBuilder pb = nullptr;
        EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mFire, 0u, 30.0, leak, 0u, nullptr};
        OgmrNodeDesc d1{0u, cLaser, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        return g;
    };

    struct LaserWorld {
        double inB = 15.0;
        bool silenced = false;
        OgmrChannel inCh = nullptr;
        double seenInTopoB = -1.0, seenLaserTopoB = -1.0;
        uint32_t laserOpens = 0;
        double laserEmitted = 0.0, leaked = 0.0;
    };

    auto makeAdp = [](LaserWorld* w) {
        OgmrAdapter adp{};
        adp.userdata = w;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            auto* w = static_cast<LaserWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                w->inCh = info->channel;
                w->seenInTopoB = info->topologyBandwidth;
                return w->inB;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                ++w->laserOpens;
                w->seenLaserTopoB = info->topologyBandwidth;
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<LaserWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (w->silenced) {
                    (void)ogmrStepContextClose(sctx);
                    return 0.0;
                }
                return info->budget;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                w->laserEmitted += info->budget;
                return info->budget;
            }
            w->leaked += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        return adp;
    };

    // 4A: Silenced keep-alive & topoB == 10
    OgmrGraph gLeaky = buildLaserGraph(0.1);
    {
        LaserWorld w;
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(gLeaky, &adp, nullptr, &run), OGMR_STATUS_OK);
        for (int i = 0; i < 3; ++i) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        w.silenced = true;
        ASSERT_EQ(ogmrChannelWake(w.inCh), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_ACTIVE);
        for (int i = 0; i < 3; ++i) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_NEAR(w.seenInTopoB, 10.0, kTol);
        EXPECT_NEAR(w.seenLaserTopoB, 10.0, kTol);
        EXPECT_EQ(w.laserOpens, 1u);
        EXPECT_NEAR(w.laserEmitted, 30.0, kTol);
        ogmrRunRelease(run);
    }

    // 4B: BUG-5 lossless empty/refill zero-thrash
    OgmrGraph gLossless = buildLaserGraph(0.0);
    {
        LaserWorld w;
        w.inB = 10.0;
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(gLossless, &adp, nullptr, &run), OGMR_STATUS_OK);
        for (int i = 0; i < 7; ++i) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_EQ(w.laserOpens, 1u);
        EXPECT_NEAR(w.laserEmitted, 50.0, kTol);
        EXPECT_NEAR(run->physicalHeld(0), 20.0, kTol);
        ogmrRunRelease(run);
    }

    // 4C: FIXED vs EXACT_SUBSTEP
    {
        LaserWorld wFix, wSub;
        OgmrAdapter adpFix = makeAdp(&wFix);
        OgmrAdapter adpSub = makeAdp(&wSub);
        OgmrRunDesc dFix{{nullptr, 0}, 0, OGMR_STEP_MODE_FIXED};
        OgmrRunDesc dSub{{nullptr, 0}, 0, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrRun rFix = nullptr, rSub = nullptr;
        ASSERT_EQ(ogmrRunCreate(gLeaky, &adpFix, &dFix, &rFix), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunCreate(gLeaky, &adpSub, &dSub, &rSub), OGMR_STATUS_OK);
        for (int i = 0; i < 3; ++i) {
            ASSERT_EQ(ogmrRunStep(rFix, 1.0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(rSub, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(rFix);
            assertLedgerBalanced(rSub);
        }
        EXPECT_NEAR(wFix.laserEmitted, 10.0, kTol);
        EXPECT_GT(wSub.laserEmitted, 0.0);
        EXPECT_LT(wSub.laserEmitted, 10.0);
        ogmrRunRelease(rFix);
        ogmrRunRelease(rSub);
    }

    ogmrGraphRelease(gLossless);
    ogmrGraphRelease(gLeaky);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* SCENARIO 5: Contractive Feedback Echo Loop + Dead-State Flush             */
/* ========================================================================= */

TEST(RuntimeConformance, Ex5_EchoFeedbackAndDeadStateFlush) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0;
    OgmrConceptId cPulse = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("pulse"), mMana, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cPulse), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nA = 0, nPulse = 0, nB = 0;
    OgmrNodeDesc dR{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dPulse{0u, cPulse, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dLif{mMana, 0u, 10.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dPulse, &nPulse), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nB), OGMR_STATUS_OK);
    OgmrChannelDesc e0{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{nA, nPulse, OGMR_EXIT_KIND_NONE, 0.5, kInf};
    OgmrChannelDesc e2{nA, nB, OGMR_EXIT_KIND_NONE, 0.5, 20.0};
    OgmrChannelDesc e3{nB, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct EchoWorld { std::vector<double> pulses; double flushed = 0.0; } w;
    OgmrAdapter adp{};
    adp.userdata = &w;
    adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
    adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        auto* w = static_cast<EchoWorld*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            (void)ogmrStepContextClose(sctx);
            return 100.0;
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            w->pulses.push_back(info->budget);
            return info->budget;
        }
        w->flushed += info->budget;
        return 0.0;
    };
    adp.closeChannel = [](void*, const OgmrChannelClose*) {};

    OgmrRun run = nullptr;
    ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
    assertLedgerBalanced(run);
    for (int i = 0; i < 10; ++i) {
        if (ogmrRunGetState(run) == OGMR_RUN_STATE_ACTIVE) {
            ASSERT_EQ(ogmrRunStep(run, 0.5), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
    }
    EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
    const std::vector<double> expected = {50, 5, 5, 5, 5, 5, 5, 5, 5, 5};
    ASSERT_EQ(w.pulses.size(), expected.size());
    for (size_t i = 0; i < expected.size(); ++i) {
        EXPECT_NEAR(w.pulses[i], expected[i], kTol);
    }
    EXPECT_NEAR(w.flushed, 5.0, kTol);
    EXPECT_NEAR(run->physicalHeld(0), 0.0, kTol);

    ogmrRunRelease(run);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* SCENARIO 6: Reversible Shield (Expiry / Shatter dt=0 & dt=1 / Cancel)     */
/* ========================================================================= */

TEST(RuntimeConformance, Ex6_ReversibleShieldAllOutcomes) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0;
    OgmrConceptId cShield = 0, cRecoil = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    OgmrConceptDesc cd0{sv("arcane_shield"), mMana, 0u, nullptr};
    OgmrConceptDesc cd1{sv("shatter_nova"), mMana, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd0, &cShield), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd1, &cRecoil), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
    OgmrNodeDesc d0{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, cShield, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d2{0u, cRecoil, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
    OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_REST, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct ShieldWorld {
        OgmrConceptId cShield, cRecoil;
        bool shieldActive = false, shattered = false;
        OgmrChannel shieldCh = nullptr;
        double upkeep = 0.0, recoil = 0.0;
        std::vector<OgmrCloseReason> reasons{};
    };

    auto makeAdp = [](ShieldWorld* w) {
        OgmrAdapter adp{};
        adp.userdata = w;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            auto* w = static_cast<ShieldWorld*>(ud);
            if (info->conceptId == w->cShield) {
                w->shieldActive = true;
                w->shieldCh = info->channel;
                return 10.0;
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<ShieldWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 50.0;
            }
            if (info->conceptId == w->cShield) {
                if (w->shattered) {
                    (void)ogmrStepContextClose(sctx);
                    return 0.0;
                }
                w->upkeep += info->budget;
                return info->budget;
            }
            if (info->conceptId == w->cRecoil) {
                w->recoil += info->budget;
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            auto* w = static_cast<ShieldWorld*>(ud);
            if (info->conceptId == w->cShield) {
                w->shieldActive = false;
                w->reasons.push_back(info->reason);
            }
        };
        return adp;
    };

    auto runToT2 = [&](ShieldWorld& w, OgmrAdapter& adp) {
        OgmrRun run = nullptr;
        EXPECT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        for (double dt : {0.0, 1.0, 1.0}) {
            EXPECT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_TRUE(w.shieldActive);
        EXPECT_NEAR(w.upkeep, 20.0, kTol);
        return run;
    };

    // 1. Natural expiry
    {
        ShieldWorld w{cShield, cRecoil};
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = runToT2(w, adp);
        for (int i = 0; i < 3; ++i) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_FALSE(w.shieldActive);
        EXPECT_NEAR(w.upkeep, 50.0, kTol);
        EXPECT_NEAR(w.recoil, 0.0, kTol);
        ASSERT_EQ(w.reasons.size(), 1u);
        EXPECT_EQ(w.reasons[0], OGMR_CLOSE_REASON_DEPLETED);
        ogmrRunRelease(run);
    }

    // 2 & 3. External shatter via Wake at dt=0 and dt=1
    for (double wakeDt : {0.0, 1.0}) {
        ShieldWorld w{cShield, cRecoil};
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = runToT2(w, adp);
        w.shattered = true;
        ASSERT_EQ(ogmrChannelWake(w.shieldCh), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, wakeDt), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_FALSE(w.shieldActive);
        EXPECT_NEAR(w.upkeep, 20.0, kTol);
        EXPECT_NEAR(w.recoil, 30.0, kTol);
        ASSERT_EQ(w.reasons.size(), 1u);
        EXPECT_EQ(w.reasons[0], OGMR_CLOSE_REASON_BY_WORLD);
        ogmrRunRelease(run);
    }

    // 4. Explicit Cancel (zero recoil, CANCELLED)
    {
        ShieldWorld w{cShield, cRecoil};
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = runToT2(w, adp);
        ASSERT_EQ(ogmrRunCancel(run), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_CANCELLED);
        EXPECT_FALSE(w.shieldActive);
        EXPECT_NEAR(w.upkeep, 20.0, kTol);
        EXPECT_NEAR(w.recoil, 0.0, kTol);
        ASSERT_EQ(w.reasons.size(), 1u);
        EXPECT_EQ(w.reasons[0], OGMR_CLOSE_REASON_CANCELLED);
        ogmrRunRelease(run);
    }

    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* SCENARIO 7: Coincidence Gate + Anti-Spam Leak + Stagger Window            */
/* ========================================================================= */

TEST(RuntimeConformance, Ex7_CoincidenceGateAndAntiSpam) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mSp = 0, mLf = 0, mRit = 0;
    OgmrConceptId cSum = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("spirit"), &mSp), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("lifespan"), &mLf), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("ritual"), &mRit), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mSp, mRit, 1.0, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mLf, mRit, 50.0, 0.0), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("summon"), mRit, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cSum), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
    OgmrNodeDesc d0{mSp, 0u, 50.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{mLf, 0u, 1.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d2{0u, cSum, 90.0, 0.5, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
    OgmrChannelDesc e0{n0, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct RitWorld {
        OgmrMeasureId mSp, mLf;
        bool supplyLife = false;
        bool staggerMode = false;
        bool fireLife = false;
        uint32_t summonCount = 0;
        double summonEnergy = 0.0;
        std::string tags{};
    };

    auto makeAdp = [](RitWorld* w) {
        OgmrAdapter adp{};
        adp.userdata = w;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            auto* w = static_cast<RitWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (w->staggerMode) return kInf;
                return (info->measureId == w->mSp) ? 10.0 : 0.2;
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<RitWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (w->staggerMode) {
                    if (info->measureId == w->mSp) {
                        std::string s = "spirit";
                        (void)ogmrStepContextSetLocus(sctx, bvStr(s));
                        (void)ogmrStepContextClose(sctx);
                        return 50.0;
                    }
                    if (info->measureId == w->mLf && w->fireLife) {
                        std::string s = "lifespan";
                        (void)ogmrStepContextSetLocus(sctx, bvStr(s));
                        (void)ogmrStepContextClose(sctx);
                        return 1.0;
                    }
                    return 0.0;
                }
                if (info->measureId == w->mSp) {
                    std::string s = "spirit";
                    (void)ogmrStepContextSetLocus(sctx, bvStr(s));
                    return info->budget;
                }
                if (info->measureId == w->mLf && w->supplyLife) {
                    std::string s = "lifespan";
                    (void)ogmrStepContextSetLocus(sctx, bvStr(s));
                    return info->budget;
                }
                return 0.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                ++w->summonCount;
                w->summonEnergy += info->budget;
                w->tags = strFromView(info->locus);
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.mergeLoci = [](void*, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
            std::string merged;
            for (uint32_t i = 0; i < count; ++i) {
                std::string s = strFromView(entries[i].locus);
                if (!s.empty() && merged.find(s) == std::string::npos) {
                    if (!merged.empty()) merged += "+";
                    merged += s;
                }
            }
            (void)ogmrLocusSinkWrite(sink, bvStr(merged));
            return OGMR_TRUE;
        };
        return adp;
    };

    // Single-source spam (15 ticks) -> 0 summons
    {
        RitWorld w{mSp, mLf, false, false};
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        for (int i = 0; i < 15; ++i) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_EQ(w.summonCount, 0u);
        ogmrRunRelease(run);
    }

    // Dual coincidence (5 ticks) -> 1 summon (90) with both spirit and lifespan tags
    {
        RitWorld w{mSp, mLf, true, false};
        OgmrAdapter adp = makeAdp(&w);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        for (int i = 0; i < 5; ++i) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        EXPECT_EQ(w.summonCount, 1u);
        EXPECT_NEAR(w.summonEnergy, 90.0, kTol);
        EXPECT_NE(w.tags.find("spirit"), std::string::npos);
        EXPECT_NE(w.tags.find("lifespan"), std::string::npos);
        ogmrRunRelease(run);
    }

    // Stagger within window vs outside window
    {
        RitWorld wIn{mSp, mLf, false, true, false};
        OgmrAdapter adp = makeAdp(&wIn);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 0.5), OGMR_STATUS_OK);
        wIn.fireLife = true;
        ASSERT_EQ(ogmrRunStep(run, 0.2), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(wIn.summonCount, 1u);
        EXPECT_NEAR(wIn.summonEnergy, 90.0, kTol);
        EXPECT_EQ(wIn.tags, "spirit+lifespan");
        ogmrRunRelease(run);
    }
    {
        RitWorld wOut{mSp, mLf, false, true, false};
        OgmrAdapter adp = makeAdp(&wOut);
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 5.0), OGMR_STATUS_OK);
        wOut.fireLife = true;
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(wOut.summonCount, 0u);
        ogmrRunRelease(run);
    }

    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* STRUCTURAL & AUDIT SUITE: Rule 4, Cycles, Diagnostics, Substeps, Order-B  */
/* ========================================================================= */

TEST(RuntimeConformance, StructuralRule4AndMultiMeasureValuationCycles) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mGold = 0, mSilver = 0;
    OgmrConceptId cAct = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("gold"), &mGold), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("silver"), &mSilver), OGMR_STATUS_OK);
    // Exact lossless bidirectional unit conversion (1 gold <-> 8 silver, exact in IEEE-754 binary64)
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mGold, mSilver, 8.0, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mSilver, mGold, 0.125, 0.0), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("act"), mGold, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cAct), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Lossless cross-measure B=+inf cycle (gold ->(w=1) silver ->(w=1) gold): REJECTED by Rule 4!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nG = 0, nS = 0;
        OgmrNodeDesc dG{mGold, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dS{mSilver, 0u, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dG, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dG, &nG), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dS, &nS), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nG, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nG, nS, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{nS, nG, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(g, nullptr);
        ogmrPatternBuilderRelease(pb);
    }

    // Contractive cross-measure B=+inf cycle (w=0.5 on gold->silver): ACCEPTED and terminates in 1 step!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nG = 0, nS = 0;
        OgmrNodeDesc dG{mGold, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dS{mSilver, 0u, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dG, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dG, &nG), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dS, &nS), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nG, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nG, nS, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        OgmrChannelDesc e2{nS, nG, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        double unhGold = 0.0;
        OgmrAdapter adp{};
        adp.userdata = &unhGold;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 100.0;
            }
            *static_cast<double*>(ud) += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(unhGold, 100.0, 1e-6);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // Accepted continuous contractive router cycle (`runE1RouterCycleCont`) -> diags=[], absorbed+unhandled=10 (T4-H2)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
        OgmrNodeDesc dR{mGold, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        OgmrChannelDesc e2{n2, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{n1, n3, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct E1ContW { double absorbed = 0.0, unhandled = 0.0; std::vector<OgmrDiagnosticCode> diags; } w;
        OgmrAdapter adp{};
        adp.userdata = &w;
        adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 10.0 : kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
            auto* s = static_cast<E1ContW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget; // continuous (no close)
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) { s->absorbed += info->budget; return info->budget; }
            s->unhandled += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
            static_cast<E1ContW*>(ud)->diags.push_back(d->code);
        };

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_TRUE(w.diags.empty());
        EXPECT_NEAR(w.absorbed + w.unhandled, 10.0, 1e-9);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // Accepted contractive WorldOut FLOW cycle (`runE1WorldOutFlowCycle`) -> FINISHED, diags=[], sum=10 (T4-H2)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc dR{mGold, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n1, OGMR_EXIT_KIND_FLOW, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct E1FlowW { double absorbed = 0.0, unhandled = 0.0; std::vector<OgmrDiagnosticCode> diags; } w;
        OgmrAdapter adp{};
        adp.userdata = &w;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* s = static_cast<E1FlowW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) { (void)ogmrStepContextClose(sctx); return 10.0; }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) { s->absorbed += info->budget; return info->budget; }
            s->unhandled += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
            static_cast<E1FlowW*>(ud)->diags.push_back(d->code);
        };

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_TRUE(w.diags.empty());
        EXPECT_NEAR(w.absorbed + w.unhandled, 10.0, 1e-9);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // Lossless B=+inf cycle through LIF(theta=10) & worldOut FLOW cycle: BOTH REJECTED!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mGold, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{mGold, 0u, 10.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_VALIDATION_FAILED);
        ogmrPatternBuilderRelease(pb);
    }
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc d0{mGold, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_FLOW, 1.0, kInf};
        OgmrChannelDesc e2{n2, n1, OGMR_EXIT_KIND_FLOW, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_VALIDATION_FAILED);
        ogmrPatternBuilderRelease(pb);
    }

    // Global arbitrage cycle rejection in LexiconBuilder::Build (10 * 0.2 = 2 > 1)
    {
        OgmrLexiconBuilder lbArb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbArb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderImport(lbArb, lex), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lbArb, mSilver, mGold, 0.2, 0.0), OGMR_STATUS_OK);
        OgmrLexicon badLex = reinterpret_cast<OgmrLexicon>(0x1);
        EXPECT_EQ(ogmrLexiconBuilderBuild(lbArb, &badLex), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(badLex, nullptr);
        ogmrLexiconBuilderRelease(lbArb);
    }

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(RuntimeConformance, Audit_All5DiagnosticsAndIEEE754AdversarialFirewall) {
    // Part A: Exact 5-diagnostic sequence matching Lean `AuditTests.runAll5Diags` (exact cardinality 5, zero duplicates!)
    OgmrContextDesc cdesc1{nullptr, 2u, 0.0};
    OgmrContext ctx1 = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cdesc1, &ctx1), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx1, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("e"), &m), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("act"), m, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
    OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dA{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n2), OGMR_STATUS_OK);
    OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct DiagWorld {
        std::vector<OgmrDiagnosticCode> codes;
        OgmrChannel outCh = nullptr;
    } dw;

    OgmrAdapter adp{};
    adp.userdata = &dw;
    adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
        auto* w = static_cast<DiagWorld*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return 10.0;
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            w->outCh = info->channel;
            return -5.0; // BANDWIDTH_CLAMPED -> 0.0 (dormant)
        }
        return kInf;
    };
    adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            (void)ogmrStepContextClose(sctx);
            return 50.0; // > 10.0 -> SUPPLIED_CLAMPED
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            std::string h = "h";
            (void)ogmrStepContextAddMatch(sctx, bvStr(h), 2.0); // > 1 -> MATCH_GAIN_CLAMPED
            (void)ogmrStepContextClose(sctx);
            return 99.0; // > 0 -> CONSUMED_CLAMPED
        }
        return 0.0;
    };
    adp.closeChannel = [](void*, const OgmrChannelClose*) {};
    adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
        static_cast<DiagWorld*>(ud)->codes.push_back(d->code);
    };

    OgmrRun run = nullptr;
    ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
    // Tick 1: fuel=2 traverses n0->n1->n2 and halts with token at n2 -> SUPPLIED_CLAMPED + ACTIVATION_LIMIT_HIT
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    assertLedgerBalanced(run);
    // Tick 2: fuel=2 opens dormant n2 with 1 activation left (0 unfinished work!) -> BANDWIDTH_CLAMPED ONLY
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    ASSERT_NE(dw.outCh, nullptr);
    // Tick 3: Wake dormant OUT -> CONSUMED_CLAMPED + MATCH_GAIN_CLAMPED
    ASSERT_EQ(ogmrChannelWake(dw.outCh), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    assertLedgerBalanced(run);
    EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);

    const std::vector<OgmrDiagnosticCode> expected5 = {
        OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED,
        OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT,
        OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED,
        OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED,
        OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED
    };
    EXPECT_EQ(dw.codes, expected5);

    ogmrRunRelease(run);

    // Part A2 (T4-M5): Exact-zero fuel boundary — x0 (IN) -> x1 (OUT) takes 3 exact activations
    // (1: route x0 -> x1, 2: feed x1 -> open OUT, 3: settle OUT).
    // At limit = 3: fuel reaches 0 with 0 unfinished work -> FINISHED, ZERO ACTIVATION_LIMIT_HIT!
    // At limit = 2: fuel reaches 0 before OUT settles -> ACTIVE, absorbed == 0, ACTIVATION_LIMIT_HIT!
    for (uint32_t fuelLim : {3u, 2u}) {
        OgmrContextDesc cdExact{nullptr, fuelLim, 0.0};
        OgmrContext ctxEx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdExact, &ctxEx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lbEx = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctxEx, &lbEx), OGMR_STATUS_OK);
        OgmrMeasureId mEx = 0; OgmrConceptId cEx = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbEx, sv("m"), &mEx), OGMR_STATUS_OK);
        OgmrConceptDesc cde{sv("out"), mEx, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lbEx, &cde, &cEx), OGMR_STATUS_OK);
        OgmrLexicon lexEx = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbEx, &lexEx), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lbEx);

        OgmrPatternBuilder pbEx = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lexEx, &pbEx), OGMR_STATUS_OK);
        OgmrNodeId x0 = 0, x1 = 0;
        OgmrNodeDesc dx0{mEx, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dx1{0u, cEx, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pbEx, &dx0, &x0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pbEx, &dx1, &x1), OGMR_STATUS_OK);
        OgmrChannelDesc xe{x0, x1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pbEx, &xe), OGMR_STATUS_OK);
        OgmrGraph gEx = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pbEx, &gEx), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pbEx);

        struct ExactFuelW {
            std::vector<OgmrDiagnosticCode> diags;
            double absorbed = 0.0;
        } efw;
        OgmrAdapter exAdp{};
        exAdp.userdata = &efw;
        exAdp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        exAdp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 5.0;
            }
            static_cast<ExactFuelW*>(ud)->absorbed += info->budget;
            return info->budget;
        };
        exAdp.closeChannel = [](void*, const OgmrChannelClose*) {};
        exAdp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
            static_cast<ExactFuelW*>(ud)->diags.push_back(d->code);
        };
        OgmrRun rEx = nullptr;
        ASSERT_EQ(ogmrRunCreate(gEx, &exAdp, nullptr, &rEx), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(rEx, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(rEx);
        if (fuelLim == 3u) {
            EXPECT_EQ(ogmrRunGetState(rEx), OGMR_RUN_STATE_FINISHED);
            EXPECT_NEAR(efw.absorbed, 5.0, kTol);
            EXPECT_TRUE(efw.diags.empty()) << "Fuel hit 0 with 0 unfinished work must emit ZERO diagnostics!";
        } else {
            EXPECT_EQ(ogmrRunGetState(rEx), OGMR_RUN_STATE_ACTIVE);
            EXPECT_EQ(efw.absorbed, 0.0);
            ASSERT_EQ(efw.diags.size(), 1u);
            EXPECT_EQ(efw.diags[0], OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT);
        }
        ogmrRunRelease(rEx);
        ogmrGraphRelease(gEx);
        ogmrLexiconRelease(lexEx);
        ogmrContextRelease(ctxEx);
    }

    // Part B: Complete IEEE-754 NaN / +Inf / -Inf adversarial returns on openChannel, IN, & OUT(concept) (T4-M6)
    struct NanWorld {
        std::vector<OgmrDiagnosticCode> codes;
        std::vector<double> clampedVals;
        double match1Amt = 0.0, match2Amt = 0.0;
        int inCalls = 0;
        int outStepCalls = 0;
        int badOpenMode = 0; // 0 = normal, 1 = NaN bw, 2 = -Inf bw
    } nw;
    OgmrAdapter nanAdp{};
    nanAdp.userdata = &nw;
    nanAdp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
        auto* w = static_cast<NanWorld*>(ud);
        if (w->badOpenMode == 1 && info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            return std::numeric_limits<double>::quiet_NaN(); // NaN bandwidth -> BANDWIDTH_CLAMPED to 0.0 + close!
        }
        if (w->badOpenMode == 2 && info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            return -std::numeric_limits<double>::infinity(); // -Inf bandwidth -> BANDWIDTH_CLAMPED to 0.0 + close!
        }
        return kInf;
    };
    nanAdp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        auto* w = static_cast<NanWorld*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            ++w->inCalls;
            if (w->inCalls == 1) return std::numeric_limits<double>::infinity();  // +Inf -> clamped to 0!
            if (w->inCalls == 2) return -std::numeric_limits<double>::infinity(); // -Inf -> clamped to 0!
            if (w->inCalls == 3) return std::numeric_limits<double>::quiet_NaN(); // NaN  -> clamped to 0!
            if (w->inCalls <= 5) return 10.0; // feed OUT for +Inf and -Inf consumed probes
            (void)ogmrStepContextClose(sctx);
            return 100.0;
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            ++w->outStepCalls;
            if (w->outStepCalls == 1) return std::numeric_limits<double>::infinity();  // +Inf consumed -> clamped to 0!
            if (w->outStepCalls == 2) return -std::numeric_limits<double>::infinity(); // -Inf consumed -> clamped to 0!
            std::string h1 = "m1", h2 = "m2";
            // Sum of gains = 3.0 + 1.0 = 4.0 -> normalized to 0.75 and 0.25!
            (void)ogmrStepContextAddMatch(sctx, bvStr(h1), 3.0);
            (void)ogmrStepContextAddMatch(sctx, bvStr(h2), 1.0);
            return std::numeric_limits<double>::quiet_NaN(); // NaN consumed -> clamped to 0!
        }
        std::string loc = strFromView(info->locus);
        if (loc == "m1") w->match1Amt += info->budget;
        else if (loc == "m2") w->match2Amt += info->budget;
        return 0.0;
    };
    nanAdp.closeChannel = [](void*, const OgmrChannelClose*) {};
    nanAdp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
        auto* w = static_cast<NanWorld*>(ud);
        w->codes.push_back(d->code);
        w->clampedVals.push_back(d->clamped);
    };

    OgmrContext ctxDef = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctxDef), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb2 = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctxDef, &lb2), OGMR_STATUS_OK);
    OgmrMeasureId m2 = 0; OgmrConceptId c2 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb2, sv("e"), &m2), OGMR_STATUS_OK);
    OgmrConceptDesc cd2{sv("act"), m2, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb2, &cd2, &c2), OGMR_STATUS_OK);
    OgmrLexicon lex2 = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb2, &lex2), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb2);

    OgmrPatternBuilder pb2 = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex2, &pb2), OGMR_STATUS_OK);
    OgmrNodeId a0 = 0, a1 = 0;
    OgmrNodeDesc da0{m2, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc da1{0u, c2, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb2, &da0, &a0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb2, &da1, &a1), OGMR_STATUS_OK);
    OgmrChannelDesc ae{a0, a1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb2, &ae), OGMR_STATUS_OK);
    OgmrGraph g2 = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb2, &g2), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb2);

    // B1a/B1b: NaN and -Inf bandwidth on openChannel -> BANDWIDTH_CLAMPED(0.0) & auto-IN closes immediately
    for (int badMode : {1, 2}) {
        nw.badOpenMode = badMode;
        OgmrRun rBadBw = nullptr;
        ASSERT_EQ(ogmrRunCreate(g2, &nanAdp, nullptr, &rBadBw), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(rBadBw, 1.0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrRunGetState(rBadBw), OGMR_RUN_STATE_FINISHED);
        ASSERT_EQ(nw.codes.size(), 1u);
        EXPECT_EQ(nw.codes[0], OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED);
        EXPECT_EQ(nw.clampedVals[0], 0.0);
        ogmrRunRelease(rBadBw);
        nw = NanWorld{};
    }

    // B2: +Inf / -Inf / NaN supply + +Inf / -Inf / NaN consumption + Match normalization
    OgmrRun rNan = nullptr;
    ASSERT_EQ(ogmrRunCreate(g2, &nanAdp, nullptr, &rNan), OGMR_STATUS_OK);
    for (int i = 0; i < 6; ++i) {
        ASSERT_EQ(ogmrRunStep(rNan, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(rNan);
    }
    EXPECT_EQ(ogmrRunGetState(rNan), OGMR_RUN_STATE_FINISHED);
    EXPECT_NEAR(nw.match1Amt, 75.0, kTol);
    EXPECT_NEAR(nw.match2Amt, 25.0, kTol);
    // T4-M6: assert EVERY diagnostic's exact (code, clamped) pair in order!
    const std::vector<OgmrDiagnosticCode> expectedCodes = {
        OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED,
        OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED,
        OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED,
        OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED,
        OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED,
        OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED,
        OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED
    };
    const std::vector<double> expectedClamped = {0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0};
    EXPECT_EQ(nw.codes, expectedCodes);
    EXPECT_EQ(nw.clampedVals, expectedClamped);

    ogmrRunRelease(rNan);
    ogmrGraphRelease(g2);
    ogmrLexiconRelease(lex2);
    ogmrContextRelease(ctxDef);

    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx1);
}

TEST(RuntimeConformance, Audit_SubstepEquivalence_PipeSemigroup_Bug6_Bug7_B5_B7_ZeroIn) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c1 = 0, c2 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("e"), &m), OGMR_STATUS_OK);
    OgmrRange rng{10.0, 25.0};
    OgmrConceptDesc cd1{sv("beam"), m, 1u, &rng};
    OgmrConceptDesc cd2{sv("sink"), m, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd1, &c1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd2, &c2), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 1. Substep Direct vs Piped equivalence + clamped param [99 -> 25] + sourceTag=77
    auto buildSubstepGraph = [&](bool piped) {
        OgmrPatternBuilder pb = nullptr;
        EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        double p = 99.0;
        if (!piped) {
            OgmrNodeId n0 = 0, n1 = 0;
            OgmrNodeDesc d0{m, 0u, 20.0, 0.5, 0u, nullptr};
            OgmrNodeDesc d1{0u, c1, 0.0, 0.0, 1u, &p};
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        } else {
            OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
            OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc d1{m, 0u, 20.0, 0.5, 0u, nullptr};
            OgmrNodeDesc d2{0u, c1, 0.0, 0.0, 1u, &p};
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
            OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 15.0};
            OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        return g;
    };

    struct SubW {
        bool direct = true;
        std::vector<double> dts{};
        std::vector<double> unhBudgets{};
        uint32_t unhOpens = 0;
        double absorbed = 0.0, seenStepP = 0.0, seenCloseP = 0.0;
        uint64_t seenStepTag = 0, seenCloseTag = 0;
    };
    auto runSub = [&](bool piped) {
        OgmrGraph g = buildSubstepGraph(piped);
        SubW w{!piped};
        OgmrAdapter adp{};
        adp.userdata = &w;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            auto* w = static_cast<SubW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return w->direct ? 15.0 : kInf;
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++w->unhOpens;
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<SubW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (w->direct) return info->budget;
                (void)ogmrStepContextClose(sctx);
                return 100.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                w->dts.push_back(info->dTau);
                w->absorbed += info->budget;
                if (info->paramCount == 1u) w->seenStepP = info->params[0];
                w->seenStepTag = info->sourceTag;
                return info->budget;
            }
            w->unhBudgets.push_back(info->budget);
            return 0.0;
        };
        adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            auto* w = static_cast<SubW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) {
                if (info->paramCount == 1u) w->seenCloseP = info->params[0];
                w->seenCloseTag = info->sourceTag;
            }
        };
        OgmrRunDesc rdesc{{nullptr, 0}, 77u, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrRun run = nullptr;
        EXPECT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
        for (int i = 0; i < 3; ++i) {
            EXPECT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
        }
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        return w;
    };

    SubW wDirect = runSub(false);
    SubW wPiped  = runSub(true);
    // T4-M5: independently assert exact non-empty NodeLeak trace and pulse count on BOTH runs
    EXPECT_EQ(wDirect.unhOpens, 1u);
    EXPECT_EQ(wPiped.unhOpens, 1u);
    ASSERT_EQ(wDirect.dts.size(), 1u);
    ASSERT_EQ(wPiped.dts.size(), 1u);
    for (size_t i = 0; i < wDirect.dts.size(); ++i) {
        EXPECT_GT(wDirect.dts[i], 0.0);
        EXPECT_NEAR(wDirect.dts[i], wPiped.dts[i], 1e-12);
    }
    ASSERT_EQ(wDirect.unhBudgets.size(), 3u);
    ASSERT_EQ(wPiped.unhBudgets.size(), 3u);
    for (size_t i = 0; i < wDirect.unhBudgets.size(); ++i) {
        EXPECT_GT(wDirect.unhBudgets[i], 0.0);
        EXPECT_NEAR(wDirect.unhBudgets[i], wPiped.unhBudgets[i], 1e-12);
    }
    EXPECT_NEAR(wDirect.absorbed, 20.0, kTol);
    EXPECT_NEAR(wPiped.absorbed, 20.0, kTol);
    EXPECT_NEAR(wDirect.seenStepP, 25.0, kTol);
    EXPECT_NEAR(wDirect.seenCloseP, 25.0, kTol);
    EXPECT_EQ(wDirect.seenStepTag, 77u);
    EXPECT_EQ(wDirect.seenCloseTag, 77u);
    EXPECT_NEAR(wPiped.seenStepP, 25.0, kTol);
    EXPECT_NEAR(wPiped.seenCloseP, 25.0, kTol);
    EXPECT_EQ(wPiped.seenStepTag, 77u);
    EXPECT_EQ(wPiped.seenCloseTag, 77u);

    // 2. 2-stage IntBuf(6) -> IntBuf(4) exact semigroup invariance ([1]==[0.5,0.5]==[0.25x4]==4; [2]==[1,1]==8; [3]==[1,1,1]==10)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dS{0u, c2, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dS, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 6.0};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, 4.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        auto runPipe = [&](const std::vector<double>& dts) {
            double abs = 0.0;
            OgmrAdapter adp{};
            adp.userdata = &abs;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    return 10.0;
                }
                *static_cast<double*>(ud) += info->budget;
                return info->budget;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRun run = nullptr;
            EXPECT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            for (double dt : dts) {
                EXPECT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
                assertLedgerBalanced(run);
            }
            ogmrRunRelease(run);
            return abs;
        };

        EXPECT_NEAR(runPipe({1.0}), 4.0, kTol);
        EXPECT_NEAR(runPipe({0.5, 0.5}), 4.0, kTol);
        EXPECT_NEAR(runPipe({0.25, 0.25, 0.25, 0.25}), 4.0, kTol);
        EXPECT_NEAR(runPipe({2.0}), 8.0, kTol);
        EXPECT_NEAR(runPipe({1.0, 1.0}), 8.0, kTol);
        EXPECT_NEAR(runPipe({0.5, 0.5, 0.5, 0.5}), 8.0, kTol);
        EXPECT_NEAR(runPipe({3.0}), 10.0, kTol);
        EXPECT_NEAR(runPipe({1.0, 1.0, 1.0}), 10.0, kTol);
        ogmrGraphRelease(g);
    }

    // 3. B7 Single-Step Leak Coalescing + Zero-IN Immediate Close + B5 Open-Close Sibling
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c2, 20.0, 1.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        // Zero-IN (B_eff = 0 on IN open -> immediate BY_WORLD close -> FINISHED)
        {
            uint32_t inCloses = 0;
            OgmrAdapter adp{};
            adp.userdata = &inCloses;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return 0.0; };
            adp.stepChannel = [](void*, const OgmrChannelStep*, OgmrStepContext) -> double { return 0.0; };
            adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN &&
                    info->reason == OGMR_CLOSE_REASON_BY_WORLD) {
                    ++(*static_cast<uint32_t*>(ud));
                }
            };
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            EXPECT_EQ(inCloses, 1u);
            ogmrRunRelease(run);
        }

        // B7: Tick 2 has BOTH standing alpha-decay AND inflow beta-leak -> EXACTLY 1 OUT(NONE) step!
        {
            uint32_t unhSteps = 0;
            OgmrAdapter adp{};
            adp.userdata = &unhSteps;
            adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 10.0 : kInf;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget;
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) ++(*static_cast<uint32_t*>(ud));
                return info->budget;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            unhSteps = 0;
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(unhSteps, 1u);
            ogmrRunRelease(run);
        }

        ogmrGraphRelease(g);
    }

    // 4. B5: openChannel calling ogmrOpenContextClose skips stepChannel & does not hijack sibling pulse
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dS{0u, c2, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dS, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct SibW { uint32_t outOpens = 0, outSteps = 0; double absorbed = 0.0, unh = 0.0; } sw;
        OgmrAdapter adp{};
        adp.userdata = &sw;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
            auto* w = static_cast<SibW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) {
                if (w->outOpens == 0) (void)ogmrOpenContextClose(octx);
                ++w->outOpens;
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<SibW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 10.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                ++w->outSteps;
                w->absorbed += info->budget;
                return info->budget;
            }
            w->unh += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(sw.outOpens, 2u);
        EXPECT_EQ(sw.outSteps, 1u);
        EXPECT_NEAR(sw.absorbed, 10.0, kTol);
        EXPECT_NEAR(sw.unh, 10.0, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(RuntimeConformance, OrderBIsomorphismEquivarianceAndApsp4thKeyTieBreak) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    // 1. APSP 4th-key tie-break & Import permutation invariance:
    // Two equal-rate, equal-loss, 2-hop paths: m0 -> m1 -> m3 vs m0 -> m2 -> m3 (m1 < m2).
    // Even if conversions are registered in reverse order, APSP MUST select m0 -> m1 -> m3!
    auto buildApspLex = [&](bool reverseOrder, OgmrMeasureId& m0, OgmrMeasureId& m1,
                            OgmrMeasureId& m2, OgmrMeasureId& m3) {
        OgmrLexiconBuilder lb = nullptr;
        EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m1"), &m1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m2"), &m2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m3"), &m3), OGMR_STATUS_OK);
        if (!reverseOrder) {
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, m0, m1, 1.0, 0.2), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m3, 1.0, 0.2), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, m0, m2, 1.0, 0.2), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, m2, m3, 1.0, 0.2), OGMR_STATUS_OK);
        } else {
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, m0, m2, 1.0, 0.2), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, m2, m3, 1.0, 0.2), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, m0, m1, 1.0, 0.2), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m3, 1.0, 0.2), OGMR_STATUS_OK);
        }
        OgmrLexicon lex = nullptr;
        EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);
        return lex;
    };

    OgmrMeasureId a0, a1, a2, a3, b0, b1, b2, b3;
    OgmrLexicon lexAB = buildApspLex(false, a0, a1, a2, a3);
    OgmrLexicon lexBA = buildApspLex(true,  b0, b1, b2, b3);
    const auto* rAB = lexAB->getRoute(0, 3);
    const auto* rBA = lexBA->getRoute(0, 3);
    ASSERT_NE(rAB, nullptr);
    ASSERT_NE(rBA, nullptr);
    ASSERT_EQ(rAB->edges.size(), 2u);
    ASSERT_EQ(rBA->edges.size(), 2u);
    EXPECT_EQ(rAB->edges[0].v, 1u); // mid-vertex index 1 (m1 < m2)
    EXPECT_EQ(rBA->edges[0].v, 1u); // identical even when added in reverse order!

    // 2. Order-B Isomorphism Equivariance across opposite AddInstance / AddNode orders:
    // Entry X connects to B=10 pipe, Entry Y connects to B=20 pipe -> distinct topoSig!
    OgmrConceptId cSink = 0;
    OgmrLexiconBuilder lbC = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbC), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderImport(lbC, lexAB), OGMR_STATUS_OK);
    OgmrConceptDesc cdSink{sv("sink"), a0, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lbC, &cdSink, &cSink), OGMR_STATUS_OK);
    OgmrLexicon lexC = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbC, &lexC), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbC);

    auto buildBranchPat = [&](double bw) {
        OgmrPatternBuilder pb = nullptr;
        EXPECT_EQ(ogmrPatternBuilderCreate(lexC, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{a0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cSink, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, bw};
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
        OgmrPattern pat = nullptr;
        EXPECT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        return pat;
    };

    OgmrPattern pat10 = buildBranchPat(10.0);
    OgmrPattern pat20 = buildBranchPat(20.0);

    auto observeInOpenTopoOrder = [&](bool swapInstances) {
        OgmrCompositionBuilder cb = nullptr;
        EXPECT_EQ(ogmrCompositionBuilderCreate(lexC, &cb), OGMR_STATUS_OK);
        OgmrInstanceId i1 = 0, i2 = 0;
        if (!swapInstances) {
            EXPECT_EQ(ogmrCompositionBuilderAddInstance(cb, pat10, &i1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrCompositionBuilderAddInstance(cb, pat20, &i2), OGMR_STATUS_OK);
        } else {
            EXPECT_EQ(ogmrCompositionBuilderAddInstance(cb, pat20, &i1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrCompositionBuilderAddInstance(cb, pat10, &i2), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrCompositionBuilderBuildGraph(cb, &g), OGMR_STATUS_OK);
        ogmrCompositionBuilderRelease(cb);

        std::vector<double> openTopoBs;
        OgmrAdapter adp{};
        adp.userdata = &openTopoBs;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                static_cast<std::vector<double>*>(ud)->push_back(info->topologyBandwidth);
                return 0.0; // close immediately after recording open order
            }
            return kInf;
        };
        adp.stepChannel = [](void*, const OgmrChannelStep*, OgmrStepContext) -> double { return 0.0; };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        EXPECT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        return openTopoBs;
    };

    auto orderXY = observeInOpenTopoOrder(false);
    auto orderYX = observeInOpenTopoOrder(true);
    ASSERT_EQ(orderXY.size(), 2u);
    EXPECT_EQ(orderXY, orderYX); // Exact Order-B equivariance independent of AddInstance order!
    EXPECT_NEAR(orderXY[0], 10.0, kTol);
    EXPECT_NEAR(orderXY[1], 20.0, kTol);

    ogmrPatternRelease(pat20);
    ogmrPatternRelease(pat10);
    ogmrLexiconRelease(lexC);
    ogmrLexiconRelease(lexBA);
    ogmrLexiconRelease(lexAB);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* COMPLETE REMAINING LEAN-ORACLE REGRESSIONS (BUG-2..7, E1..E4, B2, M1)     */
/* ========================================================================= */

TEST(RuntimeConformance, Structural_Bug2_Bug3_Bug4_Bug6_EarlyDeplete_DecayTerm) {
    // 1. BUG-2: Ready LIF truncated by maxActivationsPerStep = 9 resumes losslessly -> emitted = 20, unhandled = 0
    {
        OgmrContextDesc cd{nullptr, 9u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("e"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cdesc{sv("out"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{m, 0u, 1.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d2{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct W { double emitted = 0.0, unhandled = 0.0; } w;
        OgmrAdapter adp{};
        adp.userdata = &w;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<W*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 20.0;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                w->emitted += info->budget;
                return info->budget;
            }
            w->unhandled += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_ACTIVE);
        EXPECT_NEAR(w.unhandled, 0.0, kTol);
        for (int i = 0; i < 12; ++i) {
            if (ogmrRunGetState(run) == OGMR_RUN_STATE_ACTIVE) {
                ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
                assertLedgerBalanced(run);
            }
        }
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(w.emitted, 20.0, kTol);
        EXPECT_NEAR(w.unhandled, 0.0, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // 2. BUG-3: Waking IN(B=+inf) before dt=1 -> exact Stage-0 budget=0 rogue 999 ignored + single analytical beta(1)
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("e"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cdesc{sv("out"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 100.0, 1.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct W {
            OgmrChannel inCh = nullptr;
            uint32_t inSteps = 0;
            std::string seenLoc;
            double unh = 0.0;
            uint32_t supClamped = 0;
        } w;
        OgmrAdapter adp{};
        adp.userdata = &w;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) static_cast<W*>(ud)->inCh = info->channel;
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<W*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++w->inSteps;
                if (std::isfinite(info->budget)) {
                    // Stage-0 wake (dTau=0, budget=0): rogue 999 ignored + locus updated
                    std::string wl = "woken_locus";
                    (void)ogmrStepContextSetLocus(sctx, bvStr(wl));
                    return 999.0;
                }
                if (w->inSteps == 1u) return 0.0; // tick 0 open pass
                w->seenLoc = strFromView(info->locus);
                return 40.0;
            }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) w->unh += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
            if (d->code == OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED) ++static_cast<W*>(ud)->supClamped;
        };

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
        EXPECT_EQ(w.inSteps, 1u);
        ASSERT_EQ(ogmrChannelWake(w.inCh), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(w.inSteps, 3u);
        EXPECT_EQ(w.seenLoc, "woken_locus");
        EXPECT_EQ(w.supClamped, 1u);
        const double beta1 = 1.0 - std::exp(-1.0);
        EXPECT_NEAR(run->physicalHeld(0), 40.0 * beta1, 1e-10);
        EXPECT_NEAR(w.unh, 40.0 * (1.0 - beta1), 1e-10);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // 3. BUG-4: topoOutBandwidth unit conversion (0.2 * 50 = 10) + weight=0 dummy edge ignored
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId mSp = 0, mLf = 0, mRit = 0; OgmrConceptId cSum = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("spirit"), &mSp), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("lifespan"), &mLf), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("ritual"), &mRit), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mSp, mRit, 1.0, 0.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mLf, mRit, 50.0, 0.0), OGMR_STATUS_OK);
        OgmrConceptDesc cd{sv("summon"), mRit, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cSum), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc d0{mSp, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{mLf, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d2{0u, cSum, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n2, OGMR_EXIT_KIND_NONE, 0.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, 0.2};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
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
        EXPECT_NEAR(seenOutTopoB, 10.0, kTol);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // 4. BUG-6 (IntBuf(4) + DirectIn(2/s) -> OutCh(B=6) exact substep invariance: emitted=6, held=6)
    //  + Early depletion dtActual=0.3 / dtClose=0.2 + DecayTerm quantumEpsilon finite termination
    {
        OgmrContextDesc cdesc{nullptr, 0u, 1e-6};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId c1 = 0, c2 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("e"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cd1{sv("out1"), m, 0u, nullptr};
        OgmrConceptDesc cd2{sv("out2"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd1, &c1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd2, &c2), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        // BUG-6
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
            OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dO{0u, c1, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dO, &n2), OGMR_STATUS_OK);
            const double w1 = 5.0 / 6.0;
            const double w0 = 1.0 - w1; // Exact binary64 complement so w0 + w1 == 1.0
            OgmrChannelDesc e0{n0, n2, OGMR_EXIT_KIND_NONE, w0, kInf};
            OgmrChannelDesc e1{n0, n1, OGMR_EXIT_KIND_NONE, w1, kInf};
            OgmrChannelDesc e2{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, 4.0};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            for (const std::vector<double>& sched : {
                     std::vector<double>{1.0},
                     std::vector<double>{0.5, 0.5},
                     std::vector<double>{0.25, 0.25, 0.25, 0.25}}) {
                double emitted = 0.0;
                OgmrAdapter adp{};
                adp.userdata = &emitted;
                adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                    return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 12.0 : 6.0;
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
                OgmrRun run = nullptr;
                ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
                for (double dt : sched) {
                    ASSERT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
                    assertLedgerBalanced(run);
                }
                EXPECT_NEAR(emitted, 6.0, kTol);
                EXPECT_NEAR(run->physicalHeld(0), 6.0, kTol);
                ogmrRunRelease(run);
            }
            ogmrGraphRelease(g);
        }

        // Early depletion dtActual = Q/B = 0.3, dtClose = 0.2
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
            OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc d1{0u, c1, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc d2{0u, c2, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
            OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_REST, 0.5, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            struct TW {
                OgmrConceptId c1, c2;
                std::vector<double> dt1{}, dt2{}, dtUnh{};
                double a1 = 0.0, a2 = 0.0;
            } tw{c1, c2};
            OgmrAdapter adp{};
            adp.userdata = &tw;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                auto* w = static_cast<TW*>(ud);
                if (info->conceptId == w->c1) return 10.0;
                return kInf;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* w = static_cast<TW*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    return 3.0;
                }
                if (info->conceptId == w->c1) { w->dt1.push_back(info->dTau); w->a1 += 2.0; return 2.0; }
                if (info->conceptId == w->c2) { w->dt2.push_back(info->dTau); w->a2 += info->budget; return info->budget; }
                w->dtUnh.push_back(info->dTau);
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 0.5), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            ASSERT_EQ(tw.dt1.size(), 1u);
            ASSERT_EQ(tw.dt2.size(), 1u);
            ASSERT_EQ(tw.dtUnh.size(), 1u);
            EXPECT_NEAR(tw.dt1[0], 0.3, kTol);
            EXPECT_NEAR(tw.dt2[0], 0.2, kTol);
            EXPECT_NEAR(tw.dtUnh[0], 0.2, kTol);
            EXPECT_NEAR(tw.a1, 2.0, kTol);
            EXPECT_NEAR(tw.a2, 0.5, kTol);
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
        }

        // DecayTerm quantumEpsilon finite termination
        {
            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId n0 = 0, n1 = 0;
            OgmrNodeDesc d0{m, 0u, 10.0, 2.0, 0u, nullptr};
            OgmrNodeDesc d1{0u, c1, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            double unh = 0.0;
            OgmrAdapter adp{};
            adp.userdata = &unh;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    return 1.0;
                }
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) *static_cast<double*>(ud) += info->budget;
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 0.0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 100.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            EXPECT_NEAR(unh, 1.0, kTol);
            EXPECT_NEAR(run->physicalHeld(0), 0.0, kTol);
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
        }

        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }
}

TEST(RuntimeConformance, Audit_E1_E2_B2_M1a_M1cM1e_M1d_MergeFallbacks_And_Composition) {
    OgmrContextDesc cdesc{nullptr, 0u, 1e-6};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m0 = 0; OgmrConceptId c1 = 0, c2 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("energy"), &m0), OGMR_STATUS_OK);
    OgmrConceptDesc cd1{sv("s1"), m0, 0u, nullptr};
    OgmrConceptDesc cd2{sv("s2"), m0, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd1, &c1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd2, &c2), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 1. E1: Acyclic 3-hop DAG tiny slice (1e-7 < qEps = 1e-6) MUST NOT be dust-flushed!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
        OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, c1, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{n2, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct W { double abs = 0.0, unh = 0.0; } w;
        OgmrAdapter adp{};
        adp.userdata = &w;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<W*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 1e-7;
            }
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) { w->abs += info->budget; return info->budget; }
            w->unh += info->budget;
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(w.abs, 1e-7, 1e-16);
        EXPECT_NEAR(w.unh, 0.0, 1e-16);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 1b. E2 Reconverging Diamond (`diamondOutGraph`): B_eff=+inf == B_eff=1e6, outSteps=1, mergeCalls=1, absorbed=100 (T4-H2)
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
        OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, c1, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dA, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 0.6, kInf};
        OgmrChannelDesc e1{n0, n2, OGMR_EXIT_KIND_NONE, 0.4, kInf};
        OgmrChannelDesc e2{n1, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{n2, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct DiaW { double outB = 0.0; int outSteps = 0; int mergeCalls = 0; double absorbed = 0.0; };
        auto runDia = [&](double outB) {
            DiaW w{outB, 0, 0, 0.0};
            OgmrAdapter adp{};
            adp.userdata = &w;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 100.0 : static_cast<DiaW*>(ud)->outB;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                auto* s = static_cast<DiaW*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget;
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    ++s->outSteps;
                    s->absorbed += info->budget;
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            adp.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink) -> OgmrBool {
                ++static_cast<DiaW*>(ud)->mergeCalls;
                return OGMR_FALSE;
            };
            OgmrRun run = nullptr;
            EXPECT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            ogmrRunRelease(run);
            return w;
        };
        DiaW dInf = runDia(kInf);
        DiaW dBig = runDia(1e6);
        EXPECT_EQ(dInf.outSteps, 1);
        EXPECT_EQ(dInf.mergeCalls, 1);
        EXPECT_NEAR(dInf.absorbed, 100.0, kTol);
        EXPECT_EQ(dBig.outSteps, dInf.outSteps);
        EXPECT_EQ(dBig.mergeCalls, dInf.mergeCalls);
        EXPECT_NEAR(dBig.absorbed, dInf.absorbed, kTol);
        ogmrGraphRelease(g);
    }

    // 2. B2: Wired multi-target AddMatch("enemyA", 0.3) + AddMatch("enemyB", 0.3) -> 2 distinct OutChs!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc d0{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c1, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d2{0u, c2, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct W { OgmrConceptId c1, c2; std::vector<std::string> burnLoci{}; std::vector<OgmrChannel> burnChs{}; } w{c1, c2};
        OgmrAdapter adp{};
        adp.userdata = &w;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            auto* w = static_cast<W*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return 10.0;
            if (info->conceptId == w->c1) return 10.0;
            if (info->conceptId == w->c2) {
                w->burnLoci.push_back(strFromView(info->locus));
                w->burnChs.push_back(info->channel);
                return kInf;
            }
            return kInf;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<W*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget;
            if (info->conceptId == w->c1) {
                std::string a = "enemyA", b = "enemyB";
                (void)ogmrStepContextAddMatch(sctx, bvStr(a), 0.3);
                (void)ogmrStepContextAddMatch(sctx, bvStr(b), 0.3);
                return 0.0;
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        ASSERT_EQ(w.burnChs.size(), 2u);
        EXPECT_NE(w.burnChs[0], w.burnChs[1]);
        EXPECT_EQ(w.burnLoci[0], "enemyA");
        EXPECT_EQ(w.burnLoci[1], "enemyB");
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
    }

    // 3. M1-a: 3-branch fan-in (C,3), (B,4), (A,6) with intermediate router -> ONE N-ary merge picking "A"
    //  + verify mergeLoci == NULL, mergeLoci returns FALSE, and mergeLoci returns TRUE without write ALL pick "A"!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0, n4 = 0;
        OgmrNodeDesc dR{m0, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dT{0u, c1, 10.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &n3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dT, &n4), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n4, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n4, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{n2, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{n3, n4, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        for (int mergeMode : {0, 1, 2}) { // 0=NULL, 1=returns FALSE, 2=returns TRUE without write
            struct W {
                int openIdx = 0;
                std::vector<std::pair<OgmrChannel, double>> amts;
                uint32_t mergeCalls = 0;
                uint32_t lastEntryCount = 0;
                std::string firedLoc;
                int mode = 0;
            } w;
            w.mode = mergeMode;
            OgmrAdapter adp{};
            adp.userdata = &w;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
                auto* w = static_cast<W*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    const char* names[3] = {"C", "B", "A"};
                    const double vals[3] = {3.0, 4.0, 6.0};
                    const int idx = std::min(w->openIdx++, 2);
                    std::string s(names[idx]);
                    (void)ogmrOpenContextSetLocus(octx, bvStr(s));
                    w->amts.emplace_back(info->channel, vals[idx]);
                } else if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    w->firedLoc = strFromView(info->locus);
                }
                return kInf;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* w = static_cast<W*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    for (const auto& p : w->amts) {
                        if (p.first == info->channel) return p.second;
                    }
                    return 0.0;
                }
                return info->budget;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            if (mergeMode != 0) {
                adp.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry*, OgmrLocusSink) -> OgmrBool {
                    auto* w = static_cast<W*>(ud);
                    ++w->mergeCalls;
                    w->lastEntryCount = count;
                    return (w->mode == 1) ? OGMR_FALSE : OGMR_TRUE; // neither writes -> fallback to maxWeight!
                };
            }

            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_EQ(w.firedLoc, "A"); // Strict N-ary maxWeight (6 > 4 > 3), NOT binary ((3+4)=7 > 6)!
            if (mergeMode != 0) {
                EXPECT_EQ(w.mergeCalls, 1u);
                EXPECT_EQ(w.lastEntryCount, 3u);
            }
            ogmrRunRelease(run);
        }
        ogmrGraphRelease(g);
    }

    // 4. M1-c & M1-e: Transitive router-spliced topoB == 10 & 1-node vs 2-node LIF->WorldOut identical topoB!
    //  + M1-d: Parallel edges w=0.5+0.5 vs w=1.0 identical EXACT_SUBSTEP crossing (remDt = 0.4)!
    {
        auto buildParallelSub = [&](bool splitEdges) {
            OgmrPatternBuilder pb = nullptr;
            EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId n0 = 0, n1 = 0;
            OgmrNodeDesc d0{m0, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc d1{0u, c1, 6.0, 0.0, 0u, nullptr};
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            if (!splitEdges) {
                OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
            } else {
                OgmrChannelDesc e1{n0, n1, OGMR_EXIT_KIND_NONE, 0.5, kInf};
                OgmrChannelDesc e2{n0, n1, OGMR_EXIT_KIND_NONE, 0.5, kInf};
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
            }
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);
            return g;
        };

        auto runSub = [&](OgmrGraph g) {
            double outDt = -1.0;
            OgmrAdapter adp{};
            adp.userdata = &outDt;
            adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? 10.0 : kInf;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return info->budget;
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) *static_cast<double*>(ud) = info->dTau;
                return info->budget;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
            OgmrRun run = nullptr;
            EXPECT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            ogmrRunRelease(run);
            return outDt;
        };

        OgmrGraph g1 = buildParallelSub(false);
        OgmrGraph g2 = buildParallelSub(true);
        const double dt1 = runSub(g1);
        const double dt2 = runSub(g2);
        EXPECT_NEAR(dt1, 0.4, kTol);
        EXPECT_NEAR(dt2, 0.4, kTol);
        ogmrGraphRelease(g2);
        ogmrGraphRelease(g1);
    }

    // 5. Cross-Lexicon Multi-Import + CompositionBuilder AddWire end-to-end + cross-pattern Rule-4 rejection
    {
        OgmrLexiconBuilder lbA = nullptr, lbB = nullptr, lbBridge = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbB), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0; OgmrConceptId cA = 0, cB = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbA, sv("domA_mana"), &mA), OGMR_STATUS_OK);
        OgmrConceptDesc cdA{sv("domA_gate"), mA, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lbA, &cdA, &cA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbB, sv("domB_heat"), &mB), OGMR_STATUS_OK);
        OgmrConceptDesc cdB{sv("domB_burn"), mB, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lbB, &cdB, &cB), OGMR_STATUS_OK);
        OgmrLexicon lexA = nullptr, lexB = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbA, &lexA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbB, &lexB), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lbA);
        ogmrLexiconBuilderRelease(lbB);

        // Pattern A (auto-IN -> gate) and Pattern B (burn, 0 auto-IN!)
        OgmrPatternBuilder pbA = nullptr, pbB = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lexA, &pbA), OGMR_STATUS_OK);
        OgmrNodeId aIn = 0, aGate = 0;
        OgmrNodeDesc dAIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dAGate{0u, cA, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pbA, &dAIn, &aIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pbA, &dAGate, &aGate), OGMR_STATUS_OK);
        OgmrChannelDesc chA{aIn, aGate, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pbA, &chA), OGMR_STATUS_OK);
        OgmrPattern patA = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuild(pbA, &patA), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pbA);

        ASSERT_EQ(ogmrPatternBuilderCreate(lexB, &pbB), OGMR_STATUS_OK);
        OgmrNodeId bBurn = 0;
        OgmrNodeDesc dBBurn{0u, cB, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pbB, &dBBurn, &bBurn), OGMR_STATUS_OK);
        OgmrPattern patB = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuild(pbB, &patB), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pbB);

        // Merged bridge Lexicon: Import(lexA) + Import(lexB) + AddConversion(mA -> mB, rate=2.0, loss=0.0)
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbBridge), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderImport(lbBridge, lexA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderImport(lbBridge, lexB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lbBridge, mA, mB, 2.0, 0.0), OGMR_STATUS_OK);
        OgmrLexicon lexBridge = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbBridge, &lexBridge), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lbBridge);

        OgmrCompositionBuilder cb = nullptr;
        ASSERT_EQ(ogmrCompositionBuilderCreate(lexBridge, &cb), OGMR_STATUS_OK);
        OgmrInstanceId iA = 0, iB = 0;
        ASSERT_EQ(ogmrCompositionBuilderAddInstance(cb, patA, &iA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrCompositionBuilderAddInstance(cb, patB, &iB), OGMR_STATUS_OK);

        // Verify AddWire error precedence (0 ID -> INVALID_ARGUMENT, unknown ID -> NOT_FOUND, bad exit -> INVALID_ARGUMENT)
        OgmrWireDesc wBad0{0u, aGate, OGMR_EXIT_KIND_REST, iB, bBurn, 1.0, kInf};
        OgmrWireDesc wOob{99u, aGate, OGMR_EXIT_KIND_REST, iB, bBurn, 1.0, kInf};
        OgmrWireDesc wBadEx{iA, aGate, OGMR_EXIT_KIND_NONE, iB, bBurn, 1.0, kInf};
        EXPECT_EQ(ogmrCompositionBuilderAddWire(cb, &wBad0), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrCompositionBuilderAddWire(cb, &wOob), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(ogmrCompositionBuilderAddWire(cb, &wBadEx), OGMR_STATUS_INVALID_ARGUMENT);

        OgmrWireDesc wOk{iA, aGate, OGMR_EXIT_KIND_REST, iB, bBurn, 1.0, kInf};
        ASSERT_EQ(ogmrCompositionBuilderAddWire(cb, &wOk), OGMR_STATUS_OK);
        OgmrGraph gComp = nullptr;
        ASSERT_EQ(ogmrCompositionBuilderBuildGraph(cb, &gComp), OGMR_STATUS_OK);
        ogmrCompositionBuilderRelease(cb);

        double burned = 0.0;
        struct CW { OgmrConceptId cA, cB; double* burned; } cw{cA, cB, &burned};
        OgmrAdapter adp{};
        adp.userdata = &cw;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* w = static_cast<CW*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 25.0;
            }
            if (info->conceptId == w->cA) return 0.0; // forward all 25 through REST -> converted *2 -> 50 heat!
            if (info->conceptId == w->cB) { *w->burned += info->budget; return info->budget; }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(gComp, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(burned, 50.0, kTol);

        ogmrRunRelease(run);
        ogmrGraphRelease(gComp);
        ogmrLexiconRelease(lexBridge);
        ogmrPatternRelease(patB);
        ogmrPatternRelease(patA);
        ogmrLexiconRelease(lexB);
        ogmrLexiconRelease(lexA);
    }

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}
} // namespace
