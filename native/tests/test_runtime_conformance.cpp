#include "ogmr/ogmr.h"
#include "runtime.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr double kInf = std::numeric_limits<double>::infinity();
constexpr double kTol = 1e-10;

OgmrStringView sv(const char* s) {
    return OgmrStringView{s, OGMR_STRLEN};
}

OgmrBytesView bvStr(const std::string& s) {
    return OgmrBytesView{s.empty() ? nullptr : static_cast<const void*>(s.data()), s.size()};
}

std::string strFromView(OgmrBytesView v) {
    if (!v.data || v.size == 0) return {};
    return std::string(static_cast<const char*>(v.data), v.size);
}

void assertLedgerBalanced(OgmrRun run) {
    ASSERT_NE(run, nullptr);
    EXPECT_TRUE(run->isLedgerBalanced(1e-9));
}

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
    uint32_t sensorOpens = 0, shockOpens = 0, heatOpens = 0, unhOpens = 0;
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
        else w->unhIce += info->budget;
        return 0.0;
    };
    adp.closeChannel = [](void*, const OgmrChannelClose*) {};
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
        assertLedgerBalanced(run);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        EXPECT_NEAR(run->physicalHeld(0), 0.0, kTol);
        EXPECT_NEAR(run->physicalHeld(1), 0.0, kTol);
        EXPECT_NEAR(run->physicalHeld(2), 0.0, kTol);
        ogmrRunRelease(run);
        return w;
    };

    Ex1World wInf = runDisc(kInf);
    Ex1World wBig = runDisc(1e6);
    EXPECT_NEAR(wInf.shockDmg, 56.0, kTol);
    EXPECT_NEAR(wInf.heatDmg, 14.0, kTol);
    EXPECT_NEAR(wInf.novaDmg, 3.0, kTol);
    EXPECT_NEAR(wInf.unhMana, 10.5, kTol);
    EXPECT_NEAR(wInf.unhFire, 3.0, kTol);
    EXPECT_NEAR(wInf.unhIce, 1.0, kTol);
    EXPECT_NEAR(wBig.shockDmg, wInf.shockDmg, kTol);
    EXPECT_NEAR(wBig.heatDmg, wInf.heatDmg, kTol);
    EXPECT_NEAR(wBig.novaDmg, wInf.novaDmg, kTol);
    EXPECT_NEAR(wBig.unhMana, wInf.unhMana, kTol);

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
        EXPECT_EQ(p->unhOpens, 2u);
        EXPECT_NEAR(p->shockDmg, 56.0 / 25.0, kTol);
        EXPECT_NEAR(p->heatDmg, 24.0 / 25.0, kTol);
        EXPECT_NEAR(p->unhMana, 0.4, kTol);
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
        std::vector<OgmrCloseReason> reasons;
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
        std::string tags;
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
    // Part A: Exact 5-diagnostic sequence matching Lean `AuditTests.runAll5Diags`
    // (using maxActivationsPerStep = 1 on first run + 10 on second? Wait: in C11 maxAct is on Context;
    // test both Context(maxAct=1) for ACTIVATION_LIMIT_HIT + SUPPLIED_CLAMPED, and Context(default)
    // for BANDWIDTH_CLAMPED + CONSUMED_CLAMPED + MATCH_GAIN_CLAMPED + IEEE-754 NaN/+-Inf!)
    OgmrContextDesc cdesc1{nullptr, 1u, 0.0};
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
    OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
    OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dA{0u, c, 0.0, 0.0, 0u, nullptr};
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

    struct DiagWorld {
        std::vector<OgmrDiagnosticCode> codes;
        OgmrChannel outCh = nullptr;
        int phase = 0;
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
    // Tick 1: fuel=1 truncates cascade after n0->n1 -> SUPPLIED_CLAMPED + ACTIVATION_LIMIT_HIT
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    assertLedgerBalanced(run);
    // Ticks 2..4: remaining hops reach n3 -> BANDWIDTH_CLAMPED
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    ASSERT_NE(dw.outCh, nullptr);
    // Wake dormant OUT -> CONSUMED_CLAMPED + MATCH_GAIN_CLAMPED
    ASSERT_EQ(ogmrChannelWake(dw.outCh), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    assertLedgerBalanced(run);
    EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);

    for (OgmrDiagnosticCode expected : {
             OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED,
             OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED,
             OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED,
             OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED,
             OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT}) {
        EXPECT_NE(std::find(dw.codes.begin(), dw.codes.end(), expected), dw.codes.end())
            << "Missing diagnostic code " << static_cast<int>(expected);
    }

    ogmrRunRelease(run);

    // Part B: IEEE-754 NaN / +Inf / -Inf adversarial returns on IN(B=+inf) & OUT(concept)
    struct NanWorld {
        std::vector<OgmrDiagnosticCode> codes;
        double match1Amt = 0.0, match2Amt = 0.0;
        int inCalls = 0;
    } nw;
    OgmrAdapter nanAdp{};
    nanAdp.userdata = &nw;
    nanAdp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return kInf;
        return kInf;
    };
    nanAdp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        auto* w = static_cast<NanWorld*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            ++w->inCalls;
            if (w->inCalls == 1) return std::numeric_limits<double>::infinity(); // +Inf on unlimited IN -> clamped to 0!
            if (w->inCalls == 2) return std::numeric_limits<double>::quiet_NaN(); // NaN -> clamped to 0!
            (void)ogmrStepContextClose(sctx);
            return 100.0;
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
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
        static_cast<NanWorld*>(ud)->codes.push_back(d->code);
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

    OgmrRun rNan = nullptr;
    ASSERT_EQ(ogmrRunCreate(g2, &nanAdp, nullptr, &rNan), OGMR_STATUS_OK);
    for (int i = 0; i < 3; ++i) {
        ASSERT_EQ(ogmrRunStep(rNan, 1.0), OGMR_STATUS_OK);
        assertLedgerBalanced(rNan);
    }
    EXPECT_EQ(ogmrRunGetState(rNan), OGMR_RUN_STATE_FINISHED);
    // Pairwise 3:1 ratio preserved cleanly after normalization (75.0 vs 25.0)!
    EXPECT_NEAR(nw.match1Amt, 75.0, kTol);
    EXPECT_NEAR(nw.match2Amt, 25.0, kTol);
    EXPECT_EQ(std::count(nw.codes.begin(), nw.codes.end(), OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED), 2);
    EXPECT_EQ(std::count(nw.codes.begin(), nw.codes.end(), OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED), 1);
    EXPECT_EQ(std::count(nw.codes.begin(), nw.codes.end(), OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED), 1);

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
        std::vector<double> dts;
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
    ASSERT_EQ(wDirect.dts.size(), wPiped.dts.size());
    for (size_t i = 0; i < wDirect.dts.size(); ++i) {
        EXPECT_NEAR(wDirect.dts[i], wPiped.dts[i], 1e-12);
    }
    EXPECT_NEAR(wDirect.absorbed, 20.0, kTol);
    EXPECT_NEAR(wPiped.absorbed, 20.0, kTol);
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
                std::vector<double> dt1, dt2, dtUnh;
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

        struct W { OgmrConceptId c1, c2; std::vector<std::string> burnLoci; std::vector<OgmrChannel> burnChs; } w{c1, c2};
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

    // 4. Order-B BigUint unfolded signature length (> 2^53) counterexample:
    //    Build a 2-way branching ladder of depth 30 (2^30 leaves) + 2 distinct auto-IN entries
    //    whose subtrees have huge unfolded lengths > 2^54 differing by 1 (identical in double!),
    //    with opposite lexicographic content tie-break: BigUint MUST order shorter exact length first!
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

        // Two ladders of 30 layers where each node has 4 outgoing finite edges (4^30 = 2^60 >> 2^53!).
        // Ladder L0 ends at a node with threshold=2.0 (content LARGER) and 1 finite edge;
        // Ladder L1 ends at a node with threshold=1.0 (content SMALLER) and 2 finite edges (length LARGER by +O(1) on 2^60!).
        // In binary64, both lengths round to the same double, so double would falsely put L1 first (by threshold 1 < 2).
        // Exact BigUint puts L0 first (strictly shorter exact unfolded length)!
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
        // Exact BigUint length puts hubShort (tag 1) strictly BEFORE hubLong (tag 2) regardless of insertion order!
        EXPECT_EQ(ordA[0], 1u);
        EXPECT_EQ(ordA[1], 2u);
        EXPECT_EQ(ordB[0], 1u);
        EXPECT_EQ(ordB[1], 2u);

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

    // 5. Med-1B-6: LIF coalescing [1, 2^-53, 2^-53] crosses theta = 1 + 2^-52 cleanly!
    {
        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nR1 = 0, nR2 = 0, nR3 = 0, nLif = 0, nOut = 0;
        const double theta = 1.0 + std::ldexp(1.0, -52);
        OgmrNodeDesc dR{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{mA, 0u, theta, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{mA, cAct, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &nR3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        // Three parallel edges from nIn -> nLif with weights summing <= 1 carrying [1, 2^-53, 2^-53] when input = 2:
        // Use weights: 0.5 (-> 1.0), 2^-54 (-> 2^-53), 2^-54 (-> 2^-53).
        // Because routeAllocated prepends LIFO, put small weights first so head is 1.0 and tail is [2^-53, 2^-53]!
        const double wSmall = std::ldexp(1.0, -54);
        OgmrChannelDesc eS1{nIn, nLif, OGMR_EXIT_KIND_NONE, wSmall, kInf};
        OgmrChannelDesc eS2{nIn, nLif, OGMR_EXIT_KIND_NONE, wSmall, kInf};
        OgmrChannelDesc eBig{nIn, nLif, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        OgmrChannelDesc eOut{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eS1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eS2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eBig), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eOut), OGMR_STATUS_OK);
        // Connect nR1/nR2/nR3 from nIn with 0 weight so they aren't extra auto-INs (or omit them)
        OgmrChannelDesc d1{nIn, nR1, OGMR_EXIT_KIND_NONE, 0.0, kInf};
        OgmrChannelDesc d2{nIn, nR2, OGMR_EXIT_KIND_NONE, 0.0, kInf};
        OgmrChannelDesc d3{nIn, nR3, OGMR_EXIT_KIND_NONE, 0.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &d1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &d2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &d3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        double firedAmt = 0.0;
        OgmrAdapter adp{};
        adp.userdata = &firedAmt;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 2.0; // emits [1.0, 2^-53, 2^-53] onto nLif!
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
        EXPECT_DOUBLE_EQ(firedAmt, theta);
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
    //    (b) FIXED accumulates exact steady-state gain 0.5 = 1e308 / (2*1e308) and delivers 0.5 to OUT!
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

        // 7b. FIXED at dt = 1e308, amt = 1e308 -> exact steady-state gain 0.5 delivered to OUT!
        {
            double delivered = 0.0;
            OgmrAdapter adp{};
            adp.userdata = &delivered;
            adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return kInf; };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return 1e308;
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    *static_cast<double*>(ud) += info->budget;
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            OgmrRunDesc rdesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_FIXED};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, &rdesc, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1e308), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            EXPECT_NEAR(delivered, 0.5, 1e-12);
            ogmrRunRelease(run);
        }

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
            bool zSawSpill = false;
            double lastClamped = -1.0;
            double sinkSum = 0.0;
            bool testBudgetClamp = false;
        };
        auto runCase = [&](bool testBudget) {
            ZmState st;
            st.testBudgetClamp = testBudget;
            OgmrAdapter adp{};
            adp.userdata = &st;
            adp.openChannel = [](void*, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                return (info->direction == OGMR_CHANNEL_DIRECTION_IN) ? kInf : 1.0;
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                auto* s = static_cast<ZmState*>(ud);
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    ++s->inTick;
                    if (s->inTick == 1) return std::ldexp(1.0, 54);
                    (void)ogmrStepContextClose(sctx);
                    return 0.0;
                }
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    if (info->locus.size == 1 && static_cast<const char*>(info->locus.data)[0] == 'Z') {
                        s->zSawSpill = true;
                    }
                    s->sinkSum += info->budget;
                    return 0.0;
                }
                ++s->outTick;
                if (s->outTick == 1) return 0.0; // leaves q = 2^54 - 1
                if (s->testBudgetClamp) {
                    return std::ldexp(1.0, 54); // > budgetD = 2^54 - 2 -> clamps BOTH consumed & diag to 2^54 - 2!
                }
                const char z = 'Z';
                (void)ogmrStepContextAddMatch(sctx, OgmrBytesView{nullptr, 0}, 1.0);
                (void)ogmrStepContextAddMatch(sctx, OgmrBytesView{&z, 1}, 0.0);
                (void)ogmrStepContextClose(sctx);
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};
            adp.onDiagnostic = [](void* ud, const OgmrDiagnostic* d) {
                if (d->code == OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED) {
                    static_cast<ZmState*>(ud)->lastClamped = d->clamped;
                }
            };
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            ASSERT_EQ(ogmrRunStep(run, testBudget ? std::ldexp(1.0, 54) : 1.0), OGMR_STATUS_OK);
            assertLedgerBalanced(run);
            if (!testBudget) {
                EXPECT_FALSE(st.zSawSpill);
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
    friend void swap(ThrowAdlSwap&, ThrowAdlSwap&) {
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

        const ExactScalar pos2_1086 = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, 1087}); // exact +2^1086
        EXPECT_TRUE(pos2_1086.isFinite());
        ExactScalar neg2_1086;
        neg2_1086.sub(pos2_1086); // exact -2^1086
        EXPECT_TRUE(neg2_1086.isFinite());
        EXPECT_TRUE(neg2_1086.isNegative());
        // Direct sign/word comparison NEVER wraps (+2^1086) - (-2^1086)!
        EXPECT_EQ(pos2_1086.cmp(neg2_1086), 1);
        EXPECT_EQ(neg2_1086.cmp(pos2_1086), -1);

        // Signed overflow guard transitions cleanly to +/-Inf instead of silent two's-complement wrap
        ExactScalar ovf = pos2_1086;
        ovf.add(pos2_1086); // 2^1087 > max signed finite bit 2174
        EXPECT_FALSE(ovf.isFinite());
        EXPECT_GT(ovf.toDouble(), 0.0);

        ExactScalar ovfNeg = neg2_1086;
        ovfNeg.sub(pos2_1086); // exact two's-complement minimum -2^1087 (still negative!)
        EXPECT_TRUE(ovfNeg.isNegative());
        ovfNeg.sub(1.0); // crosses below -2^1087 -> transitions cleanly to -Inf instead of wrapping positive!
        EXPECT_FALSE(ovfNeg.isFinite());
        EXPECT_LT(ovfNeg.toDouble(), 0.0);

        const ExactScalar overTop = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, 1088}); // 2^1087 -> +Inf
        EXPECT_FALSE(overTop.isFinite());

        // Extreme ScaledPos exponents (INT64_MAX/MIN) never signed-overflow before range check
        const ExactScalar maxExpS = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, std::numeric_limits<int64_t>::max()});
        EXPECT_FALSE(maxExpS.isFinite());
        EXPECT_GT(maxExpS.toDouble(), 0.0);
        const ExactScalar minExpS = ExactScalar::fromScaledPos(ScaledPos{false, 0.5, std::numeric_limits<int64_t>::min()});
        EXPECT_TRUE(minExpS.isFinite());
        EXPECT_TRUE(minExpS.isZero());

        // Adding/subtracting large finite ExactScalar (+/-2^1086) to +Inf preserves +Inf (NEVER NaN!)
        ExactScalar infPlusFin = overTop;
        infPlusFin.add(neg2_1086);
        EXPECT_FALSE(infPlusFin.isFinite());
        EXPECT_TRUE(std::isinf(infPlusFin.toDouble()) && infPlusFin.toDouble() > 0.0);
        ExactScalar infMinusFin = overTop;
        infMinusFin.sub(pos2_1086);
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
            // Total continuous inflow = 1.5 * DBL_MAX; 99% leaks via NodeLeak (> 1.4 * DBL_MAX -> 2 flush slices!)
            EXPECT_GE(bfs.unhSteps, 2);
            EXPECT_GT(bfs.notified.cmp(kMaxD), 0); // Strictly > DBL_MAX delivered with zero truncation!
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
                // 1st crossing advances nodeDecayedDt[1] by tau0 (only 1 firing within fuel=4 budget!)
                EXPECT_GE(run->nodeDecayedDt[1], expectMinTau);
                EXPECT_LE(run->nodeDecayedDt[1], expectMaxTau);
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

} // namespace
