#include "ogmr/ogmr.h"
#include "runtime.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <map>
#include <new>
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

void checkHugeFixedPulse();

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

void checkFractionalFlowCap();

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

// Track all live bytes, including transient overlap during a successful reallocation.
struct AuditAllocator {
    size_t ops = 0;
    const uint32_t* watchFuel = nullptr;
    uint32_t dispatchFuel = 0;
    size_t commitAllocations = 0;
    size_t failAt = std::numeric_limits<size_t>::max();
    size_t live = 0;
    size_t liveBytes = 0;
    size_t peakBytes = 0;
    size_t totalBytes = 0;
    struct Block { size_t size, alignment; };
    std::map<void*, Block> blocks;
    size_t violations = 0;

    bool valid(void* p, size_t sz, size_t al) {
        const auto it = blocks.find(p);
        if (it != blocks.end() && it->second.size == sz && it->second.alignment == al) return true;
        ++violations;
        return false;
    }

    static void* OGMR_CALL allocFn(void* ud, size_t sz, size_t al) {
        auto& s = *static_cast<AuditAllocator*>(ud);
        if (s.watchFuel && *s.watchFuel == s.dispatchFuel) ++s.commitAllocations;
        if (s.ops++ >= s.failAt) return nullptr;
        if (!sz || !al || (al & (al - 1))) {
            ++s.violations;
            return nullptr;
        }
        void* p = ::operator new(sz, std::align_val_t{std::max(al, alignof(void*))}, std::nothrow);
        if (p) {
            ++s.live;
            if (reinterpret_cast<uintptr_t>(p) % al != 0 || !s.blocks.emplace(p, Block{sz, al}).second) {
                ++s.violations;
            }
            s.totalBytes += sz;
            s.liveBytes += sz;
            s.peakBytes = std::max(s.peakBytes, s.liveBytes);
        }
        return p;
    }
    static void OGMR_CALL freeFn(void* ud, void* ptr, size_t sz, size_t al) {
        auto& s = *static_cast<AuditAllocator*>(ud);
        if (!s.valid(ptr, sz, al)) return;
        s.blocks.erase(ptr);
        ::operator delete(ptr, std::align_val_t{std::max(al, alignof(void*))});
        --s.live;
        s.liveBytes -= sz;
    }
    static void* OGMR_CALL reallocFn(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t al) {
        if (!static_cast<AuditAllocator*>(ud)->valid(ptr, oldSz, al)) return nullptr;
        void* next = allocFn(ud, newSz, al);
        if (!next) return nullptr;
        std::memcpy(next, ptr, std::min(oldSz, newSz));
        freeFn(ud, ptr, oldSz, al);
        return next;
    }
    OgmrAllocator vtable() { return {this, allocFn, reallocFn, freeFn}; }
};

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

/* ========================================================================= */
/* ROUND 7: Round 4 audit counterexamples (Tracks 1-3)                       */
/* ========================================================================= */

void expectWithinTwoUlps(double actual, double expected) {
    if (std::isnormal(expected)) {
        EXPECT_GE(actual, std::nextafter(std::nextafter(expected, -kInf), -kInf));
        EXPECT_LE(actual, std::nextafter(std::nextafter(expected, kInf), kInf));
    } else {
        EXPECT_EQ(actual, expected);
    }
}

// Compare channels by opening order since separate runs use different handles.
struct ChannelEvent {
    char event;
    size_t ordinal;
    OgmrChannelDirection direction;
    OgmrMeasureId measure;
    OgmrConceptId conceptId;
    double dt, budget;
    int reason;
    std::string locus;
    bool operator==(const ChannelEvent&) const = default;
};

void PrintTo(const ChannelEvent& e, std::ostream* os) {
    *os << e.event << e.ordinal << " measure=" << e.measure << " concept=" << e.conceptId
        << " dt=" << std::hexfloat << e.dt << " budget=" << e.budget << std::defaultfloat
        << " reason=" << e.reason << " locus=" << ::testing::PrintToString(e.locus);
}

// Each case owns its graph and run so failures also exercise allocator cleanup.
struct Round7Graph {
    AuditAllocator memory;
    OgmrContext ctx = nullptr;
    OgmrLexiconBuilder lb = nullptr;
    OgmrLexicon lex = nullptr;
    OgmrPatternBuilder pb = nullptr;
    OgmrGraph graph = nullptr;
    OgmrRun run = nullptr;
    std::vector<OgmrMeasureId> m;
    OgmrConceptId out = 0, delay = 0, relay = 0;
    double relayB = kInf;
    OgmrAdapter adapter{};
    double inB = kInf, amount = 1.0, outB = kInf, delayB = kInf;
    double otherInB = kInf, otherAmount = 1.0;
    double inBudget = -1.0, delayDt = -1.0, delayBudget = -1.0;
    double topoB = -1.0, outDt = -1.0, delivered = 0.0, spill = 0.0;
    int inSteps = 0, outSteps = 0, spillSteps = 0, diagnostics = 0;
    int outOpens = 0, delayOpens = 0, delaySteps = 0;
    int commitProbes = 0;
    bool supplyBudget = false, keepInputs = false;

    void armCommitProbe() {
        ++commitProbes;
        memory.watchFuel = &run->activeTickFuel;
        memory.dispatchFuel = run->activeTickFuel;
    }
    bool sawGridUnit = false;
    size_t contacts = 0;
    size_t accepted = 0;
    bool rejectOut = false, consumeZero = false;
    std::vector<OgmrDiagnostic> diags;
    std::vector<std::pair<std::string, double>> merged;
    double matchSeconds = 0.0;
    std::vector<OgmrChannel> handles;
    std::vector<ChannelEvent> trace;

    template<class Info>
    void record(char event, const Info& info, double dt, double budget, int reason = 0) {
        const auto v = info.locus;
        if (v.size == 0u) {
            EXPECT_EQ(v.data, nullptr);
        } else {
            EXPECT_NE(v.data, nullptr);
        }
        if (event == 'O') handles.push_back(info.channel);
        const auto it = std::find(handles.begin(), handles.end(), info.channel);
        EXPECT_NE(it, handles.end());
        trace.push_back({event, static_cast<size_t>(it - handles.begin()), info.direction,
                         info.measureId, info.conceptId, dt, budget, reason, strFromView(v)});
    }

    explicit Round7Graph(size_t measureCount = 1, uint32_t fuel = 128u, double epsilon = 0.0)
        : m(measureCount) {
        OgmrAllocator vt = memory.vtable();
        OgmrContextDesc cd{&vt, fuel, epsilon};
        EXPECT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        for (size_t i = 0; i < measureCount; ++i) {
            const auto name = std::to_string(i);
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv(name.c_str()), &m[i]), OGMR_STATUS_OK);
        }
        out = addConcept("out");
        adapter.userdata = this;
        adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& w = *static_cast<Round7Graph*>(ud);
            w.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                return info->measureId == w.m[0] ? w.inB : w.otherInB;
            }
            if (info->conceptId == w.out) {
                ++w.outOpens;
                if (w.rejectOut) {
                    EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                }
                w.topoB = info->topologyBandwidth;
                return w.outB;
            }
            if (w.relay && info->conceptId == w.relay) return w.relayB;
            if (w.delay && info->conceptId == w.delay) {
                ++w.delayOpens;
                return w.delayB;
            }
            return kInf;
        };
        adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& w = *static_cast<Round7Graph*>(ud);
            w.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++w.inSteps;
                w.inBudget = info->budget;
                if (!w.keepInputs) {
                    EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                }
                if (w.supplyBudget) return info->budget;
                return info->measureId == w.m[0] ? w.amount : w.otherAmount;
            }
            if (w.delay && info->conceptId == w.delay) {
                ++w.delaySteps;
                w.delayDt = info->dTau;
                w.delayBudget = info->budget;
                return 0.0;
            }
            if (w.relay && info->conceptId == w.relay) return info->budget;
            if (info->conceptId == w.out) {
                ++w.outSteps;
                for (const auto& channel : w.run->outChannels) {
                    if (channel.handle == info->channel &&
                        channel.q.cmp(ogmr::detail::ExactScalar::smallestPositive()) == 0) {
                        w.sawGridUnit = true;
                    }
                }
                w.outDt = info->dTau;
                if (w.consumeZero) return 0.0;
                w.delivered += info->budget;
            } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++w.spillSteps;
                w.spill += info->budget;
            }
            return info->budget;
        };
        adapter.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            static_cast<Round7Graph*>(ud)->record('C', *info, 0.0, 0.0, info->reason);
        };
        adapter.onDiagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            auto& w = *static_cast<Round7Graph*>(ud);
            w.diags.push_back(*diag);
            ++w.diagnostics;
        };
    }
    ~Round7Graph() {
        ogmrRunRelease(run);
        ogmrGraphRelease(graph);
        ogmrPatternBuilderRelease(pb);
        ogmrLexiconRelease(lex);
        ogmrLexiconBuilderRelease(lb);
        ogmrContextRelease(ctx);
        EXPECT_EQ(memory.live, 0u);
        EXPECT_EQ(memory.violations, 0u);
        EXPECT_TRUE(memory.blocks.empty());
        EXPECT_EQ(memory.liveBytes, 0u);
    }
    Round7Graph(const Round7Graph&) = delete;
    Round7Graph& operator=(const Round7Graph&) = delete;

    OgmrConceptId addConcept(const char* name) {
        OgmrConceptId id = 0;
        OgmrConceptDesc desc{sv(name), OGMR_MEASURE_ID_NONE, 0u, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &desc, &id), OGMR_STATUS_OK);
        return id;
    }
    void convert(size_t from, size_t to, double rate, double loss = 0.0) {
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m[from], m[to], rate, loss), OGMR_STATUS_OK);
    }
    OgmrNodeId node(size_t measure = 0, double theta = 0.0, double gamma = 0.0, OgmrConceptId cid = 0) {
        if (!pb) {
            EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        }
        OgmrNodeDesc nd{m[measure], cid, theta, gamma, 0u, nullptr};
        OgmrNodeId id = 0;
        EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &id), OGMR_STATUS_OK);
        return id;
    }
    OgmrNodeId sink(size_t measure = 0) { return node(measure, 0.0, 0.0, out); }
    void edge(OgmrNodeId from, OgmrNodeId to, double weight = 1.0, double bw = kInf,
              OgmrExitKind kind = OGMR_EXIT_KIND_NONE) {
        OgmrChannelDesc channel{from, to, kind, weight, bw};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &channel), OGMR_STATUS_OK);
    }
    void start(OgmrStepMode mode = OGMR_STEP_MODE_FIXED, OgmrBytesView initialLocus = {}) {
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
        OgmrRunDesc desc{initialLocus, 0u, mode};
        ASSERT_EQ(ogmrRunCreate(graph, &adapter, &desc, &run), OGMR_STATUS_OK);
    }
    std::vector<ChannelEvent> events(OgmrChannelDirection direction, OgmrConceptId cid) const {
        std::vector<ChannelEvent> result;
        for (const auto& e : trace) {
            if (e.direction == direction && e.conceptId == cid) result.push_back(e);
        }
        return result;
    }

    // Compare the complete lifetime, including the ordinal on every callback.
    void expectChannel(OgmrChannelDirection dir, OgmrMeasureId measure, OgmrConceptId cid,
                       size_t ordinal, std::initializer_list<std::pair<double, double>> steps,
                       int closeReason, double openTopoB, std::string openLocus = {},
                       std::string stepLocus = {}, std::string closeLocus = {}) const {
        std::vector<ChannelEvent> actual;
        for (const auto& e : trace) {
            if (e.ordinal == ordinal) actual.push_back(e);
        }
        ASSERT_FALSE(actual.empty());
        std::vector<ChannelEvent> expected{{'O', ordinal, dir, measure, cid, 0.0, openTopoB, 0, openLocus}};
        for (auto [dt, budget] : steps)
            expected.push_back({'S', ordinal, dir, measure, cid, dt, budget, 0, stepLocus});
        if (closeReason >= 0)
            expected.push_back({'C', ordinal, dir, measure, cid, 0.0, 0.0, closeReason, closeLocus});
        EXPECT_EQ(actual, expected);
    }

    // Pin interleaving as well as the per-channel payloads, including nested spills.
    void expectOrder(const char* order) const {
        std::string actual;
        for (const auto& e : trace) {
            if (!actual.empty()) actual += ' ';
            actual += e.event;
            actual += std::to_string(e.ordinal);
        }
        EXPECT_EQ(actual, order) << ::testing::PrintToString(trace);
    }

    void expectSpill(OgmrMeasureId measure, double dt, double budget, bool closed = true) const {
        const auto spills = events(OGMR_CHANNEL_DIRECTION_OUT, OGMR_CONCEPT_ID_NONE);
        ASSERT_EQ(spills.size(), closed ? 3u : 2u);
        EXPECT_EQ(spillSteps, 1);
        expectChannel(OGMR_CHANNEL_DIRECTION_OUT, measure, OGMR_CONCEPT_ID_NONE, spills.front().ordinal,
                      {{dt, budget}}, closed ? OGMR_CLOSE_REASON_DEPLETED : -1, kInf);
    }

    void expectToken(size_t index, OgmrNodeId target, double amountExpected,
                     double rem, double span, bool continuous) const {
        ASSERT_LT(index, run->pendingTokens.size());
        const auto& tok = run->pendingTokens[index];
        EXPECT_EQ(tok.targetNode, target - 1);
        EXPECT_EQ(tok.amount.cmp(amountExpected), 0);
        EXPECT_EQ(tok.remDt, rem);
        EXPECT_EQ(tok.spanDt, span);
        EXPECT_EQ(tok.isContinuous, continuous);
    }

    void expectLimit(size_t count) const {
        ASSERT_EQ(diags.size(), count);
        for (const auto& diag : diags) EXPECT_EQ(diag.code, OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT);
    }

    // Finish the idle decay and check the same persistent leak channel closes.
    void drainLeak(double dt, double budget, double tailBudget) {
        expectSpill(m[0], dt, budget, false);
        keepInputs = false;
        amount = 0.0;
        ASSERT_NO_FATAL_FAILURE(step(2048.0));
        const auto leaks = events(OGMR_CHANNEL_DIRECTION_OUT, OGMR_CONCEPT_ID_NONE);
        ASSERT_EQ(leaks.size(), 4u);
        expectChannel(OGMR_CHANNEL_DIRECTION_OUT, m[0], 0, leaks.front().ordinal,
                      {{dt, budget}, {2048.0, tailBudget}}, OGMR_CLOSE_REASON_DEPLETED, kInf);
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
    }

    void step(double dt = 1.0) {
        ASSERT_EQ(ogmrRunStep(run, dt), OGMR_STATUS_OK);
        EXPECT_TRUE(run->isLedgerBalanced(0.0));
    }
};

void checkHugeFixedPulse() {
    using ogmr::detail::ExactScalar;
    Round7Graph w;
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
    Round7Graph w(2);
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

// A unit stream plus 2^-60 over the tick fires the first LIF with
// 2^-60 remaining (rounded to binary64). Its finite pipe starts at that
// crossing and feeds the target only during the short suffix.
void checkShortSuffix(double rate, double gamma) {
    constexpr double q = 0x1p-60;
    Round7Graph w(2);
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
        Round7Graph w;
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
        Round7Graph w;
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
        Round7Graph w(recover ? 3 : 2);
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
        Round7Graph w(hops + 1);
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
        Round7Graph w(2, 128u, epsilon);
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
        Round7Graph w(2, 128u, epsilon);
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
            Round7Graph w(2);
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
        Round7Graph w(2);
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
            Round7Graph w;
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
        Round7Graph w;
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
        Round7Graph w;
        const auto in = w.node(), unrelated = w.node(), matcher = w.sink(), target = w.node();
        for (size_t i = 0; i < count; ++i) w.edge(in, unrelated, 0x1p-11, 1.0);
        w.edge(in, matcher, 0.5);
        w.edge(matcher, target, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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

TEST(RuntimeConformance, Round8_AllRound5AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    using ogmr::detail::ScaledPos;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr double tiny = std::numeric_limits<double>::denorm_min();
    constexpr double belowOne = 1.0 - 0x1p-53;
    constexpr double aboveOne = 1.0 + 0x1p-52;

    // 8.1 (T1-R5-M1). r5HorizonGraph in Examples.lean. The pipe opens at
    // 3/5 and raises the rate at the middle LIF from 1/2 to 3/2.
    for (uint32_t fuel : {6u, 128u}) {
        Round7Graph w(1, fuel);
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
        Round7Graph w(1, fuel);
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
        Round7Graph w(2);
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
        Round7Graph w;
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
        Round7Graph w;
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
            Round7Graph w(1, 2u);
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
        Round7Graph w(1, 2u);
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
            Round7Graph w(5);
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
        Round7Graph w(3);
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
        Round7Graph w;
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
        Round7Graph w;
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
        Round7Graph w(2);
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
                Round7Graph w;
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
        Round7Graph w(3);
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
        Round7Graph w(1, 1u);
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
        Round7Graph w(2);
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

    // 8.11a (T3-R5-M2). Locate the allocation boundary by the committed
    // accumulator and pending token, independent of allocator call order.
    {
        size_t sites = 0, interruptedFires = 0, preFire = 0;
        std::vector<ChannelEvent> baseline, complete;
        ExactScalar baselineCharge;
        uint32_t finalFuel = 0;
        for (size_t pass = 0; pass <= sites; ++pass) {
            SCOPED_TRACE(pass);
            Round7Graph w(2);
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
            Round7Graph w;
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
        Round7Graph w(2);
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
        Round7Graph w(2);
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
        Round7Graph w;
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
        Round7Graph w;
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
            Round7Graph w;
            w.contacts = 1;
            const auto in = w.node(), matcher = w.sink(), target = w.node();
            w.edge(in, matcher);
            w.edge(matcher, target, 1.0, 1.0, OGMR_EXIT_KIND_MATCH);
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<Round7Graph*>(ud);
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
                RecordProperty("matchCalls", std::to_string(calls));
                RecordProperty("matchBytes", std::to_string(bytes));
                RecordProperty("matchPeak", std::to_string(w.memory.peakBytes));
            }
        }
    }

    // 8.15c. A six-hop conversion peaks at 2^3700 and leaves 2^2000 in
    // the second finite MATCH pipe. Exercise the normalized edge bound
    // directly on the core graph since public channel weights are <= 1.
    {
        Round7Graph w(7);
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
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round7Graph w(2);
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
        Round7Graph w;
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
        Round7Graph w;
        const auto in = w.node();
        w.edge(in, w.sink());
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->conceptId != world.out) return kInf;
            EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            return -1.0;
        };
        w.adapter.onDiagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round7Graph w;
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
            Round7Graph w(1, 12);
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
        Round7Graph w;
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
            Round7Graph w;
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
        Round7Graph w;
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
        Round7Graph w(1, 128, 0.1);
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
            Round7Graph w;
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
        Round7Graph w(4);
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
        Round7Graph w(finite ? 1 : 2);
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
        Round7Graph w;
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
        Round7Graph w(5);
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
        Round7Graph w(3);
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
        Round7Graph w;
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
        Round7Graph w(pipe ? 2 : 1);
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
        Round7Graph w(2);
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
            Round7Graph w;
            const auto lif = w.node(0, 3.0);
            w.edge(lif, w.sink());
            w.inB = 0.0;
            w.adapter.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries,
                                     OgmrLocusSink) -> OgmrBool {
                auto& world = *static_cast<Round7Graph*>(ud);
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
            Round7Graph w;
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
        Round7Graph w(2);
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
        Round7Graph w;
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
        Round7Graph w;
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
                Round7Graph w;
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
                Round7Graph w;
                w.contacts = count;
                const auto in = w.node(), matcher = w.sink();
                w.edge(in, matcher);
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<Round7Graph*>(ud);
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
    auto expectSource = [&](const Round7Graph& w, int parts) {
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
                Round7Graph w(1, 24);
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

        Round7Graph w(1, 24);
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
        Round7Graph w;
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
            Round7Graph w;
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
            Round7Graph w;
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
            Round7Graph w;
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
                auto& world = *static_cast<Round7Graph*>(ud);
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
        Round7Graph w(1, 12);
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
        Round7Graph x, y;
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
        Round7Graph w;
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
        Round7Graph w(5);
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
        Round7Graph w(2);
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
        Round7Graph w(2);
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
                Round7Graph w;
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
        Round7Graph w;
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
        Round7Graph w;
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
        Round7Graph w(2);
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
            Round7Graph w;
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
        Round7Graph w(1, 128, 0.1);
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
        Round7Graph w(1, fuel);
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
            auto& world = *static_cast<Round7Graph*>(ud);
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

    auto terminal = [](const Round7Graph& w, double absorbed, double unhandled) {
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
            Round7Graph w;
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
        Round7Graph w(1, stopBeforeFire ? 4u : 128u);
        const auto in = w.node(), lif = w.node(0, 1.0), out = w.sink();
        w.edge(in, lif, 0.5);
        w.edge(in, out, 0.5);
        w.edge(out, lif, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(lif, out);
        w.inB = 1.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
    struct MatchGraph : Round7Graph { Path path = Path::Self; };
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
                auto& world = *static_cast<Round7Graph*>(ud);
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
    struct RelayGraph : Round7Graph {
        OgmrExitKind kind;
        bool closeRelay = false, checkAlloc = false;
        size_t afterDispatch = SIZE_MAX;
        OgmrNodeId lif = 0;
        explicit RelayGraph(OgmrExitKind exit, uint32_t fuel = 128) : Round7Graph(2, fuel), kind(exit) {
            relay = addConcept("relay");
            convert(1, 0, 1.0);
            adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& w = *static_cast<RelayGraph*>(static_cast<Round7Graph*>(ud));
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
        Round7Graph w(5);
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
        Round7Graph w(3);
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
        Round7Graph w(3);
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
            Round7Graph w(1, 5);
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
        Round7Graph w(2);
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
        Round7Graph w;
        w.relay = w.addConcept("relay");
        const auto a = w.node(0, 0.5), relay = w.node(0, 0, 0, w.relay), b = w.node(0, 0.75);
        w.edge(a, relay, 1.0, 2.0);
        w.edge(relay, b, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(b, w.sink());
        w.inB = 1.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
                struct Equilibrium : Round7Graph { std::vector<double> parts; } w;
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
                    auto& world = *static_cast<Equilibrium*>(static_cast<Round7Graph*>(ud));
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
        Round7Graph w(3);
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
            struct Feedback : Round7Graph { double gain; } w;
            w.gain = gain;
            const bool flow = gain == 1.0;
            const auto in = w.node(), action = w.sink(), lif = w.node(0, 1.0);
            w.edge(in, action);
            w.edge(action, lif, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
            w.edge(action, lif, flow ? 0.5 : 1.0, kInf, flow ? OGMR_EXIT_KIND_FLOW : OGMR_EXIT_KIND_REST);
            w.edge(lif, action);
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<Feedback*>(static_cast<Round7Graph*>(ud));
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
                auto& world = *static_cast<Feedback*>(static_cast<Round7Graph*>(ud));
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
            struct Drain : Round7Graph {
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
                auto& world = *static_cast<Drain*>(static_cast<Round7Graph*>(ud));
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
                auto& world = *static_cast<Drain*>(static_cast<Round7Graph*>(ud));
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
            Round7Graph w;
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
            Round7Graph w;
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
        Round7Graph w(4);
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
        Round7Graph w;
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
        Round7Graph w;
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
        Round7Graph w;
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
        Round7Graph w;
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
        Round7Graph w(1, 7u);
        const auto a = w.node(), b = w.node(), lif = w.node(0, 50.0);
        w.edge(a, lif);
        w.edge(b, lif, 1.0, 1.0);
        w.edge(lif, w.sink());
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round7Graph w(3);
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
            struct FeedbackGraph : Round7Graph {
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
                auto& world = *static_cast<FeedbackGraph*>(static_cast<Round7Graph*>(ud));
                world.record('O', *info, 0.0, info->topologyBandwidth);
                if (info->conceptId == world.out) {
                    if (++world.outOpens == 1)
                        EXPECT_EQ(ogmrOpenContextSetLocus(oc, bvStr("B")), OGMR_STATUS_OK);
                    world.probeCommit();
                }
                return kInf;
            };
            w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                auto& world = *static_cast<FeedbackGraph*>(static_cast<Round7Graph*>(ud));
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
                auto& world = *static_cast<FeedbackGraph*>(static_cast<Round7Graph*>(ud));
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
                    struct Drain : Round7Graph { bool match, close; } w;
                    w.match = match;
                    w.close = close;
                    const auto in = w.node();
                    w.edge(in, w.sink(), 1.0, 2.0);
                    w.outB = 1.0;
                    w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                        auto& world = *static_cast<Drain*>(static_cast<Round7Graph*>(ud));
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
            Round7Graph w;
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
        Round7Graph w(4);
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
        Round7Graph w(rate ? 2 : 1);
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
        Round7Graph w;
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
        Round7Graph w;
        const auto lif = w.node(0, 1.25, 1.0);
        w.edge(lif, w.sink());
        w.inB = 1.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round7Graph w(1, 8u);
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
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (world.relay && info->direction == OGMR_CHANNEL_DIRECTION_IN && world.handles.size() <= 2)
                return 1.0;
            if (world.relay && info->conceptId == world.relay)
                EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round7Graph w;
        const auto a = w.node(), b = w.node(), lif = w.node(0, 1.0, gamma);
        w.edge(a, lif);
        w.edge(b, lif);
        w.edge(lif, w.sink());
        const double dt = gamma == 1024.0 ? 1.0 : 0.25;
        constexpr double initial = 1.0 - 0x1p-53;
        constexpr double extra = 0x1p-1020;
        w.inB = gamma;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round7Graph w(2);
        const double rate = variant > 0 ? 3.0 : 2.0;
        w.convert(0, 1, rate);
        w.relay = w.addConcept("downstream");
        const auto in = w.node(), action = w.sink(1), child = w.node(1, 0, 0, w.relay);
        w.edge(in, action);
        w.edge(action, child, 1.0, maxD, OGMR_EXIT_KIND_REST);
        w.outB = maxD;
        w.amount = variant < 0 ? std::nextafter(maxD, 0.0) : maxD;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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

// Round 14 checks both sides of each measure independently, including
// exact charge that cannot be observed in a binary64 callback.
struct Round14Graph : Round7Graph {
    using Round7Graph::Round7Graph;
    using Kind = ogmr::detail::UnhandledKeyKind;
    using Steps = std::initializer_list<std::pair<double, double>>;

    void balance(uint32_t i, const auto& input, const auto& absorbed, const auto& lost,
                 const auto& held, const auto& convertedIn, const auto& convertedOut) const {
        SCOPED_TRACE(i);
        ASSERT_LT(i, run->ledger.size());
        const auto& l = run->ledger[i];
        EXPECT_EQ(l.inflow.cmp(input), 0);
        EXPECT_EQ(l.absorbed.cmp(absorbed), 0);
        EXPECT_EQ(l.unhandled.cmp(lost), 0);
        EXPECT_EQ(run->physicalHeldExact(i).cmp(held), 0);
        EXPECT_EQ(l.convIn.cmp(convertedIn), 0);
        EXPECT_EQ(l.convOut.cmp(convertedOut), 0);
        EXPECT_TRUE(run->isLedgerBalanced(0.0));
    }

    void single(const auto& input, const auto& absorbed, const auto& lost, const auto& held) const {
        ASSERT_EQ(run->ledger.size(), 1u);
        balance(0, input, absorbed, lost, held, 0.0, 0.0);
    }

    void checkState(OgmrRunState state, size_t limits = 0) const {
        EXPECT_EQ(ogmrRunGetState(run), state);
        EXPECT_TRUE(run->pendingTokens.empty());
        expectLimit(limits);
    }

    void channel(size_t ordinal, OgmrConceptId id, Steps steps, int reason,
                 double topo = kInf, const char* locus = "L", size_t measure = 0) const {
        expectChannel(ordinal ? OGMR_CHANNEL_DIRECTION_OUT : OGMR_CHANNEL_DIRECTION_IN,
                      m.at(measure), id, ordinal, steps, reason, topo, locus, locus, locus);
    }

    void terminal(size_t index, size_t ordinal, Kind kind, OgmrNodeId nodeId, bool closed) const {
        ASSERT_LT(index, run->unhandledChs.size());
        const auto& u = run->unhandledChs[index];
        ASSERT_LT(ordinal, handles.size());
        ASSERT_NE(u.handle, nullptr);
        EXPECT_EQ(u.handle, handles[ordinal]);
        EXPECT_EQ(u.channelId, u.handle->channelId);
        EXPECT_EQ(u.closed, closed);
        EXPECT_FALSE(u.isDiscreteCarryover);
        EXPECT_TRUE(u.pendingAmt.isZero());
        ASSERT_LT(u.keyIdx, run->unhandledKeys.size());
        const auto& key = run->unhandledKeys[u.keyIdx];
        EXPECT_EQ(key.kind, kind);
        EXPECT_EQ(key.a, nodeId - 1);
    }

    void returnAll(bool match) {
        consumeZero = true;
        if (!match) return;
        adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& w = *static_cast<Round7Graph*>(ud);
            w.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (!w.keepInputs) EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return w.amount;
            }
            if (info->conceptId == w.out) {
                ++w.outSteps;
                EXPECT_EQ(ogmrStepContextAddMatch(sc, info->locus, 1.0), OGMR_STATUS_OK);
                return 0.0;
            }
            return info->budget;
        };
    }
};

// In 14.8 and 15.4 the first window has rate 768 + 2^-1088 / 1.5.
// The crossing occurs before the end of either window.
constexpr double kCrossingUpper = 0x1.fb76568d9009fp-1;

void expectSurplusCrossing(const Round14Graph& w) {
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

struct FlowGraph : Round14Graph {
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
    using Kind = Round14Graph::Kind;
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
                    Round14Graph w(1, fuel);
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
            Round14Graph w;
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
            Round14Graph w(1, 128, 1.0 / 3.0);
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
            Round14Graph w(3);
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
                Round14Graph w;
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
        Round14Graph w(5);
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
            Round14Graph w;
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
                auto& world = *static_cast<Round7Graph*>(ud);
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
            Round14Graph w;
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
                auto& world = *static_cast<Round7Graph*>(ud);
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
        Round14Graph w;
        const auto a = w.node(), b = w.node(), c = w.node(0, 4.0);
        const auto target = w.node(0, 2.0);
        w.edge(a, target);
        w.edge(b, target, 1.0, 1.0);
        w.edge(c, target);
        w.edge(target, w.sink());
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                const char tag = static_cast<char>('A' + world.handles.size() - 1);
                EXPECT_EQ(ogmrOpenContextSetLocus(oc, {&tag, 1u}), OGMR_STATUS_OK);
            }
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round14Graph w;
        const auto a = w.node(), b = w.node(), lif = w.node(0, 1.0, 768.0);
        w.edge(a, lif);
        w.edge(b, lif, 0x1p-88);
        w.edge(lif, w.sink());
        w.inB = 1024.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
            auto& world = *static_cast<FlowGraph*>(static_cast<Round7Graph*>(ud));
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
            Round14Graph w;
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
            Round14Graph w;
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
    using Kind = Round14Graph::Kind;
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
                Round14Graph w(1, 128, small ? 0.0 : 0.125);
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
            Round14Graph w(1, 4096);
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
            Round14Graph w;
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
                auto& world = *static_cast<Round7Graph*>(ud);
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
        Round14Graph w;
        const auto a = w.node(), b = w.node(), c = w.node(), lif = w.node(0, 1.0, 768.0);
        w.edge(a, lif);
        w.edge(b, lif, 0x1p-88);
        w.edge(c, lif, 1.0, 256.0);
        w.edge(lif, w.sink());
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN)
                return info->channel->stateIndex == 2 ? kInf : 1024.0;
            if (info->conceptId == world.out) ++world.outOpens;
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
            auto& world = *static_cast<FlowGraph*>(static_cast<Round7Graph*>(ud));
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
        Round14Graph w;
        const auto in = w.node(), out = w.sink(), rest = w.node(0, 4.0);
        w.edge(in, out);
        w.edge(out, rest, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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

struct Round16Graph : Round14Graph {
    using Round14Graph::Round14Graph;
    using ExactScalar = ogmr::detail::ExactScalar;

    bool fired(OgmrNodeId nodeId) const {
        return std::any_of(run->streamKeys.begin(), run->streamKeys.end(), [&](const auto& key) {
            return key.kind == ogmr::detail::StreamKeyKind::LifPulse && key.id == nodeId - 1;
        });
    }

    void splitWeight(OgmrNodeId in, OgmrNodeId target) {
        edge(in, target, 0.5 - 0x1p-34);
        edge(in, target, 0x1p-34 - 0x1p-67);
    }

    // A merge's position in the channel trace and its ordered payload
    // together determine the full callback sequence.
    std::vector<std::pair<size_t, uint32_t>> merges;
    bool rejectLargeMerge = false;
    void observe(bool rejectLarge) {
        rejectLargeMerge = rejectLarge;
        adapter.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries,
                               OgmrLocusSink sink) -> OgmrBool {
            auto& w = *static_cast<Round16Graph*>(static_cast<Round7Graph*>(ud));
            w.merges.emplace_back(w.trace.size(), count);
            for (uint32_t i = 0; i < count; ++i)
                w.merged.emplace_back(strFromView(entries[i].locus), entries[i].weight);
            w.consumeZero = w.rejectLargeMerge && count > 5;
            EXPECT_EQ(ogmrLocusSinkWrite(sink, bvStr("p")), OGMR_STATUS_OK);
            return OGMR_TRUE;
        };
    }

    // Read the ledger during each terminal callback. Its binary64 budget
    // alone cannot distinguish the subnormal balances during the flush.
    std::vector<ExactScalar> debits;
    decltype(adapter.stepChannel) originalStep = adapter.stepChannel;
    void traceDebits() {
        adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& w = *static_cast<Round16Graph*>(static_cast<Round7Graph*>(ud));
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && !info->conceptId)
                w.debits.push_back(w.run->ledger[0].unhandled);
            return w.originalStep(ud, info, sc);
        };
    }
};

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
            Round16Graph w(1, 128, epsilon);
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
        Round16Graph w;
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
            Round16Graph w(1, 128, 1e-9);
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
        Round16Graph w(1, 128, 1e-9);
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
            Round16Graph w(2, 128, 1e-9);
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
        Round16Graph w(1, 3);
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
        Round16Graph w;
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
        Round16Graph w;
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

struct Round17Graph : Round16Graph {
    using Round16Graph::Round16Graph;

    // Seed the scheduler with independent, simultaneously ready windows.
    // Zero external supply keeps all credits attributable to these tokens.
    void inject(OgmrNodeId lif, double rem, double span, double quantity, bool clean = true) {
        auto& token = run->pendingTokens.emplace_back(run->alloc);
        token.targetNode = lif - 1;
        token.remDt = rem;
        token.spanDt = span;
        token.isContinuous = span > 0.0;
        token.cleanCredit = clean;
        token.amount.set(quantity);
        token.refScale.set(quantity);
        token.locus.assign(bvStr("L"));
        run->ledger[0].inflow.add(quantity);
    }

    void noOutput() const {
        EXPECT_EQ(outOpens, 0);
        EXPECT_EQ(outSteps, 0);
        EXPECT_TRUE(events(OGMR_CHANNEL_DIRECTION_OUT, out).empty());
        EXPECT_TRUE(run->ledger[0].absorbed.isZero());
    }

    // Buffers are allocated lazily. Verify that the finite edge exists
    // even when the atom takes the exit without ever entering the pipe.
    void emptyLoop(OgmrNodeId router, double bandwidth) const {
        const auto& edges = graph->outEdgeIndices[router - 1];
        const auto loop = std::find_if(edges.begin(), edges.end(), [&](auto id) {
            return graph->edges[id].toNode == router - 1;
        });
        ASSERT_NE(loop, edges.end());
        EXPECT_EQ(graph->edges[*loop].bandwidth, bandwidth);
        EXPECT_EQ(graph->edges[*loop].weight.cmp(0.5), 0);
        EXPECT_TRUE(run->tickSteppedEdges.empty());
        for (const auto& b : run->intBufs) {
            EXPECT_EQ(b.edgeId, *loop);
            EXPECT_TRUE(b.q.isZero());
        }
    }
};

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
            Round17Graph w;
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
        Round17Graph w;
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
                Round17Graph w(1, pause ? 2u : 128u);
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
            Round17Graph w;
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
        Round17Graph w;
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
        Round17Graph w(1, 8);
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
        Round17Graph w;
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
        Round17Graph w(1, 3);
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
            Round17Graph w;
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
        Round17Graph w;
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
        Round17Graph w(1, 8);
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

TEST(RuntimeConformance, Round19_AllRound16AuditCounterexamples) {
    using ogmr::detail::ExactScalar;
    constexpr auto fixed = OGMR_STEP_MODE_FIXED;
    constexpr auto exact = OGMR_STEP_MODE_EXACT_SUBSTEP;
    constexpr auto finished = OGMR_RUN_STATE_FINISHED;
    constexpr auto depleted = OGMR_CLOSE_REASON_DEPLETED;

    // 19.1a (T3-R16-H1). Two-router delayed deficit cycle: A -> B (B=1), B -> A (w=0.5, inf).
    // B has delayDist == 1 and must still floor once the recirculating atom hits 2^-1088.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        Round17Graph w;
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
        Round17Graph w;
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
        Round17Graph w(2);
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
        Round17Graph w(1, 10);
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
            Round17Graph w;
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) {
                        EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("L"), 0.5), OGMR_STATUS_OK);
                        return 0.0;
                    }
                    return world.originalStep(ud, info, sc);
                };
            } else {
                w.edge(out, out, 0.5, 1.0, OGMR_EXIT_KIND_REST);
                w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
                    auto& world = *static_cast<Round7Graph*>(ud);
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
        Round17Graph w(2);
        w.convert(0, 1, 1.0);
        w.convert(1, 0, 0.5);
        const auto in = w.node(0), out = w.sink(0), b = w.node(1);
        w.edge(in, out);
        w.edge(out, b, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(b, out);
        w.consumeZero = true;
        w.inB = 1.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round17Graph w;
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
            Round17Graph w;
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
            Round17Graph w;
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round7Graph*>(ud);
                    world.record('O', *info, 0.0, info->topologyBandwidth);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out)
                        EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                    return kInf;
                };
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round7Graph*>(ud);
                    world.record('O', *info, 0.0, info->topologyBandwidth);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay)
                        EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                    return kInf;
                };
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
            Round17Graph w;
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
                        auto& world = *static_cast<Round7Graph*>(ud);
                        world.record('O', *info, 0.0, info->topologyBandwidth);
                        if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay)
                            EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                        return kInf;
                    };
                }
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
            Round17Graph w;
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
            Round17Graph w;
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
            Round17Graph w;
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
        Round16Graph w(1, 6, 1e-9);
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
            Round17Graph w;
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
            Round17Graph w;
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
                    world.record('O', *info, 0.0, info->topologyBandwidth);
                    if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.relay) {
                        EXPECT_EQ(ogmrOpenContextClose(oc), OGMR_STATUS_OK);
                    }
                    return kInf;
                };
                w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
            Round17Graph w;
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                    auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
        Round16Graph w(1, 3, 0.0);
        const auto A = w.node(), B = w.node(), W = w.sink(), L = w.node(0, 2.0, 1.0);
        w.edge(A, W, 1.0, kInf);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.edge(B, L, 1.0, 1.0);
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == world.out) return 2.0;
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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

    // 19.15 (T3-R29-H1):
    //  0) Parallel-edge phase-locked ring A->B->C->A with [F,I], [I,F], [F,I] REST edges (all rejected on open);
    //  1) Non-parallel equal-degree ring where only A->B1(I)->C2(I)->A(I) is zero-time (tests global-turn mixing).
    for (int kind = 0; kind < 2; ++kind) {
        SCOPED_TRACE(kind);
        for (auto mode : {fixed, exact}) {
            SCOPED_TRACE(mode);
            Round17Graph w;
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
                auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
        Round16Graph w(1, 4, 0.0);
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
            Round17Graph w;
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
                auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
                auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
        Round16Graph w(1, 4, 0.0);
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
        Round17Graph w;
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
            auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
        Round16Graph w(1, 3, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 12.0);
        w.edge(R, L, 0.5, 32.0);
        w.edge(R, W, 0.25, 32.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 64.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round17Graph w;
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
            auto& world = *static_cast<Round17Graph*>(static_cast<Round7Graph*>(ud));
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
        Round16Graph w(1, 3, 0.0);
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
        Round16Graph w(1, 3, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 3.0);
        w.edge(R, L, 0.5, 10.0);
        w.edge(R, W, 0.25, 10.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 20.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round16Graph w(1, 3, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 4.0);
        w.edge(R, L, 0.25, kInf);
        w.edge(R, W, 0.25, kInf);
        w.edge(R, L, 0.5, 8.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.inB = 16.0;
        w.amount = 16.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round16Graph w(1, 4, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 17.0);
        w.edge(R, W, 0.25, 32.0);
        w.edge(R, L, 0.5, 32.0);
        w.edge(R, L, 0.125, 8.0);
        w.edge(R, L, 0.125, kInf);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 64.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round16Graph w(1, 3, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 3.0, 1.0);
        w.edge(R, L, 0.5, 10.0);
        w.edge(R, W, 0.25, 10.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 20.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round16Graph w(1, 3, 0.0);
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
        Round16Graph w(1, 4, 0.0);
        const auto R = w.node(), W = w.sink(), L = w.node(0, 1.0 + 0x1p-52);
        w.edge(R, L, 0.5, 4.0);
        w.edge(R, W, 0.25, 4.0);
        w.edge(R, L, 0.125, kInf);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 8.0;
        w.observe(false);
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round16Graph::ExactScalar expectedClean(1.0);
        expectedClean.add(Round16Graph::ExactScalar(0x1p-53));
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
        Round16Graph w(1, 128, 0.5);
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
            Round16Graph w(1, 128, 1.0 / 32.0);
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
            Round16Graph w(1, 128, 1.0 / 64.0);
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
        Round16Graph w(1, 5, 0.0);
        const auto R = w.node(), C = w.node(0, 8.0), W = w.sink(), L = w.node(0, 15.75);
        w.edge(R, L, 0.5, 32.0);
        w.edge(R, C, 0.125, 32.0);
        w.edge(C, L, 0.375, 4.0);
        w.edge(C, W, 0.25, 4.0);
        w.edge(C, L, 0.375, 4.0);
        w.edge(W, L, 1.0, kInf, OGMR_EXIT_KIND_REST);
        w.amount = 64.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext oc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round16Graph w(1, 5, 0.0);
        const auto A = w.node(), B = w.node(), C = w.node(0, 32.0), L = w.node(0, 56.0);
        w.edge(A, L, 0.25, 32.0);
        w.edge(B, C, 0.5, 128.0);
        w.edge(B, L, 0.5, 64.0);
        w.edge(C, L, 1.0, kInf);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round16Graph w(1, 8, 0.0);
        const auto A = w.node(), B = w.node(), C = w.node();
        const auto D = w.node(), E = w.node(), X = w.node(0, 24.0), L = w.node(0, 128.0);
        w.edge(A, D, 1.0, kInf);
        w.edge(D, E, 1.0, kInf);
        w.edge(E, L, 1.0, 32.0);
        w.edge(B, L, 1.0, 64.0);
        w.edge(C, X, 1.0, 192.0);
        w.edge(X, L, 1.0, 64.0);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round16Graph w(1, 8, 0.0);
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
            auto& world = *static_cast<Round7Graph*>(ud);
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
            auto& world = *static_cast<Round16Graph*>(static_cast<Round7Graph*>(ud));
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

    // 19.24a (T3-R38-M1): over-unity MATCH normalization (pool 25, gains 7 and 18) must
    // compute exact dyadic shares 7 and 18 (not 7 + 2^-50 / 18 - 2^-50) inside noexcept commit(),
    // so downstream effB=7 channel for "m1" depletes to 0 and closes on Tick 1.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        Round16Graph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink(), D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, D, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
        w.amount = 25.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0 &&
                info->conceptId != world.out) {
                return 7.0;
            }
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 25.0;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m1"), 7.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m2"), 18.0), OGMR_STATUS_OK);
                return 0.0;
            }
            return info->budget;
        };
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
        Round16Graph w(1, 8, 0.0);
        const auto A = w.node(), B = w.node(), C = w.node();
        const auto D = w.node(), E = w.node(), X = w.node(0, 14.0), L = w.node(0, 128.0);
        w.edge(A, D, 1.0, kInf);
        w.edge(D, E, 1.0, kInf);
        w.edge(E, L, 1.0, 32.0);
        w.edge(B, L, 1.0, 64.0);
        w.edge(C, X, 1.0, 128.0);
        w.edge(X, L, 1.0, 64.0);
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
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
        Round16Graph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink(), D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, D, 0.6, kInf, OGMR_EXIT_KIND_MATCH);
        w.amount = 25.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 25.0;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m1"), 1.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m2"), 2.0), OGMR_STATUS_OK);
                world.armCommitProbe();
                return 0.0;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.memory.watchFuel = nullptr;
        EXPECT_EQ(w.commitProbes, 1);
        EXPECT_EQ(w.memory.commitAllocations, 0u);
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        ASSERT_EQ(w.diags.size(), 1u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_EQ(w.diags[0].reported, 3.0);
        EXPECT_EQ(w.diags[0].clamped, 1.0);
        // Binary64 0.6 = 5404319552844595 / 2^53 < 3/5; exact downward-safe budgets are
        // nextafter(5.0, 0.0) and nextafter(10.0, 0.0).
        const double expM1 = std::nextafter(5.0, 0.0);
        const double expM2 = std::nextafter(10.0, 0.0);
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, cDown)) {
            if (ev.event == 'S') stepByLocus.emplace_back(ev.locus, ev.budget);
            if (ev.event == 'C') {
                EXPECT_EQ(ev.reason, OGMR_CLOSE_REASON_DEPLETED);
                closeLoci.push_back(ev.locus);
            }
        }
        ASSERT_EQ(stepByLocus.size(), 2u);
        EXPECT_EQ(stepByLocus[0].first, "m1");
        EXPECT_EQ(stepByLocus[0].second, expM1);
        EXPECT_EQ(stepByLocus[1].first, "m2");
        EXPECT_EQ(stepByLocus[1].second, expM2);
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m1", "m2"}));
        ExactScalar expAbs(expM1);
        expAbs.add(ExactScalar(expM2));
        ExactScalar expUnh(25.0);
        expUnh.sub(expAbs);
        EXPECT_EQ(w.run->ledger[0].inflow.cmp(25.0), 0);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(expAbs), 0);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(expUnh), 0);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }

    // 19.25b (T3-R39-M1 / T4-FINAL-M1 / T4-FINAL-L1): over-unity MATCH gains (1, 2, 3) with pool 2
    // yield exact slot 3 == 1.0 and downward-safe slots 1/3 and 2/3; pin all three loci, depleted
    // closes, absorbed/unhandled partition, MATCH_GAIN_CLAMPED diagnostic, and 0 commit allocations.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        Round16Graph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink(), D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, D, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
        w.amount = 2.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0 &&
                info->conceptId != world.out) {
                return 1.0;
            }
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 2.0;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m1"), 1.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m2"), 2.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m3"), 3.0), OGMR_STATUS_OK);
                world.armCommitProbe();
                return 0.0;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.memory.watchFuel = nullptr;
        EXPECT_EQ(w.commitProbes, 1);
        EXPECT_EQ(w.memory.commitAllocations, 0u);
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        ASSERT_EQ(w.diags.size(), 1u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_EQ(w.diags[0].reported, 6.0);
        EXPECT_EQ(w.diags[0].clamped, 1.0);
        // Exact downward-safe binary64 projections of 1/3, 2/3, and 1.
        constexpr double expM1 = 0x1.5555555555555p-2;
        constexpr double expM2 = 0x1.5555555555555p-1;
        constexpr double expM3 = 1.0;
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, cDown)) {
            if (ev.event == 'S') stepByLocus.emplace_back(ev.locus, ev.budget);
            if (ev.event == 'C') {
                EXPECT_EQ(ev.reason, OGMR_CLOSE_REASON_DEPLETED);
                closeLoci.push_back(ev.locus);
            }
        }
        ASSERT_EQ(stepByLocus.size(), 3u);
        EXPECT_EQ(stepByLocus[0].first, "m1");
        EXPECT_EQ(stepByLocus[0].second, expM1);
        EXPECT_EQ(stepByLocus[1].first, "m2");
        EXPECT_EQ(stepByLocus[1].second, expM2);
        EXPECT_EQ(stepByLocus[2].first, "m3");
        EXPECT_EQ(stepByLocus[2].second, expM3);
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m1", "m2", "m3"}));
        ExactScalar expAbs(expM1);
        expAbs.add(ExactScalar(expM2));
        expAbs.add(ExactScalar(expM3));
        ExactScalar expUnh(2.0);
        expUnh.sub(expAbs);
        EXPECT_EQ(w.run->ledger[0].inflow.cmp(2.0), 0);
        EXPECT_EQ(w.run->ledger[0].absorbed.cmp(expAbs), 0);
        EXPECT_EQ(w.run->ledger[0].unhandled.cmp(expUnh), 0);
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
    }

    // 19.25c (T3-R39-M2): pool 8, gains (1, 2), MATCH edge weight 0.75, downstream effB=4
    // must preserve exact rational cancellation (`8 * (1/3) * (3/4) = 2` and `4`), publishing
    // exact per-locus budgets [2.0, 4.0], closing both channels depleted on Tick 1, and 0 commit allocs.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        Round16Graph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink(), D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, D, 0.75, kInf, OGMR_EXIT_KIND_MATCH);
        w.amount = 8.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0 &&
                info->conceptId != world.out) {
                return 4.0;
            }
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 8.0;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m1"), 1.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m2"), 2.0), OGMR_STATUS_OK);
                world.armCommitProbe();
                return 0.0;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.memory.watchFuel = nullptr;
        EXPECT_EQ(w.commitProbes, 1);
        EXPECT_EQ(w.memory.commitAllocations, 0u);
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        ASSERT_EQ(w.diags.size(), 1u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_EQ(w.diags[0].reported, 3.0);
        EXPECT_EQ(w.diags[0].clamped, 1.0);
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, cDown)) {
            if (ev.event == 'S') stepByLocus.emplace_back(ev.locus, ev.budget);
            if (ev.event == 'C') {
                EXPECT_EQ(ev.reason, OGMR_CLOSE_REASON_DEPLETED);
                closeLoci.push_back(ev.locus);
            }
        }
        ASSERT_EQ(stepByLocus.size(), 2u);
        EXPECT_EQ(stepByLocus[0].first, "m1");
        EXPECT_EQ(stepByLocus[0].second, 2.0);
        EXPECT_EQ(stepByLocus[1].first, "m2");
        EXPECT_EQ(stepByLocus[1].second, 4.0);
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m1", "m2"}));
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(8.0, 6.0, 2.0, 0.0);
    }

    // 19.26a (T3-R40-M1 variant 1 / T4-FINAL-M1): pool 8, gains (1, 2), two finite MATCH edges
    // each with weight 0.5 and bandwidth 4 must conserve exact aggregate 4 on BOTH shared finite
    // queues with 0 commit allocations, publishing exact budgets 4.0 and FINISHED on Tick 1.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        Round16Graph w(1, 128, 0.0);
        const auto cDownA = w.addConcept("downA");
        const auto cDownB = w.addConcept("downB");
        const auto in = w.node(), W = w.sink();
        const auto DA = w.node(0, 0, 0, cDownA);
        const auto DB = w.node(0, 0, 0, cDownB);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, DA, 0.5, 4.0, OGMR_EXIT_KIND_MATCH);
        w.edge(W, DB, 0.5, 4.0, OGMR_EXIT_KIND_MATCH);
        w.amount = 8.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 8.0;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m1"), 1.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m2"), 2.0), OGMR_STATUS_OK);
                world.armCommitProbe();
                return 0.0;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.memory.watchFuel = nullptr;
        EXPECT_EQ(w.commitProbes, 1);
        EXPECT_EQ(w.memory.commitAllocations, 0u);
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        ASSERT_EQ(w.diags.size(), 1u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_EQ(w.diags[0].reported, 3.0);
        EXPECT_EQ(w.diags[0].clamped, 1.0);
        for (const auto cid : {cDownA, cDownB}) {
            std::vector<std::pair<std::string, double>> stepByLocus;
            std::vector<std::string> closeLoci;
            for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, cid)) {
                if (ev.event == 'S') stepByLocus.emplace_back(ev.locus, ev.budget);
                if (ev.event == 'C') {
                    EXPECT_EQ(ev.reason, OGMR_CLOSE_REASON_DEPLETED);
                    closeLoci.push_back(ev.locus);
                }
            }
            ASSERT_EQ(stepByLocus.size(), 1u);
            EXPECT_EQ(stepByLocus[0].first, "m2");
            EXPECT_EQ(stepByLocus[0].second, 4.0);
            EXPECT_EQ(closeLoci, (std::vector<std::string>{"m2"}));
        }
        for (const auto& ib : w.run->intBufs) {
            EXPECT_TRUE(ib.q.isZero());
        }
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(8.0, 8.0, 0.0, 0.0);
    }

    // 19.26b (T3-R40-M1 variant 2 / T4-FINAL-M1): pool 8, gains (1, 2), single partially allocated
    // finite MATCH edge (weight 0.5, bandwidth 4) must route exact aggregate 4 and spill exact
    // aggregate 4 with 0 commit allocations, draining completely and finishing on Tick 1.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        Round16Graph w(1, 128, 0.0);
        const auto cDownA = w.addConcept("downA");
        const auto in = w.node(), W = w.sink(), DA = w.node(0, 0, 0, cDownA);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, DA, 0.5, 4.0, OGMR_EXIT_KIND_MATCH);
        w.amount = 8.0;
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 8.0;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m1"), 1.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m2"), 2.0), OGMR_STATUS_OK);
                world.armCommitProbe();
                return 0.0;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.memory.watchFuel = nullptr;
        EXPECT_EQ(w.commitProbes, 1);
        EXPECT_EQ(w.memory.commitAllocations, 0u);
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        ASSERT_EQ(w.diags.size(), 1u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_EQ(w.diags[0].reported, 3.0);
        EXPECT_EQ(w.diags[0].clamped, 1.0);
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, cDownA)) {
            if (ev.event == 'S') stepByLocus.emplace_back(ev.locus, ev.budget);
            if (ev.event == 'C') {
                EXPECT_EQ(ev.reason, OGMR_CLOSE_REASON_DEPLETED);
                closeLoci.push_back(ev.locus);
            }
        }
        ASSERT_EQ(stepByLocus.size(), 1u);
        EXPECT_EQ(stepByLocus[0].first, "m2");
        EXPECT_EQ(stepByLocus[0].second, 4.0);
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m2"}));
        for (const auto& ib : w.run->intBufs) {
            EXPECT_TRUE(ib.q.isZero());
        }
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(8.0, 4.0, 4.0, 0.0);
    }

    // 19.26c (T3-R40-M1 cross-edge subset cancellation): pool 8, equal gains (1, 1, 1),
    // two infinite MATCH edges (0.25 and 0.5) converging via distinct routers to downstream effB=2;
    // running-deficit-guided largest-remainder apportionment keeps all three slots at exact 2.0.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        Round16Graph w(1, 128, 0.0);
        const auto cDown = w.addConcept("down");
        const auto in = w.node(), W = w.sink();
        const auto RA = w.node(), RB = w.node();
        const auto D = w.node(0, 0, 0, cDown);
        w.edge(in, W, 1.0, kInf);
        w.edge(W, RA, 0.25, kInf, OGMR_EXIT_KIND_MATCH);
        w.edge(W, RB, 0.5, kInf, OGMR_EXIT_KIND_MATCH);
        w.edge(RA, D, 1.0, kInf);
        w.edge(RB, D, 1.0, kInf);
        w.amount = 8.0;
        w.adapter.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('O', *info, 0.0, info->topologyBandwidth);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) return 8.0;
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != 0 &&
                info->conceptId != world.out) {
                return 2.0;
            }
            return kInf;
        };
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 8.0;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m1"), 1.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m2"), 1.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("m3"), 1.0), OGMR_STATUS_OK);
                world.armCommitProbe();
                return 0.0;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.memory.watchFuel = nullptr;
        EXPECT_EQ(w.commitProbes, 1);
        EXPECT_EQ(w.memory.commitAllocations, 0u);
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        ASSERT_EQ(w.diags.size(), 1u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_EQ(w.diags[0].reported, 3.0);
        EXPECT_EQ(w.diags[0].clamped, 1.0);
        std::vector<std::pair<std::string, double>> stepByLocus;
        std::vector<std::string> closeLoci;
        for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, cDown)) {
            if (ev.event == 'S') stepByLocus.emplace_back(ev.locus, ev.budget);
            if (ev.event == 'C') {
                EXPECT_EQ(ev.reason, OGMR_CLOSE_REASON_DEPLETED);
                closeLoci.push_back(ev.locus);
            }
        }
        // Pass-through router promotion drains all RA/RB hops before opening WorldOut D,
        // yielding LIFO slot order {"m3", "m2", "m1"} with exact 2.0 per slot in both modes.
        ASSERT_EQ(stepByLocus.size(), 3u);
        EXPECT_EQ(stepByLocus[0].first, "m3");
        EXPECT_EQ(stepByLocus[0].second, 2.0);
        EXPECT_EQ(stepByLocus[1].first, "m2");
        EXPECT_EQ(stepByLocus[1].second, 2.0);
        EXPECT_EQ(stepByLocus[2].first, "m1");
        EXPECT_EQ(stepByLocus[2].second, 2.0);
        EXPECT_EQ(closeLoci, (std::vector<std::string>{"m3", "m2", "m1"}));
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(8.0, 6.0, 2.0, 0.0);
    }

    // 19.26d (T3-R41-M3 / T4-FINAL-M1): pool 8, extreme gains (2^550, 2^-541), two draining
    // finite MATCH edges (weight 0.5, B=4) plus an unrelated finite REST self-loop must NOT
    // disable column-first exact MATCH aggregation and must commit with 0 allocations.
    for (auto mode : {fixed, exact}) {
        SCOPED_TRACE(mode);
        Round16Graph w(1, 128, 0.0);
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
        w.adapter.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
            auto& world = *static_cast<Round7Graph*>(ud);
            world.record('S', *info, info->dTau, info->budget);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                EXPECT_EQ(ogmrStepContextClose(sc), OGMR_STATUS_OK);
                return 8.0;
            }
            if (info->conceptId == world.out) {
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("hi"), std::ldexp(1.0, 550)), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrStepContextAddMatch(sc, bvStr("lo"), std::ldexp(1.0, -541)), OGMR_STATUS_OK);
                world.armCommitProbe();
                return 0.0;
            }
            return info->budget;
        };
        ASSERT_NO_FATAL_FAILURE(w.start(mode));
        ASSERT_NO_FATAL_FAILURE(w.step(1.0));
        w.memory.watchFuel = nullptr;
        EXPECT_EQ(w.commitProbes, 1);
        EXPECT_EQ(w.memory.commitAllocations, 0u);
        EXPECT_EQ(ogmrRunGetState(w.run), finished);
        ASSERT_EQ(w.diags.size(), 1u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_EQ(w.diags[0].reported, std::ldexp(1.0, 550));
        EXPECT_EQ(w.diags[0].clamped, 1.0);
        for (const auto cid : {cDownA, cDownB}) {
            std::vector<std::pair<std::string, double>> stepByLocus;
            std::vector<std::string> closeLoci;
            for (const auto& ev : w.events(OGMR_CHANNEL_DIRECTION_OUT, cid)) {
                if (ev.event == 'S') stepByLocus.emplace_back(ev.locus, ev.budget);
                if (ev.event == 'C') {
                    EXPECT_EQ(ev.reason, OGMR_CLOSE_REASON_DEPLETED);
                    closeLoci.push_back(ev.locus);
                }
            }
            ASSERT_EQ(stepByLocus.size(), 1u);
            EXPECT_EQ(stepByLocus[0].first, "hi");
            EXPECT_EQ(stepByLocus[0].second, 4.0);
            EXPECT_EQ(closeLoci, (std::vector<std::string>{"hi"}));
        }
        for (const auto& ib : w.run->intBufs) {
            EXPECT_TRUE(ib.q.isZero());
        }
        EXPECT_TRUE(w.run->physicalHeldExact(0).isZero());
        EXPECT_TRUE(w.run->isLedgerBalanced(0.0));
        w.single(8.0, 8.0, 0.0, 0.0);
    }
}

} // namespace
