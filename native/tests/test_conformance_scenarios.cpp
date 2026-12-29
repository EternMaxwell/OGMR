#include "conformance_harness.hpp"

#include <bit>
#include <chrono>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <memory>
#include <optional>
#include <random>
#include <set>
#include <sstream>
#include <string_view>
#include <thread>
#include <unordered_map>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <sys/wait.h>
#include <unistd.h>
#endif

namespace {

using namespace ogmr::test;

/* ========================================================================= */
/* SCENARIO 1: WetSensor + HeatResist + Nova + Multi-Hop APSP                */
/* ========================================================================= */

struct Ex1Rig {
    OgmrContext ctx = nullptr;
    OgmrLexicon lex = nullptr;
    OgmrGraph graph = nullptr;
    OgmrAdapter adapter = nullptr;
    OgmrMeasureId mMana = 0, mFire = 0, mIce = 0;
    OgmrConceptId cSensor = 0, cShock = 0, cHeat = 0, cNova = 0;

    struct World {
        const Ex1Rig* rig = nullptr;
        double inRate = 10.0;
        double sensorBw = kInf; // finite -> ogmrChannelOpenContextSetBandwidth(octx, sensorBw); inf -> default +INF
        bool discretePulse = true;
        double shockDmg = 0.0, heatDmg = 0.0, novaDmg = 0.0;
        double unhMana = 0.0, unhFire = 0.0, unhIce = 0.0;
        uint32_t sensorOpens = 0, shockOpens = 0, heatOpens = 0, novaOpens = 0, unhOpens = 0, unhCloses = 0;
        std::vector<OgmrChannelId> unhChIds;
        std::vector<OgmrMeasureId> unhMeasureOrder;

        void recordOut(OgmrConceptId cid, OgmrMeasureId mid, double budget, OgmrOutChannelContext octx) {
            if (cid == rig->cSensor) {
                std::string hit = "wet_target";
                EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, bvStr(hit), 0.7), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                return;
            }
            if (cid == rig->cShock) {
                shockDmg += budget;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, budget), OGMR_STATUS_OK);
                return;
            }
            if (cid == rig->cHeat) {
                const double absorbed = std::min(budget, 14.0);
                heatDmg += absorbed;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, absorbed), OGMR_STATUS_OK);
                return;
            }
            if (cid == rig->cNova) {
                const double absorbed = std::min(budget, 3.0);
                novaDmg += absorbed;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, absorbed), OGMR_STATUS_OK);
                return;
            }
            EXPECT_EQ(octx, nullptr);
            if (mid == rig->mMana) unhMana += budget;
            else if (mid == rig->mFire) unhFire += budget;
            else unhIce += budget;
        }

        void trackUnhId(OgmrChannelId chId, OgmrMeasureId mid) {
            if (std::find(unhChIds.begin(), unhChIds.end(), chId) == unhChIds.end()) {
                unhChIds.push_back(chId);
                unhMeasureOrder.push_back(mid);
            }
        }
    };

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

        cSensor = addConceptDesc(lb, "sensor_wet", {mMana});
        cShock  = addConceptDesc(lb, "shock",      {mIce});
        cHeat   = addConceptDesc(lb, "heat",       {mFire});
        cNova   = addConceptDesc(lb, "nova",       {mIce});
        EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder pb = nullptr;
        EXPECT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nSen = 0, nSh = 0, nHt = 0, nNv = 0;
        OgmrNodeDesc dIn{mMana, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dSen{0u, cSensor, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dSh{0u, cShock, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dHt{0u, cHeat, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dNv{0u, cNova, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dSen, &nSen), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dSh, &nSh), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dHt, &nHt), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dNv, &nNv), OGMR_STATUS_OK);

        OgmrChannelDesc e0{nIn, nSen, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nSen, nSh, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc e2{nSen, nHt, OGMR_EXIT_KIND_REST, 1.0, kInf};
        OgmrChannelDesc e3{nHt, nNv, OGMR_EXIT_KIND_REST, 1.0, kInf};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderBuild(pb, &graph), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
            auto& w = *static_cast<World*>(ud);
            if (w.discretePulse) {
                (void)ogmrInChannelContextSupply(ictx, 100.0);
                (void)ogmrInChannelContextClose(ictx);
            } else {
                (void)ogmrInChannelContextSupply(ictx, w.inRate * info->dTau);
            }
        };
        cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
            auto& w = *static_cast<World*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) { ++w.unhOpens; return; }
            if (info->conceptId == w.rig->cSensor) {
                ++w.sensorOpens;
                if (std::isfinite(w.sensorBw)) {
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, w.sensorBw), OGMR_STATUS_OK);
                }
            } else if (info->conceptId == w.rig->cShock) ++w.shockOpens;
            else if (info->conceptId == w.rig->cHeat)  ++w.heatOpens;
            else if (info->conceptId == w.rig->cNova)  ++w.novaOpens;
        };
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto& w = *static_cast<World*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) w.trackUnhId(info->channelId, info->measureId);
            w.recordOut(info->conceptId, info->measureId, info->budget, octx);
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& w = *static_cast<World*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) w.trackUnhId(info->channelId, info->measureId);
            w.recordOut(info->conceptId, info->measureId, info->budget, octx);
        };
        cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
            auto& w = *static_cast<World*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) ++w.unhCloses;
            else if (w.discretePulse) EXPECT_EQ(info->reason, OGMR_CLOSE_REASON_DEPLETED);
        };
        adapter = makeAdapter(ctx, cbs);
    }

    ~Ex1Rig() {
        ogmrAdapterRelease(adapter);
        ogmrGraphRelease(graph);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }
};

TEST(RuntimeConformance, Ex1_DiamondDiscreteContinuousThrottledAndDt0) {
    Ex1Rig rig;

    // 1A: Infinite bandwidth == large finite bandwidth (1e6/s) exact parity with Lean Ex1
    auto runDisc = [&](double bw) {
        Ex1Rig::World w{&rig, 10.0, bw, true};
        OgmrExecution exec = nullptr;
        EXPECT_EQ(ogmrExecutionCreate(rig.graph, rig.adapter, nullptr, &exec), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_NEAR(exec->ledger[0].inflow.toDoubleNearest(), 100.0, kTol);
        EXPECT_NEAR(exec->ledger[0].convIn.toDoubleNearest(), 5.0, kTol);
        EXPECT_NEAR(exec->ledger[1].convIn.toDoubleNearest(), 24.0, kTol);
        EXPECT_NEAR(exec->ledger[2].convIn.toDoubleNearest(), 60.0, kTol);
        EXPECT_NEAR(exec->physicalHeld(0), 0.0, kTol);
        EXPECT_NEAR(exec->physicalHeld(1), 0.0, kTol);
        EXPECT_NEAR(exec->physicalHeld(2), 0.0, kTol);
        ogmrExecutionRelease(exec);
        return w;
    };

    Ex1Rig::World wFull = runDisc(kInf);
    Ex1Rig::World wCap  = runDisc(1e6);
    for (const Ex1Rig::World* p : {&wFull, &wCap}) {
        EXPECT_NEAR(p->shockDmg, 56.0, kTol);
        EXPECT_NEAR(p->heatDmg, 14.0, kTol);
        EXPECT_NEAR(p->novaDmg, 3.0, kTol);
        EXPECT_NEAR(p->unhMana, 10.5, kTol);
        EXPECT_NEAR(p->unhFire, 3.0, kTol);
        EXPECT_NEAR(p->unhIce, 1.0, kTol);
        EXPECT_EQ(p->sensorOpens, 1u);
        EXPECT_EQ(p->shockOpens, 1u);
        EXPECT_EQ(p->heatOpens, 1u);
        EXPECT_EQ(p->novaOpens, 1u);
        EXPECT_EQ(p->unhOpens, 0u);
        EXPECT_EQ(p->unhCloses, 0u);
        EXPECT_EQ(p->unhChIds.size(), 5u);
        EXPECT_EQ(p->unhMeasureOrder, (std::vector<OgmrMeasureId>{
            rig.mMana, rig.mMana, rig.mFire, rig.mMana, rig.mIce}));
    }

    // 1B: Continuous 2x0.5 single persistent channel reuse
    {
        Ex1Rig::World w{&rig, 10.0, kInf, false};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(rig.graph, rig.adapter, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 0.5, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        ASSERT_EQ(ogmrExecutionStep(exec, 0.5, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
        EXPECT_EQ(w.sensorOpens, 1u);
        EXPECT_EQ(w.shockOpens, 1u);
        EXPECT_EQ(w.heatOpens, 1u);
        EXPECT_NEAR(w.shockDmg, 5.6, kTol);
        EXPECT_NEAR(w.heatDmg, 2.4, kTol);
        EXPECT_NEAR(w.unhMana, 1.0, kTol);
        ogmrExecutionRelease(exec);
    }

    // 1C: Throttled sensor B_eff = 4 substep + dt=0 invariance
    auto runThrot = [&](const std::vector<double>& dts) {
        Ex1Rig::World w{&rig, 10.0, 4.0, false};
        OgmrExecution exec = nullptr;
        EXPECT_EQ(ogmrExecutionCreate(rig.graph, rig.adapter, nullptr, &exec), OGMR_STATUS_OK);
        for (double dt : dts) {
            EXPECT_EQ(ogmrExecutionStep(exec, dt, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_NEAR(exec->physicalHeld(0), 6.0, kTol);
        ogmrExecutionRelease(exec);
        return w;
    };

    Ex1Rig::World t1 = runThrot({1.0});
    Ex1Rig::World t2 = runThrot({0.5, 0.5});
    Ex1Rig::World t4 = runThrot({0.25, 0.25, 0.25, 0.25});
    Ex1Rig::World tz = runThrot({0.5, 0.0, 0.5});
    for (const Ex1Rig::World* p : {&t1, &t2, &t4, &tz}) {
        EXPECT_EQ(p->sensorOpens, 1u);
        EXPECT_EQ(p->shockOpens, 1u);
        EXPECT_EQ(p->heatOpens, 1u);
        EXPECT_EQ(p->novaOpens, 0u);
        EXPECT_EQ(p->unhOpens, 0u);
        EXPECT_EQ(p->unhChIds.size(), 2u);
        EXPECT_NEAR(p->shockDmg, 56.0 / 25.0, kTol);
        EXPECT_NEAR(p->heatDmg, 24.0 / 25.0, kTol);
        EXPECT_NEAR(p->novaDmg, 0.0, kTol);
        EXPECT_NEAR(p->unhMana, 0.4, kTol);
        EXPECT_NEAR(p->unhFire, 0.0, kTol);
        EXPECT_NEAR(p->unhIce, 0.0, kTol);
    }
}

/* ========================================================================= */
/* SCENARIO 2: Ballistic Fireball vs Flamethrower Duality & All Variants     */
/* ========================================================================= */

enum class BallTag : uint32_t { Flight = 0, Wall = 1, Enemy1 = 2, Enemy2 = 3, MaxRange = 4 };
struct BallLocus { double pos; double dist; BallTag tag; };
enum class Sc2Mode { Bare2A, Pierce2B, MaxRange2B, PartialThresh2B };

TEST(RuntimeConformance, Ex2_BallisticFireballVsFlamethrowerAndAllVariants) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mFire = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
    const OgmrConceptId cBall = addConceptDesc(lb, "ballistic", {mFire}, {
        makeParamDesc("speed", 1.0, 100.0), makeParamDesc("maxRange", 1.0, 1000.0)});
    const OgmrConceptId cHeal = addConceptDesc(lb, "heal_aura", {mFire});
    const OgmrConceptId cBoom = addConceptDesc(lb, "boom",      {mFire});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    struct PhysWorld {
        OgmrConceptId cBall, cHeal, cBoom;
        Sc2Mode mode;
        double propConsumed = 0, healTotal = 0, enemy1Dmg = 0, enemy2Dmg = 0;
        double selfDetDmg = 0, sparksTrail = 0, wallExplosion = 0, flameJetDmg = 0;
        uint32_t boomCount = 0, ballClosed = 0, healAuraOpens = 0;
        std::vector<OgmrChannelId> sparksChIds;
        std::vector<OgmrChannelId> flameJetChIds;
        std::vector<OgmrFlowKind> ballisticKinds;
        double lastCloseDist = 0.0;

        void recordSparks(OgmrChannelId cid, const BallLocus* bl, double amt) {
            if (bl && bl->tag == BallTag::Wall) {
                wallExplosion += amt;
            } else {
                sparksTrail += amt;
                if (std::find(sparksChIds.begin(), sparksChIds.end(), cid) == sparksChIds.end()) {
                    sparksChIds.push_back(cid);
                }
            }
        }
    };

    AdapterCallbacks cbs{};
    cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        (void)ogmrInChannelContextSupply(ictx, 100.0);
        (void)ogmrInChannelContextClose(ictx);
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        auto& w = *static_cast<PhysWorld*>(ud);
        if (info->conceptId == w.cBall) {
            w.ballisticKinds.push_back(info->flowKind);
            if (info->flowKind == OGMR_FLOW_KIND_PULSE) {
                // Discrete fireball quantum: finite carrier bandwidth B_eff = 10 -> stepStream flight
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 10.0), OGMR_STATUS_OK);
            } else {
                // Continuous flamethrower jet: unbounded B_eff = +INFINITY -> immediate stream burn
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, kInf), OGMR_STATUS_OK);
                w.flameJetChIds.push_back(info->channelId);
            }
            return;
        }
        if (info->conceptId == w.cHeal) {
            ++w.healAuraOpens;
        }
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<PhysWorld*>(ud);
        const auto* inBl = static_cast<const BallLocus*>(info->inLocus.data);
        if (info->conceptId == w.cBoom) {
            ++w.boomCount;
            if (inBl && inBl->tag == BallTag::Enemy1) w.enemy1Dmg += info->budget;
            else if (inBl && inBl->tag == BallTag::Enemy2) w.enemy2Dmg += info->budget;
            else w.selfDetDmg += info->budget;
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            return;
        }
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            EXPECT_EQ(octx, nullptr);
            w.recordSparks(info->channelId, inBl, info->budget);
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<PhysWorld*>(ud);
        if (info->conceptId == w.cBall) {
            if (std::find(w.flameJetChIds.begin(), w.flameJetChIds.end(), info->channelId) != w.flameJetChIds.end()) {
                w.flameJetDmg += info->budget;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                return;
            }
            if (info->dTau <= 0.0) {
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                return;
            }
            const auto* outBl = static_cast<const BallLocus*>(info->outLocus.data);
            const double newPos = outBl->pos + 20.0 * info->dTau;
            const double newDist = outBl->dist + 20.0 * info->dTau;
            const double propRate = (w.mode == Sc2Mode::PartialThresh2B) ? 2.0 : 6.0;
            const double cons = std::min(info->budget, propRate * info->dTau);
            w.propConsumed += cons;
            BallLocus locNew{newPos, newDist, BallTag::Flight};
            if (w.mode == Sc2Mode::Bare2A) {
                if (newDist >= 30.0 - 1e-9) {
                    BallLocus hitLoc{30.0, 30.0, BallTag::Wall};
                    (void)ogmrOutChannelContextSetOutLocus(octx, OgmrBytesView{&hitLoc, sizeof(hitLoc)});
                    (void)ogmrOutChannelContextAddMatch(octx, OgmrBytesView{&hitLoc, sizeof(hitLoc)}, 1.0);
                    (void)ogmrOutChannelContextClose(octx);
                } else {
                    (void)ogmrOutChannelContextSetOutLocus(octx, OgmrBytesView{&locNew, sizeof(locNew)});
                }
                (void)ogmrOutChannelContextConsume(octx, cons);
                return;
            }
            if (w.mode == Sc2Mode::Pierce2B) {
                if (std::fabs(newDist - 20.0) < 1e-9) {
                    BallLocus h1{20.0, 20.0, BallTag::Enemy1};
                    (void)ogmrOutChannelContextSetOutLocus(octx, OgmrBytesView{&locNew, sizeof(locNew)});
                    (void)ogmrOutChannelContextAddMatch(octx, OgmrBytesView{&h1, sizeof(h1)}, 0.4);
                    (void)ogmrOutChannelContextClose(octx);
                } else if (std::fabs(newDist - 40.0) < 1e-9) {
                    BallLocus h2{40.0, 40.0, BallTag::Enemy2};
                    (void)ogmrOutChannelContextSetOutLocus(octx, OgmrBytesView{&h2, sizeof(h2)});
                    (void)ogmrOutChannelContextAddMatch(octx, OgmrBytesView{&h2, sizeof(h2)}, 1.0);
                    (void)ogmrOutChannelContextClose(octx);
                } else {
                    (void)ogmrOutChannelContextSetOutLocus(octx, OgmrBytesView{&locNew, sizeof(locNew)});
                }
                (void)ogmrOutChannelContextConsume(octx, cons);
                return;
            }
            if (newDist >= 60.0 - 1e-9) {
                BallLocus endLoc{60.0, 60.0, BallTag::MaxRange};
                (void)ogmrOutChannelContextSetOutLocus(octx, OgmrBytesView{&endLoc, sizeof(endLoc)});
                (void)ogmrOutChannelContextClose(octx);
            } else {
                (void)ogmrOutChannelContextSetOutLocus(octx, OgmrBytesView{&locNew, sizeof(locNew)});
            }
            (void)ogmrOutChannelContextConsume(octx, cons);
            return;
        }
        if (info->conceptId == w.cHeal) {
            w.healTotal += info->budget;
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            return;
        }
        const auto* inBl = static_cast<const BallLocus*>(info->inLocus.data);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            EXPECT_EQ(octx, nullptr);
            w.recordSparks(info->channelId, inBl, info->budget);
        }
    };
    cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
        auto& w = *static_cast<PhysWorld*>(ud);
        if (info->conceptId == w.cBall) {
            ++w.ballClosed;
            if (const auto* outBl = static_cast<const BallLocus*>(info->outLocus.data)) {
                w.lastCloseDist = outBl->dist;
            }
        }
    };
    cbs.mergeLoci = [](void*, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
        for (uint32_t i = 0; i < count; ++i) {
            const auto* bl = static_cast<const BallLocus*>(entries[i].locus.data);
            if (bl && bl->tag == BallTag::MaxRange) {
                (void)ogmrLocusSinkWrite(sink, entries[i].locus);
                return OGMR_TRUE;
            }
        }
        if (count > 0u) (void)ogmrLocusSinkWrite(sink, entries[0].locus);
        return OGMR_TRUE;
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    const double ballParams[2] = {20.0, 60.0};
    const BallLocus initLoc{0.0, 0.0, BallTag::Flight};
    const OgmrExecutionDesc edesc{OgmrBytesView{&initLoc, sizeof(initLoc)}, 0u, OGMR_STEP_MODE_FIXED};

    // 2A: Same-concept Fireball (PULSE via LIF threshold=100, B_eff=10) vs Flamethrower (CONTINUOUS direct, B_eff=+INF)!
    {
        auto build2AGraph = [&](double entryThreshold) -> OgmrGraph {
            OgmrGraphBuilder pb = nullptr;
            EXPECT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId n0 = 0, n1 = 0;
            OgmrNodeDesc d0{mFire, 0u, entryThreshold, 0.0, 0u, nullptr};
            OgmrNodeDesc d1{0u, cBall, 0.0, 0.0, 2u, ballParams};
            EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(pb);
            return g;
        };

        // Fireball (PULSE, B_eff = 10)
        OgmrGraph gFireball = build2AGraph(100.0);
        PhysWorld wFireball{cBall, cHeal, cBoom, Sc2Mode::Bare2A};
        OgmrExecution execFb = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gFireball, adp, &edesc, &execFb), OGMR_STATUS_OK);
        for (double dt : {0.5, 0.5, 0.5}) {
            ASSERT_EQ(ogmrExecutionStep(execFb, dt, &wFireball), OGMR_STATUS_OK);
            assertLedgerBalanced(execFb);
        }
        EXPECT_EQ(ogmrExecutionGetState(execFb), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(wFireball.ballisticKinds, (std::vector<OgmrFlowKind>{OGMR_FLOW_KIND_PULSE}));
        EXPECT_EQ(wFireball.ballClosed, 1u);
        EXPECT_NEAR(wFireball.lastCloseDist, 30.0, kTol);
        EXPECT_EQ(wFireball.sparksChIds.size(), 1u);
        EXPECT_NEAR(wFireball.propConsumed, 9.0, kTol);
        EXPECT_NEAR(wFireball.sparksTrail, 4.0, kTol);
        EXPECT_NEAR(wFireball.wallExplosion, 87.0, kTol);
        EXPECT_NEAR(wFireball.flameJetDmg, 0.0, kTol);
        EXPECT_NEAR(wFireball.propConsumed + wFireball.sparksTrail + wFireball.wallExplosion, 100.0, kTol);
        ogmrExecutionRelease(execFb);
        ogmrGraphRelease(gFireball);

        // Flamethrower (CONTINUOUS, B_eff = +INFINITY) using the EXACT SAME cBall concept & stateless Adapter!
        OgmrGraph gFlame = build2AGraph(0.0);
        PhysWorld wFlame{cBall, cHeal, cBoom, Sc2Mode::Bare2A};
        OgmrExecution execFl = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gFlame, adp, &edesc, &execFl), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(execFl, 0.5, &wFlame), OGMR_STATUS_OK);
        assertLedgerBalanced(execFl);
        EXPECT_EQ(ogmrExecutionGetState(execFl), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(wFlame.ballisticKinds, (std::vector<OgmrFlowKind>{OGMR_FLOW_KIND_CONTINUOUS}));
        EXPECT_NEAR(wFlame.flameJetDmg, 100.0, kTol);
        EXPECT_NEAR(wFlame.propConsumed, 0.0, kTol);
        EXPECT_NEAR(wFlame.wallExplosion, 0.0, kTol);
        EXPECT_EQ(wFlame.ballClosed, 1u);
        ogmrExecutionRelease(execFl);
        ogmrGraphRelease(gFlame);
    }

    // 2B Pierce (5-node DAG) & 2C Self-Loop Pierce (4-node cycle)
    for (bool selfLoop : {false, true}) {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0, n4 = 0;
        OgmrNodeDesc d0{mFire, 0u, 100.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cBall, 0.0, 0.0, 2u, ballParams};
        OgmrNodeDesc d2{0u, cHeal, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d3{0u, cBoom, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d3, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_FLOW, 0.4, kInf};
        OgmrChannelDesc e2{n1, n3, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        if (selfLoop) {
            OgmrChannelDesc e3{n1, n1, OGMR_EXIT_KIND_REST, 1.0, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        } else {
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n4), OGMR_STATUS_OK);
            OgmrChannelDesc e3{n1, n4, OGMR_EXIT_KIND_REST, 1.0, kInf};
            OgmrChannelDesc e4{n4, n2, OGMR_EXIT_KIND_FLOW, 0.4, kInf};
            OgmrChannelDesc e5{n4, n3, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
            OgmrChannelDesc e6{n4, n3, OGMR_EXIT_KIND_REST, 1.0, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e4), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e5), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e6), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        PhysWorld w{cBall, cHeal, cBoom, Sc2Mode::Pierce2B};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
        for (double dt : {0.5, 0.5, 0.5, 0.5}) {
            ASSERT_EQ(ogmrExecutionStep(exec, dt, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(w.ballisticKinds, (std::vector<OgmrFlowKind>{OGMR_FLOW_KIND_PULSE, OGMR_FLOW_KIND_PULSE}));
        EXPECT_EQ(w.ballClosed, 2u);
        EXPECT_NEAR(w.lastCloseDist, 40.0, kTol);
        EXPECT_NEAR(w.healTotal, 8.0, kTol);
        EXPECT_NEAR(w.propConsumed, 12.0, kTol);
        EXPECT_NEAR(w.enemy1Dmg, 36.0, kTol);
        EXPECT_NEAR(w.enemy2Dmg, 44.0, kTol);
        EXPECT_NEAR(w.healTotal + w.propConsumed + w.enemy1Dmg + w.enemy2Dmg, 100.0, kTol);
        ogmrExecutionRelease(exec);
        ogmrGraphRelease(g);
    }

    // 2B MaxRange (theta=0) & PartialThreshold (theta=50, leak=0.5)
    auto run2B = [&](double theta, double leak, Sc2Mode mode, int steps) {
        OgmrGraphBuilder pb = nullptr;
        EXPECT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
        OgmrNodeDesc d0{mFire, 0u, 100.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, cBall, 0.0, 0.0, 2u, ballParams};
        OgmrNodeDesc d2{0u, cHeal, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d3{0u, cBoom, theta, leak, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d3, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_FLOW, 0.4, kInf};
        OgmrChannelDesc e2{n1, n3, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
        OgmrChannelDesc e3{n1, n3, OGMR_EXIT_KIND_REST, 1.0, kInf};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        PhysWorld w{cBall, cHeal, cBoom, mode};
        OgmrExecution exec = nullptr;
        EXPECT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
        for (int i = 0; i < steps; ++i) {
            EXPECT_EQ(ogmrExecutionStep(exec, 0.5, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        if (mode == Sc2Mode::MaxRange2B) {
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        } else if (steps == 6) {
            EXPECT_NEAR(exec->ledger[0].inflow.toDoubleNearest(), 100.0, kTol);
            EXPECT_NEAR(exec->ledger[0].absorbed.toDoubleNearest(), 68.0, kTol);
        }
        ogmrExecutionRelease(exec);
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
/* SCENARIO 3: Held Escrow Control Volume (B_eff = 0 sealed hold, ZERO Wake) */
/* ========================================================================= */

struct EscrowShares { double a; double b; double c; };

TEST(RuntimeConformance, Ex3_HeldEscrowControlVolumeDealCancelAndUnderfunded) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mGold = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("gold"), &mGold), OGMR_STATUS_OK);
    const OgmrConceptId cEsc = addConceptDesc(lb, "escrow", {mGold});
    const OgmrConceptId cPay = addConceptDesc(lb, "pay",    {mGold});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nA = 0, nB = 0, nPool = 0, nEsc = 0, nPay = 0;
    OgmrNodeDesc dIn{mGold, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dPool{mGold, 0u, 100.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dEsc{0u, cEsc, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dPay{0u, cPay, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dPool, &nPool), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dEsc, &nEsc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dPay, &nPay), OGMR_STATUS_OK);
    OgmrChannelDesc e0{nA, nPool, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{nB, nPool, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e2{nPool, nEsc, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e3{nEsc, nPay, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    enum class Action { None, Deal, Cancel };
    struct EconWorld {
        OgmrConceptId cEsc, cPay;
        double depA = 60.0, depB = 40.0;
        int seatIdx = 0;
        OgmrChannelId chA = 0, chB = 0, escrowCh = 0;
        Action action = Action::None;
        double paidC = 0, refundA = 0, refundB = 0;
        uint32_t escrowSteps = 0, mergeCalls = 0;
    };

    AdapterCallbacks cbs{};
    cbs.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        auto& w = *static_cast<EconWorld*>(ud);
        if (w.seatIdx == 0) {
            w.chA = info->channelId;
            EscrowShares sh{w.depA, 0.0, 0.0};
            (void)ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{&sh, sizeof(sh)});
        } else {
            w.chB = info->channelId;
            EscrowShares sh{0.0, w.depB, 0.0};
            (void)ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{&sh, sizeof(sh)});
        }
        ++w.seatIdx;
    };
    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
        auto& w = *static_cast<EconWorld*>(ud);
        const double dep = (info->channelId == w.chA) ? w.depA : w.depB;
        (void)ogmrInChannelContextSupply(ictx, dep);
        (void)ogmrInChannelContextClose(ictx);
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        auto& w = *static_cast<EconWorld*>(ud);
        if (info->conceptId == w.cEsc) {
            w.escrowCh = info->channelId;
            EXPECT_EQ(info->flowKind, OGMR_FLOW_KIND_PULSE);
            // Sealed hold (B_eff = 0.0) until external Deal or Cancel!
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 0.0), OGMR_STATUS_OK);
        }
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<EconWorld*>(ud);
        if (info->conceptId == w.cPay) {
            w.paidC += info->budget;
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            return;
        }
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            EXPECT_EQ(octx, nullptr);
            const auto* sh = static_cast<const EscrowShares*>(info->inLocus.data);
            if (sh) {
                const double tot = sh->a + sh->b;
                if (tot > 0.0) {
                    w.refundA += info->budget * (sh->a / tot);
                    w.refundB += info->budget * (sh->b / tot);
                }
            }
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<EconWorld*>(ud);
        if (info->conceptId == w.cEsc) {
            ++w.escrowSteps;
            EXPECT_DOUBLE_EQ(info->budget, 0.0);
            if (w.action == Action::Deal) {
                EscrowShares shC{0.0, 0.0, 100.0};
                (void)ogmrOutChannelContextAddMatch(octx, OgmrBytesView{&shC, sizeof(shC)}, 1.0);
                (void)ogmrOutChannelContextClose(octx);
            } else if (w.action == Action::Cancel) {
                (void)ogmrOutChannelContextClose(octx);
            }
            return;
        }
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            EXPECT_EQ(octx, nullptr);
            const auto* sh = static_cast<const EscrowShares*>(info->inLocus.data);
            if (sh) {
                const double tot = sh->a + sh->b;
                if (tot > 0.0) {
                    w.refundA += info->budget * (sh->a / tot);
                    w.refundB += info->budget * (sh->b / tot);
                }
            }
        }
    };
    cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
    cbs.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
        auto& w = *static_cast<EconWorld*>(ud);
        ++w.mergeCalls;
        EscrowShares sum{0, 0, 0};
        for (uint32_t i = 0; i < count; ++i) {
            const auto* sh = static_cast<const EscrowShares*>(entries[i].locus.data);
            if (sh) { sum.a += sh->a; sum.b += sh->b; sum.c += sh->c; }
        }
        (void)ogmrLocusSinkWrite(sink, OgmrBytesView{&sum, sizeof(sum)});
        return OGMR_TRUE;
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    auto runCase = [&](double dA, double dB, Action act) {
        EconWorld w{cEsc, cPay, dA, dB};
        OgmrExecution exec = nullptr;
        EXPECT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        if (act != Action::None) {
            EXPECT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
            EXPECT_EQ(w.mergeCalls, 1u);
            EXPECT_NE(w.escrowCh, 0ull);
            EXPECT_NEAR(exec->physicalHeld(0), 100.0, kTol);
            EXPECT_NEAR(w.paidC, 0.0, kTol);
            EXPECT_NEAR(w.refundA, 0.0, kTol);
            EXPECT_NEAR(w.refundB, 0.0, kTol);
            w.action = act;
            EXPECT_EQ(ogmrExecutionStep(exec, 0.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_NEAR(exec->physicalHeld(0), 0.0, kTol);
        ogmrExecutionRelease(exec);
        return w;
    };

    auto wDeal = runCase(60.0, 40.0, Action::Deal);
    EXPECT_NEAR(wDeal.paidC, 100.0, kTol);
    EXPECT_NEAR(wDeal.refundA, 0.0, kTol);
    EXPECT_NEAR(wDeal.refundB, 0.0, kTol);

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
/* SCENARIO 4: Charge Laser (topoB = 10, Keep-Alive, Zero-Thrash, Substep)   */
/* ========================================================================= */

TEST(RuntimeConformance, Ex4_ChargeLaserTopoBKeepAliveZeroThrashAndSubstep) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mFire = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("fire"), &mFire), OGMR_STATUS_OK);
    const OgmrConceptId cLaser = addConceptDesc(lb, "fire_laser", {mFire});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    auto buildLaserGraph = [&](double leak) {
        OgmrGraphBuilder pb = nullptr;
        EXPECT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{mFire, 0u, 30.0, leak, 0u, nullptr};
        OgmrNodeDesc d1{0u, cLaser, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);
        return g;
    };

    struct LaserWorld {
        double inRate = 15.0;
        bool silenced = false;
        double seenInTopoB = -1.0, seenLaserTopoB = -1.0;
        uint32_t laserOpens = 0;
        double laserEmitted = 0.0, leaked = 0.0;
    };

    AdapterCallbacks cbs{};
    cbs.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext) {
        static_cast<LaserWorld*>(ud)->seenInTopoB = info->topologyBandwidth;
    };
    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
        auto& w = *static_cast<LaserWorld*>(ud);
        if (w.silenced) {
            std::string s = "silenced";
            (void)ogmrInChannelContextSetOutLocus(ictx, bvStr(s));
            (void)ogmrInChannelContextSupply(ictx, 0.0);
            (void)ogmrInChannelContextClose(ictx);
        } else {
            (void)ogmrInChannelContextSupply(ictx, w.inRate * info->dTau);
        }
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
        auto& w = *static_cast<LaserWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            ++w.laserOpens;
            w.seenLaserTopoB = info->topologyBandwidth;
        }
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<LaserWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            w.laserEmitted += info->budget;
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        } else {
            w.leaked += info->budget;
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<LaserWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            w.laserEmitted += info->budget;
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        } else {
            w.leaked += info->budget;
        }
    };
    cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    // 4A: Silenced keep-alive & topoB == 10
    OgmrGraph gLeaky = buildLaserGraph(0.1);
    {
        LaserWorld w;
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gLeaky, adp, nullptr, &exec), OGMR_STATUS_OK);
        for (int i = 0; i < 3; ++i) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        w.silenced = true;
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
        for (int i = 0; i < 3; ++i) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_NEAR(w.seenInTopoB, 10.0, kTol);
        EXPECT_NEAR(w.seenLaserTopoB, 10.0, kTol);
        EXPECT_EQ(w.laserOpens, 1u);
        EXPECT_NEAR(w.laserEmitted, 30.0, kTol);
        EXPECT_NEAR(exec->ledger[0].inflow.toDoubleNearest(), 45.0, kTol);
        EXPECT_NEAR(exec->ledger[0].absorbed.toDoubleNearest(), 30.0, kTol);
        ogmrExecutionRelease(exec);
    }

    // 4B: Lossless empty/refill zero-thrash
    OgmrGraph gLossless = buildLaserGraph(0.0);
    {
        LaserWorld w;
        w.inRate = 10.0;
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gLossless, adp, nullptr, &exec), OGMR_STATUS_OK);
        for (int i = 0; i < 7; ++i) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_EQ(w.laserOpens, 1u);
        EXPECT_NEAR(w.laserEmitted, 50.0, kTol);
        EXPECT_NEAR(exec->ledger[0].inflow.toDoubleNearest(), 70.0, kTol);
        EXPECT_NEAR(exec->physicalHeld(0), 20.0, kTol);
        ogmrExecutionRelease(exec);
    }

    // 4C: FIXED vs EXACT_SUBSTEP (reusing the exact same stateless OgmrAdapter!)
    {
        LaserWorld wFix, wSub;
        OgmrExecutionDesc dFix{{nullptr, 0}, 0, OGMR_STEP_MODE_FIXED};
        OgmrExecutionDesc dSub{{nullptr, 0}, 0, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrExecution rFix = nullptr, rSub = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gLeaky, adp, &dFix, &rFix), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionCreate(gLeaky, adp, &dSub, &rSub), OGMR_STATUS_OK);
        for (int i = 0; i < 3; ++i) {
            ASSERT_EQ(ogmrExecutionStep(rFix, 1.0, &wFix), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(rSub, 1.0, &wSub), OGMR_STATUS_OK);
            assertLedgerBalanced(rFix);
            assertLedgerBalanced(rSub);
        }
        EXPECT_NEAR(wFix.laserEmitted, 10.0, kTol);
        EXPECT_GT(wSub.laserEmitted, 0.0);
        EXPECT_LT(wSub.laserEmitted, 10.0);
        ogmrExecutionRelease(rFix);
        ogmrExecutionRelease(rSub);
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
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    const OgmrConceptId cPulse = addConceptDesc(lb, "pulse", {mMana});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nA = 0, nPulse = 0, nB = 0;
    OgmrNodeDesc dR{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dPulse{0u, cPulse, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dLif{mMana, 0u, 10.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dPulse, &nPulse), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dLif, &nB), OGMR_STATUS_OK);
    OgmrChannelDesc e0{nIn, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{nA, nPulse, OGMR_EXIT_KIND_NONE, 0.5, kInf};
    OgmrChannelDesc e2{nA, nB, OGMR_EXIT_KIND_NONE, 0.5, 20.0};
    OgmrChannelDesc e3{nB, nA, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    struct EchoWorld { std::vector<double> pulses; double flushed = 0.0; } w;
    AdapterCallbacks cbs{};
    cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        (void)ogmrInChannelContextSupply(ictx, 100.0);
        (void)ogmrInChannelContextClose(ictx);
    };
    cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& ew = *static_cast<EchoWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            ew.pulses.push_back(info->budget);
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        } else {
            ew.flushed += info->budget;
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& ew = *static_cast<EchoWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            ew.pulses.push_back(info->budget);
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        } else {
            ew.flushed += info->budget;
        }
    };
    cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
    for (int i = 0; i < 10; ++i) {
        if (ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE) {
            ASSERT_EQ(ogmrExecutionStep(exec, 0.5, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
    }
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    const std::vector<double> expected = {50, 5, 5, 5, 5, 5, 5, 5, 5, 5};
    ASSERT_EQ(w.pulses.size(), expected.size());
    for (size_t i = 0; i < expected.size(); ++i) EXPECT_NEAR(w.pulses[i], expected[i], kTol);
    EXPECT_NEAR(w.flushed, 5.0, kTol);
    EXPECT_NEAR(exec->physicalHeld(0), 0.0, kTol);

    ogmrExecutionRelease(exec);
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
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    const OgmrConceptId cShield = addConceptDesc(lb, "arcane_shield", {mMana});
    const OgmrConceptId cRecoil = addConceptDesc(lb, "shatter_nova",  {mMana});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
    OgmrNodeDesc d0{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, cShield, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d2{0u, cRecoil, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
    OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_REST, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    struct ShieldWorld {
        OgmrConceptId cShield, cRecoil;
        bool shieldActive = false, shattered = false;
        double upkeep = 0.0, recoil = 0.0, cancelledTotal = 0.0;
        uint32_t cancelResidualCalls = 0u;
        std::string recoilInLoc;
        std::vector<OgmrCloseReason> reasons;
    };

    AdapterCallbacks cbs{};
    cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        (void)ogmrInChannelContextSupply(ictx, 50.0);
        (void)ogmrInChannelContextClose(ictx);
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        auto& w = *static_cast<ShieldWorld*>(ud);
        if (info->conceptId == w.cShield) {
            w.shieldActive = true;
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 10.0), OGMR_STATUS_OK);
        }
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<ShieldWorld*>(ud);
        if (info->conceptId == w.cRecoil) {
            w.recoil += info->budget;
            w.recoilInLoc = strFromView(info->inLocus);
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<ShieldWorld*>(ud);
        if (info->conceptId == w.cShield) {
            if (w.shattered) {
                std::string sl = "Boss_shatter";
                (void)ogmrOutChannelContextSetOutLocus(octx, bvStr(sl));
                (void)ogmrOutChannelContextConsume(octx, 0.0);
                (void)ogmrOutChannelContextClose(octx);
            } else {
                w.upkeep += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
            return;
        }
        if (info->conceptId == w.cRecoil) {
            w.recoil += info->budget;
            w.recoilInLoc = strFromView(info->inLocus);
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        }
    };
    cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
        auto& w = *static_cast<ShieldWorld*>(ud);
        if (info->conceptId == w.cShield) {
            w.shieldActive = false;
            w.reasons.push_back(info->reason);
        }
    };
    cbs.cancelResidual = [](void* ud, const OgmrCancelResidualInfo* info) {
        auto& w = *static_cast<ShieldWorld*>(ud);
        ++w.cancelResidualCalls;
        w.cancelledTotal += info->amount;
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    auto runToT2 = [&](ShieldWorld& w) {
        OgmrExecution exec = nullptr;
        EXPECT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        for (double dt : {1.0, 1.0}) {
            EXPECT_EQ(ogmrExecutionStep(exec, dt, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_TRUE(w.shieldActive);
        EXPECT_NEAR(w.upkeep, 20.0, kTol);
        return exec;
    };

    // 1. Natural expiry
    {
        ShieldWorld w{cShield, cRecoil};
        OgmrExecution exec = runToT2(w);
        for (int i = 0; i < 3; ++i) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_FALSE(w.shieldActive);
        EXPECT_NEAR(w.upkeep, 50.0, kTol);
        EXPECT_NEAR(w.recoil, 0.0, kTol);
        ASSERT_EQ(w.reasons.size(), 1u);
        EXPECT_EQ(w.reasons[0], OGMR_CLOSE_REASON_DEPLETED);
        EXPECT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_INVALID_STATE);
        EXPECT_EQ(ogmrExecutionCancel(exec, &w), OGMR_STATUS_INVALID_STATE);
        ogmrExecutionRelease(exec);
    }

    // 2 & 3. External shatter at dt=0 and dt=1 (NO Wake needed!)
    for (double shatterDt : {0.0, 1.0}) {
        ShieldWorld w{cShield, cRecoil};
        OgmrExecution exec = runToT2(w);
        w.shattered = true;
        ASSERT_EQ(ogmrExecutionStep(exec, shatterDt, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_FALSE(w.shieldActive);
        EXPECT_NEAR(w.upkeep, 20.0, kTol);
        EXPECT_NEAR(w.recoil, 30.0, kTol);
        EXPECT_EQ(w.recoilInLoc, "Boss_shatter");
        ASSERT_EQ(w.reasons.size(), 1u);
        EXPECT_EQ(w.reasons[0], OGMR_CLOSE_REASON_BY_WORLD);
        ogmrExecutionRelease(exec);
    }

    // 4. Explicit Cancel (zero recoil, CANCELLED, drains 30 held into cancelled residual)
    {
        ShieldWorld w{cShield, cRecoil};
        OgmrExecution exec = runToT2(w);
        ASSERT_EQ(ogmrExecutionCancel(exec, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);
        EXPECT_FALSE(w.shieldActive);
        EXPECT_NEAR(w.upkeep, 20.0, kTol);
        EXPECT_NEAR(w.recoil, 0.0, kTol);
        EXPECT_DOUBLE_EQ(exec->physicalHeld(0), 0.0);
        EXPECT_NEAR(exec->ledger[0].cancelled.toDoubleNearest(), 30.0, kTol);
        EXPECT_EQ(w.cancelResidualCalls, 1u);
        EXPECT_NEAR(w.cancelledTotal, 30.0, kTol);
        ASSERT_EQ(w.reasons.size(), 1u);
        EXPECT_EQ(w.reasons[0], OGMR_CLOSE_REASON_CANCELLED);
        EXPECT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_INVALID_STATE);
        EXPECT_EQ(ogmrExecutionCancel(exec, &w), OGMR_STATUS_INVALID_STATE);
        ogmrExecutionRelease(exec);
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
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("spirit"), &mSp), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("lifespan"), &mLf), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("ritual"), &mRit), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mSp, mRit, 1.0, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mLf, mRit, 50.0, 0.0), OGMR_STATUS_OK);
    const OgmrConceptId cSum = addConceptDesc(lb, "summon", {mRit});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
    OgmrNodeDesc d0{mSp, 0u, 50.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{mLf, 0u, 1.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d2{0u, cSum, 90.0, 0.5, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
    OgmrChannelDesc e0{n0, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    struct RitWorld {
        OgmrMeasureId mSp, mLf;
        bool supplyLife = false;
        bool staggerMode = false;
        bool fireLife = false;
        uint32_t summonCount = 0;
        double summonEnergy = 0.0;
        std::string tags;
    };

    AdapterCallbacks cbs{};
    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
        auto& w = *static_cast<RitWorld*>(ud);
        if (w.staggerMode) {
            if (info->measureId == w.mSp) {
                std::string s = "spirit";
                (void)ogmrInChannelContextSetOutLocus(ictx, bvStr(s));
                (void)ogmrInChannelContextSupply(ictx, 50.0);
                (void)ogmrInChannelContextClose(ictx);
            } else if (info->measureId == w.mLf && w.fireLife) {
                std::string s = "lifespan";
                (void)ogmrInChannelContextSetOutLocus(ictx, bvStr(s));
                (void)ogmrInChannelContextSupply(ictx, 1.0);
                (void)ogmrInChannelContextClose(ictx);
            }
            return;
        }
        if (info->measureId == w.mSp) {
            std::string s = "spirit";
            (void)ogmrInChannelContextSetOutLocus(ictx, bvStr(s));
            (void)ogmrInChannelContextSupply(ictx, 10.0 * info->dTau);
        } else if (info->measureId == w.mLf && w.supplyLife) {
            std::string s = "lifespan";
            (void)ogmrInChannelContextSetOutLocus(ictx, bvStr(s));
            (void)ogmrInChannelContextSupply(ictx, 0.2 * info->dTau);
        }
    };
    cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<RitWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            ++w.summonCount;
            w.summonEnergy += info->budget;
            w.tags = strFromView(info->inLocus);
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        }
    };
    cbs.outChannelStream = [](void*, const OgmrOutChannelStreamInfo*, OgmrOutChannelContext) {};
    cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
    cbs.mergeLoci = [](void*, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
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
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    // Single-source spam (15 ticks) -> 0 summons
    {
        RitWorld w{mSp, mLf, false, false};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        for (int i = 0; i < 15; ++i) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_EQ(w.summonCount, 0u);
        ogmrExecutionRelease(exec);
    }

    // Dual coincidence (5 ticks) -> 1 summon (90) with both spirit and lifespan tags
    {
        RitWorld w{mSp, mLf, true, false};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        for (int i = 0; i < 5; ++i) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_EQ(w.summonCount, 1u);
        EXPECT_NEAR(w.summonEnergy, 90.0, kTol);
        EXPECT_NE(w.tags.find("spirit"), std::string::npos);
        EXPECT_NE(w.tags.find("lifespan"), std::string::npos);
        ogmrExecutionRelease(exec);
    }

    // Stagger within window vs outside window
    {
        RitWorld wIn{mSp, mLf, false, true, false};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 0.5, &wIn), OGMR_STATUS_OK);
        wIn.fireLife = true;
        ASSERT_EQ(ogmrExecutionStep(exec, 0.2, &wIn), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(wIn.summonCount, 1u);
        EXPECT_NEAR(wIn.summonEnergy, 90.0, kTol);
        EXPECT_EQ(wIn.tags, "spirit+lifespan");
        ogmrExecutionRelease(exec);
    }
    {
        RitWorld wOut{mSp, mLf, false, true, false};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 5.0, &wOut), OGMR_STATUS_OK);
        wOut.fireLife = true;
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &wOut), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(wOut.summonCount, 0u);
        ogmrExecutionRelease(exec);
    }

    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* v1.0.0 TARGETED RUNTIME SEMANTIC TESTS                                    */
/* ========================================================================= */

// 1. Locus Fiber Isolation (x_in _|_ x_out), read-only OUT(NONE) NULL sink, and close delivery.
TEST(RuntimeConformance, V100_LocusFiberIsolation_XinPerpXout) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    const OgmrConceptId cCarrier = addConceptDesc(lb, "carrier", {mMana});
    const OgmrConceptId cFlow    = addConceptDesc(lb, "flow_sink", {mMana});
    const OgmrConceptId cRest    = addConceptDesc(lb, "rest_sink", {mMana});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nCar = 0, nFl = 0, nRs = 0;
    OgmrNodeDesc dIn{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dCar{0u, cCarrier, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dFl{0u, cFlow, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dRs{0u, cRest, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dCar, &nCar), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dFl, &nFl), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dRs, &nRs), OGMR_STATUS_OK);
    // FLOW 0.25 -> cFlow; REST 0.5 -> cRest (leaving 0.5 of REST spilling to persistent OUT(NONE)!)
    OgmrChannelDesc e0{nIn, nCar, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{nCar, nFl, OGMR_EXIT_KIND_FLOW, 0.25, kInf};
    OgmrChannelDesc e2{nCar, nRs, OGMR_EXIT_KIND_REST, 0.5, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    struct FiberWorld {
        OgmrConceptId cCarrier, cFlow, cRest;
        int tick = 0;
        uint32_t unhOpens = 0, unhCloses = 0;
        bool unhCtxWasNull = false;
        std::vector<std::pair<std::string, std::string>> carrierStepLoci; // (inLocus, outLocus)
        std::pair<std::string, std::string> carrierCloseLoci;
        std::vector<std::string> flowLoci, restLoci, unhLoci;
        double flowTotal = 0.0, restTotal = 0.0, unhTotal = 0.0;

        void recordDownstream(OgmrConceptId cid, double budget, OgmrBytesView inLoc, OgmrOutChannelContext octx) {
            if (cid == cFlow) {
                flowLoci.push_back(strFromView(inLoc));
                flowTotal += budget;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, budget), OGMR_STATUS_OK);
            } else if (cid == cRest) {
                restLoci.push_back(strFromView(inLoc));
                restTotal += budget;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, budget), OGMR_STATUS_OK);
            } else {
                EXPECT_EQ(octx, nullptr);
                unhCtxWasNull = (octx == nullptr);
                unhLoci.push_back(strFromView(inLoc));
                unhTotal += budget;
            }
        }
    } w{cCarrier, cFlow, cRest};

    AdapterCallbacks cbs{};
    cbs.inChannelOpen = [](void*, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        EXPECT_NE(octx, nullptr);
        EXPECT_EQ(strFromView(info->inLocus), "init_origin");
        std::string s = "in_open";
        EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, bvStr(s)), OGMR_STATUS_OK);
    };
    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        auto& fw = *static_cast<FiberWorld*>(ud);
        if (fw.tick == 4) {
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, 0.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
            return;
        }
        std::string loc = "in_t" + std::to_string(fw.tick);
        EXPECT_EQ(ogmrInChannelContextSetOutLocus(ictx, bvStr(loc)), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextSupply(ictx, 10.0), OGMR_STATUS_OK);
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        auto& fw = *static_cast<FiberWorld*>(ud);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) { ++fw.unhOpens; return; }
        if (info->conceptId == fw.cCarrier) {
            EXPECT_NE(octx, nullptr);
            EXPECT_EQ(strFromView(info->inLocus), "in_t1");
            std::string s = "carrier_open";
            EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, bvStr(s)), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 4.0), OGMR_STATUS_OK);
        }
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        static_cast<FiberWorld*>(ud)->recordDownstream(info->conceptId, info->budget, info->inLocus, octx);
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& fw = *static_cast<FiberWorld*>(ud);
        if (info->conceptId == fw.cCarrier) {
            EXPECT_NEAR(info->budget, 3.0, kTol);
            fw.carrierStepLoci.emplace_back(strFromView(info->inLocus), strFromView(info->outLocus));
            if (fw.tick == 1) {
                std::string s = "carrier_t1";
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, bvStr(s)), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
            } else if (fw.tick == 2) {
                // Do NOT touch outLocus; upstream refill with "in_t2" must NOT overwrite "carrier_t1"!
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
            } else {
                std::string s = "carrier_final";
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, bvStr(s)), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
            }
            return;
        }
        fw.recordDownstream(info->conceptId, info->budget, info->inLocus, octx);
    };
    cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
        auto& fw = *static_cast<FiberWorld*>(ud);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) { ++fw.unhCloses; return; }
        if (info->conceptId == fw.cCarrier) {
            fw.carrierCloseLoci = {strFromView(info->inLocus), strFromView(info->outLocus)};
        }
    };
    cbs.mergeLoci = [](void*, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
        std::string acc;
        for (uint32_t i = 0; i < count; ++i) {
            if (!acc.empty()) acc += "+";
            acc += strFromView(entries[i].locus);
        }
        (void)ogmrLocusSinkWrite(sink, bvStr(acc));
        return OGMR_TRUE;
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    std::string initLoc = "init_origin";
    OgmrExecutionDesc edesc{bvStr(initLoc), 100u, OGMR_STEP_MODE_FIXED};
    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);

    for (int t = 1; t <= 4; ++t) {
        w.tick = t;
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
    }
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_EQ(w.unhOpens, 0u);
    EXPECT_EQ(w.unhCloses, 0u);
    EXPECT_TRUE(w.unhCtxWasNull);

    // Carrier step loci: inLocus evolves strictly from upstream refills; outLocus stays strictly isolated!
    ASSERT_EQ(w.carrierStepLoci.size(), 3u);
    EXPECT_EQ(w.carrierStepLoci[0].first,  "in_t1");
    EXPECT_EQ(w.carrierStepLoci[0].second, "carrier_open");
    EXPECT_EQ(w.carrierStepLoci[1].first,  "in_t1+in_t2");
    EXPECT_EQ(w.carrierStepLoci[1].second, "carrier_t1"); // NEVER mutated by "in_t2"!
    EXPECT_EQ(w.carrierStepLoci[2].first,  "in_t1+in_t2+in_t3");
    EXPECT_EQ(w.carrierStepLoci[2].second, "carrier_t1"); // NEVER mutated by "in_t3"!

    // Close delivers BOTH distinct final inLocus and outLocus!
    EXPECT_EQ(w.carrierCloseLoci.first,  "in_t1+in_t2+in_t3");
    EXPECT_EQ(w.carrierCloseLoci.second, "carrier_final");

    // Downstream FLOW, REST, and OUT(NONE) all emit outLocus (never raw inLocus!)
    EXPECT_EQ(w.flowLoci, (std::vector<std::string>{"carrier_t1", "carrier_t1", "carrier_final"}));
    EXPECT_EQ(w.restLoci, (std::vector<std::string>{"carrier_t1", "carrier_t1", "carrier_final"}));
    EXPECT_EQ(w.unhLoci,  (std::vector<std::string>{"carrier_t1", "carrier_t1", "carrier_final"}));
    EXPECT_NEAR(w.flowTotal, 3.0, kTol);
    EXPECT_NEAR(w.restTotal, 13.5, kTol);
    EXPECT_NEAR(w.unhTotal,  13.5, kTol);

    ogmrExecutionRelease(exec);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

// 2. Control-Volume Creation Cost (20/100) -> Hold Sealed (80) -> Close Unseals Full 80 into MATCH/REST
TEST(RuntimeConformance, V100_ControlVolumeCreationCostHoldAndCloseUnseal) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    const OgmrConceptId cEntity = addConceptDesc(lb, "entity", {mMana});
    const OgmrConceptId cHit    = addConceptDesc(lb, "hit",    {mMana});
    const OgmrConceptId cDump   = addConceptDesc(lb, "dump",   {mMana});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nEnt = 0, nHit = 0, nDmp = 0;
    OgmrNodeDesc dIn{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dEnt{0u, cEntity, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dHit{0u, cHit, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dDmp{0u, cDump, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dEnt, &nEnt), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dHit, &nHit), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dDmp, &nDmp), OGMR_STATUS_OK);
    OgmrChannelDesc e0{nIn, nEnt, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{nEnt, nHit, OGMR_EXIT_KIND_MATCH, 1.0, kInf};
    OgmrChannelDesc e2{nEnt, nDmp, OGMR_EXIT_KIND_REST, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    struct HoldWorld {
        OgmrConceptId cEntity, cHit, cDump;
        int entStep = 0;
        bool triggerImpact = false;
        double creationPaid = 0.0, hitDmg = 0.0, dumpAmt = 0.0;
        std::string hitLoc, dumpLoc;
    } w{cEntity, cHit, cDump};

    AdapterCallbacks cbs{};
    cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        (void)ogmrInChannelContextSupply(ictx, 100.0);
        (void)ogmrInChannelContextClose(ictx);
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        auto& hw = *static_cast<HoldWorld*>(ud);
        if (info->conceptId == hw.cEntity) {
            std::string s = "entity_core";
            EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, bvStr(s)), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 20.0), OGMR_STATUS_OK);
        }
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& hw = *static_cast<HoldWorld*>(ud);
        if (info->conceptId == hw.cHit) {
            hw.hitDmg += info->budget;
            hw.hitLoc = strFromView(info->inLocus);
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        } else if (info->conceptId == hw.cDump) {
            hw.dumpAmt += info->budget;
            hw.dumpLoc = strFromView(info->inLocus);
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& hw = *static_cast<HoldWorld*>(ud);
        if (info->conceptId == hw.cEntity) {
            ++hw.entStep;
            if (hw.entStep == 1) {
                EXPECT_NEAR(info->budget, 20.0, kTol);
                hw.creationPaid += info->budget;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            } else if (!hw.triggerImpact) {
                EXPECT_DOUBLE_EQ(info->budget, 0.0);
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
            } else {
                EXPECT_DOUBLE_EQ(info->budget, 0.0);
                std::string target = "impact_target";
                std::string burst  = "unsealed_burst";
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, bvStr(burst)), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, bvStr(target), 0.25), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
            }
        }
    };
    cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
    // Step 1 (dt=1.0): creation cost 20 (B_eff=20), seals 80
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
    assertLedgerBalanced(exec);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
    EXPECT_NEAR(exec->physicalHeld(0), 80.0, kTol);
    EXPECT_NEAR(w.creationPaid, 20.0, kTol);
    EXPECT_NEAR(w.hitDmg, 0.0, kTol);
    EXPECT_NEAR(w.dumpAmt, 0.0, kTol);

    // Steps 2 & 3 (dt=0.0): idle event ticks hold exact 80 sealed
    for (int i = 0; i < 2; ++i) {
        ASSERT_EQ(ogmrExecutionStep(exec, 0.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
        EXPECT_NEAR(exec->physicalHeld(0), 80.0, kTol);
    }

    // Step 4 (dt=0.0): impact unseals full 80 -> 20 MATCH + 60 REST
    w.triggerImpact = true;
    ASSERT_EQ(ogmrExecutionStep(exec, 0.0, &w), OGMR_STATUS_OK);
    assertLedgerBalanced(exec);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_NEAR(exec->physicalHeld(0), 0.0, kTol);
    EXPECT_NEAR(w.hitDmg, 20.0, kTol);
    EXPECT_NEAR(w.dumpAmt, 60.0, kTol);
    EXPECT_EQ(w.hitLoc, "impact_target");
    EXPECT_EQ(w.dumpLoc, "unsealed_burst");

    ogmrExecutionRelease(exec);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

// 3. Zero-dTau Continuous Protection (step(0.0) never closes continuous OUT/OUT(NONE) or drains finite IntBuf)
TEST(RuntimeConformance, V100_ZeroDtContinuousProtection) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    const OgmrConceptId cSink = addConceptDesc(lb, "sink", {mMana});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // IN ->(w=0.8, B=4) cSink (0.2 spills to persistent OUT(NONE), and B=4 holds backlog in IntBuf!)
    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, cSink, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 0.8, 4.0};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    struct ZeroDtWorld {
        uint32_t outOpens = 0, outCloses = 0, unhOpens = 0, unhCloses = 0;
        std::set<OgmrChannelId> unhChIds;
        double absorbed = 0.0, unh = 0.0;
    } w;

    AdapterCallbacks cbs{};
    cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
        (void)ogmrInChannelContextSupply(ictx, 10.0 * info->dTau);
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
        auto& zw = *static_cast<ZeroDtWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) ++zw.outOpens;
        else ++zw.unhOpens;
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& zw = *static_cast<ZeroDtWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            zw.absorbed += info->budget;
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        } else {
            zw.unhChIds.insert(info->channelId);
            zw.unh += info->budget;
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& zw = *static_cast<ZeroDtWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            zw.absorbed += info->budget;
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        } else {
            EXPECT_EQ(octx, nullptr);
            zw.unhChIds.insert(info->channelId);
            zw.unh += info->budget;
        }
    };
    cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
        auto& zw = *static_cast<ZeroDtWorld*>(ud);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) ++zw.outCloses;
        else ++zw.unhCloses;
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);

    // Tick 1 (dt=1.0): supplies 10 -> 2 to persistent OUT(NONE), 8 to IntBuf(B=4) -> 4 emitted to cSink, 4 held in IntBuf!
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
    assertLedgerBalanced(exec);
    EXPECT_EQ(w.outOpens, 1u);
    EXPECT_EQ(w.unhOpens, 0u);
    EXPECT_EQ(w.unhChIds.size(), 1u);
    EXPECT_EQ(w.outCloses, 0u);
    EXPECT_EQ(w.unhCloses, 0u);
    EXPECT_NEAR(w.absorbed, 4.0, kTol);
    EXPECT_NEAR(w.unh, 2.0, kTol);
    EXPECT_NEAR(exec->physicalHeld(0), 4.0, kTol);

    // Tick 2 (dt=0.0): must NOT drain IntBuf, must NOT close continuous OUT(concept) or OUT(NONE)!
    ASSERT_EQ(ogmrExecutionStep(exec, 0.0, &w), OGMR_STATUS_OK);
    assertLedgerBalanced(exec);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
    EXPECT_EQ(w.outOpens, 1u);
    EXPECT_EQ(w.unhOpens, 0u);
    EXPECT_EQ(w.unhChIds.size(), 1u);
    EXPECT_EQ(w.outCloses, 0u);
    EXPECT_EQ(w.unhCloses, 0u);
    EXPECT_NEAR(w.absorbed, 4.0, kTol);
    EXPECT_NEAR(w.unh, 2.0, kTol);
    EXPECT_NEAR(exec->physicalHeld(0), 4.0, kTol);

    // Tick 3 (dt=1.0): reuses exact same open channels with zero close/reopen thrash!
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
    assertLedgerBalanced(exec);
    EXPECT_EQ(w.outOpens, 1u);
    EXPECT_EQ(w.unhOpens, 0u);
    EXPECT_EQ(w.unhChIds.size(), 1u);
    EXPECT_EQ(w.outCloses, 0u);
    EXPECT_EQ(w.unhCloses, 0u);
    EXPECT_NEAR(w.absorbed, 8.0, kTol);
    EXPECT_NEAR(w.unh, 4.0, kTol);
    EXPECT_NEAR(exec->physicalHeld(0), 8.0, kTol);

    ogmrExecutionRelease(exec);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

// 4. Stateless Adapter + Moving World Heap Pointer Across Step/Cancel & Shared Across Executions
TEST(RuntimeConformance, V100_StatelessAdapterWithMovingWorldUserdata) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mMana = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &mMana), OGMR_STATUS_OK);
    const OgmrConceptId cSink = addConceptDesc(lb, "sink", {mMana});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{mMana, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, cSink, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    struct MoveWorld {
        uint64_t magic = 0x56414C49445F5731ull;
        double supplyVal = 10.0;
        double absorbed = 0.0;
        uint32_t closes = 0;
    };

    AdapterCallbacks cbs{};
    cbs.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo*, OgmrChannelOpenContext) {
        EXPECT_EQ(static_cast<MoveWorld*>(ud)->magic, 0x56414C49445F5731ull);
    };
    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        auto& w = *static_cast<MoveWorld*>(ud);
        EXPECT_EQ(w.magic, 0x56414C49445F5731ull);
        (void)ogmrInChannelContextSupply(ictx, w.supplyVal);
    };
    cbs.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo*) {
        auto& w = *static_cast<MoveWorld*>(ud);
        EXPECT_EQ(w.magic, 0x56414C49445F5731ull);
        ++w.closes;
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {
        EXPECT_EQ(static_cast<MoveWorld*>(ud)->magic, 0x56414C49445F5731ull);
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<MoveWorld*>(ud);
        EXPECT_EQ(w.magic, 0x56414C49445F5731ull);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            w.absorbed += info->budget;
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<MoveWorld*>(ud);
        EXPECT_EQ(w.magic, 0x56414C49445F5731ull);
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            w.absorbed += info->budget;
            (void)ogmrOutChannelContextConsume(octx, info->budget);
        }
    };
    cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo*) {
        auto& w = *static_cast<MoveWorld*>(ud);
        EXPECT_EQ(w.magic, 0x56414C49445F5731ull);
        ++w.closes;
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    OgmrExecution exec1 = nullptr, exec2 = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec2), OGMR_STATUS_OK);

    // Tick 1 on heap allocation w1
    auto w1 = std::make_unique<MoveWorld>();
    ASSERT_EQ(ogmrExecutionStep(exec1, 1.0, w1.get()), OGMR_STATUS_OK);
    EXPECT_NEAR(w1->absorbed, 10.0, kTol);

    // Move to brand-new heap allocation w2; poison & destroy w1 so any stale pointer dereference fails immediately
    auto w2 = std::make_unique<MoveWorld>(*w1);
    w1->magic = 0xDEADBEEFDEADBEEFull;
    w1.reset();
    w2->supplyVal = 15.0;
    ASSERT_EQ(ogmrExecutionStep(exec1, 1.0, w2.get()), OGMR_STATUS_OK);
    EXPECT_NEAR(w2->absorbed, 25.0, kTol);

    // Concurrently drive a second independent Execution with the exact same stateless Adapter & separate World
    MoveWorld otherWorld;
    otherWorld.supplyVal = 7.0;
    ASSERT_EQ(ogmrExecutionStep(exec2, 1.0, &otherWorld), OGMR_STATUS_OK);
    EXPECT_NEAR(otherWorld.absorbed, 7.0, kTol);

    // Move to w3, poison & destroy w2, and Cancel exec1 with w3
    auto w3 = std::make_unique<MoveWorld>(*w2);
    w2->magic = 0xDEADBEEFDEADBEEFull;
    w2.reset();
    ASSERT_EQ(ogmrExecutionCancel(exec1, w3.get()), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrExecutionGetState(exec1), OGMR_EXECUTION_STATE_CANCELLED);
    EXPECT_EQ(w3->closes, 2u); // IN + OUT(sink)
    EXPECT_NEAR(w3->absorbed, 25.0, kTol);

    ogmrExecutionRelease(exec2);
    ogmrExecutionRelease(exec1);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

// 5. Diagnostic Clamping Firewall: All 5 v1.0.0 Codes + IEEE-754 Adversarial Values + Exact-Zero Fuel
TEST(RuntimeConformance, V100_DiagnosticClampingFirewallAll5Codes) {
    // Part A: All 5 diagnostic codes with adversarial NaN / -1 / +INF / -INF / overflow values
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("e"), &m), OGMR_STATUS_OK);
        const OgmrConceptId cAct  = addConceptDesc(lb, "act",  {m});
        const OgmrConceptId cFlow = addConceptDesc(lb, "flow", {m});
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        // nIn -> nAct; nAct ->(FLOW 0.25) nFlow (so consumable cap is 0.75 * discharge!)
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nAct = 0, nFlow = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dAct{0u, cAct, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dFl{0u, cFlow, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dAct, &nAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dFl, &nFlow), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nAct, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nAct, nFlow, OGMR_EXIT_KIND_FLOW, 0.25, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct FireWorld {
            OgmrConceptId cAct, cFlow;
            int inStep = 0;
            int actStep = 0;
            double openBwOverride = 8.0;
            std::vector<OgmrDiagnosticCode> codes;
            std::vector<double> clamped;
            double match1Amt = 0.0, match2Amt = 0.0, flowAmt = 0.0;
        };

        // Part A1: BANDWIDTH_CLAMPED across NaN, -1.0, and -INFINITY on openOut -> clamped to 0.0!
        for (double badBw : {std::numeric_limits<double>::quiet_NaN(), -1.0, -kInf}) {
            FireWorld bwW{cAct, cFlow, 0, 0, badBw};
            AdapterCallbacks bwCbs{};
            bwCbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 5.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            bwCbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
                auto& w = *static_cast<FireWorld*>(ud);
                if (info->conceptId == w.cAct) {
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, w.openBwOverride), OGMR_STATUS_OK);
                }
            };
            bwCbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {};
            bwCbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                auto& w = *static_cast<FireWorld*>(ud);
                if (info->conceptId == w.cAct) {
                    EXPECT_DOUBLE_EQ(info->budget, 0.0);
                    EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                }
            };
            bwCbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            bwCbs.diagnostic = [](void* ud, const OgmrDiagnostic* d) {
                auto& w = *static_cast<FireWorld*>(ud);
                w.codes.push_back(d->code);
                w.clamped.push_back(d->clamped);
            };
            ScopedAdapter bwAdp(makeAdapter(ctx, bwCbs));
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, bwAdp, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &bwW), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            ASSERT_EQ(bwW.codes.size(), 1u);
            EXPECT_EQ(bwW.codes[0], OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED);
            EXPECT_DOUBLE_EQ(bwW.clamped[0], 0.0);
            ogmrExecutionRelease(exec);
        }

        // Part A2: SUPPLIED_CLAMPED (NaN/-1/+INF/-INF), CONSUMED_CLAMPED (> budget, NaN), MATCH_GAIN_CLAMPED (> 1)
        FireWorld fw{cAct, cFlow, 0, 0, 8.0};
        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto& w = *static_cast<FireWorld*>(ud);
            const double qNaN = std::numeric_limits<double>::quiet_NaN();
            ++w.inStep;
            if (w.inStep == 1)      (void)ogmrInChannelContextSupply(ictx, qNaN); // SUPPLIED_CLAMPED -> 0
            else if (w.inStep == 2) (void)ogmrInChannelContextSupply(ictx, -1.0); // SUPPLIED_CLAMPED -> 0
            else if (w.inStep == 3) (void)ogmrInChannelContextSupply(ictx, kInf); // SUPPLIED_CLAMPED -> 0
            else if (w.inStep == 4) (void)ogmrInChannelContextSupply(ictx, -kInf);// SUPPLIED_CLAMPED -> 0
            else if (w.inStep == 5) {
                (void)ogmrInChannelContextSupply(ictx, 20.0);
                (void)ogmrInChannelContextClose(ictx);
            }
        };
        cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
            auto& w = *static_cast<FireWorld*>(ud);
            if (info->conceptId == w.cAct) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 8.0), OGMR_STATUS_OK);
            }
        };
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto& w = *static_cast<FireWorld*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                const std::string loc = strFromView(info->inLocus);
                if (loc == "m1") w.match1Amt += info->budget;
                else if (loc == "m2") w.match2Amt += info->budget;
            }
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& w = *static_cast<FireWorld*>(ud);
            const double qNaN = std::numeric_limits<double>::quiet_NaN();
            if (info->conceptId == w.cAct) {
                ++w.actStep;
                if (w.actStep == 1) {
                    // B_eff=8 -> sliced=8, FLOW=2, budget=6. Consuming 99 -> CONSUMED_CLAMPED(6.0); holds 12.
                    EXPECT_NEAR(info->budget, 6.0, kTol);
                    (void)ogmrOutChannelContextConsume(octx, 99.0);
                } else if (w.actStep == 2) {
                    // B_eff=8 -> sliced=8, FLOW=2, budget=6. NaN consumed -> CONSUMED_CLAMPED(0.0);
                    // Close unseals remaining 4 + slice residual 6 = 10; MATCH gains 3+1=4 -> MATCH_GAIN_CLAMPED(1.0)
                    // splitting 10 into 7.5 (m1) and 2.5 (m2)!
                    std::string h1 = "m1", h2 = "m2";
                    (void)ogmrOutChannelContextAddMatch(octx, bvStr(h1), 3.0);
                    (void)ogmrOutChannelContextAddMatch(octx, bvStr(h2), 1.0);
                    (void)ogmrOutChannelContextConsume(octx, qNaN);
                    (void)ogmrOutChannelContextClose(octx);
                }
                return;
            }
            if (info->conceptId == w.cFlow) {
                w.flowAmt += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        cbs.diagnostic = [](void* ud, const OgmrDiagnostic* d) {
            auto& w = *static_cast<FireWorld*>(ud);
            w.codes.push_back(d->code);
            w.clamped.push_back(d->clamped);
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        for (int i = 0; i < 6; ++i) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &fw), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_NEAR(fw.flowAmt, 4.0, kTol);
        EXPECT_NEAR(fw.match1Amt, 7.5, kTol);
        EXPECT_NEAR(fw.match2Amt, 2.5, kTol);

        const std::vector<OgmrDiagnosticCode> expectedCodes = {
            OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED,
            OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED,
            OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED,
            OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED,
            OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED,
            OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED,
            OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED
        };
        const std::vector<double> expectedClamped = {
            0.0, 0.0, 0.0, 0.0,
            6.0, 0.0, 1.0
        };
        EXPECT_EQ(fw.codes, expectedCodes);
        ASSERT_EQ(fw.clamped.size(), expectedClamped.size());
        for (size_t i = 0; i < expectedClamped.size(); ++i) {
            EXPECT_NEAR(fw.clamped[i], expectedClamped[i], kTol) << "idx=" << i;
        }
        ogmrExecutionRelease(exec);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }

    // Part B: Exact-zero fuel boundary (3 -> 0 diags FINISHED; 2 -> 1 ACTIVATION_LIMIT_HIT ACTIVE, resumes cleanly)
    for (uint32_t fuelLim : {3u, 2u}) {
        OgmrContextDesc cdExact{nullptr, fuelLim, 0.0};
        OgmrContext ctxEx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdExact, &ctxEx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lbEx = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctxEx, &lbEx), OGMR_STATUS_OK);
        OgmrMeasureId mEx = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbEx, sv("m"), &mEx), OGMR_STATUS_OK);
        const OgmrConceptId cEx = addConceptDesc(lbEx, "out", {mEx});
        OgmrLexicon lexEx = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbEx, &lexEx), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lbEx);

        OgmrGraphBuilder pbEx = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexEx, &pbEx), OGMR_STATUS_OK);
        OgmrNodeId x0 = 0, x1 = 0;
        OgmrNodeDesc dx0{mEx, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dx1{0u, cEx, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pbEx, &dx0, &x0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pbEx, &dx1, &x1), OGMR_STATUS_OK);
        OgmrChannelDesc xe{x0, x1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pbEx, &xe), OGMR_STATUS_OK);
        OgmrGraph gEx = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pbEx, &gEx), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pbEx);

        struct FuelW { std::vector<OgmrDiagnosticCode> diags; double absorbed = 0.0; } fw;
        AdapterCallbacks exCbs{};
        exCbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 5.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        exCbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
        exCbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                static_cast<FuelW*>(ud)->absorbed += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        exCbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                static_cast<FuelW*>(ud)->absorbed += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        exCbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        exCbs.diagnostic = [](void* ud, const OgmrDiagnostic* d) {
            static_cast<FuelW*>(ud)->diags.push_back(d->code);
        };
        ScopedAdapter exAdp(makeAdapter(ctxEx, exCbs));

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gEx, exAdp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &fw), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        if (fuelLim == 3u) {
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
            EXPECT_NEAR(fw.absorbed, 5.0, kTol);
            EXPECT_TRUE(fw.diags.empty());
        } else {
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
            EXPECT_EQ(fw.absorbed, 0.0);
            ASSERT_EQ(fw.diags.size(), 1u);
            EXPECT_EQ(fw.diags[0], OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &fw), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
            EXPECT_NEAR(fw.absorbed, 5.0, kTol);
        }
        ogmrExecutionRelease(exec);
        ogmrGraphRelease(gEx);
        ogmrLexiconRelease(lexEx);
        ogmrContextRelease(ctxEx);
    }
}

/* ========================================================================= */
/* STRUCTURAL & AUTHORING INVARIANTS (Rule 4, Whitelists, Cycles, Composition)*/
/* ========================================================================= */

TEST(RuntimeConformance, StructuralRule4_Arbitrage_And_AllowedMeasuresWhitelist) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId mGold = 0, mSilver = 0, mCopper = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("gold"), &mGold), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("silver"), &mSilver), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("copper"), &mCopper), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mGold, mSilver, 8.0, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mSilver, mGold, 0.125, 0.0), OGMR_STATUS_OK);

    const OgmrConceptId cAny   = addConceptDesc(lb, "any_act");
    const OgmrConceptId cGold  = addConceptDesc(lb, "gold_act", {mGold});
    const OgmrConceptId cMetal = addConceptDesc(lb, "metal_act", {mGold, mSilver});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 1. Concept allowedMeasures enforcement (0=any explicit, 1=auto-inherit/exact, >=2=explicit whitelist)
    {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId id = 0;
        // Wildcard requires explicit measure
        OgmrNodeDesc dAnyNoM{0u, cAny, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dAnyNoM, &id), OGMR_STATUS_INVALID_ARGUMENT);
        OgmrNodeDesc dAnyCopper{mCopper, cAny, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dAnyCopper, &id), OGMR_STATUS_OK);
        // Bound (1): auto-inherits on 0, rejects wrong measure
        OgmrNodeDesc dGoldAuto{0u, cGold, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dGoldAuto, &id), OGMR_STATUS_OK);
        OgmrNodeDesc dGoldWrong{mSilver, cGold, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dGoldWrong, &id), OGMR_STATUS_INVALID_ARGUMENT);
        // Whitelist (>=2): rejects 0 and non-member, accepts members
        OgmrNodeDesc dMetNoM{0u, cMetal, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dMetCopper{mCopper, cMetal, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dMetSilver{mSilver, cMetal, 0.0, 0.0, 0u, nullptr};
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dMetNoM, &id), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dMetCopper, &id), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &dMetSilver, &id), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);
    }

    // 2. Lossless cross-measure B=+inf cycle REJECTED; contractive (w=0.5) ACCEPTED & finishes in 1 step
    for (bool contractive : {false, true}) {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nG = 0, nS = 0;
        OgmrNodeDesc dG{mGold, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dS{mSilver, 0u, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dG, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dG, &nG), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dS, &nS), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nG, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nG, nS, OGMR_EXIT_KIND_NONE, contractive ? 0.5 : 1.0, kInf};
        OgmrChannelDesc e2{nS, nG, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        if (!contractive) {
            EXPECT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(g, nullptr);
        } else {
            ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
            double unhGold = 0.0;
            AdapterCallbacks cbs{};
            cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 100.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
            cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext) {
                *static_cast<double*>(ud) += info->budget;
            };
            cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext) {
                *static_cast<double*>(ud) += info->budget;
            };
            cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            ScopedAdapter adp(makeAdapter(ctx, cbs));
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &unhGold), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
            EXPECT_NEAR(unhGold, 100.0, 1e-6);
            ogmrExecutionRelease(exec);
            ogmrGraphRelease(g);
        }
        ogmrGraphBuilderRelease(pb);
    }

    // 3. Accepted contractive WorldOut FLOW cycle & rejected lossless LIF / FLOW cycles
    {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc dR{mGold, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cGold, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dA, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n1, OGMR_EXIT_KIND_FLOW, 0.5, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct FlowW { double absorbed = 0.0, unhandled = 0.0; uint32_t diags = 0; } w;
        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 10.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto& s = *static_cast<FlowW*>(ud);
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                s.absorbed += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            } else {
                s.unhandled += info->budget;
            }
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& s = *static_cast<FlowW*>(ud);
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                s.absorbed += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            } else {
                s.unhandled += info->budget;
            }
        };
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        cbs.diagnostic = [](void* ud, const OgmrDiagnostic*) { ++static_cast<FlowW*>(ud)->diags; };
        ScopedAdapter adp(makeAdapter(ctx, cbs));
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(w.diags, 0u);
        EXPECT_NEAR(w.absorbed + w.unhandled, 10.0, 1e-9);
        ogmrExecutionRelease(exec);
        ogmrGraphRelease(g);
    }

    // Lossless LIF self-loop & 2-node FLOW cycle rejected
    for (int badKind : {0, 1}) {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc d0{mGold, 0u, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        if (badKind == 0) {
            OgmrNodeDesc d1{mGold, 0u, 10.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{n1, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        } else {
            OgmrNodeDesc dA{0u, cGold, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dA, &n1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dA, &n2), OGMR_STATUS_OK);
            OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_FLOW, 1.0, kInf};
            OgmrChannelDesc e2{n2, n1, OGMR_EXIT_KIND_FLOW, 1.0, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_VALIDATION_FAILED);
        ogmrGraphBuilderRelease(pb);
    }

    // Global arbitrage cycle rejection (8 * 0.2 = 1.6 > 1)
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

TEST(RuntimeConformance, Audit_SubstepEquivalence_PipeSemigroup_OrderB_And_Composition) {
    OgmrContextDesc cdesc{nullptr, 0u, 1e-6};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("e"), &m), OGMR_STATUS_OK);
    const OgmrConceptId c1 = addConceptDesc(lb, "beam", {m}, {makeParamDesc("intensity", 10.0, 25.0)});
    const OgmrConceptId c2 = addConceptDesc(lb, "sink", {m});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 1. Substep Direct vs Piped equivalence + clamped param [99 -> 25] + sourceTag=77
    auto runSub = [&](bool piped) {
        OgmrGraphBuilder pb = nullptr;
        EXPECT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        double p = 99.0;
        if (!piped) {
            OgmrNodeId n0 = 0, n1 = 0;
            OgmrNodeDesc d0{m, 0u, 20.0, 0.5, 0u, nullptr};
            OgmrNodeDesc d1{0u, c1, 0.0, 0.0, 1u, &p};
            EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        } else {
            OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
            OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc d1{m, 0u, 20.0, 0.5, 0u, nullptr};
            OgmrNodeDesc d2{0u, c1, 0.0, 0.0, 1u, &p};
            EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
            OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 15.0};
            OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        EXPECT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct SubW {
            bool direct = true;
            std::vector<double> dts, unhBudgets;
            std::set<OgmrChannelId> unhChIds;
            uint32_t unhOpens = 0;
            double absorbed = 0.0, seenStepP = 0.0, seenCloseP = 0.0;
            uint64_t seenStepTag = 0, seenCloseTag = 0;
        } w{!piped};

        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
            auto& sw = *static_cast<SubW*>(ud);
            if (sw.direct) {
                (void)ogmrInChannelContextSupply(ictx, 15.0 * info->dTau);
            } else {
                (void)ogmrInChannelContextSupply(ictx, 100.0);
                (void)ogmrInChannelContextClose(ictx);
            }
        };
        cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++static_cast<SubW*>(ud)->unhOpens;
                return;
            }
            // Finite high bandwidth (1000.0) routes the PULSE firing through stepStream so we verify
            // exact remaining sub-step duration dTau while still draining all 20.0 in one tick.
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 1000.0), OGMR_STATUS_OK);
        };
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto& sw = *static_cast<SubW*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                sw.unhChIds.insert(info->channelId);
                sw.unhBudgets.push_back(info->budget);
            } else {
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& sw = *static_cast<SubW*>(ud);
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                sw.dts.push_back(info->dTau);
                sw.absorbed += info->budget;
                if (info->paramCount == 1u) sw.seenStepP = info->params[0];
                sw.seenStepTag = info->sourceTag;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            } else {
                EXPECT_EQ(octx, nullptr);
                sw.unhChIds.insert(info->channelId);
                sw.unhBudgets.push_back(info->budget);
            }
        };
        cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
            auto& sw = *static_cast<SubW*>(ud);
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                if (info->paramCount == 1u) sw.seenCloseP = info->params[0];
                sw.seenCloseTag = info->sourceTag;
            }
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        OgmrExecutionDesc edesc{{nullptr, 0}, 77u, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrExecution exec = nullptr;
        EXPECT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
        for (int i = 0; i < 3; ++i) {
            EXPECT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        ogmrExecutionRelease(exec);
        ogmrGraphRelease(g);
        return w;
    };

    auto wDirect = runSub(false);
    auto wPiped  = runSub(true);
    EXPECT_EQ(wDirect.unhOpens, 0u);
    EXPECT_EQ(wPiped.unhOpens, 0u);
    EXPECT_EQ(wDirect.unhChIds.size(), 1u);
    EXPECT_EQ(wPiped.unhChIds.size(), 1u);
    ASSERT_EQ(wDirect.dts.size(), 1u);
    ASSERT_EQ(wPiped.dts.size(), 1u);
    EXPECT_GT(wDirect.dts[0], 0.0);
    EXPECT_NEAR(wDirect.dts[0], wPiped.dts[0], 1e-12);
    ASSERT_EQ(wDirect.unhBudgets.size(), 3u);
    ASSERT_EQ(wPiped.unhBudgets.size(), 3u);
    for (size_t i = 0; i < 3u; ++i) EXPECT_NEAR(wDirect.unhBudgets[i], wPiped.unhBudgets[i], 1e-12);
    EXPECT_NEAR(wDirect.absorbed, 20.0, kTol);
    EXPECT_NEAR(wPiped.absorbed, 20.0, kTol);
    EXPECT_NEAR(wDirect.seenStepP, 25.0, kTol);
    EXPECT_NEAR(wDirect.seenCloseP, 25.0, kTol);
    EXPECT_EQ(wDirect.seenStepTag, 77u);
    EXPECT_EQ(wDirect.seenCloseTag, 77u);

    // 2. 2-stage IntBuf(6) -> IntBuf(4) semigroup invariance ([1]==[0.5,0.5]==[0.25x4]==4; [2]==[1,1]==8; [3]==10)
    {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dS{0u, c2, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dS, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 6.0};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, 4.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 10.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        auto runPipe = [&](const std::vector<double>& dts) {
            double abs = 0.0;
            OgmrExecution exec = nullptr;
            EXPECT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
            for (double dt : dts) {
                EXPECT_EQ(ogmrExecutionStep(exec, dt, &abs), OGMR_STATUS_OK);
                assertLedgerBalanced(exec);
            }
            ogmrExecutionRelease(exec);
            return abs;
        };

        EXPECT_NEAR(runPipe({1.0}), 4.0, kTol);
        EXPECT_NEAR(runPipe({0.5, 0.5}), 4.0, kTol);
        EXPECT_NEAR(runPipe({0.25, 0.25, 0.25, 0.25}), 4.0, kTol);
        EXPECT_NEAR(runPipe({2.0}), 8.0, kTol);
        EXPECT_NEAR(runPipe({1.0, 1.0}), 8.0, kTol);
        EXPECT_NEAR(runPipe({3.0}), 10.0, kTol);
        EXPECT_NEAR(runPipe({1.0, 1.0, 1.0}), 10.0, kTol);
        ogmrGraphRelease(g);
    }

    // 3. B7 single-step leak coalescing + Zero-supply IN immediate close + DecayTerm quantumEpsilon finite termination
    {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c2, 20.0, 1.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        // Zero-supply IN immediate close -> FINISHED
        {
            uint32_t inCloses = 0;
            AdapterCallbacks cbs{};
            cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 0.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            cbs.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
                if (info->reason == OGMR_CLOSE_REASON_BY_WORLD) ++(*static_cast<uint32_t*>(ud));
            };
            cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
            cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {};
            cbs.outChannelStream = [](void*, const OgmrOutChannelStreamInfo*, OgmrOutChannelContext) {};
            cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            ScopedAdapter adp(makeAdapter(ctx, cbs));
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &inCloses), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
            EXPECT_EQ(inCloses, 1u);
            ogmrExecutionRelease(exec);
        }

        // B7: Tick 2 has BOTH standing alpha-decay AND inflow beta-leak -> EXACTLY 1 OUT(NONE) step!
        {
            uint32_t unhSteps = 0;
            AdapterCallbacks cbs{};
            cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 10.0 * info->dTau);
            };
            cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
            cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) ++(*static_cast<uint32_t*>(ud));
                else (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) ++(*static_cast<uint32_t*>(ud));
                else (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            ScopedAdapter adp(makeAdapter(ctx, cbs));
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &unhSteps), OGMR_STATUS_OK);
            unhSteps = 0;
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &unhSteps), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            EXPECT_EQ(unhSteps, 1u);
            ogmrExecutionRelease(exec);
        }

        // DecayTerm quantumEpsilon finite termination
        {
            double unh = 0.0;
            AdapterCallbacks cbs{};
            cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                (void)ogmrInChannelContextSupply(ictx, 1.0);
                (void)ogmrInChannelContextClose(ictx);
            };
            cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
            cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext) {
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) *static_cast<double*>(ud) += info->budget;
            };
            cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext) {
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) *static_cast<double*>(ud) += info->budget;
            };
            cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            ScopedAdapter adp(makeAdapter(ctx, cbs));
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &unh), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 100.0, &unh), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
            EXPECT_NEAR(unh, 1.0, kTol);
            EXPECT_NEAR(exec->physicalHeld(0), 0.0, kTol);
            ogmrExecutionRelease(exec);
        }

        ogmrGraphRelease(g);
    }

    // 4a. E1: Acyclic 3-hop DAG tiny slice (1e-7 < qEps=1e-6) MUST NOT be dust-flushed!
    {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dS{0u, c2, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dS, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{n2, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct TinyW { double abs = 0.0, unh = 0.0; } w;
        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 1e-7);
            (void)ogmrInChannelContextClose(ictx);
        };
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto& s = *static_cast<TinyW*>(ud);
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                s.abs += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            } else {
                s.unh += info->budget;
            }
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& s = *static_cast<TinyW*>(ud);
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                s.abs += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            } else {
                s.unh += info->budget;
            }
        };
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        ScopedAdapter adp(makeAdapter(ctx, cbs));
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_NEAR(w.abs, 1e-7, 1e-16);
        EXPECT_NEAR(w.unh, 0.0, 1e-16);
        ogmrExecutionRelease(exec);
        ogmrGraphRelease(g);
    }

    // 4b. E2: Reconverging continuous diamond -> single OUT step, single mergeLoci call, exact 100
    {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dS{0u, c2, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dS, &n3), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 0.6, kInf};
        OgmrChannelDesc e1{n0, n2, OGMR_EXIT_KIND_NONE, 0.4, kInf};
        OgmrChannelDesc e2{n1, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{n2, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct DiaW { double abs = 0.0, unh = 0.0; int outSteps = 0, merges = 0; } w;
        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 100.0 * info->dTau);
        };
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
        cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {};
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& s = *static_cast<DiaW*>(ud);
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                ++s.outSteps;
                s.abs += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            } else {
                s.unh += info->budget;
            }
        };
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        cbs.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink) -> OgmrBool {
            ++static_cast<DiaW*>(ud)->merges;
            return OGMR_FALSE;
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(w.outSteps, 1);
        EXPECT_EQ(w.merges, 1);
        EXPECT_NEAR(w.abs, 100.0, kTol);
        EXPECT_NEAR(w.unh, 0.0, kTol);
        ogmrExecutionRelease(exec);
        ogmrGraphRelease(g);
    }

    // 5. M1-a: 3-branch fan-in N-ary mergeLoci & fallbacks (NULL / FALSE / TRUE without write ALL pick "A" weight=6)
    {
        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0, n4 = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dT{0u, c2, 10.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &n3), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dT, &n4), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n4, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{n1, n4, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{n2, n3, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e3{n3, n4, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        for (int mergeMode : {0, 1, 2}) {
            struct MergeW {
                int openIdx = 0, mode = 0;
                std::vector<std::pair<OgmrChannelId, double>> amts;
                uint32_t mergeCalls = 0, lastEntryCount = 0;
                std::string firedLoc;
            } w;
            w.mode = mergeMode;
            OgmrMergeLociFn mf = (mergeMode == 0) ? nullptr :
                static_cast<OgmrMergeLociFn>([](void* ud, uint32_t count, const OgmrLocusMergeEntry*, OgmrLocusSink) -> OgmrBool {
                    auto& mw = *static_cast<MergeW*>(ud);
                    ++mw.mergeCalls;
                    mw.lastEntryCount = count;
                    return (mw.mode == 1) ? OGMR_FALSE : OGMR_TRUE;
                });
            AdapterCallbacks cbs{};
            cbs.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext octx) {
                auto& mw = *static_cast<MergeW*>(ud);
                const char* names[3] = {"C", "B", "A"};
                const double vals[3] = {3.0, 4.0, 6.0};
                const int idx = std::min(mw.openIdx++, 2);
                std::string s(names[idx]);
                (void)ogmrChannelOpenContextSetOutLocus(octx, bvStr(s));
                mw.amts.emplace_back(info->channelId, vals[idx]);
            };
            cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
                auto& mw = *static_cast<MergeW*>(ud);
                (void)ogmrInChannelContextClose(ictx);
                for (const auto& p : mw.amts) {
                    if (p.first == info->channelId) { (void)ogmrInChannelContextSupply(ictx, p.second); return; }
                }
            };
            cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    static_cast<MergeW*>(ud)->firedLoc = strFromView(info->inLocus);
                }
            };
            cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            cbs.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
            };
            cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            cbs.mergeLoci = mf;
            ScopedAdapter adp(makeAdapter(ctx, cbs));
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            EXPECT_EQ(w.firedLoc, "A");
            if (mergeMode != 0) {
                EXPECT_EQ(w.mergeCalls, 1u);
                EXPECT_EQ(w.lastEntryCount, 3u);
            }
            ogmrExecutionRelease(exec);
        }
        ogmrGraphRelease(g);
    }

    // 6. APSP 4th-key tie-break + Order-B Isomorphism Equivariance + Cross-Lexicon OgmrGraphBuilder Composition
    {
        auto buildApspLex = [&](bool rev) {
            OgmrLexiconBuilder l = nullptr;
            EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &l), OGMR_STATUS_OK);
            OgmrMeasureId m0 = 0, m1 = 0, m2 = 0, m3 = 0;
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(l, sv("m0"), &m0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(l, sv("m1"), &m1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(l, sv("m2"), &m2), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(l, sv("m3"), &m3), OGMR_STATUS_OK);
            if (!rev) {
                EXPECT_EQ(ogmrLexiconBuilderAddConversion(l, m0, m1, 1.0, 0.2), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrLexiconBuilderAddConversion(l, m1, m3, 1.0, 0.2), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrLexiconBuilderAddConversion(l, m0, m2, 1.0, 0.2), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrLexiconBuilderAddConversion(l, m2, m3, 1.0, 0.2), OGMR_STATUS_OK);
            } else {
                EXPECT_EQ(ogmrLexiconBuilderAddConversion(l, m0, m2, 1.0, 0.2), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrLexiconBuilderAddConversion(l, m2, m3, 1.0, 0.2), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrLexiconBuilderAddConversion(l, m0, m1, 1.0, 0.2), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrLexiconBuilderAddConversion(l, m1, m3, 1.0, 0.2), OGMR_STATUS_OK);
            }
            OgmrLexicon lx = nullptr;
            EXPECT_EQ(ogmrLexiconBuilderBuild(l, &lx), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(l);
            return lx;
        };
        OgmrLexicon lexAB = buildApspLex(false);
        OgmrLexicon lexBA = buildApspLex(true);
        ASSERT_NE(lexAB->getRoute(0, 3), nullptr);
        ASSERT_NE(lexBA->getRoute(0, 3), nullptr);
        EXPECT_EQ(lexAB->getRoute(0, 3)->edges[0].v, 1u);
        EXPECT_EQ(lexBA->getRoute(0, 3)->edges[0].v, 1u);
        ogmrLexiconRelease(lexBA);
        ogmrLexiconRelease(lexAB);

        // Order-B equivariance across swapped OgmrGraphBuilder instances
        auto buildBranch = [&](double bw) {
            OgmrGraphBuilder gbBranch = nullptr;
            EXPECT_EQ(ogmrGraphBuilderCreate(lex, &gbBranch), OGMR_STATUS_OK);
            OgmrNodeId n0 = 0, n1 = 0;
            OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc d1{0u, c2, 0.0, 0.0, 0u, nullptr};
            EXPECT_EQ(ogmrGraphBuilderAddNode(gbBranch, &d0, &n0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphBuilderAddNode(gbBranch, &d1, &n1), OGMR_STATUS_OK);
            OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, bw};
            EXPECT_EQ(ogmrGraphBuilderAddChannel(gbBranch, &ch), OGMR_STATUS_OK);
            OgmrGraph sub = nullptr;
            EXPECT_EQ(ogmrGraphBuilderBuild(gbBranch, &sub), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gbBranch);
            return sub;
        };
        OgmrGraph sub10 = buildBranch(10.0), sub20 = buildBranch(20.0);
        auto getEntryOrder = [&](bool swap) {
            OgmrGraphBuilder gb = nullptr;
            EXPECT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
            OgmrInstanceId i1 = 0, i2 = 0;
            EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, swap ? sub20 : sub10, &i1), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrGraphBuilderAddInstance(gb, swap ? sub10 : sub20, &i2), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            EXPECT_EQ(ogmrGraphBuilderBuild(gb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gb);
            std::vector<double> bws;
            const uint32_t cnt = ogmrGraphGetEntryCount(g);
            for (uint32_t i = 0; i < cnt; ++i) {
                OgmrGraphEntryInfo ei{};
                EXPECT_EQ(ogmrGraphGetEntryAt(g, i, &ei), OGMR_STATUS_OK);
                bws.push_back(ei.topologyBandwidth);
            }
            ogmrGraphRelease(g);
            return bws;
        };
        const auto ordXY = getEntryOrder(false);
        const auto ordYX = getEntryOrder(true);
        ASSERT_EQ(ordXY.size(), 2u);
        EXPECT_EQ(ordXY, ordYX);
        EXPECT_NEAR(ordXY[0], 10.0, kTol);
        EXPECT_NEAR(ordXY[1], 20.0, kTol);
        ogmrGraphRelease(sub20);
        ogmrGraphRelease(sub10);

        // Cross-lexicon multi-import + OgmrGraphBuilder AddInstance / GetInstanceNode / AddChannel end-to-end
        OgmrLexiconBuilder lbA = nullptr, lbB = nullptr, lbBridge = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbB), OGMR_STATUS_OK);
        OgmrMeasureId mA = 0, mB = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbA, sv("domA_mana"), &mA), OGMR_STATUS_OK);
        const OgmrConceptId cA = addConceptDesc(lbA, "domA_gate", {mA});
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbB, sv("domB_heat"), &mB), OGMR_STATUS_OK);
        const OgmrConceptId cB = addConceptDesc(lbB, "domB_burn", {mB});
        OgmrLexicon lexA = nullptr, lexB = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbA, &lexA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbB, &lexB), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lbA);
        ogmrLexiconBuilderRelease(lbB);

        OgmrGraphBuilder gbA = nullptr, gbB = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexA, &gbA), OGMR_STATUS_OK);
        OgmrNodeId aIn = 0, aGate = 0;
        OgmrNodeDesc dAIn{mA, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dAGate{0u, cA, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbA, &dAIn, &aIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbA, &dAGate, &aGate), OGMR_STATUS_OK);
        OgmrChannelDesc chA{aIn, aGate, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gbA, &chA), OGMR_STATUS_OK);
        OgmrGraph gA = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbA, &gA), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gbA);

        ASSERT_EQ(ogmrGraphBuilderCreate(lexB, &gbB), OGMR_STATUS_OK);
        OgmrNodeId bBurn = 0;
        OgmrNodeDesc dBBurn{0u, cB, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(gbB, &dBBurn, &bBurn), OGMR_STATUS_OK);
        OgmrGraph gB = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gbB, &gB), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrGraphGetEntryCount(gB), 0u);
        ogmrGraphBuilderRelease(gbB);

        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lbBridge), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderImport(lbBridge, lexA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderImport(lbBridge, lexB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lbBridge, mA, mB, 2.0, 0.0), OGMR_STATUS_OK);
        OgmrLexicon lexBridge = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lbBridge, &lexBridge), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lbBridge);

        OgmrGraphBuilder gb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lexBridge, &gb), OGMR_STATUS_OK);
        OgmrInstanceId iA = 0, iB = 0;
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, gA, &iA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddInstance(gb, gB, &iB), OGMR_STATUS_OK);

        OgmrNodeId tmpNode = 0u, aGateNode = 0u, bBurnNode = 0u;
        EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gb, 0u, aGate, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrGraphBuilderGetInstanceNode(gb, 99u, aGate, &tmpNode), OGMR_STATUS_NOT_FOUND);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, iA, aGate, &aGateNode), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(gb, iB, bBurn, &bBurnNode), OGMR_STATUS_OK);

        OgmrChannelDesc bad0{0u, bBurnNode, OGMR_EXIT_KIND_REST, 1.0, kInf};
        OgmrChannelDesc badOob{99u, bBurnNode, OGMR_EXIT_KIND_REST, 1.0, kInf};
        OgmrChannelDesc badEx{aGateNode, bBurnNode, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &bad0), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badOob), OGMR_STATUS_NOT_FOUND);
        EXPECT_EQ(ogmrGraphBuilderAddChannel(gb, &badEx), OGMR_STATUS_INVALID_ARGUMENT);

        OgmrChannelDesc okCh{aGateNode, bBurnNode, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(gb, &okCh), OGMR_STATUS_OK);
        OgmrGraph gComp = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(gb, &gComp), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(gb);

        struct CompW { OgmrConceptId cA, cB; double burned = 0.0; } cw{cA, cB};
        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 25.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto& s = *static_cast<CompW*>(ud);
            if (info->conceptId == s.cA) (void)ogmrOutChannelContextConsume(octx, 0.0);
            else if (info->conceptId == s.cB) {
                s.burned += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& s = *static_cast<CompW*>(ud);
            if (info->conceptId == s.cA) (void)ogmrOutChannelContextConsume(octx, 0.0);
            else if (info->conceptId == s.cB) {
                s.burned += info->budget;
                (void)ogmrOutChannelContextConsume(octx, info->budget);
            }
        };
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(gComp, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &cw), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_NEAR(cw.burned, 50.0, kTol);

        ogmrExecutionRelease(exec);
        ogmrGraphRelease(gComp);
        ogmrLexiconRelease(lexBridge);
        ogmrGraphRelease(gB);
        ogmrGraphRelease(gA);
        ogmrLexiconRelease(lexB);
        ogmrLexiconRelease(lexA);
    }

    // 7. BUG-4 topoOutBandwidth unit conversion (0.2 * 50 = 10) + weight=0 dummy edge ignored
    {
        OgmrLexiconBuilder lb4 = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb4), OGMR_STATUS_OK);
        OgmrMeasureId mSp = 0, mLf = 0, mRit = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb4, sv("sp"), &mSp), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb4, sv("lf"), &mLf), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb4, sv("rt"), &mRit), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb4, mSp, mRit, 1.0, 0.0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb4, mLf, mRit, 50.0, 0.0), OGMR_STATUS_OK);
        const OgmrConceptId cSum = addConceptDesc(lb4, "sum", {mRit});
        OgmrLexicon lex4 = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb4, &lex4), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb4);

        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex4, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
        OgmrNodeDesc d0{mSp, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{mLf, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d2{0u, cSum, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &d2, &n2), OGMR_STATUS_OK);
        OgmrChannelDesc e0{n0, n2, OGMR_EXIT_KIND_NONE, 0.0, kInf};
        OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, 0.2};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        double seenOutTopoB = -1.0;
        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            (void)ogmrInChannelContextSupply(ictx, 1.0);
            (void)ogmrInChannelContextClose(ictx);
        };
        cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                *static_cast<double*>(ud) = info->topologyBandwidth;
            }
        };
        cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
        };
        cbs.outChannelStream = [](void*, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            if (info->conceptId != OGMR_CONCEPT_ID_NONE) (void)ogmrOutChannelContextConsume(octx, info->budget);
        };
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        ScopedAdapter adp(makeAdapter(ctx, cbs));
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &seenOutTopoB), OGMR_STATUS_OK);
        EXPECT_NEAR(seenOutTopoB, 10.0, kTol);
        ogmrExecutionRelease(exec);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex4);
    }

    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* v1.0.0 NATIVE AUDIT REGRESSION TESTS (F2: Overflow, Near-Unity Budget, Reclaim) */
/* ========================================================================= */

// 1. Party 3 P0-01 + Re-Audit P0-01: Sparse overflow conservation for DBL_MAX + 128 and DBL_MAX + 256
//    across ALL 32 combinations of {FIXED, EXACT_SUBSTEP} x {128, 256} x
//    {discharge(DBL_MAX, DBL_MAX)+open, discharge(DBL_MAX, DBL_MAX)+close,
//     discharge(0, 0)+close, discharge(DBL_MAX, 0)+close} x {wired REST, unwired OUT(NONE)},
//    plus explicit MATCH + REST + unwired MATCH spill with zero-alloc commit() verification.
TEST(RuntimeConformance, V100_SparseOverflowBalanceConservationDblMaxPlus128And256) {
    constexpr double kDblMax = std::numeric_limits<double>::max();
    enum class CloseAction {
        FullConsumeOpen,
        FullConsumeClose,
        ZeroDischargeClose,
        FullDischargeZeroConsumeClose
    };

    const CloseAction actions[] = {
        CloseAction::FullConsumeOpen,
        CloseAction::FullConsumeClose,
        CloseAction::ZeroDischargeClose,
        CloseAction::FullDischargeZeroConsumeClose
    };

    // Part A: All 32 combinations across {FIXED, EXACT_SUBSTEP} x {128, 256} x 4 actions x {wired REST, OUT(NONE)}
    for (OgmrStepMode mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
        for (double residual : {128.0, 256.0}) {
            for (CloseAction action : actions) {
                for (bool wiredRest : {true, false}) {
                    SCOPED_TRACE("mode=" + std::to_string(static_cast<int>(mode)) +
                                 " residual=" + std::to_string(residual) +
                                 " action=" + std::to_string(static_cast<int>(action)) +
                                 " wiredRest=" + std::to_string(wiredRest));

                    AuditAllocator alloc;
                    OgmrAllocator vt = alloc.vtable();
                    OgmrContextDesc cd{&vt, 0u, 0.0};
                    OgmrContext ctx = nullptr;
                    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

                    OgmrLexiconBuilder lb = nullptr;
                    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
                    OgmrMeasureId m = 0;
                    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
                    const OgmrConceptId cHold = addConceptDesc(lb, "hold", {m});
                    const OgmrConceptId cRest = addConceptDesc(lb, "rest", {m});
                    OgmrLexicon lex = nullptr;
                    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
                    ogmrLexiconBuilderRelease(lb);

                    // 2 auto-IN (DBL_MAX + residual) -> nMerge ->(B = DBL_MAX) nHold:
                    // - residual = 256.0 (1015-bit gap, inside the fixed-width ScaledPos window):
                    //   DBL_MAX + 256.0 arrives in 1 token on Tick 1 (dt = 2.0).
                    // - residual = 128.0 (1016-bit gap, beyond the 1015-bit token window):
                    //   DBL_MAX arrives on Tick 1 while 128.0 remains conservatively buffered in
                    //   the pipe's ShewchukPosAcc carry and drains losslessly on Tick 2.
                    OgmrGraphBuilder pb = nullptr;
                    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
                    OgmrNodeId nIn1 = 0, nIn2 = 0, nMerge = 0, nHold = 0, nRest = 0;
                    OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
                    OgmrNodeDesc dHold{0u, cHold, 0.0, 0.0, 0u, nullptr};
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nIn1), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nIn2), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nMerge), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dHold, &nHold), OGMR_STATUS_OK);
                    OgmrChannelDesc eIn1{nIn1, nMerge, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                    OgmrChannelDesc eIn2{nIn2, nMerge, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                    OgmrChannelDesc ePipe{nMerge, nHold, OGMR_EXIT_KIND_NONE, 1.0, kDblMax};
                    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eIn1), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eIn2), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &ePipe), OGMR_STATUS_OK);
                    if (wiredRest) {
                        OgmrNodeDesc dRest{0u, cRest, 0.0, 0.0, 0u, nullptr};
                        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dRest, &nRest), OGMR_STATUS_OK);
                        OgmrChannelDesc e1{nHold, nRest, OGMR_EXIT_KIND_REST, 1.0, kInf};
                        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
                    }
                    OgmrGraph g = nullptr;
                    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
                    ogmrGraphBuilderRelease(pb);

                    struct OverflowWorld {
                        OgmrConceptId cHold, cRest;
                        double residual;
                        CloseAction action;
                        AuditAllocator* allocPtr = nullptr;
                        OgmrExecution execHandle = nullptr;
                        int inStep = 0;
                        int holdSteps = 0;
                        double holdStep1Budget = 0.0;
                        double holdStep2Budget = 0.0;
                        uint32_t diagCount = 0;
                        TestExactDyadic supplied = TestExactDyadic::zero();
                        TestExactDyadic holdConsumed = TestExactDyadic::zero();
                        TestExactDyadic restExact = TestExactDyadic::zero();
                        TestExactDyadic outNoneExact = TestExactDyadic::zero();
                    } w{cHold, cRest, residual, action, &alloc, nullptr};

                    AdapterCallbacks cbs{};
                    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                        auto& ow = *static_cast<OverflowWorld*>(ud);
                        ++ow.inStep;
                        const double sup = (ow.inStep == 1) ? std::numeric_limits<double>::max() : ow.residual;
                        ow.supplied = ow.supplied + TestExactDyadic::fromDouble(sup);
                        EXPECT_EQ(ogmrInChannelContextSupply(ictx, sup), OGMR_STATUS_OK);
                        EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
                    };
                    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
                        auto& ow = *static_cast<OverflowWorld*>(ud);
                        if (info->conceptId == ow.cHold) {
                            const double bw = (ow.action == CloseAction::ZeroDischargeClose)
                                ? 0.0 : (0.5 * std::numeric_limits<double>::max());
                            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, bw), OGMR_STATUS_OK);
                        } else if (info->conceptId == ow.cRest) {
                            // B_eff = 0.5 * DBL_MAX drains DBL_MAX on dt=2.0 and residual on dt=1.0 without spilling!
                            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 0.5 * std::numeric_limits<double>::max()),
                                      OGMR_STATUS_OK);
                        }
                    };
                    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                        auto& ow = *static_cast<OverflowWorld*>(ud);
                        if (info->conceptId == ow.cRest) {
                            ow.restExact = ow.restExact + TestExactDyadic::fromDouble(info->budget);
                            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                            return;
                        }
                        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                            EXPECT_EQ(octx, nullptr);
                            ow.outNoneExact = ow.outNoneExact + TestExactDyadic::fromDouble(info->budget);
                        }
                    };
                    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                        auto& ow = *static_cast<OverflowWorld*>(ud);
                        if (info->conceptId == ow.cHold) {
                            ++ow.holdSteps;
                            if (ow.holdSteps == 1) {
                                ow.holdStep1Budget = info->budget;
                                switch (ow.action) {
                                    case CloseAction::FullConsumeOpen:
                                        ow.holdConsumed = ow.holdConsumed + TestExactDyadic::fromDouble(info->budget);
                                        EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                                        break;
                                    case CloseAction::FullConsumeClose:
                                        ow.holdConsumed = ow.holdConsumed + TestExactDyadic::fromDouble(info->budget);
                                        EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                                        EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                                        break;
                                    case CloseAction::ZeroDischargeClose:
                                        EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                                        EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                                        break;
                                    case CloseAction::FullDischargeZeroConsumeClose:
                                        EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                                        EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                                        break;
                                }
                                if (ow.allocPtr && ow.execHandle) {
                                    ow.allocPtr->watchFuel = &ow.execHandle->activeTickFuel;
                                    ow.allocPtr->dispatchFuel = ow.execHandle->activeTickFuel;
                                }
                            } else {
                                ow.holdStep2Budget = info->budget;
                                if (ow.action == CloseAction::ZeroDischargeClose ||
                                    ow.action == CloseAction::FullDischargeZeroConsumeClose) {
                                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                                    EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                                } else {
                                    ow.holdConsumed = ow.holdConsumed + TestExactDyadic::fromDouble(info->budget);
                                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                                    if (ow.action == CloseAction::FullConsumeClose) {
                                        EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                                    }
                                }
                            }
                            return;
                        }
                        if (info->conceptId == ow.cRest) {
                            ow.restExact = ow.restExact + TestExactDyadic::fromDouble(info->budget);
                            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                            return;
                        }
                        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                            EXPECT_EQ(octx, nullptr);
                            ow.outNoneExact = ow.outNoneExact + TestExactDyadic::fromDouble(info->budget);
                        }
                    };
                    cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
                    cbs.diagnostic = [](void* ud, const OgmrDiagnostic*) {
                        ++static_cast<OverflowWorld*>(ud)->diagCount;
                    };
                    ScopedAdapter adp(makeAdapter(ctx, cbs));

                    OgmrExecutionDesc edesc{{nullptr, 0u}, 0u, mode};
                    OgmrExecution exec = nullptr;
                    ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
                    w.execHandle = exec;

                    // Tick 1 (dt = 2.0): exact Q = DBL_MAX + residual arrives on single cHold channel
                    ASSERT_EQ(ogmrExecutionStep(exec, 2.0, &w), OGMR_STATUS_OK);
                    alloc.watchFuel = nullptr;
                    assertLedgerBalanced(exec);
                    EXPECT_EQ(w.holdStep1Budget,
                              action == CloseAction::ZeroDischargeClose ? 0.0 : kDblMax);
                    EXPECT_EQ(alloc.commitAllocations, 0u);

                    // Subsequent ticks (dt = 1.0): drain any held residual (at B_eff = 0.5*DBL_MAX,
                    // unsealed DBL_MAX + residual arriving with exitRemDt = 0 takes 3 ticks to drain).
                    for (int t = 0; t < 4 && ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE; ++t) {
                        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
                        assertLedgerBalanced(exec);
                    }
                    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);

                    const TestExactDyadic expectedTotal =
                        TestExactDyadic::fromDouble(kDblMax) + TestExactDyadic::fromDouble(residual);
                    const TestExactDyadic downstream = wiredRest ? w.restExact : w.outNoneExact;
                    const TestExactDyadic otherSink  = wiredRest ? w.outNoneExact : w.restExact;
                    EXPECT_EQ(otherSink, TestExactDyadic::zero());

                    const bool insideTokenWindow = (residual >= 256.0);
                    switch (action) {
                        case CloseAction::FullConsumeOpen:
                            EXPECT_EQ(w.holdSteps, 2);
                            EXPECT_EQ(w.holdStep2Budget, residual);
                            EXPECT_EQ(w.holdConsumed, expectedTotal);
                            EXPECT_EQ(downstream, TestExactDyadic::zero());
                            break;
                        case CloseAction::FullConsumeClose:
                            if (insideTokenWindow) {
                                EXPECT_EQ(w.holdSteps, 1);
                                EXPECT_EQ(w.holdConsumed, TestExactDyadic::fromDouble(kDblMax));
                                EXPECT_EQ(downstream, TestExactDyadic::fromDouble(residual));
                            } else {
                                EXPECT_EQ(w.holdSteps, 2);
                                EXPECT_EQ(w.holdStep2Budget, residual);
                                EXPECT_EQ(w.holdConsumed, expectedTotal);
                                EXPECT_EQ(downstream, TestExactDyadic::zero());
                            }
                            break;
                        case CloseAction::ZeroDischargeClose:
                        case CloseAction::FullDischargeZeroConsumeClose:
                            EXPECT_EQ(w.holdSteps, insideTokenWindow ? 1 : 2);
                            EXPECT_EQ(w.holdConsumed, TestExactDyadic::zero());
                            EXPECT_EQ(downstream, expectedTotal);
                            break;
                    }

                    EXPECT_EQ(w.holdConsumed + downstream, w.supplied);
                    EXPECT_EQ(w.supplied, expectedTotal);
                    EXPECT_EQ(w.diagCount, 0u);
                    EXPECT_EQ(exec->physicalHeld(0), 0.0);

                    ogmrExecutionRelease(exec);
                    adp = ScopedAdapter{};
                    ogmrGraphRelease(g);
                    ogmrLexiconRelease(lex);
                    ogmrContextRelease(ctx);
                    EXPECT_EQ(alloc.live, 0u);
                    EXPECT_EQ(alloc.liveBytes, 0u);
                    EXPECT_EQ(alloc.violations, 0u);
                }
            }
        }
    }

    // Part B: Explicit MATCH + explicit REST + unwired MATCH spill on DBL_MAX + {128, 256}
    //         closed with B_eff=0 and B_eff=0.5*DBL_MAX, verifying exact conservation and zero commit allocations.
    for (OgmrStepMode mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
        for (double residual : {128.0, 256.0}) {
            for (bool dischargeZero : {true, false}) {
                for (bool fullGainMatch : {true, false}) {
                    SCOPED_TRACE("matchPart mode=" + std::to_string(static_cast<int>(mode)) +
                                 " residual=" + std::to_string(residual) +
                                 " dischargeZero=" + std::to_string(dischargeZero) +
                                 " fullGainMatch=" + std::to_string(fullGainMatch));

                    AuditAllocator alloc;
                    OgmrAllocator vt = alloc.vtable();
                    OgmrContextDesc cd{&vt, 0u, 0.0};
                    OgmrContext ctx = nullptr;
                    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

                    OgmrLexiconBuilder lb = nullptr;
                    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
                    OgmrMeasureId m = 0;
                    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
                    const OgmrConceptId cHold  = addConceptDesc(lb, "hold",  {m});
                    const OgmrConceptId cMatch = addConceptDesc(lb, "match", {m});
                    const OgmrConceptId cRest  = addConceptDesc(lb, "rest",  {m});
                    OgmrLexicon lex = nullptr;
                    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
                    ogmrLexiconBuilderRelease(lb);

                    OgmrGraphBuilder pb = nullptr;
                    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
                    OgmrNodeId nIn1 = 0, nIn2 = 0, nMerge = 0, nHold = 0, nMatch = 0, nRest = 0;
                    OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
                    OgmrNodeDesc dHold{0u, cHold, 0.0, 0.0, 0u, nullptr};
                    OgmrNodeDesc dMatch{0u, cMatch, 0.0, 0.0, 0u, nullptr};
                    OgmrNodeDesc dRest{0u, cRest, 0.0, 0.0, 0u, nullptr};
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nIn1), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nIn2), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nMerge), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dHold, &nHold), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dMatch, &nMatch), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dRest, &nRest), OGMR_STATUS_OK);
                    OgmrChannelDesc eIn1{nIn1, nMerge, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                    OgmrChannelDesc eIn2{nIn2, nMerge, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                    OgmrChannelDesc ePipe{nMerge, nHold, OGMR_EXIT_KIND_NONE, 1.0, kDblMax};
                    OgmrChannelDesc e1{nHold, nMatch, OGMR_EXIT_KIND_MATCH, fullGainMatch ? 1.0 : 0.5, kInf};
                    OgmrChannelDesc e2{nHold, nRest, OGMR_EXIT_KIND_REST, 1.0, kInf};
                    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eIn1), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eIn2), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &ePipe), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
                    OgmrGraph g = nullptr;
                    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
                    ogmrGraphBuilderRelease(pb);

                    struct MatchOverflowWorld {
                        OgmrConceptId cHold, cMatch, cRest;
                        double residual;
                        bool dischargeZero;
                        bool fullGainMatch;
                        double gain;
                        AuditAllocator* allocPtr = nullptr;
                        OgmrExecution execHandle = nullptr;
                        int inStep = 0;
                        uint32_t diagCount = 0;
                        TestExactDyadic matchExact = TestExactDyadic::zero();
                        TestExactDyadic matchSpillExact = TestExactDyadic::zero();
                        TestExactDyadic restExact = TestExactDyadic::zero();
                    } w{cHold, cMatch, cRest, residual, dischargeZero, fullGainMatch,
                        fullGainMatch ? 1.0 : 0.5, &alloc, nullptr};

                    AdapterCallbacks cbs{};
                    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                        auto& mw = *static_cast<MatchOverflowWorld*>(ud);
                        ++mw.inStep;
                        const double sup = (mw.inStep == 1) ? std::numeric_limits<double>::max() : mw.residual;
                        EXPECT_EQ(ogmrInChannelContextSupply(ictx, sup), OGMR_STATUS_OK);
                        EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
                    };
                    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
                        auto& mw = *static_cast<MatchOverflowWorld*>(ud);
                        if (info->conceptId == mw.cHold) {
                            const double bw = mw.dischargeZero ? 0.0 : (0.5 * std::numeric_limits<double>::max());
                            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, bw), OGMR_STATUS_OK);
                        } else if (info->conceptId == mw.cMatch && mw.fullGainMatch) {
                            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 0.5 * std::numeric_limits<double>::max()),
                                      OGMR_STATUS_OK);
                        }
                    };
                    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                        auto& mw = *static_cast<MatchOverflowWorld*>(ud);
                        if (info->conceptId == mw.cMatch) {
                            mw.matchExact = mw.matchExact + TestExactDyadic::fromDouble(info->budget);
                            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                        } else if (info->conceptId == mw.cRest) {
                            mw.restExact = mw.restExact + TestExactDyadic::fromDouble(info->budget);
                            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                        } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                            EXPECT_EQ(octx, nullptr);
                            mw.matchSpillExact = mw.matchSpillExact + TestExactDyadic::fromDouble(info->budget);
                        }
                    };
                    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                        auto& mw = *static_cast<MatchOverflowWorld*>(ud);
                        if (info->conceptId == mw.cHold) {
                            const std::string hit = "hit";
                            EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, bvStr(hit), mw.gain), OGMR_STATUS_OK);
                            EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                            EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                            if (mw.allocPtr && mw.execHandle) {
                                mw.allocPtr->watchFuel = &mw.execHandle->activeTickFuel;
                                mw.allocPtr->dispatchFuel = mw.execHandle->activeTickFuel;
                            }
                            return;
                        }
                        if (info->conceptId == mw.cMatch) {
                            mw.matchExact = mw.matchExact + TestExactDyadic::fromDouble(info->budget);
                            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                        } else if (info->conceptId == mw.cRest) {
                            mw.restExact = mw.restExact + TestExactDyadic::fromDouble(info->budget);
                            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                        } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                            EXPECT_EQ(octx, nullptr);
                            mw.matchSpillExact = mw.matchSpillExact + TestExactDyadic::fromDouble(info->budget);
                        }
                    };
                    cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
                    cbs.diagnostic = [](void* ud, const OgmrDiagnostic*) {
                        ++static_cast<MatchOverflowWorld*>(ud)->diagCount;
                    };
                    ScopedAdapter adp(makeAdapter(ctx, cbs));

                    OgmrExecutionDesc edesc{{nullptr, 0u}, 0u, mode};
                    OgmrExecution exec = nullptr;
                    ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
                    w.execHandle = exec;

                    ASSERT_EQ(ogmrExecutionStep(exec, 2.0, &w), OGMR_STATUS_OK);
                    alloc.watchFuel = nullptr;
                    assertLedgerBalanced(exec);
                    EXPECT_EQ(alloc.commitAllocations, 0u);
                    for (int t = 0; t < 4 && ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE; ++t) {
                        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
                        assertLedgerBalanced(exec);
                    }
                    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);

                    const TestExactDyadic expectedTotal =
                        TestExactDyadic::fromDouble(kDblMax) + TestExactDyadic::fromDouble(residual);
                    if (fullGainMatch) {
                        EXPECT_EQ(w.matchExact, expectedTotal);
                        EXPECT_EQ(w.matchSpillExact, TestExactDyadic::zero());
                        EXPECT_EQ(w.restExact, TestExactDyadic::zero());
                    } else if (residual == 128.0) {
                        const TestExactDyadic halfDblMax = TestExactDyadic::fromDouble(0.5 * kDblMax);
                        const TestExactDyadic qtrDblMax  = TestExactDyadic::fromDouble(0.25 * kDblMax);
                        const TestExactDyadic halfRes    = TestExactDyadic::fromDouble(0.5 * residual);
                        const TestExactDyadic qtrRes     = TestExactDyadic::fromDouble(0.25 * residual);
                        EXPECT_EQ(w.matchExact, qtrDblMax + qtrRes);
                        EXPECT_EQ(w.matchSpillExact, qtrDblMax + qtrRes);
                        EXPECT_EQ(w.restExact, halfDblMax + halfRes);
                        EXPECT_EQ(w.matchExact + w.matchSpillExact + w.restExact, expectedTotal);
                    } else {
                        const TestExactDyadic halfDblMax = TestExactDyadic::fromDouble(0.5 * kDblMax);
                        const TestExactDyadic qtrDblMax  = TestExactDyadic::fromDouble(0.25 * kDblMax);
                        EXPECT_EQ(w.matchExact, qtrDblMax);
                        EXPECT_EQ(w.matchSpillExact, qtrDblMax);
                        EXPECT_EQ(w.restExact, halfDblMax);
                        EXPECT_EQ(ogmr::detail::ScaledPos::cmpRel(
                                      exec->ledger[0].absorbed + exec->ledger[0].unhandled,
                                      exec->ledger[0].inflow, 1e-300),
                                  0);
                    }
                    EXPECT_EQ(w.diagCount, 0u);
                    EXPECT_EQ(exec->physicalHeld(0), 0.0);

                    ogmrExecutionRelease(exec);
                    adp = ScopedAdapter{};
                    ogmrGraphRelease(g);
                    ogmrLexiconRelease(lex);
                    ogmrContextRelease(ctx);
                    EXPECT_EQ(alloc.live, 0u);
                    EXPECT_EQ(alloc.liveBytes, 0u);
                    EXPECT_EQ(alloc.violations, 0u);
                }
            }
        }
    }

    // Part C: Direct OutCh::q (ScaledBal) holding DBL_MAX + 128.0 on a SINGLE channel across
    //         2 ticks at B_eff = 0.0, then closing to unseal exact DBL_MAX + 128.0 with 0 commit allocs.
    for (OgmrStepMode mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
        for (bool wiredRest : {true, false}) {
            SCOPED_TRACE("directScaledBal mode=" + std::to_string(static_cast<int>(mode)) +
                         " wiredRest=" + std::to_string(wiredRest));

            AuditAllocator alloc;
            OgmrAllocator vt = alloc.vtable();
            OgmrContextDesc cd{&vt, 0u, 0.0};
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
            const OgmrConceptId cHold = addConceptDesc(lb, "hold", {m});
            const OgmrConceptId cRest = addConceptDesc(lb, "rest", {m});
            OgmrLexicon lex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrGraphBuilder pb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, nHold = 0, nRest = 0;
            OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dHold{0u, cHold, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dHold, &nHold), OGMR_STATUS_OK);
            OgmrChannelDesc eIn{nIn, nHold, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eIn), OGMR_STATUS_OK);
            if (wiredRest) {
                OgmrNodeDesc dRest{0u, cRest, 0.0, 0.0, 0u, nullptr};
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dRest, &nRest), OGMR_STATUS_OK);
                OgmrChannelDesc eRest{nHold, nRest, OGMR_EXIT_KIND_REST, 1.0, kInf};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eRest), OGMR_STATUS_OK);
            }
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(pb);

            struct DirectBalWorld {
                OgmrConceptId cHold, cRest;
                AuditAllocator* allocPtr = nullptr;
                OgmrExecution execHandle = nullptr;
                int inTick = 0;
                int holdOpens = 0;
                int holdSteps = 0;
                uint32_t diagCount = 0u;
                TestExactDyadic restExact = TestExactDyadic::zero();
                TestExactDyadic outNoneExact = TestExactDyadic::zero();
            } w{cHold, cRest, &alloc, nullptr};

            AdapterCallbacks cbs{};
            cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                auto& dw = *static_cast<DirectBalWorld*>(ud);
                ++dw.inTick;
                if (dw.inTick == 1) {
                    EXPECT_EQ(ogmrInChannelContextSupply(ictx, std::numeric_limits<double>::max()), OGMR_STATUS_OK);
                } else {
                    EXPECT_EQ(ogmrInChannelContextSupply(ictx, 128.0), OGMR_STATUS_OK);
                    EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
                }
            };
            cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
                auto& dw = *static_cast<DirectBalWorld*>(ud);
                if (info->conceptId == dw.cHold) {
                    ++dw.holdOpens;
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 0.0), OGMR_STATUS_OK);
                } else if (info->conceptId == dw.cRest) {
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 0.5 * std::numeric_limits<double>::max()),
                              OGMR_STATUS_OK);
                }
            };
            cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                auto& dw = *static_cast<DirectBalWorld*>(ud);
                if (info->conceptId == dw.cRest) {
                    dw.restExact = dw.restExact + TestExactDyadic::fromDouble(info->budget);
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    EXPECT_EQ(octx, nullptr);
                    dw.outNoneExact = dw.outNoneExact + TestExactDyadic::fromDouble(info->budget);
                }
            };
            cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                auto& dw = *static_cast<DirectBalWorld*>(ud);
                if (info->conceptId == dw.cHold) {
                    ++dw.holdSteps;
                    EXPECT_DOUBLE_EQ(info->budget, 0.0);
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                    if (dw.holdSteps == 2) {
                        EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                        if (dw.allocPtr && dw.execHandle) {
                            dw.allocPtr->watchFuel = &dw.execHandle->activeTickFuel;
                            dw.allocPtr->dispatchFuel = dw.execHandle->activeTickFuel;
                        }
                    }
                } else if (info->conceptId == dw.cRest) {
                    dw.restExact = dw.restExact + TestExactDyadic::fromDouble(info->budget);
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    EXPECT_EQ(octx, nullptr);
                    dw.outNoneExact = dw.outNoneExact + TestExactDyadic::fromDouble(info->budget);
                }
            };
            cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            cbs.diagnostic = [](void* ud, const OgmrDiagnostic*) {
                ++static_cast<DirectBalWorld*>(ud)->diagCount;
            };
            ScopedAdapter adp(makeAdapter(ctx, cbs));

            OgmrExecutionDesc edesc{{nullptr, 0u}, 0u, mode};
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
            w.execHandle = exec;

            // Tick 1: DBL_MAX buffered sealed in cHold.
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);

            // Tick 2: +128.0 added directly to the SAME cHold channel's ScaledBal, then closed with 0 commit allocs.
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            alloc.watchFuel = nullptr;
            assertLedgerBalanced(exec);
            EXPECT_EQ(alloc.commitAllocations, 0u);
            EXPECT_EQ(w.holdOpens, 1);

            for (int t = 0; t < 4 && ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE; ++t) {
                ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
                assertLedgerBalanced(exec);
            }
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);

            const TestExactDyadic expected =
                TestExactDyadic::fromDouble(kDblMax) + TestExactDyadic::fromDouble(128.0);
            const TestExactDyadic downstream = wiredRest ? w.restExact : w.outNoneExact;
            const TestExactDyadic otherSink  = wiredRest ? w.outNoneExact : w.restExact;
            EXPECT_EQ(otherSink, TestExactDyadic::zero());
            EXPECT_EQ(downstream, expected);
            EXPECT_EQ(w.diagCount, 0u);
            EXPECT_EQ(exec->physicalHeld(0), 0.0);

            ogmrExecutionRelease(exec);
            adp = ScopedAdapter{};
            ogmrGraphRelease(g);
            ogmrLexiconRelease(lex);
            ogmrContextRelease(ctx);
            EXPECT_EQ(alloc.live, 0u);
            EXPECT_EQ(alloc.liveBytes, 0u);
            EXPECT_EQ(alloc.violations, 0u);
        }
    }
}

// 2. Two FLOW edges 0.5 and 0.5 - 2^-54 yield exact post-FLOW budget = (1 - W_flow) * dq = 1.0
//    (for dq = 2^54) without CONSUMED_CLAMPED, while 1 ULP above clamps back to 1.0.
TEST(RuntimeConformance, V100_NearUnityFlowBudgetExactOneWithoutClamping) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    const OgmrConceptId cSrc  = addConceptDesc(lb, "src",  {m});
    const OgmrConceptId cFlow = addConceptDesc(lb, "flow", {m});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    const double w1 = 0.5;
    const double w2 = std::nextafter(0.5, 0.0); // Exact 0.5 - 2^-54
    ASSERT_EQ(w1 - w2, std::ldexp(1.0, -54));

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nSrc = 0, nF1 = 0, nF2 = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dSrc{0u, cSrc, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dFl{0u, cFlow, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dSrc, &nSrc), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dFl, &nF1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dFl, &nF2), OGMR_STATUS_OK);
    OgmrChannelDesc e0{nIn, nSrc, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e1{nSrc, nF1, OGMR_EXIT_KIND_FLOW, w1, kInf};
    OgmrChannelDesc e2{nSrc, nF2, OGMR_EXIT_KIND_FLOW, w2, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    const double kSupply = std::ldexp(1.0, 54); // (1 - (1 - 2^-54)) * 2^54 = exact 1.0

    struct NearUnityWorld {
        OgmrConceptId cSrc, cFlow;
        double supply;
        double requestedConsume;
        double seenBudget = -1.0;
        double flowTotal = 0.0;
        std::vector<OgmrDiagnostic> diags;
    };

    AdapterCallbacks cbs{};
    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        auto& w = *static_cast<NearUnityWorld*>(ud);
        EXPECT_EQ(ogmrInChannelContextSupply(ictx, w.supply), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
    };
    cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
    cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {};
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& w = *static_cast<NearUnityWorld*>(ud);
        if (info->conceptId == w.cSrc) {
            w.seenBudget = info->budget;
            EXPECT_DOUBLE_EQ(info->budget, 1.0);
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, w.requestedConsume), OGMR_STATUS_OK);
            return;
        }
        if (info->conceptId == w.cFlow) {
            w.flowTotal += info->budget;
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
        }
    };
    cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
    cbs.diagnostic = [](void* ud, const OgmrDiagnostic* d) {
        static_cast<NearUnityWorld*>(ud)->diags.push_back(*d);
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    // Exact budget = (1 - W_flow) * dq = 1.0 -> accepted with ZERO clamping diagnostics!
    {
        NearUnityWorld w{cSrc, cFlow, kSupply, 1.0};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_DOUBLE_EQ(w.seenBudget, 1.0);
        EXPECT_TRUE(w.diags.empty());
        EXPECT_EQ(w.flowTotal, kSupply - 1.0);
        EXPECT_EQ(exec->ledger[0].unhandled.toDoubleNearest(), 0.0);
        ogmrExecutionRelease(exec);
    }

    // 1 ULP above exact budget (nextafter(1.0, 2.0)) -> triggers CONSUMED_CLAMPED back to 1.0!
    {
        NearUnityWorld w{cSrc, cFlow, kSupply, std::nextafter(1.0, 2.0)};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        ASSERT_EQ(w.diags.size(), 1u);
        EXPECT_EQ(w.diags[0].code, OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED);
        EXPECT_EQ(w.diags[0].clamped, 1.0);
        ogmrExecutionRelease(exec);
    }

    adp = ScopedAdapter{};
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

// 3. Party 3 P1-05: 1,500 open/close ticks with 32 KiB output loci stay flat in liveBytes (< 256 KiB peak,
//    zero growth between tick 20 and tick 1,500, and 0 liveBytes on release).
TEST(RuntimeConformance, V100_LongLivedExecutionReclaimsClosedChannelStorage) {
    AuditAllocator alloc;
    OgmrAllocator vt = alloc.vtable();
    OgmrContextDesc cd{&vt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &m), OGMR_STATUS_OK);
    const OgmrConceptId cPulse = addConceptDesc(lb, "pulse", {m});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, cPulse, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc e0{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    struct ReclaimWorld {
        OgmrConceptId cPulse;
        std::vector<uint8_t> bigLocus;
        bool closeInput = false;
        uint32_t outOpens = 0;
        uint32_t unhOpens = 0;
        uint32_t unhPulseSteps = 0;
        uint32_t outCloses = 0;
        uint32_t unhCloses = 0;
    } w{cPulse, std::vector<uint8_t>(32u * 1024u, 0x5Au)};

    AdapterCallbacks cbs{};
    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
        auto& rw = *static_cast<ReclaimWorld*>(ud);
        EXPECT_EQ(ogmrInChannelContextSupply(ictx, 1.0), OGMR_STATUS_OK);
        if (rw.closeInput) EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
    };
    cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
        auto& rw = *static_cast<ReclaimWorld*>(ud);
        if (info->conceptId == rw.cPulse) {
            ++rw.outOpens;
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 0.5), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, OgmrBytesView{rw.bigLocus.data(), rw.bigLocus.size()}),
                      OGMR_STATUS_OK);
        } else {
            ++rw.unhOpens;
        }
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& rw = *static_cast<ReclaimWorld*>(ud);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
            EXPECT_EQ(octx, nullptr);
            EXPECT_EQ(info->inLocus.size, rw.bigLocus.size());
            ++rw.unhPulseSteps;
        }
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& rw = *static_cast<ReclaimWorld*>(ud);
        if (info->conceptId == rw.cPulse) {
            EXPECT_EQ(info->outLocus.size, rw.bigLocus.size());
            EXPECT_NEAR(info->budget, 0.5, kTol);
            // Consume 0.5 and close to unseal 0.5 into a one-shot OUT(NONE) stepPulse with the 32 KiB locus!
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.5), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
        }
    };
    cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
        auto& rw = *static_cast<ReclaimWorld*>(ud);
        if (info->conceptId == rw.cPulse) ++rw.outCloses;
        else ++rw.unhCloses;
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);

    size_t liveAtTick20 = 0u;
    size_t liveAtTick1500 = 0u;
    constexpr int kTotalTicks = 1500;
    for (int t = 1; t <= kTotalTicks; ++t) {
        w.closeInput = (t == kTotalTicks);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        if (t == 20) liveAtTick20 = alloc.liveBytes;
        if (t == kTotalTicks) liveAtTick1500 = alloc.liveBytes;
    }

    assertLedgerBalanced(exec);
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_EQ(w.outOpens, static_cast<uint32_t>(kTotalTicks));
    EXPECT_EQ(w.outCloses, static_cast<uint32_t>(kTotalTicks));
    EXPECT_EQ(w.unhOpens, 0u);
    EXPECT_EQ(w.unhCloses, 0u);
    EXPECT_EQ(w.unhPulseSteps, static_cast<uint32_t>(kTotalTicks));
    EXPECT_LT(alloc.peakBytes, 256u * 1024u) << "peakBytes=" << alloc.peakBytes;
    EXPECT_LE(liveAtTick1500, liveAtTick20) << "tick20=" << liveAtTick20 << " tick1500=" << liveAtTick1500;
    RecordProperty("part1_liveAtTick20", static_cast<int>(liveAtTick20));
    RecordProperty("part1_liveAtTick1500", static_cast<int>(liveAtTick1500));
    RecordProperty("part1_peakBytes", static_cast<int>(alloc.peakBytes));

    ogmrExecutionRelease(exec);
    adp = ScopedAdapter{};
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_EQ(alloc.liveBytes, 0u);
    EXPECT_EQ(alloc.live, 0u);
    EXPECT_EQ(alloc.violations, 0u);

    // Part 2 (Re-Audit P1-02): 2,000-tick AddMatch churn loop (both zero-gain & positive-gain matches
    // across wired + unwired MATCH exits and discrete downstream channels) must compact obsolete
    // StreamKey & UnhandledKey intern tables in place with strictly flat memory (no linear growth).
    {
        AuditAllocator mAlloc;
        OgmrAllocator mVt = mAlloc.vtable();
        OgmrContextDesc mCd{&mVt, 0u, 0.0};
        OgmrContext mCtx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&mCd, &mCtx), OGMR_STATUS_OK);

        OgmrLexiconBuilder mLb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(mCtx, &mLb), OGMR_STATUS_OK);
        OgmrMeasureId mMana = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(mLb, sv("mana"), &mMana), OGMR_STATUS_OK);
        const OgmrConceptId cSrc   = addConceptDesc(mLb, "src",   {mMana});
        const OgmrConceptId cMatch = addConceptDesc(mLb, "match", {mMana});
        const OgmrConceptId cRest  = addConceptDesc(mLb, "rest",  {mMana});
        OgmrLexicon mLex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(mLb, &mLex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(mLb);

        OgmrGraphBuilder mPb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(mLex, &mPb), OGMR_STATUS_OK);
        OgmrNodeId nIn2 = 0, nSrc2 = 0, nMatch2 = 0, nRest2 = 0;
        OgmrNodeDesc dIn2{mMana, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dSrc2{0u, cSrc, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dMatch2{0u, cMatch, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dRest2{0u, cRest, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(mPb, &dIn2, &nIn2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(mPb, &dSrc2, &nSrc2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(mPb, &dMatch2, &nMatch2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(mPb, &dRest2, &nRest2), OGMR_STATUS_OK);
        OgmrChannelDesc me0{nIn2, nSrc2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        // Partial MATCH weight 0.5 routes half to wired cMatch and half to unwired OUT(NONE)!
        OgmrChannelDesc me1{nSrc2, nMatch2, OGMR_EXIT_KIND_MATCH, 0.5, kInf};
        OgmrChannelDesc me2{nSrc2, nRest2, OGMR_EXIT_KIND_REST, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(mPb, &me0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(mPb, &me1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(mPb, &me2), OGMR_STATUS_OK);
        OgmrGraph mGraph = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(mPb, &mGraph), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(mPb);

        struct MatchChurnWorld {
            OgmrConceptId cSrc, cMatch, cRest;
            bool closeInput = false;
            double matchAbsorbed = 0.0;
            double restAbsorbed = 0.0;
            double unhTotal = 0.0;
            uint32_t diagCount = 0;
        } mw{cSrc, cMatch, cRest};

        AdapterCallbacks mCbs{};
        mCbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto& cw = *static_cast<MatchChurnWorld*>(ud);
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, 2.0), OGMR_STATUS_OK);
            if (cw.closeInput) EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        };
        mCbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
            auto& cw = *static_cast<MatchChurnWorld*>(ud);
            if (info->conceptId == cw.cSrc) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 1.0), OGMR_STATUS_OK);
            }
        };
        mCbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto& cw = *static_cast<MatchChurnWorld*>(ud);
            if (info->conceptId == cw.cMatch) {
                const std::string subHit = "sub_zero";
                EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, bvStr(subHit), 0.0), OGMR_STATUS_OK);
                cw.matchAbsorbed += info->budget;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            } else if (info->conceptId == cw.cRest) {
                cw.restAbsorbed += info->budget;
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                cw.unhTotal += info->budget;
            }
        };
        mCbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& cw = *static_cast<MatchChurnWorld*>(ud);
            if (info->conceptId == cw.cSrc) {
                const std::string hitZero = "zero_hit";
                const std::string hitPos  = "pos_hit";
                EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, bvStr(hitZero), 0.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, bvStr(hitPos),  0.5), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
                return;
            }
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                cw.unhTotal += info->budget;
            }
        };
        mCbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        mCbs.diagnostic = [](void* ud, const OgmrDiagnostic*) {
            ++static_cast<MatchChurnWorld*>(ud)->diagCount;
        };
        ScopedAdapter mAdp(makeAdapter(mCtx, mCbs));

        OgmrExecution mExec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(mGraph, mAdp, nullptr, &mExec), OGMR_STATUS_OK);

        size_t liveAtTick40 = 0u;
        size_t liveAtTick2000 = 0u;
        constexpr int kChurnTicks = 2000;
        for (int t = 1; t <= kChurnTicks; ++t) {
            mw.closeInput = (t == kChurnTicks);
            ASSERT_EQ(ogmrExecutionStep(mExec, 1.0, &mw), OGMR_STATUS_OK);
            if (t == 40) liveAtTick40 = mAlloc.liveBytes;
            if (t == kChurnTicks) liveAtTick2000 = mAlloc.liveBytes;
        }

        assertLedgerBalanced(mExec);
        EXPECT_EQ(ogmrExecutionGetState(mExec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(mw.diagCount, 0u);
        EXPECT_NEAR(mw.matchAbsorbed, 1000.0, kTol);
        EXPECT_NEAR(mw.unhTotal,      1000.0, kTol);
        EXPECT_NEAR(mw.restAbsorbed,  2000.0, kTol);
        EXPECT_LE(mExec->streamKeys.size(), 65u);
        EXPECT_LE(mExec->unhandledKeys.size(), 65u);
        EXPECT_LE(liveAtTick2000, liveAtTick40 + 4096u)
            << "liveAtTick40=" << liveAtTick40 << " liveAtTick2000=" << liveAtTick2000
            << " peakBytes=" << mAlloc.peakBytes;
        RecordProperty("part2_liveAtTick40", static_cast<int>(liveAtTick40));
        RecordProperty("part2_liveAtTick2000", static_cast<int>(liveAtTick2000));
        RecordProperty("part2_peakBytes", static_cast<int>(mAlloc.peakBytes));
        RecordProperty("part2_finalStreamKeys", static_cast<int>(mExec->streamKeys.size()));
        RecordProperty("part2_finalUnhandledKeys", static_cast<int>(mExec->unhandledKeys.size()));

        ogmrExecutionRelease(mExec);
        mAdp = ScopedAdapter{};
        ogmrGraphRelease(mGraph);
        ogmrLexiconRelease(mLex);
        ogmrContextRelease(mCtx);
        EXPECT_EQ(mAlloc.liveBytes, 0u);
        EXPECT_EQ(mAlloc.live, 0u);
        EXPECT_EQ(mAlloc.violations, 0u);
    }
}

/* ========================================================================= */
/* LIVE 31/31 RUNTIME CONFORMANCE VECTOR REPLAY (spec/vectors/runtime.json)  */
/* ========================================================================= */

struct VecJsonVal {
    enum class Kind { Null, Bool, Number, String, Array, Object } kind = Kind::Null;
    bool bVal = false;
    double nVal = 0.0;
    std::string sVal;
    std::vector<VecJsonVal> arr;
    std::vector<std::pair<std::string, VecJsonVal>> obj;
    size_t rawBegin = 0u;
    size_t rawEnd = 0u;

    const VecJsonVal* field(std::string_view k) const {
        if (kind != Kind::Object) return nullptr;
        for (const auto& [fk, fv] : obj) {
            if (fk == k) return &fv;
        }
        return nullptr;
    }

    std::string_view rawSlice(std::string_view src) const {
        return src.substr(rawBegin, rawEnd - rawBegin);
    }
};

struct VecJsonParser {
    std::string_view src;
    size_t pos = 0u;

    void skipWs() {
        while (pos < src.size() &&
               (src[pos] == ' ' || src[pos] == '\t' || src[pos] == '\n' || src[pos] == '\r')) {
            ++pos;
        }
    }

    bool parseString(std::string& out) {
        if (pos >= src.size() || src[pos] != '"') return false;
        ++pos;
        out.clear();
        while (pos < src.size()) {
            const char c = src[pos++];
            if (c == '"') return true;
            if (c == '\\') {
                if (pos >= src.size()) return false;
                const char e = src[pos++];
                switch (e) {
                    case '"': case '\\': case '/': out.push_back(e); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    case 'u': {
                        if (pos + 4u > src.size()) return false;
                        unsigned cp = 0u;
                        for (int i = 0; i < 4; ++i) {
                            const char h = src[pos++];
                            cp <<= 4;
                            if (h >= '0' && h <= '9') cp |= static_cast<unsigned>(h - '0');
                            else if (h >= 'a' && h <= 'f') cp |= static_cast<unsigned>(h - 'a' + 10);
                            else if (h >= 'A' && h <= 'F') cp |= static_cast<unsigned>(h - 'A' + 10);
                            else return false;
                        }
                        if (cp < 0x80u) out.push_back(static_cast<char>(cp));
                        else if (cp < 0x800u) {
                            out.push_back(static_cast<char>(0xC0u | (cp >> 6)));
                            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
                        } else {
                            out.push_back(static_cast<char>(0xE0u | (cp >> 12)));
                            out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
                            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
                        }
                        break;
                    }
                    default: return false;
                }
            } else {
                out.push_back(c);
            }
        }
        return false;
    }

    bool parseValue(VecJsonVal& out) {
        skipWs();
        if (pos >= src.size()) return false;
        out = VecJsonVal{};
        out.rawBegin = pos;
        const char c = src[pos];
        if (c == 'n' && src.substr(pos, 4u) == "null") {
            out.kind = VecJsonVal::Kind::Null;
            pos += 4u;
            out.rawEnd = pos;
            return true;
        }
        if (c == 't' && src.substr(pos, 4u) == "true") {
            out.kind = VecJsonVal::Kind::Bool;
            out.bVal = true;
            pos += 4u;
            out.rawEnd = pos;
            return true;
        }
        if (c == 'f' && src.substr(pos, 5u) == "false") {
            out.kind = VecJsonVal::Kind::Bool;
            out.bVal = false;
            pos += 5u;
            out.rawEnd = pos;
            return true;
        }
        if (c == '"') {
            out.kind = VecJsonVal::Kind::String;
            if (!parseString(out.sVal)) return false;
            out.rawEnd = pos;
            return true;
        }
        if (c == '[') {
            out.kind = VecJsonVal::Kind::Array;
            ++pos;
            skipWs();
            if (pos < src.size() && src[pos] == ']') {
                ++pos;
                out.rawEnd = pos;
                return true;
            }
            for (;;) {
                VecJsonVal elem;
                if (!parseValue(elem)) return false;
                out.arr.push_back(std::move(elem));
                skipWs();
                if (pos >= src.size()) return false;
                if (src[pos] == ']') {
                    ++pos;
                    out.rawEnd = pos;
                    return true;
                }
                if (src[pos] != ',') return false;
                ++pos;
            }
        }
        if (c == '{') {
            out.kind = VecJsonVal::Kind::Object;
            ++pos;
            skipWs();
            if (pos < src.size() && src[pos] == '}') {
                ++pos;
                out.rawEnd = pos;
                return true;
            }
            for (;;) {
                skipWs();
                std::string k;
                if (!parseString(k)) return false;
                skipWs();
                if (pos >= src.size() || src[pos] != ':') return false;
                ++pos;
                VecJsonVal v;
                if (!parseValue(v)) return false;
                out.obj.emplace_back(std::move(k), std::move(v));
                skipWs();
                if (pos >= src.size()) return false;
                if (src[pos] == '}') {
                    ++pos;
                    out.rawEnd = pos;
                    return true;
                }
                if (src[pos] != ',') return false;
                ++pos;
            }
        }
        if (c == '-' || (c >= '0' && c <= '9')) {
            out.kind = VecJsonVal::Kind::Number;
            const size_t start = pos;
            if (src[pos] == '-') ++pos;
            while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
            if (pos < src.size() && src[pos] == '.') {
                ++pos;
                while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
            }
            if (pos < src.size() && (src[pos] == 'e' || src[pos] == 'E')) {
                ++pos;
                if (pos < src.size() && (src[pos] == '+' || src[pos] == '-')) ++pos;
                while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
            }
            std::string numStr(src.substr(start, pos - start));
            char* endp = nullptr;
            out.nVal = std::strtod(numStr.c_str(), &endp);
            if (endp != numStr.c_str() + numStr.size()) return false;
            out.rawEnd = pos;
            return true;
        }
        return false;
    }
};

OgmrStringView svView(std::string_view s) noexcept {
    return OgmrStringView{s.empty() ? "" : s.data(), s.size()};
}

OgmrStatus parseStatusEnum(std::string_view s) {
    if (s == "OK") return OGMR_STATUS_OK;
    if (s == "INVALID_ARGUMENT") return OGMR_STATUS_INVALID_ARGUMENT;
    if (s == "INVALID_STATE") return OGMR_STATUS_INVALID_STATE;
    if (s == "VALIDATION_FAILED") return OGMR_STATUS_VALIDATION_FAILED;
    if (s == "ALREADY_EXISTS") return OGMR_STATUS_ALREADY_EXISTS;
    if (s == "REENTRANT_CALL") return OGMR_STATUS_REENTRANT_CALL;
    if (s == "NOT_FOUND") return OGMR_STATUS_NOT_FOUND;
    if (s == "OUT_OF_MEMORY") return OGMR_STATUS_OUT_OF_MEMORY;
    ADD_FAILURE() << "Unknown OgmrStatus enum string: " << s;
    return OGMR_STATUS_INVALID_ARGUMENT;
}

OgmrExecutionState parseExecStateEnum(std::string_view s) {
    if (s == "ACTIVE") return OGMR_EXECUTION_STATE_ACTIVE;
    if (s == "FINISHED") return OGMR_EXECUTION_STATE_FINISHED;
    if (s == "CANCELLED") return OGMR_EXECUTION_STATE_CANCELLED;
    ADD_FAILURE() << "Unknown OgmrExecutionState enum string: " << s;
    return OGMR_EXECUTION_STATE_FINISHED;
}

OgmrCloseReason parseCloseReasonEnum(std::string_view s) {
    if (s == "DEPLETED") return OGMR_CLOSE_REASON_DEPLETED;
    if (s == "BY_WORLD") return OGMR_CLOSE_REASON_BY_WORLD;
    if (s == "CANCELLED") return OGMR_CLOSE_REASON_CANCELLED;
    ADD_FAILURE() << "Unknown OgmrCloseReason enum string: " << s;
    return OGMR_CLOSE_REASON_DEPLETED;
}

OgmrFlowKind parseFlowKindEnum(std::string_view s) {
    if (s == "CONTINUOUS") return OGMR_FLOW_KIND_CONTINUOUS;
    if (s == "PULSE") return OGMR_FLOW_KIND_PULSE;
    ADD_FAILURE() << "Unknown OgmrFlowKind enum string: " << s;
    return OGMR_FLOW_KIND_CONTINUOUS;
}

OgmrDiagnosticCode parseDiagnosticEnum(std::string_view s) {
    if (s == "BANDWIDTH_CLAMPED") return OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED;
    if (s == "SUPPLIED_CLAMPED") return OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED;
    if (s == "CONSUMED_CLAMPED") return OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED;
    if (s == "MATCH_GAIN_CLAMPED") return OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED;
    if (s == "ACTIVATION_LIMIT_HIT") return OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT;
    ADD_FAILURE() << "Unknown OgmrDiagnosticCode enum string: " << s;
    return OGMR_DIAGNOSTIC_CODE_NONE;
}

TEST(RuntimeConformance, ConformanceVectorsRuntimeAll31) {
    const std::filesystem::path vecPath =
        std::filesystem::path(__FILE__).parent_path().parent_path().parent_path() /
        "spec" / "vectors" / "runtime.json";

    std::ifstream in(vecPath, std::ios::binary);
    ASSERT_TRUE(in.good()) << "Failed to open " << vecPath;
    std::ostringstream oss;
    oss << in.rdbuf();
    const std::string text = oss.str();

    VecJsonParser parser{text};
    VecJsonVal root;
    ASSERT_TRUE(parser.parseValue(root)) << "Failed to parse runtime.json";

    const VecJsonVal* lexArr = root.field("lexicons");
    const VecJsonVal* casesArr = root.field("cases");
    ASSERT_NE(lexArr, nullptr);
    ASSERT_NE(casesArr, nullptr);

    std::unordered_map<std::string, const VecJsonVal*> lexNodeById;
    for (const auto& lv : lexArr->arr) {
        const VecJsonVal* idv = lv.field("id");
        ASSERT_NE(idv, nullptr);
        lexNodeById[idv->sVal] = &lv;
    }

    enum class RuleDir { In, Out };
    struct MatchSpec { std::string hitLocus; double gain = 0.0; };
    struct StepSpec {
        enum class SupplyMode { None, Fixed, Rate, Zero } supplyMode = SupplyMode::None;
        double supplyRate = 0.0;
        double supplyFixed = 0.0;
        enum class ConsumeMode { None, AllBudget, Cap, Rate, Fixed, Zero } consumeMode = ConsumeMode::None;
        double cap = 0.0;
        double rate = 0.0;
        double fixedAmount = 0.0;
        std::optional<std::string> newOutLocus;
        std::vector<MatchSpec> matches;
        bool close = false;
    };

    auto parseStepSpec = [](const VecJsonVal& obj) -> StepSpec {
        StepSpec s;
        if (const auto* v = obj.field("supplyMode")) {
            if (v->sVal == "FIXED") s.supplyMode = StepSpec::SupplyMode::Fixed;
            else if (v->sVal == "RATE") s.supplyMode = StepSpec::SupplyMode::Rate;
            else if (v->sVal == "ZERO") s.supplyMode = StepSpec::SupplyMode::Zero;
        }
        if (const auto* v = obj.field("supplyRate")) s.supplyRate = v->nVal;
        if (const auto* v = obj.field("supplyFixed")) s.supplyFixed = v->nVal;
        if (const auto* v = obj.field("consumeMode")) {
            if (v->sVal == "ALL_BUDGET") s.consumeMode = StepSpec::ConsumeMode::AllBudget;
            else if (v->sVal == "CAP") s.consumeMode = StepSpec::ConsumeMode::Cap;
            else if (v->sVal == "RATE") s.consumeMode = StepSpec::ConsumeMode::Rate;
            else if (v->sVal == "FIXED") s.consumeMode = StepSpec::ConsumeMode::Fixed;
            else if (v->sVal == "ZERO") s.consumeMode = StepSpec::ConsumeMode::Zero;
        }
        if (const auto* v = obj.field("cap")) s.cap = v->nVal;
        if (const auto* v = obj.field("rate")) s.rate = v->nVal;
        if (const auto* v = obj.field("fixedAmount")) s.fixedAmount = v->nVal;
        if (const auto* v = obj.field("newOutLocus")) s.newOutLocus = v->sVal;
        if (const auto* v = obj.field("matches")) {
            for (const auto& mv : v->arr) {
                s.matches.push_back(MatchSpec{mv.field("hitLocus")->sVal, mv.field("gain")->nVal});
            }
        }
        if (const auto* v = obj.field("close")) s.close = v->bVal;
        return s;
    };

    struct ChannelRule {
        std::optional<OgmrChannelId> matchChannelId;
        std::optional<RuleDir> matchDirection;
        std::optional<OgmrFlowKind> matchFlowKind;
        std::optional<OgmrMeasureId> matchMeasureId;
        std::optional<OgmrConceptId> matchConceptId; // OGMR_CONCEPT_ID_NONE when JSON null
        std::optional<double> matchParam0;
        std::optional<double> openBandwidth;
        std::optional<std::string> openOutLocus;
        bool closeOnOpen = false;
        std::optional<StepSpec> defaultStep;
        std::vector<StepSpec> callSequence;
        size_t callCount = 0u;
    };

    struct LocusPair {
        std::string inLocus;
        std::string outLocus;
        bool operator==(const LocusPair&) const = default;
    };

    struct ReplayWorld {
        std::unordered_map<OgmrConceptId, std::string> conceptNames;
        std::unordered_map<OgmrChannelId, OgmrFlowKind> chFlowKind;
        std::vector<ChannelRule> rules;

        std::map<std::string, double> absorbedByConcept;
        std::map<std::string, uint32_t> opensByConcept;
        std::map<std::string, std::vector<OgmrFlowKind>> seenFlowKinds;
        std::map<std::string, uint32_t> pulseStepsByConcept;
        std::map<std::string, uint32_t> streamStepsByConcept;
        std::set<OgmrChannelId> unhandledChannelIds;
        uint32_t outNoneOpens = 0u;
        uint32_t outNoneCloses = 0u;
        std::vector<OgmrCloseReason> closeReasons;
        std::vector<OgmrDiagnosticCode> diagnostics;
        std::map<std::string, std::vector<double>> seenStepParams;
        std::map<std::string, std::vector<LocusPair>> seenStepLoci;
        std::map<std::string, std::vector<LocusPair>> seenCloseLoci;
        bool anySourceTagSeen = false;
        uint64_t firstSourceTag = 0u;
        bool sourceTagConsistent = true;

        void observeTag(uint64_t tag) {
            if (!anySourceTagSeen) {
                anySourceTagSeen = true;
                firstSourceTag = tag;
            } else if (tag != firstSourceTag) {
                sourceTagConsistent = false;
            }
        }

        ChannelRule* findRule(RuleDir dir, OgmrChannelId cid,
                              OgmrMeasureId mid, OgmrConceptId conId,
                              uint32_t paramCount, const double* params,
                              std::optional<OgmrFlowKind> flowKind = std::nullopt) {
            for (auto& r : rules) {
                if (r.matchChannelId && cid != *r.matchChannelId) continue;
                if (r.matchDirection && dir != *r.matchDirection) continue;
                if (r.matchFlowKind && (!flowKind || *flowKind != *r.matchFlowKind)) continue;
                if (r.matchMeasureId && mid != *r.matchMeasureId) continue;
                if (r.matchConceptId && conId != *r.matchConceptId) continue;
                if (r.matchParam0) {
                    if (paramCount == 0u || !params || std::fabs(params[0] - *r.matchParam0) > 1e-12) {
                        continue;
                    }
                }
                return &r;
            }
            return nullptr;
        }

        void handleOutStep(OgmrChannelId cid, OgmrMeasureId mid, OgmrConceptId conId,
                           uint32_t paramCount, const double* params,
                           double dTau, double budget, bool isStream,
                           OgmrBytesView inLoc, OgmrBytesView outLoc,
                           uint64_t srcTag, OgmrOutChannelContext octx) {
            observeTag(srcTag);
            if (conId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                unhandledChannelIds.insert(cid);
                return;
            }
            EXPECT_NE(octx, nullptr);
            const std::string& cName = conceptNames.at(conId);
            if (isStream) ++streamStepsByConcept[cName];
            else ++pulseStepsByConcept[cName];
            std::vector<double> ps;
            if (params && paramCount > 0u) ps.assign(params, params + paramCount);
            seenStepParams[cName] = std::move(ps);
            seenStepLoci[cName].push_back(LocusPair{strFromView(inLoc), strFromView(outLoc)});

            std::optional<OgmrFlowKind> fk;
            auto fkit = chFlowKind.find(cid);
            if (fkit != chFlowKind.end()) fk = fkit->second;
            ChannelRule* rule = findRule(RuleDir::Out, cid, mid, conId, paramCount, params, fk);
            if (!rule) return;

            const size_t callIdx = rule->callCount++;
            const StepSpec* spec = nullptr;
            if (callIdx < rule->callSequence.size()) spec = &rule->callSequence[callIdx];
            else if (rule->defaultStep) spec = &(*rule->defaultStep);
            if (!spec) return;

            if (spec->newOutLocus) {
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, bvStr(*spec->newOutLocus)), OGMR_STATUS_OK);
            }
            double cons = 0.0;
            switch (spec->consumeMode) {
                case StepSpec::ConsumeMode::AllBudget: cons = budget; break;
                case StepSpec::ConsumeMode::Cap:       cons = std::min(budget, spec->cap); break;
                case StepSpec::ConsumeMode::Rate:      cons = std::min(budget, spec->rate * dTau); break;
                case StepSpec::ConsumeMode::Fixed:     cons = spec->fixedAmount; break;
                case StepSpec::ConsumeMode::Zero:
                case StepSpec::ConsumeMode::None:      cons = 0.0; break;
            }
            for (const auto& mSpec : spec->matches) {
                EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, bvStr(mSpec.hitLocus), mSpec.gain), OGMR_STATUS_OK);
            }
            if (spec->close) EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrOutChannelContextConsume(octx, cons), OGMR_STATUS_OK);

            const double effCons = (std::isfinite(cons) && cons > 0.0) ? std::min(cons, budget) : 0.0;
            absorbedByConcept[cName] += effCons;
        }
    };

    struct EqSnapshot {
        std::map<std::string, std::array<double, 6>> ledger;
        std::map<std::string, double> absorbedByConcept;
    };
    std::map<std::string, EqSnapshot> eqGroups;

    uint32_t executedCount = 0u;

    for (const auto& c : casesArr->arr) {
        const std::string& caseName = c.field("name")->sVal;
        SCOPED_TRACE("RuntimeVector:" + caseName);
        ++executedCount;

        const VecJsonVal* execCfg = c.field("executionConfig");
        uint32_t maxActs = 0u;
        double qEps = 0.0;
        OgmrStepMode stepMode = OGMR_STEP_MODE_FIXED;
        std::string initialLocus;
        uint64_t sourceTag = 0u;
        if (execCfg) {
            if (const auto* v = execCfg->field("maxActivationsPerStep")) {
                maxActs = static_cast<uint32_t>(v->nVal);
            }
            if (const auto* v = execCfg->field("quantumEpsilon")) qEps = v->nVal;
            if (const auto* v = execCfg->field("stepMode")) {
                stepMode = (v->sVal == "EXACT_SUBSTEP")
                    ? OGMR_STEP_MODE_EXACT_SUBSTEP
                    : OGMR_STEP_MODE_FIXED;
            }
            if (const auto* v = execCfg->field("initialLocus")) initialLocus = v->sVal;
            if (const auto* v = execCfg->field("sourceTag")) sourceTag = static_cast<uint64_t>(v->nVal);
        }

        AuditAllocator alloc;
        OgmrAllocator vt = alloc.vtable();
        OgmrContextDesc cd{&vt, maxActs, qEps};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        const std::string& lexId = c.field("lexiconId")->sVal;
        auto lexIt = lexNodeById.find(lexId);
        ASSERT_NE(lexIt, lexNodeById.end()) << "Unknown lexiconId: " << lexId;

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrJsonError jerr{};
        ASSERT_EQ(ogmrLexiconBuilderLoadJson(lb, 0u, nullptr, svView(lexIt->second->rawSlice(text)), &jerr),
                  OGMR_STATUS_OK) << "lexicon json err=" << jerr.code;
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        std::unordered_map<std::string, uint32_t> measureIdxByName;
        const uint32_t mCount = ogmrLexiconGetMeasureCount(lex);
        for (uint32_t mi = 0u; mi < mCount; ++mi) {
            OgmrMeasureInfo miInfo{};
            ASSERT_EQ(ogmrLexiconGetMeasureAt(lex, mi, &miInfo), OGMR_STATUS_OK);
            measureIdxByName[std::string(miInfo.name.data, miInfo.name.length)] = mi;
        }

        ReplayWorld world;
        const uint32_t cCount = ogmrLexiconGetConceptCount(lex);
        for (uint32_t ci = 0u; ci < cCount; ++ci) {
            OgmrConceptInfo ciInfo{};
            ASSERT_EQ(ogmrLexiconGetConceptAt(lex, ci, &ciInfo), OGMR_STATUS_OK);
            world.conceptNames[ciInfo.id] = std::string(ciInfo.name.data, ciInfo.name.length);
        }

        const VecJsonVal* gNode = c.field("graph");
        ASSERT_NE(gNode, nullptr);
        OgmrGraph graph = nullptr;
        {
            OgmrGraphBuilder gb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &gb), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderLoadJson(gb, 0u, nullptr, svView(gNode->rawSlice(text)), &jerr),
                      OGMR_STATUS_OK) << "graph json err=" << jerr.code;
            ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graph), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(gb);
        }

        const VecJsonVal* rulesArr = c.field("adapterRules");
        ASSERT_NE(rulesArr, nullptr);
        for (const auto& rv : rulesArr->arr) {
            ChannelRule rule;
            if (const auto* v = rv.field("matchChannelId")) {
                rule.matchChannelId = static_cast<OgmrChannelId>(v->nVal);
            }
            if (const auto* v = rv.field("matchDirection")) {
                rule.matchDirection = (v->sVal == "IN") ? RuleDir::In : RuleDir::Out;
            }
            if (const auto* v = rv.field("matchFlowKind")) {
                rule.matchFlowKind = parseFlowKindEnum(v->sVal);
            }
            if (const auto* v = rv.field("matchMeasure")) {
                OgmrMeasureId mid = OGMR_MEASURE_ID_NONE;
                ASSERT_EQ(ogmrLexiconFindMeasure(lex, svView(v->sVal), &mid), OGMR_STATUS_OK);
                rule.matchMeasureId = mid;
            }
            if (const auto* v = rv.field("matchConcept")) {
                if (v->kind == VecJsonVal::Kind::Null) {
                    rule.matchConceptId = OGMR_CONCEPT_ID_NONE;
                } else {
                    OgmrConceptId cid = OGMR_CONCEPT_ID_NONE;
                    ASSERT_EQ(ogmrLexiconFindConcept(lex, svView(v->sVal), &cid), OGMR_STATUS_OK);
                    rule.matchConceptId = cid;
                }
            }
            if (const auto* v = rv.field("matchParam0")) rule.matchParam0 = v->nVal;
            if (const auto* v = rv.field("openBandwidth")) {
                if (v->kind == VecJsonVal::Kind::Number) rule.openBandwidth = v->nVal;
            }
            if (const auto* v = rv.field("openOutLocus")) rule.openOutLocus = v->sVal;
            if (const auto* v = rv.field("closeOnOpen")) rule.closeOnOpen = v->bVal;
            if (const auto* v = rv.field("defaultStep")) rule.defaultStep = parseStepSpec(*v);
            if (const auto* v = rv.field("callSequence")) {
                for (const auto& svItem : v->arr) {
                    rule.callSequence.push_back(parseStepSpec(svItem));
                }
            }
            world.rules.push_back(std::move(rule));
        }

        OgmrMergeLociFn mergeFn = nullptr;
        if (const VecJsonVal* mp = c.field("mergePolicy")) {
            if (mp->sVal == "JOIN_SORTED_UNIQUE") {
                mergeFn = [](void*, uint32_t count, const OgmrLocusMergeEntry* entries,
                             OgmrLocusSink sink) -> OgmrBool {
                    std::set<std::string> tokens;
                    for (uint32_t i = 0u; i < count; ++i) {
                        const std::string s = strFromView(entries[i].locus);
                        if (s.empty()) continue;
                        size_t start = 0u;
                        while (start <= s.size()) {
                            const size_t plus = s.find('+', start);
                            std::string tok = (plus == std::string::npos)
                                ? s.substr(start) : s.substr(start, plus - start);
                            if (!tok.empty()) tokens.insert(std::move(tok));
                            if (plus == std::string::npos) break;
                            start = plus + 1u;
                        }
                    }
                    std::string joined;
                    for (const auto& t : tokens) {
                        if (!joined.empty()) joined.push_back('+');
                        joined += t;
                    }
                    (void)ogmrLocusSinkWrite(sink, bvStr(joined));
                    return OGMR_TRUE;
                };
            }
        }

        AdapterCallbacks cbs{};
        cbs.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext octx) {
            auto& rw = *static_cast<ReplayWorld*>(ud);
            rw.observeTag(info->sourceTag);
            if (ChannelRule* rule = rw.findRule(RuleDir::In, info->channelId, info->measureId,
                                                OGMR_CONCEPT_ID_NONE, 0u, nullptr)) {
                if (rule->openBandwidth) {
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, *rule->openBandwidth), OGMR_STATUS_OK);
                }
                if (rule->openOutLocus) {
                    EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, bvStr(*rule->openOutLocus)), OGMR_STATUS_OK);
                }
                if (rule->closeOnOpen) {
                    EXPECT_EQ(ogmrChannelOpenContextClose(octx), OGMR_STATUS_OK);
                }
            }
        };
        cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
            auto& rw = *static_cast<ReplayWorld*>(ud);
            rw.observeTag(info->sourceTag);
            ChannelRule* rule = rw.findRule(RuleDir::In, info->channelId, info->measureId,
                                            OGMR_CONCEPT_ID_NONE, 0u, nullptr);
            if (!rule) return;
            const size_t callIdx = rule->callCount++;
            const StepSpec* spec = nullptr;
            if (callIdx < rule->callSequence.size()) spec = &rule->callSequence[callIdx];
            else if (rule->defaultStep) spec = &(*rule->defaultStep);
            if (!spec) return;
            if (spec->newOutLocus) {
                EXPECT_EQ(ogmrInChannelContextSetOutLocus(ictx, bvStr(*spec->newOutLocus)), OGMR_STATUS_OK);
            }
            double sup = 0.0;
            switch (spec->supplyMode) {
                case StepSpec::SupplyMode::Fixed: sup = spec->supplyFixed; break;
                case StepSpec::SupplyMode::Rate:  sup = spec->supplyRate * info->dTau; break;
                case StepSpec::SupplyMode::Zero:
                case StepSpec::SupplyMode::None:  sup = 0.0; break;
            }
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, sup), OGMR_STATUS_OK);
            if (spec->close) EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        };
        cbs.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
            auto& rw = *static_cast<ReplayWorld*>(ud);
            rw.observeTag(info->sourceTag);
            rw.closeReasons.push_back(info->reason);
        };
        cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
            auto& rw = *static_cast<ReplayWorld*>(ud);
            rw.observeTag(info->sourceTag);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++rw.outNoneOpens;
                return;
            }
            const std::string& cName = rw.conceptNames.at(info->conceptId);
            rw.chFlowKind[info->channelId] = info->flowKind;
            ++rw.opensByConcept[cName];
            rw.seenFlowKinds[cName].push_back(info->flowKind);
            if (ChannelRule* rule = rw.findRule(RuleDir::Out, info->channelId, info->measureId,
                                                info->conceptId, info->paramCount, info->params, info->flowKind)) {
                if (rule->openBandwidth) {
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, *rule->openBandwidth), OGMR_STATUS_OK);
                }
                if (rule->openOutLocus) {
                    EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(octx, bvStr(*rule->openOutLocus)), OGMR_STATUS_OK);
                }
                if (rule->closeOnOpen) {
                    EXPECT_EQ(ogmrChannelOpenContextClose(octx), OGMR_STATUS_OK);
                }
            }
        };
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            static_cast<ReplayWorld*>(ud)->handleOutStep(
                info->channelId, info->measureId, info->conceptId,
                info->paramCount, info->params, 0.0, info->budget, false,
                info->inLocus, info->outLocus, info->sourceTag, octx);
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            static_cast<ReplayWorld*>(ud)->handleOutStep(
                info->channelId, info->measureId, info->conceptId,
                info->paramCount, info->params, info->dTau, info->budget, true,
                info->inLocus, info->outLocus, info->sourceTag, octx);
        };
        cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
            auto& rw = *static_cast<ReplayWorld*>(ud);
            rw.observeTag(info->sourceTag);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                ++rw.outNoneCloses;
                return;
            }
            rw.closeReasons.push_back(info->reason);
            const std::string& cName = rw.conceptNames.at(info->conceptId);
            rw.seenCloseLoci[cName].push_back(
                LocusPair{strFromView(info->inLocus), strFromView(info->outLocus)});
        };
        cbs.mergeLoci = mergeFn;
        cbs.diagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            static_cast<ReplayWorld*>(ud)->diagnostics.push_back(diag->code);
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        OgmrExecutionDesc edesc{bvStr(initialLocus), sourceTag, stepMode};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(graph, adp, &edesc, &exec), OGMR_STATUS_OK);

        const VecJsonVal* schedArr = c.field("schedule");
        ASSERT_NE(schedArr, nullptr);
        for (size_t si = 0u; si < schedArr->arr.size(); ++si) {
            const auto& act = schedArr->arr[si];
            const std::string& op = act.field("op")->sVal;
            const OgmrStatus wantSt = act.field("expectedStatus")
                ? parseStatusEnum(act.field("expectedStatus")->sVal)
                : OGMR_STATUS_OK;
            OgmrStatus st = OGMR_STATUS_OK;
            if (op == "STEP") {
                const double dt = act.field("dTau") ? act.field("dTau")->nVal : 0.0;
                st = ogmrExecutionStep(exec, dt, &world);
            } else {
                ASSERT_EQ(op, "CANCEL");
                st = ogmrExecutionCancel(exec, &world);
            }
            EXPECT_EQ(st, wantSt) << "schedule[" << si << "] op=" << op;
            if (st == OGMR_STATUS_OK) assertLedgerBalanced(exec);
        }

        const VecJsonVal* exp = c.field("expected");
        ASSERT_NE(exp, nullptr);
        const double tol = exp->field("tolerance") ? exp->field("tolerance")->nVal : 1e-9;

        EXPECT_EQ(world.outNoneOpens, 0u);
        EXPECT_EQ(world.outNoneCloses, 0u);
        EXPECT_EQ(ogmrExecutionGetState(exec), parseExecStateEnum(exp->field("executionState")->sVal));

        EqSnapshot snap;
        const VecJsonVal* expLedger = exp->field("ledger");
        ASSERT_NE(expLedger, nullptr);
        for (const auto& [mName, lv] : expLedger->obj) {
            auto mit = measureIdxByName.find(mName);
            ASSERT_NE(mit, measureIdxByName.end()) << "Unknown measure in expected.ledger: " << mName;
            const uint32_t mIdx = mit->second;
            const double actInflow    = exec->ledger[mIdx].inflow.toDoubleNearest();
            const double actConvIn    = exec->ledger[mIdx].convIn.toDoubleNearest();
            const double actAbsorbed  = exec->ledger[mIdx].absorbed.toDoubleNearest();
            const double actHeld      = exec->physicalHeld(mIdx);
            const double actUnhandled = exec->ledger[mIdx].unhandled.toDoubleNearest();
            const double actConvOut   = exec->ledger[mIdx].convOut.toDoubleNearest();
            const double actCancelled = exec->ledger[mIdx].cancelled.toDoubleNearest();

            EXPECT_NEAR(actInflow,    lv.field("inflow")->nVal,    tol) << "measure=" << mName << ".inflow";
            EXPECT_NEAR(actConvIn,    lv.field("convIn")->nVal,    tol) << "measure=" << mName << ".convIn";
            EXPECT_NEAR(actAbsorbed,  lv.field("absorbed")->nVal,  tol) << "measure=" << mName << ".absorbed";
            EXPECT_NEAR(actHeld,      lv.field("held")->nVal,      tol) << "measure=" << mName << ".held";
            EXPECT_NEAR(actUnhandled, lv.field("unhandled")->nVal, tol) << "measure=" << mName << ".unhandled";
            EXPECT_NEAR(actConvOut,   lv.field("convOut")->nVal,   tol) << "measure=" << mName << ".convOut";
            if (const VecJsonVal* expCan = lv.field("cancelled")) {
                EXPECT_NEAR(actCancelled, expCan->nVal, tol) << "measure=" << mName << ".cancelled";
            }
            snap.ledger[mName] = {actInflow, actConvIn, actAbsorbed, actHeld, actUnhandled, actConvOut};
        }

        if (const VecJsonVal* expAbs = exp->field("absorbedByConcept")) {
            std::set<std::string> listed;
            for (const auto& [cName, val] : expAbs->obj) {
                listed.insert(cName);
                const double act = world.absorbedByConcept.count(cName) ? world.absorbedByConcept.at(cName) : 0.0;
                EXPECT_NEAR(act, val.nVal, tol) << "absorbedByConcept[" << cName << "]";
            }
            for (const auto& [cName, actVal] : world.absorbedByConcept) {
                if (!listed.count(cName)) {
                    EXPECT_NEAR(actVal, 0.0, tol) << "unexpected absorbedByConcept[" << cName << "]";
                }
            }
        }
        snap.absorbedByConcept = world.absorbedByConcept;

        if (const VecJsonVal* expOpens = exp->field("opensByConcept")) {
            std::set<std::string> listed;
            for (const auto& [cName, val] : expOpens->obj) {
                listed.insert(cName);
                const uint32_t act = world.opensByConcept.count(cName) ? world.opensByConcept.at(cName) : 0u;
                EXPECT_EQ(act, static_cast<uint32_t>(val.nVal)) << "opensByConcept[" << cName << "]";
            }
            for (const auto& [cName, actVal] : world.opensByConcept) {
                if (!listed.count(cName)) {
                    EXPECT_EQ(actVal, 0u) << "unexpected opensByConcept[" << cName << "]";
                }
            }
        }

        if (const VecJsonVal* expKinds = exp->field("seenFlowKinds")) {
            std::set<std::string> listed;
            for (const auto& [cName, arrV] : expKinds->obj) {
                listed.insert(cName);
                std::vector<OgmrFlowKind> want;
                for (const auto& kv : arrV.arr) want.push_back(parseFlowKindEnum(kv.sVal));
                const auto it = world.seenFlowKinds.find(cName);
                const std::vector<OgmrFlowKind> actual = (it != world.seenFlowKinds.end())
                    ? it->second : std::vector<OgmrFlowKind>{};
                EXPECT_EQ(actual, want) << "seenFlowKinds[" << cName << "]";
            }
            for (const auto& [cName, actVec] : world.seenFlowKinds) {
                if (!listed.count(cName)) {
                    EXPECT_TRUE(actVec.empty()) << "unexpected seenFlowKinds[" << cName << "]";
                }
            }
        }

        if (const VecJsonVal* expPulse = exp->field("pulseStepsByConcept")) {
            std::set<std::string> listed;
            for (const auto& [cName, val] : expPulse->obj) {
                listed.insert(cName);
                const uint32_t act = world.pulseStepsByConcept.count(cName) ? world.pulseStepsByConcept.at(cName) : 0u;
                EXPECT_EQ(act, static_cast<uint32_t>(val.nVal)) << "pulseStepsByConcept[" << cName << "]";
            }
            for (const auto& [cName, actVal] : world.pulseStepsByConcept) {
                if (!listed.count(cName)) {
                    EXPECT_EQ(actVal, 0u) << "unexpected pulseStepsByConcept[" << cName << "]";
                }
            }
        }

        if (const VecJsonVal* expStream = exp->field("streamStepsByConcept")) {
            std::set<std::string> listed;
            for (const auto& [cName, val] : expStream->obj) {
                listed.insert(cName);
                const uint32_t act = world.streamStepsByConcept.count(cName) ? world.streamStepsByConcept.at(cName) : 0u;
                EXPECT_EQ(act, static_cast<uint32_t>(val.nVal)) << "streamStepsByConcept[" << cName << "]";
            }
            for (const auto& [cName, actVal] : world.streamStepsByConcept) {
                if (!listed.count(cName)) {
                    EXPECT_EQ(actVal, 0u) << "unexpected streamStepsByConcept[" << cName << "]";
                }
            }
        }

        if (const VecJsonVal* expUnh = exp->field("unhandledChannelCount")) {
            EXPECT_EQ(world.unhandledChannelIds.size(), static_cast<size_t>(expUnh->nVal));
        }

        if (const VecJsonVal* expClose = exp->field("closeReasons")) {
            std::vector<OgmrCloseReason> want;
            want.reserve(expClose->arr.size());
            for (const auto& rv : expClose->arr) want.push_back(parseCloseReasonEnum(rv.sVal));
            EXPECT_EQ(world.closeReasons, want);
        }

        if (const VecJsonVal* expDiags = exp->field("diagnostics")) {
            std::vector<OgmrDiagnosticCode> want;
            want.reserve(expDiags->arr.size());
            for (const auto& dv : expDiags->arr) want.push_back(parseDiagnosticEnum(dv.sVal));
            EXPECT_EQ(world.diagnostics, want);
        }

        if (const VecJsonVal* expParams = exp->field("seenStepParams")) {
            for (const auto& [cName, pArr] : expParams->obj) {
                auto it = world.seenStepParams.find(cName);
                EXPECT_NE(it, world.seenStepParams.end()) << "missing seenStepParams for " << cName;
                if (it != world.seenStepParams.end()) {
                    EXPECT_EQ(it->second.size(), pArr.arr.size()) << "paramCount for " << cName;
                    const size_t n = std::min(it->second.size(), pArr.arr.size());
                    for (size_t pi = 0u; pi < n; ++pi) {
                        EXPECT_NEAR(it->second[pi], pArr.arr[pi].nVal, tol) << cName << "[" << pi << "]";
                    }
                }
            }
            if (expParams->obj.empty()) {
                EXPECT_TRUE(world.seenStepParams.empty());
            }
        }

        if (const VecJsonVal* expTag = exp->field("seenSourceTag")) {
            EXPECT_TRUE(world.anySourceTagSeen);
            EXPECT_TRUE(world.sourceTagConsistent);
            EXPECT_EQ(world.firstSourceTag, static_cast<uint64_t>(expTag->nVal));
        }

        if (const VecJsonVal* expStepLoci = exp->field("seenStepLoci")) {
            for (const auto& [cName, lArr] : expStepLoci->obj) {
                auto it = world.seenStepLoci.find(cName);
                EXPECT_NE(it, world.seenStepLoci.end()) << "missing seenStepLoci for " << cName;
                if (it != world.seenStepLoci.end()) {
                    EXPECT_EQ(it->second.size(), lArr.arr.size()) << "seenStepLoci count for " << cName;
                    const size_t n = std::min(it->second.size(), lArr.arr.size());
                    for (size_t li = 0u; li < n; ++li) {
                        EXPECT_EQ(it->second[li].inLocus,  lArr.arr[li].field("inLocus")->sVal)
                            << cName << ".step[" << li << "].inLocus";
                        EXPECT_EQ(it->second[li].outLocus, lArr.arr[li].field("outLocus")->sVal)
                            << cName << ".step[" << li << "].outLocus";
                    }
                }
            }
        }

        if (const VecJsonVal* expCloseLoci = exp->field("seenCloseLoci")) {
            for (const auto& [cName, lArr] : expCloseLoci->obj) {
                auto it = world.seenCloseLoci.find(cName);
                EXPECT_NE(it, world.seenCloseLoci.end()) << "missing seenCloseLoci for " << cName;
                if (it != world.seenCloseLoci.end()) {
                    EXPECT_EQ(it->second.size(), lArr.arr.size()) << "seenCloseLoci count for " << cName;
                    const size_t n = std::min(it->second.size(), lArr.arr.size());
                    for (size_t li = 0u; li < n; ++li) {
                        EXPECT_EQ(it->second[li].inLocus,  lArr.arr[li].field("inLocus")->sVal)
                            << cName << ".close[" << li << "].inLocus";
                        EXPECT_EQ(it->second[li].outLocus, lArr.arr[li].field("outLocus")->sVal)
                            << cName << ".close[" << li << "].outLocus";
                    }
                }
            }
        }

        if (const VecJsonVal* eqv = c.field("equivalenceGroup")) {
            const std::string& grp = eqv->sVal;
            auto it = eqGroups.find(grp);
            if (it == eqGroups.end()) {
                eqGroups.emplace(grp, std::move(snap));
            } else {
                ASSERT_EQ(snap.ledger.size(), it->second.ledger.size()) << "eqGroup=" << grp;
                for (const auto& [mName, vals] : snap.ledger) {
                    const auto& ref = it->second.ledger.at(mName);
                    for (size_t k = 0u; k < 6u; ++k) {
                        EXPECT_NEAR(vals[k], ref[k], tol) << "eqGroup=" << grp << " " << mName << "[" << k << "]";
                    }
                }
            }
        }

        ogmrExecutionRelease(exec);
        adp = ScopedAdapter{};
        ogmrGraphRelease(graph);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_EQ(alloc.live, 0u);
        EXPECT_EQ(alloc.liveBytes, 0u);
        EXPECT_EQ(alloc.violations, 0u);
    }

    EXPECT_EQ(executedCount, 31u);
}

/* ========================================================================= */
/* AUDIT REGRESSION SUITE: Contractive Cycle Cap, Carry-Only MergeLoci,      */
/* Overlapping Sparse Pipe Tail Capacity, and High-Fanout MATCH Scaling      */
/* ========================================================================= */

TEST(RuntimeConformance, ContractiveFiniteBandwidthCycleAggregateCap) {
    for (OgmrStepMode mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
        SCOPED_TRACE("mode=" + std::to_string(static_cast<int>(mode)));

        // Subcase 1: Exact 2-node contractive cycle (IN -> 0.5 A, 0.5 B; A <-> B via 0.5 REST;
        // internal bandwidth = 0.0 -> +INF; openOut sets B_eff = 1.0 on both A and B).
        {
            AuditAllocator alloc;
            OgmrAllocator vt = alloc.vtable();
            OgmrContextDesc cd{&vt, 256u, 0.0};
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
            const OgmrConceptId cA = addConceptDesc(lb, "A", {m});
            const OgmrConceptId cB = addConceptDesc(lb, "B", {m});
            OgmrLexicon lex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrGraphBuilder pb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, nA = 0, nB = 0;
            OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dA{0u, cA, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dB{0u, cB, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
            OgmrChannelDesc eInA{nIn, nA, OGMR_EXIT_KIND_NONE, 0.5, 0.0};
            OgmrChannelDesc eInB{nIn, nB, OGMR_EXIT_KIND_NONE, 0.5, 0.0};
            OgmrChannelDesc eAB{nA, nB, OGMR_EXIT_KIND_REST, 0.5, 0.0};
            OgmrChannelDesc eBA{nB, nA, OGMR_EXIT_KIND_REST, 0.5, 0.0};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eInA), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eInB), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eAB), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eBA), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(pb);

            struct CycleWorld {
                OgmrConceptId cA, cB;
                std::vector<double> aBudgets;
                double aConsumed = 0.0;
                double outNoneTotal = 0.0;
                OgmrCloseReason aCloseReason = OGMR_CLOSE_REASON_CANCELLED;
                uint32_t aCloses = 0u;
                uint32_t diagCount = 0u;
            } w{cA, cB};

            AdapterCallbacks cbs{};
            cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                EXPECT_EQ(ogmrInChannelContextSupply(ictx, 2.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
            };
            cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
                auto& cw = *static_cast<CycleWorld*>(ud);
                if (info->conceptId == cw.cA || info->conceptId == cw.cB) {
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 1.0), OGMR_STATUS_OK);
                }
            };
            cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                auto& cw = *static_cast<CycleWorld*>(ud);
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    EXPECT_EQ(octx, nullptr);
                    cw.outNoneTotal += info->budget;
                } else {
                    ADD_FAILURE() << "Unexpected stepPulse on finite-bandwidth channel";
                }
            };
            cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                auto& cw = *static_cast<CycleWorld*>(ud);
                if (info->conceptId == cw.cA) {
                    cw.aBudgets.push_back(info->budget);
                    cw.aConsumed += info->budget;
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                } else if (info->conceptId == cw.cB) {
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    EXPECT_EQ(octx, nullptr);
                    cw.outNoneTotal += info->budget;
                }
            };
            cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
                auto& cw = *static_cast<CycleWorld*>(ud);
                if (info->conceptId == cw.cA) {
                    cw.aCloseReason = info->reason;
                    ++cw.aCloses;
                }
            };
            cbs.diagnostic = [](void* ud, const OgmrDiagnostic*) {
                ++static_cast<CycleWorld*>(ud)->diagCount;
            };
            ScopedAdapter adp(makeAdapter(ctx, cbs));

            OgmrExecutionDesc edesc{{nullptr, 0u}, 0u, mode};
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);

            // Tick 1: A stepped ONCE with budget == 1.0 (<= B_eff * 1.0), 0.5 held on A, 0.5 dissipated.
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            ASSERT_EQ(w.aBudgets.size(), 1u);
            EXPECT_DOUBLE_EQ(w.aBudgets[0], 1.0);
            EXPECT_DOUBLE_EQ(w.aConsumed, 1.0);
            EXPECT_DOUBLE_EQ(w.outNoneTotal, 0.5);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
            EXPECT_DOUBLE_EQ(exec->physicalHeld(0), 0.5);
            EXPECT_EQ(w.diagCount, 0u);

            // Tick 2: A drains remaining 0.5, closes DEPLETED, Execution finishes with exact balance.
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            ASSERT_EQ(w.aBudgets.size(), 2u);
            EXPECT_DOUBLE_EQ(w.aBudgets[1], 0.5);
            EXPECT_DOUBLE_EQ(w.aConsumed, 1.5);
            EXPECT_EQ(w.aCloses, 1u);
            EXPECT_EQ(w.aCloseReason, OGMR_CLOSE_REASON_DEPLETED);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
            EXPECT_DOUBLE_EQ(exec->physicalHeld(0), 0.0);
            EXPECT_DOUBLE_EQ(exec->ledger[0].inflow.toDoubleNearest(), 2.0);
            EXPECT_DOUBLE_EQ(exec->ledger[0].absorbed.toDoubleNearest(), 1.5);
            EXPECT_DOUBLE_EQ(exec->ledger[0].unhandled.toDoubleNearest(), 0.5);
            EXPECT_EQ(w.diagCount, 0u);

            ogmrExecutionRelease(exec);
            adp = ScopedAdapter{};
            ogmrGraphRelease(g);
            ogmrLexiconRelease(lex);
            ogmrContextRelease(ctx);
            EXPECT_EQ(alloc.live, 0u);
            EXPECT_EQ(alloc.violations, 0u);
        }

        // Subcase 2: Same-tick partial-capacity revisit (B_eff = 1.0 on A: visit 1 receives 0.4,
        // refilled 0.8 in same tick -> visit 2 receives remaining 0.6; total 1.0 <= 1.0, 0.2 held for Tick 2).
        {
            AuditAllocator alloc;
            OgmrAllocator vt = alloc.vtable();
            OgmrContextDesc cd{&vt, 256u, 0.0};
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
            const OgmrConceptId cA = addConceptDesc(lb, "A", {m});
            const OgmrConceptId cB = addConceptDesc(lb, "B", {m});
            OgmrLexicon lex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrGraphBuilder pb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeId nIn = 0, nA = 0, nB = 0;
            OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dA{0u, cA, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dB{0u, cB, 0.0, 0.0, 0u, nullptr};
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
            // Exact dyadics: 3/16 + 13/16 == 1.0. Add eInB before eInA so LIFO token routing opens
            // and settles A before B: Visit 1 on A receives 0.375; B receives 1.625 and routes 0.8125
            // via REST back to A; Visit 2 on A in the SAME tick receives remaining 0.625
            // (0.375 + 0.625 == 1.0 <= B_eff * 1.0) and holds 0.1875 for Tick 2.
            OgmrChannelDesc eInB{nIn, nB, OGMR_EXIT_KIND_NONE, 0.8125, 0.0};
            OgmrChannelDesc eInA{nIn, nA, OGMR_EXIT_KIND_NONE, 0.1875, 0.0};
            OgmrChannelDesc eAB{nA, nB, OGMR_EXIT_KIND_REST, 0.5, 0.0};
            OgmrChannelDesc eBA{nB, nA, OGMR_EXIT_KIND_REST, 0.5, 0.0};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eInB), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eInA), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eAB), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eBA), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(pb);

            struct RevisitWorld {
                OgmrConceptId cA, cB;
                std::vector<double> aBudgets;
                double outNoneTotal = 0.0;
                OgmrCloseReason aCloseReason = OGMR_CLOSE_REASON_CANCELLED;
                uint32_t diagCount = 0u;
            } w{cA, cB};

            AdapterCallbacks cbs{};
            cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
                EXPECT_EQ(ogmrInChannelContextSupply(ictx, 2.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
            };
            cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext octx) {
                auto& rw = *static_cast<RevisitWorld*>(ud);
                if (info->conceptId == rw.cA) {
                    EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(octx, 1.0), OGMR_STATUS_OK);
                }
            };
            cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
                auto& rw = *static_cast<RevisitWorld*>(ud);
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    EXPECT_EQ(octx, nullptr);
                    rw.outNoneTotal += info->budget;
                }
            };
            cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
                auto& rw = *static_cast<RevisitWorld*>(ud);
                if (info->conceptId == rw.cA) {
                    rw.aBudgets.push_back(info->budget);
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
                } else if (info->conceptId == rw.cB) {
                    EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    EXPECT_EQ(octx, nullptr);
                    rw.outNoneTotal += info->budget;
                }
            };
            cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
                auto& rw = *static_cast<RevisitWorld*>(ud);
                if (info->conceptId == rw.cA) rw.aCloseReason = info->reason;
            };
            cbs.diagnostic = [](void* ud, const OgmrDiagnostic*) {
                ++static_cast<RevisitWorld*>(ud)->diagCount;
            };
            ScopedAdapter adp(makeAdapter(ctx, cbs));

            OgmrExecutionDesc edesc{{nullptr, 0u}, 0u, mode};
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);

            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            ASSERT_EQ(w.aBudgets.size(), 2u);
            EXPECT_DOUBLE_EQ(w.aBudgets[0], 0.375);
            EXPECT_DOUBLE_EQ(w.aBudgets[1], 0.625);
            EXPECT_EQ(TestExactDyadic::fromDouble(w.aBudgets[0]) + TestExactDyadic::fromDouble(w.aBudgets[1]),
                      TestExactDyadic::fromDouble(1.0));
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
            EXPECT_DOUBLE_EQ(exec->physicalHeld(0), 0.1875);
            EXPECT_EQ(w.diagCount, 0u);

            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
            ASSERT_EQ(w.aBudgets.size(), 3u);
            EXPECT_DOUBLE_EQ(w.aBudgets[2], 0.1875);
            EXPECT_EQ(w.aCloseReason, OGMR_CLOSE_REASON_DEPLETED);
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
            EXPECT_DOUBLE_EQ(exec->ledger[0].absorbed.toDoubleNearest(), 1.1875);
            EXPECT_DOUBLE_EQ(exec->ledger[0].unhandled.toDoubleNearest(), 0.8125);
            EXPECT_EQ(w.diagCount, 0u);

            ogmrExecutionRelease(exec);
            adp = ScopedAdapter{};
            ogmrGraphRelease(g);
            ogmrLexiconRelease(lex);
            ogmrContextRelease(ctx);
            EXPECT_EQ(alloc.live, 0u);
            EXPECT_EQ(alloc.violations, 0u);
        }
    }
}

TEST(RuntimeConformance, CarryOnlyRoundingResidueDoesNotTriggerSpuriousMergeLoci) {
    // Part A: Non-dyadic weight 0.1 leaves exact 3*2^-55 (< 1 ULP) carry-only residue on
    // persistent OUT(NONE); across 3 ticks with changing loci "A" -> "B" -> "C", mergeLoci
    // must fire 0 times and OUT(NONE) must observe "A", "B", "C".
    {
        AuditAllocator alloc;
        OgmrAllocator vt = alloc.vtable();
        OgmrContextDesc cd{&vt, 128u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        const OgmrConceptId cSink = addConceptDesc(lb, "sink", {m});
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nOut = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{0u, cSink, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e{nIn, nOut, OGMR_EXIT_KIND_NONE, 0.1, 0.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct CarryWorld {
            uint32_t mergeCalls = 0u;
            int tick = 0;
            std::vector<std::string> outNoneLoci;
            uint32_t diagCount = 0u;
        } w{};

        AdapterCallbacks cbs{};
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            auto& cw = *static_cast<CarryWorld*>(ud);
            static const char* kLoci[3] = {"A", "B", "C"};
            const std::string loc = kLoci[std::min(cw.tick, 2)];
            EXPECT_EQ(ogmrInChannelContextSetOutLocus(ictx, bvStr(loc)), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, 1.0), OGMR_STATUS_OK);
            if (cw.tick >= 2) {
                EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
            }
            ++cw.tick;
        };
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto& cw = *static_cast<CarryWorld*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                cw.outNoneLoci.push_back(strFromView(info->inLocus));
            }
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& cw = *static_cast<CarryWorld*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                cw.outNoneLoci.push_back(strFromView(info->inLocus));
            } else {
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
            }
        };
        cbs.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
            auto& cw = *static_cast<CarryWorld*>(ud);
            ++cw.mergeCalls;
            std::string best;
            bool hasBest = false;
            for (uint32_t i = 0u; i < count; ++i) {
                if (!(entries[i].weight > 0.0)) continue;
                const std::string cur = strFromView(entries[i].locus);
                if (!hasBest || cur < best) {
                    best = cur;
                    hasBest = true;
                }
            }
            if (hasBest) {
                EXPECT_EQ(ogmrLocusSinkWrite(sink, bvStr(best)), OGMR_STATUS_OK);
                return OGMR_TRUE;
            }
            return OGMR_FALSE;
        };
        cbs.diagnostic = [](void* ud, const OgmrDiagnostic*) {
            ++static_cast<CarryWorld*>(ud)->diagCount;
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        for (int t = 0; t < 3; ++t) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
            assertLedgerBalanced(exec);
        }
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(w.mergeCalls, 0u);
        EXPECT_EQ(w.outNoneLoci, (std::vector<std::string>{"A", "B", "C"}));
        EXPECT_EQ(w.diagCount, 0u);

        ogmrExecutionRelease(exec);
        adp = ScopedAdapter{};
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_EQ(alloc.live, 0u);
        EXPECT_EQ(alloc.violations, 0u);
    }

    // Part B: Two genuine same-tick arrivals ("C" and "B") onto the same persistent OUT(NONE)
    // channel MUST still invoke mergeLoci and select "B".
    {
        AuditAllocator alloc;
        OgmrAllocator vt = alloc.vtable();
        OgmrContextDesc cd{&vt, 128u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        const OgmrConceptId cA = addConceptDesc(lb, "cA", {m});
        const OgmrConceptId cB = addConceptDesc(lb, "cB", {m});
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nA = 0, nB = 0, nTerm = 0;
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dA{0u, cA, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dB{0u, cB, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dA, &nA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dB, &nB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nTerm), OGMR_STATUS_OK);
        OgmrChannelDesc eInA{nIn, nA, OGMR_EXIT_KIND_NONE, 0.5, 0.0};
        OgmrChannelDesc eInB{nIn, nB, OGMR_EXIT_KIND_NONE, 0.5, 0.0};
        OgmrChannelDesc eAT{nA, nTerm, OGMR_EXIT_KIND_REST, 1.0, 0.0};
        OgmrChannelDesc eBT{nB, nTerm, OGMR_EXIT_KIND_REST, 1.0, 0.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eInA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eInB), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eAT), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eBT), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct MergeWorld {
            OgmrConceptId cA, cB;
            uint32_t mergeCalls = 0u;
            std::vector<std::string> outNoneLoci;
        } w{cA, cB};

        AdapterCallbacks cbs{};
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
        cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {};
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, 1.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& mw = *static_cast<MergeWorld*>(ud);
            if (info->conceptId == mw.cA) {
                const std::string loc = "C";
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, bvStr(loc)), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
            } else if (info->conceptId == mw.cB) {
                const std::string loc = "B";
                EXPECT_EQ(ogmrOutChannelContextSetOutLocus(octx, bvStr(loc)), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
            } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                mw.outNoneLoci.push_back(strFromView(info->inLocus));
            }
        };
        cbs.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
            auto& mw = *static_cast<MergeWorld*>(ud);
            ++mw.mergeCalls;
            std::string best;
            bool hasBest = false;
            for (uint32_t i = 0u; i < count; ++i) {
                if (!(entries[i].weight > 0.0)) continue;
                const std::string cur = strFromView(entries[i].locus);
                if (!hasBest || cur < best) {
                    best = cur;
                    hasBest = true;
                }
            }
            if (hasBest) {
                EXPECT_EQ(ogmrLocusSinkWrite(sink, bvStr(best)), OGMR_STATUS_OK);
                return OGMR_TRUE;
            }
            return OGMR_FALSE;
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(w.mergeCalls, 1u);
        EXPECT_EQ(w.outNoneLoci, (std::vector<std::string>{"B"}));

        ogmrExecutionRelease(exec);
        adp = ScopedAdapter{};
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_EQ(alloc.live, 0u);
        EXPECT_EQ(alloc.violations, 0u);
    }
}

TEST(RuntimeConformance, SparseOverlappingPipeTailRespectsCausalCapacity) {
    // Finite internal pipe B = 2^520 over dt = 2.0:
    //   - Continuous arrival 0 (2^520 over [2.0, 0.0]) delivers 2^519 in [2.0, 1.0] and 2^519 in [1.0, 0.0].
    //   - LIF 1 fires 2^520 at remDt = 1.0 (and 2^520 at remDt = 0.0).
    //   - LIF 2 fires 2^-500 at remDt = 1.0 (and 2^-500 at remDt = 0.0) -- 1020 bits below 2^520.
    // On Tick 1, [1.0, 0.0] is 100% saturated at B * 1.0 = 2^520 despite 2^519 global headroom on [2.0, 0.0];
    // the sparse 2^-500 tail MUST NOT violate causal capacity on [1.0, 0.0] and must drain cleanly by Tick 3.
    const double kB      = std::ldexp(1.0, 520);
    const double kHalfB  = std::ldexp(1.0, 519);
    const double kTwoB   = std::ldexp(1.0, 521);
    const double kTail   = std::ldexp(1.0, -500);
    const double kTwoT   = std::ldexp(1.0, -499);

    AuditAllocator alloc;
    OgmrAllocator vt = alloc.vtable();
    OgmrContextDesc cd{&vt, 256u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0, m0 = 0, m1 = 0, m2 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m1"), &m1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m2"), &m2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m0, m, 1.0, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m, 1.0, 0.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m2, m, 1.0, 0.0), OGMR_STATUS_OK);
    const OgmrConceptId cSink = addConceptDesc(lb, "sink", {m});
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrGraphBuilder pb = nullptr;
    ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn0 = 0, nIn1 = 0, nIn2 = 0, nLif1 = 0, nLif2 = 0, nMerge = 0, nOut = 0;
    OgmrNodeDesc dIn0{m0, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dIn1{m1, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dIn2{m2, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dL1{m, 0u, kB, 0.0, 0u, nullptr};
    OgmrNodeDesc dL2{m, 0u, kTail, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, cSink, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn0, &nIn0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn1, &nIn1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn2, &nIn2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dL1, &nLif1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dL2, &nLif2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dR, &nMerge), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
    OgmrChannelDesc e0{nIn0, nMerge, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
    OgmrChannelDesc e1a{nIn1, nLif1, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
    OgmrChannelDesc e1b{nLif1, nMerge, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
    OgmrChannelDesc e2a{nIn2, nLif2, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
    OgmrChannelDesc e2b{nLif2, nMerge, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
    OgmrChannelDesc ePipe{nMerge, nOut, OGMR_EXIT_KIND_NONE, 1.0, kB};
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1a), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1b), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2a), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2b), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &ePipe), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
    ogmrGraphBuilderRelease(pb);

    struct PipeWorld {
        OgmrMeasureId m0, m1, m2;
        double kB, kTwoB, kTwoT;
        TestExactDyadic tickOut = TestExactDyadic::zero();
        TestExactDyadic totalOut = TestExactDyadic::zero();
        uint32_t diagCount = 0u;
    } w{m0, m1, m2, kB, kTwoB, kTwoT};

    AdapterCallbacks cbs{};
    cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
    cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
    cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ictx) {
        auto& pw = *static_cast<PipeWorld*>(ud);
        double sup = 0.0;
        if (info->measureId == pw.m0) sup = pw.kB;
        else if (info->measureId == pw.m1) sup = pw.kTwoB;
        else if (info->measureId == pw.m2) sup = pw.kTwoT;
        EXPECT_EQ(ogmrInChannelContextSupply(ictx, sup), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
    };
    cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
        auto& pw = *static_cast<PipeWorld*>(ud);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) return;
        const TestExactDyadic b = TestExactDyadic::fromDouble(info->budget);
        pw.tickOut = pw.tickOut + b;
        pw.totalOut = pw.totalOut + b;
        EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
    };
    cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
        auto& pw = *static_cast<PipeWorld*>(ud);
        if (info->conceptId == OGMR_CONCEPT_ID_NONE) return;
        const TestExactDyadic b = TestExactDyadic::fromDouble(info->budget);
        pw.tickOut = pw.tickOut + b;
        pw.totalOut = pw.totalOut + b;
        EXPECT_EQ(ogmrOutChannelContextConsume(octx, info->budget), OGMR_STATUS_OK);
    };
    cbs.diagnostic = [](void* ud, const OgmrDiagnostic*) {
        ++static_cast<PipeWorld*>(ud)->diagCount;
    };
    ScopedAdapter adp(makeAdapter(ctx, cbs));

    OgmrExecutionDesc edesc{{nullptr, 0u}, 0u, OGMR_STEP_MODE_EXACT_SUBSTEP};
    OgmrExecution exec = nullptr;
    ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);

    // Tick 1 (dt = 2.0): exact 1.5 * B emitted; sparse 2^-500 MUST remain buffered (causal cap on [1.0, 0.0]).
    ASSERT_EQ(ogmrExecutionStep(exec, 2.0, &w), OGMR_STATUS_OK);
    assertLedgerBalanced(exec);
    EXPECT_EQ(w.tickOut, TestExactDyadic::fromDouble(kHalfB) + TestExactDyadic::fromDouble(kB));
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);

    // Tick 2 (dt = 1.0): exact B emitted; remaining 0.5 * B + 2^-499 stays buffered.
    w.tickOut = TestExactDyadic::zero();
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
    assertLedgerBalanced(exec);
    EXPECT_EQ(w.tickOut, TestExactDyadic::fromDouble(kB));
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);

    // Tick 3 (dt = 1.0): emits exact 0.5 * B; the 1018-bit-separated 2^-499 sparse carry remains
    // buffered losslessly and drains cleanly on Tick 4.
    w.tickOut = TestExactDyadic::zero();
    ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
    assertLedgerBalanced(exec);
    if (ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE) {
        EXPECT_EQ(w.tickOut, TestExactDyadic::fromDouble(kHalfB));
        w.tickOut = TestExactDyadic::zero();
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(w.tickOut, TestExactDyadic::fromDouble(kTwoT));
    } else {
        EXPECT_EQ(w.tickOut, TestExactDyadic::fromDouble(kHalfB) + TestExactDyadic::fromDouble(kTwoT));
    }
    EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
    const TestExactDyadic expectedTotal =
        TestExactDyadic::fromDouble(kB) + TestExactDyadic::fromDouble(kTwoB) + TestExactDyadic::fromDouble(kTwoT);
    EXPECT_EQ(w.totalOut, expectedTotal);
    EXPECT_EQ(w.diagCount, 0u);
    EXPECT_EQ(exec->physicalHeld(0), 0.0);

    ogmrExecutionRelease(exec);
    adp = ScopedAdapter{};
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_EQ(alloc.live, 0u);
    EXPECT_EQ(alloc.violations, 0u);
}

TEST(RuntimeConformance, HighFanoutMatchGainsPermutationInvarianceAndScaling) {
    constexpr uint32_t kNumHits = 2048u;
    constexpr double kSupply = 1000.0;
    const double expectedGainSum = static_cast<double>(kNumHits) * static_cast<double>(kNumHits + 1u) * 0.5;

    std::vector<uint32_t> ascOrder(kNumHits);
    for (uint32_t i = 0u; i < kNumHits; ++i) ascOrder[i] = i;
    std::vector<uint32_t> shufOrder = ascOrder;
    std::mt19937 rng(20261227u);
    std::shuffle(shufOrder.begin(), shufOrder.end(), rng);

    auto runOrder = [&](const std::vector<uint32_t>& order,
                        std::unordered_map<std::string, double>& outBudgets,
                        double& outElapsedMs) {
        AuditAllocator alloc;
        OgmrAllocator vt = alloc.vtable();
        OgmrContextDesc cd{&vt, 4096u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        const OgmrConceptId cSrc = addConceptDesc(lb, "src", {m});
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId nIn = 0, nSrc = 0;
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dSrc{0u, cSrc, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dSrc, &nSrc), OGMR_STATUS_OK);
        OgmrChannelDesc eIn{nIn, nSrc, OGMR_EXIT_KIND_NONE, 1.0, 0.0};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eIn), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct FanoutWorld {
            OgmrConceptId cSrc;
            const std::vector<uint32_t>* order = nullptr;
            std::unordered_map<std::string, double>* budgets = nullptr;
            uint32_t diagCount = 0u;
            OgmrDiagnostic lastDiag{};
        } w{cSrc, &order, &outBudgets};

        AdapterCallbacks cbs{};
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext) {};
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ictx) {
            EXPECT_EQ(ogmrInChannelContextSupply(ictx, kSupply), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ictx), OGMR_STATUS_OK);
        };
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext octx) {
            auto& fw = *static_cast<FanoutWorld*>(ud);
            if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                const std::string tag = strFromView(info->inLocus);
                (*fw.budgets)[tag] += info->budget;
            }
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext octx) {
            auto& fw = *static_cast<FanoutWorld*>(ud);
            if (info->conceptId == fw.cSrc) {
                for (uint32_t idx : *fw.order) {
                    const std::string tag = "h_" + std::to_string(idx);
                    const double gain = static_cast<double>(idx + 1u);
                    EXPECT_EQ(ogmrOutChannelContextAddMatch(octx, bvStr(tag), gain), OGMR_STATUS_OK);
                }
                EXPECT_EQ(ogmrOutChannelContextConsume(octx, 0.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrOutChannelContextClose(octx), OGMR_STATUS_OK);
            } else if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                EXPECT_EQ(octx, nullptr);
                const std::string tag = strFromView(info->inLocus);
                (*fw.budgets)[tag] += info->budget;
            }
        };
        cbs.diagnostic = [](void* ud, const OgmrDiagnostic* d) {
            auto& fw = *static_cast<FanoutWorld*>(ud);
            ++fw.diagCount;
            fw.lastDiag = *d;
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, nullptr, &exec), OGMR_STATUS_OK);
        const auto t0 = std::chrono::steady_clock::now();
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        const auto t1 = std::chrono::steady_clock::now();
        outElapsedMs = std::chrono::duration<double, std::milli>(t1 - t0).count();

        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_FINISHED);
        EXPECT_EQ(w.diagCount, 1u);
        EXPECT_EQ(w.lastDiag.code, OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED);
        EXPECT_DOUBLE_EQ(w.lastDiag.reported, expectedGainSum);
        EXPECT_DOUBLE_EQ(w.lastDiag.clamped, 1.0);
        EXPECT_EQ(exec->physicalHeld(0), 0.0);

        ogmrExecutionRelease(exec);
        adp = ScopedAdapter{};
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_EQ(alloc.live, 0u);
        EXPECT_EQ(alloc.violations, 0u);
    };

    std::unordered_map<std::string, double> ascBudgets, shufBudgets;
    double ascMs = 0.0, shufMs = 0.0;
    ASSERT_NO_FATAL_FAILURE(runOrder(ascOrder, ascBudgets, ascMs));
    ASSERT_NO_FATAL_FAILURE(runOrder(shufOrder, shufBudgets, shufMs));

    ASSERT_EQ(ascBudgets.size(), kNumHits);
    ASSERT_EQ(shufBudgets.size(), kNumHits);
    for (uint32_t i = 0u; i < kNumHits; ++i) {
        const std::string tag = "h_" + std::to_string(i);
        ASSERT_EQ(ascBudgets.count(tag), 1u) << tag;
        ASSERT_EQ(shufBudgets.count(tag), 1u) << tag;
        EXPECT_DOUBLE_EQ(shufBudgets.at(tag), ascBudgets.at(tag)) << tag;
    }
    // Linearithmic O(k log k) scaling must stay well below the old ~500 ms quadratic runtime.
    EXPECT_LT(ascMs, 200.0);
    EXPECT_LT(shufMs, 200.0);
}

/* ========================================================================= */
/* BLOCKER-01: Tier-2 Binary64 1-ULP Projection Lean-vs-C++ Differential     */
/* ========================================================================= */

static std::pair<std::string, std::string> bin64ToExactRatStrings(double x) {
    int exp = 0;
    const double frac = std::frexp(x, &exp);
    uint64_t mant = static_cast<uint64_t>(std::ldexp(frac, 53));
    int pow2 = exp - 53;
    while (mant != 0u && (mant & 1ull) == 0ull && pow2 < 0) {
        mant >>= 1;
        ++pow2;
    }
    if (pow2 >= 0) {
        std::string num = std::to_string(mant);
        for (int i = 0; i < pow2; ++i) {
            int carry = 0;
            for (int j = static_cast<int>(num.size()) - 1; j >= 0; --j) {
                const int d = (num[static_cast<size_t>(j)] - '0') * 2 + carry;
                num[static_cast<size_t>(j)] = static_cast<char>('0' + (d % 10));
                carry = d / 10;
            }
            if (carry > 0) num.insert(num.begin(), static_cast<char>('0' + carry));
        }
        return {std::move(num), "1"};
    }
    std::string den = "1";
    for (int i = 0; i < -pow2; ++i) {
        int carry = 0;
        for (int j = static_cast<int>(den.size()) - 1; j >= 0; --j) {
            const int d = (den[static_cast<size_t>(j)] - '0') * 2 + carry;
            den[static_cast<size_t>(j)] = static_cast<char>('0' + (d % 10));
            carry = d / 10;
        }
        if (carry > 0) den.insert(den.begin(), static_cast<char>('0' + carry));
    }
    return {std::to_string(mant), std::move(den)};
}

struct ExactLeanRat {
    bool ok = false;
    bool exactBin64 = false;
    double nearest = 0.0;
    double down = 0.0;
};

static TestExactDyadic parseDecUIntExact(std::string_view dec) {
    TestExactDyadic r = TestExactDyadic::zero();
    for (size_t pos = 0u; pos < dec.size();) {
        const size_t chunk = std::min<size_t>(9u, dec.size() - pos);
        uint64_t mul = 1ull, add = 0ull;
        for (size_t i = 0u; i < chunk; ++i) {
            mul *= 10ull;
            add = add * 10ull + static_cast<uint64_t>(dec[pos + i] - '0');
        }
        uint64_t carry = add;
        for (uint64_t& w : r.limbs) {
            const uint64_t p0 = (w & 0xFFFFFFFFull) * mul + (carry & 0xFFFFFFFFull);
            const uint64_t p1 = (w >> 32u) * mul + (carry >> 32u) + (p0 >> 32u);
            w = (p0 & 0xFFFFFFFFull) | (p1 << 32u);
            carry = p1 >> 32u;
        }
        if (carry > 0ull) r.limbs.push_back(carry);
        pos += chunk;
    }
    r.exp2 = 0;
    r.normalize();
    return r;
}

// Arbitrary-precision Lean `Rat` string parser (zero decimal truncation):
// computes correctly-rounded nearest-even binary64, exact downward floor binary64,
// and whether the rational is an exact binary64 dyadic with zero remainder.
static ExactLeanRat parseLeanRatExact(std::string_view s) {
    ExactLeanRat out{};
    if (s.empty()) return out;
    const size_t slash = s.find('/');
    if (slash != std::string_view::npos && s.find('/', slash + 1u) != std::string_view::npos) {
        return out;
    }
    std::string_view ns = (slash == std::string_view::npos) ? s : s.substr(0u, slash);
    std::string_view ds = (slash == std::string_view::npos) ? std::string_view{"1"} : s.substr(slash + 1u);
    if (ns.empty() || ds.empty()) return out;
    bool neg = false;
    if (ns[0] == '-') {
        neg = true;
        ns.remove_prefix(1u);
    }
    auto allDigits = [](std::string_view x) {
        if (x.empty()) return false;
        for (char c : x) {
            if (c < '0' || c > '9') return false;
        }
        return true;
    };
    if (!allDigits(ns) || !allDigits(ds)) return out;
    while (ns.size() > 1u && ns[0] == '0') ns.remove_prefix(1u);
    while (ds.size() > 1u && ds[0] == '0') ds.remove_prefix(1u);
    if (ds == "0") return out;
    if (ns == "0") {
        out.ok = true;
        out.exactBin64 = true;
        out.nearest = 0.0;
        out.down = 0.0;
        return out;
    }

    const TestExactDyadic num = parseDecUIntExact(ns);
    const TestExactDyadic den = parseDecUIntExact(ds);
    if (den.isZero()) return out;
    if (num.isZero()) {
        out.ok = true;
        out.exactBin64 = true;
        return out;
    }

    const int64_t approxE = num.msbPos() - den.msbPos();
    if (approxE > 1026) return out;
    if (approxE < -1077) {
        out.ok = true;
        out.exactBin64 = false;
        out.nearest = 0.0;
        out.down = neg ? -std::numeric_limits<double>::denorm_min() : 0.0;
        return out;
    }

    TestExactDyadic dAlign = den;
    dAlign.exp2 += approxE;
    int64_t e = (num >= dAlign) ? approxE : (approxE - 1);
    if (e > 1023) return out;
    if (e < -1075) {
        out.ok = true;
        out.exactBin64 = false;
        out.nearest = 0.0;
        out.down = neg ? -std::numeric_limits<double>::denorm_min() : 0.0;
        return out;
    }

    const int64_t k = (e >= -1022) ? (52 - e) : 1074;
    TestExactDyadic rem = num;
    rem.exp2 += k;
    uint64_t qFloor = 0ull;
    for (int bit = (e >= -1022) ? 52 : static_cast<int>(e + 1074); bit >= 0; --bit) {
        TestExactDyadic shifted = den;
        shifted.exp2 += bit;
        if (shifted <= rem) {
            rem = rem - shifted;
            qFloor |= (1ull << static_cast<unsigned>(bit));
        }
    }

    const bool exact = rem.isZero();
    const double floorAbs = std::ldexp(static_cast<double>(qFloor), -static_cast<int>(k));
    uint64_t qNear = qFloor;
    int64_t eNear = e;
    int64_t kNear = k;
    if (!exact) {
        TestExactDyadic twoRem = rem;
        twoRem.exp2 += 1;
        const int c = TestExactDyadic::cmp(twoRem, den);
        if (c > 0 || (c == 0 && (qNear & 1ull) != 0ull)) ++qNear;
    }
    if (eNear >= -1022 && qNear == (1ull << 53u)) {
        qNear >>= 1u;
        ++eNear;
        --kNear;
        if (eNear > 1023) return out;
    }
    const double nearAbs = std::ldexp(static_cast<double>(qNear), -static_cast<int>(kNear));
    out.ok = true;
    out.exactBin64 = exact;
    out.nearest = neg ? -nearAbs : nearAbs;
    if (neg) {
        out.down = exact ? -floorAbs : -std::nextafter(floorAbs, kInf);
    } else {
        out.down = floorAbs;
    }
    return out;
}

static bool isEnvFlagEnabled(const char* name) {
#ifdef _WIN32
    char* val = nullptr;
    size_t len = 0u;
    const bool on = (_dupenv_s(&val, &len, name) == 0) && (val != nullptr) && (val[0] == '1');
    if (val) std::free(val);
    return on;
#else
    const char* val = std::getenv(name);
    return val != nullptr && val[0] == '1';
#endif
}

static bool runLeanEvalProcess(const std::string& exePath,
                               const std::string& input,
                               std::string& output) {
    output.clear();
#ifdef _WIN32
    SECURITY_ATTRIBUTES sa{sizeof(SECURITY_ATTRIBUTES), nullptr, TRUE};
    HANDLE inR = nullptr, inW = nullptr, outR = nullptr, outW = nullptr;
    if (!CreatePipe(&inR, &inW, &sa, 0u)) return false;
    if (!CreatePipe(&outR, &outW, &sa, 0u)) {
        CloseHandle(inR); CloseHandle(inW); return false;
    }
    SetHandleInformation(inW, HANDLE_FLAG_INHERIT, 0u);
    SetHandleInformation(outR, HANDLE_FLAG_INHERIT, 0u);

    STARTUPINFOA si{};
    si.cb = sizeof(si);
    si.dwFlags = STARTF_USESTDHANDLES;
    si.hStdInput = inR;
    si.hStdOutput = outW;
    si.hStdError = outW;

    PROCESS_INFORMATION pi{};
    std::string cmd = "\"" + exePath + "\" --eval";
    std::vector<char> cmdBuf(cmd.begin(), cmd.end());
    cmdBuf.push_back('\0');
    const BOOL ok = CreateProcessA(nullptr, cmdBuf.data(), nullptr, nullptr, TRUE,
                                   CREATE_NO_WINDOW, nullptr, nullptr, &si, &pi);
    CloseHandle(inR);
    CloseHandle(outW);
    if (!ok) {
        CloseHandle(inW); CloseHandle(outR); return false;
    }

    bool writeOk = true;
    std::thread writer([&]() {
        size_t off = 0u;
        while (off < input.size()) {
            DWORD written = 0u;
            const DWORD chunk = static_cast<DWORD>(std::min<size_t>(input.size() - off, 32768u));
            if (!WriteFile(inW, input.data() + off, chunk, &written, nullptr) || written == 0u) {
                writeOk = false;
                break;
            }
            off += written;
        }
        CloseHandle(inW);
    });

    char buf[4096];
    DWORD nRead = 0u;
    while (ReadFile(outR, buf, sizeof(buf), &nRead, nullptr) && nRead > 0u) {
        output.append(buf, nRead);
    }
    CloseHandle(outR);
    writer.join();

    const DWORD waitRc = WaitForSingleObject(pi.hProcess, 30000u);
    DWORD exitCode = 1u;
    if (waitRc == WAIT_OBJECT_0) (void)GetExitCodeProcess(pi.hProcess, &exitCode);
    else (void)TerminateProcess(pi.hProcess, 1u);
    CloseHandle(pi.hThread);
    CloseHandle(pi.hProcess);
    return writeOk && waitRc == WAIT_OBJECT_0 && exitCode == 0u;
#else
    int inPipe[2] = {-1, -1};
    int outPipe[2] = {-1, -1};
    if (pipe(inPipe) != 0) return false;
    if (pipe(outPipe) != 0) { close(inPipe[0]); close(inPipe[1]); return false; }
    const pid_t pid = fork();
    if (pid < 0) {
        close(inPipe[0]); close(inPipe[1]); close(outPipe[0]); close(outPipe[1]);
        return false;
    }
    if (pid == 0) {
        dup2(inPipe[0], STDIN_FILENO);
        dup2(outPipe[1], STDOUT_FILENO);
        dup2(outPipe[1], STDERR_FILENO);
        close(inPipe[0]); close(inPipe[1]); close(outPipe[0]); close(outPipe[1]);
        execl(exePath.c_str(), exePath.c_str(), "--eval", static_cast<char*>(nullptr));
        _exit(127);
    }
    close(inPipe[0]);
    close(outPipe[1]);
    bool writeOk = true;
    std::thread writer([&]() {
        size_t off = 0u;
        while (off < input.size()) {
            const ssize_t nw = write(inPipe[1], input.data() + off, input.size() - off);
            if (nw <= 0) { writeOk = false; break; }
            off += static_cast<size_t>(nw);
        }
        close(inPipe[1]);
    });
    char buf[4096];
    for (;;) {
        const ssize_t nr = read(outPipe[0], buf, sizeof(buf));
        if (nr <= 0) break;
        output.append(buf, static_cast<size_t>(nr));
    }
    close(outPipe[0]);
    writer.join();
    int st = 0;
    const bool waited = (waitpid(pid, &st, 0) == pid);
    return writeOk && waited && WIFEXITED(st) && WEXITSTATUS(st) == 0;
#endif
}

TEST(RuntimeConformance, ExitWeightOneUlpProjectionMatchesLeanOracle) {
    std::string exePath;
#ifndef OGMR_VERIFY_EXE_PATH
    if (isEnvFlagEnabled("OGMR_REQUIRE_ORACLE")) {
        FAIL() << "OGMR_REQUIRE_ORACLE=1 but OGMR_VERIFY_EXE_PATH is undefined";
    }
    GTEST_SKIP() << "ogmr_verify not available";
#else
    exePath = OGMR_VERIFY_EXE_PATH;
    if (!std::filesystem::exists(exePath)) {
        if (isEnvFlagEnabled("OGMR_REQUIRE_ORACLE")) {
            FAIL() << "OGMR_REQUIRE_ORACLE=1 but oracle missing at " << exePath;
        }
        GTEST_SKIP() << "ogmr_verify not available at " << exePath;
    }
#endif

    struct ProjectionCase {
        std::string id;
        bool isSelfLoop = false;
        bool expectReject = false;
        uint32_t maxAct = 64u;
        std::vector<double> weights;
    };

    const std::vector<ProjectionCase> cases = {
        {"two_parallel_1_and_ulp", false, false, 64u, {1.0, std::ldexp(1.0, -52)}},
        {"self_loop_01_09_rule4",  true,  false, 32u, {0.1, 0.9}},
        {"decimal_01_01_08",       false, false, 64u, {0.1, 0.1, 0.8}},
        {"decimal_10x01",          false, false, 64u, std::vector<double>(10u, 0.1)},
        {"overflow_1_and_3ulp",    false, true,  64u, {1.0, std::ldexp(3.0, -52)}}
    };

    constexpr double kEps = 1e-9;
    const auto [epsN, epsD] = bin64ToExactRatStrings(kEps);

    std::ostringstream batch;
    for (const auto& tc : cases) {
        batch << "CASE " << tc.id << "\n";
        if (tc.isSelfLoop) {
            batch << "LEX 1 0\n";
            batch << "GRAPH 2\n";
            batch << "NODE 0 -1 0 1 0 1\n";
            batch << "NODE 0 -1 0 1 0 1\n";
            batch << "EDGE 0 1 -1 1 1 INF\n";
            for (double w : tc.weights) {
                const auto [wN, wD] = bin64ToExactRatStrings(w);
                batch << "EDGE 1 1 -1 " << wN << " " << wD << " INF\n";
            }
        } else {
            const size_t nC = tc.weights.size();
            batch << "LEX 1 " << nC << "\n";
            for (size_t i = 0u; i < nC; ++i) batch << "CONCEPT 1 0 0\n";
            batch << "GRAPH " << (nC + 1u) << "\n";
            batch << "NODE 0 -1 0 1 0 1\n";
            for (size_t i = 0u; i < nC; ++i) batch << "NODE 0 " << i << " 0 1 0 1\n";
            for (size_t i = 0u; i < nC; ++i) {
                const auto [wN, wD] = bin64ToExactRatStrings(tc.weights[i]);
                batch << "EDGE 0 " << (i + 1u) << " -1 " << wN << " " << wD << " INF\n";
            }
        }
        batch << "CFG 1 " << tc.maxAct << " " << epsN << " " << epsD << "\n";
        batch << "IN_RULE 1 1 0 INF 0 1 -1 -1\n";
        batch << "OUT_RULE -1 INF 0 1 1 1 0 0 0 1 -1 -1\n";
        batch << "STEP 1 1\n";
        batch << "END\n";
    }

    std::string leanRaw;
    ASSERT_TRUE(runLeanEvalProcess(exePath, batch.str(), leanRaw))
        << "Lean oracle process failed: " << exePath;

    struct LeanParsed {
        std::string kind;
        uint32_t status = 99u;
        uint32_t opens = 0u, steps = 0u, closes = 0u, diags = 0u;
        uint32_t d[5] = {0u, 0u, 0u, 0u, 0u};
        ExactLeanRat inflow{}, absorbed{}, unhandled{}, held{}, cancelled{};
        std::vector<std::string> trace;
    };

    std::unordered_map<std::string, LeanParsed> leanById;
    {
        std::istringstream iss(leanRaw);
        std::string line;
        while (std::getline(iss, line)) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.rfind("RES ", 0u) != 0u) continue;
            std::istringstream ls(line);
            std::string tag, id, kind;
            ls >> tag >> id >> kind;
            LeanParsed lp;
            lp.kind = kind;
            if (kind == "OK") {
                std::string tok;
                while (ls >> tok) {
                    if (tok == "|") continue;
                    const size_t eq = tok.find('=');
                    if (eq != std::string::npos) {
                        const std::string k = tok.substr(0u, eq);
                        const std::string v = tok.substr(eq + 1u);
                        if (k == "status") lp.status = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "opens") lp.opens = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "steps") lp.steps = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "closes") lp.closes = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "diags") lp.diags = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d0") lp.d[0] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d1") lp.d[1] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d2") lp.d[2] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d3") lp.d[3] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d4") lp.d[4] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "trace" && v != "-") {
                            size_t pos = 0u;
                            while (pos < v.size()) {
                                const size_t sc = v.find(';', pos);
                                if (sc == std::string::npos) {
                                    lp.trace.push_back(v.substr(pos));
                                    break;
                                }
                                lp.trace.push_back(v.substr(pos, sc - pos));
                                pos = sc + 1u;
                            }
                        }
                    } else if (tok.rfind("m0:", 0u) == 0u) {
                        std::string cols = tok.substr(3u);
                        std::vector<std::string> parts;
                        size_t pos = 0u;
                        while (pos <= cols.size()) {
                            const size_t cm = cols.find(',', pos);
                            if (cm == std::string::npos) {
                                parts.push_back(cols.substr(pos));
                                break;
                            }
                            parts.push_back(cols.substr(pos, cm - pos));
                            pos = cm + 1u;
                        }
                        ASSERT_EQ(parts.size(), 7u) << line;
                        lp.inflow    = parseLeanRatExact(parts[0]);
                        lp.absorbed  = parseLeanRatExact(parts[3]);
                        lp.unhandled = parseLeanRatExact(parts[4]);
                        lp.held      = parseLeanRatExact(parts[5]);
                        lp.cancelled = parseLeanRatExact(parts[6]);
                        ASSERT_TRUE(lp.inflow.ok && lp.absorbed.ok && lp.unhandled.ok && lp.held.ok && lp.cancelled.ok) << line;
                    }
                }
            }
            leanById.emplace(id, std::move(lp));
        }
    }

    for (const auto& tc : cases) {
        SCOPED_TRACE(tc.id);
        ASSERT_EQ(leanById.count(tc.id), 1u) << "Missing Lean result for " << tc.id << "\nRaw:\n" << leanRaw;
        const LeanParsed& L = leanById.at(tc.id);

        AuditAllocator alloc;
        OgmrAllocator vt = alloc.vtable();
        OgmrContextDesc cd{&vt, tc.maxAct, kEps};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m0 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
        std::vector<OgmrConceptId> cIds;
        if (!tc.isSelfLoop) {
            cIds.resize(tc.weights.size(), 0u);
            for (size_t i = 0u; i < tc.weights.size(); ++i) {
                const std::string nm = "c" + std::to_string(i);
                OgmrConceptDesc cdesc{sv(nm.c_str()), 1u, 0u, &m0, nullptr};
                ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &cIds[i]), OGMR_STATUS_OK);
            }
        }
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dInt{m0, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        if (tc.isSelfLoop) {
            OgmrNodeId nIn = 0, nLoop = 0;
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt, &nLoop), OGMR_STATUS_OK);
            OgmrChannelDesc eIn{nIn, nLoop, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eIn), OGMR_STATUS_OK);
            for (double w : tc.weights) {
                OgmrChannelDesc eLoop{nLoop, nLoop, OGMR_EXIT_KIND_NONE, w, kInf};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &eLoop), OGMR_STATUS_OK);
            }
        } else {
            OgmrNodeId nIn = 0;
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt, &nIn), OGMR_STATUS_OK);
            for (size_t i = 0u; i < tc.weights.size(); ++i) {
                OgmrNodeDesc dC{m0, cIds[i], 0.0, 0.0, 0u, nullptr};
                OgmrNodeId nOut = 0;
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dC, &nOut), OGMR_STATUS_OK);
                OgmrChannelDesc e{nIn, nOut, OGMR_EXIT_KIND_NONE, tc.weights[i], kInf};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
            }
        }

        OgmrGraph g = nullptr;
        const OgmrStatus buildSt = ogmrGraphBuilderBuild(pb, &g);

        if (tc.expectReject) {
            EXPECT_EQ(L.kind, "ERR_GRAPH");
            EXPECT_EQ(buildSt, OGMR_STATUS_VALIDATION_FAILED);
            EXPECT_EQ(g, nullptr);
            OgmrValidationError verr{};
            ASSERT_EQ(ogmrGraphBuilderGetLastError(pb, &verr), OGMR_STATUS_OK);
            EXPECT_EQ(verr.code, OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW);
            EXPECT_EQ(verr.nodeId, 1u);
            EXPECT_GT(verr.value, 1.0);
            ogmrGraphBuilderRelease(pb);
            ogmrLexiconRelease(lex);
            ogmrContextRelease(ctx);
            EXPECT_EQ(alloc.live, 0u);
            EXPECT_EQ(alloc.violations, 0u);
            continue;
        }

        ASSERT_EQ(L.kind, "OK");
        ASSERT_EQ(buildSt, OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct NativeTraceEv {
            std::string tag; // OI, SI, CI, OO, SP, SS, CO, D
            uint32_t ord = 0u;
            int32_t conceptIdx = -1;
            double budget = 0.0;
            uint32_t diagCode = 0u;
        };
        struct DiffWorld {
            const std::vector<OgmrConceptId>* cIds = nullptr;
            std::unordered_map<OgmrChannelId, uint32_t> ordMap;
            uint32_t nextOrd = 0u;
            uint32_t opens = 0u, steps = 0u, closes = 0u, diags = 0u;
            uint32_t d[5] = {0u, 0u, 0u, 0u, 0u};
            std::vector<NativeTraceEv> events;

            uint32_t ordOf(OgmrChannelId cid) {
                auto it = ordMap.find(cid);
                if (it != ordMap.end()) return it->second;
                const uint32_t o = nextOrd++;
                ordMap.emplace(cid, o);
                return o;
            }
            int32_t conceptIdxOf(OgmrConceptId cid) const {
                if (cid == OGMR_CONCEPT_ID_NONE) return -1;
                for (size_t i = 0u; i < cIds->size(); ++i) {
                    if ((*cIds)[i] == cid) return static_cast<int32_t>(i);
                }
                return -2;
            }
        } w{&cIds};

        AdapterCallbacks cbs{};
        cbs.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext) {
            auto& dw = *static_cast<DiffWorld*>(ud);
            ++dw.opens;
            dw.events.push_back({"OI", dw.ordOf(info->channelId), -1, 0.0, 0u});
        };
        cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
            auto& dw = *static_cast<DiffWorld*>(ud);
            ++dw.steps;
            dw.events.push_back({"SI", dw.ordOf(info->channelId), -1, info->budget, 0u});
            EXPECT_EQ(ogmrInChannelContextSupply(ic, 1.0), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
        };
        cbs.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
            auto& dw = *static_cast<DiffWorld*>(ud);
            ++dw.closes;
            dw.events.push_back({"CI", dw.ordOf(info->channelId), -1, 0.0, 0u});
        };
        cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
            auto& dw = *static_cast<DiffWorld*>(ud);
            ++dw.opens;
            dw.events.push_back({"OO", dw.ordOf(info->channelId), dw.conceptIdxOf(info->conceptId), 0.0, 0u});
        };
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext oc) {
            auto& dw = *static_cast<DiffWorld*>(ud);
            ++dw.steps;
            dw.events.push_back({"SP", dw.ordOf(info->channelId), dw.conceptIdxOf(info->conceptId), info->budget, 0u});
            if (oc) EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
            auto& dw = *static_cast<DiffWorld*>(ud);
            ++dw.steps;
            dw.events.push_back({"SS", dw.ordOf(info->channelId), dw.conceptIdxOf(info->conceptId), info->budget, 0u});
            if (oc) EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
        };
        cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
            auto& dw = *static_cast<DiffWorld*>(ud);
            ++dw.closes;
            dw.events.push_back({"CO", dw.ordOf(info->channelId), dw.conceptIdxOf(info->conceptId), 0.0, 0u});
        };
        cbs.diagnostic = [](void* ud, const OgmrDiagnostic* d) {
            auto& dw = *static_cast<DiffWorld*>(ud);
            ++dw.diags;
            const uint32_t c = static_cast<uint32_t>(d->code);
            if (c >= 1u && c <= 5u) ++dw.d[c - 1u];
            dw.events.push_back({"D", 0u, -1, 0.0, c});
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        const uint32_t initLoc = 0u;
        OgmrExecutionDesc edesc{OgmrBytesView{&initLoc, sizeof(initLoc)}, 0ull, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);

        const uint32_t nativeStatus =
            (ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_FINISHED) ? 0u
            : (ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE ? 1u : 2u);
        EXPECT_EQ(nativeStatus, L.status);
        EXPECT_EQ(w.opens, L.opens);
        EXPECT_EQ(w.steps, L.steps);
        EXPECT_EQ(w.closes, L.closes);
        EXPECT_EQ(w.diags, L.diags);
        for (int k = 0; k < 5; ++k) EXPECT_EQ(w.d[k], L.d[k]) << "diag slot " << k;

        if (tc.isSelfLoop) {
            EXPECT_EQ(nativeStatus, 1u);
            EXPECT_EQ(w.d[4], 1u);
            EXPECT_EQ(L.d[4], 1u);
        } else {
            EXPECT_EQ(nativeStatus, 0u);
            EXPECT_EQ(w.diags, 0u);
        }

        auto expectBitExact = [](double actual, double expected, const char* label) {
            EXPECT_EQ(std::bit_cast<uint64_t>(actual), std::bit_cast<uint64_t>(expected))
                << label << " actual=" << actual << " expected=" << expected;
        };

        // Ledger parity between C++23 and Lean 4:
        // - Acyclic projected cases produce exact binary64 dyadics -> bit-exact (0 ULP) equality.
        // - 32-step self-loop produces a ~520-digit non-dyadic rational in Lean -> compare exact
        //   arbitrary-precision Lean Rat (zero truncation) against C++ 159-bit ScaledPos state
        //   with downward binary64 ABI quantization (<= 4 ULPs, strictly non-creating).
        ASSERT_TRUE(L.inflow.exactBin64 && L.cancelled.exactBin64);
        expectBitExact(exec->ledger[0].inflow.toDoubleNearest(), L.inflow.nearest, "inflow");
        expectBitExact(exec->ledger[0].cancelled.toDoubleNearest(), L.cancelled.nearest, "cancelled");
        if (!tc.isSelfLoop) {
            // Every individual projected weight & unhandled remainder is exact binary64;
            // sum `absorbed` (e.g. `1 - 2^-54` on [0.1, 0.1, 0.8]) may have 54 bits, where
            // C++ 159-bit ScaledPos matches BOTH exact `nearest` and exact `down` bit-for-bit!
            ASSERT_TRUE(L.unhandled.exactBin64 && L.held.exactBin64);
            expectBitExact(exec->ledger[0].absorbed.toDoubleNearest(), L.absorbed.nearest, "absorbed.nearest");
            expectBitExact(exec->ledger[0].absorbed.toDoubleDown(),    L.absorbed.down,    "absorbed.down");
            expectBitExact(exec->ledger[0].unhandled.toDoubleNearest(), L.unhandled.nearest, "unhandled");
            expectBitExact(exec->physicalHeld(0u), L.held.nearest, "held");
        } else {
            ASSERT_TRUE(L.absorbed.exactBin64);
            expectBitExact(exec->ledger[0].absorbed.toDoubleNearest(), L.absorbed.nearest, "absorbed");
            const double cppUnh = exec->ledger[0].unhandled.toDoubleNearest();
            const double cppHeld = exec->physicalHeld(0u);
            const uint64_t unhUlpDiff = (std::bit_cast<uint64_t>(cppUnh) >= std::bit_cast<uint64_t>(L.unhandled.nearest))
                ? (std::bit_cast<uint64_t>(cppUnh) - std::bit_cast<uint64_t>(L.unhandled.nearest))
                : (std::bit_cast<uint64_t>(L.unhandled.nearest) - std::bit_cast<uint64_t>(cppUnh));
            const uint64_t heldUlpDiff = (std::bit_cast<uint64_t>(cppHeld) >= std::bit_cast<uint64_t>(L.held.nearest))
                ? (std::bit_cast<uint64_t>(cppHeld) - std::bit_cast<uint64_t>(L.held.nearest))
                : (std::bit_cast<uint64_t>(L.held.nearest) - std::bit_cast<uint64_t>(cppHeld));
            EXPECT_LE(unhUlpDiff, 4ull) << "cppUnh=" << cppUnh << " leanUnh=" << L.unhandled.nearest;
            EXPECT_LE(heldUlpDiff, 4ull) << "cppHeld=" << cppHeld << " leanHeld=" << L.held.nearest;
        }

        // Exact per-event trace parity (event tag, channel ordinal, concept index, and budget).
        ASSERT_EQ(w.events.size(), L.trace.size());
        for (size_t i = 0u; i < w.events.size(); ++i) {
            const auto& ne = w.events[i];
            const std::string& lt = L.trace[i];
            std::vector<std::string> toks;
            size_t pos = 0u;
            while (pos <= lt.size()) {
                const size_t col = lt.find(':', pos);
                if (col == std::string::npos) { toks.push_back(lt.substr(pos)); break; }
                toks.push_back(lt.substr(pos, col - pos));
                pos = col + 1u;
            }
            ASSERT_FALSE(toks.empty());
            EXPECT_EQ(ne.tag, toks[0]) << "event #" << i;
            if (ne.tag == "D") {
                ASSERT_GE(toks.size(), 2u);
                EXPECT_EQ(ne.diagCode, static_cast<uint32_t>(std::stoul(toks[1]))) << "event #" << i;
            } else {
                ASSERT_GE(toks.size(), 2u);
                EXPECT_EQ(ne.ord, static_cast<uint32_t>(std::stoul(toks[1]))) << "event #" << i;
                if (ne.tag == "SS" && toks.size() >= 7u) {
                    EXPECT_EQ(ne.conceptIdx, std::stoi(toks[4])) << "event #" << i;
                    const ExactLeanRat leanBudget = parseLeanRatExact(toks[6]);
                    ASSERT_TRUE(leanBudget.ok) << "event #" << i << " raw=" << toks[6];
                    if (!tc.isSelfLoop) {
                        // Acyclic projected budgets are exact binary64 dyadics: assert bit-exact
                        // equality (0 ULP slack) against both Lean oracle and canonical water-fill.
                        ASSERT_TRUE(leanBudget.exactBin64) << "event #" << i << " raw=" << toks[6];
                        EXPECT_EQ(std::bit_cast<uint64_t>(ne.budget),
                                  std::bit_cast<uint64_t>(leanBudget.nearest))
                            << "event #" << i << " raw=" << toks[6];
                        if (tc.id == "two_parallel_1_and_ulp") {
                            const double expW = (ne.conceptIdx == 0)
                                ? (1.0 - std::ldexp(1.0, -52))
                                : std::ldexp(1.0, -52);
                            EXPECT_EQ(std::bit_cast<uint64_t>(ne.budget), std::bit_cast<uint64_t>(expW));
                        } else if (tc.id == "decimal_01_01_08") {
                            const double expW = (ne.conceptIdx == 0 || ne.conceptIdx == 1) ? 0.1
                                : (ne.conceptIdx == 2 ? std::nextafter(0.8, 0.0) : std::ldexp(1.0, -54));
                            EXPECT_EQ(std::bit_cast<uint64_t>(ne.budget), std::bit_cast<uint64_t>(expW));
                        } else if (tc.id == "decimal_10x01") {
                            const double expW = (ne.conceptIdx >= 0 && ne.conceptIdx < 4)
                                ? std::nextafter(0.1, 0.0) : 0.1;
                            EXPECT_EQ(std::bit_cast<uint64_t>(ne.budget), std::bit_cast<uint64_t>(expW));
                        }
                    } else {
                        // Self-loop unhandled dissipation is a non-dyadic exact rational quantized
                        // downward at the C++ binary64 ABI boundary (strictly <= exact Lean Rat).
                        EXPECT_LE(ne.budget, leanBudget.down)
                            << "event #" << i << " ne=" << ne.budget << " leanDown=" << leanBudget.down
                            << " raw=" << toks[6];
                        const uint64_t ulpDiff =
                            (std::bit_cast<uint64_t>(leanBudget.down) >= std::bit_cast<uint64_t>(ne.budget))
                                ? (std::bit_cast<uint64_t>(leanBudget.down) - std::bit_cast<uint64_t>(ne.budget))
                                : (std::bit_cast<uint64_t>(ne.budget) - std::bit_cast<uint64_t>(leanBudget.down));
                        EXPECT_LE(ulpDiff, 4ull)
                            << "event #" << i << " ne=" << ne.budget << " leanDown=" << leanBudget.down;
                    }
                }
            }
        }

        ogmrExecutionRelease(exec);
        adp = ScopedAdapter{};
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_EQ(alloc.live, 0u);
        EXPECT_EQ(alloc.violations, 0u);
    }
}

/* ========================================================================= */
/* cancelResidual 4-Pass Canonical Drain Lean-vs-C++ Differential Suite      */
/* ========================================================================= */

TEST(RuntimeConformance, CancelResidualFourPassCanonicalDrainMatchesLeanOracle) {
    std::string exePath;
#ifndef OGMR_VERIFY_EXE_PATH
    if (isEnvFlagEnabled("OGMR_REQUIRE_ORACLE")) {
        FAIL() << "OGMR_REQUIRE_ORACLE=1 but OGMR_VERIFY_EXE_PATH is undefined";
    }
    GTEST_SKIP() << "ogmr_verify not available";
#else
    exePath = OGMR_VERIFY_EXE_PATH;
    if (!std::filesystem::exists(exePath)) {
        if (isEnvFlagEnabled("OGMR_REQUIRE_ORACLE")) {
            FAIL() << "OGMR_REQUIRE_ORACLE=1 but oracle missing at " << exePath;
        }
        GTEST_SKIP() << "ogmr_verify not available at " << exePath;
    }
#endif

    enum class DrainScenario {
        PassAOutChannel,
        PassBLifAcc,
        PassCPipeBuf,
        PassDActivationLimit,
        MultiPassABC
    };
    struct CaseSpec {
        std::string id;
        DrainScenario kind;
        uint32_t nM = 1u;
        uint32_t maxAct = 64u;
        uint64_t sourceTag = 0ull;
    };

    const std::vector<CaseSpec> specs = {
        {"pass_a_out_channel_custom_locus",       DrainScenario::PassAOutChannel,      1u, 64u, 0x1111222233334444ull},
        {"pass_b_lif_accumulator",                DrainScenario::PassBLifAcc,          1u, 64u, 0x2222333344445555ull},
        {"pass_c_internal_pipe_buf",              DrainScenario::PassCPipeBuf,         1u, 64u, 0x3333444455556666ull},
        {"pass_d_activation_limit_pending_token", DrainScenario::PassDActivationLimit, 1u,  2u, 0x4444555566667777ull},
        {"multi_pass_abc_combined",               DrainScenario::MultiPassABC,         3u, 64u, 0x5555666677778888ull}
    };

    constexpr double kEps = 1e-9;
    const auto [epsN, epsD] = bin64ToExactRatStrings(kEps);

    std::ostringstream batch;
    for (const auto& sp : specs) {
        batch << "CASE " << sp.id << "\n";
        switch (sp.kind) {
            case DrainScenario::PassAOutChannel:
                batch << "LEX 1 1\n"
                      << "CONCEPT 1 0 0\n"
                      << "GRAPH 2\n"
                      << "NODE 0 -1 0 1 0 1\n"
                      << "NODE 0 0 0 1 0 1\n"
                      << "EDGE 0 1 -1 1 1 INF\n"
                      << "CFG 1 " << sp.maxAct << " " << epsN << " " << epsD << "\n"
                      << "IN_RULE 50 1 0 INF 0 1 -1 11\n"
                      << "OUT_RULE 0 10 1 0 1 1 1 0 0 0 1 -1 77\n"
                      << "STEP 1 1\n"
                      << "CANCEL\n"
                      << "END\n";
                break;
            case DrainScenario::PassBLifAcc:
                batch << "LEX 1 1\n"
                      << "CONCEPT 1 0 0\n"
                      << "GRAPH 3\n"
                      << "NODE 0 -1 0 1 0 1\n"
                      << "NODE 0 -1 10 1 0 1\n"
                      << "NODE 0 0 0 1 0 1\n"
                      << "EDGE 0 1 -1 1 1 INF\n"
                      << "EDGE 1 2 -1 1 1 INF\n"
                      << "CFG 1 " << sp.maxAct << " " << epsN << " " << epsD << "\n"
                      << "IN_RULE 6 1 0 INF 0 0 -1 22\n"
                      << "OUT_RULE 0 INF 0 1 1 1 0 0 0 1 -1 -1\n"
                      << "STEP 1 1\n"
                      << "CANCEL\n"
                      << "END\n";
                break;
            case DrainScenario::PassCPipeBuf:
                batch << "LEX 1 1\n"
                      << "CONCEPT 1 0 0\n"
                      << "GRAPH 3\n"
                      << "NODE 0 -1 0 1 0 1\n"
                      << "NODE 0 -1 0 1 0 1\n"
                      << "NODE 0 0 0 1 0 1\n"
                      << "EDGE 0 1 -1 1 1 INF\n"
                      << "EDGE 1 2 -1 1 1 4 1\n"
                      << "CFG 1 " << sp.maxAct << " " << epsN << " " << epsD << "\n"
                      << "IN_RULE 10 1 0 INF 0 1 -1 33\n"
                      << "OUT_RULE 0 INF 0 1 1 1 0 0 0 1 -1 -1\n"
                      << "STEP 1 1\n"
                      << "CANCEL\n"
                      << "END\n";
                break;
            case DrainScenario::PassDActivationLimit:
                batch << "LEX 1 0\n"
                      << "GRAPH 3\n"
                      << "NODE 0 -1 0 1 0 1\n"
                      << "NODE 0 -1 0 1 0 1\n"
                      << "NODE 0 -1 0 1 0 1\n"
                      << "EDGE 0 1 -1 1 1 INF\n"
                      << "EDGE 1 2 -1 1 2 INF\n"
                      << "EDGE 2 1 -1 1 2 INF\n"
                      << "CFG 1 " << sp.maxAct << " " << epsN << " " << epsD << "\n"
                      << "IN_RULE 8 1 0 INF 0 1 -1 44\n"
                      << "STEP 1 1\n"
                      << "CANCEL\n"
                      << "END\n";
                break;
            case DrainScenario::MultiPassABC:
                batch << "LEX 3 2\n"
                      << "CONCEPT 1 0 0\n"
                      << "CONCEPT 1 2 0\n"
                      << "CONV 0 1 1 1 0 1\n"
                      << "CONV 0 2 1 1 0 1\n"
                      << "GRAPH 5\n"
                      << "NODE 0 -1 0 1 0 1\n"   // 0: IN (m0)
                      << "NODE 0 0 0 1 0 1\n"    // 1: OUT(c0, m0) -> Pass A holds 10.0 @ loc 101
                      << "NODE 1 -1 20 1 0 1\n"  // 2: LIF(m1, theta=20) -> Pass B holds 7.5 @ loc 55
                      << "NODE 2 -1 0 1 0 1\n"   // 3: Router(m2) -> pipe B=2.5 holds 5.0 @ loc 55
                      << "NODE 2 1 0 1 0 1\n"    // 4: OUT(c1, m2) consumes 2.5
                      << "EDGE 0 1 -1 1 2 INF\n"
                      << "EDGE 0 2 -1 1 4 INF\n"
                      << "EDGE 0 3 -1 1 4 INF\n"
                      << "EDGE 3 4 -1 1 1 5 2\n"
                      << "CFG 1 " << sp.maxAct << " " << epsN << " " << epsD << "\n"
                      << "IN_RULE 30 1 0 INF 0 1 -1 55\n"
                      << "OUT_RULE 0 5 1 0 1 1 1 0 0 0 1 -1 101\n"
                      << "OUT_RULE 1 INF 0 1 1 1 0 0 0 1 -1 -1\n"
                      << "STEP 1 1\n"
                      << "CANCEL\n"
                      << "END\n";
                break;
        }
    }

    std::string leanRaw;
    ASSERT_TRUE(runLeanEvalProcess(exePath, batch.str(), leanRaw))
        << "Lean oracle process failed: " << exePath;

    struct LeanRow7 {
        ExactLeanRat inflow{}, convIn{}, convOut{}, absorbed{}, unhandled{}, held{}, cancelled{};
    };
    struct LeanDrainRes {
        std::string kind;
        uint32_t status = 99u, opens = 0u, steps = 0u, closes = 0u, diags = 0u;
        uint32_t d[5] = {0u, 0u, 0u, 0u, 0u};
        std::vector<std::string> trace;
        std::vector<LeanRow7> measures;
    };

    std::unordered_map<std::string, LeanDrainRes> leanMap;
    {
        std::istringstream iss(leanRaw);
        std::string line;
        while (std::getline(iss, line)) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.rfind("RES ", 0u) != 0u) continue;
            std::istringstream ls(line);
            std::string tag, id, kind;
            ls >> tag >> id >> kind;
            LeanDrainRes lr;
            lr.kind = kind;
            if (kind == "OK") {
                std::string tok;
                while (ls >> tok) {
                    if (tok == "|") continue;
                    const size_t eq = tok.find('=');
                    if (eq != std::string::npos) {
                        const std::string k = tok.substr(0u, eq);
                        const std::string v = tok.substr(eq + 1u);
                        if (k == "status") lr.status = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "opens") lr.opens = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "steps") lr.steps = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "closes") lr.closes = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "diags") lr.diags = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d0") lr.d[0] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d1") lr.d[1] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d2") lr.d[2] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d3") lr.d[3] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "d4") lr.d[4] = static_cast<uint32_t>(std::stoul(v));
                        else if (k == "trace" && v != "-") {
                            size_t pos = 0u;
                            while (pos < v.size()) {
                                const size_t sc = v.find(';', pos);
                                if (sc == std::string::npos) { lr.trace.push_back(v.substr(pos)); break; }
                                lr.trace.push_back(v.substr(pos, sc - pos));
                                pos = sc + 1u;
                            }
                        }
                    } else if (!tok.empty() && tok[0] == 'm') {
                        const size_t colon = tok.find(':');
                        ASSERT_NE(colon, std::string::npos) << line;
                        std::string cols = tok.substr(colon + 1u);
                        std::vector<std::string> parts;
                        size_t pos = 0u;
                        while (pos <= cols.size()) {
                            const size_t cm = cols.find(',', pos);
                            if (cm == std::string::npos) { parts.push_back(cols.substr(pos)); break; }
                            parts.push_back(cols.substr(pos, cm - pos));
                            pos = cm + 1u;
                        }
                        ASSERT_EQ(parts.size(), 7u) << line;
                        LeanRow7 row{};
                        row.inflow    = parseLeanRatExact(parts[0]);
                        row.convIn    = parseLeanRatExact(parts[1]);
                        row.convOut   = parseLeanRatExact(parts[2]);
                        row.absorbed  = parseLeanRatExact(parts[3]);
                        row.unhandled = parseLeanRatExact(parts[4]);
                        row.held      = parseLeanRatExact(parts[5]);
                        row.cancelled = parseLeanRatExact(parts[6]);
                        ASSERT_TRUE(row.inflow.ok && row.convIn.ok && row.convOut.ok &&
                                    row.absorbed.ok && row.unhandled.ok && row.held.ok && row.cancelled.ok) << line;
                        lr.measures.push_back(row);
                    }
                }
            }
            leanMap.emplace(id, std::move(lr));
        }
    }

    for (const auto& sp : specs) {
        SCOPED_TRACE(sp.id);
        ASSERT_EQ(leanMap.count(sp.id), 1u) << "Missing Lean result\nRaw:\n" << leanRaw;
        const LeanDrainRes& L = leanMap.at(sp.id);
        ASSERT_EQ(L.kind, "OK");
        ASSERT_EQ(L.status, 2u);
        ASSERT_EQ(L.measures.size(), sp.nM);

        AuditAllocator alloc;
        OgmrAllocator vt = alloc.vtable();
        OgmrContextDesc cd{&vt, sp.maxAct, kEps};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        std::vector<OgmrMeasureId> mIds(sp.nM, 0u);
        for (uint32_t mi = 0u; mi < sp.nM; ++mi) {
            const std::string nm = "m" + std::to_string(mi);
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv(nm.c_str()), &mIds[mi]), OGMR_STATUS_OK);
        }
        std::vector<OgmrConceptId> cIds;
        if (sp.kind == DrainScenario::MultiPassABC) {
            cIds.resize(2u, 0u);
            OgmrConceptDesc c0d{sv("c0"), 1u, 0u, &mIds[0], nullptr};
            OgmrConceptDesc c1d{sv("c1"), 1u, 0u, &mIds[2], nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &c0d, &cIds[0]), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &c1d, &cIds[1]), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mIds[0], mIds[1], 1.0, 0.0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, mIds[0], mIds[2], 1.0, 0.0), OGMR_STATUS_OK);
        } else if (sp.kind != DrainScenario::PassDActivationLimit) {
            cIds.resize(1u, 0u);
            OgmrConceptDesc c0d{sv("c0"), 1u, 0u, &mIds[0], nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &c0d, &cIds[0]), OGMR_STATUS_OK);
        }
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dInt0{mIds[0], OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        double inSup = 0.0;
        uint32_t inLocTag = 0u;
        bool closeInOnStep = true;
        double outC0Bw = kInf;
        uint32_t outC0LocTag = 0u;

        switch (sp.kind) {
            case DrainScenario::PassAOutChannel: {
                OgmrNodeId n0 = 0, n1 = 0;
                OgmrNodeDesc dOut{mIds[0], cIds[0], 0.0, 0.0, 0u, nullptr};
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt0, &n0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &n1), OGMR_STATUS_OK);
                OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
                inSup = 50.0; inLocTag = 11u; outC0Bw = 10.0; outC0LocTag = 77u;
                break;
            }
            case DrainScenario::PassBLifAcc: {
                OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
                OgmrNodeDesc dLif{mIds[0], OGMR_CONCEPT_ID_NONE, 10.0, 0.0, 0u, nullptr};
                OgmrNodeDesc dOut{mIds[0], cIds[0], 0.0, 0.0, 0u, nullptr};
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt0, &n0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dLif, &n1), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &n2), OGMR_STATUS_OK);
                OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
                inSup = 6.0; inLocTag = 22u; closeInOnStep = false;
                break;
            }
            case DrainScenario::PassCPipeBuf: {
                OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
                OgmrNodeDesc dOut{mIds[0], cIds[0], 0.0, 0.0, 0u, nullptr};
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt0, &n0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt0, &n1), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &n2), OGMR_STATUS_OK);
                OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 1.0, 4.0};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
                inSup = 10.0; inLocTag = 33u;
                break;
            }
            case DrainScenario::PassDActivationLimit: {
                OgmrNodeId n0 = 0, n1 = 0, n2 = 0;
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt0, &n0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt0, &n1), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt0, &n2), OGMR_STATUS_OK);
                OgmrChannelDesc e0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                OgmrChannelDesc e1{n1, n2, OGMR_EXIT_KIND_NONE, 0.5, kInf};
                OgmrChannelDesc e2{n2, n1, OGMR_EXIT_KIND_NONE, 0.5, kInf};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
                inSup = 8.0; inLocTag = 44u;
                break;
            }
            case DrainScenario::MultiPassABC: {
                OgmrNodeId n0 = 0, n1 = 0, n2 = 0, n3 = 0, n4 = 0;
                OgmrNodeDesc dOut0{mIds[0], cIds[0], 0.0, 0.0, 0u, nullptr};
                OgmrNodeDesc dLif1{mIds[1], OGMR_CONCEPT_ID_NONE, 20.0, 0.0, 0u, nullptr};
                OgmrNodeDesc dInt2{mIds[2], OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
                OgmrNodeDesc dOut2{mIds[2], cIds[1], 0.0, 0.0, 0u, nullptr};
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt0, &n0), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut0, &n1), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dLif1, &n2), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dInt2, &n3), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut2, &n4), OGMR_STATUS_OK);
                OgmrChannelDesc e01{n0, n1, OGMR_EXIT_KIND_NONE, 0.5, kInf};
                OgmrChannelDesc e02{n0, n2, OGMR_EXIT_KIND_NONE, 0.25, kInf};
                OgmrChannelDesc e03{n0, n3, OGMR_EXIT_KIND_NONE, 0.25, kInf};
                OgmrChannelDesc e34{n3, n4, OGMR_EXIT_KIND_NONE, 1.0, 2.5};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e01), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e02), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e03), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &e34), OGMR_STATUS_OK);
                inSup = 30.0; inLocTag = 55u; outC0Bw = 5.0; outC0LocTag = 101u;
                break;
            }
        }

        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct NativeEv {
            std::string tag;
            uint32_t ord = 0u;
            uint32_t mIdx = 0u;
            double val = 0.0;
            uint32_t loc = 0u;
            uint32_t diagCode = 0u;
        };
        struct DrainWorld {
            const std::vector<OgmrMeasureId>* mIds;
            const std::vector<OgmrConceptId>* cIds;
            double inSup;
            uint32_t inLocTag;
            bool closeInOnStep;
            double outC0Bw;
            uint32_t outC0LocTag;
            uint64_t expectedSourceTag;
            std::unordered_map<OgmrChannelId, uint32_t> ordMap;
            uint32_t nextOrd = 0u;
            uint32_t opens = 0u, steps = 0u, closes = 0u, diags = 0u;
            uint32_t d[5] = {0u, 0u, 0u, 0u, 0u};
            std::vector<NativeEv> events;
            std::vector<NativeEv> crEvents;

            uint32_t ordOf(OgmrChannelId cid) {
                auto it = ordMap.find(cid);
                if (it != ordMap.end()) return it->second;
                const uint32_t o = nextOrd++;
                ordMap.emplace(cid, o);
                return o;
            }
            uint32_t mIdxOf(OgmrMeasureId mid) const {
                for (uint32_t i = 0u; i < static_cast<uint32_t>(mIds->size()); ++i) {
                    if ((*mIds)[i] == mid) return i;
                }
                return 999u;
            }
        } w{&mIds, &cIds, inSup, inLocTag, closeInOnStep, outC0Bw, outC0LocTag, sp.sourceTag};

        AdapterCallbacks cbs{};
        cbs.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext) {
            auto& dw = *static_cast<DrainWorld*>(ud);
            ++dw.opens;
            dw.events.push_back({"OI", dw.ordOf(info->channelId), dw.mIdxOf(info->measureId), 0.0, 0u, 0u});
        };
        cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
            auto& dw = *static_cast<DrainWorld*>(ud);
            ++dw.steps;
            dw.events.push_back({"SI", dw.ordOf(info->channelId), dw.mIdxOf(info->measureId), info->budget, 0u, 0u});
            EXPECT_EQ(ogmrInChannelContextSetOutLocus(ic, OgmrBytesView{&dw.inLocTag, sizeof(dw.inLocTag)}), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextSupply(ic, dw.inSup), OGMR_STATUS_OK);
            if (dw.closeInOnStep) {
                EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
            }
        };
        cbs.inChannelClose = [](void* ud, const OgmrInChannelCloseInfo* info) {
            auto& dw = *static_cast<DrainWorld*>(ud);
            ++dw.closes;
            dw.events.push_back({"CI", dw.ordOf(info->channelId), dw.mIdxOf(info->measureId), 0.0, 0u, 0u});
        };
        cbs.outChannelOpen = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext oc) {
            auto& dw = *static_cast<DrainWorld*>(ud);
            ++dw.opens;
            dw.events.push_back({"OO", dw.ordOf(info->channelId), dw.mIdxOf(info->measureId), 0.0, 0u, 0u});
            if (!dw.cIds->empty() && info->conceptId == (*dw.cIds)[0] && std::isfinite(dw.outC0Bw)) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, dw.outC0Bw), OGMR_STATUS_OK);
            }
        };
        cbs.outChannelPulse = [](void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext oc) {
            auto& dw = *static_cast<DrainWorld*>(ud);
            ++dw.steps;
            dw.events.push_back({"SP", dw.ordOf(info->channelId), dw.mIdxOf(info->measureId), info->budget, 0u, 0u});
            if (oc) EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
        };
        cbs.outChannelStream = [](void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext oc) {
            auto& dw = *static_cast<DrainWorld*>(ud);
            ++dw.steps;
            dw.events.push_back({"SS", dw.ordOf(info->channelId), dw.mIdxOf(info->measureId), info->budget, 0u, 0u});
            if (oc) {
                if (!dw.cIds->empty() && info->conceptId == (*dw.cIds)[0] && dw.outC0LocTag != 0u) {
                    EXPECT_EQ(ogmrOutChannelContextSetOutLocus(
                                  oc, OgmrBytesView{&dw.outC0LocTag, sizeof(dw.outC0LocTag)}),
                              OGMR_STATUS_OK);
                }
                EXPECT_EQ(ogmrOutChannelContextConsume(oc, info->budget), OGMR_STATUS_OK);
            }
        };
        cbs.outChannelClose = [](void* ud, const OgmrOutChannelCloseInfo* info) {
            auto& dw = *static_cast<DrainWorld*>(ud);
            ++dw.closes;
            dw.events.push_back({"CO", dw.ordOf(info->channelId), dw.mIdxOf(info->measureId), 0.0, 0u, 0u});
        };
        cbs.diagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            auto& dw = *static_cast<DrainWorld*>(ud);
            ++dw.diags;
            const uint32_t c = static_cast<uint32_t>(diag->code);
            if (c >= 1u && c <= 5u) ++dw.d[c - 1u];
            dw.events.push_back({"D", 0u, 0u, 0.0, 0u, c});
        };
        cbs.cancelResidual = [](void* ud, const OgmrCancelResidualInfo* info) {
            auto& dw = *static_cast<DrainWorld*>(ud);
            EXPECT_GT(info->amount, 0.0);
            EXPECT_EQ(info->sourceTag, dw.expectedSourceTag);
            if (info->locus.size > 0u) {
                EXPECT_EQ(reinterpret_cast<uintptr_t>(info->locus.data) % 16u, 0u);
            }
            uint32_t locVal = 0u;
            if (info->locus.data && info->locus.size == sizeof(uint32_t)) {
                std::memcpy(&locVal, info->locus.data, sizeof(uint32_t));
            }
            const NativeEv ev{"CR", 0u, dw.mIdxOf(info->measureId), info->amount, locVal, 0u};
            dw.events.push_back(ev);
            dw.crEvents.push_back(ev);
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        const uint32_t initLoc = 0u;
        OgmrExecutionDesc edesc{OgmrBytesView{&initLoc, sizeof(initLoc)}, sp.sourceTag, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        ASSERT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);

        ASSERT_EQ(ogmrExecutionCancel(exec, &w), OGMR_STATUS_OK);
        assertLedgerBalanced(exec);
        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);

        EXPECT_EQ(w.opens, L.opens);
        EXPECT_EQ(w.steps, L.steps);
        EXPECT_EQ(w.closes, L.closes);
        EXPECT_EQ(w.diags, L.diags);
        for (int k = 0; k < 5; ++k) EXPECT_EQ(w.d[k], L.d[k]) << "diag slot " << k;

        // Exact 7-column ledger parity across every measure (including physicalHeld == 0 after cancel).
        for (uint32_t mi = 0u; mi < sp.nM; ++mi) {
            EXPECT_DOUBLE_EQ(exec->physicalHeld(mi), 0.0) << "m=" << mi;
            EXPECT_DOUBLE_EQ(L.measures[mi].held.nearest, 0.0) << "m=" << mi;
            EXPECT_EQ(std::bit_cast<uint64_t>(exec->ledger[mi].inflow.toDoubleNearest()),
                      std::bit_cast<uint64_t>(L.measures[mi].inflow.nearest)) << "m=" << mi << " inflow";
            EXPECT_EQ(std::bit_cast<uint64_t>(exec->ledger[mi].convIn.toDoubleNearest()),
                      std::bit_cast<uint64_t>(L.measures[mi].convIn.nearest)) << "m=" << mi << " convIn";
            EXPECT_EQ(std::bit_cast<uint64_t>(exec->ledger[mi].convOut.toDoubleNearest()),
                      std::bit_cast<uint64_t>(L.measures[mi].convOut.nearest)) << "m=" << mi << " convOut";
            EXPECT_EQ(std::bit_cast<uint64_t>(exec->ledger[mi].absorbed.toDoubleNearest()),
                      std::bit_cast<uint64_t>(L.measures[mi].absorbed.nearest)) << "m=" << mi << " absorbed";
            EXPECT_EQ(std::bit_cast<uint64_t>(exec->ledger[mi].unhandled.toDoubleNearest()),
                      std::bit_cast<uint64_t>(L.measures[mi].unhandled.nearest)) << "m=" << mi << " unhandled";
            EXPECT_EQ(std::bit_cast<uint64_t>(exec->ledger[mi].cancelled.toDoubleNearest()),
                      std::bit_cast<uint64_t>(L.measures[mi].cancelled.nearest)) << "m=" << mi << " cancelled";
        }

        // Exact 1:1 full event trace parity (including exact CR:<mIdx>:<amt> order & values).
        ASSERT_EQ(w.events.size(), L.trace.size());
        for (size_t i = 0u; i < w.events.size(); ++i) {
            const auto& ne = w.events[i];
            const std::string& lt = L.trace[i];
            std::vector<std::string> toks;
            size_t pos = 0u;
            while (pos <= lt.size()) {
                const size_t col = lt.find(':', pos);
                if (col == std::string::npos) { toks.push_back(lt.substr(pos)); break; }
                toks.push_back(lt.substr(pos, col - pos));
                pos = col + 1u;
            }
            ASSERT_FALSE(toks.empty());
            EXPECT_EQ(ne.tag, toks[0]) << "event #" << i << " lt=" << lt;
            if (ne.tag == "CR") {
                ASSERT_EQ(toks.size(), 3u) << "event #" << i << " lt=" << lt;
                EXPECT_EQ(ne.mIdx, static_cast<uint32_t>(std::stoul(toks[1]))) << "event #" << i;
                const ExactLeanRat leanAmt = parseLeanRatExact(toks[2]);
                ASSERT_TRUE(leanAmt.ok && leanAmt.exactBin64) << "event #" << i << " raw=" << toks[2];
                EXPECT_EQ(std::bit_cast<uint64_t>(ne.val), std::bit_cast<uint64_t>(leanAmt.nearest))
                    << "event #" << i << " raw=" << toks[2];
            } else if (ne.tag == "D") {
                ASSERT_EQ(toks.size(), 2u);
                EXPECT_EQ(ne.diagCode, static_cast<uint32_t>(std::stoul(toks[1]))) << "event #" << i;
            } else {
                ASSERT_GE(toks.size(), 2u);
                EXPECT_EQ(ne.ord, static_cast<uint32_t>(std::stoul(toks[1]))) << "event #" << i;
            }
        }

        // Explicit per-pass locus & ordering assertions on C++ cancelResidual callbacks.
        switch (sp.kind) {
            case DrainScenario::PassAOutChannel:
                ASSERT_EQ(w.crEvents.size(), 1u);
                EXPECT_EQ(w.crEvents[0].mIdx, 0u);
                EXPECT_DOUBLE_EQ(w.crEvents[0].val, 40.0);
                EXPECT_EQ(w.crEvents[0].loc, 77u);
                break;
            case DrainScenario::PassBLifAcc:
                ASSERT_EQ(w.crEvents.size(), 1u);
                EXPECT_EQ(w.crEvents[0].mIdx, 0u);
                EXPECT_DOUBLE_EQ(w.crEvents[0].val, 6.0);
                EXPECT_EQ(w.crEvents[0].loc, 22u);
                break;
            case DrainScenario::PassCPipeBuf:
                ASSERT_EQ(w.crEvents.size(), 1u);
                EXPECT_EQ(w.crEvents[0].mIdx, 0u);
                EXPECT_DOUBLE_EQ(w.crEvents[0].val, 6.0);
                EXPECT_EQ(w.crEvents[0].loc, 33u);
                break;
            case DrainScenario::PassDActivationLimit:
                EXPECT_EQ(w.d[4], 1u);
                ASSERT_FALSE(w.crEvents.empty());
                for (const auto& cr : w.crEvents) {
                    EXPECT_EQ(cr.mIdx, 0u);
                    EXPECT_EQ(cr.loc, 44u);
                }
                break;
            case DrainScenario::MultiPassABC:
                ASSERT_EQ(w.crEvents.size(), 3u);
                // Pass A first (OUT channel q > 0 with custom outLocus=101)
                EXPECT_EQ(w.crEvents[0].mIdx, 0u);
                EXPECT_DOUBLE_EQ(w.crEvents[0].val, 10.0);
                EXPECT_EQ(w.crEvents[0].loc, 101u);
                // Pass B second (LIF accumulator nodeAcc > 0 with nodeLocus=55)
                EXPECT_EQ(w.crEvents[1].mIdx, 1u);
                EXPECT_DOUBLE_EQ(w.crEvents[1].val, 7.5);
                EXPECT_EQ(w.crEvents[1].loc, 55u);
                // Pass C third (internal pipe intBufs > 0 with pipeLocus=55)
                EXPECT_EQ(w.crEvents[2].mIdx, 2u);
                EXPECT_DOUBLE_EQ(w.crEvents[2].val, 5.0);
                EXPECT_EQ(w.crEvents[2].loc, 55u);
                break;
        }

        ogmrExecutionRelease(exec);
        adp = ScopedAdapter{};
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_EQ(alloc.live, 0u);
        EXPECT_EQ(alloc.violations, 0u);
    }
}

/* ========================================================================= */
/* MAJOR-03: 7-Branch Dyadic Telescoping Cancel Ledger Exactness             */
/* ========================================================================= */

TEST(RuntimeConformance, CancelResidualExactSevenBranchDyadicLedger) {
    // Exact 7-branch dyadic partition of unity:
    //   w_j = 2^(-52*j) - 2^(-52*(j+1))  for 0 <= j < 6
    //   w_6 = 2^(-312)
    // Exact sum = 1.0. Branch creation order {1, 6, 4, 5, 3, 2, 0} places j=1
    // in a zero-leak LIF (Pass B) and the other 6 weights in sealed OUT channels
    // (Pass A), verifying 1,400-bit order-independent ShewchukPosAcc accumulation
    // with zero loss of w_5 across all 4 (FIXED/EXACT_SUBSTEP x cb/null) modes
    // and exact agreement with the Lean 4 oracle.
    double w[7]{};
    for (int j = 0; j < 6; ++j) {
        w[j] = std::ldexp(1.0, -52 * j) - std::ldexp(1.0, -52 * (j + 1));
    }
    w[6] = std::ldexp(1.0, -312);

    constexpr int kOrder[7] = {1, 6, 4, 5, 3, 2, 0};
    // Fanout edges push onto the active stack LIFO, so Pass A outChannels creation order is
    // reverse({6, 4, 5, 3, 2, 0}) = {0, 2, 3, 5, 4, 6}, followed by Pass B LIF node {1}.
    const std::vector<double> expectedPassOrder = {w[0], w[2], w[3], w[5], w[4], w[6], w[1]};
    const ogmr::detail::ScaledPos kOne = ogmr::detail::ScaledPos::fromDouble(1.0);

    for (OgmrStepMode stepMode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
        for (bool withCb : {true, false}) {
            SCOPED_TRACE(std::string(stepMode == OGMR_STEP_MODE_FIXED ? "FIXED" : "EXACT_SUBSTEP") +
                         (withCb ? " with_cb" : " null_cb"));

            AuditAllocator alloc;
            OgmrAllocator vt = alloc.vtable();
            OgmrContextDesc cd{&vt, 64u, 1e-9};
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m0 = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
            OgmrConceptId cHold = 0;
            OgmrConceptDesc cdesc{sv("hold"), 1u, 0u, &m0, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &cHold), OGMR_STATUS_OK);
            OgmrLexicon lex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrGraphBuilder pb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc dIn{m0, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dLif{m0, OGMR_CONCEPT_ID_NONE, 2.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{m0, cHold, 0.0, 0.0, 0u, nullptr};
            OgmrNodeId nIn = 0;
            ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            for (int j : kOrder) {
                OgmrNodeId nid = 0;
                if (j == 1) {
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dLif, &nid), OGMR_STATUS_OK);
                } else {
                    ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &nid), OGMR_STATUS_OK);
                }
                OgmrChannelDesc ch{nIn, nid, OGMR_EXIT_KIND_NONE, w[j], kInf};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
            }
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(pb);

            struct SevenWorld {
                std::vector<double> cbAmounts;
            } sw;

            AdapterCallbacks cbs{};
            cbs.inChannelStep = [](void*, const OgmrInChannelStepInfo*, OgmrInChannelContext ic) {
                EXPECT_EQ(ogmrInChannelContextSupply(ic, 1.0), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
            };
            cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext oc) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, 0.0), OGMR_STATUS_OK);
            };
            cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {};
            cbs.outChannelStream = [](void*, const OgmrOutChannelStreamInfo*, OgmrOutChannelContext) {};
            cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            if (withCb) {
                cbs.cancelResidual = [](void* ud, const OgmrCancelResidualInfo* info) {
                    static_cast<SevenWorld*>(ud)->cbAmounts.push_back(info->amount);
                };
            }
            ScopedAdapter adp(makeAdapter(ctx, cbs));

            OgmrExecutionDesc edesc{OgmrBytesView{nullptr, 0u}, 0ull, stepMode};
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &sw), OGMR_STATUS_OK);

            // Before cancel: exact physicalHeld == 1.0 and 0-tolerance ledger balance.
            ASSERT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
            EXPECT_EQ(ogmr::detail::ScaledPos::cmpExact(exec->physicalHeldScaled(0u), kOne), 0);
            EXPECT_TRUE(exec->isLedgerBalanced(0.0));

            const size_t allocOpsBeforeCancel = alloc.ops;
            ASSERT_EQ(ogmrExecutionCancel(exec, &sw), OGMR_STATUS_OK);
            EXPECT_EQ(alloc.ops, allocOpsBeforeCancel);

            // After cancel: exact physicalHeld == 0.0, bit-exact cancelled == 1.0, 0-tolerance balance.
            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);
            EXPECT_TRUE(exec->physicalHeldScaled(0u).isZero());
            EXPECT_EQ(ogmr::detail::ScaledPos::cmpExact(exec->ledger[0].cancelled, kOne), 0);
            EXPECT_TRUE(exec->isLedgerBalanced(0.0));

            if (withCb) {
                ASSERT_EQ(sw.cbAmounts.size(), expectedPassOrder.size());
                for (size_t i = 0u; i < expectedPassOrder.size(); ++i) {
                    EXPECT_EQ(std::bit_cast<uint64_t>(sw.cbAmounts[i]),
                              std::bit_cast<uint64_t>(expectedPassOrder[i])) << "cb #" << i;
                }
            } else {
                EXPECT_TRUE(sw.cbAmounts.empty());
            }

            ogmrExecutionRelease(exec);
            adp = ScopedAdapter{};
            ogmrGraphRelease(g);
            ogmrLexiconRelease(lex);
            ogmrContextRelease(ctx);
            EXPECT_EQ(alloc.live, 0u);
            EXPECT_EQ(alloc.violations, 0u);
        }
    }

    // Differential Lean 4 oracle verification for BOTH FIXED (0) and EXACT_SUBSTEP (1).
    std::string exePath;
#ifndef OGMR_VERIFY_EXE_PATH
    if (isEnvFlagEnabled("OGMR_REQUIRE_ORACLE")) {
        FAIL() << "OGMR_REQUIRE_ORACLE=1 but OGMR_VERIFY_EXE_PATH is undefined";
    }
    GTEST_SKIP() << "ogmr_verify not available";
#else
    exePath = OGMR_VERIFY_EXE_PATH;
    if (!std::filesystem::exists(exePath)) {
        if (isEnvFlagEnabled("OGMR_REQUIRE_ORACLE")) {
            FAIL() << "OGMR_REQUIRE_ORACLE=1 but oracle missing at " << exePath;
        }
        GTEST_SKIP() << "ogmr_verify not available at " << exePath;
    }
#endif

    const auto [epsN, epsD] = bin64ToExactRatStrings(1e-9);
    std::ostringstream batch;
    for (int sm : {0, 1}) {
        const std::string cid = (sm == 0) ? "seven_branch_fixed" : "seven_branch_substep";
        batch << "CASE " << cid << "\n"
              << "LEX 1 1\n"
              << "CONCEPT 1 0 0\n"
              << "GRAPH 8\n"
              << "NODE 0 -1 0 1 0 1\n";
        for (int j : kOrder) {
            if (j == 1) batch << "NODE 0 -1 2 1 0 1\n";
            else        batch << "NODE 0 0 0 1 0 1\n";
        }
        for (size_t idx = 0u; idx < 7u; ++idx) {
            const auto [wN, wD] = bin64ToExactRatStrings(w[kOrder[idx]]);
            batch << "EDGE 0 " << (idx + 1u) << " -1 " << wN << " " << wD << " INF\n";
        }
        batch << "CFG " << sm << " 64 " << epsN << " " << epsD << "\n"
              << "IN_RULE 1 1 0 INF 0 1 -1 -1\n"
              << "OUT_RULE 0 0 1 0 0 1 0 0 0 0 1 -1 -1\n"
              << "STEP 1 1\n"
              << "CANCEL\n"
              << "END\n";
    }

    std::string leanRaw;
    ASSERT_TRUE(runLeanEvalProcess(exePath, batch.str(), leanRaw))
        << "Lean oracle process failed: " << exePath;

    uint32_t verifiedLeanModes = 0u;
    std::istringstream iss(leanRaw);
    std::string line;
    while (std::getline(iss, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.rfind("RES ", 0u) != 0u) continue;
        std::istringstream ls(line);
        std::string tag, id, kind;
        ls >> tag >> id >> kind;
        ASSERT_EQ(kind, "OK") << line;
        ++verifiedLeanModes;

        std::vector<double> leanCrAmts;
        std::string heldStr, cancelledStr;
        std::string tok;
        while (ls >> tok) {
            if (tok == "|") continue;
            if (tok.rfind("status=", 0u) == 0u) {
                EXPECT_EQ(tok.substr(7u), "2") << line;
            } else if (tok.rfind("trace=", 0u) == 0u) {
                const std::string tr = tok.substr(6u);
                size_t pos = 0u;
                while (pos < tr.size()) {
                    const size_t sc = tr.find(';', pos);
                    const std::string ev = (sc == std::string::npos) ? tr.substr(pos) : tr.substr(pos, sc - pos);
                    if (ev.rfind("CR:0:", 0u) == 0u) {
                        const ExactLeanRat r = parseLeanRatExact(ev.substr(5u));
                        ASSERT_TRUE(r.ok && r.exactBin64) << ev;
                        leanCrAmts.push_back(r.nearest);
                    }
                    if (sc == std::string::npos) break;
                    pos = sc + 1u;
                }
            } else if (tok.rfind("m0:", 0u) == 0u) {
                const std::string cols = tok.substr(3u);
                std::vector<std::string> parts;
                size_t pos = 0u;
                while (pos <= cols.size()) {
                    const size_t cm = cols.find(',', pos);
                    if (cm == std::string::npos) { parts.push_back(cols.substr(pos)); break; }
                    parts.push_back(cols.substr(pos, cm - pos));
                    pos = cm + 1u;
                }
                ASSERT_EQ(parts.size(), 7u) << line;
                heldStr = parts[5];
                cancelledStr = parts[6];
            }
        }
        EXPECT_EQ(heldStr, "0/1") << id;
        EXPECT_EQ(cancelledStr, "1/1") << id;
        ASSERT_EQ(leanCrAmts.size(), expectedPassOrder.size()) << id;
        for (size_t i = 0u; i < expectedPassOrder.size(); ++i) {
            EXPECT_EQ(std::bit_cast<uint64_t>(leanCrAmts[i]),
                      std::bit_cast<uint64_t>(expectedPassOrder[i])) << id << " cr #" << i;
        }
    }
    EXPECT_EQ(verifiedLeanModes, 2u);
}

/* ========================================================================= */
/* MAJOR-04: Bounded DBL_MAX Overflow Chunking & Subnormal Cancel Contract   */
/* ========================================================================= */

TEST(RuntimeConformance, CancelResidualOverflowChunkingAndSubnormalContract) {
    constexpr double kDblMax = std::numeric_limits<double>::max();
    constexpr double kMinSub = std::numeric_limits<double>::denorm_min();
    using Acc = ogmr::detail::ScaledPos::ShewchukPosAcc;

    auto makeDeliveredAcc = [](const std::vector<double>& vals) {
        Acc acc{};
        for (double v : vals) {
            acc.add(ogmr::detail::ScaledPos::fromDouble(v));
        }
        return acc;
    };

    auto checkDeliveredVsCancelled = [&](OgmrExecution exec,
                                         const std::vector<double>& vals,
                                         bool expectExactEq,
                                         const ogmr::detail::ScaledPos* expectedDeficit = nullptr) {
        const Acc deliveredAcc = makeDeliveredAcc(vals);
        Acc deficit = exec->cancelledLedgerExact(0u);
        deficit.subAcc(deliveredAcc);
        // Strict non-creation: deliveredAcc <= cancelledLedgerExact(0) via exact subAcc.
        EXPECT_TRUE(deficit.isNonNegativeCertified());
        if (expectExactEq) {
            EXPECT_TRUE(deficit.isExactZero());
        } else if (expectedDeficit) {
            EXPECT_FALSE(deficit.isExactZero());
            deficit.sub(*expectedDeficit);
            EXPECT_TRUE(deficit.isExactZero());
        }
    };

    // Helper for 1-channel multi-tick sealed supplies + cancel (Cases 1, 2, and 6).
    auto runSingleSealedSupplies = [&](const std::vector<double>& supplies,
                                       const std::vector<double>& expectedCbs,
                                       bool expectExactEq,
                                       const ogmr::detail::ScaledPos* expectedDeficit = nullptr) {
        ASSERT_FALSE(supplies.empty());
        AuditAllocator alloc;
        OgmrAllocator vt = alloc.vtable();
        OgmrContextDesc cd{&vt, 64u, 1e-9};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m0 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
        OgmrConceptId cHold = 0;
        OgmrConceptDesc cdesc{sv("hold"), 1u, 0u, &m0, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &cHold), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m0, cHold, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nOut = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc ch{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct ChunkWorld {
            const std::vector<double>* supplies;
            size_t tick = 0u;
            std::vector<double> cbs;
        } cw{&supplies};

        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ic) {
            auto& w = *static_cast<ChunkWorld*>(ud);
            const double sup = (*w.supplies)[w.tick++];
            EXPECT_EQ(ogmrInChannelContextSupply(ic, sup), OGMR_STATUS_OK);
            if (w.tick >= w.supplies->size()) EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
        };
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext oc) {
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, 0.0), OGMR_STATUS_OK);
        };
        cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {};
        cbs.outChannelStream = [](void*, const OgmrOutChannelStreamInfo*, OgmrOutChannelContext) {};
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        cbs.cancelResidual = [](void* ud, const OgmrCancelResidualInfo* info) {
            EXPECT_TRUE(std::isfinite(info->amount));
            EXPECT_GT(info->amount, 0.0);
            static_cast<ChunkWorld*>(ud)->cbs.push_back(info->amount);
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        OgmrExecutionDesc edesc{OgmrBytesView{nullptr, 0u}, 0ull, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
        for (size_t t = 0u; t < supplies.size(); ++t) {
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &cw), OGMR_STATUS_OK);
        }
        ASSERT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);

        const size_t opsBeforeCancel = alloc.ops;
        ASSERT_EQ(ogmrExecutionCancel(exec, &cw), OGMR_STATUS_OK);
        EXPECT_EQ(alloc.ops, opsBeforeCancel);

        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);
        EXPECT_TRUE(exec->physicalHeldExact(0u).isExactZero());
        EXPECT_TRUE(exec->physicalHeldScaled(0u).isZero());
        EXPECT_TRUE(exec->isLedgerBalanced(0.0));
        ASSERT_EQ(cw.cbs.size(), expectedCbs.size());
        for (size_t i = 0u; i < expectedCbs.size(); ++i) {
            EXPECT_EQ(std::bit_cast<uint64_t>(cw.cbs[i]),
                      std::bit_cast<uint64_t>(expectedCbs[i])) << "chunk #" << i;
        }
        checkDeliveredVsCancelled(exec, cw.cbs, expectExactEq, expectedDeficit);

        ogmrExecutionRelease(exec);
        adp = ScopedAdapter{};
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_EQ(alloc.live, 0u);
        EXPECT_EQ(alloc.violations, 0u);
    };

    // Case 1: Two successive DBL_MAX supplies -> 2 finite callbacks (DBL_MAX, DBL_MAX),
    // exact deliveredAcc == cancelledLedgerExact(0), 0-tolerance balance, 0 allocs during cancel.
    {
        SCOPED_TRACE("two_dbl_max_chunks");
        ASSERT_NO_FATAL_FAILURE(runSingleSealedSupplies({kDblMax, kDblMax}, {kDblMax, kDblMax}, true));
    }

    // Case 2: DBL_MAX followed by 128.0 -> 2 finite callbacks (DBL_MAX, 128.0), exact 1,016-bit
    // sparse preservation with deliveredAcc == cancelledLedgerExact(0), 0 allocs during cancel.
    {
        SCOPED_TRACE("dbl_max_plus_128_sparse");
        ASSERT_NO_FATAL_FAILURE(runSingleSealedSupplies({kDblMax, 128.0}, {kDblMax, 128.0}, true));
    }

    // Helper for 2-branch sealed split + cancel (Cases 3 and 4).
    auto runTwoBranchSplit = [&](double supply, double w0, double w1,
                                 const std::vector<double>& expectedCbs) {
        AuditAllocator alloc;
        OgmrAllocator vt = alloc.vtable();
        OgmrContextDesc cd{&vt, 64u, 1e-9};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m0 = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
        OgmrConceptId cHold = 0;
        OgmrConceptDesc cdesc{sv("hold"), 1u, 0u, &m0, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &cHold), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrGraphBuilder pb = nullptr;
        ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m0, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m0, cHold, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId nIn = 0, nA = 0, nB = 0;
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &nA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &nB), OGMR_STATUS_OK);
        OgmrChannelDesc chA{nIn, nA, OGMR_EXIT_KIND_NONE, w0, kInf};
        OgmrChannelDesc chB{nIn, nB, OGMR_EXIT_KIND_NONE, w1, kInf};
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &chA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &chB), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
        ogmrGraphBuilderRelease(pb);

        struct SplitWorld {
            double supply;
            std::vector<double> cbs;
        } sw{supply};

        AdapterCallbacks cbs{};
        cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ic) {
            const auto& w = *static_cast<SplitWorld*>(ud);
            EXPECT_EQ(ogmrInChannelContextSupply(ic, w.supply), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
        };
        cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext oc) {
            EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, 0.0), OGMR_STATUS_OK);
        };
        cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {};
        cbs.outChannelStream = [](void*, const OgmrOutChannelStreamInfo*, OgmrOutChannelContext) {};
        cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
        cbs.cancelResidual = [](void* ud, const OgmrCancelResidualInfo* info) {
            EXPECT_TRUE(std::isfinite(info->amount));
            EXPECT_GT(info->amount, 0.0);
            static_cast<SplitWorld*>(ud)->cbs.push_back(info->amount);
        };
        ScopedAdapter adp(makeAdapter(ctx, cbs));

        OgmrExecutionDesc edesc{OgmrBytesView{nullptr, 0u}, 0ull, OGMR_STEP_MODE_EXACT_SUBSTEP};
        OgmrExecution exec = nullptr;
        ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &sw), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);

        const size_t opsBeforeCancel = alloc.ops;
        ASSERT_EQ(ogmrExecutionCancel(exec, &sw), OGMR_STATUS_OK);
        EXPECT_EQ(alloc.ops, opsBeforeCancel);

        EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);
        EXPECT_TRUE(exec->physicalHeldExact(0u).isExactZero());
        EXPECT_TRUE(exec->physicalHeldScaled(0u).isZero());
        EXPECT_EQ(ogmr::detail::ScaledPos::cmpExact(
                      exec->ledger[0].cancelled, ogmr::detail::ScaledPos::fromDouble(supply)), 0);
        EXPECT_TRUE(exec->isLedgerBalanced(0.0));

        ASSERT_EQ(sw.cbs.size(), expectedCbs.size());
        TestExactDyadic cbExactSum = TestExactDyadic::zero();
        for (size_t i = 0u; i < expectedCbs.size(); ++i) {
            EXPECT_EQ(std::bit_cast<uint64_t>(sw.cbs[i]),
                      std::bit_cast<uint64_t>(expectedCbs[i])) << "cb #" << i;
            cbExactSum = cbExactSum + TestExactDyadic::fromDouble(sw.cbs[i]);
        }
        // Strict non-creation: exact sum of emitted binary64 callbacks <= cancelledLedgerExact(0).
        EXPECT_LE(cbExactSum, TestExactDyadic::fromDouble(supply));
        checkDeliveredVsCancelled(exec, sw.cbs, false);

        ogmrExecutionRelease(exec);
        adp = ScopedAdapter{};
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_EQ(alloc.live, 0u);
        EXPECT_EQ(alloc.violations, 0u);
    };

    // Case 3: Complementary binary64 fractions (7.0 split 0.4 + 0.6) -> exact downward-safe
    // payouts (LIFO fanout opens 0.6 first -> nextafter(4.2, 0.0) == 4.199999999999999...,
    // then 0.4 -> 2.8 == 2.7999999999999998...), strict non-creation (deliveredAcc <= cancelledLedgerExact),
    // exact ledger.cancelled == 7.0, 0-tolerance balance.
    {
        SCOPED_TRACE("complementary_7_split_04_06");
        ASSERT_NO_FATAL_FAILURE(runTwoBranchSplit(7.0, 0.4, 0.6, {std::nextafter(4.2, 0.0), 2.8}));
    }

    // Case 4: Sub-DBL_TRUE_MIN (DBL_TRUE_MIN split 0.5 + 0.5 = two 2^-1075 items) ->
    // 0 callbacks (amount > 0.0 strictly preserved, deliveredAcc <= cancelledLedgerExact),
    // held == 0, exact ledger.cancelled == DBL_TRUE_MIN, 0-tolerance balance.
    {
        SCOPED_TRACE("sub_dbl_true_min_two_halves");
        ASSERT_NO_FATAL_FAILURE(runTwoBranchSplit(kMinSub, 0.5, 0.5, {}));
    }

    // Case 5 (MAJOR-06): 4-entry finite multi-limb (1, 2^-60, 2^-120, 2^-180) into 4 sealed
    // outputs across BOTH FIXED and EXACT_SUBSTEP -> 4 exact callbacks, exact 0 difference
    // between deliveredAcc and cancelledLedgerExact(0) (zero 2^-180 excess!), 0-tolerance balance,
    // 0 allocs during cancel.
    {
        const std::vector<double> entryAmts = {
            1.0, std::ldexp(1.0, -60), std::ldexp(1.0, -120), std::ldexp(1.0, -180)
        };
        for (OgmrStepMode mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
            SCOPED_TRACE(std::string("four_entry_multilimb_") +
                         (mode == OGMR_STEP_MODE_FIXED ? "FIXED" : "EXACT_SUBSTEP"));
            AuditAllocator alloc;
            OgmrAllocator vt = alloc.vtable();
            OgmrContextDesc cd{&vt, 64u, 1e-9};
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m0 = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m0"), &m0), OGMR_STATUS_OK);
            OgmrConceptId cHold = 0;
            OgmrConceptDesc cdesc{sv("hold"), 1u, 0u, &m0, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &cHold), OGMR_STATUS_OK);
            OgmrLexicon lex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrGraphBuilder pb = nullptr;
            ASSERT_EQ(ogmrGraphBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc dIn{m0, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0u, nullptr};
            OgmrNodeDesc dOut{m0, cHold, 0.0, 0.0, 0u, nullptr};
            for (size_t i = 0u; i < entryAmts.size(); ++i) {
                OgmrNodeId nIn = 0, nOut = 0;
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
                ASSERT_EQ(ogmrGraphBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
                OgmrChannelDesc ch{nIn, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
                ASSERT_EQ(ogmrGraphBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
            }
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrGraphBuilderBuild(pb, &g), OGMR_STATUS_OK);
            ogmrGraphBuilderRelease(pb);
            ASSERT_EQ(ogmrGraphGetEntryCount(g), 4u);

            struct FourEntryWorld {
                const std::vector<double>* amts;
                std::unordered_map<OgmrChannelId, uint32_t> entryIdxByCh;
                std::vector<double> cbs;
            } fw{&entryAmts};

            AdapterCallbacks cbs{};
            cbs.inChannelOpen = [](void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext) {
                static_cast<FourEntryWorld*>(ud)->entryIdxByCh[info->channelId] = info->entryIndex;
            };
            cbs.inChannelStep = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ic) {
                auto& w = *static_cast<FourEntryWorld*>(ud);
                const uint32_t idx = w.entryIdxByCh.at(info->channelId);
                EXPECT_EQ(ogmrInChannelContextSupply(ic, (*w.amts)[idx]), OGMR_STATUS_OK);
                EXPECT_EQ(ogmrInChannelContextClose(ic), OGMR_STATUS_OK);
            };
            cbs.outChannelOpen = [](void*, const OgmrOutChannelOpenInfo*, OgmrChannelOpenContext oc) {
                EXPECT_EQ(ogmrChannelOpenContextSetBandwidth(oc, 0.0), OGMR_STATUS_OK);
            };
            cbs.outChannelPulse = [](void*, const OgmrOutChannelPulseInfo*, OgmrOutChannelContext) {};
            cbs.outChannelStream = [](void*, const OgmrOutChannelStreamInfo*, OgmrOutChannelContext) {};
            cbs.outChannelClose = [](void*, const OgmrOutChannelCloseInfo*) {};
            cbs.cancelResidual = [](void* ud, const OgmrCancelResidualInfo* info) {
                EXPECT_TRUE(std::isfinite(info->amount));
                EXPECT_GT(info->amount, 0.0);
                static_cast<FourEntryWorld*>(ud)->cbs.push_back(info->amount);
            };
            ScopedAdapter adp(makeAdapter(ctx, cbs));

            OgmrExecutionDesc edesc{OgmrBytesView{nullptr, 0u}, 0ull, mode};
            OgmrExecution exec = nullptr;
            ASSERT_EQ(ogmrExecutionCreate(g, adp, &edesc, &exec), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &fw), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_ACTIVE);
            EXPECT_TRUE(exec->isLedgerBalanced(0.0));

            const size_t opsBeforeCancel = alloc.ops;
            ASSERT_EQ(ogmrExecutionCancel(exec, &fw), OGMR_STATUS_OK);
            EXPECT_EQ(alloc.ops, opsBeforeCancel);

            EXPECT_EQ(ogmrExecutionGetState(exec), OGMR_EXECUTION_STATE_CANCELLED);
            EXPECT_TRUE(exec->physicalHeldExact(0u).isExactZero());
            EXPECT_TRUE(exec->isLedgerBalanced(0.0));
            ASSERT_EQ(fw.cbs.size(), 4u);

            std::vector<double> sortedCbs = fw.cbs;
            std::sort(sortedCbs.begin(), sortedCbs.end(), std::greater<double>{});
            for (size_t i = 0u; i < entryAmts.size(); ++i) {
                EXPECT_EQ(std::bit_cast<uint64_t>(sortedCbs[i]),
                          std::bit_cast<uint64_t>(entryAmts[i])) << "entry #" << i;
            }
            checkDeliveredVsCancelled(exec, fw.cbs, true);

            ogmrExecutionRelease(exec);
            adp = ScopedAdapter{};
            ogmrGraphRelease(g);
            ogmrLexiconRelease(lex);
            ogmrContextRelease(ctx);
            EXPECT_EQ(alloc.live, 0u);
            EXPECT_EQ(alloc.violations, 0u);
        }
    }

    // Case 6 (MAJOR-06): Saturation boundary (16 * DBL_MAX + 2^1023) into one sealed channel ->
    // exactly 16 finite callbacks of DBL_MAX, deliveredAcc < cancelledLedgerExact(0) with exact
    // remaining difference cancelledLedgerExact(0) - deliveredAcc == 2^1023, 0-tolerance balance,
    // 0 allocs during cancel.
    {
        SCOPED_TRACE("saturation_16_dbl_max_plus_2_pow_1023");
        const double tailAmt = std::ldexp(1.0, 1023);
        std::vector<double> supplies(16u, kDblMax);
        supplies.push_back(tailAmt);
        const std::vector<double> expectedCbs(16u, kDblMax);
        const ogmr::detail::ScaledPos expectedDeficit = ogmr::detail::ScaledPos::fromDouble(tailAmt);
        ASSERT_NO_FATAL_FAILURE(runSingleSealedSupplies(supplies, expectedCbs, false, &expectedDeficit));
    }
}

} // namespace
