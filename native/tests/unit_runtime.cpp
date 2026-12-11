#include "canonical.hpp"
#include "lexicon.hpp"
#include "runtime.hpp"

#include <gtest/gtest.h>

#include <cmath>
#include <string>
#include <vector>

using namespace ogmr::detail;

namespace {

JsonValue mustParse(std::string_view text) {
    AllocState alc;
    std::string err;
    auto v = parseJson(text, alc, &err);
    EXPECT_TRUE(v.has_value()) << err;
    return v ? std::move(*v) : JsonValue{};
}

struct MockWorld {
    OgmrConceptId heatId = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId modId = OGMR_CONCEPT_ID_INVALID;
    double delivered = 0.0;
    double modCostScale = 1.0;
    int applied = 0;
    int revoked = 0;
    std::vector<OgmrEventType> events;

    static OgmrReceipt deliver(void* ud, const OgmrDelivery* d) {
        auto* w = static_cast<MockWorld*>(ud);
        if (d->conceptId == w->heatId) w->delivered += d->amount;
        return OgmrReceipt{std::abs(d->amount)};
    }
    static double sense(void*, const OgmrSenseQuery*) { return 0.0; }
    static OgmrModifierResult applyMod(void* ud, const OgmrModifierApplication* a) {
        auto* w = static_cast<MockWorld*>(ud);
        if (a->conceptId != w->modId) return OGMR_MODIFIER_REJECTED;
        w->applied++;
        return OgmrModifierResult{OGMR_TRUE, static_cast<OgmrModifierHandle>(w->applied), w->modCostScale};
    }
    static void revokeMod(void* ud, OgmrModifierHandle) {
        static_cast<MockWorld*>(ud)->revoked++;
    }
    static void onEvent(void* ud, const OgmrEvent* ev) {
        static_cast<MockWorld*>(ud)->events.push_back(ev->type);
    }
};

struct RuntimeFixture {
    AllocState alc;
    OgmrContextImpl* ctx = nullptr;
    OgmrRegistryImpl* reg = nullptr;
    OgmrConceptId heatId = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId modId = OGMR_CONCEPT_ID_INVALID;

    RuntimeFixture() {
        ctx = alc.create<OgmrContextImpl>(alc);
        LexiconRegistryCore core;
        std::vector<std::string> errs;
        bool ok = core.addJson(mustParse(R"({
          "format": "ogmr-lexicon/0.7",
          "id": "u.rt",
          "version": "1.0",
          "ranges": { "duration": { "min": 0, "max": 300, "default": 0 } },
          "concepts": [
            { "kind": "signal", "name": "heat", "cost": 1, "signed": true },
            { "kind": "modulation", "name": "haste", "algebra": "multiplicative", "neutral": 1, "bounds": [0.25, 4], "cost": 2 }
          ]
        })"), errs);
        EXPECT_TRUE(ok);
        reg = alc.create<OgmrRegistryImpl>(alc, ctx, std::move(core));
        heatId = reg->core.findConceptId("u.rt:heat");
        modId = reg->core.findConceptId("u.rt:haste");
    }

    ~RuntimeFixture() {
        if (reg) reg->release();
        if (ctx) ctx->release();
    }

    OgmrAdapterImpl* makeAdapter(MockWorld& world, const OgmrSafetyLimits& limits) {
        OgmrGroundingDesc gnds[2] = {
            {heatId, OGMR_FIDELITY_NATIVE},
            {modId, OGMR_FIDELITY_NATIVE},
        };
        OgmrAdapterDescriptor d = OGMR_ADAPTER_DESCRIPTOR_INIT;
        d.capabilities.groundings = gnds;
        d.capabilities.groundingCount = 2;
        d.limits = limits;
        d.vtable.deliver = &MockWorld::deliver;
        d.vtable.sense = &MockWorld::sense;
        d.vtable.applyModifier = &MockWorld::applyMod;
        d.vtable.revokeModifier = &MockWorld::revokeMod;
        d.vtable.onEvent = &MockWorld::onEvent;
        d.defaultUserdata = &world;

        auto* ad = alc.create<OgmrAdapterImpl>(alc, reg);
        EXPECT_EQ(buildAdapterTables(*ad, d, nullptr), OGMR_STATUS_OK);
        return ad;
    }

    OgmrMagicImpl* makeMagic(std::string_view json) {
        MagicData m = canonicalizeMagic(mustParse(json), &reg->core);
        OgmrHash h = magicHash(m);
        return alc.create<OgmrMagicImpl>(alc, reg, std::move(m), h);
    }
};

} // namespace

TEST(RuntimeUnit, M2ModifierCostScaleRevokesProportionallyAndConservesFlux) {
    RuntimeFixture fx;
    MockWorld world{.heatId = fx.heatId, .modId = fx.modId, .modCostScale = 2.0};
    auto* ad = fx.makeAdapter(world, OGMR_SAFETY_LIMITS_INIT);
    // cost=2, strength=1.0, costScale=2.0 -> burn rate = 4.0 / sec.
    // With budget=4.0 and duration=2.0s, flux runs out at t=1.0s (half duration) -> revokes early!
    auto* mg = fx.makeMagic(R"({
      "format": "ogmr/0.8",
      "lexicon": "u.rt",
      "defs": [{
        "nodes": [{ "role": "modulate", "onset": 0, "duration": 2.0, "channels": [{ "concept": "u.rt:haste", "weight": 1, "value": 1 }] }],
        "entry": [1],
        "edges": []
      }],
      "instances": [{ "spell": 0, "join": "each", "window": 1 }],
      "entry": [1],
      "links": []
    })");

    auto* run = fx.alc.create<OgmrRunImpl>(fx.alc, ad, mg, 4.0, 0, 1);
    run->start(OGMR_BYTES_VIEW_INIT, nullptr);
    EXPECT_EQ(world.applied, 1);
    EXPECT_EQ(world.revoked, 0);

    int steps = 0;
    while (!run->done && steps < 40) {
        ASSERT_EQ(run->step(0.1, nullptr), OGMR_STATUS_OK);
        steps++;
    }
    EXPECT_TRUE(run->done);
    EXPECT_EQ(world.revoked, 1);
    EXPECT_NEAR(run->t, 1.0, 0.11); // exhausted near t=1.0s, well before 2.0s
    EXPECT_LT(run->maxImbalance, 1e-9);
    EXPECT_NEAR(run->ledger.totalDelivered(), 4.0, 1e-6);

    fx.alc.destroy(run);
    mg->release();
    ad->release();
}

TEST(RuntimeUnit, JoinAllSoftFadeAndTimeoutConservesFlux) {
    RuntimeFixture fx;
    MockWorld world{.heatId = fx.heatId, .modId = fx.modId};
    auto* ad = fx.makeAdapter(world, OGMR_SAFETY_LIMITS_INIT);
    // Instance 2 uses join: "all" with window=0.5 waiting on instance 0 (port 0) and instance 1 (port 0).
    // Instance 0 fires immediately via onset 0; instance 1 has onset 10.0 (never arrives in time) -> join-timeout!
    auto* mg = fx.makeMagic(R"({
      "format": "ogmr/0.8",
      "lexicon": "u.rt",
      "defs": [
        { "nodes": [{ "role": "port", "onset": 0, "port": 0 }], "entry": [1], "edges": [] },
        { "nodes": [{ "role": "port", "onset": 10.0, "port": 0 }], "entry": [1], "edges": [] },
        { "nodes": [{ "role": "emit", "onset": 0, "duration": 0, "channels": [{ "concept": "u.rt:heat", "weight": 1, "value": 1 }] }], "entry": [1], "edges": [] }
      ],
      "instances": [
        { "spell": 0, "join": "each", "window": 1 },
        { "spell": 1, "join": "each", "window": 1 },
        { "spell": 2, "join": "all", "window": 0.5 }
      ],
      "entry": [0.5, 0.5, 0],
      "links": [
        { "from": { "instance": 0, "port": 0 }, "to": 2, "weight": 1 },
        { "from": { "instance": 1, "port": 0 }, "to": 2, "weight": 1 }
      ]
    })");

    auto* run = fx.alc.create<OgmrRunImpl>(fx.alc, ad, mg, 100.0, 0, 2);
    run->start(OGMR_BYTES_VIEW_INIT, nullptr);
    while (!run->done && run->t < 20.0) {
        ASSERT_EQ(run->step(0.25, nullptr), OGMR_STATUS_OK);
    }
    EXPECT_TRUE(run->done);
    EXPECT_LT(run->maxImbalance, 1e-9);
    EXPECT_DOUBLE_EQ(world.delivered, 0.0); // timed out before second arrival
    EXPECT_NE(std::find(world.events.begin(), world.events.end(), OGMR_EVENT_JOIN_TIMEOUT), world.events.end());

    fx.alc.destroy(run);
    mg->release();
    ad->release();
}

TEST(RuntimeUnit, SafetyLimitsTightenAndLoosenIncludingMaxTickDt) {
    RuntimeFixture fx;
    MockWorld world{.heatId = fx.heatId, .modId = fx.modId};

    // 1. Tightened maxProcesses=0 rejects continuous emit with limit hit
    OgmrSafetyLimits tight = OGMR_SAFETY_LIMITS_INIT;
    tight.maxProcesses = 0;
    auto* adTight = fx.makeAdapter(world, tight);
    auto* mgCont = fx.makeMagic(R"({
      "format": "ogmr/0.8",
      "lexicon": "u.rt",
      "defs": [{
        "nodes": [{ "role": "emit", "onset": 0, "duration": 2.0, "channels": [{ "concept": "u.rt:heat", "weight": 1, "value": 1 }] }],
        "entry": [1],
        "edges": []
      }],
      "instances": [{ "spell": 0, "join": "each", "window": 1 }],
      "entry": [1],
      "links": []
    })");

    auto* runTight = fx.alc.create<OgmrRunImpl>(fx.alc, adTight, mgCont, 50.0, 0, 3);
    runTight->start(OGMR_BYTES_VIEW_INIT, nullptr);
    EXPECT_TRUE(runTight->done);
    EXPECT_EQ(runTight->stats.limitHits, 1u);
    EXPECT_DOUBLE_EQ(world.delivered, 0.0);
    EXPECT_LT(runTight->maxImbalance, 1e-9);
    fx.alc.destroy(runTight);
    adTight->release();

    // 2. Loosened maxDuration=250s and maxTickDt=25s executes 200s emit in 8 ticks
    OgmrSafetyLimits loose = OGMR_SAFETY_LIMITS_INIT;
    loose.maxDuration = 250.0;
    loose.maxTickDt = 25.0;
    auto* adLoose = fx.makeAdapter(world, loose);
    EXPECT_DOUBLE_EQ(adLoose->limits.maxDuration, 250.0);
    EXPECT_DOUBLE_EQ(adLoose->limits.maxTickDt, 25.0);

    auto* mgLong = fx.makeMagic(R"({
      "format": "ogmr/0.8",
      "lexicon": "u.rt",
      "defs": [{
        "nodes": [{ "role": "emit", "onset": 0, "duration": 200.0, "channels": [{ "concept": "u.rt:heat", "weight": 1, "value": 1 }] }],
        "entry": [1],
        "edges": []
      }],
      "instances": [{ "spell": 0, "join": "each", "window": 1 }],
      "entry": [1],
      "links": []
    })");

    auto* runLoose = fx.alc.create<OgmrRunImpl>(fx.alc, adLoose, mgLong, 200.0, 0, 4);
    runLoose->start(OGMR_BYTES_VIEW_INIT, nullptr);
    int ticks = 0;
    while (!runLoose->done && ticks < 20) {
        ASSERT_EQ(runLoose->step(25.0, nullptr), OGMR_STATUS_OK);
        ticks++;
    }
    EXPECT_TRUE(runLoose->done);
    EXPECT_EQ(ticks, 8);
    EXPECT_NEAR(world.delivered, 200.0, 1e-6);
    EXPECT_LT(runLoose->maxImbalance, 1e-9);

    fx.alc.destroy(runLoose);
    mgLong->release();
    mgCont->release();
    adLoose->release();
}
