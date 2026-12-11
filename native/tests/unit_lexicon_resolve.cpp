#include "lexicon.hpp"
#include "resolve.hpp"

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

} // namespace

TEST(LexiconUnit, RejectsInvalidRulesR1ToR9) {
    LexiconRegistryCore reg;

    // Bad format
    auto badFmt = validateLexiconJson(mustParse(R"({"format":"ogmr-lexicon/0.1","id":"bad","version":"1.0","concepts":[]})"), reg);
    EXPECT_FALSE(badFmt.empty());

    // Bad modulation bounds (neutral outside [lo, hi])
    auto badBounds = validateLexiconJson(mustParse(R"({
      "format": "ogmr-lexicon/0.7",
      "id": "bad.mod",
      "version": "1.0",
      "concepts": [
        { "kind": "modulation", "name": "m", "algebra": "multiplicative", "neutral": 5.0, "bounds": [0.5, 2.0], "cost": 1 }
      ]
    })"), reg);
    EXPECT_FALSE(badBounds.empty());

    // Degrade weight sum > 1
    auto badSum = validateLexiconJson(mustParse(R"({
      "format": "ogmr-lexicon/0.7",
      "id": "bad.deg",
      "version": "1.0",
      "concepts": [
        { "kind": "signal", "name": "a", "cost": 1 },
        { "kind": "signal", "name": "b", "cost": 1 },
        { "kind": "signal", "name": "c", "cost": 1, "degrade": [
          { "to": "a", "weight": 0.6 },
          { "to": "b", "weight": 0.6 }
        ] }
      ]
    })"), reg);
    EXPECT_FALSE(badSum.empty());

    // Cross-kind degrade (signal -> modulation)
    auto badKind = validateLexiconJson(mustParse(R"({
      "format": "ogmr-lexicon/0.7",
      "id": "bad.kind",
      "version": "1.0",
      "concepts": [
        { "kind": "modulation", "name": "m", "algebra": "offset", "neutral": 0, "bounds": [-1, 1], "cost": 1 },
        { "kind": "signal", "name": "s", "cost": 1, "degrade": [{ "to": "m", "weight": 0.5 }] }
      ]
    })"), reg);
    EXPECT_FALSE(badKind.empty());

    // Scope params exceeding kScopeParams (6)
    auto tooManyParams = validateLexiconJson(mustParse(R"({
      "format": "ogmr-lexicon/0.7",
      "id": "bad.scope",
      "version": "1.0",
      "concepts": [
        { "kind": "scope", "name": "s", "params": {
          "p1": {"min":0,"max":1,"default":0},
          "p2": {"min":0,"max":1,"default":0},
          "p3": {"min":0,"max":1,"default":0},
          "p4": {"min":0,"max":1,"default":0},
          "p5": {"min":0,"max":1,"default":0},
          "p6": {"min":0,"max":1,"default":0},
          "p7": {"min":0,"max":1,"default":0}
        } }
      ]
    })"), reg);
    EXPECT_FALSE(tooManyParams.empty());

    // Cycle in refines
    auto cycle = validateLexiconJson(mustParse(R"({
      "format": "ogmr-lexicon/0.7",
      "id": "bad.cycle",
      "version": "1.0",
      "concepts": [
        { "kind": "signal", "name": "a", "cost": 1, "refines": { "parent": "b", "sign": 1 } },
        { "kind": "signal", "name": "b", "cost": 1, "refines": { "parent": "a", "sign": 1 } }
      ]
    })"), reg);
    EXPECT_FALSE(cycle.empty());
}

TEST(ResolveUnit, DeliveryPrecedenceSignCancellationAndAntiPingPong) {
    LexiconRegistryCore reg;
    std::vector<std::string> errs;

    ASSERT_TRUE(reg.addJson(mustParse(R"({
      "format": "ogmr-lexicon/0.7",
      "id": "fam.a",
      "version": "1.0",
      "concepts": [
        { "kind": "signal", "name": "base", "cost": 2, "signed": true },
        { "kind": "signal", "name": "child", "cost": 1, "signed": true, "refines": { "parent": "base", "sign": 1 } },
        { "kind": "signal", "name": "anti", "cost": 1, "signed": true, "refines": { "parent": "base", "sign": -1 } },
        { "kind": "signal", "name": "cancel", "cost": 1, "signed": true, "degrade": [
          { "to": "child", "weight": 0.5, "sign": 1 },
          { "to": "anti", "weight": 0.5, "sign": 1 }
        ] },
        { "kind": "scope", "name": "region", "params": {
          "radius": { "min": 0.1, "max": 20, "default": 2 }
        } },
        { "kind": "scope", "name": "cone", "refines": { "parent": "region" }, "params": {
          "angle": { "min": 5, "max": 180, "default": 45 }
        } }
      ]
    })"), errs)) << (errs.empty() ? "" : errs[0]);

    ASSERT_TRUE(reg.addJson(mustParse(R"({
      "format": "ogmr-lexicon/0.7",
      "id": "fam.b",
      "version": "1.0",
      "concepts": [
        { "kind": "signal", "name": "pulse", "cost": 4, "signed": true }
      ]
    })"), errs)) << (errs.empty() ? "" : errs[0]);

    ASSERT_TRUE(reg.addBridgeJson(mustParse(R"({
      "format": "ogmr-bridge/0.1",
      "id": "a-to-b",
      "from": "fam.a",
      "to": "fam.b",
      "map": [
        { "from": "fam.a:base", "to": [{ "to": "fam.b:pulse", "weight": 0.8, "sign": 1 }] }
      ]
    })"), errs)) << (errs.empty() ? "" : errs[0]);

    ASSERT_TRUE(reg.addBridgeJson(mustParse(R"({
      "format": "ogmr-bridge/0.1",
      "id": "b-to-a",
      "from": "fam.b",
      "to": "fam.a",
      "map": [
        { "from": "fam.b:pulse", "to": [{ "to": "fam.a:base", "weight": 0.8, "sign": 1 }] }
      ]
    })"), errs)) << (errs.empty() ? "" : errs[0]);

    // 1. Native wins over descendant
    auto rNative = resolveDelivery(reg, "fam.a:base", {"fam.a:base", "fam.a:child"});
    ASSERT_EQ(rNative.routes.size(), 1u);
    EXPECT_EQ(rNative.routes[0].target, "fam.a:base");
    EXPECT_DOUBLE_EQ(rNative.efficiency, 1.0);

    // 2. Descendant routing prefers positive sign
    auto rDesc = resolveDelivery(reg, "fam.a:base", {"fam.a:anti", "fam.a:child"});
    ASSERT_EQ(rDesc.routes.size(), 1u);
    EXPECT_EQ(rDesc.routes[0].target, "fam.a:child");
    EXPECT_EQ(rDesc.routes[0].sign, 1);

    // 3. Sign cancellation when degrading +0.5 child (+base) and +0.5 anti (-base) into base
    auto rCancel = resolveDelivery(reg, "fam.a:cancel", {"fam.a:base"});
    EXPECT_TRUE(rCancel.routes.empty());
    EXPECT_DOUBLE_EQ(rCancel.efficiency, 0.0);

    // 4. Bridge routing works A -> B and does not ping-pong back to A if B isn't grounded
    auto rBridge = resolveDelivery(reg, "fam.a:base", {"fam.b:pulse"});
    ASSERT_EQ(rBridge.routes.size(), 1u);
    EXPECT_EQ(rBridge.routes[0].target, "fam.b:pulse");
    EXPECT_NEAR(rBridge.efficiency, 0.8, 1e-12);

    auto rNoPingPong = resolveDelivery(reg, "fam.a:base", {"fam.a:ungrounded_nothing"});
    EXPECT_TRUE(rNoPingPong.routes.empty());

    // 5. Sensing scales by cost ratio: sensing fam.a:base via fam.a:child (cost 1 / 2 = 0.5)
    auto sRoute = resolveSensing(reg, "fam.a:base", {"fam.a:child"});
    ASSERT_TRUE(sRoute.has_value());
    ASSERT_EQ(sRoute->terms.size(), 1u);
    EXPECT_EQ(sRoute->terms[0].target, "fam.a:child");
    EXPECT_NEAR(sRoute->terms[0].factor, 0.5, 1e-12);

    // 6. Scope resolution & parameter adaptation (cone -> parent region keeps radius, drops angle)
    auto scRes = resolveScope(reg, "fam.a:cone", {"fam.a:region"});
    ASSERT_TRUE(scRes.target.has_value());
    EXPECT_EQ(*scRes.target, "fam.a:region");
    EXPECT_EQ(scRes.mode, ScopeMode::Refines);

    ScopeUseData coneUse;
    coneUse.conceptRef = "fam.a:cone";
    coneUse.args = {{"radius", 7.5}, {"angle", 60.0}};
    auto adapted = adaptScope(reg, coneUse, "fam.a:region");
    EXPECT_EQ(adapted.conceptRef, "fam.a:region");
    ASSERT_EQ(adapted.args.size(), 1u);
    EXPECT_EQ(adapted.args[0].first, "radius");
    EXPECT_DOUBLE_EQ(adapted.args[0].second, 7.5);
}
