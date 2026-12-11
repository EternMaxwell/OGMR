#include "canonical.hpp"
#include "lexicon.hpp"
#include "magic.hpp"
#include "sha256.hpp"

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

LexiconRegistryCore makeTestRegistry() {
    LexiconRegistryCore reg;
    std::vector<std::string> errs;
    bool ok = reg.addJson(mustParse(R"({
      "format": "ogmr-lexicon/0.7",
      "id": "u.magic",
      "version": "1.0",
      "concepts": [
        { "kind": "signal", "name": "s1", "cost": 1, "signed": true },
        { "kind": "signal", "name": "s2", "cost": 1, "signed": true },
        { "kind": "signal", "name": "s3", "cost": 1, "signed": true },
        { "kind": "signal", "name": "s4", "cost": 1, "signed": true },
        { "kind": "modulation", "name": "m1", "algebra": "multiplicative", "neutral": 1, "bounds": [0.25, 4], "cost": 1 }
      ]
    })"), errs);
    EXPECT_TRUE(ok) << (errs.empty() ? "" : errs[0]);
    return reg;
}

} // namespace

TEST(MagicCanonicalUnit, SoftCapCapsFourChannelsSmoothlyToThree) {
    auto reg = makeTestRegistry();
    // 4 signal channels with weights [0.4, 0.3, 0.2, 0.1] -> softCap(k=3) subtracts 4th (0.1)
    // leaving 3 channels [0.3, 0.2, 0.1] (sum = 0.6; 0.4 flows to implicit sink).
    auto raw = mustParse(R"({
      "nodes": [{
        "role": "emit",
        "onset": 0,
        "duration": 0,
        "channels": [
          { "concept": "u.magic:s1", "weight": 0.4, "value": 1 },
          { "concept": "u.magic:s2", "weight": 0.3, "value": 1 },
          { "concept": "u.magic:s3", "weight": 0.2, "value": 1 },
          { "concept": "u.magic:s4", "weight": 0.1, "value": 1 }
        ],
        "aspects": []
      }],
      "entry": [1],
      "edges": []
    })");

    SpellData proj = projectSpellJson(raw, &reg, "u.magic");
    ASSERT_EQ(proj.nodes.size(), 1u);
    ASSERT_EQ(proj.nodes[0].channels.size(), kChannels);
    EXPECT_EQ(proj.nodes[0].channels[0].conceptRef, "u.magic:s1");
    EXPECT_NEAR(proj.nodes[0].channels[0].weight, 0.3, 1e-12);
    EXPECT_NEAR(proj.nodes[0].channels[1].weight, 0.2, 1e-12);
    EXPECT_NEAR(proj.nodes[0].channels[2].weight, 0.1, 1e-12);
}

TEST(MagicCanonicalUnit, PrunesInstantModulateAndEnforcesSingleStageCaps) {
    auto reg = makeTestRegistry();
    // 2 drivers + 5 leaves + sub-instant modulate -> projection caps at 1 driver, 4 leaves, total <= 5
    // and drops modulate with duration < kInstant.
    auto raw = mustParse(R"({
      "nodes": [
        { "role": "modulate", "onset": 0, "duration": 0.0001, "channels": [{ "concept": "u.magic:m1", "weight": 1, "value": 0.5 }] },
        { "role": "propagate", "onset": 0, "duration": 1, "count": 1, "perContact": 1 },
        { "role": "propagate", "onset": 0, "duration": 2, "count": 1, "perContact": 1 },
        { "role": "emit", "onset": 0, "duration": 0, "channels": [{ "concept": "u.magic:s1", "weight": 1, "value": 1 }] },
        { "role": "emit", "onset": 0, "duration": 0, "channels": [{ "concept": "u.magic:s2", "weight": 1, "value": 1 }] },
        { "role": "emit", "onset": 0, "duration": 0, "channels": [{ "concept": "u.magic:s3", "weight": 1, "value": 1 }] },
        { "role": "emit", "onset": 0, "duration": 0, "channels": [{ "concept": "u.magic:s4", "weight": 1, "value": 1 }] },
        { "role": "port", "onset": 0, "port": 0 }
      ],
      "entry": [0.1, 0.2, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1],
      "edges": [
        { "from": 1, "event": "contact", "to": 3, "weight": 0.5 },
        { "from": 3, "event": "start", "to": 4, "weight": 0.5 }
      ]
    })");

    SpellData canon = canonicalizeSpell(raw, &reg, "u.magic");
    EXPECT_LE(canon.nodes.size(), kSpellNodes);
    uint32_t drivers = 0, leaves = 0;
    for (const auto& n : canon.nodes) {
        if (isDriverRole(n.role)) drivers++;
        else leaves++;
        EXPECT_NE(n.role, OGMR_ROLE_MODULATE); // sub-instant modulate must be pruned in canonical form
    }
    EXPECT_LE(drivers, kSpellDrivers);
    EXPECT_LE(leaves, kSpellLeaves);
    // Only driver -> leaf edges survive (leaf -> leaf edge 3->4 dropped)
    for (const auto& e : canon.edges) {
        EXPECT_TRUE(isDriverRole(canon.nodes[static_cast<size_t>(e.from)].role));
        EXPECT_TRUE(isLeafRole(canon.nodes[static_cast<size_t>(e.to)].role));
        EXPECT_LT(e.from, e.to);
    }
}

TEST(MagicCanonicalUnit, PermutationInvarianceDefDeduplicationAndIdempotence) {
    auto reg = makeTestRegistry();

    // Magic A: two identical defs (not deduplicated) wired in one order
    auto rawA = mustParse(R"({
      "format": "ogmr/0.8",
      "lexicon": "u.magic",
      "defs": [
        {
          "nodes": [
            { "role": "propagate", "onset": 0, "duration": 1, "count": 1, "perContact": 1 },
            { "role": "port", "onset": 0, "port": 0 },
            { "role": "port", "onset": 0, "port": 1 }
          ],
          "entry": [1, 0, 0],
          "edges": [
            { "from": 0, "event": "contact", "to": 1, "weight": 0.5 },
            { "from": 0, "event": "expire", "to": 2, "weight": 0.5 }
          ]
        },
        {
          "nodes": [{ "role": "emit", "onset": 0, "duration": 0, "channels": [{ "concept": "u.magic:s1", "weight": 1, "value": 1 }] }],
          "entry": [1],
          "edges": []
        },
        {
          "nodes": [{ "role": "emit", "onset": 0, "duration": 0, "channels": [{ "concept": "u.magic:s1", "weight": 1, "value": 1 }] }],
          "entry": [1],
          "edges": []
        }
      ],
      "instances": [
        { "spell": 0, "join": "each", "window": 1 },
        { "spell": 1, "join": "each", "window": 1 },
        { "spell": 2, "join": "each", "window": 1 }
      ],
      "entry": [1, 0, 0],
      "links": [
        { "from": { "instance": 0, "port": 0 }, "to": 1, "weight": 1 },
        { "from": { "instance": 0, "port": 1 }, "to": 2, "weight": 1 }
      ]
    })");

    // Magic B: reversed def order, reversed port numbering, and swapped child instance indices (topological DAG)
    auto rawB = mustParse(R"({
      "format": "ogmr/0.8",
      "lexicon": "u.magic",
      "defs": [
        {
          "nodes": [{ "role": "emit", "onset": 0, "duration": 0, "channels": [{ "concept": "u.magic:s1", "weight": 1, "value": 1 }] }],
          "entry": [1],
          "edges": []
        },
        {
          "nodes": [
            { "role": "propagate", "onset": 0, "duration": 1, "count": 1, "perContact": 1 },
            { "role": "port", "onset": 0, "port": 1 },
            { "role": "port", "onset": 0, "port": 0 }
          ],
          "entry": [1, 0, 0],
          "edges": [
            { "from": 0, "event": "expire", "to": 1, "weight": 0.5 },
            { "from": 0, "event": "contact", "to": 2, "weight": 0.5 }
          ]
        }
      ],
      "instances": [
        { "spell": 1, "join": "each", "window": 1 },
        { "spell": 0, "join": "each", "window": 1 },
        { "spell": 0, "join": "each", "window": 1 }
      ],
      "entry": [1, 0, 0],
      "links": [
        { "from": { "instance": 0, "port": 1 }, "to": 1, "weight": 1 },
        { "from": { "instance": 0, "port": 0 }, "to": 2, "weight": 1 }
      ]
    })");

    MagicData canonA = canonicalizeMagic(rawA, &reg);
    MagicData canonB = canonicalizeMagic(rawB, &reg);

    // Duplicate SpellDefs must be deduplicated from 3 -> 2
    EXPECT_EQ(canonA.defs.size(), 2u);
    EXPECT_EQ(canonB.defs.size(), 2u);
    EXPECT_TRUE(hashEqual(magicHash(canonA), magicHash(canonB)));
    EXPECT_EQ(canonicalJson(magicToJson(canonA)), canonicalJson(magicToJson(canonB)));

    // Idempotence & strict validity of canonical output
    JsonValue canonJsonVal = magicToJson(canonA);
    EXPECT_TRUE(validateMagicJson(canonJsonVal, reg).empty());
    MagicData canonA2 = canonicalizeMagic(canonJsonVal, &reg);
    EXPECT_TRUE(hashEqual(magicHash(canonA), magicHash(canonA2)));
}
