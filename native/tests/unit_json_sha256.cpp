#include "alloc.hpp"
#include "json_canon.hpp"
#include "sha256.hpp"

#include <gtest/gtest.h>

#include <cmath>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <string>

using namespace ogmr::detail;

namespace {

struct TrackedAlloc {
    size_t allocs = 0;
    size_t frees = 0;
    size_t liveBytes = 0;

    static void* OGMR_CALL allocFn(void* ud, size_t sz, size_t /*align*/) {
        auto* t = static_cast<TrackedAlloc*>(ud);
        t->allocs++;
        t->liveBytes += sz;
        return std::malloc(sz);
    }
    static void* OGMR_CALL reallocFn(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t /*align*/) {
        auto* t = static_cast<TrackedAlloc*>(ud);
        t->liveBytes = t->liveBytes - oldSz + newSz;
        return std::realloc(ptr, newSz);
    }
    static void OGMR_CALL freeFn(void* ud, void* ptr, size_t sz, size_t /*align*/) {
        auto* t = static_cast<TrackedAlloc*>(ud);
        t->frees++;
        t->liveBytes -= sz;
        std::free(ptr);
    }

    AllocState state() noexcept {
        OgmrAllocator a{&allocFn, &reallocFn, &freeFn, this};
        return AllocState(&a);
    }
};

} // namespace

TEST(Sha256Unit, KnownNistVectorsAndStreaming) {
    EXPECT_EQ(
        hashToHex(sha256Bytes("")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    EXPECT_EQ(
        hashToHex(sha256Bytes("abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );

    const std::string longMsg = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    const OgmrHash oneShot = sha256Bytes(longMsg);
    EXPECT_EQ(
        hashToHex(oneShot),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );

    // Multi-chunk streaming must match one-shot identically
    Sha256 s;
    s.update(longMsg.substr(0, 7));
    s.update(longMsg.substr(7, 29));
    s.update(longMsg.substr(36));
    const OgmrHash streamed = s.finalize();
    EXPECT_TRUE(hashEqual(oneShot, streamed));

    OgmrHash roundTrip{};
    ASSERT_TRUE(hexToHash(hashToHex(oneShot), roundTrip));
    EXPECT_TRUE(hashEqual(oneShot, roundTrip));

    EXPECT_FALSE(hexToHash("short", roundTrip));
    EXPECT_FALSE(hexToHash(std::string(64, 'z'), roundTrip));
}

TEST(JsonCanonUnit, R12AndEcmaNumberFormatting) {
    EXPECT_DOUBLE_EQ(r12(-0.0), 0.0);
    EXPECT_FALSE(std::signbit(r12(-0.0)));
    EXPECT_DOUBLE_EQ(r12(std::numeric_limits<double>::quiet_NaN()), 0.0);
    EXPECT_DOUBLE_EQ(r12(std::numeric_limits<double>::infinity()), 0.0);
    EXPECT_DOUBLE_EQ(r12(0.1 + 0.2), 0.3);

    auto fmt = [](double x) {
        std::string s;
        appendEcmaNumber(s, r12(x));
        return s;
    };
    EXPECT_EQ(fmt(0.0), "0");
    EXPECT_EQ(fmt(-0.0), "0");
    EXPECT_EQ(fmt(1.0), "1");
    EXPECT_EQ(fmt(0.1 + 0.2), "0.3");
    EXPECT_EQ(fmt(1e-6), "0.000001");
    EXPECT_EQ(fmt(1e-7), "1e-7");
    EXPECT_EQ(fmt(1e20), "100000000000000000000");
    EXPECT_EQ(fmt(1e21), "1e+21");
    EXPECT_EQ(fmt(-42.5), "-42.5");
}

TEST(JsonCanonUnit, Utf16KeyOrderingAndCanonicalization) {
    // U+1F600 (UTF-16 surrogate 0xD83D 0xDE00) sorts BEFORE U+FF01 (UTF-16 0xFF01),
    // even though UTF-8 byte order puts 0xF0 after 0xEF!
    const std::string emoji = "\xF0\x9F\x98\x80";     // U+1F600
    const std::string fullwidth = "\xEF\xBC\x81";     // U+FF01
    EXPECT_TRUE(utf16Less(emoji, fullwidth));
    EXPECT_FALSE(utf16Less(fullwidth, emoji));

    JsonValue obj = JsonValue::makeObject();
    obj.set("b", JsonValue(0.1 + 0.2));
    obj.set(fullwidth, JsonValue(2));
    obj.set(emoji, JsonValue(1));
    obj.set("a", JsonValue(-0.0));

    const std::string canon = canonicalJson(obj);
    EXPECT_EQ(canon, "{\"a\":0,\"b\":0.3,\"" + emoji + "\":1,\"" + fullwidth + "\":2}");
}

TEST(JsonCanonUnit, CustomAllocatorYyjsonAndByteBufZeroLeaks) {
    TrackedAlloc ta;
    {
        AllocState alc = ta.state();
        std::string err;
        auto parsed = parseJson(R"({"x":[1,2,3],"nested":{"k":"v"}})", alc, &err);
        ASSERT_TRUE(parsed.has_value()) << err;
        EXPECT_EQ(canonicalJson(*parsed), R"({"nested":{"k":"v"},"x":[1,2,3]})");

        auto bad = parseJson("{not valid json", alc, &err);
        EXPECT_FALSE(bad.has_value());
        EXPECT_FALSE(err.empty());

        // ByteBuf must propagate AllocState on copy, move, and grow with zero leaks
        ByteBuf a(alc);
        const char payload1[] = "hello-locus";
        a.assign(payload1, sizeof(payload1));
        ByteBuf b = a; // copy ctor
        ByteBuf c(alc);
        c = b;         // copy assign
        const char payload2[] = "much-longer-locus-payload-to-force-reallocation";
        c.assign(payload2, sizeof(payload2));
        ByteBuf d = std::move(c);
        EXPECT_EQ(d.size(), sizeof(payload2));
        EXPECT_EQ(std::memcmp(d.data(), payload2, sizeof(payload2)), 0);
    }
    EXPECT_GT(ta.allocs, 0u);
    EXPECT_EQ(ta.allocs, ta.frees);
    EXPECT_EQ(ta.liveBytes, 0u);
}
