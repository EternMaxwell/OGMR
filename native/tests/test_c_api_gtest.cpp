#include "ogmr/ogmr.h"

#include <gtest/gtest.h>

#include <atomic>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <map>
#include <mutex>
#include <new>
#include <thread>
#include <vector>

extern "C" int ogmr_c11_smoke_test(void);

namespace {

/* ========================================================================= */
/* Strict Custom Allocator Enforcing ALL OgmrAllocator TCB Contracts         */
/* ========================================================================= */

struct AllocRecord {
    size_t size = 0;
    size_t align = 0;
};

struct TrackingAllocator {
    std::mutex mu;
    std::map<void*, AllocRecord> live;
    size_t allocCount = 0;
    size_t reallocCount = 0;
    size_t deallocCount = 0;
    size_t contractViolations = 0;
    // OOM fault injection: if failAtCall != SIZE_MAX, fail the N-th alloc/realloc call (0-based)
    size_t totalAllocOps = 0;
    size_t failAtCall = std::numeric_limits<size_t>::max();

    static void* alignedMalloc(size_t size, size_t align) {
        if (align < alignof(void*)) align = alignof(void*);
        return ::operator new(size, std::align_val_t{align}, std::nothrow);
    }

    static void alignedFree(void* ptr, size_t align) {
        if (align < alignof(void*)) align = alignof(void*);
        ::operator delete(ptr, std::align_val_t{align});
    }

    static void* OGMR_CALL doAlloc(void* ud, size_t size, size_t align) {
        auto* self = static_cast<TrackingAllocator*>(ud);
        std::lock_guard<std::mutex> lk(self->mu);
        if (size == 0 || align == 0 || !std::has_single_bit(align)) {
            ++self->contractViolations;
            return nullptr;
        }
        const size_t opIdx = self->totalAllocOps++;
        if (opIdx >= self->failAtCall) {
            return nullptr;
        }
        void* p = alignedMalloc(size, align);
        if (!p) return nullptr;
        if ((reinterpret_cast<uintptr_t>(p) % align) != 0) {
            ++self->contractViolations;
        }
        self->live[p] = AllocRecord{size, align};
        ++self->allocCount;
        return p;
    }

    static void* OGMR_CALL doRealloc(void* ud, void* ptr, size_t oldSize, size_t newSize, size_t align) {
        auto* self = static_cast<TrackingAllocator*>(ud);
        std::lock_guard<std::mutex> lk(self->mu);
        if (!ptr || oldSize == 0 || newSize == 0 || align == 0 || !std::has_single_bit(align)) {
            ++self->contractViolations;
            return nullptr;
        }
        auto it = self->live.find(ptr);
        if (it == self->live.end() || it->second.size != oldSize || it->second.align != align) {
            ++self->contractViolations;
            return nullptr;
        }
        const size_t opIdx = self->totalAllocOps++;
        if (opIdx >= self->failAtCall) {
            // Contract: leave ptr untouched on NULL failure!
            return nullptr;
        }
        void* next = alignedMalloc(newSize, align);
        if (!next) return nullptr;
        std::memcpy(next, ptr, oldSize < newSize ? oldSize : newSize);
        self->live.erase(it);
        alignedFree(ptr, align);
        self->live[next] = AllocRecord{newSize, align};
        ++self->reallocCount;
        return next;
    }

    static void OGMR_CALL doDealloc(void* ud, void* ptr, size_t size, size_t align) {
        auto* self = static_cast<TrackingAllocator*>(ud);
        std::lock_guard<std::mutex> lk(self->mu);
        if (!ptr || size == 0 || align == 0 || !std::has_single_bit(align)) {
            ++self->contractViolations;
            return;
        }
        auto it = self->live.find(ptr);
        if (it == self->live.end() || it->second.size != size || it->second.align != align) {
            ++self->contractViolations;
            return;
        }
        self->live.erase(it);
        alignedFree(ptr, align);
        ++self->deallocCount;
    }

    OgmrAllocator vtable() {
        return OgmrAllocator{this, doAlloc, doRealloc, doDealloc};
    }

    bool clean() {
        std::lock_guard<std::mutex> lk(mu);
        return live.empty() && contractViolations == 0;
    }
};

static OgmrStringView sv(const char* s) {
    return OgmrStringView{s, OGMR_STRLEN};
}

} // namespace

/* ========================================================================= */
/* 1. Pure C11 Fixture Smoke Test                                            */
/* ========================================================================= */

TEST(CApiAbi, PureC11FixtureSmoke) {
    EXPECT_EQ(ogmr_c11_smoke_test(), 0);
}

/* ========================================================================= */
/* 2. Custom Allocator TCB Contract, Reallocate Growth & Zero Leaks          */
/* ========================================================================= */

TEST(CApiTcb, CustomAllocatorContractAndReallocate) {
    TrackingAllocator ta;
    OgmrAllocator allocVt = ta.vtable();
    OgmrContextDesc cdesc{&allocVt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("energy"), &m), OGMR_STATUS_OK);
    OgmrConceptDesc conceptDesc{sv("beam"), m, 0u, nullptr};
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &conceptDesc, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeDesc n0{m, 0, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc n1{0, c, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId id0 = 0, id1 = 0;
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &n0, &id0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &n1, &id1), OGMR_STATUS_OK);
    OgmrChannelDesc chd{id0, id1, OGMR_EXIT_KIND_NONE, 1.0, std::numeric_limits<double>::infinity()};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &chd), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    // Exercise large heap locus (48 -> 128 bytes) to trigger OgmrAllocator::reallocate!
    struct LocusGrowWorld {
        std::vector<uint8_t> big48 = std::vector<uint8_t>(48, 0xAB);
        std::vector<uint8_t> big128 = std::vector<uint8_t>(128, 0xCD);
        size_t seenSizeOnOut = 0;
        bool allAligned = true;
    } world;

    OgmrAdapter adp{};
    adp.userdata = &world;
    adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->locus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->locus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            EXPECT_EQ(ogmrOpenContextSetLocus(octx, OgmrBytesView{w->big48.data(), w->big48.size()}),
                      OGMR_STATUS_OK);
            // Grow heap locus buffer in place via reallocate (48 -> 128 bytes)
            EXPECT_EQ(ogmrOpenContextSetLocus(octx, OgmrBytesView{w->big128.data(), w->big128.size()}),
                      OGMR_STATUS_OK);
        } else {
            w->seenSizeOnOut = info->locus.size;
        }
        return std::numeric_limits<double>::infinity();
    };
    adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->locus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->locus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            EXPECT_EQ(ogmrStepContextClose(sctx), OGMR_STATUS_OK);
            return 10.0;
        }
        return info->budget;
    };
    adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
        auto* w = static_cast<LocusGrowWorld*>(ud);
        if (info->locus.size > 0 &&
            (reinterpret_cast<uintptr_t>(info->locus.data) % alignof(std::max_align_t)) != 0) {
            w->allAligned = false;
        }
    };

    OgmrRun run = nullptr;
    ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
    // Arbitrary release order: release Context, Lexicon, Graph BEFORE Run!
    ogmrContextRelease(ctx);
    ogmrLexiconRelease(lex);
    ogmrGraphRelease(g);

    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
    EXPECT_EQ(world.seenSizeOnOut, 128u);
    EXPECT_TRUE(world.allAligned);
    ogmrRunRelease(run);

    EXPECT_GT(ta.allocCount, 0u);
    EXPECT_GT(ta.reallocCount, 0u);
    EXPECT_TRUE(ta.clean()) << "contractViolations=" << ta.contractViolations
                            << " live=" << ta.live.size();
}

/* ========================================================================= */
/* 3. OOM Fault Injection at Every Allocation Site (Zero Leaks, Rollback)    */
/* ========================================================================= */

TEST(CApiTcb, OomFaultInjectionZeroLeaksAndAtomicRollback) {
    auto runFullPipeline = [](size_t failAt, size_t& outOps) -> OgmrStatus {
        TrackingAllocator ta;
        ta.failAtCall = failAt;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cdesc{&vt, 0u, 0.0};

        OgmrContext ctx = nullptr;
        OgmrStatus st = ogmrContextCreate(&cdesc, &ctx);
        if (st != OGMR_STATUS_OK) {
            EXPECT_EQ(ctx, nullptr);
            EXPECT_TRUE(ta.clean());
            outOps = ta.totalAllocOps;
            return st;
        }

        OgmrLexiconBuilder lb1 = nullptr;
        st = ogmrLexiconBuilderCreate(ctx, &lb1);
        OgmrMeasureId mA = 0, mB = 0;
        OgmrConceptId cAct = 0;
        OgmrLexicon lex1 = nullptr;
        OgmrLexiconBuilder lb2 = nullptr;
        OgmrLexicon lex2 = nullptr;
        OgmrPatternBuilder pb = nullptr;
        OgmrPattern pat = nullptr;
        OgmrCompositionBuilder cb = nullptr;
        OgmrGraph graph = nullptr;
        OgmrRun run = nullptr;

        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderAddMeasure(lb1, sv("m_alpha_long_name_for_heap"), &mA);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderAddMeasure(lb1, sv("m_beta_long_name_for_heap"), &mB);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderAddConversion(lb1, mA, mB, 1.0, 0.1);
        if (st == OGMR_STATUS_OK) {
            OgmrRange rng{0.0, 10.0};
            OgmrConceptDesc cd{sv("concept_act_long_heap_str"), mB, 1u, &rng};
            st = ogmrLexiconBuilderAddConcept(lb1, &cd, &cAct);
        }
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderBuild(lb1, &lex1);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderCreate(ctx, &lb2);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderImport(lb2, lex1);
        if (st == OGMR_STATUS_OK) st = ogmrLexiconBuilderBuild(lb2, &lex2);
        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderCreate(lex2, &pb);
        OgmrNodeId n0 = 0, n1 = 0;
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc d0{mA, 0, 0.0, 0.0, 0u, nullptr};
            st = ogmrPatternBuilderAddNode(pb, &d0, &n0);
        }
        if (st == OGMR_STATUS_OK) {
            double p = 5.0;
            OgmrNodeDesc d1{0, cAct, 0.0, 0.0, 1u, &p};
            st = ogmrPatternBuilderAddNode(pb, &d1, &n1);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, std::numeric_limits<double>::infinity()};
            st = ogmrPatternBuilderAddChannel(pb, &ch);
        }
        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderBuild(pb, &pat);
        if (st == OGMR_STATUS_OK) st = ogmrCompositionBuilderCreate(lex2, &cb);
        OgmrInstanceId inst = 0;
        if (st == OGMR_STATUS_OK) st = ogmrCompositionBuilderAddInstance(cb, pat, &inst);
        if (st == OGMR_STATUS_OK) st = ogmrCompositionBuilderBuildGraph(cb, &graph);

        OgmrAdapter adp{};
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
            return std::numeric_limits<double>::infinity();
        };
        adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 10.0;
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        std::vector<uint8_t> initLoc(48, 0x77);
        OgmrRunDesc rdesc{OgmrBytesView{initLoc.data(), initLoc.size()}, 1u, OGMR_STEP_MODE_FIXED};
        if (st == OGMR_STATUS_OK) st = ogmrRunCreate(graph, &adp, &rdesc, &run);
        if (st == OGMR_STATUS_OK) st = ogmrRunStep(run, 1.0);

        ogmrRunRelease(run);
        ogmrGraphRelease(graph);
        ogmrCompositionBuilderRelease(cb);
        ogmrPatternRelease(pat);
        ogmrPatternBuilderRelease(pb);
        ogmrLexiconRelease(lex2);
        ogmrLexiconBuilderRelease(lb2);
        ogmrLexiconRelease(lex1);
        ogmrLexiconBuilderRelease(lb1);
        ogmrContextRelease(ctx);

        EXPECT_TRUE(ta.clean()) << "Leak or violation at failAt=" << failAt
                                << " live=" << ta.live.size()
                                << " violations=" << ta.contractViolations;
        outOps = ta.totalAllocOps;
        return st;
    };

    size_t totalOps = 0;
    ASSERT_EQ(runFullPipeline(std::numeric_limits<size_t>::max(), totalOps), OGMR_STATUS_OK);
    ASSERT_GT(totalOps, 10u);

    for (size_t k = 0; k < totalOps; ++k) {
        size_t ignored = 0;
        OgmrStatus st = runFullPipeline(k, ignored);
        EXPECT_EQ(st, OGMR_STATUS_OUT_OF_MEMORY) << "Expected OOM at allocation index k=" << k;
    }
}

/* ========================================================================= */
/* 4. Unconditional *out* Clearing, Null-Safe Release, Spans & OGMR_STRLEN   */
/* ========================================================================= */

TEST(CApiTcb, OutputClearingNullSafeReleaseAndSpans) {
    // All 8 Release(NULL) + GetState(NULL) + ChannelGetRun(NULL)
    ogmrContextRelease(nullptr);
    ogmrLexiconBuilderRelease(nullptr);
    ogmrLexiconRelease(nullptr);
    ogmrPatternBuilderRelease(nullptr);
    ogmrPatternRelease(nullptr);
    ogmrCompositionBuilderRelease(nullptr);
    ogmrGraphRelease(nullptr);
    ogmrRunRelease(nullptr);
    EXPECT_EQ(ogmrRunGetState(nullptr), OGMR_RUN_STATE_FINISHED);
    EXPECT_EQ(ogmrChannelGetRun(nullptr), nullptr);
    EXPECT_EQ(ogmrChannelWake(nullptr), OGMR_STATUS_INVALID_ARGUMENT);

    // Output pointer clearing even on failure
    OgmrContext poisonCtx = reinterpret_cast<OgmrContext>(0x1234);
    OgmrContextDesc badCtxDesc{nullptr, 0u, -1.0};
    EXPECT_EQ(ogmrContextCreate(&badCtxDesc, &poisonCtx), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(poisonCtx, nullptr);

    OgmrContextDesc nanEpsDesc{nullptr, 0u, std::numeric_limits<double>::quiet_NaN()};
    poisonCtx = reinterpret_cast<OgmrContext>(0x1234);
    EXPECT_EQ(ogmrContextCreate(&nanEpsDesc, &poisonCtx), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(poisonCtx, nullptr);

    OgmrAllocator incompleteAlloc{nullptr, nullptr, nullptr, nullptr};
    OgmrContextDesc badAllocDesc{&incompleteAlloc, 0u, 0.0};
    poisonCtx = reinterpret_cast<OgmrContext>(0x1234);
    EXPECT_EQ(ogmrContextCreate(&badAllocDesc, &poisonCtx), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(poisonCtx, nullptr);

    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);

    OgmrLexiconBuilder lb = reinterpret_cast<OgmrLexiconBuilder>(0x5678);
    EXPECT_EQ(ogmrLexiconBuilderCreate(nullptr, &lb), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(lb, nullptr);
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);

    // Invalid OgmrStringView cases: empty, NULL with non-zero, NULL with OGMR_STRLEN
    OgmrMeasureId mid = 999u;
    EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, OgmrStringView{nullptr, OGMR_STRLEN}, &mid),
              OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(mid, OGMR_MEASURE_ID_NONE);

    mid = 999u;
    EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, OgmrStringView{"", OGMR_STRLEN}, &mid),
              OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(mid, OGMR_MEASURE_ID_NONE);

    mid = 999u;
    EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, OgmrStringView{nullptr, 4u}, &mid),
              OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(mid, OGMR_MEASURE_ID_NONE);

    // Explicit non-NUL-terminated string slice
    const char rawBuf[4] = {'m', 'a', 'n', 'a'};
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, OgmrStringView{rawBuf, 4u}, &mid), OGMR_STATUS_OK);
    EXPECT_NE(mid, OGMR_MEASURE_ID_NONE);

    // Duplicate name with OGMR_STRLEN collides with explicit slice
    OgmrMeasureId midDup = 777u;
    EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &midDup), OGMR_STATUS_ALREADY_EXISTS);
    EXPECT_EQ(midDup, OGMR_MEASURE_ID_NONE);

    // Count-before-pointer span validation: paramRangeCount > 0 && paramRanges == NULL
    OgmrConceptId cid = 888u;
    OgmrConceptDesc badSpan{sv("c1"), mid, 2u, nullptr};
    EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &badSpan, &cid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(cid, OGMR_CONCEPT_ID_NONE);

    // Invalid OgmrRange: NaN, min == +inf, max == -inf, min > max
    OgmrRange badRanges[4] = {
        {std::numeric_limits<double>::quiet_NaN(), 1.0},
        {std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity()},
        {-std::numeric_limits<double>::infinity(), -std::numeric_limits<double>::infinity()},
        {5.0, 2.0}
    };
    for (int i = 0; i < 4; ++i) {
        OgmrConceptDesc cd{sv("bad_rng"), mid, 1u, &badRanges[i]};
        cid = 123u;
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cid), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(cid, OGMR_CONCEPT_ID_NONE);
    }

    // Valid unbounded ranges: [-inf, +inf], [-inf, 10], [0, +inf]
    OgmrRange okRanges[3] = {
        {-std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity()},
        {-std::numeric_limits<double>::infinity(), 10.0},
        {0.0, std::numeric_limits<double>::infinity()}
    };
    // Separate Measure/Concept namespaces: concept named "mana" is ALLOWED!
    OgmrConceptDesc okConcept{sv("mana"), mid, 3u, okRanges};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &okConcept, &cid), OGMR_STATUS_OK);
    EXPECT_NE(cid, OGMR_CONCEPT_ID_NONE);

    // Precedence in AddConcept: unknown non-zero measureId -> NOT_FOUND BEFORE duplicate name ALREADY_EXISTS!
    OgmrConceptDesc precConcept{sv("mana"), 99999u, 0u, nullptr};
    OgmrConceptId cid2 = 55u;
    EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &precConcept, &cid2), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(cid2, OGMR_CONCEPT_ID_NONE);

    // Precedence in AddConversion: sentinel 0 -> INVALID_ARGUMENT, unknown non-zero -> NOT_FOUND
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, 0u, mid, 1.0, 0.0), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, mid, 99999u, 1.0, 0.0), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, mid, 99999u, 0.0, 0.0), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, mid, mid, 1.0, 1.0), OGMR_STATUS_INVALID_ARGUMENT);

    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 5. Lexicon Import Isolation, Atomic Collision & Composition Errors        */
/* ========================================================================= */

TEST(CApiTcb, ImportIsolationAndCompositionErrorMatrix) {
    OgmrContext ctx1 = nullptr, ctx2 = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx2), OGMR_STATUS_OK);

    // LexA in ctx1: "mana" (id1), "fire" (id2)
    OgmrLexiconBuilder lbA = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx1, &lbA), OGMR_STATUS_OK);
    OgmrMeasureId mManaA = 0, mFireA = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbA, sv("mana"), &mManaA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbA, sv("fire"), &mFireA), OGMR_STATUS_OK);
    OgmrConceptDesc cdBurn{sv("burn"), mFireA, 0u, nullptr};
    OgmrConceptId cBurn = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lbA, &cdBurn, &cBurn), OGMR_STATUS_OK);
    OgmrLexicon lexA = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbA, &lexA), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbA);

    // LexB in ctx1: independent "mana" (distinct Context ID!) -> collision on Import
    OgmrLexiconBuilder lbB = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx1, &lbB), OGMR_STATUS_OK);
    OgmrMeasureId mManaB = 0, mIceB = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbB, sv("mana"), &mManaB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbB, sv("ice"), &mIceB), OGMR_STATUS_OK);
    EXPECT_NE(mManaA, mManaB);
    OgmrLexicon lexB = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbB, &lexB), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbB);

    // LexOther in ctx2
    OgmrLexiconBuilder lbO = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx2, &lbO), OGMR_STATUS_OK);
    OgmrMeasureId mOther = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lbO, sv("other"), &mOther), OGMR_STATUS_OK);
    OgmrLexicon lexOther = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbO, &lexOther), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbO);

    // Import tests on merged builder
    OgmrLexiconBuilder lbM = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx1, &lbM), OGMR_STATUS_OK);
    // Cross-Context -> INVALID_ARGUMENT
    EXPECT_EQ(ogmrLexiconBuilderImport(lbM, lexOther), OGMR_STATUS_INVALID_ARGUMENT);
    // Valid import of lexA + diamond re-import of lexA -> OK (idempotent)
    ASSERT_EQ(ogmrLexiconBuilderImport(lbM, lexA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderImport(lbM, lexA), OGMR_STATUS_OK);
    // Conflicting distinct-ID "mana" from lexB -> ALREADY_EXISTS (atomic: "ice" must NOT be added!)
    EXPECT_EQ(ogmrLexiconBuilderImport(lbM, lexB), OGMR_STATUS_ALREADY_EXISTS);
    EXPECT_EQ(ogmrLexiconBuilderAddConversion(lbM, mManaA, mIceB, 1.0, 0.0), OGMR_STATUS_NOT_FOUND);
    OgmrLexicon lexM = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lbM, &lexM), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lbM);

    // Build Pattern in lexA (using mFireA + cBurn) and Pattern in lexOther (ctx2)
    OgmrPatternBuilder pbA = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lexA, &pbA), OGMR_STATUS_OK);
    // Verify bound-concept mismatch rejected with INVALID_ARGUMENT
    OgmrNodeDesc badMismatch{mManaA, cBurn, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId nid = 99u;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pbA, &badMismatch, &nid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(nid, OGMR_NODE_ID_NONE);
    // Verify valid auto-inherit measureId == 0
    OgmrNodeDesc okBurn{0u, cBurn, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pbA, &okBurn, &nid), OGMR_STATUS_OK);
    // Pattern allows 0 auto-IN (Build OK), BuildGraph requires >= 1 auto-IN (VALIDATION_FAILED)
    OgmrPattern patBurn = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pbA, &patBurn), OGMR_STATUS_OK);
    OgmrGraph badGraph = reinterpret_cast<OgmrGraph>(0x1);
    EXPECT_EQ(ogmrPatternBuilderBuildGraph(pbA, &badGraph), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(badGraph, nullptr);
    ogmrPatternBuilderRelease(pbA);

    OgmrPatternBuilder pbO = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lexOther, &pbO), OGMR_STATUS_OK);
    OgmrNodeDesc nOther{mOther, 0u, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pbO, &nOther, &nid), OGMR_STATUS_OK);
    OgmrPattern patOther = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pbO, &patOther), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pbO);

    // Composition under lexB: cross-Context patOther -> INVALID_ARGUMENT; missing mFireA/cBurn -> NOT_FOUND!
    OgmrCompositionBuilder cbB = nullptr;
    ASSERT_EQ(ogmrCompositionBuilderCreate(lexB, &cbB), OGMR_STATUS_OK);
    OgmrInstanceId iid = 77u;
    EXPECT_EQ(ogmrCompositionBuilderAddInstance(cbB, patOther, &iid), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(iid, OGMR_INSTANCE_ID_NONE);
    iid = 77u;
    EXPECT_EQ(ogmrCompositionBuilderAddInstance(cbB, patBurn, &iid), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(iid, OGMR_INSTANCE_ID_NONE);

    ogmrCompositionBuilderRelease(cbB);
    ogmrPatternRelease(patOther);
    ogmrPatternRelease(patBurn);
    ogmrLexiconRelease(lexM);
    ogmrLexiconRelease(lexOther);
    ogmrLexiconRelease(lexB);
    ogmrLexiconRelease(lexA);
    ogmrContextRelease(ctx2);
    ogmrContextRelease(ctx1);
}

/* ========================================================================= */
/* 6. Scoped Callback Token Firewall Matrix + Post-Return Token Expiration   */
/* ========================================================================= */

TEST(CApiTcb, ScopedTokenFirewallMatrixAndExpiration) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("act"), m, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // Graph: 2 auto-IN -> LIF(theta=10, leak=0) -> OUT(act) (with no REST/MATCH -> triggers OUT(NONE) + mergeLoci!)
    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dLif{m, 0u, 10.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
    const double kInf = std::numeric_limits<double>::infinity();
    OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct FirewallWorld {
        OgmrOpenContext savedOpen = nullptr;
        OgmrStepContext savedStep = nullptr;
        OgmrLocusSink savedSink = nullptr;
        OgmrChannel savedInCh = nullptr;
        OgmrChannel savedOutCh = nullptr;
        OgmrChannel savedOutNoneCh = nullptr;
        bool checkedInOpen = false;
        bool checkedInStep = false;
        bool checkedOutOpen = false;
        bool checkedOutStep = false;
        bool checkedOutNoneOpen = false;
        bool checkedOutNoneStep = false;
        bool checkedMerge = false;
    } fw;

    OgmrAdapter adp{};
    adp.userdata = &fw;
    adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
        auto* w = static_cast<FirewallWorld*>(ud);
        w->savedOpen = octx;
        const uint8_t b = 1;
        OgmrBytesView okView{&b, 1};
        OgmrBytesView badView{nullptr, 4};

        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            w->savedInCh = info->channel;
            EXPECT_EQ(ogmrOpenContextSetLocus(octx, badView), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOpenContextSetLocus(octx, okView), OGMR_STATUS_OK);
            w->checkedInOpen = true;
            return std::numeric_limits<double>::infinity();
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            w->savedOutCh = info->channel;
            EXPECT_EQ(ogmrOpenContextSetLocus(octx, badView), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrOpenContextSetLocus(octx, okView), OGMR_STATUS_OK);
            w->checkedOutOpen = true;
            return std::numeric_limits<double>::infinity();
        }
        // Terminal OUT(NONE): INVALID_STATE strictly precedes badView INVALID_ARGUMENT!
        w->savedOutNoneCh = info->channel;
        EXPECT_EQ(ogmrOpenContextSetLocus(octx, badView), OGMR_STATUS_INVALID_STATE);
        EXPECT_EQ(ogmrOpenContextSetLocus(octx, okView), OGMR_STATUS_INVALID_STATE);
        EXPECT_EQ(ogmrOpenContextClose(octx), OGMR_STATUS_INVALID_STATE);
        w->checkedOutNoneOpen = true;
        return -999.0; // ignored on OUT(NONE)
    };
    adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        auto* w = static_cast<FirewallWorld*>(ud);
        w->savedStep = sctx;
        const uint8_t b = 2;
        OgmrBytesView okView{&b, 1};
        OgmrBytesView badView{nullptr, 4};

        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            // IN rejects AddMatch with INVALID_STATE even for bad gain/view!
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, badView, -5.0), OGMR_STATUS_INVALID_STATE);
            EXPECT_EQ(ogmrStepContextSetLocus(sctx, okView), OGMR_STATUS_OK);
            EXPECT_EQ(ogmrStepContextClose(sctx), OGMR_STATUS_OK);
            w->checkedInStep = true;
            return 6.0; // 2 auto-IN * 6 = 12 -> fires 10, leaves 2 dead-state
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            // OUT(concept) rejects NaN / +-Inf / negative gain / bad view with INVALID_ARGUMENT
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, okView, -0.1), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, okView, std::numeric_limits<double>::quiet_NaN()),
                      OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, okView, std::numeric_limits<double>::infinity()),
                      OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, badView, 0.5), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, okView, 0.5), OGMR_STATUS_OK);
            w->checkedOutStep = true;
            return 4.0; // 6.0 remainder -> 3.0 match spill + 3.0 rest spill -> triggers OUT(NONE)!
        }
        // Terminal OUT(NONE): ALL 3 step actions return INVALID_STATE before arg checks!
        EXPECT_EQ(ogmrStepContextSetLocus(sctx, badView), OGMR_STATUS_INVALID_STATE);
        EXPECT_EQ(ogmrStepContextAddMatch(sctx, badView, -1.0), OGMR_STATUS_INVALID_STATE);
        EXPECT_EQ(ogmrStepContextClose(sctx), OGMR_STATUS_INVALID_STATE);
        w->checkedOutNoneStep = true;
        return 999.0; // ignored
    };
    adp.closeChannel = [](void*, const OgmrChannelClose*) {};
    adp.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
        auto* w = static_cast<FirewallWorld*>(ud);
        w->savedSink = sink;
        EXPECT_GE(count, 2u);
        EXPECT_NE(entries, nullptr);
        OgmrBytesView badView{nullptr, 2};
        EXPECT_EQ(ogmrLocusSinkWrite(sink, badView), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(ogmrLocusSinkWrite(sink, entries[0].locus), OGMR_STATUS_OK);
        w->checkedMerge = true;
        return OGMR_TRUE;
    };

    // NULL tokens return INVALID_ARGUMENT
    const uint8_t dummy = 0;
    OgmrBytesView dv{&dummy, 1};
    EXPECT_EQ(ogmrOpenContextSetLocus(nullptr, dv), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrOpenContextClose(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrStepContextSetLocus(nullptr, dv), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrStepContextAddMatch(nullptr, dv, 0.5), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrStepContextClose(nullptr), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrLocusSinkWrite(nullptr, dv), OGMR_STATUS_INVALID_ARGUMENT);

    OgmrRun run = nullptr;
    ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);

    EXPECT_TRUE(fw.checkedInOpen);
    EXPECT_TRUE(fw.checkedInStep);
    EXPECT_TRUE(fw.checkedOutOpen);
    EXPECT_TRUE(fw.checkedOutStep);
    EXPECT_TRUE(fw.checkedOutNoneOpen);
    EXPECT_TRUE(fw.checkedOutNoneStep);
    EXPECT_TRUE(fw.checkedMerge);

    // Expired post-return tokens MUST return INVALID_STATE (even with bad args!) while Run lives!
    OgmrBytesView badView{nullptr, 9};
    ASSERT_NE(fw.savedOpen, nullptr);
    ASSERT_NE(fw.savedStep, nullptr);
    ASSERT_NE(fw.savedSink, nullptr);
    EXPECT_EQ(ogmrOpenContextSetLocus(fw.savedOpen, badView), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrOpenContextClose(fw.savedOpen), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrStepContextSetLocus(fw.savedStep, badView), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrStepContextAddMatch(fw.savedStep, badView, -9.0), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrStepContextClose(fw.savedStep), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrLocusSinkWrite(fw.savedSink, badView), OGMR_STATUS_INVALID_STATE);

    // Arena-safe Wake & GetRun on closed IN, closed OUT(concept), and terminal OUT(NONE)
    EXPECT_EQ(ogmrChannelGetRun(fw.savedInCh), run);
    EXPECT_EQ(ogmrChannelGetRun(fw.savedOutCh), run);
    EXPECT_EQ(ogmrChannelGetRun(fw.savedOutNoneCh), run);
    EXPECT_EQ(ogmrChannelWake(fw.savedInCh), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrChannelWake(fw.savedOutCh), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrChannelWake(fw.savedOutNoneCh), OGMR_STATUS_INVALID_STATE);

    ogmrRunRelease(run);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 7. Zero-Callback Create/Release + Nested A -> B -> A Reentrancy           */
/* ========================================================================= */

TEST(CApiTcb, ZeroCallbackCreateReleaseAndNestedReentrancyABA) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("act"), m, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, std::numeric_limits<double>::infinity()};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    // 7a. Zero-callback Create / Release (callbacks MUST NOT fire)
    int cbCount = 0;
    OgmrAdapter countingAdp{};
    countingAdp.userdata = &cbCount;
    countingAdp.openChannel = [](void* ud, const OgmrChannelOpen*, OgmrOpenContext) -> double {
        ++(*static_cast<int*>(ud));
        return 1.0;
    };
    countingAdp.stepChannel = [](void* ud, const OgmrChannelStep*, OgmrStepContext) -> double {
        ++(*static_cast<int*>(ud));
        return 0.0;
    };
    countingAdp.closeChannel = [](void* ud, const OgmrChannelClose*) {
        ++(*static_cast<int*>(ud));
    };

    OgmrRun untouchedRun = nullptr;
    ASSERT_EQ(ogmrRunCreate(g, &countingAdp, nullptr, &untouchedRun), OGMR_STATUS_OK);
    EXPECT_EQ(cbCount, 0);
    ogmrRunRelease(untouchedRun);
    EXPECT_EQ(cbCount, 0);

    // 7b. Nested cross-run A -> B -> A reentrancy + C independent
    struct NestedState {
        OgmrRun runA = nullptr;
        OgmrRun runB = nullptr;
        OgmrRun runC = nullptr;
        OgmrChannel chA = nullptr;
        OgmrChannel chB = nullptr;
        bool bEntered = false;
        bool cStepped = false;
    } ns;

    OgmrAdapter adpC{};
    adpC.userdata = &ns;
    adpC.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
        return std::numeric_limits<double>::infinity();
    };
    adpC.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        auto* s = static_cast<NestedState*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            s->cStepped = true;
            (void)ogmrStepContextClose(sctx);
            return 1.0;
        }
        return info->budget;
    };
    adpC.closeChannel = [](void*, const OgmrChannelClose*) {};

    OgmrAdapter adpB{};
    adpB.userdata = &ns;
    adpB.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
        auto* s = static_cast<NestedState*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            s->chB = info->channel;
            s->bEntered = true;
            // Inside A -> B: BOTH A and B are blocked with REENTRANT_CALL (even with dTau = -1.0)!
            EXPECT_EQ(ogmrRunStep(s->runA, -1.0), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrRunCancel(s->runA), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrChannelWake(s->chA), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrRunStep(s->runB, -1.0), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrRunCancel(s->runB), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrChannelWake(s->chB), OGMR_STATUS_REENTRANT_CALL);
            // Defensive: ogmrRunRelease(runA) during A's callback stack is a safe no-op!
            ogmrRunRelease(s->runA);
            // Distinct run C is completely unblocked!
            EXPECT_EQ(ogmrRunStep(s->runC, 1.0), OGMR_STATUS_OK);
        }
        return std::numeric_limits<double>::infinity();
    };
    adpB.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            (void)ogmrStepContextClose(sctx);
            return 1.0;
        }
        return info->budget;
    };
    adpB.closeChannel = [](void*, const OgmrChannelClose*) {};

    OgmrAdapter adpA{};
    adpA.userdata = &ns;
    adpA.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
        auto* s = static_cast<NestedState*>(ud);
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            s->chA = info->channel;
            EXPECT_EQ(ogmrRunStep(s->runB, 1.0), OGMR_STATUS_OK);
        }
        return std::numeric_limits<double>::infinity();
    };
    adpA.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            (void)ogmrStepContextClose(sctx);
            return 1.0;
        }
        return info->budget;
    };
    adpA.closeChannel = [](void*, const OgmrChannelClose*) {};

    ASSERT_EQ(ogmrRunCreate(g, &adpA, nullptr, &ns.runA), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunCreate(g, &adpB, nullptr, &ns.runB), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunCreate(g, &adpC, nullptr, &ns.runC), OGMR_STATUS_OK);

    ASSERT_EQ(ogmrRunStep(ns.runA, 1.0), OGMR_STATUS_OK);
    EXPECT_TRUE(ns.bEntered);
    EXPECT_TRUE(ns.cStepped);
    EXPECT_EQ(ogmrRunGetState(ns.runA), OGMR_RUN_STATE_FINISHED);
    EXPECT_EQ(ogmrRunGetState(ns.runB), OGMR_RUN_STATE_FINISHED);
    EXPECT_EQ(ogmrRunGetState(ns.runC), OGMR_RUN_STATE_FINISHED);

    ogmrRunRelease(ns.runA);
    ogmrRunRelease(ns.runB);
    ogmrRunRelease(ns.runC);
    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 8. Multithreaded Lock-Free Concurrent Read Sharing of Immutable Assets    */
/* ========================================================================= */

TEST(CApiTcb, MultithreadedImmutableAssetSharing) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m1 = 0, m2 = 0;
    OgmrConceptId c = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m1"), &m1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m2"), &m2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, m1, m2, 0.8, 0.1), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("strike"), m2, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &c), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId n0 = 0, n1 = 0;
    OgmrNodeDesc d0{m1, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
    OgmrChannelDesc ch{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, std::numeric_limits<double>::infinity()};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch), OGMR_STATUS_OK);
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    constexpr int kThreads = 8;
    constexpr int kRunsPerThread = 64;
    std::atomic<int> passed{0};
    std::vector<std::thread> workers;
    workers.reserve(kThreads);

    for (int t = 0; t < kThreads; ++t) {
        workers.emplace_back([&, t]() {
            for (int r = 0; r < kRunsPerThread; ++r) {
                double absorbed = 0.0;
                OgmrAdapter adp{};
                adp.userdata = &absorbed;
                adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
                    return std::numeric_limits<double>::infinity();
                };
                adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                    if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                        (void)ogmrStepContextClose(sctx);
                        return 100.0;
                    }
                    if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                        *static_cast<double*>(ud) += info->budget;
                        return info->budget;
                    }
                    return 0.0;
                };
                adp.closeChannel = [](void*, const OgmrChannelClose*) {};

                OgmrRunDesc rdesc{{nullptr, 0}, static_cast<uint64_t>(t * 1000 + r), OGMR_STEP_MODE_FIXED};
                OgmrRun run = nullptr;
                if (ogmrRunCreate(graph, &adp, &rdesc, &run) == OGMR_STATUS_OK &&
                    ogmrRunStep(run, 1.0) == OGMR_STATUS_OK &&
                    ogmrRunGetState(run) == OGMR_RUN_STATE_FINISHED &&
                    std::fabs(absorbed - 80.0) < 1e-12) {
                    passed.fetch_add(1, std::memory_order_relaxed);
                }
                ogmrRunRelease(run);
            }
        });
    }
    for (auto& th : workers) th.join();
    EXPECT_EQ(passed.load(), kThreads * kRunsPerThread);

    ogmrGraphRelease(graph);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

/* ========================================================================= */
/* 9. Round 1A/1B Adversarial Regression Suite (ABI, OOM, Tokens, Reentry)   */
/* ========================================================================= */

TEST(CApiTcb, ScopedTokensNeverAliasAcrossConsecutiveCallbacksOrAfterRelease) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    OgmrConceptId cAct = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("act"), m, 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &cAct), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    // 2 auto-IN -> shared LIF (triggers 2 OPENs, 2 STEPs, and mergeLoci on tick 1 & tick 2!) -> OUT(act)
    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeId nIn1 = 0, nIn2 = 0, nLif = 0, nOut = 0;
    OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dLif{m, 0u, 100.0, 0.0, 0u, nullptr};
    OgmrNodeDesc dOut{0u, cAct, 0.0, 0.0, 0u, nullptr};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
    const double kInf = std::numeric_limits<double>::infinity();
    OgmrChannelDesc e1{nIn1, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e2{nIn2, nLif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    OgmrChannelDesc e3{nLif, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e3), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct AliasState {
        OgmrOpenContext savedOpen1 = nullptr;
        OgmrStepContext savedStep1 = nullptr;
        OgmrLocusSink   savedSink1 = nullptr;
        int openCalls = 0;
        int stepCalls = 0;
        int mergeCalls = 0;
        OgmrStatus openAliasClose = OGMR_STATUS_OK;
        OgmrStatus openAliasSetLocus = OGMR_STATUS_OK;
        OgmrStatus stepAliasClose = OGMR_STATUS_OK;
        OgmrStatus stepAliasSetLocus = OGMR_STATUS_OK;
        OgmrStatus stepAliasAddMatch = OGMR_STATUS_OK;
        OgmrStatus sinkAliasWrite = OGMR_STATUS_OK;
    } st;

    OgmrAdapter adp{};
    adp.userdata = &st;
    adp.openChannel = [](void* ud, const OgmrChannelOpen*, OgmrOpenContext octx) -> double {
        auto* s = static_cast<AliasState*>(ud);
        ++s->openCalls;
        if (s->openCalls == 1) {
            s->savedOpen1 = octx;
        } else if (s->openCalls == 2) {
            const uint64_t dummy = 42u;
            s->openAliasClose = ogmrOpenContextClose(s->savedOpen1);
            s->openAliasSetLocus = ogmrOpenContextSetLocus(s->savedOpen1, OgmrBytesView{&dummy, sizeof(dummy)});
        }
        return std::numeric_limits<double>::infinity();
    };
    adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
        auto* s = static_cast<AliasState*>(ud);
        ++s->stepCalls;
        if (s->stepCalls == 1) {
            s->savedStep1 = sctx;
        } else if (s->stepCalls == 2) {
            const uint64_t dummy = 99u;
            s->stepAliasClose = ogmrStepContextClose(s->savedStep1);
            s->stepAliasSetLocus = ogmrStepContextSetLocus(s->savedStep1, OgmrBytesView{&dummy, sizeof(dummy)});
            s->stepAliasAddMatch = ogmrStepContextAddMatch(s->savedStep1, OgmrBytesView{&dummy, sizeof(dummy)}, 0.5);
        }
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            return 20.0;
        }
        return info->budget;
    };
    adp.closeChannel = [](void*, const OgmrChannelClose*) {};
    adp.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink sink) -> OgmrBool {
        auto* s = static_cast<AliasState*>(ud);
        ++s->mergeCalls;
        const uint64_t dummy = 7u;
        if (s->mergeCalls == 1) {
            s->savedSink1 = sink;
            EXPECT_EQ(ogmrLocusSinkWrite(sink, OgmrBytesView{&dummy, sizeof(dummy)}), OGMR_STATUS_OK);
            return OGMR_TRUE;
        } else if (s->mergeCalls == 2) {
            s->sinkAliasWrite = ogmrLocusSinkWrite(s->savedSink1, OgmrBytesView{&dummy, sizeof(dummy)});
            return OGMR_FALSE;
        }
        return OGMR_FALSE;
    };

    OgmrRun run = nullptr;
    ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);

    EXPECT_GE(st.openCalls, 2);
    EXPECT_GE(st.stepCalls, 2);
    EXPECT_GE(st.mergeCalls, 2);
    EXPECT_EQ(st.openAliasClose, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.openAliasSetLocus, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.stepAliasClose, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.stepAliasSetLocus, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.stepAliasAddMatch, OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(st.sinkAliasWrite, OGMR_STATUS_INVALID_STATE);

    ogmrRunRelease(run);

    // Even AFTER ogmrRunRelease, calling with previously saved tokens MUST safely return INVALID_STATE (never dereferenced!).
    const uint64_t postDummy = 123u;
    EXPECT_EQ(ogmrOpenContextClose(st.savedOpen1), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrStepContextClose(st.savedStep1), OGMR_STATUS_INVALID_STATE);
    EXPECT_EQ(ogmrLocusSinkWrite(st.savedSink1, OgmrBytesView{&postDummy, sizeof(postDummy)}), OGMR_STATUS_INVALID_STATE);

    ogmrGraphRelease(g);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

TEST(CApiTcb, CustomAllocatorReentrancyAndOutOfRangeEnumsAndOomChannelPublication) {
    // 1. Custom allocator reentry during ogmrRunStep (inChannels.reserve):
    //    ogmrRunRelease(self) is safe no-op; ogmrRunCancel/Step(self) -> REENTRANT_CALL; distinct runB succeeds!
    {
        struct ReentAlloc {
            TrackingAllocator base;
            OgmrRun targetRun = nullptr;
            OgmrRun otherRun = nullptr;
            bool armed = false;
            bool triggered = false;
            OgmrStatus cancelStatus = OGMR_STATUS_OK;
            OgmrStatus stepStatus = OGMR_STATUS_OK;
            OgmrStatus otherStatus = OGMR_STATUS_INVALID_STATE;

            static void* OGMR_CALL allocFn(void* ud, size_t sz, size_t align) {
                auto* self = static_cast<ReentAlloc*>(ud);
                if (self->armed && !self->triggered && self->targetRun) {
                    self->triggered = true;
                    ogmrRunRelease(self->targetRun); // Must be safe no-op (zero UAF!)
                    self->cancelStatus = ogmrRunCancel(self->targetRun);
                    self->stepStatus = ogmrRunStep(self->targetRun, 0.0);
                    if (self->otherRun) {
                        self->otherStatus = ogmrRunStep(self->otherRun, 1.0);
                    }
                }
                return TrackingAllocator::doAlloc(&self->base, sz, align);
            }
            static void* OGMR_CALL reallocFn(void* ud, void* ptr, size_t o, size_t n, size_t a) {
                return TrackingAllocator::doRealloc(&static_cast<ReentAlloc*>(ud)->base, ptr, o, n, a);
            }
            static void OGMR_CALL freeFn(void* ud, void* ptr, size_t sz, size_t a) {
                TrackingAllocator::doDealloc(&static_cast<ReentAlloc*>(ud)->base, ptr, sz, a);
            }
        } ra;

        OgmrAllocator alloc{&ra, ReentAlloc::allocFn, ReentAlloc::reallocFn, ReentAlloc::freeFn};
        OgmrContextDesc cdesc{&alloc, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cd{sv("act"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, std::numeric_limits<double>::infinity()};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        OgmrAdapter adp{};
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
            return std::numeric_limits<double>::infinity();
        };
        adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 10.0;
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun runA = nullptr, runB = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &runA), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &runB), OGMR_STATUS_OK);
        ra.targetRun = runA;
        ra.otherRun = runB;
        ra.armed = true;

        EXPECT_EQ(ogmrRunStep(runA, 1.0), OGMR_STATUS_OK);
        EXPECT_TRUE(ra.triggered);
        EXPECT_EQ(ra.cancelStatus, OGMR_STATUS_REENTRANT_CALL);
        EXPECT_EQ(ra.stepStatus, OGMR_STATUS_REENTRANT_CALL);
        EXPECT_EQ(ra.otherStatus, OGMR_STATUS_OK);
        EXPECT_EQ(ogmrRunGetState(runA), OGMR_RUN_STATE_FINISHED);
        EXPECT_EQ(ogmrRunGetState(runB), OGMR_RUN_STATE_FINISHED);

        ogmrRunRelease(runB);
        ogmrRunRelease(runA);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ra.base.clean());
    }

    // 2. OOM during step (channel publication + retry after inChannels.reserve fault):
    //    Saved channel handle never indexes OOB in ogmrChannelWake; retry opens auto-IN cleanly; 0 leaks!
    {
        TrackingAllocator ta;
        OgmrAllocator alloc = ta.vtable();
        OgmrContextDesc cdesc{&alloc, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cd{sv("act"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc e{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 5.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        for (size_t faultDelta = 0; faultDelta < 25; ++faultDelta) {
            struct OomSt {
                std::vector<OgmrChannel> opened;
                double absorbed = 0.0;
            } ost;
            OgmrAdapter adp{};
            adp.userdata = &ost;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                static_cast<OomSt*>(ud)->opened.push_back(info->channel);
                return std::numeric_limits<double>::infinity();
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    (void)ogmrStepContextClose(sctx);
                    return 10.0;
                }
                if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
                    static_cast<OomSt*>(ud)->absorbed += info->budget;
                    return info->budget;
                }
                return 0.0;
            };
            adp.closeChannel = [](void*, const OgmrChannelClose*) {};

            ta.failAtCall = std::numeric_limits<size_t>::max();
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);

            // Inject fault at step-relative allocation #faultDelta
            ta.failAtCall = ta.totalAllocOps + faultDelta;
            OgmrStatus st1 = ogmrRunStep(run, 1.0);
            ta.failAtCall = std::numeric_limits<size_t>::max();

            // Every exposed handle MUST safely respond to ogmrChannelWake without OOB crash
            for (OgmrChannel ch : ost.opened) {
                OgmrStatus wst = ogmrChannelWake(ch);
                EXPECT_TRUE(wst == OGMR_STATUS_OK || wst == OGMR_STATUS_INVALID_STATE);
            }

            if (st1 == OGMR_STATUS_OUT_OF_MEMORY) {
                if (faultDelta == 0) {
                    // First-step inChannels.reserve fault: retrying MUST open auto-IN and finish!
                    EXPECT_TRUE(ost.opened.empty());
                    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
                    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
                    EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
                    EXPECT_NEAR(ost.absorbed, 10.0, 1e-9);
                } else if (ogmrRunGetState(run) == OGMR_RUN_STATE_ACTIVE) {
                    EXPECT_EQ(ogmrRunCancel(run), OGMR_STATUS_OK);
                    EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_CANCELLED);
                }
            }
            ogmrRunRelease(run);
        }

        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean());
    }

    // 3. Out-of-range raw enum values (0xFFFFFFFFu / 0x80000000u) cleanly rejected without UB
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0; OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cd{sv("act"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cd, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);

        OgmrChannelDesc badCh{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        const uint32_t badVal1 = 0xFFFFFFFFu;
        const uint32_t badVal2 = 0x80000000u;
        std::memcpy(&badCh.exitKind, &badVal1, sizeof(uint32_t));
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &badCh), OGMR_STATUS_INVALID_ARGUMENT);
        std::memcpy(&badCh.exitKind, &badVal2, sizeof(uint32_t));
        EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &badCh), OGMR_STATUS_INVALID_ARGUMENT);

        OgmrChannelDesc goodCh{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &goodCh), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        OgmrAdapter adp{};
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double { return 1.0; };
        adp.stepChannel = [](void*, const OgmrChannelStep*, OgmrStepContext) -> double { return 0.0; };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRunDesc badRunDesc{{nullptr, 0}, 0u, OGMR_STEP_MODE_FIXED};
        std::memcpy(&badRunDesc.stepMode, &badVal1, sizeof(uint32_t));
        OgmrRun run = nullptr;
        EXPECT_EQ(ogmrRunCreate(g, &adp, &badRunDesc, &run), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(run, nullptr);
        std::memcpy(&badRunDesc.stepMode, &badVal2, sizeof(uint32_t));
        EXPECT_EQ(ogmrRunCreate(g, &adp, &badRunDesc, &run), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(run, nullptr);

        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }
}

/* ========================================================================= */
/* 10. Round 2 Closure: 2049 Auto-IN Zero-Global-New & Allocator Reentry     */
/* ========================================================================= */

TEST(CApiTcb, Round2_OrderBZeroGlobalAllocAndAllocatorReentryOnReleaseAndScopedMutators) {
    // 1. Order-B with 2049 isolated auto-IN nodes: std::sort uses ZERO global operator new!
    {
        TrackingAllocator ta;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cd{&vt, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc nd{m, 0u, 0.0, 0.0, 0u, nullptr};
        for (int i = 0; i < 2049; ++i) {
            OgmrNodeId nid = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &nid), OGMR_STATUS_OK);
        }
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean());
    }

    // 2. Allocator reentry during ogmrRunRelease(run) deallocate() AND during scoped SetLocus/AddMatch!
    {
        struct ReentryAlloc {
            TrackingAllocator inner;
            OgmrRun targetRun = nullptr;
            OgmrChannel targetCh = nullptr;
            OgmrOpenContext activeOpen = nullptr;
            OgmrStepContext activeStep = nullptr;
            bool inReleaseProbe = false;
            bool inScopedProbe = false;
            bool releaseReentrantBlocked = false;
            bool openScopedReentrantBlocked = false;
            bool stepScopedReentrantBlocked = false;

            static void* OGMR_CALL doAlloc(void* ud, size_t sz, size_t al) {
                auto* self = static_cast<ReentryAlloc*>(ud);
                if (self->inScopedProbe) {
                    if (self->activeOpen) {
                        const char x[4] = {'b', 'a', 'd', '!'};
                        if (ogmrOpenContextSetLocus(self->activeOpen, OgmrBytesView{x, 4}) == OGMR_STATUS_INVALID_STATE) {
                            self->openScopedReentrantBlocked = true;
                        }
                    }
                    if (self->activeStep) {
                        const char x[4] = {'b', 'a', 'd', '!'};
                        if (ogmrStepContextSetLocus(self->activeStep, OgmrBytesView{x, 4}) == OGMR_STATUS_INVALID_STATE &&
                            ogmrStepContextAddMatch(self->activeStep, OgmrBytesView{x, 4}, 0.5) == OGMR_STATUS_INVALID_STATE) {
                            self->stepScopedReentrantBlocked = true;
                        }
                    }
                }
                return TrackingAllocator::doAlloc(&self->inner, sz, al);
            }

            static void* OGMR_CALL doRealloc(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t al) {
                auto* self = static_cast<ReentryAlloc*>(ud);
                if (self->inScopedProbe && self->activeOpen) {
                    const char x[4] = {'r', 'e', 'a', 'l'};
                    if (ogmrOpenContextSetLocus(self->activeOpen, OgmrBytesView{x, 4}) == OGMR_STATUS_INVALID_STATE) {
                        self->openScopedReentrantBlocked = true;
                    }
                }
                return TrackingAllocator::doRealloc(&self->inner, ptr, oldSz, newSz, al);
            }

            static void OGMR_CALL doDealloc(void* ud, void* ptr, size_t sz, size_t al) {
                auto* self = static_cast<ReentryAlloc*>(ud);
                if (self->inReleaseProbe && self->targetRun) {
                    // Attempt recursive release + step + cancel during EVERY Run deallocation (including run itself!)
                    // Only probe ogmrChannelWake while targetCh is still inside live arena memory.
                    ogmrRunRelease(self->targetRun); // MUST be defensive no-op (zero double-free!)
                    const OgmrStatus stStep = ogmrRunStep(self->targetRun, 1.0);
                    const OgmrStatus stCan  = ogmrRunCancel(self->targetRun);
                    OgmrStatus stWake = OGMR_STATUS_REENTRANT_CALL;
                    if (self->targetCh) {
                        const auto chAddr  = reinterpret_cast<uintptr_t>(self->targetCh);
                        const auto blkAddr = reinterpret_cast<uintptr_t>(ptr);
                        if (chAddr >= blkAddr && chAddr < blkAddr + sz) {
                            stWake = ogmrChannelWake(self->targetCh);
                            self->targetCh = nullptr; // arena block is about to be freed below
                        } else {
                            stWake = ogmrChannelWake(self->targetCh);
                        }
                    }
                    if (stStep == OGMR_STATUS_REENTRANT_CALL &&
                        stCan  == OGMR_STATUS_REENTRANT_CALL &&
                        stWake == OGMR_STATUS_REENTRANT_CALL) {
                        self->releaseReentrantBlocked = true;
                    }
                }
                TrackingAllocator::doDealloc(&self->inner, ptr, sz, al);
            }
        } ra;

        OgmrAllocator vt{&ra, ReentryAlloc::doAlloc, ReentryAlloc::doRealloc, ReentryAlloc::doDealloc};
        OgmrContextDesc cd{&vt, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc conceptD{sv("c"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &conceptD, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeId n0 = 0, n1 = 0;
        OgmrNodeDesc d0{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc d1{0u, c, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d0, &n0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &d1, &n1), OGMR_STATUS_OK);
        OgmrChannelDesc ch0{n0, n1, OGMR_EXIT_KIND_NONE, 1.0, 10.0};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &ch0), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        OgmrAdapter adp{};
        adp.userdata = &ra;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
            auto* r = static_cast<ReentryAlloc*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                r->targetCh = info->channel;
                r->activeOpen = octx;
                r->inScopedProbe = true;
                std::vector<uint8_t> big1(64, 0x11u);
                std::vector<uint8_t> big2(128, 0x22u);
                (void)ogmrOpenContextSetLocus(octx, OgmrBytesView{big1.data(), big1.size()});
                (void)ogmrOpenContextSetLocus(octx, OgmrBytesView{big2.data(), big2.size()});
                r->inScopedProbe = false;
                r->activeOpen = nullptr;
            }
            return 5.0;
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* r = static_cast<ReentryAlloc*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) {
                r->activeStep = sctx;
                r->inScopedProbe = true;
                std::vector<uint8_t> big(96, 0x33u);
                (void)ogmrStepContextSetLocus(sctx, OgmrBytesView{big.data(), big.size()});
                (void)ogmrStepContextAddMatch(sctx, OgmrBytesView{big.data(), big.size()}, 0.25);
                r->inScopedProbe = false;
                r->activeStep = nullptr;
                return info->budget;
            }
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                return info->budget;
            }
            return 0.0;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ra.targetRun = run;
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        EXPECT_TRUE(ra.openScopedReentrantBlocked);
        EXPECT_TRUE(ra.stepScopedReentrantBlocked);

        ra.inReleaseProbe = true;
        ogmrRunRelease(run);
        ra.inReleaseProbe = false;
        ra.targetRun = nullptr;
        ra.targetCh = nullptr;
        EXPECT_TRUE(ra.releaseReentrantBlocked);

        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ra.inner.clean());
    }
}

TEST(CApiTcb, Round3_OomCallbackCommitBoundariesAndPersistentNotifications) {
    const double kInf = std::numeric_limits<double>::infinity();

    // 1. feedHeadToOutCh immediate rejection (ogmrOpenContextClose) NEVER loses shouldClose on OOM!
    for (size_t faultDelta = 0; faultDelta < 24; ++faultDelta) {
        TrackingAllocator ta;
        OgmrAllocator ca = ta.vtable();
        OgmrContextDesc cdesc{&ca, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId cAct = 0, cRest = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("M"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cdAct{sv("Act"), m, 0, nullptr};
        OgmrConceptDesc cdRest{sv("Rest"), m, 0, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdAct, &cAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdRest, &cRest), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dAct{m, cAct, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dRest{m, cRest, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn = 0, nAct = 0, nRest = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dAct, &nAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dRest, &nRest), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nAct, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eR{nAct, nRest, OGMR_EXIT_KIND_REST, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eR), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct RejectSt {
            OgmrConceptId cAct = 0;
            bool actOpenedAndRejected = false;
            bool actClosed = false;
            bool actStepped = false;
        } rs{cAct};
        OgmrAdapter adp{};
        adp.userdata = &rs;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
            auto* s = static_cast<RejectSt*>(ud);
            if (info->conceptId == s->cAct) {
                EXPECT_EQ(ogmrOpenContextClose(octx), OGMR_STATUS_OK);
                s->actOpenedAndRejected = true;
            }
            return std::numeric_limits<double>::infinity();
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* s = static_cast<RejectSt*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ogmrStepContextClose(sctx);
                return 10.0;
            }
            if (info->conceptId == s->cAct) {
                s->actStepped = true;
            }
            return info->budget;
        };
        adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            auto* s = static_cast<RejectSt*>(ud);
            if (info->conceptId == s->cAct) {
                s->actClosed = true;
            }
        };

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ta.failAtCall = ta.totalAllocOps + faultDelta;
        const OgmrStatus st1 = ogmrRunStep(run, 1.0);
        ta.failAtCall = std::numeric_limits<size_t>::max();
        ASSERT_TRUE(st1 == OGMR_STATUS_OK || st1 == OGMR_STATUS_OUT_OF_MEMORY);
        if (rs.actOpenedAndRejected) {
            EXPECT_TRUE(rs.actClosed) << "Lost immediate close at faultDelta=" << faultDelta;
            EXPECT_FALSE(rs.actStepped) << "Stepped rejected channel at faultDelta=" << faultDelta;
        }
        if (st1 == OGMR_STATUS_OUT_OF_MEMORY) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            EXPECT_TRUE(rs.actClosed);
            EXPECT_FALSE(rs.actStepped);
        }
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean()) << "Leak at reject faultDelta=" << faultDelta;
    }

    // 2. settleOutChAt callback-to-commit OOM boundary (with FLOW + MATCH + REST + AddMatch + Close):
    //    Once stepChannel returns, consumed/shouldClose/accepted matches MUST commit without OOM loss!
    for (size_t faultDelta = 0; faultDelta < 40; ++faultDelta) {
        TrackingAllocator ta;
        OgmrAllocator ca = ta.vtable();
        OgmrContextDesc cdesc{&ca, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId cAct = 0, cSink = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("M"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cdAct{sv("Act"), m, 0, nullptr};
        OgmrConceptDesc cdSink{sv("Sink"), m, 0, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdAct, &cAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdSink, &cSink), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dAct{m, cAct, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dFlow{m, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dMatch{m, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dRest{m, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn = 0, nAct = 0, nFlow = 0, nMatch = 0, nRest = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dAct, &nAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dFlow, &nFlow), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dMatch, &nMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dRest, &nRest), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn, nAct, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc eF{nAct, nFlow, OGMR_EXIT_KIND_FLOW, 0.2, kInf};
        OgmrChannelDesc eM{nAct, nMatch, OGMR_EXIT_KIND_MATCH, 0.5, kInf};
        OgmrChannelDesc eR{nAct, nRest, OGMR_EXIT_KIND_REST, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eF), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eM), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eR), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct SettleSt {
            OgmrConceptId cAct = 0;
            int actStepCalls = 0;
            bool actClosed = false;
        } ss{cAct};
        OgmrAdapter adp{};
        adp.userdata = &ss;
        adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
            return std::numeric_limits<double>::infinity();
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* s = static_cast<SettleSt*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ogmrStepContextClose(sctx);
                return 10.0;
            }
            if (info->conceptId == s->cAct) {
                ++s->actStepCalls;
                const uint64_t hit = 0xDEADBEEFull;
                (void)ogmrStepContextAddMatch(sctx, OgmrBytesView{&hit, sizeof(hit)}, 0.4);
                EXPECT_EQ(ogmrStepContextClose(sctx), OGMR_STATUS_OK);
                return 2.0;
            }
            return info->budget;
        };
        adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            auto* s = static_cast<SettleSt*>(ud);
            if (info->conceptId == s->cAct) s->actClosed = true;
        };

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ta.failAtCall = ta.totalAllocOps + faultDelta;
        const OgmrStatus st1 = ogmrRunStep(run, 1.0);
        ta.failAtCall = std::numeric_limits<size_t>::max();
        ASSERT_TRUE(st1 == OGMR_STATUS_OK || st1 == OGMR_STATUS_OUT_OF_MEMORY);
        if (ss.actStepCalls > 0) {
            EXPECT_TRUE(ss.actClosed) << "Lost close after stepChannel at faultDelta=" << faultDelta;
        }
        if (st1 == OGMR_STATUS_OUT_OF_MEMORY && ogmrRunGetState(run) == OGMR_RUN_STATE_ACTIVE) {
            ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        }
        EXPECT_EQ(ss.actStepCalls, 1) << "Duplicate stepChannel call at faultDelta=" << faultDelta;
        EXPECT_TRUE(ss.actClosed);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean()) << "Leak at settle faultDelta=" << faultDelta;
    }

    // 3. Persistent OUT(NONE) notification queued before a mid-step OOM is preserved on retry,
    //    while ogmrRunCancel strictly obeys the zero-stepChannel contract and closes with CANCELLED!
    for (int testCancel = 0; testCancel < 2; ++testCancel) {
        for (size_t faultDelta = 0; faultDelta < 28; ++faultDelta) {
            TrackingAllocator ta;
            OgmrAllocator ca = ta.vtable();
            OgmrContextDesc cdesc{&ca, 0u, 0.0};
            OgmrContext ctx = nullptr;
            ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
            OgmrLexiconBuilder lb = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
            OgmrMeasureId m = 0;
            OgmrConceptId cSink = 0;
            ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("M"), &m), OGMR_STATUS_OK);
            OgmrConceptDesc cdSink{sv("Sink"), m, 0, nullptr};
            ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdSink, &cSink), OGMR_STATUS_OK);
            OgmrLexicon lex = nullptr;
            ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
            ogmrLexiconBuilderRelease(lb);

            OgmrPatternBuilder pb = nullptr;
            ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
            OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
            OgmrNodeDesc dLif{m, OGMR_CONCEPT_ID_NONE, 100.0, 1.0, 0, nullptr};
            OgmrNodeDesc dOut{m, cSink, 0.0, 0.0, 0, nullptr};
            OgmrNodeId nIn = 0, nLif = 0, nOut = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &nLif), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
            OgmrChannelDesc e0{nIn, nLif, OGMR_EXIT_KIND_NONE, 0.5, kInf};
            OgmrChannelDesc e1{nIn, nOut, OGMR_EXIT_KIND_NONE, 0.5, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            OgmrGraph g = nullptr;
            ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
            ogmrPatternBuilderRelease(pb);

            struct PersistSt {
                int inSteps = 0;
                bool unhOpened = false;
                bool unhClosedCancelled = false;
                bool inCancel = false;
                int stepCallsDuringCancel = 0;
                double unhNotified = 0.0;
            } ps;
            OgmrAdapter adp{};
            adp.userdata = &ps;
            adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
                if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    static_cast<PersistSt*>(ud)->unhOpened = true;
                }
                return std::numeric_limits<double>::infinity();
            };
            adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext) -> double {
                auto* s = static_cast<PersistSt*>(ud);
                if (s->inCancel) ++s->stepCallsDuringCancel;
                if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                    ++s->inSteps;
                    return (s->inSteps == 1) ? 10.0 : 0.0;
                }
                if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
                    s->unhNotified += info->budget;
                }
                return info->budget;
            };
            adp.closeChannel = [](void* ud, const OgmrChannelClose* info) {
                auto* s = static_cast<PersistSt*>(ud);
                if (info->conceptId == OGMR_CONCEPT_ID_NONE &&
                    info->reason == OGMR_CLOSE_REASON_CANCELLED) {
                    s->unhClosedCancelled = true;
                }
            };

            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ta.failAtCall = ta.totalAllocOps + faultDelta;
            const OgmrStatus st1 = ogmrRunStep(run, 1.0);
            ta.failAtCall = std::numeric_limits<size_t>::max();
            ASSERT_TRUE(st1 == OGMR_STATUS_OK || st1 == OGMR_STATUS_OUT_OF_MEMORY);
            if (st1 == OGMR_STATUS_OUT_OF_MEMORY) {
                if (testCancel) {
                    ps.inCancel = true;
                    ASSERT_EQ(ogmrRunCancel(run), OGMR_STATUS_OK);
                    ps.inCancel = false;
                    // Cancel contract (ogmr.h): ZERO stepChannel callbacks during cancel!
                    EXPECT_EQ(ps.stepCallsDuringCancel, 0);
                    if (ps.unhOpened) EXPECT_TRUE(ps.unhClosedCancelled);
                } else {
                    ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
                }
            }
            if (!testCancel && ps.unhOpened) {
                EXPECT_GT(ps.unhNotified, 0.0)
                    << "Lost persistent OUT(NONE) notification on retry at faultDelta=" << faultDelta;
            }
            ogmrRunRelease(run);
            ogmrGraphRelease(g);
            ogmrLexiconRelease(lex);
            ogmrContextRelease(ctx);
            EXPECT_TRUE(ta.clean()) << "Leak at persist faultDelta=" << faultDelta;
        }
    }
}
