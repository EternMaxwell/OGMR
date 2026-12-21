#include "ogmr/ogmr.h"
#include "../src/runtime.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <atomic>
#include <barrier>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <limits>
#include <map>
#include <mutex>
#include <new>
#include <string_view>
#include <thread>
#include <vector>

#if defined(OGMR_STATIC) && !defined(__SANITIZE_ADDRESS__)
#ifdef _MSC_VER
#include <malloc.h>
#endif

namespace {
thread_local bool g_forbidGlobalNew = false;
thread_local bool g_inTrackingAlloc = false;
thread_local size_t g_globalNewViolations = 0;

// Keep the interposer independent of C++ allocation, including in Debug builds.
void* trackedNew(size_t size, size_t alignment = 0) noexcept {
    if (g_forbidGlobalNew && !g_inTrackingAlloc) ++g_globalNewViolations;
    if (!size) size = 1;
    if (!alignment) return std::malloc(size);
#ifdef _MSC_VER
    return _aligned_malloc(size, alignment);
#else
    alignment = std::max(alignment, alignof(void*));
    const size_t mask = alignment - 1;
    if (size > std::numeric_limits<size_t>::max() - mask) return nullptr;
    return std::aligned_alloc(alignment, (size + mask) & ~mask);
#endif
}

void trackedAlignedFree(void* p) noexcept {
#ifdef _MSC_VER
    _aligned_free(p);
#else
    std::free(p);
#endif
}

void* requireAllocation(void* p) {
    if (!p) throw std::bad_alloc();
    return p;
}
} // namespace

void* operator new(size_t n) { return requireAllocation(trackedNew(n)); }
void* operator new[](size_t n) { return requireAllocation(trackedNew(n)); }
void* operator new(size_t n, const std::nothrow_t&) noexcept { return trackedNew(n); }
void* operator new[](size_t n, const std::nothrow_t&) noexcept { return trackedNew(n); }
void operator delete(void* p) noexcept { std::free(p); }
void operator delete[](void* p) noexcept { std::free(p); }
void operator delete(void* p, size_t) noexcept { std::free(p); }
void operator delete[](void* p, size_t) noexcept { std::free(p); }
void operator delete(void* p, const std::nothrow_t&) noexcept { std::free(p); }
void operator delete[](void* p, const std::nothrow_t&) noexcept { std::free(p); }

void* operator new(size_t n, std::align_val_t a) {
    return requireAllocation(trackedNew(n, static_cast<size_t>(a)));
}
void* operator new[](size_t n, std::align_val_t a) {
    return requireAllocation(trackedNew(n, static_cast<size_t>(a)));
}
void* operator new(size_t n, std::align_val_t a, const std::nothrow_t&) noexcept {
    return trackedNew(n, static_cast<size_t>(a));
}
void* operator new[](size_t n, std::align_val_t a, const std::nothrow_t&) noexcept {
    return trackedNew(n, static_cast<size_t>(a));
}
void operator delete(void* p, std::align_val_t) noexcept { trackedAlignedFree(p); }
void operator delete[](void* p, std::align_val_t) noexcept { trackedAlignedFree(p); }
void operator delete(void* p, size_t, std::align_val_t) noexcept { trackedAlignedFree(p); }
void operator delete[](void* p, size_t, std::align_val_t) noexcept { trackedAlignedFree(p); }
void operator delete(void* p, std::align_val_t, const std::nothrow_t&) noexcept { trackedAlignedFree(p); }
void operator delete[](void* p, std::align_val_t, const std::nothrow_t&) noexcept { trackedAlignedFree(p); }
#endif

extern "C" {
int ogmr_c11_smoke_test(void);
size_t ogmr_abi_verify_signatures_and_link(void);
}

namespace {

/* ========================================================================= */
/* Strict Custom Allocator Enforcing ALL OgmrAllocator TCB Contracts         */
/* ========================================================================= */

struct AllocRecord {
    size_t size = 0;
    size_t align = 0;
};

struct InTrackingAllocGuard {
#if defined(OGMR_STATIC) && !defined(__SANITIZE_ADDRESS__)
    bool prev;
    InTrackingAllocGuard() noexcept : prev(g_inTrackingAlloc) { g_inTrackingAlloc = true; }
    ~InTrackingAllocGuard() noexcept { g_inTrackingAlloc = prev; }
#endif
};

struct ForbidGlobalNewGuard {
#if defined(OGMR_STATIC) && !defined(__SANITIZE_ADDRESS__)
    bool prev;
    size_t startViolations;
    ForbidGlobalNewGuard() noexcept
        : prev(g_forbidGlobalNew), startViolations(g_globalNewViolations) {
        g_forbidGlobalNew = true;
    }
    ~ForbidGlobalNewGuard() noexcept { g_forbidGlobalNew = prev; }
    size_t violations() const noexcept { return g_globalNewViolations - startViolations; }
#else
    size_t violations() const noexcept { return 0u; }
#endif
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
    size_t totalBytes = 0;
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
        [[maybe_unused]] InTrackingAllocGuard guard;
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
        self->totalBytes += size;
        return p;
    }

    static void* OGMR_CALL doRealloc(void* ud, void* ptr, size_t oldSize, size_t newSize, size_t align) {
        [[maybe_unused]] InTrackingAllocGuard guard;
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
        self->totalBytes += newSize;
        return next;
    }

    static void OGMR_CALL doDealloc(void* ud, void* ptr, size_t size, size_t align) {
        [[maybe_unused]] InTrackingAllocGuard guard;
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
    EXPECT_EQ(ogmr_abi_verify_signatures_and_link(), 36u);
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
    auto runFullPipeline = [](size_t failAt, size_t& outOps, size_t& outReallocs,
                              size_t& outSinkWriteOk, bool& outSetLocusOom, bool& outSinkWriteOom) -> OgmrStatus {
        outSinkWriteOk = 0;
        outSetLocusOom = false;
        outSinkWriteOom = false;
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
            outReallocs = ta.reallocCount;
            return st;
        }

        OgmrLexiconBuilder lb1 = nullptr;
        st = ogmrLexiconBuilderCreate(ctx, &lb1);
        OgmrMeasureId mA = 0, mB = 0;
        OgmrConceptId cAct = 0;
        OgmrLexicon lex1 = nullptr;
        OgmrLexiconBuilder lb2 = nullptr;
        OgmrLexicon lex2 = nullptr;
        OgmrPatternBuilder pbSrc = nullptr;
        OgmrPattern patSrc = nullptr;
        OgmrPatternBuilder pbDst = nullptr;
        OgmrPattern patDst = nullptr;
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

        // Two patterns composed with ogmrCompositionBuilderAddWire (2 auto-IN -> shared LIF -> OUT)
        // so OOM sweep covers AddWire, heap-locus reallocate, AND heap-backed ogmrLocusSinkWrite!
        OgmrNodeId s0 = 0, s1 = 0, dLif = 0, dOut = 0;
        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderCreate(lex2, &pbSrc);
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc nd0{mA, 0, 0.0, 0.0, 0u, nullptr};
            st = ogmrPatternBuilderAddNode(pbSrc, &nd0, &s0);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc nd1{mA, 0, 0.0, 0.0, 0u, nullptr};
            st = ogmrPatternBuilderAddNode(pbSrc, &nd1, &s1);
        }
        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderBuild(pbSrc, &patSrc);

        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderCreate(lex2, &pbDst);
        if (st == OGMR_STATUS_OK) {
            OgmrNodeDesc ndLif{mB, 0, 10.0, 0.0, 0u, nullptr};
            st = ogmrPatternBuilderAddNode(pbDst, &ndLif, &dLif);
        }
        if (st == OGMR_STATUS_OK) {
            double p = 5.0;
            OgmrNodeDesc ndOut{0, cAct, 0.0, 0.0, 1u, &p};
            st = ogmrPatternBuilderAddNode(pbDst, &ndOut, &dOut);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrChannelDesc ch{dLif, dOut, OGMR_EXIT_KIND_NONE, 1.0, std::numeric_limits<double>::infinity()};
            st = ogmrPatternBuilderAddChannel(pbDst, &ch);
        }
        if (st == OGMR_STATUS_OK) st = ogmrPatternBuilderBuild(pbDst, &patDst);

        if (st == OGMR_STATUS_OK) st = ogmrCompositionBuilderCreate(lex2, &cb);
        OgmrInstanceId instSrc = 0, instDst = 0;
        if (st == OGMR_STATUS_OK) st = ogmrCompositionBuilderAddInstance(cb, patSrc, &instSrc);
        if (st == OGMR_STATUS_OK) st = ogmrCompositionBuilderAddInstance(cb, patDst, &instDst);
        if (st == OGMR_STATUS_OK) {
            OgmrWireDesc w0{instSrc, s0, OGMR_EXIT_KIND_NONE, instDst, dLif, 1.0, std::numeric_limits<double>::infinity()};
            st = ogmrCompositionBuilderAddWire(cb, &w0);
        }
        if (st == OGMR_STATUS_OK) {
            OgmrWireDesc w1{instSrc, s1, OGMR_EXIT_KIND_NONE, instDst, dLif, 1.0, std::numeric_limits<double>::infinity()};
            st = ogmrCompositionBuilderAddWire(cb, &w1);
        }
        if (st == OGMR_STATUS_OK) st = ogmrCompositionBuilderBuildGraph(cb, &graph);

        struct SweepWorld {
            std::vector<uint8_t> loc48 = std::vector<uint8_t>(48, 0x41u);
            std::vector<uint8_t> loc128 = std::vector<uint8_t>(128, 0x42u);
            std::vector<uint8_t> merged96 = std::vector<uint8_t>(96, 0x43u);
            OgmrStatus setLocusSt = OGMR_STATUS_OK;
            OgmrStatus sinkWriteSt = OGMR_STATUS_OK;
            size_t sinkWriteOkCount = 0;
        } sw;

        OgmrAdapter adp{};
        adp.userdata = &sw;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
            auto* w = static_cast<SweepWorld*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                OgmrStatus s1 = ogmrOpenContextSetLocus(octx, OgmrBytesView{w->loc48.data(), w->loc48.size()});
                if (s1 == OGMR_STATUS_OK) {
                    // Triggers heap-locus OgmrAllocator::reallocate!
                    OgmrStatus s2 = ogmrOpenContextSetLocus(octx, OgmrBytesView{w->loc128.data(), w->loc128.size()});
                    if (s2 != OGMR_STATUS_OK) w->setLocusSt = s2;
                } else {
                    w->setLocusSt = s1;
                }
            }
            return std::numeric_limits<double>::infinity();
        };
        adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 8.0; // two IN channels -> 16 total, merged into LIF via mergeLoci!
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.mergeLoci = [](void* ud, uint32_t, const OgmrLocusMergeEntry*, OgmrLocusSink sink) -> OgmrBool {
            auto* w = static_cast<SweepWorld*>(ud);
            // Triggers heap-backed ogmrLocusSinkWrite!
            OgmrStatus ws = ogmrLocusSinkWrite(sink, OgmrBytesView{w->merged96.data(), w->merged96.size()});
            if (ws != OGMR_STATUS_OK) {
                w->sinkWriteSt = ws;
                return OGMR_FALSE;
            }
            ++w->sinkWriteOkCount;
            return OGMR_TRUE;
        };

        std::vector<uint8_t> initLoc(48, 0x77);
        OgmrRunDesc rdesc{OgmrBytesView{initLoc.data(), initLoc.size()}, 1u, OGMR_STEP_MODE_FIXED};
        if (st == OGMR_STATUS_OK) st = ogmrRunCreate(graph, &adp, &rdesc, &run);
        if (st == OGMR_STATUS_OK) st = ogmrRunStep(run, 1.0);
        outSetLocusOom  = (sw.setLocusSt == OGMR_STATUS_OUT_OF_MEMORY);
        outSinkWriteOom = (sw.sinkWriteSt == OGMR_STATUS_OUT_OF_MEMORY);
        outSinkWriteOk  = sw.sinkWriteOkCount;
        if (st == OGMR_STATUS_OK && outSetLocusOom) st = OGMR_STATUS_OUT_OF_MEMORY;
        if (st == OGMR_STATUS_OK && outSinkWriteOom) st = OGMR_STATUS_OUT_OF_MEMORY;

        ogmrRunRelease(run);
        ogmrGraphRelease(graph);
        ogmrCompositionBuilderRelease(cb);
        ogmrPatternRelease(patDst);
        ogmrPatternBuilderRelease(pbDst);
        ogmrPatternRelease(patSrc);
        ogmrPatternBuilderRelease(pbSrc);
        ogmrLexiconRelease(lex2);
        ogmrLexiconBuilderRelease(lb2);
        ogmrLexiconRelease(lex1);
        ogmrLexiconBuilderRelease(lb1);
        ogmrContextRelease(ctx);

        EXPECT_TRUE(ta.clean()) << "Leak or violation at failAt=" << failAt
                                << " live=" << ta.live.size()
                                << " violations=" << ta.contractViolations;
        outOps = ta.totalAllocOps;
        outReallocs = ta.reallocCount;
        return st;
    };

    size_t totalOps = 0;
    size_t totalReallocs = 0;
    size_t baseSinkWriteOk = 0;
    bool baseSetLocusOom = false;
    bool baseSinkWriteOom = false;
    ASSERT_EQ(runFullPipeline(std::numeric_limits<size_t>::max(), totalOps, totalReallocs,
                              baseSinkWriteOk, baseSetLocusOom, baseSinkWriteOom),
              OGMR_STATUS_OK);
    ASSERT_GT(totalOps, 10u);
    ASSERT_GT(totalReallocs, 0u);
    ASSERT_GT(baseSinkWriteOk, 0u); // T4-M7: baseline MUST actually execute ogmrLocusSinkWrite!

    bool sawSetLocusOom = false;
    bool sawSinkWriteOom = false;
    for (size_t k = 0; k < totalOps; ++k) {
        size_t ignoredOps = 0, ignoredReallocs = 0, ignoredSinkOk = 0;
        bool stepSetLocusOom = false, stepSinkWriteOom = false;
        OgmrStatus st = runFullPipeline(k, ignoredOps, ignoredReallocs,
                                        ignoredSinkOk, stepSetLocusOom, stepSinkWriteOom);
        EXPECT_EQ(st, OGMR_STATUS_OUT_OF_MEMORY) << "Expected OOM at allocation index k=" << k;
        if (stepSetLocusOom) sawSetLocusOom = true;
        if (stepSinkWriteOom) sawSinkWriteOom = true;
    }
    EXPECT_TRUE(sawSetLocusOom);
    EXPECT_TRUE(sawSinkWriteOom);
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
    EXPECT_EQ(ogmrRunStep(nullptr, 1.0), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrRunCancel(nullptr), OGMR_STATUS_INVALID_ARGUMENT);

    // Output pointer clearing even on failure
    OgmrContext poisonCtx = reinterpret_cast<OgmrContext>(0x1234);
    OgmrContextDesc badCtxDesc{nullptr, 0u, -1.0};
    EXPECT_EQ(ogmrContextCreate(&badCtxDesc, &poisonCtx), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(poisonCtx, nullptr);

    OgmrContextDesc nanEpsDesc{nullptr, 0u, std::numeric_limits<double>::quiet_NaN()};
    poisonCtx = reinterpret_cast<OgmrContext>(0x1234);
    EXPECT_EQ(ogmrContextCreate(&nanEpsDesc, &poisonCtx), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(poisonCtx, nullptr);

    // Individual-null custom allocator callback validation (all 3 single-null permutations + all-null)
    TrackingAllocator dummyTa;
    OgmrAllocator fullVt = dummyTa.vtable();
    OgmrAllocator incompleteAllocs[4] = {
        {nullptr, nullptr, nullptr, nullptr},
        {fullVt.userdata, nullptr, fullVt.reallocate, fullVt.deallocate},
        {fullVt.userdata, fullVt.allocate, nullptr, fullVt.deallocate},
        {fullVt.userdata, fullVt.allocate, fullVt.reallocate, nullptr}
    };
    for (int i = 0; i < 4; ++i) {
        OgmrContextDesc badAllocDesc{&incompleteAllocs[i], 0u, 0.0};
        poisonCtx = reinterpret_cast<OgmrContext>(0x1234);
        EXPECT_EQ(ogmrContextCreate(&badAllocDesc, &poisonCtx), OGMR_STATUS_INVALID_ARGUMENT) << "perm=" << i;
        EXPECT_EQ(poisonCtx, nullptr);
    }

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

    // Explicit non-NUL-terminated string slice + valid UTF-8 multi-byte acceptance (T2-M1)
    const char rawBuf[4] = {'m', 'a', 'n', 'a'};
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, OgmrStringView{rawBuf, 4u}, &mid), OGMR_STATUS_OK);
    EXPECT_NE(mid, OGMR_MEASURE_ID_NONE);

    // Malformed UTF-8 sequences MUST be rejected with INVALID_ARGUMENT on both AddMeasure & AddConcept (T2-M1)
    const std::vector<std::vector<uint8_t>> badUtf8 = {
        {0xFFu},                               // invalid single byte
        {0xC0u, 0xAFu},                        // overlong 2-byte '/'
        {0xE0u, 0x80u, 0xAFu},                 // overlong 3-byte
        {0xEDu, 0xA0u, 0x80u},                 // UTF-16 high surrogate U+D800
        {0xC3u},                               // truncated 2-byte sequence
        {0xE2u, 0x82u},                        // truncated 3-byte sequence
        {0xF4u, 0x90u, 0x80u, 0x80u},          // > U+10FFFF
        {0x80u, 'a'}                           // stray continuation byte
    };
    for (size_t i = 0; i < badUtf8.size(); ++i) {
        OgmrStringView badSv{reinterpret_cast<const char*>(badUtf8[i].data()), badUtf8[i].size()};
        OgmrMeasureId badMid = 555u;
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, badSv, &badMid), OGMR_STATUS_INVALID_ARGUMENT) << "utf8_m=" << i;
        EXPECT_EQ(badMid, OGMR_MEASURE_ID_NONE);

        OgmrConceptDesc badCd{badSv, mid, 0u, nullptr};
        OgmrConceptId badCid = 555u;
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &badCd, &badCid), OGMR_STATUS_INVALID_ARGUMENT) << "utf8_c=" << i;
        EXPECT_EQ(badCid, OGMR_CONCEPT_ID_NONE);
    }
    // Valid multi-byte UTF-8 (2-byte Greek alpha + 4-byte emoji) accepted cleanly
    const uint8_t validUtf8Bytes[] = {0xCEu, 0xB1u, 0xF0u, 0x9Fu, 0x94u, 0xA5u};
    OgmrMeasureId midUtf8 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(
                  lb, OgmrStringView{reinterpret_cast<const char*>(validUtf8Bytes), sizeof(validUtf8Bytes)}, &midUtf8),
              OGMR_STATUS_OK);
    EXPECT_NE(midUtf8, OGMR_MEASURE_ID_NONE);

    // Duplicate name with OGMR_STRLEN collides with explicit slice
    OgmrMeasureId midDup = 777u;
    EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("mana"), &midDup), OGMR_STATUS_ALREADY_EXISTS);
    EXPECT_EQ(midDup, OGMR_MEASURE_ID_NONE);

    // Explicit-length & empty-name checks for ogmrLexiconBuilderAddConcept (T4-M7)
    {
        OgmrConceptId cidCheck = 888u;
        OgmrConceptDesc emptyC1{OgmrStringView{"", OGMR_STRLEN}, mid, 0u, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &emptyC1, &cidCheck), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(cidCheck, OGMR_CONCEPT_ID_NONE);

        cidCheck = 888u;
        OgmrConceptDesc emptyC2{OgmrStringView{nullptr, 0u}, mid, 0u, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &emptyC2, &cidCheck), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(cidCheck, OGMR_CONCEPT_ID_NONE);

        cidCheck = 888u;
        OgmrConceptDesc badNullC{OgmrStringView{nullptr, 4u}, mid, 0u, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &badNullC, &cidCheck), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(cidCheck, OGMR_CONCEPT_ID_NONE);

        const char rawConcept[4] = {'b', 'o', 'l', 't'}; // intentionally non-NUL-terminated
        OgmrConceptDesc explC{OgmrStringView{rawConcept, 4u}, mid, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &explC, &cidCheck), OGMR_STATUS_OK);
        EXPECT_NE(cidCheck, OGMR_CONCEPT_ID_NONE);
        OgmrConceptId cidDup = 999u;
        OgmrConceptDesc dupExplC{sv("bolt"), mid, 0u, nullptr};
        EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &dupExplC, &cidDup), OGMR_STATUS_ALREADY_EXISTS);
        EXPECT_EQ(cidDup, OGMR_CONCEPT_ID_NONE);
    }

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

    // Node parameter span (paramCount > 0 && params == NULL), negative finite params (clamped), and non-finite rejection
    OgmrLexicon lexTmp = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lexTmp), OGMR_STATUS_OK);
    OgmrPatternBuilder pbTmp = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lexTmp, &pbTmp), OGMR_STATUS_OK);
    OgmrNodeId tmpNode = 999u;
    OgmrNodeDesc nullParamsDesc{mid, cid, 0.0, 0.0, 3u, nullptr};
    EXPECT_EQ(ogmrPatternBuilderAddNode(pbTmp, &nullParamsDesc, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(tmpNode, OGMR_NODE_ID_NONE);

    // Negative finite concept params are valid & clamped to concept range; non-finite params are rejected (T2-M5)
    double negFinParams[3] = {-100.0, -50.0, -25.0};
    OgmrNodeDesc negParamsDesc{0u, cid, 0.0, 0.0, 3u, negFinParams};
    ASSERT_EQ(ogmrPatternBuilderAddNode(pbTmp, &negParamsDesc, &tmpNode), OGMR_STATUS_OK);
    EXPECT_NE(tmpNode, OGMR_NODE_ID_NONE);

    double badNonFinParams[3] = {0.0, std::numeric_limits<double>::quiet_NaN(), 1.0};
    OgmrNodeDesc nanParamsDesc{0u, cid, 0.0, 0.0, 3u, badNonFinParams};
    tmpNode = 999u;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pbTmp, &nanParamsDesc, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(tmpNode, OGMR_NODE_ID_NONE);

    badNonFinParams[1] = -std::numeric_limits<double>::infinity();
    tmpNode = 999u;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pbTmp, &nanParamsDesc, &tmpNode), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(tmpNode, OGMR_NODE_ID_NONE);

    ogmrPatternBuilderRelease(pbTmp);
    ogmrLexiconRelease(lexTmp);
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
            // OUT(concept) rejects NaN / +Inf / -Inf / negative gain / bad view with INVALID_ARGUMENT
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, okView, -0.1), OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, okView, std::numeric_limits<double>::quiet_NaN()),
                      OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, okView, std::numeric_limits<double>::infinity()),
                      OGMR_STATUS_INVALID_ARGUMENT);
            EXPECT_EQ(ogmrStepContextAddMatch(sctx, okView, -std::numeric_limits<double>::infinity()),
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
        constexpr size_t kMinLocusAlign = std::max<size_t>(16u, alignof(std::max_align_t));
        for (uint32_t i = 0; i < count; ++i) {
            if (entries[i].locus.size > 0u) {
                EXPECT_EQ(reinterpret_cast<uintptr_t>(entries[i].locus.data) % kMinLocusAlign, 0u)
                    << "mergeLoci entry " << i << " locus is not aligned to max(16, alignof(max_align_t))";
            } else {
                EXPECT_EQ(entries[i].locus.data, nullptr);
            }
        }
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

    // Non-finite / negative dTau on a LIVE Run MUST fail with INVALID_ARGUMENT without mutating state (T4-M6)
    EXPECT_EQ(ogmrRunStep(run, -0.5), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrRunStep(run, std::numeric_limits<double>::quiet_NaN()), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrRunStep(run, std::numeric_limits<double>::infinity()), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrRunStep(run, -std::numeric_limits<double>::infinity()), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_ACTIVE);
    EXPECT_FALSE(fw.checkedInOpen);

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

    // Verify O(1) direct-handle lookup & closed-channel safety across >100 closed transient handles (T4-M8)
    {
        struct ManyClosedSt {
            std::vector<OgmrChannel> closed;
            int stepCount = 0;
        } mcs;
        OgmrAdapter adpMany{};
        adpMany.userdata = &mcs;
        adpMany.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) -> double {
            return std::numeric_limits<double>::infinity();
        };
        adpMany.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* s = static_cast<ManyClosedSt*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++s->stepCount;
                if (s->stepCount >= 512) (void)ogmrStepContextClose(sctx);
                return 10.0;
            }
            return 0.0; // forces OUT(NONE) spill channel per step
        };
        adpMany.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            static_cast<ManyClosedSt*>(ud)->closed.push_back(info->channel);
        };
        OgmrRun manyRun = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adpMany, nullptr, &manyRun), OGMR_STATUS_OK);
        for (int t = 0; t < 256; ++t) {
            if (ogmrRunGetState(manyRun) != OGMR_RUN_STATE_ACTIVE) break;
            ASSERT_EQ(ogmrRunStep(manyRun, 1.0), OGMR_STATUS_OK);
        }
        EXPECT_GT(mcs.closed.size(), 100u);
        for (OgmrChannel ch : mcs.closed) {
            EXPECT_EQ(ogmrChannelGetRun(ch), manyRun);
            EXPECT_EQ(ogmrChannelWake(ch), OGMR_STATUS_INVALID_STATE);
        }
        ogmrRunRelease(manyRun);
    }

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

    // 7c. Reentrancy firewall inside closeChannel AND onDiagnostic (T4-M8 / T2-L1):
    //     Mutating calls (RunStep / RunCancel / ChannelWake) MUST return REENTRANT_CALL;
    //     read-only queries (ogmrRunGetState / ogmrChannelGetRun) MUST remain permitted!
    {
        struct CloseDiagReent {
            OgmrRun run = nullptr;
            OgmrChannel chIn = nullptr;
            bool checkedDiag = false;
            bool checkedClose = false;
        } cdr;

        OgmrAdapter adpCD{};
        adpCD.userdata = &cdr;
        adpCD.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            auto* s = static_cast<CloseDiagReent*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                s->chIn = info->channel;
                return -1.0; // triggers BANDWIDTH_CLAMPED diagnostic + immediate closeChannel!
            }
            return std::numeric_limits<double>::infinity();
        };
        adpCD.stepChannel = [](void*, const OgmrChannelStep*, OgmrStepContext) -> double { return 0.0; };
        adpCD.closeChannel = [](void* ud, const OgmrChannelClose* info) {
            auto* s = static_cast<CloseDiagReent*>(ud);
            EXPECT_EQ(ogmrRunStep(s->run, 1.0), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrRunCancel(s->run), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrChannelWake(info->channel), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrRunGetState(s->run), OGMR_RUN_STATE_ACTIVE);
            EXPECT_EQ(ogmrChannelGetRun(info->channel), s->run);
            s->checkedClose = true;
        };
        adpCD.onDiagnostic = [](void* ud, const OgmrDiagnostic* diag) {
            auto* s = static_cast<CloseDiagReent*>(ud);
            EXPECT_EQ(diag->code, OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED);
            EXPECT_EQ(ogmrRunStep(s->run, 1.0), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrRunCancel(s->run), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrChannelWake(s->chIn), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrRunGetState(s->run), OGMR_RUN_STATE_ACTIVE);
            EXPECT_EQ(ogmrChannelGetRun(diag->channel), s->run);
            s->checkedDiag = true;
        };

        ASSERT_EQ(ogmrRunCreate(g, &adpCD, nullptr, &cdr.run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(cdr.run, 1.0), OGMR_STATUS_OK);
        EXPECT_TRUE(cdr.checkedDiag);
        EXPECT_TRUE(cdr.checkedClose);
        EXPECT_EQ(ogmrRunGetState(cdr.run), OGMR_RUN_STATE_FINISHED);
        ogmrRunRelease(cdr.run);
    }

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
    OgmrPattern pat = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pat), OGMR_STATUS_OK);
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    constexpr int kThreads = 8;
    constexpr int kRunsPerThread = 64;
    std::atomic<int> passed{0};
    std::barrier startBarrier(kThreads);
    std::vector<std::thread> workers;
    workers.reserve(kThreads);

    // Synchronize all 8 workers on std::barrier to exercise genuine concurrent reads across
    // shared immutable OgmrLexicon, OgmrPattern, AND OgmrGraph simultaneously (T4-M8)!
    for (int t = 0; t < kThreads; ++t) {
        workers.emplace_back([&, t]() {
            startBarrier.arrive_and_wait();
            for (int r = 0; r < kRunsPerThread; ++r) {
                OgmrGraph localGraph = nullptr;
                OgmrGraph useGraph = graph;
                if ((r % 8) == 0) {
                    OgmrCompositionBuilder cb = nullptr;
                    OgmrInstanceId iid = 0;
                    // T4-M8: require concurrent composition to succeed (never silently substitute prebuilt graph!)
                    if (ogmrCompositionBuilderCreate(lex, &cb) == OGMR_STATUS_OK &&
                        ogmrCompositionBuilderAddInstance(cb, pat, &iid) == OGMR_STATUS_OK &&
                        ogmrCompositionBuilderBuildGraph(cb, &localGraph) == OGMR_STATUS_OK) {
                        useGraph = localGraph;
                    } else {
                        useGraph = nullptr;
                    }
                    ogmrCompositionBuilderRelease(cb);
                }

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
                if (useGraph &&
                    ogmrRunCreate(useGraph, &adp, &rdesc, &run) == OGMR_STATUS_OK &&
                    ogmrRunStep(run, 1.0) == OGMR_STATUS_OK &&
                    ogmrRunGetState(run) == OGMR_RUN_STATE_FINISHED &&
                    std::fabs(absorbed - 80.0) < 1e-12) {
                    passed.fetch_add(1, std::memory_order_relaxed);
                }
                ogmrRunRelease(run);
                ogmrGraphRelease(localGraph);
            }
        });
    }
    for (auto& th : workers) th.join();
    EXPECT_EQ(passed.load(), kThreads * kRunsPerThread);

    ogmrGraphRelease(graph);
    ogmrPatternRelease(pat);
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
        OgmrRun run = reinterpret_cast<OgmrRun>(0xCAFE);
        EXPECT_EQ(ogmrRunCreate(g, &adp, &badRunDesc, &run), OGMR_STATUS_INVALID_ARGUMENT);
        EXPECT_EQ(run, nullptr);
        std::memcpy(&badRunDesc.stepMode, &badVal2, sizeof(uint32_t));
        run = reinterpret_cast<OgmrRun>(0xBEEF);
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
        OgmrStatus buildSt = OGMR_STATUS_INVALID_STATE;
        {
            ForbidGlobalNewGuard noGlobalNew;
            buildSt = ogmrPatternBuilderBuildGraph(pb, &g);
            EXPECT_EQ(noGlobalNew.violations(), 0u)
                << "Order-B 2049-node build bypassed custom OgmrAllocator via global ::operator new!";
        }
        ASSERT_EQ(buildSt, OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_GT(ta.allocCount, 0u);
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
    bool sawMatchAccepted = false;
    bool sawMatchOom = false;
    for (size_t faultDelta = 0; faultDelta < 40; ++faultDelta) {
        TrackingAllocator ta;
        OgmrAllocator ca = ta.vtable();
        OgmrContextDesc cdesc{&ca, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cdesc, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId cAct = 0, cFlow = 0, cMatch = 0, cRest = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("M"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cdAct{sv("Act"), m, 0, nullptr};
        OgmrConceptDesc cdFlow{sv("Flow"), m, 0, nullptr};
        OgmrConceptDesc cdMatch{sv("Match"), m, 0, nullptr};
        OgmrConceptDesc cdRest{sv("Rest"), m, 0, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdAct, &cAct), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdFlow, &cFlow), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdMatch, &cMatch), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdRest, &cRest), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dAct{m, cAct, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dFlow{m, cFlow, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dMatch{m, cMatch, 0.0, 0.0, 0, nullptr};
        OgmrNodeDesc dRest{m, cRest, 0.0, 0.0, 0, nullptr};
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
            OgmrConceptId cAct = 0, cFlow = 0, cMatch = 0, cRest = 0;
            int actStepCalls = 0;
            bool actClosed = false;
            bool matchAccepted = false;
            bool matchOom = false;
            double flowAbs = 0.0;
            double matchAbs = 0.0;
            double restAbs = 0.0;
            double unhAbs = 0.0;
        } ss{cAct, cFlow, cMatch, cRest};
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
                OgmrStatus mst = ogmrStepContextAddMatch(sctx, OgmrBytesView{&hit, sizeof(hit)}, 0.4);
                EXPECT_TRUE(mst == OGMR_STATUS_OK || mst == OGMR_STATUS_OUT_OF_MEMORY);
                if (mst == OGMR_STATUS_OK) s->matchAccepted = true;
                else if (mst == OGMR_STATUS_OUT_OF_MEMORY) s->matchOom = true;
                EXPECT_EQ(ogmrStepContextClose(sctx), OGMR_STATUS_OK);
                return 2.0;
            }
            if (info->conceptId == s->cFlow) s->flowAbs += info->budget;
            else if (info->conceptId == s->cMatch) s->matchAbs += info->budget;
            else if (info->conceptId == s->cRest) s->restAbs += info->budget;
            else if (info->conceptId == OGMR_CONCEPT_ID_NONE) s->unhAbs += info->budget;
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
        EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
        // Verify exact downstream commitment: 10.0 = 2.0 (consumed) + 2.0 (FLOW) + 6.0 (MATCH+REST+unhandled) (T4-M7)
        EXPECT_NEAR(ss.flowAbs, 2.0, 1e-9);
        if (ss.matchAccepted) {
            EXPECT_NEAR(ss.matchAbs, 1.2, 1e-9);
            EXPECT_NEAR(ss.restAbs, 1.8, 1e-9);
            EXPECT_NEAR(ss.unhAbs, 3.0, 1e-9);
        } else {
            EXPECT_NEAR(ss.matchAbs, 0.0, 1e-9);
            EXPECT_NEAR(ss.restAbs, 3.0, 1e-9);
            EXPECT_NEAR(ss.unhAbs, 3.0, 1e-9);
        }
        if (ss.matchAccepted) sawMatchAccepted = true;
        if (ss.matchOom) sawMatchOom = true;
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean()) << "Leak at settle faultDelta=" << faultDelta;
    }
    EXPECT_TRUE(sawMatchAccepted); // T4-M7: sweep MUST observe accepted AddMatch branch
    EXPECT_TRUE(sawMatchOom);      // T4-M7: sweep MUST observe AddMatch OOM branch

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

    // 4. Multi-IN Stage-1 pre-reservation OOM boundary (T2-M4 / A3):
    //    Two open auto-IN channels: failing the pre-reservation before Stage-1 IN callbacks fires ZERO
    //    partial IN step callbacks; restoring allocator allows clean retry to FINISHED with exact total!
    {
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
        OgmrNodeDesc dOut{m, cSink, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nIn1 = 0, nIn2 = 0, nOut = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &nIn2), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &nOut), OGMR_STATUS_OK);
        OgmrChannelDesc e0{nIn1, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{nIn2, nOut, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct TwoInSt {
            int inOpens = 0;
            int inSteps = 0;
            double outAbs = 0.0;
        } ts;
        OgmrAdapter adp{};
        adp.userdata = &ts;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) ++static_cast<TwoInSt*>(ud)->inOpens;
            return std::numeric_limits<double>::infinity();
        };
        adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            auto* s = static_cast<TwoInSt*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                ++s->inSteps;
                (void)ogmrStepContextClose(sctx);
                return 7.0;
            }
            s->outAbs += info->budget;
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};

        // Sweep faultDelta across Stage 0 & Stage 1: pre-reservation in stepInChannels guarantees we NEVER
        // hit OOM between the 1st and 2nd IN stepChannel callback (inSteps is strictly 0 or 2, NEVER 1!),
        // AND at least one faultDelta hits right inside stepInChannels pre-reservation (inOpens == 2, inSteps == 0).
        bool hitPreReserveOom = false;
        for (size_t faultDelta = 0; faultDelta < 16; ++faultDelta) {
            ts = TwoInSt{};
            OgmrRun run = nullptr;
            ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
            ta.failAtCall = ta.totalAllocOps + faultDelta;
            const OgmrStatus st1 = ogmrRunStep(run, 1.0);
            ta.failAtCall = std::numeric_limits<size_t>::max();
            ASSERT_TRUE(st1 == OGMR_STATUS_OK || st1 == OGMR_STATUS_OUT_OF_MEMORY);
            if (st1 == OGMR_STATUS_OUT_OF_MEMORY) {
                EXPECT_TRUE(ts.inSteps == 0 || ts.inSteps == 2)
                    << "Partial Stage-1 IN commit at faultDelta=" << faultDelta << " inSteps=" << ts.inSteps;
                if (ts.inOpens == 2 && ts.inSteps == 0) {
                    hitPreReserveOom = true;
                }
                EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_ACTIVE);
                ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
            }
            EXPECT_EQ(ts.inSteps, 2);
            EXPECT_NEAR(ts.outAbs, 14.0, 1e-9);
            EXPECT_EQ(ogmrRunGetState(run), OGMR_RUN_STATE_FINISHED);
            ogmrRunRelease(run);
        }
        EXPECT_TRUE(hitPreReserveOom);

        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_TRUE(ta.clean());
    }
}

/* ========================================================================= */
/* 12. Round 5 Closure: 256-SCC Cyclic Solver Zero-Global-New & Alignment    */
/* ========================================================================= */

TEST(CApiTcb, Round5_Cyclic256SccZeroGlobalNewAndEmptyMergeLocusAlignment) {
    // 1. Track 2 Medium #1: 256 independent finitely fed router SCCs + fed cyclic 0.5 router loop
    //    forces coreSupplyCapExact into Howard Policy Iteration with >256 SCCs -> MUST use ZERO global ::operator new!
    {
        TrackingAllocator ta;
        OgmrAllocator vt = ta.vtable();
        OgmrContextDesc cd{&vt, 0u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);

        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cdesc{sv("act"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        const double kInf = std::numeric_limits<double>::infinity();

        // Cyclic 0.5 self-loop: in0 --(1, B=1)--> r0 --(0.5, B=100)--> r0, r0 --(0.5, B=inf)--> w0 (exact topoB = 1.0)
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dR{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m, c, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId in0 = 0, r0 = 0, w0 = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &in0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &r0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &w0), OGMR_STATUS_OK);
        OgmrChannelDesc eInR0{in0, r0, OGMR_EXIT_KIND_NONE, 1.0, 1.0};
        OgmrChannelDesc eLoop{r0, r0, OGMR_EXIT_KIND_NONE, 0.5, 100.0};
        OgmrChannelDesc eR0W0{r0, w0, OGMR_EXIT_KIND_NONE, 0.5, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eInR0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eLoop), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &eR0W0), OGMR_STATUS_OK);

        // Add 260 independent finitely fed router SCCs (each creates its own SCC in policy solve!)
        for (int i = 0; i < 260; ++i) {
            OgmrNodeId ri = 0, wi = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dR, &ri), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &wi), OGMR_STATUS_OK);
            // Weight sum from in0 must remain <= 1.0, so give each component its own auto-IN source!
            OgmrNodeId ini = 0;
            ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &ini), OGMR_STATUS_OK);
            OgmrChannelDesc e1{ini, ri, OGMR_EXIT_KIND_NONE, 1.0, 2.0};
            OgmrChannelDesc e2{ri, wi, OGMR_EXIT_KIND_NONE, 1.0, kInf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        }

        OgmrGraph g = nullptr;
        OgmrStatus buildSt = OGMR_STATUS_INVALID_STATE;
        {
            ForbidGlobalNewGuard noGlobalNew;
            buildSt = ogmrPatternBuilderBuildGraph(pb, &g);
            EXPECT_EQ(noGlobalNew.violations(), 0u)
                << "coreSupplyCapExact bypassed custom OgmrAllocator via global ::operator new!";
        }
        ASSERT_EQ(buildSt, OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        // Verify cyclic loop's OUT still receives exact topoB = 1.0
        bool sawCyclicTopoB1 = false;
        OgmrAdapter adp{};
        adp.userdata = &sawCyclicTopoB1;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_OUT && info->conceptId != OGMR_CONCEPT_ID_NONE) {
                if (std::fabs(info->topologyBandwidth - 1.0) < 1e-12) {
                    *static_cast<bool*>(ud) = true;
                }
            }
            return std::numeric_limits<double>::infinity();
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
        EXPECT_TRUE(sawCyclicTopoB1);

        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
        EXPECT_GT(ta.allocCount, 0u);
        EXPECT_TRUE(ta.clean());
    }

    // 2. Track 4 T4-M8: mergeLoci with BOTH an empty (size == 0 -> data == NULL) AND non-empty locus
    //    verifies exact max(16, alignof(max_align_t)) alignment and NULL pointer for empty views!
    {
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder lb = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        OgmrMeasureId m = 0;
        OgmrConceptId c = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m"), &m), OGMR_STATUS_OK);
        OgmrConceptDesc cdesc{sv("act"), m, 0u, nullptr};
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &cdesc, &c), OGMR_STATUS_OK);
        OgmrLexicon lex = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(lb);

        OgmrPatternBuilder pb = nullptr;
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc dIn{m, 0u, 0.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dLif{m, 0u, 5.0, 0.0, 0u, nullptr};
        OgmrNodeDesc dOut{m, c, 0.0, 0.0, 0u, nullptr};
        OgmrNodeId in0 = 0, in1 = 0, lif = 0, out = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &in0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dIn, &in1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dLif, &lif), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &dOut, &out), OGMR_STATUS_OK);
        const double kInf = std::numeric_limits<double>::infinity();
        OgmrChannelDesc e0{in0, lif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e1{in1, lif, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        OgmrChannelDesc e2{lif, out, OGMR_EXIT_KIND_NONE, 1.0, kInf};
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e1), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &e2), OGMR_STATUS_OK);
        OgmrGraph g = nullptr;
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &g), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);

        struct AlignSt {
            int openIdx = 0;
            bool sawEmptyNull = false;
            bool sawNonEmptyAligned = false;
        } as;
        OgmrAdapter adp{};
        adp.userdata = &as;
        adp.openChannel = [](void* ud, const OgmrChannelOpen* info, OgmrOpenContext octx) -> double {
            auto* s = static_cast<AlignSt*>(ud);
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                if (s->openIdx++ == 0) {
                    EXPECT_EQ(ogmrOpenContextSetLocus(octx, OgmrBytesView{nullptr, 0u}), OGMR_STATUS_OK);
                } else {
                    const uint8_t payload[19] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19};
                    EXPECT_EQ(ogmrOpenContextSetLocus(octx, OgmrBytesView{payload, sizeof(payload)}), OGMR_STATUS_OK);
                }
            }
            return std::numeric_limits<double>::infinity();
        };
        adp.stepChannel = [](void*, const OgmrChannelStep* info, OgmrStepContext sctx) -> double {
            if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
                (void)ogmrStepContextClose(sctx);
                return 3.0;
            }
            return info->budget;
        };
        adp.closeChannel = [](void*, const OgmrChannelClose*) {};
        adp.mergeLoci = [](void* ud, uint32_t count, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink) -> OgmrBool {
            auto* s = static_cast<AlignSt*>(ud);
            constexpr size_t kMinAlign = std::max<size_t>(16u, alignof(std::max_align_t));
            EXPECT_EQ(count, 2u);
            for (uint32_t i = 0; i < count; ++i) {
                if (entries[i].locus.size == 0u) {
                    EXPECT_EQ(entries[i].locus.data, nullptr);
                    s->sawEmptyNull = true;
                } else {
                    EXPECT_EQ(reinterpret_cast<uintptr_t>(entries[i].locus.data) % kMinAlign, 0u);
                    s->sawNonEmptyAligned = true;
                }
            }
            (void)ogmrLocusSinkWrite(sink, entries[0].locus);
            return OGMR_TRUE;
        };

        OgmrRun run = nullptr;
        ASSERT_EQ(ogmrRunCreate(g, &adp, nullptr, &run), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrRunStep(run, 1.0), OGMR_STATUS_OK);
        EXPECT_TRUE(as.sawEmptyNull);
        EXPECT_TRUE(as.sawNonEmptyAligned);
        ogmrRunRelease(run);
        ogmrGraphRelease(g);
        ogmrLexiconRelease(lex);
        ogmrContextRelease(ctx);
    }
}

/* ========================================================================= */
/* 13. Round 7 allocator coverage and bound-measure precedence                */
/* ========================================================================= */

#if defined(OGMR_STATIC) && !defined(__SANITIZE_ADDRESS__)
TEST(CApiTcb, Round7_GlobalNewInterposition) {
    // Exercise each entry point directly so new-expression elision cannot hide a missing hook.
    constexpr std::align_val_t a{64};
    g_globalNewViolations = 0;
    g_forbidGlobalNew = true;
    void* p = ::operator new(3);
    void* q = ::operator new[](3);
    void* r = ::operator new(3, std::nothrow);
    void* s = ::operator new[](3, std::nothrow);
    void* ap = ::operator new(3, a);
    void* aq = ::operator new[](3, a);
    void* ar = ::operator new(3, a, std::nothrow);
    void* as = ::operator new[](3, a, std::nothrow);
    g_forbidGlobalNew = false;
    EXPECT_EQ(g_globalNewViolations, 8u);
    EXPECT_NE(r, nullptr);
    EXPECT_NE(s, nullptr);
    for (void* ptr : {ap, aq, ar, as}) {
        EXPECT_NE(ptr, nullptr);
        EXPECT_EQ(reinterpret_cast<uintptr_t>(ptr) % 64u, 0u);
    }
    ::operator delete(p, size_t{3});
    ::operator delete[](q, size_t{3});
    ::operator delete(r, std::nothrow);
    ::operator delete[](s, std::nothrow);
    ::operator delete(ap, size_t{3}, a);
    ::operator delete[](aq, size_t{3}, a);
    ::operator delete(ar, a, std::nothrow);
    ::operator delete[](as, a, std::nothrow);
}
#endif

struct ConversionCosts { size_t calls, bytes; };

static void runConversionAllocationCase(bool direct, bool extended, size_t failSite, ConversionCosts& costs) {
    TrackingAllocator ta;
    OgmrAllocator vt = ta.vtable();
    OgmrContextDesc cd{&vt, 0u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId measures[7]{};
    const char names[] = "abcdefg";
    for (size_t i = 0; i < 7; ++i) {
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, {names + i, 1}, &measures[i]), OGMR_STATUS_OK);
        if (i > 0) {
            const double rate = extended ? std::ldexp(1.0, i <= 3 ? 900 : -900) : 1.0;
            ASSERT_EQ(ogmrLexiconBuilderAddConversion(lb, measures[i - 1], measures[i], rate, 0.0), OGMR_STATUS_OK);
        }
    }
    OgmrConceptId sink = 0;
    OgmrConceptDesc out{sv("out"), measures[6], 0u, nullptr};
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &out, &sink), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    constexpr double inf = std::numeric_limits<double>::infinity();
    OgmrNodeId prev = 0;
    for (size_t i = 0; i < 7; i += direct ? 6 : 1) {
        OgmrNodeId id = 0;
        OgmrNodeDesc nd{measures[i], i == 6 ? sink : 0u, 0.0, 0.0, 0u, nullptr};
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &id), OGMR_STATUS_OK);
        if (i > 0) {
            OgmrChannelDesc edge{prev, id, OGMR_EXIT_KIND_NONE, 1.0, inf};
            ASSERT_EQ(ogmrPatternBuilderAddChannel(pb, &edge), OGMR_STATUS_OK);
        }
        prev = id;
    }
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    struct Delivery { double amount = 0.0; int inputs = 0, outputs = 0; } received;
    OgmrAdapter adp{};
    adp.userdata = &received;
    adp.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) { return inf; };
    adp.stepChannel = [](void* ud, const OgmrChannelStep* info, OgmrStepContext sc) {
        if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
            ++static_cast<Delivery*>(ud)->inputs;
            (void)ogmrStepContextClose(sc);
            return 0x1p1000;
        }
        if (info->conceptId != OGMR_CONCEPT_ID_NONE) {
            auto& delivery = *static_cast<Delivery*>(ud);
            ++delivery.outputs;
            delivery.amount += info->budget;
        }
        return info->budget;
    };
    adp.closeChannel = [](void*, const OgmrChannelClose*) {};

    // Cover creation, growth to 2^3700, return to 2^1000 and destruction.
    OgmrRun run = nullptr;
    OgmrStatus createStatus{}, stepStatus{}, finalStatus{};
    OgmrRunState state = OGMR_RUN_STATE_ACTIVE;
    bool balanced = false;
    {
        ForbidGlobalNewGuard noGlobalNew;
        createStatus = ogmrRunCreate(graph, &adp, nullptr, &run);
        const size_t before = ta.totalAllocOps;
        const size_t bytesBefore = ta.totalBytes;
        if (failSite) ta.failAtCall = before + failSite - 1;
        stepStatus = run ? ogmrRunStep(run, 1.0) : OGMR_STATUS_INVALID_STATE;
        costs = {ta.totalAllocOps - before, ta.totalBytes - bytesBefore};
        ta.failAtCall = std::numeric_limits<size_t>::max();
        finalStatus = stepStatus == OGMR_STATUS_OUT_OF_MEMORY ? ogmrRunStep(run, 1.0) : stepStatus;
        state = run ? ogmrRunGetState(run) : OGMR_RUN_STATE_ACTIVE;
        balanced = run && run->isLedgerBalanced(0.0);
        ogmrRunRelease(run);
        EXPECT_EQ(noGlobalNew.violations(), 0u);
    }
    EXPECT_TRUE(balanced);
    EXPECT_EQ(createStatus, OGMR_STATUS_OK);
    EXPECT_EQ(stepStatus, failSite ? OGMR_STATUS_OUT_OF_MEMORY : OGMR_STATUS_OK);
    EXPECT_EQ(finalStatus, OGMR_STATUS_OK);
    EXPECT_EQ(state, OGMR_RUN_STATE_FINISHED);
    EXPECT_EQ(received.inputs, 1);
    EXPECT_EQ(received.outputs, 1);
    EXPECT_EQ(received.amount, 0x1p1000);
    ogmrGraphRelease(graph);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(ta.clean());
}

TEST(CApiTcb, Round7_ExtendedConversionUsesCustomAllocator) {
    ConversionCosts chain{}, control{}, extended{};
    ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(false, true, 0, chain));
    ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(true, false, 0, control));
    ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(true, true, 0, extended));
    ASSERT_GT(control.calls, 0u);
    EXPECT_GT(extended.calls, control.calls);
    EXPECT_GT(extended.bytes, control.bytes);
    RecordProperty("inlineCalls", static_cast<int>(control.calls));
    RecordProperty("extendedCalls", static_cast<int>(extended.calls));
    RecordProperty("inlineBytes", static_cast<int>(control.bytes));
    RecordProperty("extendedBytes", static_cast<int>(extended.bytes));
    ASSERT_GT(chain.calls, 0u);
    for (size_t site = 1; site <= chain.calls; ++site) {
        SCOPED_TRACE(site);
        ConversionCosts interrupted{};
        ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(false, true, site, interrupted));
    }
    for (size_t site = 1; site <= extended.calls; ++site) {
        SCOPED_TRACE(site);
        ConversionCosts interrupted{};
        ASSERT_NO_FATAL_FAILURE(runConversionAllocationCase(true, true, site, interrupted));
    }
}

// 7.11 (T2-R4-L3). A bound concept rejects a mismatch before the measure lookup.
TEST(CApiTcb, Round7_BoundMeasurePrecedence) {
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(nullptr, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    OgmrMeasureId m1 = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("m1"), &m1), OGMR_STATUS_OK);
    OgmrConceptDesc bound{sv("bound"), m1, 0u, nullptr};
    OgmrConceptDesc unbound{sv("unbound"), OGMR_MEASURE_ID_NONE, 0u, nullptr};
    OgmrConceptId b = 0, u = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &bound, &b), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(lb, &unbound, &u), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);
    OgmrPatternBuilder pb = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    OgmrNodeDesc nd{99999u, b, 0.0, 0.0, 0u, nullptr};
    OgmrNodeId id = 42;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &id), OGMR_STATUS_INVALID_ARGUMENT);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);
    nd.conceptId = u;
    id = 42;
    EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &nd, &id), OGMR_STATUS_NOT_FOUND);
    EXPECT_EQ(id, OGMR_NODE_ID_NONE);
    ogmrPatternBuilderRelease(pb);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}

namespace {

// Only the builder whose operation invoked the allocator is busy. Each
// callback also builds an independent asset on the very same context.
struct BuilderHooks {
    TrackingAllocator ta;
    OgmrContext ctx = nullptr;
    OgmrLexiconBuilder lb = nullptr;
    OgmrPatternBuilder pb = nullptr;
    OgmrCompositionBuilder cb = nullptr;
    OgmrLexicon lex = nullptr;
    OgmrPattern pattern = nullptr;
    OgmrNodeDesc node{1, 0, 0.0, 0.0, 0, nullptr};
    OgmrChannelDesc edge{1, 2, OGMR_EXIT_KIND_NONE, 0.5, 1.0};
    OgmrWireDesc wire{1, 1, OGMR_EXIT_KIND_NONE, 2, 2, 0.5, 1.0};
    enum Kind { Lex, Pattern, Composition, Idle } active = Idle;
    bool inside = false, releasing = false;
    size_t probes[3][3]{};
    size_t finalProbes[3]{};

    void probe(size_t hook, const void* freed = nullptr) {
        if (active == Idle || inside) return;
        inside = true;
        ++probes[active][hook];
        const auto busy = OGMR_STATUS_REENTRANT_CALL;
        OgmrGraph graph = nullptr;
        if (active == Lex) {
            if (releasing && freed == lb) ++finalProbes[Lex];
            OgmrMeasureId m = 77;
            OgmrConceptId c = 88;
            OgmrConceptDesc desc{sv("nested"), 1, 0, nullptr};
            OgmrLexicon result = lex;
            EXPECT_NE(result, nullptr);
            EXPECT_EQ(ogmrLexiconBuilderImport(lb, lex), busy);
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("nested"), &m), busy);
            EXPECT_EQ(m, OGMR_MEASURE_ID_NONE);
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, 1, 2, 1.0, 0.0), busy);
            EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, &desc, &c), busy);
            EXPECT_EQ(c, OGMR_CONCEPT_ID_NONE);
            EXPECT_EQ(ogmrLexiconBuilderBuild(lb, &result), busy);
            EXPECT_EQ(result, nullptr);
            EXPECT_EQ(ogmrLexiconBuilderImport(lb, nullptr), busy);
            m = 77;
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, {}, &m), busy);
            EXPECT_EQ(m, OGMR_MEASURE_ID_NONE);
            EXPECT_EQ(ogmrLexiconBuilderAddMeasure(lb, {}, nullptr), busy);
            EXPECT_EQ(ogmrLexiconBuilderAddConversion(lb, 0, 0, -1.0, -1.0), busy);
            c = 88;
            EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, nullptr, &c), busy);
            EXPECT_EQ(c, OGMR_CONCEPT_ID_NONE);
            EXPECT_EQ(ogmrLexiconBuilderAddConcept(lb, nullptr, nullptr), busy);
            EXPECT_EQ(ogmrLexiconBuilderBuild(lb, nullptr), busy);
            ogmrLexiconBuilderRelease(lb);
        } else if (active == Pattern) {
            if (releasing && freed == pb) ++finalProbes[Pattern];
            OgmrPattern result = reinterpret_cast<OgmrPattern>(this);
            for (int i = 0; i < 4; ++i) {
                OgmrNodeId id = 42;
                EXPECT_EQ(ogmrPatternBuilderAddNode(pb, &node, &id), busy);
                EXPECT_EQ(id, OGMR_NODE_ID_NONE);
            }
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, &edge), busy);
            EXPECT_EQ(ogmrPatternBuilderBuild(pb, &result), busy);
            EXPECT_EQ(result, nullptr);
            graph = reinterpret_cast<OgmrGraph>(this);
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), busy);
            EXPECT_EQ(graph, nullptr);
            EXPECT_EQ(ogmrPatternBuilderAddNode(pb, nullptr, nullptr), busy);
            EXPECT_EQ(ogmrPatternBuilderAddChannel(pb, nullptr), busy);
            EXPECT_EQ(ogmrPatternBuilderBuild(pb, nullptr), busy);
            EXPECT_EQ(ogmrPatternBuilderBuildGraph(pb, nullptr), busy);
            ogmrPatternBuilderRelease(pb);
        } else {
            if (releasing && freed == cb) ++finalProbes[Composition];
            OgmrInstanceId id = 42;
            EXPECT_EQ(ogmrCompositionBuilderAddInstance(cb, pattern, &id), busy);
            EXPECT_EQ(id, OGMR_INSTANCE_ID_NONE);
            EXPECT_EQ(ogmrCompositionBuilderAddWire(cb, &wire), busy);
            graph = reinterpret_cast<OgmrGraph>(this);
            EXPECT_EQ(ogmrCompositionBuilderBuildGraph(cb, &graph), busy);
            EXPECT_EQ(graph, nullptr);
            EXPECT_EQ(ogmrCompositionBuilderAddInstance(cb, nullptr, nullptr), busy);
            EXPECT_EQ(ogmrCompositionBuilderAddWire(cb, nullptr), busy);
            EXPECT_EQ(ogmrCompositionBuilderBuildGraph(cb, nullptr), busy);
            ogmrCompositionBuilderRelease(cb);
        }
        OgmrLexiconBuilder independent = nullptr;
        OgmrLexicon own = nullptr;
        OgmrMeasureId id = 0;
        EXPECT_EQ(ogmrLexiconBuilderCreate(ctx, &independent), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrLexiconBuilderAddMeasure(independent, sv("own"), &id), OGMR_STATUS_OK);
        EXPECT_NE(id, OGMR_MEASURE_ID_NONE);
        EXPECT_EQ(ogmrLexiconBuilderBuild(independent, &own), OGMR_STATUS_OK);
        OgmrPatternBuilder otherPattern = nullptr;
        OgmrPattern built = nullptr;
        OgmrNodeDesc nd{id, 0, 0.0, 0.0, 0, nullptr};
        OgmrNodeId nodeId = 0;
        EXPECT_EQ(ogmrPatternBuilderCreate(own, &otherPattern), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrPatternBuilderAddNode(otherPattern, &nd, &nodeId), OGMR_STATUS_OK);
        EXPECT_EQ(nodeId, 1u);
        EXPECT_EQ(ogmrPatternBuilderBuild(otherPattern, &built), OGMR_STATUS_OK);
        OgmrCompositionBuilder otherComposition = nullptr;
        OgmrInstanceId instance = 0;
        EXPECT_EQ(ogmrCompositionBuilderCreate(own, &otherComposition), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrCompositionBuilderAddInstance(otherComposition, built, &instance), OGMR_STATUS_OK);
        EXPECT_EQ(instance, 1u);
        EXPECT_EQ(ogmrCompositionBuilderBuildGraph(otherComposition, &graph), OGMR_STATUS_OK);
        EXPECT_NE(graph, nullptr);
        ogmrGraphRelease(graph);
        ogmrCompositionBuilderRelease(otherComposition);
        ogmrPatternRelease(built);
        ogmrPatternBuilderRelease(otherPattern);
        ogmrLexiconRelease(own);
        ogmrLexiconBuilderRelease(independent);
        inside = false;
    }

    static void* OGMR_CALL resize(void* ud, void* p, size_t oldSize, size_t size, size_t align) {
        auto& self = *static_cast<BuilderHooks*>(ud);
        self.probe(1);
        return TrackingAllocator::doRealloc(&self.ta, p, oldSize, size, align);
    }
    static void OGMR_CALL freeBlock(void* ud, void* p, size_t size, size_t align) {
        auto& self = *static_cast<BuilderHooks*>(ud);
        self.probe(2, p);
        TrackingAllocator::doDealloc(&self.ta, p, size, align);
    }
    static void* OGMR_CALL allocate(void* ud, size_t size, size_t align) {
        auto& self = *static_cast<BuilderHooks*>(ud);
        self.probe(0);
        // CoreVec grows by moving objects. Use a two-stage allocation to
        // exercise the real reallocate hook inside each builder operation.
        if (self.active != Idle && !self.inside && size > 1) {
            void* p = TrackingAllocator::doAlloc(&self.ta, 1, align);
            if (!p) return nullptr;
            void* grown = resize(ud, p, 1, size, align);
            if (!grown) freeBlock(ud, p, 1, align);
            return grown;
        }
        return TrackingAllocator::doAlloc(&self.ta, size, align);
    }
};

} // namespace

TEST(CApiTcb, Round9_BuilderAllocatorReentrancy) {
    BuilderHooks h;
    OgmrAllocator hooks{&h, h.allocate, h.resize, h.freeBlock};
    OgmrContextDesc desc{&hooks, 128u, 0.0};
    ASSERT_EQ(ogmrContextCreate(&desc, &h.ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder seed = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(h.ctx, &seed), OGMR_STATUS_OK);
    OgmrMeasureId m = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(seed, sv("base"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderBuild(seed, &h.lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(seed);

    ASSERT_EQ(ogmrLexiconBuilderCreate(h.ctx, &h.lb), OGMR_STATUS_OK);
    h.active = BuilderHooks::Lex;
    ASSERT_EQ(ogmrLexiconBuilderImport(h.lb, h.lex), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(h.lb, sv("second"), &m), OGMR_STATUS_OK);
    EXPECT_GT(m, 1u);
    ASSERT_EQ(ogmrLexiconBuilderAddConversion(h.lb, 1, m, 1.0, 0.0), OGMR_STATUS_OK);
    OgmrConceptDesc cd{sv("sink"), 1, 0, nullptr};
    OgmrConceptId sink = 0;
    ASSERT_EQ(ogmrLexiconBuilderAddConcept(h.lb, &cd, &sink), OGMR_STATUS_OK);
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderBuild(h.lb, &lex), OGMR_STATUS_OK);
    h.active = BuilderHooks::Idle;

    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &h.pb), OGMR_STATUS_OK);
    h.active = BuilderHooks::Pattern;
    for (uint32_t i = 1; i <= 2; ++i) {
        OgmrNodeId id = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(h.pb, &h.node, &id), OGMR_STATUS_OK);
        EXPECT_EQ(id, i);
    }
    ASSERT_EQ(ogmrPatternBuilderAddChannel(h.pb, &h.edge), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderBuild(h.pb, &h.pattern), OGMR_STATUS_OK);
    OgmrGraph g = nullptr;
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(h.pb, &g), OGMR_STATUS_OK);
    h.active = BuilderHooks::Idle;
    ogmrGraphRelease(g);

    ASSERT_EQ(ogmrCompositionBuilderCreate(lex, &h.cb), OGMR_STATUS_OK);
    h.active = BuilderHooks::Composition;
    for (uint32_t i = 1; i <= 2; ++i) {
        OgmrInstanceId id = 0;
        ASSERT_EQ(ogmrCompositionBuilderAddInstance(h.cb, h.pattern, &id), OGMR_STATUS_OK);
        EXPECT_EQ(id, i);
    }
    ASSERT_EQ(ogmrCompositionBuilderAddWire(h.cb, &h.wire), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrCompositionBuilderBuildGraph(h.cb, &g), OGMR_STATUS_OK);
    h.active = BuilderHooks::Idle;
    ogmrGraphRelease(g);
    for (const auto& counts : h.probes) {
        for (size_t count : counts) EXPECT_GT(count, 0u);
    }

    h.releasing = true;
    h.active = BuilderHooks::Composition;
    ogmrCompositionBuilderRelease(h.cb);
    h.active = BuilderHooks::Pattern;
    ogmrPatternBuilderRelease(h.pb);
    h.active = BuilderHooks::Lex;
    ogmrLexiconBuilderRelease(h.lb);
    h.active = BuilderHooks::Idle;
    for (size_t count : h.finalProbes) EXPECT_EQ(count, 1u);
    ogmrPatternRelease(h.pattern);
    ogmrLexiconRelease(lex);
    ogmrLexiconRelease(h.lex);
    ogmrContextRelease(h.ctx);
    EXPECT_TRUE(h.ta.clean());
}

namespace {

// Blocks stay physically allocated until teardown. Each size/alignment pair
// has a LIFO stack, so a nested create must see the just-released storage.
struct RecyclingAllocator {
    bool reuse = true;
    std::map<std::pair<size_t, size_t>, std::vector<void*>> freeLists;
    std::map<void*, AllocRecord> live;
    size_t outstandingAllocs = 0, outstandingBytes = 0;
    void* watched = nullptr;
    size_t releases = 0;
    std::function<void()> hook;

    ~RecyclingAllocator() {
        for (auto& [key, blocks] : freeLists)
            for (void* ptr : blocks) TrackingAllocator::alignedFree(ptr, key.second);
        for (auto [ptr, block] : live) TrackingAllocator::alignedFree(ptr, block.align);
    }

    static void* OGMR_CALL allocate(void* ud, size_t size, size_t align) {
        auto& self = *static_cast<RecyclingAllocator*>(ud);
        auto& stack = self.freeLists[{size, align}];
        const bool recycle = self.reuse && !stack.empty();
        void* p = recycle ? stack.back() : TrackingAllocator::alignedMalloc(size, align);
        if (!p) return nullptr;
        if (recycle) stack.pop_back();
        EXPECT_TRUE(self.live.emplace(p, AllocRecord{size, align}).second);
        ++self.outstandingAllocs;
        self.outstandingBytes += size;
        return p;
    }

    static void OGMR_CALL deallocate(void* ud, void* p, size_t size, size_t align) {
        auto& self = *static_cast<RecyclingAllocator*>(ud);
        auto it = self.live.find(p);
        ASSERT_NE(it, self.live.end());
        ASSERT_EQ(it->second.size, size);
        ASSERT_EQ(it->second.align, align);
        self.live.erase(it);
        --self.outstandingAllocs;
        self.outstandingBytes -= size;
        self.freeLists[{size, align}].push_back(p);
        if (p == self.watched && ++self.releases == 1) self.hook();
    }

    static void* OGMR_CALL resize(void* ud, void* p, size_t oldSize, size_t size, size_t align) {
        void* next = allocate(ud, size, align);
        if (next) {
            std::memcpy(next, p, std::min(oldSize, size));
            deallocate(ud, p, oldSize, align);
        }
        return next;
    }

    template<class Handle, class Create, class Exercise>
    void recycle(Create create, Exercise exercise, void (OGMR_CALL *release)(Handle)) {
        const auto count = outstandingAllocs, bytes = outstandingBytes;
        Handle a = nullptr;
        ASSERT_EQ(create(&a), OGMR_STATUS_OK);
        ASSERT_NE(a, nullptr);
        releases = 0;
        watched = a;
        hook = [&] {
            Handle b = nullptr;
            ASSERT_EQ(create(&b), OGMR_STATUS_OK);
            ASSERT_EQ(static_cast<void*>(b), static_cast<void*>(a));
            exercise(b);
            release(b);
            EXPECT_EQ(releases, 2u);
            EXPECT_EQ(live.count(b), 0u);
        };
        release(a);
        watched = nullptr;
        hook = {};
        EXPECT_EQ(releases, 2u);
        EXPECT_EQ(outstandingAllocs, count);
        EXPECT_EQ(outstandingBytes, bytes);
    }
};

// Drop the last caller reference on the first allocation. First quarantine
// all frees, then repeat with immediate reuse inside the free callback.
struct LastOwnerPool : RecyclingAllocator {
    explicit LastOwnerPool(bool recycle) { reuse = recycle; }
    bool dropping = false;
    bool constructingRun = false;
    std::function<void()> dropOwner;
    size_t calls = 0, failAt = SIZE_MAX;
    void* first = nullptr;
    void* replacement = nullptr;
    AllocRecord record{};

    static void* OGMR_CALL request(void* ud, size_t size, size_t align) {
        auto& self = *static_cast<LastOwnerPool*>(ud);
        if (!self.watched) return allocate(&self, size, align);
        const auto index = self.calls++;
        if (index == 0) {
            self.dropping = true;
            self.dropOwner();
            self.dropping = false;
            // Force the API to unwind without copying a reclaimed source.
            if (self.releases || !self.live.count(self.watched)) return nullptr;
        }
        if (index == self.failAt) return nullptr;
        void* p = allocate(&self, size, align);
        if (index == 0) self.first = p;
        return p;
    }

    static void* OGMR_CALL grow(void* ud, void* p, size_t oldSize, size_t size, size_t align) {
        void* next = request(ud, size, align);
        if (next) {
            std::memcpy(next, p, std::min(size, oldSize));
            deallocate(static_cast<LastOwnerPool*>(ud), p, oldSize, align);
        }
        return next;
    }

    OgmrAllocator vtable() {
        return {this, request, grow, [](void* ud, void* p, size_t size, size_t align) {
            deallocate(static_cast<LastOwnerPool*>(ud), p, size, align);
        }};
    }

    template<class Handle>
    void arm(Handle& owner, void (OGMR_CALL *release)(Handle), size_t failure = SIZE_MAX) {
        watched = owner;
        record = live.at(watched);
        failAt = failure;
        dropOwner = [&owner, release] {
            Handle last = owner;
            owner = nullptr;
            release(last);
        };
        hook = [this] {
            ASSERT_FALSE(dropping) << "Owner reclaimed inside the first allocation";
            if (constructingRun) {
                ASSERT_NE(failAt, SIZE_MAX) << "Graph reclaimed before run release";
                ASSERT_NE(first, nullptr);
                ASSERT_EQ(live.count(first), 0u) << "Graph reclaimed before run storage";
            }
            if (!reuse) return;
            replacement = allocate(this, record.size, record.align);
            ASSERT_EQ(replacement, watched);
            std::memset(replacement, 0xa5, record.size);
        };
    }

    void checkReleased() {
        ASSERT_EQ(releases, 1u);
        if (!reuse) {
            ASSERT_EQ(live.count(watched), 0u);
            watched = nullptr;
            return;
        }
        ASSERT_NE(replacement, nullptr);
        ASSERT_EQ(replacement, watched);
        const auto* bytes = static_cast<const unsigned char*>(replacement);
        ASSERT_TRUE(std::all_of(bytes, bytes + record.size, [](unsigned char c) { return c == 0xa5; }));
        watched = nullptr;
        deallocate(this, replacement, record.size, record.align);
    }

    void checkEmpty() const {
        EXPECT_TRUE(live.empty());
        EXPECT_EQ(outstandingAllocs, 0u);
        EXPECT_EQ(outstandingBytes, 0u);
    }
};

} // namespace

TEST(CApiTcb, Round11_RecyclingAllocatorBuilderAndRunReuse) {
    RecyclingAllocator pool;
    OgmrAllocator vt{&pool, pool.allocate, pool.resize, pool.deallocate};
    OgmrContextDesc cd{&vt, 128u, 0.0};
    OgmrContext ctx = nullptr;
    ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
    OgmrLexiconBuilder lb = nullptr;
    OgmrMeasureId m = 0;
    OgmrLexicon lex = nullptr;
    ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("base"), &m), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = nullptr;
    OgmrNodeDesc node{m, 0, 1.0, 0.0, 0, nullptr};
    OgmrNodeId id = 0;
    OgmrPattern pattern = nullptr;
    OgmrGraph graph = nullptr;
    ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &node, &id), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderBuild(pb, &pattern), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
    ogmrPatternBuilderRelease(pb);

    pool.recycle([&](OgmrLexiconBuilder* b) { return ogmrLexiconBuilderCreate(ctx, b); },
                 [](OgmrLexiconBuilder b) {
                     OgmrMeasureId measure = 0;
                     EXPECT_EQ(ogmrLexiconBuilderAddMeasure(b, sv("fresh"), &measure), OGMR_STATUS_OK);
                 }, ogmrLexiconBuilderRelease);
    pool.recycle([&](OgmrPatternBuilder* b) { return ogmrPatternBuilderCreate(lex, b); },
                 [&](OgmrPatternBuilder b) {
                     OgmrNodeId added = 0;
                     EXPECT_EQ(ogmrPatternBuilderAddNode(b, &node, &added), OGMR_STATUS_OK);
                 }, ogmrPatternBuilderRelease);
    pool.recycle([&](OgmrCompositionBuilder* b) { return ogmrCompositionBuilderCreate(lex, b); },
                 [&](OgmrCompositionBuilder b) {
                     OgmrInstanceId instance = 0;
                     EXPECT_EQ(ogmrCompositionBuilderAddInstance(b, pattern, &instance), OGMR_STATUS_OK);
                 }, ogmrCompositionBuilderRelease);

    OgmrAdapter adapter{};
    adapter.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) { return 1.0; };
    adapter.stepChannel = [](void*, const OgmrChannelStep*, OgmrStepContext) { return 0.0; };
    adapter.closeChannel = [](void*, const OgmrChannelClose*) {};
    pool.recycle([&](OgmrRun* b) { return ogmrRunCreate(graph, &adapter, nullptr, b); },
                 [](OgmrRun b) {
                     EXPECT_EQ(ogmrRunGetState(b), OGMR_RUN_STATE_ACTIVE);
                     EXPECT_EQ(ogmrRunStep(b, 1.0), OGMR_STATUS_OK);
                     EXPECT_TRUE(b->isLedgerBalanced(0.0));
                 }, ogmrRunRelease);

    ogmrGraphRelease(graph);
    ogmrPatternRelease(pattern);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
    EXPECT_TRUE(pool.live.empty());
    EXPECT_EQ(pool.outstandingAllocs, 0u);
    EXPECT_EQ(pool.outstandingBytes, 0u);
}

static void checkLastOwnerOrder(bool recycle) {
    SCOPED_TRACE(recycle ? "recycle and poison" : "quarantine");
    // 13A (T2-R10-H1). A nonempty destination allocates while staging
    // its own copy, before import has copied any of the source records.
    {
        LastOwnerPool pool(recycle);
        auto vt = pool.vtable();
        OgmrContextDesc cd{&vt, 128u, 0.0};
        OgmrContext ctx = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        OgmrLexiconBuilder src = nullptr, dst = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &src), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &dst), OGMR_STATUS_OK);
        OgmrMeasureId a = 0, b = 0, local = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(src, sv("source"), &a), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(src, sv("target"), &b), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddConversion(src, a, b, 2.0, 0.25), OGMR_STATUS_OK);
        OgmrRange range{-3.0, 7.0};
        OgmrConceptDesc desc{sv("receive"), b, 1u, &range};
        OgmrConceptId receive = 0;
        ASSERT_EQ(ogmrLexiconBuilderAddConcept(src, &desc, &receive), OGMR_STATUS_OK);
        OgmrLexicon source = nullptr, imported = nullptr;
        ASSERT_EQ(ogmrLexiconBuilderBuild(src, &source), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(src);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(dst, sv("local"), &local), OGMR_STATUS_OK);
        pool.arm(source, ogmrLexiconRelease);
        OgmrStatus status{};
        ASSERT_NO_FATAL_FAILURE(status = ogmrLexiconBuilderImport(dst, source));
        ASSERT_EQ(status, OGMR_STATUS_OK);
        ASSERT_EQ(source, nullptr);
        ASSERT_NO_FATAL_FAILURE(pool.checkReleased());
        ASSERT_EQ(ogmrLexiconBuilderBuild(dst, &imported), OGMR_STATUS_OK);
        ogmrLexiconBuilderRelease(dst);
        ASSERT_EQ(imported->measures.size(), 3u);
        EXPECT_EQ(imported->measures[0].id, a);
        EXPECT_EQ(imported->measures[1].id, b);
        EXPECT_EQ(imported->measures[2].id, local);
        EXPECT_EQ(std::string_view(imported->measures[0].name), "source");
        EXPECT_EQ(std::string_view(imported->measures[1].name), "target");
        EXPECT_EQ(std::string_view(imported->measures[2].name), "local");
        ASSERT_EQ(imported->rawConversions.size(), 1u);
        const auto& edge = imported->rawConversions.front();
        EXPECT_EQ(edge.fromId, a);
        EXPECT_EQ(edge.toId, b);
        EXPECT_EQ(edge.rate, 2.0);
        EXPECT_EQ(edge.loss, 0.25);
        const auto* route = imported->getRoute(0, 1);
        ASSERT_NE(route, nullptr);
        EXPECT_EQ(route->rateProd, 2.0);
        EXPECT_EQ(route->retentionProd, 0.75);
        ASSERT_EQ(imported->concepts.size(), 1u);
        const auto& c = imported->concepts.front();
        EXPECT_EQ(c.id, receive);
        EXPECT_EQ(std::string_view(c.name), "receive");
        EXPECT_EQ(c.boundMeasure, b);
        ASSERT_EQ(c.paramRanges.size(), 1u);
        EXPECT_EQ(c.paramRanges[0].min, range.min);
        EXPECT_EQ(c.paramRanges[0].max, range.max);
        ogmrLexiconRelease(imported);
        ogmrContextRelease(ctx);
        pool.checkEmpty();
    }

    // 13B (T2-R10-H2). Count successful construction first, then fail
    // every member allocation, keeping the run's own allocation successful.
    size_t sites = 0;
    for (size_t pass = 0; pass == 0 || pass < sites; ++pass) {
        SCOPED_TRACE(pass);
        LastOwnerPool pool(recycle);
        auto vt = pool.vtable();
        OgmrContextDesc cd{&vt, 128u, 0.0};
        OgmrContext ctx = nullptr;
        OgmrLexiconBuilder lb = nullptr;
        OgmrMeasureId m = 0;
        OgmrLexicon lex = nullptr;
        OgmrPatternBuilder pb = nullptr;
        OgmrGraph graph = nullptr;
        ASSERT_EQ(ogmrContextCreate(&cd, &ctx), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderCreate(ctx, &lb), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderAddMeasure(lb, sv("base"), &m), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrLexiconBuilderBuild(lb, &lex), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderCreate(lex, &pb), OGMR_STATUS_OK);
        OgmrNodeDesc lif{m, 0, 1.0, 0.0, 0, nullptr};
        OgmrNodeId id = 0;
        ASSERT_EQ(ogmrPatternBuilderAddNode(pb, &lif, &id), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrPatternBuilderBuildGraph(pb, &graph), OGMR_STATUS_OK);
        ogmrPatternBuilderRelease(pb);
        ogmrLexiconRelease(lex);
        ogmrLexiconBuilderRelease(lb);
        ogmrContextRelease(ctx);

        OgmrAdapter adapter{};
        adapter.openChannel = [](void*, const OgmrChannelOpen*, OgmrOpenContext) { return 1.0; };
        adapter.stepChannel = [](void*, const OgmrChannelStep*, OgmrStepContext) { return 0.0; };
        adapter.closeChannel = [](void*, const OgmrChannelClose*) {};
        // Include the final heap-backed initial locus in the sweep.
        const char locus[64] = "initial locus";
        OgmrRunDesc desc{{locus, sizeof(locus)}, 0u, OGMR_STEP_MODE_FIXED};
        OgmrRun outRun = reinterpret_cast<OgmrRun>(&pool);
        pool.arm(graph, ogmrGraphRelease, pass ? pass : SIZE_MAX);
        pool.constructingRun = true;
        OgmrStatus status{};
        ASSERT_NO_FATAL_FAILURE(status = ogmrRunCreate(graph, &adapter, &desc, &outRun));
        pool.constructingRun = false;
        ASSERT_EQ(graph, nullptr);
        if (!pass) {
            ASSERT_EQ(status, OGMR_STATUS_OK);
            ASSERT_EQ(static_cast<void*>(outRun), pool.first);
            sites = pool.calls;
            ASSERT_GT(sites, 1u);
            ASSERT_EQ(pool.releases, 0u);
            ASSERT_NO_FATAL_FAILURE(ogmrRunRelease(outRun));
        } else {
            ASSERT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
            ASSERT_EQ(outRun, nullptr);
            ASSERT_EQ(pool.calls, pass + 1);
        }
        ASSERT_NO_FATAL_FAILURE(pool.checkReleased());
        pool.checkEmpty();
    }
}

TEST(CApiTcb, Round13_AllRound10LifecycleCounterexamples) {
    ASSERT_NO_FATAL_FAILURE(checkLastOwnerOrder(false));
    ASSERT_NO_FATAL_FAILURE(checkLastOwnerOrder(true));

    // 13C (T2-R10-L1). The odd divisor cancels in 3x/3. Losing the
    // bit below the midpoint would round the public value down to one.
    using namespace ogmr::detail;
    TrackingAllocator memory;
    {
        auto vt = memory.vtable();
        AllocState alloc(&vt);
        ExactScalar x(alloc, 1.0);
        x.add(0x1p-53);
        x.add(ExactScalar::fromPow2(-1100, alloc));
        auto triple = x;
        triple.add(x);
        triple.add(x);
        const auto third = ExactPosRat::div(ExactPosRat::one(alloc), ExactPosRat::fromPositiveDouble(alloc, 3.0));
        const auto ratio = ExactPosRat::mul(triple.toExactPosRat(alloc), third);
        ASSERT_EQ(ratio.den.bitLength(), 2u);
        const auto projected = ExactScalar::fromPipePrefix(ratio);
        EXPECT_EQ(projected.cmp(x), 0);
        EXPECT_EQ(projected.toDouble(), 0x1.0000000000001p+0);

        ExactScalar::PipePrefixScratch scratch(alloc);
        scratch.reserve(triple.wordCount(), third.num.bitLength(), third.den.bitLength());
        ExactScalar dst(alloc), repeating(alloc);
        dst.reserveWords(triple.wordCount());
        repeating.reserveWords(ExactScalar::kFracWords + 1);
        const ExactScalar one(alloc, 1.0);
        const auto before = memory.totalAllocOps;
        memory.failAtCall = before;
        ExactScalar::mulRatPipePrefixNoAlloc(triple, third, dst, scratch);
        ExactScalar::mulRatPipePrefixNoAlloc(one, third, repeating, scratch);
        memory.failAtCall = SIZE_MAX;
        EXPECT_EQ(memory.totalAllocOps, before);
        EXPECT_EQ(dst.cmp(x), 0);
        EXPECT_EQ(dst.toDouble(), 0x1.0000000000001p+0);

        // The binary expansion of 1/3 is 0.010101... .
        ExactScalar floor(alloc);
        for (int bit = 2; bit <= ExactScalar::kFracBits + 2; bit += 2)
            floor.add(ExactScalar::fromPow2(-bit, alloc));
        EXPECT_EQ(ExactScalar::fromPipePrefix(third).cmp(floor), 0);
        EXPECT_EQ(repeating.cmp(floor), 0);
    }
    EXPECT_TRUE(memory.clean());
}

namespace {

struct PipePrefixChecks {
    using BigUint = ogmr::detail::BigUint;
    using ExactPosRat = ogmr::detail::ExactPosRat;
    using ExactScalar = ogmr::detail::ExactScalar;

    TrackingAllocator memory;
    OgmrAllocator vt = memory.vtable();
    ogmr::detail::AllocState alloc{&vt};

    ~PipePrefixChecks() { EXPECT_TRUE(memory.clean()); }

    ExactPosRat fraction(uint64_t n, uint64_t d, int64_t exp2 = 0) const {
        return ExactPosRat(BigUint::fromU64(alloc, n), BigUint::fromU64(alloc, d), exp2);
    }

    void sameBits(const ExactScalar& a, const ExactScalar& b) {
        EXPECT_EQ(a.cmp(b), 0);
        // The two algorithms can retain different low zero padding.
        // Compare every significand limb at its exact exponent.
        const auto x = a.toExactPosRat(alloc), y = b.toExactPosRat(alloc);
        EXPECT_EQ(x.exp2, y.exp2);
        ASSERT_EQ(x.num.limbCount(), y.num.limbCount());
        for (size_t i = 0; i < x.num.limbCount(); ++i)
            EXPECT_EQ(x.num.limbAt(i), y.num.limbAt(i)) << i;
    }

    ExactScalar prepared(const ExactScalar& src, const ExactPosRat& frac) {
        const auto product = ExactPosRat::mul(src.toExactPosRat(alloc), frac);
        const auto oracle = ExactScalar::fromPipePrefix(product);
        ExactScalar dst(alloc);
        dst.reserveWords(oracle.wordCount());
        ExactScalar::PipePrefixScratch scratch(alloc);
        scratch.reserve(src.wordCount(), frac.num.bitLength(), frac.den.bitLength());
        const auto before = memory.totalAllocOps;
        const auto frees = memory.deallocCount;
        ExactScalar::mulRatPipePrefixNoAlloc(src, frac, dst, scratch);
        EXPECT_EQ(memory.totalAllocOps, before);
        EXPECT_EQ(memory.deallocCount, frees);
        sameBits(dst, oracle);
        return dst;
    }
};

} // namespace

TEST(CApiTcb, Round14_AllRound11CoreCounterexamples) {
    // 14A (T2-R11-L1). Equivalent rational inputs must choose the same
    // significant bits in both the allocating and prepared paths.
    using namespace ogmr::detail;
    PipePrefixChecks check;
    const auto& alloc = check.alloc;

    // Independent floor of the repeating expansion 0.010101...
    ExactScalar floor(alloc);
    for (int bit = 2; bit <= ExactScalar::kFracBits + 2; bit += 2)
        floor.add(ExactScalar::fromPow2(-bit, alloc));
    const auto third = check.fraction(1, 3);
    const auto bump = ExactScalar::fromPow2(-1100, alloc);
    const auto higher = ExactPosRat::add(third, bump.toExactPosRat(alloc));
    const auto upper = ExactScalar::fromPipePrefix(higher);
    const ExactScalar one(alloc, 1.0);
    const auto upperProduct = check.prepared(one, higher);
    auto largerSource = one;
    for (int i = 0; i < 3; ++i) largerSource.add(bump);
    check.sameBits(check.prepared(largerSource, third), upperProduct);
    const auto base = ExactScalar::fromPipePrefix(third);
    const auto baseProduct = check.prepared(one, third);
    check.sameBits(upper, floor);
    for (unsigned n : {1u, 3u, 5u, 7u}) {
        SCOPED_TRACE(n);
        const auto ratio = check.fraction(n, 3 * n);
        ASSERT_EQ(ratio.den, BigUint::fromU64(alloc, 3 * n));
        const auto prefix = ExactScalar::fromPipePrefix(ratio);
        const auto product = check.prepared(ExactScalar(alloc, n), check.fraction(1, 3 * n));
        // With identical base and length, matching every significand
        // limb also fixes all the zero padding of the stored scalar.
        check.sameBits(prefix, floor);
        check.sameBits(product, floor);
        EXPECT_EQ(prefix.baseWord(), base.baseWord());
        EXPECT_EQ(prefix.wordCount(), base.wordCount());
        EXPECT_EQ(product.baseWord(), baseProduct.baseWord());
        EXPECT_EQ(product.wordCount(), baseProduct.wordCount());
        EXPECT_GE(upper.cmp(prefix), 0);
        EXPECT_LE(prefix.cmp(upper), 0);
        EXPECT_GE(upperProduct.cmp(product), 0);
        EXPECT_LE(product.cmp(upperProduct), 0);
    }

    // T4-R12-L1. Both periods start at exponent -2. The last bit
    // of 0.011... is zero at -1090, so also test a period ending in
    // one there to expose a one-bit rollback in either algorithm.
    const auto checkPeriod = [&](unsigned n, unsigned d, unsigned factor, std::string_view period) {
        ExactScalar expected(alloc);
        for (int bit = 1; bit <= ExactScalar::kFracBits + 2; ++bit) {
            if (period[(bit - 1) % period.size()] == '1')
                expected.add(ExactScalar::fromPow2(-bit, alloc));
        }
        for (unsigned scale : {1u, factor}) {
            SCOPED_TRACE(n * scale);
            const auto ratio = check.fraction(n * scale, d * scale);
            ASSERT_EQ(ratio.den, BigUint::fromU64(alloc, d * scale));
            check.sameBits(ExactScalar::fromPipePrefix(ratio), expected);
            check.sameBits(check.prepared(one, ratio), expected);
            check.sameBits(check.prepared(ExactScalar(alloc, n * scale), check.fraction(1, d * scale)), expected);
        }
    };
    checkPeriod(3, 7, 5, "011");
    checkPeriod(5, 11, 3, "0111010001");

    // A full denominator limb can require an extra carry word in
    // the shifted dividend. Start each operation with fresh scratch.
    for (unsigned bits : {31u, 32u, 33u, 63u, 64u, 65u}) {
        SCOPED_TRACE(bits);
        auto den = BigUint::pow2(alloc, bits);
        den.subInPlace(BigUint::fromU64(alloc, 1));
        const ExactPosRat ratio(BigUint::fromU64(alloc, 1), std::move(den), 0);
        ASSERT_EQ(ratio.den.bitLength(), bits);
        check.prepared(one, ratio);
        check.prepared(ExactScalar::fromPow2(-1088, alloc), ratio);
        ExactScalar wide = one;
        wide.add(bump);
        check.prepared(wide, ratio);
    }
}

TEST(CApiTcb, Round15_AllRound12CoreCounterexamples) {
    using namespace ogmr::detail;
    PipePrefixChecks check;
    const auto& alloc = check.alloc;
    const ExactScalar one(alloc, 1.0);

    // 15A (T2-R12-L1). A is on the grid and B lies a third of a unit
    // above it. Projecting either value must give the same lower endpoint.
    auto expected = one;
    expected.add(ExactScalar::fromPow2(-1088, alloc));
    const auto a = expected.toExactPosRat(alloc);
    const auto b = ExactPosRat::add(ExactPosRat::one(alloc), check.fraction(4, 3, -1088));
    ASSERT_LT(ExactPosRat::cmp(a, b), 0);
    const auto pa = ExactScalar::fromPipePrefix(a);
    const auto pb = ExactScalar::fromPipePrefix(b);
    check.sameBits(pa, expected);
    check.sameBits(pb, expected);
    EXPECT_LE(pa.cmp(pb), 0);

    auto q = expected;
    q.add(expected);
    const auto denominator = q.toExactPosRat(alloc);
    const auto qa = check.prepared(q, ExactPosRat::div(a, denominator));
    const auto qb = check.prepared(q, ExactPosRat::div(b, denominator));
    check.sameBits(qa, expected);
    check.sameBits(qb, expected);
    EXPECT_LE(qa.cmp(qb), 0);

    // 15B (T2-R12-L2). Cancel the source's low zero padding before
    // combining exponents, even at the signed 64-bit lower bound.
    for (int64_t exp2 : {INT64_MIN, INT64_MIN + 1, INT64_MIN + 1024}) {
        SCOPED_TRACE(exp2);
        const auto result = check.prepared(one, check.fraction(1, 1, exp2));
        const auto normalized = result.toExactPosRat(alloc);
        EXPECT_EQ(normalized.exp2, exp2);
        EXPECT_EQ(normalized.num, BigUint::fromU64(alloc, 1));
    }
    constexpr int64_t exp2 = INT64_MIN + 2000;
    const auto third = check.prepared(one, check.fraction(1, 3, exp2));
    ExactScalar floor(alloc);
    for (int bit = 2; bit <= ExactScalar::kFracBits + 2; bit += 2)
        floor.add(ExactScalar::fromPow2(exp2 - bit, alloc));
    check.sameBits(third, floor);
}

TEST(CApiTcb, Round16_AllRound13CoreCounterexamples) {
    using namespace ogmr::detail;
    PipePrefixChecks check;
    const auto& alloc = check.alloc;
    const auto power = [&](int exponent) { return ExactScalar::fromPow2(exponent, alloc); };

    // 16A. Prepare a nonzero destination for each entry point. Keep the
    // oracle, allocation of extended limbs and GTest outside the counters.
    const auto product = [&](const ExactScalar& amount, const ExactScalar& weight,
                             const ExactScalar& expected) {
        for (bool direct : {true, false}) {
            SCOPED_TRACE(direct);
            ExactScalar result(alloc, 7.0);
            result.reserveWords(amount.wordCount() + weight.wordCount() + 1);
            const auto calls = check.memory.totalAllocOps;
            const auto frees = check.memory.deallocCount;
            {
                ForbidGlobalNewGuard noGlobalNew;
                if (direct) ExactScalar::exactMulNoAlloc(amount, weight, result);
                else exactMul(amount, weight, result);
                EXPECT_EQ(noGlobalNew.violations(), 0u);
            }
            EXPECT_EQ(check.memory.totalAllocOps, calls);
            EXPECT_EQ(check.memory.deallocCount, frees);
            ASSERT_EQ(result.isFinite(), expected.isFinite());
            if (expected.isFinite()) {
                check.sameBits(result, expected);
                if (amount.isFinite() && weight.isFinite()) {
                    const auto rational = ExactPosRat::mul(amount.toExactPosRat(alloc), weight.toExactPosRat(alloc));
                    EXPECT_EQ(ExactPosRat::cmp(result.toExactPosRat(alloc), rational), 0);
                }
            } else if (std::isnan(expected.toDouble())) {
                EXPECT_TRUE(std::isnan(result.toDouble()));
            } else {
                EXPECT_EQ(result.toDouble(), expected.toDouble());
            }
        }
    };

    ExactScalar merged(alloc, 0.5 - 0x1p-34);
    merged.add(0x1p-34 - 0x1p-67);
    auto halfMinus = power(-1);
    halfMinus.sub(power(-67));
    check.sameBits(merged, halfMinus);
    ASSERT_FALSE(merged.fits53Bits());
    auto below = power(-1022);
    below.sub(power(-1088));
    product(power(-1021), merged, below);

    // T4-R14-M1. The second row overlaps the high words of the first.
    auto amount = power(0);
    amount.add(power(-32));
    {
        auto expected = power(-1);
        expected.add(power(-33));
        expected.sub(power(-67));
        expected.sub(power(-99));
        ASSERT_GT(expected.cmp(0.5), 0);
        // Overwriting those words leaves only the low 32 bits of
        // merged * 2^-32 in addition to the unshifted weight.
        auto withoutDigit = merged;
        withoutDigit.add(power(-96));
        withoutDigit.sub(power(-99));
        ASSERT_LT(withoutDigit.cmp(0.5), 0);
        product(amount, merged, expected);
    }

    auto wide = power(-1);
    wide.add(power(-500));
    wide.add(power(-1074));
    ASSERT_EQ(wide.wordCount(), 34u);
    ASSERT_FALSE(wide.fits53Bits());
    amount.add(power(-64));
    ASSERT_EQ(amount.toExactPosRat(alloc).num.limbCount(), 3u);
    ExactScalar wideProduct(alloc);
    for (int shift : {0, -32, -64})
        for (int bit : {-1, -500, -1074})
            wideProduct.add(power(bit + shift));
    product(amount, wide, wideProduct);

    for (int exponent : {-7000, 3000}) {
        SCOPED_TRACE(exponent);
        auto expected = power(exponent - 1);
        expected.add(power(exponent - 500));
        expected.add(power(exponent - 1074));
        product(power(exponent), wide, expected);
    }

    const ExactScalar zero(alloc), one(alloc, 1.0), quarter(alloc, 0.25);
    const ExactScalar inf(alloc, std::numeric_limits<double>::infinity());
    const ExactScalar nan(alloc, std::numeric_limits<double>::quiet_NaN());
    product(power(-1021), quarter, power(-1023));
    product(wide, one, wide);
    product(zero, merged, zero);
    product(merged, zero, zero);
    product(inf, zero, zero);
    product(zero, inf, zero);
    product(inf, merged, inf);
    product(one, inf, inf);
    product(nan, wide, nan);

    // ExactScalar::cmp(double) parity with ExactScalar::cmp(ExactScalar(double)) across extreme scales
    {
        const double probes[] = {
            0.0, -0.0, std::numeric_limits<double>::denorm_min(), -std::numeric_limits<double>::denorm_min(),
            0x1p-1022, -0x1p-1022, 0.5, -0.5, 1.0, -1.0, 1.0 + 0x1p-52,
            std::numeric_limits<double>::max(), -std::numeric_limits<double>::max(),
            std::numeric_limits<double>::infinity(), -std::numeric_limits<double>::infinity(),
            std::numeric_limits<double>::quiet_NaN()
        };
        CoreVec<ExactScalar> samples(alloc);
        samples.push_back(zero);
        samples.push_back(one);
        samples.push_back(ExactScalar(alloc, -1.0));
        samples.push_back(ExactScalar::smallestPositive());
        samples.push_back(ExactScalar(alloc, std::numeric_limits<double>::denorm_min()));
        {
            auto subPlus = ExactScalar(alloc, std::numeric_limits<double>::denorm_min());
            subPlus.add(ExactScalar::smallestPositive());
            samples.push_back(std::move(subPlus));
        }
        {
            auto onePlus = one;
            onePlus.add(ExactScalar::smallestPositive());
            samples.push_back(onePlus);
            auto negOneMinus = zero;
            negOneMinus.sub(onePlus);
            samples.push_back(std::move(negOneMinus));
        }
        samples.push_back(power(3000));
        samples.push_back(power(-7000));
        // Extreme negative baseWord_ values below INT64_MIN / 32 (where baseWord_ * 32 would overflow int64_t)
        {
            const auto minPow2 = ExactScalar::fromPow2(INT64_MIN, alloc);
            ExactScalar belowMin(alloc);
            ExactScalar::exactMulDoubleNoAlloc(minPow2, 0.5, belowMin);
            EXPECT_EQ(belowMin.baseWord(), INT64_MIN / 32 - 1);
            EXPECT_EQ(belowMin.toDouble(), 0.0);
            EXPECT_EQ(belowMin.toDoubleFloor(), 0.0);
            // 2^(INT64_MIN - 1) = 0.5 * 2^INT64_MIN is representable as normalized ScaledPos
            const ScaledPos belowScaled = belowMin.absToScaledPos();
            EXPECT_FALSE(belowScaled.isInf);
            EXPECT_EQ(belowScaled.mant, 0.5);
            EXPECT_EQ(belowScaled.exp2, INT64_MIN);
            EXPECT_EQ(belowMin.lowestBit(), INT64_MIN);
            EXPECT_THROW((void)belowMin.toExactPosRat(alloc), std::bad_alloc);
            samples.push_back(belowMin);

            // Rounding carry from (2 - 2^-53) * 2^(INT64_MIN - 2) promotes exp2 to INT64_MIN on RNE,
            // while floor stays below INT64_MIN and underflows ScaledPos to zero.
            ExactScalar belowMinQuarter(alloc);
            ExactScalar::exactMulDoubleNoAlloc(belowMin, 0.5, belowMinQuarter);
            EXPECT_EQ(belowMinQuarter.baseWord(), INT64_MIN / 32 - 1);
            EXPECT_EQ(belowMinQuarter.wordAtAbsolute(belowMinQuarter.baseWord()), 0x40000000u);
            EXPECT_LT(belowMinQuarter.cmp(belowMin), 0);
            EXPECT_TRUE(belowMinQuarter.absToScaledPos().isZero());

            ExactScalar roundUpToMin = belowMin;
            ExactScalar epsMin(alloc);
            ExactScalar::exactMulDoubleNoAlloc(belowMin, 0x1p-54, epsMin);
            roundUpToMin.sub(epsMin);
            const ScaledPos rneUp = roundUpToMin.absToScaledPos(false);
            EXPECT_FALSE(rneUp.isInf);
            EXPECT_EQ(rneUp.mant, 0.5);
            EXPECT_EQ(rneUp.exp2, INT64_MIN);
            EXPECT_TRUE(roundUpToMin.absToScaledPos(true).isZero());

            // mulDivFloorNoAlloc & mulRatPipePrefixNoAlloc on belowMin * 2^1 -> exact 2^INT64_MIN
            {
                ExactScalar::PipePrefixScratch scratch(alloc);
                scratch.reserveRatioFloor(4u, belowMin.wordCount(), 1u, 1u);
                const auto u1 = BigUint::fromU64(alloc, 1ull);
                ExactScalar res(alloc);
                EXPECT_TRUE(ExactScalar::mulDivFloorNoAlloc(belowMin, u1, u1, 1, INT64_MIN / 32, res, scratch));
                check.sameBits(res, minPow2);

                ExactScalar::PipePrefixScratch pipeScratch(alloc);
                pipeScratch.reserve(4u, 1u, 1u);
                ExactScalar pipeRes(alloc);
                ExactScalar::mulRatPipePrefixNoAlloc(belowMin, ExactPosRat(u1, u1, 1), pipeRes, pipeScratch);
                check.sameBits(pipeRes, minPow2);
            }

            const auto wrapZeroWord = ExactScalar::fromUnitWord(-(int64_t{1} << 59), alloc);
            EXPECT_EQ(wrapZeroWord.toDouble(), 0.0);
            EXPECT_EQ(wrapZeroWord.toDoubleFloor(), 0.0);
            EXPECT_TRUE(wrapZeroWord.absToScaledPos().isZero());
            ExactScalar wrapMul(alloc);
            ExactScalar::exactMulDoubleNoAlloc(wrapZeroWord, 0.5, wrapMul);
            EXPECT_EQ(wrapMul.baseWord(), -(int64_t{1} << 59) - 1);
            EXPECT_EQ(wrapMul.wordAtAbsolute(wrapMul.baseWord()), 0x80000000u);
            samples.push_back(wrapZeroWord);

            // Minimum-word multiplication boundaries (INT64_MIN and INT64_MIN + 1 with carry skip)
            const auto minWord = ExactScalar::fromUnitWord(INT64_MIN, alloc);
            ExactScalar twoMinWord(alloc), backMinWord(alloc);
            ExactScalar::exactMulDoubleNoAlloc(minWord, 2.0, twoMinWord);
            ExactScalar::exactMulDoubleNoAlloc(twoMinWord, 0.5, backMinWord);
            EXPECT_EQ(backMinWord.cmp(minWord), 0);
            EXPECT_EQ(backMinWord.baseWord(), INT64_MIN);
            EXPECT_EQ(backMinWord.wordCount(), 1u);
            EXPECT_EQ(backMinWord.wordAtAbsolute(INT64_MIN), 1u);

            ExactScalar minPlus1Shift(alloc);
            ExactScalar::exactMulDoubleNoAlloc(ExactScalar::fromUnitWord(INT64_MIN + 1, alloc), 0x1p22, minPlus1Shift);
            ExactScalar w54(alloc, 0.5);
            w54.add(power(-54));
            ExactScalar prodMin(alloc);
            ExactScalar::exactMulNoAlloc(minPlus1Shift, w54, prodMin);
            EXPECT_EQ(prodMin.baseWord(), INT64_MIN);
            EXPECT_EQ(prodMin.wordCount(), 2u);
            EXPECT_EQ(prodMin.wordAtAbsolute(INT64_MIN), 1u);
            EXPECT_EQ(prodMin.wordAtAbsolute(INT64_MIN + 1), 1u << 21);

            // Huge coordinate span in add() must throw std::bad_alloc cleanly without signed overflow
            {
                ExactScalar hugeGap = minWord;
                EXPECT_THROW(hugeGap.add(1.0), std::bad_alloc);
            }

            // Subnormal rational (7/3) * 2^(INT64_MIN + 105) has working grid INT64_MIN (representable)
            {
                const auto subRat = check.fraction(7, 3, INT64_MIN + 105);
                const auto rneSub = ExactScalar::fromExactPosRatRne(subRat);
                EXPECT_TRUE(rneSub.isPositive());
                EXPECT_EQ(rneSub.baseWord(), INT64_MIN / 32);
                EXPECT_EQ(rneSub.wordAtAbsolute(INT64_MIN / 32) & 1u, 1u);
            }

            ExactScalar negMinWord(alloc);
            exactMulDouble(minWord, -1.0, negMinWord);
            EXPECT_EQ(negMinWord.toDouble(), 0.0);
            EXPECT_TRUE(std::signbit(negMinWord.toDouble()));
            EXPECT_EQ(negMinWord.toDoubleFloor(), 0.0);
            samples.push_back(minWord);
            samples.push_back(negMinWord);
        }
        samples.push_back(inf);
        samples.push_back(ExactScalar(alloc, -std::numeric_limits<double>::infinity()));
        samples.push_back(nan);
        for (const auto& s : samples) {
            for (double d : probes) {
                EXPECT_EQ(s.cmp(d), s.cmp(ExactScalar(alloc, d))) << "d=" << d;
            }
        }
    }

    // BigUint::cmpShifted word-level shift boundaries (0, 1, 31, 32, 33, 63, 64, 65, UINT64_MAX)
    {
        const auto u1 = BigUint::fromU64(alloc, 1ull);
        const auto uPat = BigUint::fromU64(alloc, 0x8000000100000003ull);
        for (uint64_t sh : {0ull, 1ull, 31ull, 32ull, 33ull, 63ull, 64ull, 65ull}) {
            BigUint shifted = uPat;
            shifted.shlInPlace(sh);
            EXPECT_EQ(BigUint::cmpShifted(uPat, sh, shifted, 0ull), 0) << "sh=" << sh;
            EXPECT_EQ(BigUint::cmpShifted(shifted, 0ull, uPat, sh), 0) << "sh=" << sh;
            BigUint plus1 = shifted;
            plus1.addU64(1ull);
            EXPECT_EQ(BigUint::cmpShifted(uPat, sh, plus1, 0ull), -1) << "sh=" << sh;
            EXPECT_EQ(BigUint::cmpShifted(plus1, 0ull, uPat, sh), 1) << "sh=" << sh;
        }
        EXPECT_EQ(BigUint::cmpShifted(u1, UINT64_MAX, u1, 0ull), 1);
        EXPECT_EQ(BigUint::cmpShifted(u1, 0ull, u1, UINT64_MAX), -1);
        EXPECT_EQ(BigUint::cmpShifted(u1, UINT64_MAX, u1, UINT64_MAX), 0);
    }

    // ExactScalar non-extensible overflow-to-infinity must clear all written inline limbs (inlineLen_ invariant)
    {
        ExactScalar a = ExactScalar::fromScaledPos({false, 0.75, 2272});
        ExactScalar rhs = ExactScalar::fromScaledPos({false, 0.5, -1089});
        rhs.addNoAlloc(a);
        a.addNoAlloc(rhs);
        EXPECT_FALSE(a.isFinite());
        EXPECT_EQ(a.toDouble(), std::numeric_limits<double>::infinity());
        a.set(1.0);
        EXPECT_EQ(a.cmp(1.0), 0);
        EXPECT_EQ(a.wordAtAbsolute(a.baseWord() + static_cast<int64_t>(ExactScalar::kInlineWords) - 1), 0u);
        ExactScalar hiProbe(alloc, 1.0);
        hiProbe.add(power(2303));
        ExactScalar reused(alloc);
        reused.assignNoAlloc(a);
        reused.add(power(2303));
        check.sameBits(reused, hiProbe);
    }
}
