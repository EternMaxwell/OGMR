#include "conformance_harness.hpp"
#include "ogmr/ogmr.h"

#include <gtest/gtest.h>

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <string>
#include <thread>
#include <vector>

namespace {

using namespace ogmr::test;

struct World {
    OgmrExecution exec = nullptr;
    bool keepOpen = false;
    bool probeReentry = false;
    bool consume = true;
    bool match = false;
    double supply = 8.0;
    double consumed = 0.0;
    double dissipated = 0.0;
    std::string inOpen, inStep, inClose, outOpen, outStep, outClose, none, merges;
    std::string classified, openedAt, closeLoci;
    std::string entryLoci;
    char redirect = 0;
    std::vector<OgmrFlowKind> flow, payouts;
    std::vector<OgmrCloseReason> reasons;
    std::vector<OgmrDiagnostic> diagnostics;

    static uint32_t OGMR_CALL classify(void* ud, OgmrBytesView locus) {
        auto& w = *static_cast<World*>(ud);
        if (w.probeReentry) {
            EXPECT_EQ(ogmrExecutionStep(w.exec, 1.0, ud), OGMR_STATUS_REENTRANT_CALL);
            EXPECT_EQ(ogmrExecutionCancel(w.exec, ud), OGMR_STATUS_REENTRANT_CALL);
            ogmrExecutionRelease(w.exec);
            EXPECT_EQ(ogmrExecutionGetState(w.exec), OGMR_EXECUTION_STATE_ACTIVE);
        }
        if (!locus.size) {
            EXPECT_EQ(locus.data, nullptr);
            w.classified += '-';
            return 0;
        }
        EXPECT_EQ(reinterpret_cast<uintptr_t>(locus.data) % 16u, 0u);
        const auto tag = *static_cast<const unsigned char*>(locus.data);
        w.classified += static_cast<char>(tag);
        return tag == '0' ? 0u : tag;
    }

    static void OGMR_CALL diagnostic(void* ud, const OgmrDiagnostic* diag) {
        static_cast<World*>(ud)->diagnostics.push_back(*diag);
    }
};

template<char Id>
struct Callbacks {
    static void OGMR_CALL openIn(void* ud, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
        auto& w = *static_cast<World*>(ud);
        w.inOpen += Id;
        if (!w.entryLoci.empty()) {
            ASSERT_LT(info->entryIndex, w.entryLoci.size());
            EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(ctx, {&w.entryLoci[info->entryIndex], 1u}), OGMR_STATUS_OK);
        }
    }

    static void OGMR_CALL stepIn(void* ud, const OgmrInChannelStepInfo*, OgmrInChannelContext ctx) {
        auto& w = *static_cast<World*>(ud);
        w.inStep += Id;
        EXPECT_EQ(ogmrInChannelContextSupply(ctx, w.supply), OGMR_STATUS_OK);
        if (!w.keepOpen) {
            EXPECT_EQ(ogmrInChannelContextClose(ctx), OGMR_STATUS_OK);
        }
    }

    static void OGMR_CALL closeIn(void* ud, const OgmrInChannelCloseInfo* info) {
        auto& w = *static_cast<World*>(ud);
        w.inClose += Id;
        w.reasons.push_back(info->reason);
    }

    static void OGMR_CALL openOut(void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext) {
        auto& w = *static_cast<World*>(ud);
        w.outOpen += Id;
        w.openedAt += strFromView(info->inLocus);
        w.flow.push_back(info->flowKind);
    }

    static void pay(void* ud, OgmrConceptId c, double amount, OgmrOutChannelContext ctx, OgmrFlowKind kind) {
        auto& w = *static_cast<World*>(ud);
        if (c == 0) {
            EXPECT_EQ(ctx, nullptr);
            w.none += Id;
            w.payouts.push_back(kind);
            w.dissipated += amount;
            return;
        }
        ASSERT_NE(ctx, nullptr);
        w.outStep += Id;
        if (w.redirect) {
            EXPECT_EQ(ogmrOutChannelContextSetOutLocus(ctx, {&w.redirect, 1u}), OGMR_STATUS_OK);
        }
        if (w.match) {
            EXPECT_EQ(ogmrOutChannelContextAddMatch(ctx, {}, 1.0), OGMR_STATUS_OK);
        } else if (w.consume) {
            EXPECT_EQ(ogmrOutChannelContextConsume(ctx, amount), OGMR_STATUS_OK);
            w.consumed += amount;
        }
    }

    static void OGMR_CALL pulse(void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext ctx) {
        pay(ud, info->conceptId, info->budget, ctx, OGMR_FLOW_KIND_PULSE);
    }

    static void OGMR_CALL stream(void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext ctx) {
        pay(ud, info->conceptId, info->budget, ctx, OGMR_FLOW_KIND_CONTINUOUS);
    }

    static void OGMR_CALL closeOut(void* ud, const OgmrOutChannelCloseInfo* info) {
        auto& w = *static_cast<World*>(ud);
        w.outClose += Id;
        w.closeLoci += strFromView(info->outLocus);
        w.reasons.push_back(info->reason);
    }

    static OgmrBool OGMR_CALL merge(void* ud, uint32_t count, const OgmrLocusMergeEntry*, OgmrLocusSink sink) {
        auto& w = *static_cast<World*>(ud);
        w.merges += Id;
        EXPECT_GE(count, 2u);
        const char locus = Id;
        EXPECT_EQ(ogmrLocusSinkWrite(sink, {&locus, 1u}), OGMR_STATUS_OK);
        return OGMR_TRUE;
    }

    static constexpr OgmrInHandler in{openIn, stepIn, closeIn};
    static constexpr OgmrOutHandler out{openOut, pulse, stream, closeOut};
    static constexpr OgmrOutHandler none{nullptr, pulse, stream, nullptr};
};

using Global = Callbacks<'G'>;
using Exact = Callbacks<'E'>;
using Tagged = Callbacks<'T'>;
using Measure = Callbacks<'M'>;
using Default = Callbacks<'D'>;

struct Rig : ConformanceGraph {
    OgmrAdapterBuilder b = nullptr;
    static constexpr uint64_t source = 0x1122334455667788ull;

    explicit Rig(size_t measures = 1u, double epsilon = 0.0) : ConformanceGraph(measures, 128u, epsilon) {
        EXPECT_EQ(ogmrAdapterBuilderCreate(ctx, &b), OGMR_STATUS_OK);
    }
    ~Rig() { ogmrAdapterBuilderRelease(b); }

    void globals() {
        ASSERT_EQ(ogmrAdapterBuilderSetInChannelOpen(b, Global::openIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(b, Global::stepIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetInChannelClose(b, Global::closeIn), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(b, Global::openOut), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(b, Global::pulse), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(b, Global::stream), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(b, Global::closeOut), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetDiagnostic(b, World::diagnostic), OGMR_STATUS_OK);
    }

    void build() {
        ogmrAdapterRelease(adapter);
        ASSERT_EQ(ogmrAdapterBuilderBuild(b, &adapter), OGMR_STATUS_OK);
        if (!graph) {
            ASSERT_EQ(ogmrGraphBuilderBuild(gb, &graph), OGMR_STATUS_OK);
        }
    }

    void run(World& w, const std::string& initial = "A", OgmrStepMode mode = OGMR_STEP_MODE_FIXED) {
        ogmrExecutionRelease(exec);
        const OgmrExecutionDesc desc{bvStr(initial), source, mode};
        ASSERT_EQ(ogmrExecutionCreate(graph, adapter, &desc, &exec), OGMR_STATUS_OK);
        w.exec = exec;
        ASSERT_EQ(ogmrExecutionStep(exec, 1.0, &w), OGMR_STATUS_OK);
        EXPECT_TRUE(exec->isLedgerBalanced(0.0));
    }
};

TEST(AdapterSpecialization, RejectsInvalidKeysBundlesFlagsAndNullHandles) {
    Rig r;
    const auto b = r.b;
    const auto m = r.m[0];
    constexpr auto bad = OGMR_STATUS_INVALID_ARGUMENT;
    EXPECT_EQ(ogmrAdapterBuilderSetStrictFlags(nullptr, 0), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetUnhandledLocusPolicy(nullptr, OGMR_UNHANDLED_LOCUS_POLICY_REST), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetClassifyLocus(nullptr, nullptr), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetInHandler(nullptr, 0, m, nullptr), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetOutHandler(nullptr, 0, m, 0, nullptr), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(nullptr, 1, nullptr), bad);
    EXPECT_EQ(ogmrAdapterBuilderBuild(b, nullptr), bad);
    OgmrAdapter result = reinterpret_cast<OgmrAdapter>(1);
    EXPECT_EQ(ogmrAdapterBuilderBuild(nullptr, &result), bad);
    EXPECT_EQ(result, nullptr);
    EXPECT_EQ(ogmrAdapterBuilderSetStrictFlags(b, 32u), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetStrictFlags(b, UINT32_MAX), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetUnhandledLocusPolicy(b, static_cast<OgmrUnhandledLocusPolicy>(2)), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetInHandler(b, 1, 0, nullptr), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetInHandler(b, 0, 0, &Exact::in), bad);
    const OgmrInHandler missingStep{Exact::openIn, nullptr, Exact::closeIn};
    EXPECT_EQ(ogmrAdapterBuilderSetInHandler(b, 1, m, &missingStep), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(b, 0, nullptr), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(b, 0, Exact::merge), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetOutHandler(b, 1, 0, 0, nullptr), bad);
    EXPECT_EQ(ogmrAdapterBuilderSetOutHandler(b, 1, 0, 0, &Exact::none), bad);
    for (unsigned mask = 0; mask < 16; ++mask) {
        const OgmrOutHandler h{mask & 1 ? Exact::openOut : nullptr, mask & 2 ? Exact::pulse : nullptr,
                               mask & 4 ? Exact::stream : nullptr, mask & 8 ? Exact::closeOut : nullptr};
        EXPECT_EQ(ogmrAdapterBuilderSetOutHandler(b, 1, m, r.out, &h), mask == 15 ? OGMR_STATUS_OK : bad);
        EXPECT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, 0, 0, &h), mask == 6 ? OGMR_STATUS_OK : bad);
    }
    for (int i = 0; i < 2; ++i) {
        EXPECT_EQ(ogmrAdapterBuilderSetInHandler(b, 1, m, nullptr), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrAdapterBuilderSetOutHandler(b, 1, m, r.out, nullptr), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(b, 1, nullptr), OGMR_STATUS_OK);
    }
}

TEST(AdapterSpecialization, BuildCompletenessRemovalAndSnapshotIsolation) {
    Rig r;
    const auto m = r.m[0];
    r.node();
    const OgmrInHandler minimal{nullptr, Measure::stepIn, nullptr};
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 0, m, &minimal), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, m, 0, &Measure::none), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelClose(r.b, Global::closeIn), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrAdapterBuilderBuild(r.b, &r.adapter), OGMR_STATUS_VALIDATION_FAILED);
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelClose(r.b, nullptr), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelOpen(r.b, Global::openIn), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrAdapterBuilderBuild(r.b, &r.adapter), OGMR_STATUS_VALIDATION_FAILED);
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelOpen(r.b, nullptr), OGMR_STATUS_OK);
    for (unsigned mask = 0; mask < 16; ++mask) {
        ASSERT_EQ(ogmrAdapterBuilderSetOutChannelOpen(r.b, mask & 1 ? Global::openOut : nullptr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutChannelPulse(r.b, mask & 2 ? Global::pulse : nullptr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutChannelStream(r.b, mask & 4 ? Global::stream : nullptr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutChannelClose(r.b, mask & 8 ? Global::closeOut : nullptr), OGMR_STATUS_OK);
        ScopedAdapter result;
        EXPECT_EQ(ogmrAdapterBuilderBuild(r.b, &result.handle),
                  mask == 0 || mask == 15 ? OGMR_STATUS_OK : OGMR_STATUS_VALIDATION_FAILED);
    }
    r.build();
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 0, m, &Tagged::in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 0, m, nullptr), OGMR_STATUS_OK);
    ScopedAdapter result;
    EXPECT_EQ(ogmrAdapterBuilderBuild(r.b, &result.handle), OGMR_STATUS_VALIDATION_FAILED);
    ASSERT_EQ(ogmrAdapterBuilderClear(r.b), OGMR_STATUS_OK);
    World w;
    r.run(w);
    EXPECT_EQ(w.inOpen, "");
    EXPECT_EQ(w.inClose, "");
    EXPECT_EQ(w.inStep, "M");
    EXPECT_EQ(w.none, "M");
    EXPECT_EQ(w.dissipated, 8.0);
}

void checkError(const OgmrValidationError& e, OgmrValidationErrorCode code = OGMR_VALIDATION_ERROR_NONE,
                OgmrMeasureId m = 0, OgmrNodeId node = 0, OgmrConceptId c = 0, OgmrInstanceId inst = 0) {
    EXPECT_EQ(e.code, code);
    EXPECT_EQ(e.instanceId, inst);
    EXPECT_EQ(e.nodeId, node);
    EXPECT_EQ(e.measureId, m);
    EXPECT_EQ(e.conceptId, c);
    EXPECT_EQ(e.exitKind, OGMR_EXIT_KIND_NONE);
    EXPECT_EQ(e.toMeasureId, 0u);
    EXPECT_EQ(e.value, 0.0);
}

OgmrValidationError dirtyError() {
    return {OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND, 1, 2, OGMR_EXIT_KIND_REST, 3, 4, 5, 6.0};
}

TEST(AdapterSpecialization, ValidationIsPureAndPrecedesAllocation) {
    Rig r, foreign;
    r.globals();
    r.sink();
    r.build();
    foreign.globals();
    foreign.node();
    foreign.build();
    auto e = dirtyError();
    EXPECT_EQ(ogmrAdapterValidateGraph(nullptr, r.graph, &e), OGMR_STATUS_INVALID_ARGUMENT);
    checkError(e);
    e = dirtyError();
    EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, nullptr, &e), OGMR_STATUS_INVALID_ARGUMENT);
    checkError(e);
    e = dirtyError();
    EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, foreign.graph, &e), OGMR_STATUS_INVALID_ARGUMENT);
    checkError(e);
    e = dirtyError();
    EXPECT_EQ(ogmrAdapterValidateGraph(foreign.adapter, foreign.graph, &e), OGMR_STATUS_OK);
    checkError(e);
    e = dirtyError();
    EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, r.graph, &e), OGMR_STATUS_VALIDATION_FAILED);
    checkError(e, OGMR_VALIDATION_ERROR_EMPTY_GRAPH);

    const auto child = r.graph;
    ASSERT_EQ(ogmrGraphBuilderClear(r.gb), OGMR_STATUS_OK);
    const auto entry = r.node();
    OgmrInstanceId inst = 0;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(r.gb, child, &inst), OGMR_STATUS_OK);
    ogmrGraphRelease(child);
    r.graph = nullptr;
    r.edge(entry, 2);
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, World::classify), OGMR_STATUS_OK);
    for (auto flag : {OGMR_ADAPTER_STRICT_IN, OGMR_ADAPTER_STRICT_OUT_CONCEPT, OGMR_ADAPTER_STRICT_OUT_NONE}) {
        ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(r.b, flag), OGMR_STATUS_OK);
        r.build();
        const auto start = r.memory.ops;
        r.memory.failAt = start;
        e = dirtyError();
        EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, r.graph, &e), OGMR_STATUS_VALIDATION_FAILED);
        if (flag == OGMR_ADAPTER_STRICT_IN) {
            checkError(e, OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE, r.m[0]);
        } else if (flag == OGMR_ADAPTER_STRICT_OUT_CONCEPT) {
            checkError(e, OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT, r.m[0], 2, r.out, inst);
        } else {
            checkError(e, OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE, r.m[0], 2, 0, inst);
        }
        OgmrExecution execution = reinterpret_cast<OgmrExecution>(1);
        EXPECT_EQ(ogmrExecutionCreate(r.graph, r.adapter, nullptr, &execution), OGMR_STATUS_VALIDATION_FAILED);
        EXPECT_EQ(execution, nullptr);
        EXPECT_EQ(r.memory.ops, start);
        r.memory.failAt = std::numeric_limits<size_t>::max();
    }
}

TEST(AdapterSpecialization, AllMasksClassifiedCoverageAndLocusTotal) {
    Rig r;
    const auto entry = r.node();
    const auto sink = r.sink();
    r.edge(entry, sink);
    const auto m = r.m[0];
    r.globals();
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 'A', m, &Tagged::in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 'A', 0, r.out, &Tagged::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 'A', m, 0, &Tagged::none), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, 0, 0, &Default::none), OGMR_STATUS_OK);
    for (bool enabled : {false, true}) {
        ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, enabled ? World::classify : nullptr), OGMR_STATUS_OK);
        for (uint32_t flags = 0; flags <= OGMR_ADAPTER_STRICT_ALL; ++flags) {
            SCOPED_TRACE(flags);
            ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(r.b, flags), OGMR_STATUS_OK);
            r.build();
            const bool tagged = enabled && !(flags & OGMR_ADAPTER_STRICT_LOCUS_TOTAL);
            const bool missingIn = !tagged && (flags & OGMR_ADAPTER_STRICT_IN);
            const bool missingConcept = (flags & OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT) ||
                                        (!tagged && (flags & OGMR_ADAPTER_STRICT_OUT_CONCEPT));
            const bool missingNone = !tagged && (flags & OGMR_ADAPTER_STRICT_OUT_NONE);
            auto e = dirtyError();
            const bool valid = !missingIn && !missingConcept && !missingNone;
            EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, r.graph, &e),
                      valid ? OGMR_STATUS_OK : OGMR_STATUS_VALIDATION_FAILED);
            if (missingIn) {
                checkError(e, OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE, m);
            } else if (missingConcept) {
                checkError(e, OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT, m, sink, r.out);
            } else if (missingNone) {
                checkError(e, OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE, m, sink);
            } else {
                checkError(e);
            }
        }
    }
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 0, m, &Measure::in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, m, r.out, &Measure::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, m, 0, &Measure::none), OGMR_STATUS_OK);
    r.build();
    World w;
    w.consume = false;
    r.run(w);
    EXPECT_EQ(w.inStep, "T");
    EXPECT_EQ(w.outStep, "M");
    EXPECT_EQ(w.none, "T");
    EXPECT_TRUE(w.diagnostics.empty());
}

TEST(AdapterSpecialization, PrecedenceForInConceptAndNoneOnBothFlows) {
    for (const bool pulse : {false, true}) {
        Rig r;
        const auto entry = r.node();
        const auto sink = r.node(0, pulse ? 8.0 : 0.0, 0.0, r.out);
        r.edge(entry, sink);
        r.globals();
        const auto b = r.b;
        const auto m = r.m[0];
        ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(b, World::classify), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetInHandler(b, 'A', m, &Exact::in), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetInHandler(b, 0, m, &Measure::in), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 'A', m, r.out, &Exact::out), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 'A', 0, r.out, &Tagged::out), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, r.out, &Measure::out), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, 0, r.out, &Default::out), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 'A', m, 0, &Exact::none), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, 0, &Measure::none), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, 0, 0, &Default::none), OGMR_STATUS_OK);

        const auto check = [&](const char* in, const char* action, const char* none) {
            r.build();
            World w;
            w.consume = false;
            w.probeReentry = true;
            r.run(w);
            EXPECT_EQ(w.inOpen, in);
            EXPECT_EQ(w.inStep, in);
            EXPECT_EQ(w.inClose, in);
            EXPECT_EQ(w.outOpen, action);
            EXPECT_EQ(w.outStep, action);
            EXPECT_EQ(w.outClose, action);
            EXPECT_EQ(w.none, none);
            EXPECT_EQ(w.classified, "AAA");
            EXPECT_TRUE(w.diagnostics.empty());
            EXPECT_EQ(w.dissipated, 8.0);
            ASSERT_EQ(w.payouts.size(), 1u);
            EXPECT_EQ(w.payouts[0], pulse ? OGMR_FLOW_KIND_PULSE : OGMR_FLOW_KIND_CONTINUOUS);
        };
        check("E", "E", "E");
        ASSERT_EQ(ogmrAdapterBuilderSetInHandler(b, 'A', m, nullptr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 'A', m, r.out, nullptr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 'A', m, 0, nullptr), OGMR_STATUS_OK);
        check("M", "T", "M");
        ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(b, OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT), OGMR_STATUS_OK);
        check("M", "M", "M");
        ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(b, 0), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetInHandler(b, 0, m, nullptr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 'A', 0, r.out, nullptr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, 0, nullptr), OGMR_STATUS_OK);
        check("G", "M", "D");
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, r.out, nullptr), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, 0, 0, nullptr), OGMR_STATUS_OK);
        check("G", "D", "G");
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, 0, r.out, nullptr), OGMR_STATUS_OK);
        check("G", "G", "G");
    }
}

TEST(AdapterSpecialization, PinnedAcrossRedirectRefillAndCancelWithNewWorld) {
    Rig r;
    const auto entry = r.node();
    const auto first = r.sink();
    const auto next = r.sink();
    r.edge(entry, first);
    r.edge(first, next, 1.0, kInf, OGMR_EXIT_KIND_REST);
    r.globals();
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, World::classify), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 'A', r.m[0], &Exact::in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 'B', r.m[0], r.out, &Tagged::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 'C', r.m[0], r.out, &Measure::out), OGMR_STATUS_OK);
    r.build();
    World w;
    w.keepOpen = true;
    w.consume = false;
    w.entryLoci = "B";
    w.redirect = 'C';
    r.run(w);
    EXPECT_EQ(w.classified, "ABCC");
    EXPECT_EQ(w.inOpen, "E");
    EXPECT_EQ(w.openedAt, "BC");
    EXPECT_EQ(w.outStep, "TM");
    EXPECT_EQ(w.dissipated, 8.0);
    EXPECT_TRUE(w.outClose.empty());
    // An execution alone owns the dispatch snapshot during refill and cancellation.
    ogmrAdapterRelease(r.adapter);
    r.adapter = nullptr;
    ASSERT_EQ(ogmrAdapterBuilderClear(r.b), OGMR_STATUS_OK);
    World refill;
    refill.keepOpen = true;
    refill.consume = false;
    refill.redirect = 'D';
    ASSERT_EQ(ogmrExecutionStep(r.exec, 1.0, &refill), OGMR_STATUS_OK);
    EXPECT_EQ(refill.inStep, "E");
    EXPECT_EQ(refill.outOpen, "");
    EXPECT_EQ(refill.outStep, "TM");
    EXPECT_EQ(refill.classified, "D");
    World cancel;
    ASSERT_EQ(ogmrExecutionCancel(r.exec, &cancel), OGMR_STATUS_OK);
    EXPECT_EQ(cancel.inClose, "E");
    EXPECT_EQ(cancel.outClose, "TM");
    EXPECT_EQ(cancel.closeLoci, "DD");
    EXPECT_TRUE(cancel.classified.empty());
    EXPECT_EQ(cancel.reasons, std::vector<OgmrCloseReason>(3u, OGMR_CLOSE_REASON_CANCELLED));
    EXPECT_TRUE(r.exec->isLedgerBalanced(0.0));
}

void expectUnhandled(const OgmrDiagnostic& diag, OgmrChannelId channel, uint32_t tag) {
    EXPECT_EQ(diag.code, OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS);
    EXPECT_EQ(diag.sourceTag, Rig::source);
    EXPECT_EQ(diag.reported, static_cast<double>(tag));
    EXPECT_EQ(diag.clamped, 0.0);
    EXPECT_EQ(diag.channelId, channel);
}

TEST(AdapterSpecialization, UnhandledInAndOutNoneHaveNoWorldLifecycle) {
    for (const bool pulse : {false, true}) {
        Rig r;
        r.node(0, pulse ? 8.0 : 0.0);
        r.globals();
        ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, World::classify), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 'A', r.m[0], &Exact::in), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 'B', r.m[0], 0, &Tagged::none), OGMR_STATUS_OK);
        ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(r.b, OGMR_ADAPTER_STRICT_IN | OGMR_ADAPTER_STRICT_OUT_NONE),
                  OGMR_STATUS_OK);
        r.build();
        World missed;
        r.run(missed, "");
        EXPECT_TRUE(missed.inOpen.empty() && missed.inStep.empty() && missed.inClose.empty());
        EXPECT_EQ(ogmrExecutionGetState(r.exec), OGMR_EXECUTION_STATE_FINISHED);
        ASSERT_EQ(missed.diagnostics.size(), 1u);
        expectUnhandled(missed.diagnostics[0], 1, 0);
        EXPECT_TRUE(r.exec->ledger[0].inflow.isZero());

        World w;
        r.run(w);
        EXPECT_EQ(w.inStep, "E");
        EXPECT_TRUE(w.none.empty() && w.outOpen.empty() && w.outClose.empty() && w.outStep.empty());
        ASSERT_EQ(w.diagnostics.size(), 1u);
        expectUnhandled(w.diagnostics[0], OGMR_CHANNEL_ID_NONE, 'A');
        EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), 8.0);
        EXPECT_EQ(ogmrExecutionGetState(r.exec), OGMR_EXECUTION_STATE_FINISHED);
    }
}

TEST(AdapterSpecialization, UnhandledActionConservesRestAndDirectDissipation) {
    for (const bool pulse : {false, true}) {
        for (const auto policy : {OGMR_UNHANDLED_LOCUS_POLICY_REST, OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE}) {
            Rig r;
            const auto other = r.addConcept("downstream");
            const auto entry = r.node();
            const auto action = r.node(0, pulse ? 8.0 : 0.0, 0, r.out);
            const auto dest = r.node(0, 0, 0, other);
            r.edge(entry, action);
            r.edge(action, dest, 0.75, kInf, OGMR_EXIT_KIND_REST);
            r.edge(action, dest, 0.5, kInf, OGMR_EXIT_KIND_FLOW);
            r.globals();
            ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, World::classify), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(r.b, OGMR_ADAPTER_STRICT_OUT_CONCEPT), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 'B', r.m[0], r.out, &Tagged::out), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, 0, other, &Default::out), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetUnhandledLocusPolicy(r.b, policy), OGMR_STATUS_OK);
            r.build();
            World w;
            r.run(w);
            ASSERT_EQ(w.diagnostics.size(), 1u);
            expectUnhandled(w.diagnostics[0], 2, 'A');
            const bool rest = policy == OGMR_UNHANDLED_LOCUS_POLICY_REST;
            const auto kind = pulse ? OGMR_FLOW_KIND_PULSE : OGMR_FLOW_KIND_CONTINUOUS;
            EXPECT_EQ(w.outOpen, rest ? "D" : "");
            EXPECT_EQ(w.outStep, w.outOpen);
            EXPECT_EQ(w.outClose, w.outOpen);
            EXPECT_EQ(w.flow, std::vector<OgmrFlowKind>(rest ? 1u : 0u, kind));
            EXPECT_EQ(w.payouts, std::vector<OgmrFlowKind>(1u, kind));
            EXPECT_EQ(w.consumed, rest ? 6.0 : 0.0);
            EXPECT_EQ(w.dissipated, rest ? 2.0 : 8.0);
            EXPECT_EQ(w.consumed + w.dissipated, w.supply);
            EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), w.dissipated);
            EXPECT_EQ(r.exec->physicalHeld(0), 0.0);
            EXPECT_EQ(ogmrExecutionGetState(r.exec), OGMR_EXECUTION_STATE_FINISHED);
        }
    }
}

// Supply the first measure and register only the specified OUT(NONE) handlers.
void buildStrict(Rig& r, std::initializer_list<OgmrMeasureId> covered) {
    ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(r.b, OGMR_ADAPTER_STRICT_ALL), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetDiagnostic(r.b, World::diagnostic), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 0, r.m[0], &Exact::in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, r.m[0], r.out, &Exact::out), OGMR_STATUS_OK);
    for (const auto m : covered) {
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, m, 0, &Measure::none), OGMR_STATUS_OK);
    }
    r.build();
}

void expectMissingOutNone(Rig& r, OgmrNodeId node, OgmrMeasureId measure, OgmrInstanceId instance = 0) {
    auto e = dirtyError();
    const auto start = r.memory.ops;
    r.memory.failAt = start;
    EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, r.graph, &e), OGMR_STATUS_VALIDATION_FAILED);
    checkError(e, OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE, measure, node, 0, instance);
    OgmrExecution execution = reinterpret_cast<OgmrExecution>(1);
    EXPECT_EQ(ogmrExecutionCreate(r.graph, r.adapter, nullptr, &execution), OGMR_STATUS_VALIDATION_FAILED);
    EXPECT_EQ(execution, nullptr);
    EXPECT_EQ(r.memory.ops, start);
    r.memory.failAt = std::numeric_limits<size_t>::max();
}

void runCovered(Rig& r, World& w, OgmrMeasureId add = 0, OgmrStepMode mode = OGMR_STEP_MODE_FIXED) {
    if (add) {
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, add, 0, &Exact::none), OGMR_STATUS_OK);
        ASSERT_NO_FATAL_FAILURE(r.build());
    }
    auto e = dirtyError();
    const auto start = r.memory.ops;
    r.memory.failAt = start;
    EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, r.graph, &e), OGMR_STATUS_OK);
    checkError(e);
    EXPECT_EQ(r.memory.ops, start);
    r.memory.failAt = std::numeric_limits<size_t>::max();
    ASSERT_NO_FATAL_FAILURE(r.run(w, "*", mode)); // World::classify returns tag 42 for '*'.
    for (int i = 0; i < 4 && ogmrExecutionGetState(r.exec) == OGMR_EXECUTION_STATE_ACTIVE; ++i) {
        ASSERT_EQ(ogmrExecutionStep(r.exec, 1.0, &w), OGMR_STATUS_OK);
        EXPECT_TRUE(r.exec->isLedgerBalanced(0.0));
    }
    EXPECT_EQ(ogmrExecutionGetState(r.exec), OGMR_EXECUTION_STATE_FINISHED);
    EXPECT_TRUE(w.diagnostics.empty());
    EXPECT_EQ(r.exec->ledger[0].inflow.toDoubleNearest(), w.supply);
    for (uint32_t m = 0; m < r.m.size(); ++m) {
        EXPECT_EQ(r.exec->physicalHeld(m), 0.0);
    }
}

TEST(AdapterSpecialization, ExactProjectedSplitsAndThresholdedActionSlots) {
    struct Split {
        double first;
        double second;
        double residual;
    };
    constexpr Split splits[] = {
        {0.25, 0.75, 0.0},
        {0.3, 0.7, 0x1p-54},     // Already short despite rounded addition yielding 1.
        {0.1, 0.9, 0x1.8p-54},   // Projecting 0.9 down by one ULP leaves 3 / 2^55.
    };
    for (auto exit : {OGMR_EXIT_KIND_NONE, OGMR_EXIT_KIND_MATCH, OGMR_EXIT_KIND_REST}) {
        for (double threshold : {0.0, 8.0}) {
            for (const auto& [first, second, residual] : splits) {
                SCOPED_TRACE(exit);
                SCOPED_TRACE(threshold);
                SCOPED_TRACE(first);
                Rig r(2);
                r.convert(0, 1, 1.0);
                const bool action = exit != OGMR_EXIT_KIND_NONE;
                const auto entry = r.node(0, action ? 0.0 : threshold);
                const auto source = action ? r.node(0, threshold, 0.0, r.out) : entry;
                const auto dest = r.node(1);
                if (action) {
                    r.edge(entry, source);
                    const auto other = exit == OGMR_EXIT_KIND_MATCH ? OGMR_EXIT_KIND_REST : OGMR_EXIT_KIND_MATCH;
                    r.edge(source, dest, 1.0, kInf, other);
                }
                r.edge(source, dest, first, kInf, exit);
                r.edge(source, dest, second, kInf, exit);
                ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[1]}));
                const bool required = residual > 0.0 || threshold > 0.0;
                if (required) {
                    expectMissingOutNone(r, source, r.m[0]);
                }
                World w;
                w.consume = false;
                w.match = exit == OGMR_EXIT_KIND_MATCH;
                ASSERT_NO_FATAL_FAILURE(runCovered(r, w, required ? r.m[0] : 0u));
                EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), w.supply * residual);
                EXPECT_EQ(w.none.find('E') != std::string::npos, residual > 0.0);
            }
        }
    }
}

TEST(AdapterSpecialization, SubthresholdTerminalDrainRequiresOwnMeasureDespiteFullSplit) {
    Rig r(2);
    r.convert(0, 1, 1.0);
    const auto entry = r.node(0, 16.0);
    r.edge(entry, r.node(1));
    ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[1]}));
    expectMissingOutNone(r, entry, r.m[0]);
    World w;
    ASSERT_NO_FATAL_FAILURE(runCovered(r, w, r.m[0]));
    EXPECT_EQ(w.none, "E");
    EXPECT_EQ(w.dissipated, w.supply);
    EXPECT_EQ(w.payouts, std::vector<OgmrFlowKind>{OGMR_FLOW_KIND_PULSE});
}

TEST(AdapterSpecialization, ThresholdedConceptRequiresOwnMeasureWithAndWithoutClassifier) {
    for (bool classify : {false, true}) {
        SCOPED_TRACE(classify);
        Rig r(2);
        r.convert(0, 1, 1.0);
        const auto entry = r.node();
        const auto action = r.node(0, 16.0, 0.0, r.out);
        const auto dest = r.node(1);
        r.edge(entry, action);
        r.edge(action, dest, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
        r.edge(action, dest, 1.0, kInf, OGMR_EXIT_KIND_REST);
        ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, classify ? World::classify : nullptr), OGMR_STATUS_OK);
        ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[1]}));
        expectMissingOutNone(r, action, r.m[0]);
        World w;
        ASSERT_NO_FATAL_FAILURE(runCovered(r, w, r.m[0]));
        EXPECT_EQ(w.classified, classify ? "**" : "");
        EXPECT_TRUE(w.outOpen.empty());
        EXPECT_EQ(w.none, "E");
        EXPECT_EQ(w.dissipated, w.supply);
    }
}

TEST(AdapterSpecialization, PositiveLeakRequiresOwnMeasureDespiteFullSplit) {
    for (double threshold : {0.0, 16.0}) {
        SCOPED_TRACE(threshold);
        Rig r(2);
        r.convert(0, 1, 1.0);
        const auto entry = r.node(0, threshold, 1024.0);
        r.edge(entry, r.node(1));
        ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[1]}));
        expectMissingOutNone(r, entry, r.m[0]);
        World w;
        ASSERT_NO_FATAL_FAILURE(runCovered(r, w, r.m[0]));
        if (threshold > 0.0) {
            ASSERT_FALSE(w.payouts.empty());
            EXPECT_EQ(w.payouts.front(), OGMR_FLOW_KIND_CONTINUOUS);
            EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), w.supply);
        }
    }
}

TEST(AdapterSpecialization, LossyConversionRequiresSourceMeasureDespiteFullSplit) {
    Rig r(2);
    r.convert(0, 1, 0.75, 0.25);
    const auto source = r.node();
    r.edge(source, r.node(1));
    ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[1]}));
    expectMissingOutNone(r, source, r.m[0]);
    World w;
    ASSERT_NO_FATAL_FAILURE(runCovered(r, w, r.m[0]));
    EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), 2.0);
    EXPECT_EQ(r.exec->ledger[1].unhandled.toDoubleNearest(), 6.0);
    EXPECT_EQ(w.dissipated, w.supply);
}

TEST(AdapterSpecialization, ZeroWeightChannelDoesNotRequireLossyHopCoverage) {
    Rig r(3);
    r.convert(0, 1, 0.75, 0.25);
    r.convert(0, 2, 1.0);
    const auto source = r.node();
    r.edge(source, r.node(1), 0.0);
    r.edge(source, r.node(2));
    ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[1], r.m[2]}));
    World w;
    ASSERT_NO_FATAL_FAILURE(runCovered(r, w));
    EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), 0.0);
    EXPECT_EQ(r.exec->ledger[2].unhandled.toDoubleNearest(), w.supply);
}

TEST(AdapterSpecialization, IntermediateLossUsesSourceInstanceAndNodeWithoutAuthoredIntermediate) {
    Rig r(3);
    r.convert(0, 1, 1.0);
    r.convert(1, 2, 0.75, 0.25);
    const auto local = r.node();
    ASSERT_EQ(ogmrGraphBuilderBuild(r.gb, &r.graph), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrGraphBuilderClear(r.gb), OGMR_STATUS_OK);
    const auto entry = r.node();
    OgmrInstanceId instance = 0;
    ASSERT_EQ(ogmrGraphBuilderAddInstance(r.gb, r.graph, &instance), OGMR_STATUS_OK);
    ogmrGraphRelease(r.graph);
    r.graph = nullptr;
    OgmrNodeId source = 0;
    ASSERT_EQ(ogmrGraphBuilderGetInstanceNode(r.gb, instance, local, &source), OGMR_STATUS_OK);
    ASSERT_NE(source, local);
    ASSERT_NE(instance, 0u);
    r.edge(entry, source);
    r.edge(source, r.node(2));
    ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[2]}));
    expectMissingOutNone(r, source, r.m[1], instance);
    World w;
    ASSERT_NO_FATAL_FAILURE(runCovered(r, w, r.m[1]));
    EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), 0.0);
    EXPECT_EQ(r.exec->ledger[1].unhandled.toDoubleNearest(), 2.0);
    EXPECT_EQ(r.exec->ledger[2].unhandled.toDoubleNearest(), 6.0);
    EXPECT_EQ(w.dissipated, w.supply);
}

TEST(AdapterSpecialization, QuantumCutoffRequiresCycleAndDownstreamFullSplitRouter) {
    Rig r(3, 0.25);
    r.convert(0, 1, 1.0);
    r.convert(1, 2, 1.0);
    const auto entry = r.node();
    const auto cycle = r.node();
    const auto downstream = r.node(1);
    const auto dest = r.node(2);
    r.edge(entry, cycle);
    r.edge(cycle, cycle, 0.5, 0.0);
    r.edge(cycle, downstream, 0.5);
    r.edge(downstream, dest);
    ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[2]}));
    expectMissingOutNone(r, cycle, r.m[0]);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, r.m[0], 0, &Measure::none), OGMR_STATUS_OK);
    ASSERT_NO_FATAL_FAILURE(r.build());
    expectMissingOutNone(r, downstream, r.m[1]);
    World w;
    ASSERT_NO_FATAL_FAILURE(runCovered(r, w, r.m[1]));
    // At hop nCV = 8 both halves of the seventh split hit the cutoff.
    EXPECT_EQ(r.graph->nCV, 8u);
    EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), w.supply / 128.0);
    EXPECT_EQ(r.exec->ledger[1].unhandled.toDoubleNearest(), w.supply / 128.0);
    EXPECT_EQ(w.dissipated, w.supply);
}

TEST(AdapterSpecialization, BlockedConceptReentryRequiresCoverageOnFullSplits) {
    Rig r;
    const auto entry = r.node();
    const auto action = r.sink();
    const auto router = r.node();
    r.edge(entry, action);
    r.edge(action, router, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
    r.edge(action, router, 1.0, kInf, OGMR_EXIT_KIND_REST);
    r.edge(router, action);
    ASSERT_NO_FATAL_FAILURE(buildStrict(r, {}));
    expectMissingOutNone(r, action, r.m[0]);
    World w;
    w.consume = false;
    ASSERT_NO_FATAL_FAILURE(runCovered(r, w, r.m[0]));
    // Returning the entire REST allocation to the same concept blocks the
    // second open before the quantum cutoff can apply.
    EXPECT_EQ(w.outOpen, "E");
    EXPECT_EQ(w.outStep, "E");
    EXPECT_EQ(w.outClose, "E");
    EXPECT_EQ(w.none, "E");
    EXPECT_EQ(w.dissipated, w.supply);
}

TEST(AdapterSpecialization, LifMediatedBlockedConceptReentryRequiresConceptMeasure) {
    auto reject = Exact::out;
    reject.open = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
        Exact::openOut(ud, info, ctx);
        EXPECT_EQ(ogmrChannelOpenContextClose(ctx), OGMR_STATUS_OK);
    };
    for (auto flags : {OGMR_ADAPTER_STRICT_ALL, OGMR_ADAPTER_STRICT_OUT_NONE}) {
        for (bool classify : {false, true}) {
            SCOPED_TRACE(flags);
            SCOPED_TRACE(classify);
            Rig r(2);
            r.convert(0, 1, 1.0);
            r.convert(1, 0, 1.0);
            const auto entry = r.node();
            const auto action = r.sink();
            const auto lif = r.node(1, 1.0);
            r.edge(entry, action);
            r.edge(action, lif, 1.0, kInf, OGMR_EXIT_KIND_REST);
            r.edge(action, lif, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
            r.edge(lif, action);
            ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(r.b, flags), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetDiagnostic(r.b, World::diagnostic), OGMR_STATUS_OK);
            if (classify) {
                ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, [](void*, OgmrBytesView) { return 7u; }),
                          OGMR_STATUS_OK);
            }
            ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 0, r.m[0], &Exact::in), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, r.m[0], r.out, &reject), OGMR_STATUS_OK);
            ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, r.m[1], 0, &Measure::none), OGMR_STATUS_OK);
            ASSERT_NO_FATAL_FAILURE(r.build());
            expectMissingOutNone(r, action, r.m[0]);

            ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, r.m[0], 0, &Exact::none), OGMR_STATUS_OK);
            ASSERT_NO_FATAL_FAILURE(r.build());
            for (auto mode : {OGMR_STEP_MODE_FIXED, OGMR_STEP_MODE_EXACT_SUBSTEP}) {
                SCOPED_TRACE(mode);
                World w;
                w.supply = 1.0;
                ASSERT_NO_FATAL_FAILURE(runCovered(r, w, 0, mode));
                EXPECT_EQ(w.inStep, "E");
                EXPECT_EQ(w.inClose, "E");
                EXPECT_EQ(w.outOpen, "E");
                EXPECT_TRUE(w.outStep.empty());
                EXPECT_EQ(w.outClose, "E");
                EXPECT_EQ(w.none, "E");
                EXPECT_EQ(w.dissipated, 1.0);
                EXPECT_EQ(r.exec->ledger[1].convIn.toDoubleNearest(), 1.0);
                EXPECT_EQ(r.exec->ledger[0].convIn.toDoubleNearest(), 1.0);
                EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), 1.0);
                EXPECT_EQ(r.exec->ledger[1].unhandled.toDoubleNearest(), 0.0);
            }
        }
    }
}

TEST(AdapterSpecialization, CycleReachabilityStopsAtZeroWeightFiniteBandwidthAndLif) {
    Rig r(3);
    r.convert(0, 1, 1.0);
    r.convert(1, 2, 1.0);
    const auto entry = r.node();
    const auto cycle = r.node();
    const auto lif = r.node(0, 16.0);
    const auto downstream = r.node(1);
    const auto dest = r.node(2);
    r.edge(entry, cycle);
    r.edge(cycle, cycle, 0.5);
    r.edge(cycle, downstream, 0.0);
    r.edge(cycle, downstream, 0.25, 32.0);
    r.edge(cycle, lif, 0.25);
    r.edge(lif, downstream);
    r.edge(downstream, dest);
    ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[0], r.m[2]}));
    EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, r.graph, nullptr), OGMR_STATUS_OK);
}

TEST(AdapterSpecialization, RequirementsDeduplicateInNodeThenOwnThenChannelAndHopOrder) {
    Rig r(7);
    r.convert(0, 3, 1.0);
    r.convert(3, 2, 0.75, 0.25);
    r.convert(2, 4, 0.75, 0.25);
    r.convert(0, 1, 1.0);
    r.convert(1, 5, 0.75, 0.25);
    r.convert(0, 6, 0.75, 0.25);
    const auto source = r.node();
    const auto first = r.node(4);
    const auto second = r.node(5);
    const auto third = r.node(6);
    r.edge(source, second, 0.0);
    r.edge(source, first, 0.25);
    r.edge(source, second, 0.25);
    r.edge(source, first, 0.25);
    r.edge(source, third, 0.25);
    ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[4], r.m[5], r.m[6]}));
    const auto& req = r.graph->outNoneRequirements;
    ASSERT_EQ(req.size(), 7u);
    size_t i = 0;
    for (const auto m : {r.m[0], r.m[3], r.m[2], r.m[1]}) {
        EXPECT_EQ(req[i].authoredNodeIdx, source - 1u);
        EXPECT_EQ(req[i].measureId, m);
        expectMissingOutNone(r, source, m);
        ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, m, 0, &Exact::none), OGMR_STATUS_OK);
        ASSERT_NO_FATAL_FAILURE(r.build());
        ++i;
    }
    for (const auto node : {first, second, third}) {
        EXPECT_EQ(req[i].nodeId, node);
        ++i;
    }
    World w;
    ASSERT_NO_FATAL_FAILURE(runCovered(r, w));
    EXPECT_EQ(w.dissipated, w.supply);
}

TEST(AdapterSpecialization, GraphBuildAllocationFailuresReleaseCycleAndLossRequirements) {
    Rig r(3);
    r.convert(0, 1, 1.0);
    r.convert(1, 2, 0.75, 0.25);
    const auto entry = r.node();
    const auto cycle = r.node();
    const auto dest = r.node(2);
    r.edge(entry, cycle);
    r.edge(cycle, cycle, 0.5);
    r.edge(cycle, dest, 0.5);
    // Only the concepts in this separate cycle require coverage. The router
    // shares their SCC through the synthetic LIF -> WorldOut edge.
    const auto action = r.sink();
    const auto router = r.node();
    const auto thresholded = r.node(0, 1.0, 0.0, r.out);
    r.edge(router, thresholded);
    for (auto exit : {OGMR_EXIT_KIND_MATCH, OGMR_EXIT_KIND_REST}) {
        r.edge(action, router, 1.0, kInf, exit);
        r.edge(thresholded, action, 1.0, kInf, exit);
    }
    auto& a = r.memory;
    const auto start = a.ops;
    ASSERT_EQ(ogmrGraphBuilderBuild(r.gb, &r.graph), OGMR_STATUS_OK);
    const auto allocations = a.ops - start;
    ASSERT_GT(allocations, 0u);
    ASSERT_EQ(r.graph->outNoneRequirements.size(), 5u);
    EXPECT_EQ(r.graph->outNoneRequirements[3].nodeId, action);
    EXPECT_EQ(r.graph->outNoneRequirements[4].nodeId, thresholded);
    ogmrGraphRelease(r.graph);
    r.graph = nullptr;
    const auto bytes = a.liveBytes;
    const auto blocks = a.live;
    for (size_t i = 0; i < allocations; ++i) {
        SCOPED_TRACE(i);
        a.failAt = a.ops + i;
        ASSERT_EQ(ogmrGraphBuilderBuild(r.gb, &r.graph), OGMR_STATUS_OUT_OF_MEMORY);
        ASSERT_EQ(r.graph, nullptr);
        auto e = dirtyError();
        ASSERT_EQ(ogmrGraphBuilderGetLastError(r.gb, &e), OGMR_STATUS_OK);
        checkError(e);
        ASSERT_EQ(a.liveBytes, bytes);
        ASSERT_EQ(a.live, blocks);
        ASSERT_EQ(a.violations, 0u);
    }
    a.failAt = std::numeric_limits<size_t>::max();
    ASSERT_NO_FATAL_FAILURE(buildStrict(r, {r.m[0], r.m[2]}));
    expectMissingOutNone(r, cycle, r.m[1]);
    World w;
    ASSERT_NO_FATAL_FAILURE(runCovered(r, w, r.m[1]));
    EXPECT_EQ(w.dissipated, w.supply);
}

TEST(AdapterSpecialization, OutNonePolicyNeedsCoverageEvenWithFullMatchAndRest) {
    Rig r(2);
    r.convert(0, 1, 1.0);
    const auto entry = r.node();
    const auto action = r.sink();
    const auto dest = r.node(1);
    r.edge(entry, action);
    r.edge(action, dest, 1.0, kInf, OGMR_EXIT_KIND_MATCH);
    r.edge(action, dest, 1.0, kInf, OGMR_EXIT_KIND_REST);
    const auto b = r.b;
    ASSERT_EQ(ogmrAdapterBuilderSetInChannelStep(b, Global::stepIn), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(b, World::classify), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetDiagnostic(b, World::diagnostic), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 'B', r.m[0], r.out, &Tagged::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, r.m[1], 0, &Measure::none), OGMR_STATUS_OK);
    r.build();
    EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, r.graph, nullptr), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetUnhandledLocusPolicy(b, OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE), OGMR_STATUS_OK);
    r.build();
    expectMissingOutNone(r, action, r.m[0]);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, r.m[0], r.out, &Exact::out), OGMR_STATUS_OK);
    r.build();
    EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, r.graph, nullptr), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, r.m[0], r.out, nullptr), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, r.m[0], 0, &Default::none), OGMR_STATUS_OK);
    r.build();
    EXPECT_EQ(ogmrAdapterValidateGraph(r.adapter, r.graph, nullptr), OGMR_STATUS_OK);
    World matched;
    r.run(matched, "B");
    EXPECT_TRUE(matched.diagnostics.empty());
    EXPECT_EQ(matched.consumed, matched.supply);
    World w;
    r.run(w);
    EXPECT_EQ(w.none, "D");
    EXPECT_EQ(w.dissipated, 8.0);
    ASSERT_EQ(w.diagnostics.size(), 1u);
    expectUnhandled(w.diagnostics[0], 2, 'A');
}

TEST(AdapterSpecialization, ConcurrentValidationHasNoCallbacksOrAllocations) {
    Rig r;
    const auto entry = r.node();
    const auto dest = r.sink();
    r.edge(entry, dest);
    r.globals();
    ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(r.b, OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, World::classify), OGMR_STATUS_OK);
    r.build();
    ScopedAdapter covered;
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 'A', r.m[0], r.out, &Exact::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderBuild(r.b, &covered.handle), OGMR_STATUS_OK);
    const auto count = r.memory.ops;
    std::atomic<unsigned> failures = 0;
    std::vector<std::thread> workers;
    for (int i = 0; i < 8; ++i) {
        workers.emplace_back([&] {
            for (int j = 0; j < 1000; ++j) {
                auto e = dirtyError();
                if (ogmrAdapterValidateGraph(r.adapter, r.graph, &e) != OGMR_STATUS_VALIDATION_FAILED ||
                    e.code != OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT || e.nodeId != dest ||
                    e.measureId != r.m[0] || e.conceptId != r.out || e.instanceId ||
                    ogmrAdapterValidateGraph(covered.handle, r.graph, &e) != OGMR_STATUS_OK ||
                    e.code != OGMR_VALIDATION_ERROR_NONE || e.nodeId || e.measureId || e.conceptId) {
                    ++failures;
                }
            }
        });
    }
    for (auto& thread : workers) thread.join();
    EXPECT_EQ(failures.load(), 0u);
    EXPECT_EQ(r.memory.ops, count);
}

TEST(AdapterSpecialization, UniformMergeOverridesGlobalAndClassifiesEveryEntry) {
    Rig r;
    const auto sink = r.node(0, 24.0, 0, r.out);
    for (int i = 0; i < 3; ++i) r.edge(r.node(), sink);
    r.globals();
    ASSERT_EQ(ogmrAdapterBuilderSetMergeLoci(r.b, Global::merge), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(r.b, 'A', Exact::merge), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(r.b, 'A', Tagged::merge), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, World::classify), OGMR_STATUS_OK);
    r.build();
    const auto check = [&](const char* loci, const char* merges, const char* opened, bool classify) {
        World w;
        w.entryLoci = loci;
        w.probeReentry = true;
        r.run(w, "Z");
        EXPECT_EQ(w.merges, merges);
        EXPECT_EQ(w.openedAt, opened);
        EXPECT_EQ(w.classified.size(), classify ? 7u : 0u);
        EXPECT_EQ(w.consumed, 24.0);
    };
    check("AAA", "T", "T", true);
    check("ABA", "G", "G", true);
    check("000", "G", "G", true);
    check("BBB", "G", "G", true);
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, nullptr), OGMR_STATUS_OK);
    r.build();
    check("AAA", "G", "G", false);
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, World::classify), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetMergeLoci(r.b, nullptr), OGMR_STATUS_OK);
    r.build();
    check("AAA", "T", "T", true);
    ASSERT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(r.b, 'A', nullptr), OGMR_STATUS_OK);
    r.build();
    check("AAA", "", "A", true);
    check("ABA", "", "A", true);
}

TEST(AdapterSpecialization, ClearDropsSpecializationsClassifierStrictnessAndPolicy) {
    Rig r;
    const auto entry = r.node();
    const auto action = r.sink();
    const auto dest = r.sink();
    r.edge(entry, action);
    r.edge(action, dest, 1.0, kInf, OGMR_EXIT_KIND_REST);
    const auto m = r.m[0];
    const auto b = r.b;
    r.globals();
    ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(b, OGMR_ADAPTER_STRICT_ALL), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetUnhandledLocusPolicy(b, OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(b, World::classify), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(b, 0, m, &Measure::in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, r.out, &Measure::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, 0, &Measure::none), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(b, 'A', Tagged::merge), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderClear(b), OGMR_STATUS_OK);
    EXPECT_EQ(ogmrAdapterBuilderBuild(b, &r.adapter), OGMR_STATUS_VALIDATION_FAILED);
    r.globals();
    r.build();
    World w;
    w.consume = false;
    r.run(w);
    EXPECT_EQ(w.inStep, "G");
    EXPECT_EQ(w.outStep, "GG");
    EXPECT_EQ(w.none, "G");
    EXPECT_TRUE(w.classified.empty());
    EXPECT_TRUE(r.adapter->dispatch.merges.empty());
    EXPECT_EQ(r.adapter->dispatch.policy, OGMR_UNHANDLED_LOCUS_POLICY_REST);
    EXPECT_EQ(r.adapter->dispatch.strictFlags, OGMR_ADAPTER_STRICT_NONE);
}

TEST(AdapterSpecialization, ContextAllocatorFailuresAreAtomicAndLeakFree) {
    Rig r;
    const auto entry = r.node();
    const auto action = r.sink();
    r.edge(entry, action);
    const auto b = r.b;
    const auto m = r.m[0];
    auto& a = r.memory;
    constexpr size_t unlimited = std::numeric_limits<size_t>::max();
    const auto before = a.liveBytes;
    a.failAt = a.ops;
    EXPECT_EQ(ogmrAdapterBuilderSetInHandler(b, 0, m, &Exact::in), OGMR_STATUS_OUT_OF_MEMORY);
    EXPECT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, r.out, &Exact::out), OGMR_STATUS_OUT_OF_MEMORY);
    EXPECT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(b, 'A', Exact::merge), OGMR_STATUS_OUT_OF_MEMORY);
    EXPECT_EQ(a.liveBytes, before);
    EXPECT_EQ(ogmrAdapterBuilderBuild(b, &r.adapter), OGMR_STATUS_VALIDATION_FAILED);
    a.failAt = unlimited;
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(b, World::classify), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(b, 0, m, &Tagged::in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, r.out, &Tagged::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, 0, &Exact::none), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(b, 'A', Tagged::merge), OGMR_STATUS_OK);
    a.failAt = a.ops;
    // Replacements and absent-key removals never allocate.
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(b, 0, m, &Exact::in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 0, m, r.out, &Exact::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetMergeLociForLocus(b, 'A', Exact::merge), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(b, 123, 0, r.out, nullptr), OGMR_STATUS_OK);
    EXPECT_EQ(a.ops, a.failAt);
    a.failAt = unlimited;

    const auto buildStart = a.ops;
    ASSERT_EQ(ogmrAdapterBuilderBuild(b, &r.adapter), OGMR_STATUS_OK);
    const auto buildOps = a.ops - buildStart;
    ASSERT_GE(buildOps, 4u);
    const auto baseline = a.liveBytes;
    for (size_t i = 0; i < buildOps; ++i) {
        a.failAt = a.ops + i;
        OgmrAdapter failed = reinterpret_cast<OgmrAdapter>(1);
        ASSERT_EQ(ogmrAdapterBuilderBuild(b, &failed), OGMR_STATUS_OUT_OF_MEMORY);
        EXPECT_EQ(failed, nullptr);
        EXPECT_EQ(a.liveBytes, baseline);
    }
    a.failAt = unlimited;
    r.build();
    const auto created = a.liveBytes;
    const OgmrExecutionDesc desc{OgmrBytesView{"A", 1u}, Rig::source, OGMR_STEP_MODE_FIXED};
    const auto createStart = a.ops;
    ASSERT_EQ(ogmrExecutionCreate(r.graph, r.adapter, &desc, &r.exec), OGMR_STATUS_OK);
    const auto createOps = a.ops - createStart;
    World w;
    w.consume = false;
    const auto stepStart = a.ops;
    ASSERT_EQ(ogmrExecutionStep(r.exec, 1.0, &w), OGMR_STATUS_OK);
    const auto stepOps = a.ops - stepStart;
    ASSERT_GT(stepOps, 0u);
    EXPECT_EQ(w.inStep, "E");
    EXPECT_EQ(w.outStep, "E");
    EXPECT_EQ(w.none, "E");
    ogmrExecutionRelease(r.exec);
    r.exec = nullptr;
    for (size_t i = 0; i < createOps + stepOps; ++i) {
        SCOPED_TRACE(i);
        a.failAt = a.ops + i;
        const auto status = ogmrExecutionCreate(r.graph, r.adapter, &desc, &r.exec);
        if (i < createOps) {
            EXPECT_EQ(status, OGMR_STATUS_OUT_OF_MEMORY);
            EXPECT_EQ(r.exec, nullptr);
        } else {
            ASSERT_EQ(status, OGMR_STATUS_OK);
            World retry;
            retry.consume = false;
            const auto step = ogmrExecutionStep(r.exec, 1.0, &retry);
            a.failAt = unlimited;
            if (step == OGMR_STATUS_OUT_OF_MEMORY) {
                EXPECT_EQ(ogmrExecutionGetState(r.exec), OGMR_EXECUTION_STATE_ACTIVE);
                ASSERT_EQ(ogmrExecutionStep(r.exec, 1.0, &retry), OGMR_STATUS_OK);
            } else {
                EXPECT_EQ(step, OGMR_STATUS_OK);
            }
            EXPECT_EQ(retry.inStep, "E");
            EXPECT_EQ(retry.outOpen, "E");
            EXPECT_EQ(retry.outStep, "E");
            EXPECT_EQ(retry.outClose, "E");
            EXPECT_EQ(retry.dissipated, 8.0);
            EXPECT_TRUE(r.exec->isLedgerBalanced(0.0));
            ogmrExecutionRelease(r.exec);
            r.exec = nullptr;
        }
        EXPECT_EQ(a.liveBytes, created);
    }
    a.failAt = unlimited;
}

TEST(AdapterSpecialization, ImmediateCloseUsesPinnedHandlerAndRedirectsRest) {
    Rig r;
    const auto entry = r.node();
    const auto first = r.sink();
    const auto next = r.sink();
    r.edge(entry, first);
    r.edge(first, next, 1.0, kInf, OGMR_EXIT_KIND_REST);
    r.globals();
    auto in = Exact::in;
    in.step = [](void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ctx) {
        EXPECT_EQ(strFromView(info->inLocus), "A");
        EXPECT_EQ(ogmrInChannelContextSetOutLocus(ctx, {"B", 1u}), OGMR_STATUS_OK);
        Exact::stepIn(ud, info, ctx);
    };
    auto reject = Tagged::out;
    reject.open = [](void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
        Tagged::openOut(ud, info, ctx);
        EXPECT_EQ(ogmrChannelOpenContextSetOutLocus(ctx, {"C", 1u}), OGMR_STATUS_OK);
        EXPECT_EQ(ogmrChannelOpenContextClose(ctx), OGMR_STATUS_OK);
    };
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, World::classify), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetInHandler(r.b, 'A', r.m[0], &in), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 'B', r.m[0], r.out, &reject), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 'C', r.m[0], r.out, &Measure::out), OGMR_STATUS_OK);
    in = {};
    reject = {};
    r.build();
    World w;
    r.run(w);
    EXPECT_EQ(w.inStep, "E");
    EXPECT_EQ(w.inClose, "E");
    EXPECT_EQ(w.classified, "ABC");
    EXPECT_EQ(w.outOpen, "TM");
    EXPECT_EQ(w.outStep, "M");
    EXPECT_EQ(w.outClose, "TM");
    EXPECT_EQ(w.closeLoci, "CC");
    EXPECT_EQ(w.reasons, (std::vector<OgmrCloseReason>{OGMR_CLOSE_REASON_BY_WORLD,
        OGMR_CLOSE_REASON_BY_WORLD, OGMR_CLOSE_REASON_DEPLETED}));
    EXPECT_EQ(w.consumed, 8.0);
}

TEST(AdapterSpecialization, StrictRuntimeMissSkipsWildcardsAndReportsFullWidthTag) {
    Rig r;
    const auto entry = r.node();
    const auto action = r.sink();
    r.edge(entry, action);
    r.globals();
    ASSERT_EQ(ogmrAdapterBuilderSetClassifyLocus(r.b, [](void*, OgmrBytesView) { return UINT32_MAX; }),
              OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetStrictFlags(r.b, OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT |
                  OGMR_ADAPTER_STRICT_OUT_NONE), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 1, r.m[0], r.out, &Exact::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, UINT32_MAX, 0, r.out, &Tagged::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, 0, r.out, &Default::out), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 1, r.m[0], 0, &Exact::none), OGMR_STATUS_OK);
    ASSERT_EQ(ogmrAdapterBuilderSetOutHandler(r.b, 0, 0, 0, &Default::none), OGMR_STATUS_OK);
    r.build();
    World w;
    r.run(w);
    EXPECT_TRUE(w.outOpen.empty() && w.outStep.empty() && w.outClose.empty() && w.none.empty());
    ASSERT_EQ(w.diagnostics.size(), 2u);
    expectUnhandled(w.diagnostics[0], 2, UINT32_MAX);
    expectUnhandled(w.diagnostics[1], OGMR_CHANNEL_ID_NONE, UINT32_MAX);
    EXPECT_EQ(r.exec->ledger[0].unhandled.toDoubleNearest(), 8.0);
}

} // namespace
