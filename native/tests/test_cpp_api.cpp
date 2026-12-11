#include "ogmr/ogmr.hpp"

#include <gtest/gtest.h>

#include <array>
#include <atomic>
#include <cmath>
#include <cstdlib>
#include <string>
#include <thread>
#include <vector>

namespace {

struct CountingAlloc {
    std::atomic<size_t> allocCalls{0};
    std::atomic<size_t> freeCalls{0};
    std::atomic<size_t> liveBytes{0};

    static void* allocFn(void* ud, size_t size, size_t /*align*/) {
        auto* ca = static_cast<CountingAlloc*>(ud);
        ca->allocCalls.fetch_add(1, std::memory_order_relaxed);
        ca->liveBytes.fetch_add(size, std::memory_order_relaxed);
        return std::malloc(size);
    }

    static void* reallocFn(void* ud, void* ptr, size_t oldSize, size_t newSize, size_t /*align*/) {
        auto* ca = static_cast<CountingAlloc*>(ud);
        ca->liveBytes.fetch_add(newSize - oldSize, std::memory_order_relaxed);
        return std::realloc(ptr, newSize);
    }

    static void freeFn(void* ud, void* ptr, size_t size, size_t /*align*/) {
        auto* ca = static_cast<CountingAlloc*>(ud);
        ca->freeCalls.fetch_add(1, std::memory_order_relaxed);
        ca->liveBytes.fetch_sub(size, std::memory_order_relaxed);
        std::free(ptr);
    }

    ogmr::Allocator toAllocator() noexcept {
        return ogmr::Allocator{&allocFn, &reallocFn, &freeFn, this};
    }
};

struct Point2D {
    double x = 0.0;
    double y = 0.0;
};

struct FullWorld {
    ogmr::ConceptId heatId = ogmr::kInvalidConceptId;
    ogmr::ConceptId hasteId = ogmr::kInvalidConceptId;
    double sensedValue = 0.0;
    double heatDelivered = 0.0;
    double lastRadius = 0.0;
    Point2D lastDeliveryLocus{};
    int modifiersApplied = 0;
    int modifiersRevoked = 0;
    int carriersLaunched = 0;
    int carriersReleased = 0;
    int carrierTicks = 0;
    int mergeCalls = 0;
    int evolveCalls = 0;
    int contactEvents = 0;
    int joinEvents = 0;
    int doneEvents = 0;
    double carrierX = 0.0;
    ogmr::Run* activeRun = nullptr;
    ogmr::Status reentrantStatus = ogmr::Status::Ok;

    ogmr::Receipt deliver(const ogmr::Delivery& d) {
        if (auto pt = ogmr::readPod<Point2D>(d.locus); pt && d.conceptId == heatId) {
            heatDelivered += d.amount;
            lastDeliveryLocus = *pt;
        }
        if (d.scope && !d.scope->args.empty()) {
            lastRadius = d.scope->args[0];
        }
        if (activeRun && reentrantStatus == ogmr::Status::Ok) {
            reentrantStatus = activeRun->tick(0.05, this);
        }
        return ogmr::Receipt{std::abs(d.amount)};
    }

    double sense(const ogmr::SenseQuery&) const { return sensedValue; }

    ogmr::ModifierResult applyModifier(const ogmr::ModifierApplication& app) {
        if (app.conceptId != hasteId) return ogmr::ModifierResult::rejected();
        modifiersApplied++;
        return ogmr::ModifierResult::accept(101u, 1.0);
    }

    void moveModifier(ogmr::ModifierHandle, ogmr::BytesView) {}

    void revokeModifier(ogmr::ModifierHandle h) {
        if (h == 101u) modifiersRevoked++;
    }

    ogmr::CarrierLaunchResult launchCarrier(const ogmr::CarrierLaunch& l) {
        if (auto pt = ogmr::readPod<Point2D>(l.locus)) {
            carrierX = pt->x;
        }
        carriersLaunched++;
        return ogmr::CarrierLaunchResult::accept(77u);
    }

    bool trackCarrier(ogmr::CarrierHandle h, ogmr::CarrierSink sink) {
        if (h != 77u) return false;
        carrierTicks++;
        carrierX += 2.5;
        Point2D cur{carrierX, 0.0};
        sink.setLocusPod(cur);
        if (carrierTicks >= 2) {
            sink.addContactPod(cur, "target");
            sink.setStopped(true);
        } else {
            sink.setStopped(false);
        }
        return true;
    }

    void releaseCarrier(ogmr::CarrierHandle h) {
        if (h == 77u) carriersReleased++;
    }

    bool mergeLoci(std::span<const ogmr::LocusMergeEntry> entries, ogmr::LocusSink out) {
        mergeCalls++;
        double wx = 0.0, wy = 0.0, total = 0.0;
        for (const auto& e : entries) {
            if (auto pt = ogmr::readPod<Point2D>(e.locus)) {
                wx += pt->x * e.weight;
                wy += pt->y * e.weight;
                total += e.weight;
            }
        }
        if (total <= 0.0) return false;
        out.writePod(Point2D{wx / total, wy / total});
        return true;
    }

    bool evolveLocus(const ogmr::LocusEvolveQuery& q, ogmr::LocusSink out) {
        evolveCalls++;
        if (auto pt = ogmr::readPod<Point2D>(q.locus)) {
            out.writePod(Point2D{pt->x + 1.0, pt->y + q.elapsed});
            return true;
        }
        return false;
    }

    void onEvent(const ogmr::Event& ev) {
        if (ev.type == ogmr::EventType::CarrierContact) contactEvents++;
        if (ev.type == ogmr::EventType::Join) joinEvents++;
        if (ev.type == ogmr::EventType::Done) doneEvents++;
    }
};

struct MinimalThreadWorld {
    ogmr::ConceptId heatId = ogmr::kInvalidConceptId;
    double delivered = 0.0;
    int events = 0;

    ogmr::Receipt deliver(const ogmr::Delivery& d) {
        if (auto pt = ogmr::readPod<Point2D>(d.locus); pt && d.conceptId == heatId) {
            delivered += d.amount;
        }
        return ogmr::Receipt{std::abs(d.amount)};
    }

    double sense(const ogmr::SenseQuery&) const { return 0.0; }

    void onEvent(const ogmr::Event&) { events++; }
};

ogmr::Registry makeDemoRegistry(const ogmr::Context& ctx) {
    const std::array<ogmr::ScopeParamDesc, 1> sphereParams{{
        ogmr::ScopeParamDesc{
            .name = "radius",
            .range = ogmr::Range{.min = 0.1, .max = 20.0, .defaultValue = 1.0, .isLog = false},
        },
    }};
    const std::array<ogmr::ConceptDesc, 4> concepts{{
        ogmr::ConceptDesc{
            .name = "heat",
            .data = ogmr::SignalConceptDesc{.cost = 1.0, .isSigned = true},
        },
        ogmr::ConceptDesc{
            .name = "haste",
            .data = ogmr::ModulationConceptDesc{
                .algebra = ogmr::ModulationAlgebra::Multiplicative,
                .neutral = 1.0,
                .bounds = {0.25, 4.0},
                .cost = 1.0,
            },
        },
        ogmr::ConceptDesc{
            .name = "sweep",
            .data = ogmr::ModulationConceptDesc{
                .algebra = ogmr::ModulationAlgebra::Offset,
                .neutral = 0.0,
                .bounds = {-3.14, 3.14},
                .cost = 1.0,
            },
        },
        ogmr::ConceptDesc{
            .name = "sphere",
            .data = ogmr::ScopeConceptDesc{.params = sphereParams},
        },
    }};

    auto lex = ctx.createLexicon(ogmr::LexiconDescriptor{
        .id = "demo.cpp",
        .version = "1.0",
        .concepts = concepts,
    });
    EXPECT_TRUE(lex.has_value());
    const std::array<ogmr::Lexicon, 1> lexList{{*lex}};
    auto reg = ctx.createRegistry(ogmr::RegistryDescriptor{.lexicons = lexList});
    EXPECT_TRUE(reg.has_value());
    return *reg;
}

} // namespace

TEST(CppApi, AbiSpecInfoDefaultsAndToString) {
    EXPECT_EQ(ogmr::abiVersion(), ogmr::kAbiVersion);

    const auto info = ogmr::specInfo();
    EXPECT_EQ(info.abiVersion, ogmr::kAbiVersion);
    EXPECT_EQ(info.format, "ogmr/0.8");
    EXPECT_EQ(info.lexiconFormat, "ogmr-lexicon/0.7");
    EXPECT_EQ(info.bridgeFormat, "ogmr-bridge/0.1");
    EXPECT_EQ(info.spellNodes, info.spellDrivers + info.spellLeaves);
    EXPECT_GT(info.channels, 0u);
    EXPECT_GT(info.aspects, 0u);
    EXPECT_GT(info.scopeParams, 0u);
    EXPECT_GT(info.maxMacroParams, 0u);
    EXPECT_GT(info.maxMacroNesting, 0u);

    const auto lim = ogmr::defaultSafetyLimits();
    ASSERT_TRUE(lim.maxBudget.has_value());
    ASSERT_TRUE(lim.maxCarriers.has_value());
    ASSERT_TRUE(lim.maxActivationsPerTick.has_value());
    ASSERT_TRUE(lim.maxDeliveriesPerTick.has_value());
    ASSERT_TRUE(lim.maxProcesses.has_value());
    ASSERT_TRUE(lim.maxDuration.has_value());
    ASSERT_TRUE(lim.maxTickDt.has_value());
    EXPECT_DOUBLE_EQ(*lim.maxTickDt, 1.0);

    // ADL std-style to_string across all 10 public enums
    using std::to_string;
    EXPECT_EQ(to_string(ogmr::Status::Ok), "Ok");
    EXPECT_EQ(to_string(ogmr::Status::PinMismatch), "PinMismatch");
    EXPECT_EQ(to_string(ogmr::DiagnosticSeverity::Warning), "Warning");
    EXPECT_EQ(to_string(ogmr::ConceptKind::Modulation), "modulation");
    EXPECT_EQ(to_string(ogmr::ModulationAlgebra::Offset), "offset");
    EXPECT_EQ(to_string(ogmr::Role::Propagate), "propagate");
    EXPECT_EQ(to_string(ogmr::FlowEvent::Contact), "contact");
    EXPECT_EQ(to_string(ogmr::GateTrigger::Sense), "sense");
    EXPECT_EQ(to_string(ogmr::JoinMode::All), "all");
    EXPECT_EQ(to_string(ogmr::Fidelity::Approx), "approx");
    EXPECT_EQ(to_string(ogmr::EventType::CarrierContact), "carrier-contact");

    // POD byte helpers
    Point2D src{3.25, -7.5};
    auto bytes = ogmr::asBytes(src);
    auto decoded = ogmr::readPod<Point2D>(bytes);
    ASSERT_TRUE(decoded.has_value());
    EXPECT_DOUBLE_EQ(decoded->x, 3.25);
    EXPECT_DOUBLE_EQ(decoded->y, -7.5);
    EXPECT_FALSE(ogmr::readPod<Point2D>(bytes.subspan(0, 4)).has_value());
}

TEST(CppApi, EmptyHandlesAndRefCountedOwnership) {
    ogmr::Run emptyRun;
    EXPECT_FALSE(static_cast<bool>(emptyRun));
    EXPECT_EQ(emptyRun.tick(0.1), ogmr::Status::InvalidHandle);
    EXPECT_EQ(emptyRun.cancel(), ogmr::Status::InvalidHandle);
    EXPECT_TRUE(emptyRun.isDone());

    ogmr::Registry emptyReg;
    EXPECT_EQ(emptyReg.validateMagicJson("{}"), ogmr::Status::InvalidHandle);
    EXPECT_FALSE(emptyReg.findConcept("demo:heat").has_value());

    CountingAlloc ca;
    {
        ogmr::Allocator alc = ca.toAllocator();
        auto ctxExp = ogmr::Context::create(ogmr::ContextDescriptor{.allocator = &alc});
        ASSERT_TRUE(ctxExp.has_value());
        ogmr::Context a = *ctxExp;
        ogmr::Context b = a; // AddRef copy
        EXPECT_EQ(a, b);
        ogmr::Context c = std::move(b);
        EXPECT_FALSE(b.valid());
        EXPECT_EQ(a, c);
        // Adopt/detach round-trip
        auto raw = c.detach();
        EXPECT_FALSE(c.valid());
        ogmr::Context d = ogmr::Context::adopt(raw);
        EXPECT_EQ(a, d);
    }
    EXPECT_GT(ca.allocCalls.load(), 0u);
    EXPECT_EQ(ca.allocCalls.load(), ca.freeCalls.load());
    EXPECT_EQ(ca.liveBytes.load(), 0u);
}

TEST(CppApi, LexiconBridgeValidationDiagnosticsAndPins) {
    auto ctxExp = ogmr::Context::create();
    ASSERT_TRUE(ctxExp.has_value());
    ogmr::Context ctx = *ctxExp;
    ogmr::Registry reg = makeDemoRegistry(ctx);

    auto lexHash = reg.lexiconHash("demo.cpp");
    ASSERT_TRUE(lexHash.has_value());
    EXPECT_FALSE(lexHash->isZero());
    EXPECT_EQ(lexHash->toHex().size(), 64u);
    EXPECT_EQ(reg.lexiconHash("missing").error(), ogmr::Status::NotFound);

    // Child lexicon passes against reg, fails against empty ctx
    const std::string childLexJson = R"({
      "format": "ogmr-lexicon/0.7",
      "id": "demo.cpp.ext",
      "version": "1.0",
      "extends": ["demo.cpp"],
      "concepts": [
        { "kind": "signal", "name": "scorch", "cost": 1, "refines": { "parent": "demo.cpp:heat", "sign": 1 } }
      ]
    })";
    EXPECT_EQ(ctx.validateLexiconJson(childLexJson), ogmr::Status::SchemaError);
    EXPECT_EQ(reg.validateLexiconJson(childLexJson), ogmr::Status::Ok);

    // DiagnosticSink::from(lambda) captures diagnostics with zero heap allocation in sink
    std::vector<std::string> diagMessages;
    auto onDiag = [&](const ogmr::Diagnostic& d) {
        EXPECT_EQ(d.severity, ogmr::DiagnosticSeverity::Error);
        diagMessages.emplace_back(d.message);
    };
    auto diagSink = ogmr::DiagnosticSink::from(onDiag);
    EXPECT_EQ(reg.validateSpellJson("demo.cpp", "{}", &diagSink), ogmr::Status::SchemaError);
    EXPECT_FALSE(diagMessages.empty());

    // Structured BridgeDescriptor + cross-lexicon routing
    const std::array<ogmr::ConceptDesc, 1> altConcepts{{
        ogmr::ConceptDesc{.name = "burn", .data = ogmr::SignalConceptDesc{.cost = 1.0, .isSigned = true}},
    }};
    auto altLex = ctx.createLexicon(ogmr::LexiconDescriptor{
        .id = "demo.alt",
        .version = "1.0",
        .concepts = altConcepts,
    });
    ASSERT_TRUE(altLex.has_value());

    const std::array<ogmr::DegradeDesc, 1> targets{{
        ogmr::DegradeDesc{.to = "demo.cpp:heat", .weight = 0.8, .sign = 1},
    }};
    const std::array<ogmr::BridgeMappingDesc, 1> mappings{{
        ogmr::BridgeMappingDesc{.fromConcept = "demo.alt:burn", .targets = targets},
    }};
    auto bridge = ctx.createBridge(ogmr::BridgeDescriptor{
        .id = "alt-to-demo",
        .fromLexicon = "demo.alt",
        .toLexicon = "demo.cpp",
        .mappings = mappings,
    });
    ASSERT_TRUE(bridge.has_value());

    // Build combined registry with both lexicons + bridge
    auto baseLex = ctx.createLexiconFromJson(R"({
      "format": "ogmr-lexicon/0.7",
      "id": "demo.cpp",
      "version": "1.0",
      "concepts": [{ "kind": "signal", "name": "heat", "cost": 1, "signed": true }]
    })");
    ASSERT_TRUE(baseLex.has_value());
    const std::array<ogmr::Lexicon, 2> lexPair{{*baseLex, *altLex}};
    const std::array<ogmr::Bridge, 1> brList{{*bridge}};
    auto bridgedReg = ctx.createRegistry(ogmr::RegistryDescriptor{.lexicons = lexPair, .bridges = brList});
    ASSERT_TRUE(bridgedReg.has_value());

    auto heatId = bridgedReg->findConcept("demo.cpp:heat");
    auto burnId = bridgedReg->findConcept("demo.alt:burn");
    ASSERT_TRUE(heatId.has_value());
    ASSERT_TRUE(burnId.has_value());

    const std::array<ogmr::ChannelDesc, 1> burnCh{{ogmr::ChannelDesc{*burnId, 1.0, 1.0}}};
    const std::array<ogmr::FlowNodeDesc, 1> burnNode{{
        ogmr::FlowNodeDesc{.onset = 0.0, .data = ogmr::EmitNodeDesc{.duration = 0.0, .channels = burnCh}},
    }};
    const std::array<double, 1> entry{1.0};
    auto spBurn = bridgedReg->createSpell(ogmr::SpellDescriptor{
        .lexiconId = "demo.alt",
        .nodes = burnNode,
        .entry = entry,
    });
    ASSERT_TRUE(spBurn.has_value());

    const std::array<ogmr::Spell, 1> defs{{*spBurn}};
    const std::array<ogmr::MagicInstanceDesc, 1> insts{{{.defIndex = 0, .entryWeight = 1.0}}};
    auto mgBurn = bridgedReg->composeMagic(ogmr::MagicComposeDescriptor{.defs = defs, .instances = insts});
    ASSERT_TRUE(mgBurn.has_value());

    // Pins match bridgedReg, mismatch reg (different lexicon hash / missing demo.alt)
    EXPECT_EQ(mgBurn->verifyPins(*bridgedReg), ogmr::Status::Ok);
    EXPECT_EQ(mgBurn->verifyPins(reg), ogmr::Status::PinMismatch);

    // Execute bridged spell -> 100 * 0.8 = 80.0 heat delivered
    const std::array<ogmr::GroundingDesc, 1> gnd{{{*heatId, ogmr::Fidelity::Native}}};
    auto ad = bridgedReg->createAdapter<MinimalThreadWorld>(ogmr::WorldCapabilities{.groundings = gnd});
    ASSERT_TRUE(ad.has_value());
    MinimalThreadWorld tw{.heatId = *heatId};
    Point2D pt{0.0, 0.0};
    auto runExp = ad->perform(*mgBurn, ogmr::PerformDescriptor{.locus = ogmr::asBytes(pt), .budget = 100.0}, &tw);
    ASSERT_TRUE(runExp.has_value());
    EXPECT_FALSE(static_cast<bool>(*runExp)); // instant emit completes synchronously
    EXPECT_NEAR(tw.delivered, 80.0, 1e-6);
}

TEST(CppApi, FullWorldComposeCarriersModifiersAndReentrancy) {
    CountingAlloc ca;
    {
        ogmr::Allocator alc = ca.toAllocator();
        auto ctx = ogmr::Context::create(ogmr::ContextDescriptor{.allocator = &alc});
        ASSERT_TRUE(ctx.has_value());
        ogmr::Registry reg = makeDemoRegistry(*ctx);

        auto heatId = reg.findConcept("demo.cpp:heat");
        auto hasteId = reg.findConcept("demo.cpp:haste");
        auto sphereId = reg.findConcept("demo.cpp:sphere");
        ASSERT_TRUE(heatId && hasteId && sphereId);

        // Stage 1: carrier -> port 0
        const std::array<ogmr::FlowNodeDesc, 2> carrierNodes{{
            ogmr::FlowNodeDesc{.onset = 0.0, .data = ogmr::PropagateNodeDesc{.duration = 2.0, .count = 1.0, .perContact = 1.0}},
            ogmr::FlowNodeDesc{.onset = 0.0, .data = ogmr::PortNodeDesc{.port = 0}},
        }};
        const std::array<double, 2> carrierEntry{1.0, 0.0};
        const std::array<ogmr::FlowEdgeDesc, 1> carrierEdges{{
            ogmr::FlowEdgeDesc{.from = 0, .event = ogmr::FlowEvent::Contact, .to = 1, .weight = 1.0},
        }};
        auto spCarrier = reg.createSpell(ogmr::SpellDescriptor{
            .lexiconId = "demo.cpp",
            .nodes = carrierNodes,
            .entry = carrierEntry,
            .edges = carrierEdges,
        });
        ASSERT_TRUE(spCarrier.has_value());
        EXPECT_FALSE(spCarrier->hash().isZero());

        // Stage 2: emit heat (sphere r=4.5) + modulate haste
        const std::array<double, 1> radiusArgs{4.5};
        const std::array<ogmr::ChannelDesc, 1> heatCh{{{.conceptId = *heatId, .weight = 1.0, .value = 1.0}}};
        const std::array<ogmr::ChannelDesc, 1> hasteCh{{{.conceptId = *hasteId, .weight = 1.0, .value = 0.5}}};
        const std::array<ogmr::FlowNodeDesc, 2> payloadNodes{{
            ogmr::FlowNodeDesc{
                .onset = 0.0,
                .data = ogmr::EmitNodeDesc{
                    .duration = 0.0,
                    .scope = ogmr::ScopeUse{*sphereId, radiusArgs},
                    .channels = heatCh,
                },
            },
            ogmr::FlowNodeDesc{
                .onset = 0.0,
                .data = ogmr::ModulateNodeDesc{.duration = 0.2, .channels = hasteCh},
            },
        }};
        const std::array<double, 2> payloadEntry{0.5, 0.5};
        auto spPayload = reg.createSpell(ogmr::SpellDescriptor{
            .lexiconId = "demo.cpp",
            .nodes = payloadNodes,
            .entry = payloadEntry,
        });
        ASSERT_TRUE(spPayload.has_value());

        const std::array<ogmr::Spell, 2> defs{{*spCarrier, *spPayload}};
        const std::array<ogmr::MagicInstanceDesc, 2> insts{{
            {.defIndex = 0, .entryWeight = 1.0, .join = ogmr::JoinMode::Each, .window = 1.0},
            {.defIndex = 1, .entryWeight = 0.0, .join = ogmr::JoinMode::Each, .window = 1.0},
        }};
        const std::array<ogmr::MagicLinkDesc, 1> links{{
            {.fromInstance = 0, .fromPort = 0, .toInstance = 1, .weight = 1.0},
        }};
        auto magic = reg.composeMagic(ogmr::MagicComposeDescriptor{
            .defs = defs,
            .instances = insts,
            .links = links,
        });
        ASSERT_TRUE(magic.has_value());

        // Export canonical JSON (string + streaming abort)
        auto canon = magic->exportCanonicalJson();
        ASSERT_TRUE(canon.has_value());
        EXPECT_FALSE(canon->empty());
        size_t chunkBytes = 0;
        EXPECT_EQ(
            magic->exportCanonicalJson([&](ogmr::BytesView b) {
                chunkBytes += b.size();
                return false;
            }),
            ogmr::Status::WriteAborted
        );
        EXPECT_GT(chunkBytes, 0u);

        FullWorld fw{.heatId = *heatId, .hasteId = *hasteId};
        const std::array<ogmr::GroundingDesc, 2> groundings{{
            {*heatId, ogmr::Fidelity::Native},
            {*hasteId, ogmr::Fidelity::Native},
        }};
        const std::array<ogmr::ConceptId, 1> scopes{*sphereId};
        auto adapter = reg.createAdapter(ogmr::AdapterDescriptor<FullWorld>{
            .capabilities = {.groundings = groundings, .scopes = scopes},
            .limits = {.maxBudget = 1000.0},
            .defaultWorld = &fw,
        });
        ASSERT_TRUE(adapter.has_value());

        Point2D origin{1.0, 2.0};
        auto runExp = adapter->perform(*magic, ogmr::PerformDescriptor{
            .locus = ogmr::asBytes(origin),
            .budget = 100.0,
            .source = 99,
            .runId = 7,
        });
        ASSERT_TRUE(runExp.has_value() && static_cast<bool>(*runExp));

        ogmr::Run run = std::move(*runExp);
        fw.activeRun = &run;
        int guard = 0;
        while (!run.isDone() && guard < 100) {
            ASSERT_EQ(run.tick(0.1), ogmr::Status::Ok);
            guard++;
        }
        fw.activeRun = nullptr;

        EXPECT_NEAR(fw.heatDelivered, 49.0, 1e-6);
        EXPECT_DOUBLE_EQ(fw.lastRadius, 4.5);
        EXPECT_EQ(fw.carriersLaunched, 1);
        EXPECT_EQ(fw.carriersReleased, 1);
        EXPECT_EQ(fw.modifiersApplied, 1);
        EXPECT_EQ(fw.modifiersRevoked, 1);
        EXPECT_EQ(fw.contactEvents, 1);
        EXPECT_EQ(fw.doneEvents, 1);
        EXPECT_EQ(fw.reentrantStatus, ogmr::Status::ReentrantCall);
    }
    EXPECT_GT(ca.allocCalls.load(), 0u);
    EXPECT_EQ(ca.allocCalls.load(), ca.freeCalls.load());
    EXPECT_EQ(ca.liveBytes.load(), 0u);
}

TEST(CppApi, GateSenseEvolveLocusAndJoinAllMergeLoci) {
    auto ctx = ogmr::Context::create();
    ASSERT_TRUE(ctx.has_value());
    ogmr::Registry reg = makeDemoRegistry(*ctx);

    auto heatId = reg.findConcept("demo.cpp:heat");
    auto sweepId = reg.findConcept("demo.cpp:sweep");
    ASSERT_TRUE(heatId && sweepId);

    // Branch 0: sense gate (with sweep aspect -> invokes evolveLocus!) firing port 0
    const std::array<ogmr::ChannelDesc, 1> gateAspects{{{.conceptId = *sweepId, .weight = 0.2, .value = 0.5}}};
    const std::array<ogmr::FlowNodeDesc, 2> gateNodes{{
        ogmr::FlowNodeDesc{
            .onset = 0.0,
            .data = ogmr::GateNodeDesc{
                .duration = 0.0,
                .trigger = ogmr::GateTrigger::Sense,
                .sensor = *heatId,
                .polarity = 1,
                .threshold = 1.0,
                .cooldown = 0.5,
                .perFire = 1.0,
                .aspects = gateAspects,
            },
        },
        ogmr::FlowNodeDesc{.onset = 0.0, .data = ogmr::PortNodeDesc{.port = 0}},
    }};
    const std::array<double, 2> gateEntry{1.0, 0.0};
    const std::array<ogmr::FlowEdgeDesc, 1> gateEdges{{
        {.from = 0, .event = ogmr::FlowEvent::Start, .to = 1, .weight = 1.0},
    }};
    auto spGate = reg.createSpell(ogmr::SpellDescriptor{
        .lexiconId = "demo.cpp",
        .nodes = gateNodes,
        .entry = gateEntry,
        .edges = gateEdges,
    });
    ASSERT_TRUE(spGate.has_value());

    // Branch 1: direct port 0
    const std::array<ogmr::FlowNodeDesc, 1> portNodes{{
        ogmr::FlowNodeDesc{.onset = 0.0, .data = ogmr::PortNodeDesc{.port = 0}},
    }};
    const std::array<double, 1> oneEntry{1.0};
    auto spPort = reg.createSpell(ogmr::SpellDescriptor{
        .lexiconId = "demo.cpp",
        .nodes = portNodes,
        .entry = oneEntry,
    });
    ASSERT_TRUE(spPort.has_value());

    // Sink instance 2 (join = All): merges loci from evolved gate branch + direct branch -> emits heat!
    const std::array<ogmr::ChannelDesc, 1> heatCh{{{.conceptId = *heatId, .weight = 1.0, .value = 1.0}}};
    const std::array<ogmr::FlowNodeDesc, 1> emitNodes{{
        ogmr::FlowNodeDesc{.onset = 0.0, .data = ogmr::EmitNodeDesc{.duration = 0.0, .channels = heatCh}},
    }};
    auto spEmit = reg.createSpell(ogmr::SpellDescriptor{
        .lexiconId = "demo.cpp",
        .nodes = emitNodes,
        .entry = oneEntry,
    });
    ASSERT_TRUE(spEmit.has_value());

    const std::array<ogmr::Spell, 3> defs{{*spGate, *spPort, *spEmit}};
    const std::array<ogmr::MagicInstanceDesc, 3> insts{{
        {.defIndex = 0, .entryWeight = 0.5, .join = ogmr::JoinMode::Each, .window = 1.0},
        {.defIndex = 1, .entryWeight = 0.5, .join = ogmr::JoinMode::Each, .window = 1.0},
        {.defIndex = 2, .entryWeight = 0.0, .join = ogmr::JoinMode::All,  .window = 1.0},
    }};
    const std::array<ogmr::MagicLinkDesc, 2> links{{
        {.fromInstance = 0, .fromPort = 0, .toInstance = 2, .weight = 1.0},
        {.fromInstance = 1, .fromPort = 0, .toInstance = 2, .weight = 1.0},
    }};
    auto magic = reg.composeMagic(ogmr::MagicComposeDescriptor{
        .defs = defs,
        .instances = insts,
        .links = links,
    });
    ASSERT_TRUE(magic.has_value());

    FullWorld fw{.heatId = *heatId, .sensedValue = 5.0}; // well above threshold 1.0
    const std::array<ogmr::GroundingDesc, 1> groundings{{{*heatId, ogmr::Fidelity::Native}}};
    const std::array<ogmr::ConceptId, 1> senses{*heatId};
    const std::array<ogmr::ConceptId, 1> aspects{*sweepId};
    auto adapter = reg.createAdapter(ogmr::AdapterDescriptor<FullWorld>{
        .capabilities = {.groundings = groundings, .senses = senses, .aspects = aspects},
        .defaultWorld = &fw,
    });
    ASSERT_TRUE(adapter.has_value());

    Point2D start{10.0, 0.0};
    auto runExp = adapter->perform(*magic, ogmr::PerformDescriptor{
        .locus = ogmr::asBytes(start),
        .budget = 100.0,
    });
    ASSERT_TRUE(runExp.has_value());
    EXPECT_FALSE(static_cast<bool>(*runExp)); // all synchronous at t = 0
    EXPECT_EQ(fw.evolveCalls, 1);             // sweep aspect evolved gate locus x=10 -> 11
    EXPECT_EQ(fw.mergeCalls, 1);              // join=All merged x=11 and x=10 via LocusSink
    EXPECT_EQ(fw.joinEvents, 1);
    EXPECT_GT(fw.lastDeliveryLocus.x, 10.0);
    EXPECT_LT(fw.lastDeliveryLocus.x, 11.0);
    EXPECT_GT(fw.heatDelivered, 85.0);
}

TEST(CppApi, InstantCancelLoosenedLimitsAndParallelRuns) {
    CountingAlloc ca;
    {
        ogmr::Allocator alc = ca.toAllocator();
        auto ctx = ogmr::Context::create(ogmr::ContextDescriptor{.allocator = &alc});
        ASSERT_TRUE(ctx.has_value());

        const std::string lexJson = R"({
          "format": "ogmr-lexicon/0.7",
          "id": "demo.par",
          "version": "1.0",
          "ranges": { "duration": { "min": 0, "max": 300, "default": 0 } },
          "concepts": [
            { "kind": "signal", "name": "heat", "cost": 1, "signed": true }
          ]
        })";
        auto lex = ctx->createLexiconFromJson(lexJson);
        ASSERT_TRUE(lex.has_value());
        const std::array<ogmr::Lexicon, 1> lexArr{{*lex}};
        auto reg = ctx->createRegistry(ogmr::RegistryDescriptor{.lexicons = lexArr});
        ASSERT_TRUE(reg.has_value());
        auto heatId = reg->findConcept("demo.par:heat");
        ASSERT_TRUE(heatId.has_value());

        auto makeEmitMagic = [&](double dur) {
            std::string json =
                "{\"format\":\"ogmr/0.8\",\"lexicon\":\"demo.par\","
                "\"defs\":[{\"nodes\":[{\"role\":\"emit\",\"onset\":0,\"duration\":" +
                std::to_string(dur) +
                ",\"channels\":[{\"concept\":\"demo.par:heat\",\"weight\":1,\"value\":1}]}],\"entry\":[1],\"edges\":[]}],"
                "\"instances\":[{\"spell\":0,\"join\":\"each\",\"window\":1}],\"entry\":[1],\"links\":[]}";
            return reg->createMagicFromJson(json);
        };
        auto instMagic = makeEmitMagic(0.0);
        auto contMagic = makeEmitMagic(1.0);
        auto longMagic = makeEmitMagic(200.0);
        ASSERT_TRUE(instMagic && contMagic && longMagic);

        const std::array<ogmr::GroundingDesc, 1> gnd{{{*heatId, ogmr::Fidelity::Native}}};
        auto minAdapter = reg->createAdapter<MinimalThreadWorld>(ogmr::WorldCapabilities{.groundings = gnd});
        ASSERT_TRUE(minAdapter.has_value());

        // 1. Instant cast -> empty Run
        {
            MinimalThreadWorld tw{.heatId = *heatId};
            Point2D p{3.0, 4.0};
            auto runExp = minAdapter->perform(*instMagic, ogmr::PerformDescriptor{
                .locus = ogmr::asBytes(p),
                .budget = 50.0,
            }, &tw);
            ASSERT_TRUE(runExp.has_value());
            EXPECT_FALSE(static_cast<bool>(*runExp));
            EXPECT_NEAR(tw.delivered, 50.0, 1e-9);
        }

        // 2. Mid-flight cancel
        {
            MinimalThreadWorld tw{.heatId = *heatId};
            Point2D p{0.0, 0.0};
            auto runExp = minAdapter->perform(*contMagic, ogmr::PerformDescriptor{
                .locus = ogmr::asBytes(p),
                .budget = 100.0,
            }, &tw);
            ASSERT_TRUE(runExp.has_value() && static_cast<bool>(*runExp));
            ogmr::Run run = std::move(*runExp);
            EXPECT_EQ(run.tick(0.25, &tw), ogmr::Status::Ok);
            EXPECT_EQ(run.cancel(&tw), ogmr::Status::Ok);
            EXPECT_TRUE(run.isDone());
            EXPECT_NEAR(tw.delivered, 25.0, 1e-6);
        }

        // 3. Loosened SafetyLimits (maxDuration=300s, maxTickDt=10s)
        {
            auto longAdapter = reg->createAdapter<MinimalThreadWorld>(
                ogmr::WorldCapabilities{.groundings = gnd},
                ogmr::SafetyLimits{.maxDuration = 300.0, .maxTickDt = 10.0}
            );
            ASSERT_TRUE(longAdapter.has_value());
            MinimalThreadWorld tw{.heatId = *heatId};
            Point2D p{0.0, 0.0};
            auto runExp = longAdapter->perform(*longMagic, ogmr::PerformDescriptor{
                .locus = ogmr::asBytes(p),
                .budget = 200.0,
            }, &tw);
            ASSERT_TRUE(runExp.has_value() && static_cast<bool>(*runExp));
            ogmr::Run run = std::move(*runExp);
            int ticks = 0;
            while (!run.isDone() && ticks < 30) {
                ASSERT_EQ(run.tick(10.0, &tw), ogmr::Status::Ok);
                ticks++;
            }
            EXPECT_TRUE(run.isDone());
            EXPECT_EQ(ticks, 20);
            EXPECT_NEAR(tw.delivered, 200.0, 1e-6);
        }

        // 4. 8 threads x 25 concurrent runs sharing immutable Registry, Magic, Adapter
        constexpr int kThreads = 8;
        constexpr int kRunsPerThread = 25;
        std::atomic<int> threadFails{0};
        std::vector<std::thread> workers;
        workers.reserve(kThreads);
        for (int tid = 0; tid < kThreads; ++tid) {
            workers.emplace_back([&, tid]() {
                ogmr::Adapter localAdapter = *minAdapter;
                ogmr::Magic localMagic = *contMagic;
                for (int r = 0; r < kRunsPerThread; ++r) {
                    MinimalThreadWorld tw{.heatId = *heatId};
                    Point2D loc{static_cast<double>(tid), static_cast<double>(r)};
                    auto runExp = localAdapter.perform(localMagic, ogmr::PerformDescriptor{
                        .locus = ogmr::asBytes(loc),
                        .budget = 100.0,
                        .runId = static_cast<uint64_t>(tid * 1000 + r),
                    }, &tw);
                    if (!runExp || !*runExp) {
                        threadFails.fetch_add(1);
                        return;
                    }
                    ogmr::Run run = std::move(*runExp);
                    int steps = 0;
                    while (!run.isDone() && steps < 60) {
                        if (run.tick(0.05, &tw) != ogmr::Status::Ok) {
                            threadFails.fetch_add(1);
                            return;
                        }
                        steps++;
                    }
                    if (!run.isDone() || std::abs(tw.delivered - 100.0) > 1e-6) {
                        threadFails.fetch_add(1);
                        return;
                    }
                }
            });
        }
        for (auto& th : workers) th.join();
        EXPECT_EQ(threadFails.load(), 0);
    }
    EXPECT_GT(ca.allocCalls.load(), 0u);
    EXPECT_EQ(ca.allocCalls.load(), ca.freeCalls.load());
    EXPECT_EQ(ca.liveBytes.load(), 0u);
}
