#pragma once

#include "alloc.hpp"
#include "canonical.hpp"
#include "ogmr/ogmr.h"
#include "resolve.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// Opaque C ABI handle implementations live in the global namespace (matching `struct Ogmr*Impl`).

struct OgmrContextImpl : ogmr::detail::RefCounted<OgmrContextImpl> {
    explicit OgmrContextImpl(ogmr::detail::AllocState a) noexcept : RefCounted(std::move(a)) {}
};

struct OgmrLexiconImpl : ogmr::detail::RefCounted<OgmrLexiconImpl> {
    OgmrContextImpl* ctx = nullptr;
    ogmr::detail::JsonValue rawJson;

    OgmrLexiconImpl(ogmr::detail::AllocState a, OgmrContextImpl* c, ogmr::detail::JsonValue j)
        : RefCounted(std::move(a)), ctx(c), rawJson(std::move(j)) {
        if (ctx) ctx->addRef();
    }
    ~OgmrLexiconImpl() {
        if (ctx) ctx->release();
    }
};

struct OgmrBridgeImpl : ogmr::detail::RefCounted<OgmrBridgeImpl> {
    OgmrContextImpl* ctx = nullptr;
    ogmr::detail::JsonValue rawJson;

    OgmrBridgeImpl(ogmr::detail::AllocState a, OgmrContextImpl* c, ogmr::detail::JsonValue j)
        : RefCounted(std::move(a)), ctx(c), rawJson(std::move(j)) {
        if (ctx) ctx->addRef();
    }
    ~OgmrBridgeImpl() {
        if (ctx) ctx->release();
    }
};

struct OgmrRegistryImpl : ogmr::detail::RefCounted<OgmrRegistryImpl> {
    OgmrContextImpl* ctx = nullptr;
    ogmr::detail::LexiconRegistryCore core;

    OgmrRegistryImpl(ogmr::detail::AllocState a, OgmrContextImpl* c, ogmr::detail::LexiconRegistryCore r)
        : RefCounted(std::move(a)), ctx(c), core(std::move(r)) {
        if (ctx) ctx->addRef();
    }
    ~OgmrRegistryImpl() {
        if (ctx) ctx->release();
    }
};

struct OgmrSpellImpl : ogmr::detail::RefCounted<OgmrSpellImpl> {
    OgmrRegistryImpl* reg = nullptr;
    std::string lexicon;
    ogmr::detail::SpellData spell;
    OgmrHash hash{};

    OgmrSpellImpl(
        ogmr::detail::AllocState a,
        OgmrRegistryImpl* r,
        std::string lex,
        ogmr::detail::SpellData sp,
        OgmrHash h
    )
        : RefCounted(std::move(a)), reg(r), lexicon(std::move(lex)), spell(std::move(sp)), hash(h) {
        if (reg) reg->addRef();
    }
    ~OgmrSpellImpl() {
        if (reg) reg->release();
    }
};

struct OgmrMagicImpl : ogmr::detail::RefCounted<OgmrMagicImpl> {
    OgmrRegistryImpl* reg = nullptr;
    ogmr::detail::MagicData magic;
    OgmrHash hash{};

    OgmrMagicImpl(ogmr::detail::AllocState a, OgmrRegistryImpl* r, ogmr::detail::MagicData m, OgmrHash h)
        : RefCounted(std::move(a)), reg(r), magic(std::move(m)), hash(h) {
        if (reg) reg->addRef();
    }
    ~OgmrMagicImpl() {
        if (reg) reg->release();
    }
};

namespace ogmr::detail {

struct ResolvedScopeRuntime {
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_INVALID;
    std::array<double, kScopeParams> args{};
    uint8_t argCount = 0;

    OgmrScopeUse toView() const noexcept {
        return OgmrScopeUse{conceptId, static_cast<uint32_t>(argCount), argCount ? args.data() : nullptr};
    }
};

struct PrecomputedScope {
    OgmrConceptId targetId = OGMR_CONCEPT_ID_INVALID;
    bool identity = false;
    std::vector<std::pair<std::string, Range>> targetParams;
};

struct RunStatsInternal {
    uint64_t activations = 0;
    uint64_t deliveries = 0;
    uint64_t fires = 0;
    uint64_t carriersSpawned = 0;
    uint64_t maxCarriersAlive = 0;
    uint64_t modifiersApplied = 0;
    uint64_t modifiersRevoked = 0;
    uint64_t adapterErrors = 0;
    uint64_t limitHits = 0;
};

struct LedgerInternal {
    bool enabled = true;
    double budget = 0.0;
    std::map<std::string, double, std::less<>> delivered;
    std::map<std::string, double, std::less<>> net;
    std::map<std::string, double, std::less<>> dissipated;
    double timeMoment = 0.0;

    void deliver(std::string_view conceptRef, double flux, double t, double sign) {
        if (!enabled || !(flux > 0.0)) return;
        addTo(delivered, conceptRef, flux);
        addTo(net, conceptRef, sign < 0.0 ? -flux : flux);
        timeMoment += flux * t;
    }

    void dissipate(std::string_view reason, double flux) {
        if (!enabled || !(flux > 0.0)) return;
        addTo(dissipated, reason, flux);
    }

    double totalDelivered() const noexcept {
        double s = 0.0;
        for (const auto& [_, v] : delivered) s += v;
        return s;
    }

    double totalDissipated() const noexcept {
        double s = 0.0;
        for (const auto& [_, v] : dissipated) s += v;
        return s;
    }

    double meanTime() const noexcept {
        double d = totalDelivered();
        return d > 0.0 ? timeMoment / d : 0.0;
    }

    double imbalance(double held) const noexcept {
        return std::abs(budget - (totalDelivered() + totalDissipated() + held)) / std::max(budget, kZeroEps);
    }

private:
    static void addTo(std::map<std::string, double, std::less<>>& m, std::string_view key, double v) {
        auto it = m.find(key);
        if (it != m.end()) it->second += v;
        else m.emplace(std::string(key), v);
    }
};

} // namespace ogmr::detail

struct OgmrAdapterImpl : ogmr::detail::RefCounted<OgmrAdapterImpl> {
    OgmrRegistryImpl* reg = nullptr;
    OgmrSafetyLimits limits{};
    OgmrAdapterVTable vtable{};
    void* userdata = nullptr;
    OgmrUserdataDestroyCallback destroyUserdata = nullptr;
    bool hasCarriers = false;

    // Precomputed O(1) dense routing tables indexed by OgmrConceptId (0 .. conceptCount - 1).
    std::vector<ogmr::detail::Resolution> deliveryTable;
    std::vector<ogmr::detail::Resolution> aspectTable;
    std::vector<std::optional<ogmr::detail::SenseRoute>> senseTable;
    std::vector<ogmr::detail::PrecomputedScope> scopeTable;

    OgmrAdapterImpl(ogmr::detail::AllocState a, OgmrRegistryImpl* r)
        : RefCounted(std::move(a)), reg(r) {
        if (reg) reg->addRef();
    }
    ~OgmrAdapterImpl() {
        if (destroyUserdata) destroyUserdata(userdata);
        if (reg) reg->release();
    }

    const ogmr::detail::Resolution& deliveryRoute(OgmrConceptId id) const noexcept;
    const ogmr::detail::Resolution& aspectRoute(OgmrConceptId id) const noexcept;
    const std::optional<ogmr::detail::SenseRoute>& senseRoute(OgmrConceptId id) const noexcept;
    std::optional<ogmr::detail::ResolvedScopeRuntime> resolveScope(const std::optional<ogmr::detail::ScopeUseData>& sc) const noexcept;
};

struct OgmrLocusSinkImpl {
    ogmr::detail::ByteBuf* target = nullptr;
    bool written = false;
    bool oom = false;
};

struct OgmrCarrierContactBuf {
    ogmr::detail::ByteBuf locus;
    std::string detail;
    explicit OgmrCarrierContactBuf(const ogmr::detail::AllocState* a) noexcept : locus(a) {}
};

struct OgmrCarrierSinkImpl {
    const ogmr::detail::AllocState* alloc = nullptr;
    ogmr::detail::ByteBuf locus;
    bool hasLocus = false;
    std::vector<OgmrCarrierContactBuf> contacts;
    bool stopped = false;
    bool oom = false;

    explicit OgmrCarrierSinkImpl(const ogmr::detail::AllocState* a) noexcept : alloc(a), locus(a) {}
    void reset() noexcept {
        locus.clear();
        hasLocus = false;
        contacts.clear();
        stopped = false;
        oom = false;
    }
};

struct OgmrRunImpl {
    // Declared FIRST so `alloc` outlives every non-owning `ByteBuf` inside this run.
    ogmr::detail::AllocState alloc;
    OgmrAdapterImpl* adapter = nullptr;
    OgmrMagicImpl* magic = nullptr;
    // Remapped copy used only if magic was compiled against a different OgmrRegistry instance.
    std::optional<ogmr::detail::MagicData> reboundMagic;
    const ogmr::detail::MagicData* activeMagic = nullptr;

    uint64_t runId = 0;
    uint64_t source = 0;
    double eps = ogmr::detail::kZeroEps;
    double t = 0.0;
    bool done = false;
    bool cancelled = false;
    bool inStep = false;
    double maxImbalance = 0.0;
    uint64_t nextSeq = 0;
    uint64_t nextInstance = 1;
    uint32_t tickActivations = 0;
    uint32_t tickDeliveries = 0;

    ogmr::detail::RunStatsInternal stats;
    ogmr::detail::LedgerInternal ledger;

    // Pre-indexed Magic graph topology
    std::vector<std::vector<std::vector<ogmr::detail::FlowEdgeData>>> defOut;
    std::map<std::pair<int, int>, std::vector<std::pair<int, double>>> outLinks;
    std::map<int, std::set<std::string>> incoming;

    using LocusBlob = ogmr::detail::ByteBuf;

    struct LocusSrc {
        bool isCarrier = false;
        size_t carrierIdx = 0;
        LocusBlob locus;

        explicit LocusSrc(const ogmr::detail::AllocState* a) noexcept : locus(a) {}
        static LocusSrc fromBytes(const ogmr::detail::AllocState* a, OgmrBytesView bv) {
            LocusSrc s(a);
            s.locus.assign(bv.data, bv.size);
            return s;
        }
        static LocusSrc fromBlob(const LocusBlob& b) {
            LocusSrc s(b.allocatorPtr());
            s.locus = b;
            return s;
        }
        static LocusSrc fromCarrier(const ogmr::detail::AllocState* a, size_t idx) noexcept {
            LocusSrc s(a);
            s.isCarrier = true;
            s.carrierIdx = idx;
            return s;
        }
    };

    struct Burn {
        OgmrConceptId targetId = OGMR_CONCEPT_ID_INVALID;
        std::string targetRef;
        double flux = 0.0;
        double rate = 0.0;
        double sign = 1.0;
    };

    struct HeldEdge {
        int to = 0;
        double flux = 0.0;
        double per = 0.0;
    };

    struct CarrierInst {
        uint64_t id = 0;
        int instance = 0;
        int node = 0;
        LocusBlob locus;
        LocusBlob endLocus;
        bool hasEndLocus = false;
        double endAt = 0.0;
        bool alive = true;
        std::vector<HeldEdge> endEdges;
        std::vector<HeldEdge> expireEdges;
        std::vector<HeldEdge> contactEdges;
        std::vector<Burn> burns;
        bool hasHandle = false;
        OgmrCarrierHandle handle = 0;

        explicit CarrierInst(const ogmr::detail::AllocState* a) noexcept : locus(a), endLocus(a) {}
    };

    struct Pending {
        double at = 0.0;
        uint64_t seq = 0;
        int instance = 0;
        int nodeIdx = 0;
        LocusSrc src;
        double flux = 0.0;

        Pending(double a, uint64_t sq, int inst, int ni, LocusSrc s, double f)
            : at(a), seq(sq), instance(inst), nodeIdx(ni), src(std::move(s)), flux(f) {}
    };

    struct PendingGreater {
        bool operator()(const Pending& a, const Pending& b) const noexcept {
            if (a.at != b.at) return a.at > b.at;
            return a.seq > b.seq;
        }
    };

    struct Part {
        OgmrConceptId targetId = OGMR_CONCEPT_ID_INVALID;
        std::string targetRef;
        double frac = 0.0;
        double sign = 1.0;
        double cost = 1.0;
    };

    struct EmitterInst {
        uint64_t id = 0;
        int instance = 0;
        int node = 0;
        std::optional<ogmr::detail::ResolvedScopeRuntime> scope;
        std::vector<OgmrResolvedAspect> aspects;
        LocusSrc src;
        std::vector<Part> parts;
        std::vector<Burn> burns;
        double remaining = 0.0;
        double rate = 0.0;
        double born = 0.0;
        double duration = 0.0;

        explicit EmitterInst(const ogmr::detail::AllocState* a) noexcept : src(a) {}
    };

    struct ModifierInst {
        uint64_t id = 0;
        int instance = 0;
        int node = 0;
        OgmrModifierHandle handle = 0;
        OgmrConceptId targetId = OGMR_CONCEPT_ID_INVALID;
        std::string targetRef;
        double strength = 0.0;
        double flux = 0.0;
        double rate = 0.0;
        double endAt = 0.0;
        LocusSrc src;
        LocusBlob locus;
        bool active = true;

        explicit ModifierInst(const ogmr::detail::AllocState* a) noexcept : src(a), locus(a) {}
    };

    struct GateInst {
        uint64_t id = 0;
        int instance = 0;
        int nodeIdx = 0;
        const ogmr::detail::FlowNodeData* node = nullptr;
        std::optional<ogmr::detail::ResolvedScopeRuntime> scope;
        std::vector<OgmrResolvedAspect> aspects;
        std::vector<Burn> burns;
        LocusSrc src;
        double e0 = 0.0;
        double remaining = 0.0;
        double born = 0.0;
        double endAt = 0.0;
        double ready = 1.0;
        double lastT = 0.0;
        const ogmr::detail::SenseRoute* sense = nullptr;

        explicit GateInst(const ogmr::detail::AllocState* a) noexcept : src(a) {}
    };

    struct JoinEntry {
        LocusBlob locus;
        double weight = 0.0;
        explicit JoinEntry(const ogmr::detail::AllocState* a) noexcept : locus(a) {}
    };

    struct JoinState {
        std::unordered_set<std::string> arrivals;
        std::vector<JoinEntry> entries;
        double raw = 0.0;
        double scale = 1.0;
        double firstAt = 0.0;
        LocusBlob lastLocus;

        explicit JoinState(const ogmr::detail::AllocState* a) noexcept : lastLocus(a) {}
    };

    std::vector<Pending> queue;
    double queued = 0.0;
    std::deque<CarrierInst> carrierPool;
    std::vector<size_t> activeCarriers;
    uint32_t aliveCarriers = 0;
    std::vector<EmitterInst> emitters;
    std::vector<ModifierInst> modifiers;
    std::vector<GateInst> gates;
    std::map<int, JoinState> joins;
    OgmrCarrierSinkImpl carrierSink_{&alloc};

    OgmrRunImpl(
        ogmr::detail::AllocState a,
        OgmrAdapterImpl* ad,
        OgmrMagicImpl* mg,
        double budget,
        uint64_t src,
        uint64_t rid,
        bool trackLedger = true
    );
    ~OgmrRunImpl();

    void start(OgmrBytesView initialLocus);
    OgmrStatus step(double dtIn);
    OgmrStatus cancel();

    bool isIdle() const noexcept;
    double held() const noexcept;

private:
    struct P3Result {
        std::vector<OgmrResolvedAspect> resolved;
        std::vector<Burn> burns;
        double unsupported = 0.0;
        double unused = 0.0;
    };

    void* adapterUserdata() const noexcept {
        return adapter ? adapter->userdata : nullptr;
    }

    const LocusBlob& locusOf(const LocusSrc& s) const noexcept;
    bool hostDead(const LocusSrc& s) const noexcept;
    static OgmrBytesView bytesOf(const LocusBlob& b) noexcept {
        return OgmrBytesView{b.empty() ? nullptr : b.data(), b.size()};
    }

    const ogmr::detail::SpellDefData& defOf(int instance) const noexcept;
    const std::vector<ogmr::detail::FlowEdgeData>& edgesOf(int instance, int nodeIdx) const noexcept;
    uint32_t processCount() const noexcept {
        return static_cast<uint32_t>(emitters.size() + modifiers.size() + gates.size());
    }

    void emitEvent(void* ud, const OgmrEvent& ev) noexcept;
    void finishTick(void* ud);
    void drain(void* ud);
    void enterInstance(void* ud, int instance, const LocusSrc& src, double flux);
    void schedule(int instance, int nodeIdx, const ogmr::detail::FlowNodeData& node, LocusSrc src, double flux);
    void scheduleTarget(int instance, int to, LocusSrc src, double flux);
    void activate(void* ud, const Pending& p);

    P3Result resolveAspectsP3(const std::vector<ogmr::detail::ChannelData>& channels, double eMods, double life);
    std::pair<double, P3Result> splitAspectsP3(const std::vector<ogmr::detail::ChannelData>& channels, double flux, double life);
    void stepBurns(std::vector<Burn>& burns, double dt);
    void flushBurns(std::vector<Burn>& burns);
    void dissipateBurns(std::vector<Burn>& burns, std::string_view reason);

    void startEmit(void* ud, const Pending& p, const ogmr::detail::FlowNodeData& node, const LocusBlob& locus);
    void deliverParts(
        void* ud,
        const std::optional<ogmr::detail::ResolvedScopeRuntime>& scope,
        const std::vector<OgmrResolvedAspect>& aspects,
        const std::vector<Part>& parts,
        double flux,
        const LocusBlob& locus,
        double progress,
        double elapsed
    );
    void updateEmitters(void* ud, double dt);

    void startModulate(void* ud, const Pending& p, const ogmr::detail::FlowNodeData& node, const LocusBlob& locus);
    void revokeModifier(void* ud, ModifierInst& m);
    void updateModifiers(void* ud, double dt);

    void startPropagate(void* ud, const Pending& p, const ogmr::detail::FlowNodeData& node, const LocusBlob& locus);
    void fireContact(size_t carrierIdx, const LocusBlob& contactLocus);
    void endCarrier(void* ud, size_t carrierIdx, const char* why, const LocusBlob& finalLocus);
    void releaseCarrierHandle(void* ud, CarrierInst& c);
    void updateCarriers(void* ud, double dt);
    void trackCarrierInst(void* ud, size_t carrierIdx);

    void startGate(void* ud, const Pending& p, const ogmr::detail::FlowNodeData& node);
    double triggerStrength(void* ud, const GateInst& g, const LocusBlob& locus);
    void updateGates(void* ud, double dt);
    void fireGate(void* ud, GateInst& g, const LocusBlob& locus, double amount);

    void relayPort(void* ud, const Pending& p, const ogmr::detail::FlowNodeData& node);
    void arrive(void* ud, int j, const std::string& key, int fromInst, int fromPort, const LocusSrc& src, double flux);
    bool fadeJoin(void* ud, int j, JoinState& js);
    void joinTimeouts(void* ud);

    void abortRun(void* ud, const char* reason);
};

namespace ogmr::detail {

OgmrStatus buildAdapterTables(
    OgmrAdapterImpl& ad,
    const OgmrAdapterDescriptor& desc,
    const OgmrDiagnosticSink* diag
);

} // namespace ogmr::detail
