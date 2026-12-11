/*
 * OGMR C++23 Header-Only Wrapper (ogmr/0.8, Edition 11)
 *
 * Idiomatic, zero-bloat C++23 API layered strictly over the pure C11 ABI (`ogmr/ogmr.h`):
 *  - Public visibility matches `ogmr.h` 1-to-1; prebuilt `ogmr.dll` exports ONLY C symbols.
 *  - Strong `enum class` types with compile-time ABI parity against `Ogmr*` enums.
 *  - Modern value & descriptor types using `std::string_view`, `std::span`, `std::optional`,
 *    `std::variant`, `std::expected`, and default member initializers (no `_INIT` macros).
 *  - RAII ref-counted immutable handles (`Context`, `Lexicon`, `Bridge`, `Registry`, `Spell`,
 *    `Magic`, `Adapter`) and move-only per-cast `Run` handle.
 *  - Compile-time concept-checked `Registry::createAdapter<WorldT>(...)` generating static
 *    zero-overhead C trampolines with automatic optional-method detection (`applyModifier`,
 *    `launchCarrier`/`trackCarrier`/`releaseCarrier`, `mergeLoci`, `evolveLocus`, `onEvent`).
 *
 * Pure 7-bit ASCII header. Requires C++23 (`std::expected`, `std::span`, concepts).
 */

#ifndef OGMR_HPP_
#define OGMR_HPP_

#include "ogmr/ogmr.h"

#include <array>
#include <compare>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <expected>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace ogmr {

/* ============================================================================================
 * 1. ABI Constants, Fundamental Aliases & Byte Helpers
 * ============================================================================================ */

inline constexpr uint32_t kAbiVersion = OGMR_ABI_VERSION;

using ConceptId      = uint32_t;
using ModifierHandle = uint64_t;
using CarrierHandle  = uint64_t;
using BytesView      = std::span<const std::byte>;

inline constexpr ConceptId kInvalidConceptId = OGMR_CONCEPT_ID_INVALID;

[[nodiscard]] inline uint32_t abiVersion() noexcept {
    return ::ogmrGetAbiVersion();
}

template <class T>
    requires std::is_trivially_copyable_v<T>
[[nodiscard]] inline BytesView asBytes(const T& value) noexcept {
    return BytesView(reinterpret_cast<const std::byte*>(std::addressof(value)), sizeof(T));
}

template <class T>
    requires std::is_trivially_copyable_v<T>
[[nodiscard]] inline bool readPod(BytesView bytes, T& out) noexcept {
    if (bytes.size() != sizeof(T)) return false;
    std::memcpy(std::addressof(out), bytes.data(), sizeof(T));
    return true;
}

template <class T>
    requires (std::is_trivially_copyable_v<T> && std::is_default_constructible_v<T>)
[[nodiscard]] inline std::optional<T> readPod(BytesView bytes) noexcept {
    T out{};
    if (!readPod(bytes, out)) return std::nullopt;
    return out;
}

/* ============================================================================================
 * 2. Enumerations (1-to-1 ABI parity with ogmr.h)
 * ============================================================================================ */

enum class Status : int32_t {
    Ok              = OGMR_STATUS_OK,
    InvalidArgument = OGMR_STATUS_INVALID_ARGUMENT,
    InvalidHandle   = OGMR_STATUS_INVALID_HANDLE,
    OutOfMemory     = OGMR_STATUS_OUT_OF_MEMORY,
    ParseError      = OGMR_STATUS_PARSE_ERROR,
    SchemaError     = OGMR_STATUS_SCHEMA_ERROR,
    LexiconError    = OGMR_STATUS_LEXICON_ERROR,
    BridgeError     = OGMR_STATUS_BRIDGE_ERROR,
    PinMismatch     = OGMR_STATUS_PIN_MISMATCH,
    AdapterError    = OGMR_STATUS_ADAPTER_ERROR,
    ReentrantCall   = OGMR_STATUS_REENTRANT_CALL,
    WriteAborted    = OGMR_STATUS_WRITE_ABORTED,
    NotFound        = OGMR_STATUS_NOT_FOUND,
    InternalError   = OGMR_STATUS_INTERNAL_ERROR,
};

[[nodiscard]] constexpr std::string_view to_string(Status status) noexcept {
    switch (status) {
        case Status::Ok:              return "Ok";
        case Status::InvalidArgument: return "InvalidArgument";
        case Status::InvalidHandle:   return "InvalidHandle";
        case Status::OutOfMemory:     return "OutOfMemory";
        case Status::ParseError:      return "ParseError";
        case Status::SchemaError:     return "SchemaError";
        case Status::LexiconError:    return "LexiconError";
        case Status::BridgeError:     return "BridgeError";
        case Status::PinMismatch:     return "PinMismatch";
        case Status::AdapterError:    return "AdapterError";
        case Status::ReentrantCall:   return "ReentrantCall";
        case Status::WriteAborted:    return "WriteAborted";
        case Status::NotFound:        return "NotFound";
        case Status::InternalError:   return "InternalError";
    }
    return "Unknown";
}

enum class DiagnosticSeverity : int32_t {
    Info    = OGMR_DIAGNOSTIC_INFO,
    Warning = OGMR_DIAGNOSTIC_WARNING,
    Error   = OGMR_DIAGNOSTIC_ERROR,
};

[[nodiscard]] constexpr std::string_view to_string(DiagnosticSeverity severity) noexcept {
    switch (severity) {
        case DiagnosticSeverity::Info:    return "Info";
        case DiagnosticSeverity::Warning: return "Warning";
        case DiagnosticSeverity::Error:   return "Error";
    }
    return "Unknown";
}

enum class ConceptKind : int32_t {
    Signal     = OGMR_CONCEPT_KIND_SIGNAL,
    Modulation = OGMR_CONCEPT_KIND_MODULATION,
    Scope      = OGMR_CONCEPT_KIND_SCOPE,
};

[[nodiscard]] constexpr std::string_view to_string(ConceptKind kind) noexcept {
    switch (kind) {
        case ConceptKind::Signal:     return "signal";
        case ConceptKind::Modulation: return "modulation";
        case ConceptKind::Scope:      return "scope";
    }
    return "unknown";
}

enum class ModulationAlgebra : int32_t {
    Multiplicative = OGMR_ALGEBRA_MULTIPLICATIVE,
    Offset         = OGMR_ALGEBRA_OFFSET,
};

[[nodiscard]] constexpr std::string_view to_string(ModulationAlgebra algebra) noexcept {
    switch (algebra) {
        case ModulationAlgebra::Multiplicative: return "multiplicative";
        case ModulationAlgebra::Offset:         return "offset";
    }
    return "unknown";
}

enum class Role : int32_t {
    Null      = OGMR_ROLE_NULL,
    Emit      = OGMR_ROLE_EMIT,
    Modulate  = OGMR_ROLE_MODULATE,
    Propagate = OGMR_ROLE_PROPAGATE,
    Gate      = OGMR_ROLE_GATE,
    Port      = OGMR_ROLE_PORT,
};

[[nodiscard]] constexpr std::string_view to_string(Role role) noexcept {
    switch (role) {
        case Role::Null:      return "null";
        case Role::Emit:      return "emit";
        case Role::Modulate:  return "modulate";
        case Role::Propagate: return "propagate";
        case Role::Gate:      return "gate";
        case Role::Port:      return "port";
    }
    return "unknown";
}

enum class FlowEvent : int32_t {
    Start   = OGMR_FLOW_EVENT_START,
    End     = OGMR_FLOW_EVENT_END,
    Contact = OGMR_FLOW_EVENT_CONTACT,
    Expire  = OGMR_FLOW_EVENT_EXPIRE,
};

[[nodiscard]] constexpr std::string_view to_string(FlowEvent ev) noexcept {
    switch (ev) {
        case FlowEvent::Start:   return "start";
        case FlowEvent::End:     return "end";
        case FlowEvent::Contact: return "contact";
        case FlowEvent::Expire:  return "expire";
    }
    return "unknown";
}

enum class GateTrigger : int32_t {
    Periodic = OGMR_GATE_TRIGGER_PERIODIC,
    Sense    = OGMR_GATE_TRIGGER_SENSE,
};

[[nodiscard]] constexpr std::string_view to_string(GateTrigger trigger) noexcept {
    switch (trigger) {
        case GateTrigger::Periodic: return "periodic";
        case GateTrigger::Sense:    return "sense";
    }
    return "unknown";
}

enum class JoinMode : int32_t {
    Each = OGMR_JOIN_EACH,
    All  = OGMR_JOIN_ALL,
};

[[nodiscard]] constexpr std::string_view to_string(JoinMode mode) noexcept {
    switch (mode) {
        case JoinMode::Each: return "each";
        case JoinMode::All:  return "all";
    }
    return "unknown";
}

enum class Fidelity : int32_t {
    Native = OGMR_FIDELITY_NATIVE,
    Approx = OGMR_FIDELITY_APPROX,
};

[[nodiscard]] constexpr std::string_view to_string(Fidelity fidelity) noexcept {
    switch (fidelity) {
        case Fidelity::Native: return "native";
        case Fidelity::Approx: return "approx";
    }
    return "unknown";
}

enum class EventType : int32_t {
    Activate       = OGMR_EVENT_ACTIVATE,
    Fire           = OGMR_EVENT_FIRE,
    CarrierSpawn   = OGMR_EVENT_CARRIER_SPAWN,
    CarrierContact = OGMR_EVENT_CARRIER_CONTACT,
    CarrierEnd     = OGMR_EVENT_CARRIER_END,
    ModifierApply  = OGMR_EVENT_MODIFIER_APPLY,
    ModifierRevoke = OGMR_EVENT_MODIFIER_REVOKE,
    Arrive         = OGMR_EVENT_ARRIVE,
    Join           = OGMR_EVENT_JOIN,
    JoinTimeout    = OGMR_EVENT_JOIN_TIMEOUT,
    Done           = OGMR_EVENT_DONE,
    Cancel         = OGMR_EVENT_CANCEL,
};

[[nodiscard]] constexpr std::string_view to_string(EventType type) noexcept {
    switch (type) {
        case EventType::Activate:       return "activate";
        case EventType::Fire:           return "fire";
        case EventType::CarrierSpawn:   return "carrier-spawn";
        case EventType::CarrierContact: return "carrier-contact";
        case EventType::CarrierEnd:     return "carrier-end";
        case EventType::ModifierApply:  return "modifier-apply";
        case EventType::ModifierRevoke: return "modifier-revoke";
        case EventType::Arrive:         return "arrive";
        case EventType::Join:           return "join";
        case EventType::JoinTimeout:    return "join-timeout";
        case EventType::Done:           return "done";
        case EventType::Cancel:         return "cancel";
    }
    return "unknown";
}

/* ============================================================================================
 * 3. Common Value Types
 * ============================================================================================ */

struct SpecInfo {
    uint32_t abiVersion = 0;
    std::string_view format{};
    std::string_view lexiconFormat{};
    std::string_view bridgeFormat{};
    uint32_t spellDrivers = 0;
    uint32_t spellLeaves = 0;
    uint32_t spellNodes = 0;
    uint32_t channels = 0;
    uint32_t aspects = 0;
    uint32_t scopeParams = 0;
    uint32_t maxMacroParams = 0;
    uint32_t maxMacroNesting = 0;
};

struct Hash {
    std::array<uint8_t, 32> bytes{};

    constexpr bool operator==(const Hash&) const noexcept = default;
    constexpr auto operator<=>(const Hash&) const noexcept = default;

    [[nodiscard]] constexpr bool isZero() const noexcept {
        for (uint8_t b : bytes) {
            if (b != 0) return false;
        }
        return true;
    }

    [[nodiscard]] std::string toHex() const {
        static constexpr char kHex[] = "0123456789abcdef";
        std::string out(64, '0');
        for (size_t i = 0; i < 32; ++i) {
            out[i * 2]     = kHex[bytes[i] >> 4];
            out[i * 2 + 1] = kHex[bytes[i] & 0x0Fu];
        }
        return out;
    }

    [[nodiscard]] static constexpr Hash fromRaw(const OgmrHash& raw) noexcept {
        Hash h{};
        for (size_t i = 0; i < 32; ++i) h.bytes[i] = raw.bytes[i];
        return h;
    }

    [[nodiscard]] constexpr OgmrHash toRaw() const noexcept {
        OgmrHash raw{};
        for (size_t i = 0; i < 32; ++i) raw.bytes[i] = bytes[i];
        return raw;
    }
};

struct Allocator {
    using AllocFn   = void* (*)(void* userdata, size_t size, size_t align);
    using ReallocFn = void* (*)(void* userdata, void* ptr, size_t oldSize, size_t newSize, size_t align);
    using FreeFn    = void  (*)(void* userdata, void* ptr, size_t size, size_t align);

    AllocFn   alloc    = nullptr;
    ReallocFn realloc  = nullptr;
    FreeFn    free     = nullptr;
    void*     userdata = nullptr;
};

struct Diagnostic {
    DiagnosticSeverity severity = DiagnosticSeverity::Error;
    Status status = Status::InternalError;
    std::string_view path{};
    std::string_view message{};
};

struct DiagnosticSink {
    using Callback = void (*)(const Diagnostic& diag, void* userdata);

    Callback callback = nullptr;
    void* userdata = nullptr;

    /** Bind any callable `(const Diagnostic&)` without heap allocation. */
    template <class Fn>
        requires std::invocable<Fn&, const Diagnostic&>
    [[nodiscard]] static constexpr DiagnosticSink from(Fn& fn) noexcept {
        return DiagnosticSink{
            +[](const Diagnostic& diag, void* ud) { (*static_cast<Fn*>(ud))(diag); },
            static_cast<void*>(std::addressof(fn)),
        };
    }
};

struct Range {
    double min = 0.0;
    double max = 0.0;
    double defaultValue = 0.0;
    bool isLog = false;
};

struct ScopeUse {
    ConceptId conceptId = kInvalidConceptId;
    std::span<const double> args{};
};

/* ============================================================================================
 * 4. Descriptors (Context, Lexicon, Bridge, Registry, Spell, Magic, Adapter, Perform)
 * ============================================================================================ */

class Context;
class Lexicon;
class Bridge;
class Registry;
class Spell;
class Magic;
class Adapter;
class Run;

/* ---- 4.1 Context, Lexicon, Bridge & Registry Descriptors ---------------------------------- */

struct ContextDescriptor {
    const Allocator* allocator = nullptr;
};

struct RefinesDesc {
    std::string_view parent{};
    int32_t sign = 1;
};

struct DegradeDesc {
    std::string_view to{};
    double weight = 0.0;
    int32_t sign = 1;
};

struct ScopeParamDesc {
    std::string_view name{};
    Range range{};
};

struct SignalConceptDesc {
    double cost = 1.0;
    bool isSigned = false;
    std::optional<Range> senseRange{};
    std::optional<RefinesDesc> refines{};
    std::span<const DegradeDesc> degrades{};
};

struct ModulationConceptDesc {
    ModulationAlgebra algebra = ModulationAlgebra::Multiplicative;
    double neutral = 1.0;
    std::array<double, 2> bounds{0.0, 2.0};
    double cost = 1.0;
    std::optional<RefinesDesc> refines{};
    std::span<const DegradeDesc> degrades{};
};

struct ScopeConceptDesc {
    std::optional<RefinesDesc> refines{};
    std::span<const ScopeParamDesc> params{};
};

using ConceptVariant = std::variant<
    SignalConceptDesc,
    ModulationConceptDesc,
    ScopeConceptDesc
>;

struct ConceptDesc {
    std::string_view name{};
    ConceptVariant data{SignalConceptDesc{}};

    [[nodiscard]] constexpr ConceptKind kind() const noexcept {
        return static_cast<ConceptKind>(data.index());
    }
};

struct LexiconRanges {
    std::optional<Range> onset{};
    std::optional<Range> duration{};
    std::optional<Range> cooldown{};
    std::optional<Range> window{};
    std::optional<Range> count{};
    std::optional<Range> threshold{};
};

struct LexiconDescriptor {
    std::string_view id{};
    std::string_view version{};
    std::span<const std::string_view> extendsIds{};
    LexiconRanges ranges{};
    std::span<const ConceptDesc> concepts{};
};

struct BridgeMappingDesc {
    std::string_view fromConcept{};
    std::span<const DegradeDesc> targets{};
};

struct BridgeDescriptor {
    std::string_view id{};
    std::string_view fromLexicon{};
    std::string_view toLexicon{};
    std::span<const BridgeMappingDesc> mappings{};
};

struct RegistryDescriptor {
    std::span<const Lexicon> lexicons{};
    std::span<const Bridge> bridges{};
};

/* ---- 4.2 Spell & Magic Descriptors -------------------------------------------------------- */

struct ChannelDesc {
    ConceptId conceptId = kInvalidConceptId;
    double weight = 1.0;
    double value = 1.0;
};

struct NullNodeDesc {};

struct EmitNodeDesc {
    double duration = 0.0;
    std::optional<ScopeUse> scope{};
    std::span<const ChannelDesc> channels{};
    std::span<const ChannelDesc> aspects{};
};

struct ModulateNodeDesc {
    double duration = 0.0;
    std::optional<ScopeUse> scope{};
    std::span<const ChannelDesc> channels{};
};

struct PropagateNodeDesc {
    double duration = 0.0;
    double count = 1.0;
    double perContact = 1.0;
    std::optional<ScopeUse> scope{};
    std::span<const ChannelDesc> modifiers{};
};

struct GateNodeDesc {
    double duration = 0.0;
    GateTrigger trigger = GateTrigger::Periodic;
    ConceptId sensor = kInvalidConceptId;
    int32_t polarity = 1;
    double threshold = 0.0;
    double cooldown = 0.0;
    double perFire = 1.0;
    std::optional<ScopeUse> scope{};
    std::span<const ChannelDesc> aspects{};
};

struct PortNodeDesc {
    uint32_t port = 0;
};

using FlowNodeVariant = std::variant<
    NullNodeDesc,
    EmitNodeDesc,
    ModulateNodeDesc,
    PropagateNodeDesc,
    GateNodeDesc,
    PortNodeDesc
>;

struct FlowNodeDesc {
    double onset = 0.0;
    FlowNodeVariant data{NullNodeDesc{}};

    [[nodiscard]] constexpr Role role() const noexcept {
        return static_cast<Role>(data.index());
    }
};

struct FlowEdgeDesc {
    uint32_t from = 0;
    FlowEvent event = FlowEvent::Start;
    uint32_t to = 0;
    double weight = 1.0;
};

struct SpellDescriptor {
    std::string_view lexiconId{};
    std::span<const FlowNodeDesc> nodes{};
    std::span<const double> entry{};
    std::span<const FlowEdgeDesc> edges{};
};

struct MagicInstanceDesc {
    uint32_t defIndex = 0;
    double entryWeight = 0.0;
    JoinMode join = JoinMode::Each;
    double window = 1.0;
};

struct MagicLinkDesc {
    uint32_t fromInstance = 0;
    uint32_t fromPort = 0;
    uint32_t toInstance = 0;
    double weight = 1.0;
};

struct MagicComposeDescriptor {
    std::span<const Spell> defs{};
    std::span<const MagicInstanceDesc> instances{};
    std::span<const MagicLinkDesc> links{};
};

/* ---- 4.3 Adapter Capabilities, Safety Limits, Runtime Payloads & Sinks -------------------- */

struct SafetyLimits {
    std::optional<double>   maxBudget{};
    std::optional<uint32_t> maxCarriers{};
    std::optional<uint32_t> maxActivationsPerTick{};
    std::optional<uint32_t> maxDeliveriesPerTick{};
    std::optional<uint32_t> maxProcesses{};
    std::optional<double>   maxDuration{};
    std::optional<double>   maxTickDt{};
};

struct GroundingDesc {
    ConceptId conceptId = kInvalidConceptId;
    Fidelity fidelity = Fidelity::Native;
};

struct WorldCapabilities {
    std::span<const GroundingDesc> groundings{};
    std::span<const ConceptId> senses{};
    std::span<const ConceptId> scopes{};
    std::span<const ConceptId> aspects{};
};

struct ResolvedAspect {
    ConceptId conceptId = kInvalidConceptId;
    double value = 0.0;
    double strength = 0.0;
};

struct Delivery {
    ConceptId conceptId = kInvalidConceptId;
    double amount = 0.0;
    BytesView locus{};
    std::optional<ScopeUse> scope{};
    std::span<const ResolvedAspect> aspects{};
    double progress = 0.0;
    double elapsed = 0.0;
    uint64_t source = 0;
};

struct Receipt {
    double absorbed = 0.0;
};

struct SenseQuery {
    ConceptId conceptId = kInvalidConceptId;
    BytesView locus{};
    std::optional<ScopeUse> scope{};
    std::span<const ResolvedAspect> aspects{};
    double elapsed = 0.0;
    uint64_t source = 0;
};

struct ModifierApplication {
    ConceptId conceptId = kInvalidConceptId;
    double value = 0.0;
    double strength = 0.0;
    BytesView locus{};
    std::optional<ScopeUse> scope{};
    uint64_t source = 0;
};

struct ModifierResult {
    bool accepted = false;
    ModifierHandle handle = 0;
    double costScale = 1.0;

    [[nodiscard]] static constexpr ModifierResult rejected() noexcept {
        return ModifierResult{false, 0, 1.0};
    }

    [[nodiscard]] static constexpr ModifierResult accept(
        ModifierHandle handle,
        double costScale = 1.0
    ) noexcept {
        return ModifierResult{true, handle, costScale};
    }
};

struct CarrierLaunch {
    BytesView locus{};
    uint32_t index = 0;
    double count = 1.0;
    std::optional<ScopeUse> scope{};
    std::span<const ResolvedAspect> modifiers{};
    uint64_t source = 0;
};

struct CarrierLaunchResult {
    bool accepted = false;
    CarrierHandle handle = 0;

    [[nodiscard]] static constexpr CarrierLaunchResult rejected() noexcept {
        return CarrierLaunchResult{false, 0};
    }

    [[nodiscard]] static constexpr CarrierLaunchResult accept(CarrierHandle handle) noexcept {
        return CarrierLaunchResult{true, handle};
    }
};

struct LocusMergeEntry {
    BytesView locus{};
    double weight = 0.0;
};

struct LocusEvolveQuery {
    BytesView locus{};
    std::span<const ResolvedAspect> aspects{};
    double elapsed = 0.0;
};

struct Event {
    uint64_t runId = 0;
    double time = 0.0;
    EventType type = EventType::Activate;
    int32_t instanceIndex = -1;
    int32_t nodeIndex = -1;
    uint64_t processId = 0;
    Role role = Role::Null;
    BytesView locus{};
    double flux = 0.0;
    int32_t fromInstance = -1;
    int32_t fromPort = -1;
    std::string_view detail{};
};

struct PerformDescriptor {
    BytesView locus{};
    double budget = 0.0;
    uint64_t source = 0;
    uint64_t runId = 0;
};

/* ============================================================================================
 * 5. Internal ABI Translation Helpers
 * ============================================================================================ */

namespace detail {

[[nodiscard]] constexpr Status fromRawStatus(OgmrStatus st) noexcept {
    return static_cast<Status>(st);
}

[[nodiscard]] constexpr OgmrStringView toRawString(std::string_view sv) noexcept {
    return OgmrStringView{sv.data(), sv.size()};
}

[[nodiscard]] constexpr std::string_view fromRawString(OgmrStringView sv) noexcept {
    if (!sv.data) return {};
    if (sv.length == OGMR_STRLEN) return std::string_view(sv.data);
    return std::string_view(sv.data, sv.length);
}

[[nodiscard]] inline OgmrBytesView toRawBytes(BytesView bv) noexcept {
    return OgmrBytesView{bv.data(), bv.size()};
}

[[nodiscard]] inline BytesView fromRawBytes(OgmrBytesView bv) noexcept {
    if (!bv.data || bv.size == 0) return {};
    return BytesView(static_cast<const std::byte*>(bv.data), bv.size);
}

[[nodiscard]] constexpr OgmrRange toRawRange(const std::optional<Range>& r) noexcept {
    if (!r) return OGMR_RANGE_INIT;
    return OgmrRange{r->min, r->max, r->defaultValue, r->isLog ? OGMR_TRUE : OGMR_FALSE, OGMR_TRUE};
}

[[nodiscard]] constexpr OgmrRange toRawRangeRequired(const Range& r) noexcept {
    return OgmrRange{r.min, r.max, r.defaultValue, r.isLog ? OGMR_TRUE : OGMR_FALSE, OGMR_TRUE};
}

[[nodiscard]] constexpr OgmrRefinesDesc toRawRefines(const std::optional<RefinesDesc>& ref) noexcept {
    if (!ref) return OGMR_REFINES_DESC_INIT;
    return OgmrRefinesDesc{toRawString(ref->parent), ref->sign};
}

[[nodiscard]] constexpr OgmrScopeUse toRawScopeUse(const ScopeUse& sc) noexcept {
    return OgmrScopeUse{sc.conceptId, sc.args.data(), sc.args.size()};
}

[[nodiscard]] inline std::optional<ScopeUse> fromRawScopeUse(const OgmrScopeUse* sc) noexcept {
    if (!sc) return std::nullopt;
    std::span<const double> args{};
    if (sc->args && sc->argCount > 0) args = std::span<const double>(sc->args, sc->argCount);
    return ScopeUse{sc->conceptId, args};
}

[[nodiscard]] constexpr ResolvedAspect fromRawAspect(const OgmrResolvedAspect& a) noexcept {
    return ResolvedAspect{a.conceptId, a.value, a.strength};
}

inline constexpr size_t kInlineSmallBufCapacity = 16;

template <class T, size_t InlineCap = kInlineSmallBufCapacity>
class SmallBuf {
public:
    template <class Src, class ConvertFn>
    [[nodiscard]] std::span<const T> fill(const Src* src, size_t count, ConvertFn&& convert) {
        if (!src || count == 0) return {};
        if (count <= InlineCap) {
            for (size_t i = 0; i < count; ++i) inline_[i] = convert(src[i]);
            return std::span<const T>(inline_.data(), count);
        }
        heap_.resize(count);
        for (size_t i = 0; i < count; ++i) heap_[i] = convert(src[i]);
        return std::span<const T>(heap_.data(), count);
    }

private:
    std::array<T, InlineCap> inline_{};
    std::vector<T> heap_{};
};

struct DiagBridge {
    const DiagnosticSink* sink = nullptr;
    OgmrDiagnosticSink raw{};

    explicit DiagBridge(const DiagnosticSink* s) noexcept : sink(s) {
        if (sink && sink->callback) {
            raw.callback = &DiagBridge::thunk;
            raw.userdata = const_cast<DiagnosticSink*>(sink);
        }
    }

    [[nodiscard]] const OgmrDiagnosticSink* ptr() const noexcept {
        return (sink && sink->callback) ? &raw : nullptr;
    }

    static void thunk(
        OgmrDiagnosticSeverity severity,
        OgmrStatus status,
        OgmrStringView path,
        OgmrStringView message,
        void* userdata
    ) {
        const auto* s = static_cast<const DiagnosticSink*>(userdata);
        if (!s || !s->callback) return;
        Diagnostic d{
            static_cast<DiagnosticSeverity>(severity),
            fromRawStatus(status),
            fromRawString(path),
            fromRawString(message),
        };
        s->callback(d, s->userdata);
    }
};

inline OgmrBool appendStringWriteThunk(const uint8_t* data, size_t size, void* userdata) {
    auto* out = static_cast<std::string*>(userdata);
    out->append(reinterpret_cast<const char*>(data), size);
    return OGMR_TRUE;
}

template <class WriteFn>
OgmrBool streamWriteThunk(const uint8_t* data, size_t size, void* userdata) {
    auto* fn = static_cast<WriteFn*>(userdata);
    BytesView chunk(reinterpret_cast<const std::byte*>(data), size);
    if constexpr (std::is_convertible_v<std::invoke_result_t<WriteFn&, BytesView>, bool>) {
        return (*fn)(chunk) ? OGMR_TRUE : OGMR_FALSE;
    } else {
        (*fn)(chunk);
        return OGMR_TRUE;
    }
}

} // namespace detail

/** Query protocol identifiers and structural bounds from the loaded OGMR library. */
[[nodiscard]] inline SpecInfo specInfo() noexcept {
    OgmrSpecInfo raw{};
    ::ogmrGetSpecInfo(&raw);
    return SpecInfo{
        raw.abiVersion,
        detail::fromRawString(raw.format),
        detail::fromRawString(raw.lexiconFormat),
        detail::fromRawString(raw.bridgeFormat),
        raw.spellDrivers,
        raw.spellLeaves,
        raw.spellNodes,
        raw.channels,
        raw.aspects,
        raw.scopeParams,
        raw.maxMacroParams,
        raw.maxMacroNesting,
    };
}

/** Query default SafetyLimits from the loaded OGMR library. */
[[nodiscard]] inline SafetyLimits defaultSafetyLimits() noexcept {
    OgmrSafetyLimits raw{};
    ::ogmrGetDefaultSafetyLimits(&raw);
    return SafetyLimits{
        raw.maxBudget,
        raw.maxCarriers,
        raw.maxActivationsPerTick,
        raw.maxDeliveriesPerTick,
        raw.maxProcesses,
        raw.maxDuration,
        raw.maxTickDt,
    };
}

/* ============================================================================================
 * 6. Non-Owning Callback Sinks & World Adapter Concept
 * ============================================================================================ */

class LocusSink {
public:
    constexpr explicit LocusSink(OgmrLocusSink raw = nullptr) noexcept : handle_(raw) {}

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrLocusSink raw() const noexcept { return handle_; }

    void write(BytesView locus) const noexcept {
        ::ogmrLocusSinkWrite(handle_, detail::toRawBytes(locus));
    }

    template <class T>
        requires std::is_trivially_copyable_v<T>
    void writePod(const T& value) const noexcept {
        write(asBytes(value));
    }

private:
    OgmrLocusSink handle_ = nullptr;
};

class CarrierSink {
public:
    constexpr explicit CarrierSink(OgmrCarrierSink raw = nullptr) noexcept : handle_(raw) {}

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrCarrierSink raw() const noexcept { return handle_; }

    void setLocus(BytesView locus) const noexcept {
        ::ogmrCarrierSinkSetLocus(handle_, detail::toRawBytes(locus));
    }

    template <class T>
        requires std::is_trivially_copyable_v<T>
    void setLocusPod(const T& value) const noexcept {
        setLocus(asBytes(value));
    }

    void addContact(BytesView contactLocus, std::string_view detail = {}) const noexcept {
        ::ogmrCarrierSinkAddContact(
            handle_,
            detail::toRawBytes(contactLocus),
            detail::toRawString(detail)
        );
    }

    template <class T>
        requires std::is_trivially_copyable_v<T>
    void addContactPod(const T& value, std::string_view detail = {}) const noexcept {
        addContact(asBytes(value), detail);
    }

    void setStopped(bool stopped) const noexcept {
        ::ogmrCarrierSinkSetStopped(handle_, stopped ? OGMR_TRUE : OGMR_FALSE);
    }

private:
    OgmrCarrierSink handle_ = nullptr;
};

/**
 * Concept satisfied by any host world type suitable for `Registry::createAdapter<WorldT>`.
 *
 * Required methods:
 *   Receipt deliver(const Delivery&);
 *   double  sense(const SenseQuery&);
 *
 * Optional methods (auto-detected at compile time):
 *   ModifierResult      applyModifier(const ModifierApplication&);  // paired with revokeModifier
 *   void                moveModifier(ModifierHandle, BytesView);    // requires apply/revoke
 *   void                revokeModifier(ModifierHandle);             // paired with applyModifier
 *   CarrierLaunchResult launchCarrier(const CarrierLaunch&);        // triplet with track/release
 *   bool                trackCarrier(CarrierHandle, CarrierSink);   // triplet with launch/release
 *   void                releaseCarrier(CarrierHandle);              // triplet with launch/track
 *   bool                mergeLoci(std::span<const LocusMergeEntry>, LocusSink);
 *   bool                evolveLocus(const LocusEvolveQuery&, LocusSink);
 *   void                onEvent(const Event&);
 */
template <class WorldT>
concept AdapterWorld = requires(WorldT& w, const Delivery& d, const SenseQuery& q) {
    { w.deliver(d) } -> std::convertible_to<Receipt>;
    { w.sense(q) } -> std::convertible_to<double>;
};

template <AdapterWorld WorldT>
struct AdapterDescriptor {
    WorldCapabilities capabilities{};
    SafetyLimits limits{};
    WorldT* defaultWorld = nullptr;
};

namespace detail {

template <class W>
concept HasApplyModifier = requires(W& w, const ModifierApplication& a) {
    { w.applyModifier(a) } -> std::convertible_to<ModifierResult>;
};
template <class W>
concept HasMoveModifier = requires(W& w, ModifierHandle h, BytesView l) {
    w.moveModifier(h, l);
};
template <class W>
concept HasRevokeModifier = requires(W& w, ModifierHandle h) {
    w.revokeModifier(h);
};
template <class W>
concept HasLaunchCarrier = requires(W& w, const CarrierLaunch& l) {
    { w.launchCarrier(l) } -> std::convertible_to<CarrierLaunchResult>;
};
template <class W>
concept HasTrackCarrier = requires(W& w, CarrierHandle h, CarrierSink s) {
    { w.trackCarrier(h, s) } -> std::convertible_to<bool>;
};
template <class W>
concept HasReleaseCarrier = requires(W& w, CarrierHandle h) {
    w.releaseCarrier(h);
};
template <class W>
concept HasMergeLoci = requires(W& w, std::span<const LocusMergeEntry> e, LocusSink o) {
    { w.mergeLoci(e, o) } -> std::convertible_to<bool>;
};
template <class W>
concept HasEvolveLocus = requires(W& w, const LocusEvolveQuery& q, LocusSink o) {
    { w.evolveLocus(q, o) } -> std::convertible_to<bool>;
};
template <class W>
concept HasOnEvent = requires(W& w, const Event& e) {
    w.onEvent(e);
};

template <AdapterWorld WorldT>
struct WorldTrampolines {
    static OgmrReceipt deliver(void* ud, const OgmrDelivery* raw) {
        if (!ud || !raw) return OgmrReceipt{0.0};
        SmallBuf<ResolvedAspect> aspectBuf;
        Delivery d{
            raw->conceptId,
            raw->amount,
            fromRawBytes(raw->locus),
            fromRawScopeUse(raw->scope),
            aspectBuf.fill(raw->aspects, raw->aspectCount, fromRawAspect),
            raw->progress,
            raw->elapsed,
            raw->source,
        };
        Receipt rc = static_cast<WorldT*>(ud)->deliver(d);
        return OgmrReceipt{rc.absorbed};
    }

    static double sense(void* ud, const OgmrSenseQuery* raw) {
        if (!ud || !raw) return 0.0;
        SmallBuf<ResolvedAspect> aspectBuf;
        SenseQuery q{
            raw->conceptId,
            fromRawBytes(raw->locus),
            fromRawScopeUse(raw->scope),
            aspectBuf.fill(raw->aspects, raw->aspectCount, fromRawAspect),
            raw->elapsed,
            raw->source,
        };
        return static_cast<WorldT*>(ud)->sense(q);
    }

    static OgmrModifierResult applyModifier(void* ud, const OgmrModifierApplication* raw)
        requires HasApplyModifier<WorldT>
    {
        if (!ud || !raw) return OGMR_MODIFIER_REJECTED;
        ModifierApplication app{
            raw->conceptId,
            raw->value,
            raw->strength,
            fromRawBytes(raw->locus),
            fromRawScopeUse(raw->scope),
            raw->source,
        };
        ModifierResult res = static_cast<WorldT*>(ud)->applyModifier(app);
        return OgmrModifierResult{res.accepted ? OGMR_TRUE : OGMR_FALSE, res.handle, res.costScale};
    }

    static void moveModifier(void* ud, OgmrModifierHandle handle, OgmrBytesView locus)
        requires HasMoveModifier<WorldT>
    {
        if (!ud) return;
        static_cast<WorldT*>(ud)->moveModifier(handle, fromRawBytes(locus));
    }

    static void revokeModifier(void* ud, OgmrModifierHandle handle)
        requires HasRevokeModifier<WorldT>
    {
        if (!ud) return;
        static_cast<WorldT*>(ud)->revokeModifier(handle);
    }

    static OgmrCarrierLaunchResult launchCarrier(void* ud, const OgmrCarrierLaunch* raw)
        requires HasLaunchCarrier<WorldT>
    {
        if (!ud || !raw) return OGMR_CARRIER_REJECTED;
        SmallBuf<ResolvedAspect> modBuf;
        CarrierLaunch launch{
            fromRawBytes(raw->locus),
            raw->index,
            raw->count,
            fromRawScopeUse(raw->scope),
            modBuf.fill(raw->modifiers, raw->modifierCount, fromRawAspect),
            raw->source,
        };
        CarrierLaunchResult res = static_cast<WorldT*>(ud)->launchCarrier(launch);
        return OgmrCarrierLaunchResult{res.accepted ? OGMR_TRUE : OGMR_FALSE, res.handle};
    }

    static OgmrBool trackCarrier(void* ud, OgmrCarrierHandle handle, OgmrCarrierSink sink)
        requires HasTrackCarrier<WorldT>
    {
        if (!ud) return OGMR_FALSE;
        return static_cast<WorldT*>(ud)->trackCarrier(handle, CarrierSink(sink)) ? OGMR_TRUE : OGMR_FALSE;
    }

    static void releaseCarrier(void* ud, OgmrCarrierHandle handle)
        requires HasReleaseCarrier<WorldT>
    {
        if (!ud) return;
        static_cast<WorldT*>(ud)->releaseCarrier(handle);
    }

    static OgmrBool mergeLoci(
        void* ud,
        const OgmrLocusMergeEntry* entries,
        size_t entryCount,
        OgmrLocusSink outLocus
    )
        requires HasMergeLoci<WorldT>
    {
        if (!ud) return OGMR_FALSE;
        SmallBuf<LocusMergeEntry> entryBuf;
        auto span = entryBuf.fill(entries, entryCount, [](const OgmrLocusMergeEntry& e) noexcept {
            return LocusMergeEntry{fromRawBytes(e.locus), e.weight};
        });
        return static_cast<WorldT*>(ud)->mergeLoci(span, LocusSink(outLocus)) ? OGMR_TRUE : OGMR_FALSE;
    }

    static OgmrBool evolveLocus(
        void* ud,
        const OgmrLocusEvolveQuery* raw,
        OgmrLocusSink outLocus
    )
        requires HasEvolveLocus<WorldT>
    {
        if (!ud || !raw) return OGMR_FALSE;
        SmallBuf<ResolvedAspect> aspectBuf;
        LocusEvolveQuery q{
            fromRawBytes(raw->locus),
            aspectBuf.fill(raw->aspects, raw->aspectCount, fromRawAspect),
            raw->elapsed,
        };
        return static_cast<WorldT*>(ud)->evolveLocus(q, LocusSink(outLocus)) ? OGMR_TRUE : OGMR_FALSE;
    }

    static void onEvent(void* ud, const OgmrEvent* raw)
        requires HasOnEvent<WorldT>
    {
        if (!ud || !raw) return;
        Event ev{
            raw->runId,
            raw->time,
            static_cast<EventType>(raw->type),
            raw->instanceIndex,
            raw->nodeIndex,
            raw->processId,
            static_cast<Role>(raw->role),
            fromRawBytes(raw->locus),
            raw->flux,
            raw->fromInstance,
            raw->fromPort,
            fromRawString(raw->detail),
        };
        static_cast<WorldT*>(ud)->onEvent(ev);
    }

    [[nodiscard]] static constexpr OgmrAdapterVTable buildVTable() noexcept {
        static_assert(
            HasApplyModifier<WorldT> == HasRevokeModifier<WorldT>,
            "AdapterWorld must implement both applyModifier and revokeModifier, or neither"
        );
        static_assert(
            !HasMoveModifier<WorldT> || HasApplyModifier<WorldT>,
            "AdapterWorld::moveModifier requires applyModifier and revokeModifier"
        );
        static_assert(
            (HasLaunchCarrier<WorldT> == HasTrackCarrier<WorldT>) &&
            (HasTrackCarrier<WorldT> == HasReleaseCarrier<WorldT>),
            "AdapterWorld must implement all three of launchCarrier, trackCarrier, and releaseCarrier, or none"
        );

        OgmrAdapterVTable vt = OGMR_ADAPTER_VTABLE_INIT;
        vt.deliver = &deliver;
        vt.sense   = &sense;

        if constexpr (HasApplyModifier<WorldT>)  vt.applyModifier  = &applyModifier;
        if constexpr (HasMoveModifier<WorldT>)   vt.moveModifier   = &moveModifier;
        if constexpr (HasRevokeModifier<WorldT>) vt.revokeModifier = &revokeModifier;
        if constexpr (HasLaunchCarrier<WorldT>)  vt.launchCarrier  = &launchCarrier;
        if constexpr (HasTrackCarrier<WorldT>)   vt.trackCarrier   = &trackCarrier;
        if constexpr (HasReleaseCarrier<WorldT>) vt.releaseCarrier = &releaseCarrier;
        if constexpr (HasMergeLoci<WorldT>)      vt.mergeLoci      = &mergeLoci;
        if constexpr (HasEvolveLocus<WorldT>)    vt.evolveLocus    = &evolveLocus;
        if constexpr (HasOnEvent<WorldT>)        vt.onEvent        = &onEvent;

        return vt;
    }
};

} // namespace detail

/* ============================================================================================
 * 7. RAII Handle Hierarchy
 * ============================================================================================ */

/* ---- 7.1 Lexicon & Bridge ----------------------------------------------------------------- */

class Lexicon {
public:
    constexpr Lexicon() noexcept = default;
    ~Lexicon() noexcept { reset(); }

    Lexicon(const Lexicon& other) noexcept : handle_(other.handle_) {
        if (handle_) ::ogmrLexiconAddRef(handle_);
    }
    Lexicon& operator=(const Lexicon& other) noexcept {
        if (this != &other) {
            if (other.handle_) ::ogmrLexiconAddRef(other.handle_);
            if (handle_) ::ogmrLexiconRelease(handle_);
            handle_ = other.handle_;
        }
        return *this;
    }

    constexpr Lexicon(Lexicon&& other) noexcept : handle_(std::exchange(other.handle_, nullptr)) {}
    Lexicon& operator=(Lexicon&& other) noexcept {
        if (this != &other) {
            reset();
            handle_ = std::exchange(other.handle_, nullptr);
        }
        return *this;
    }

    [[nodiscard]] static constexpr Lexicon adopt(OgmrLexicon raw) noexcept { return Lexicon(raw); }
    [[nodiscard]] static Lexicon retain(OgmrLexicon raw) noexcept {
        if (raw) ::ogmrLexiconAddRef(raw);
        return Lexicon(raw);
    }

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr bool valid() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrLexicon raw() const noexcept { return handle_; }
    [[nodiscard]] constexpr OgmrLexicon detach() noexcept { return std::exchange(handle_, nullptr); }

    void reset() noexcept {
        if (handle_) {
            ::ogmrLexiconRelease(handle_);
            handle_ = nullptr;
        }
    }

    friend constexpr bool operator==(const Lexicon&, const Lexicon&) noexcept = default;
    friend constexpr void swap(Lexicon& a, Lexicon& b) noexcept { std::swap(a.handle_, b.handle_); }

private:
    constexpr explicit Lexicon(OgmrLexicon raw) noexcept : handle_(raw) {}
    OgmrLexicon handle_ = nullptr;
};

class Bridge {
public:
    constexpr Bridge() noexcept = default;
    ~Bridge() noexcept { reset(); }

    Bridge(const Bridge& other) noexcept : handle_(other.handle_) {
        if (handle_) ::ogmrBridgeAddRef(handle_);
    }
    Bridge& operator=(const Bridge& other) noexcept {
        if (this != &other) {
            if (other.handle_) ::ogmrBridgeAddRef(other.handle_);
            if (handle_) ::ogmrBridgeRelease(handle_);
            handle_ = other.handle_;
        }
        return *this;
    }

    constexpr Bridge(Bridge&& other) noexcept : handle_(std::exchange(other.handle_, nullptr)) {}
    Bridge& operator=(Bridge&& other) noexcept {
        if (this != &other) {
            reset();
            handle_ = std::exchange(other.handle_, nullptr);
        }
        return *this;
    }

    [[nodiscard]] static constexpr Bridge adopt(OgmrBridge raw) noexcept { return Bridge(raw); }
    [[nodiscard]] static Bridge retain(OgmrBridge raw) noexcept {
        if (raw) ::ogmrBridgeAddRef(raw);
        return Bridge(raw);
    }

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr bool valid() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrBridge raw() const noexcept { return handle_; }
    [[nodiscard]] constexpr OgmrBridge detach() noexcept { return std::exchange(handle_, nullptr); }

    void reset() noexcept {
        if (handle_) {
            ::ogmrBridgeRelease(handle_);
            handle_ = nullptr;
        }
    }

    friend constexpr bool operator==(const Bridge&, const Bridge&) noexcept = default;
    friend constexpr void swap(Bridge& a, Bridge& b) noexcept { std::swap(a.handle_, b.handle_); }

private:
    constexpr explicit Bridge(OgmrBridge raw) noexcept : handle_(raw) {}
    OgmrBridge handle_ = nullptr;
};

/* ---- 7.2 Spell ---------------------------------------------------------------------------- */

class Spell {
public:
    constexpr Spell() noexcept = default;
    ~Spell() noexcept { reset(); }

    Spell(const Spell& other) noexcept : handle_(other.handle_) {
        if (handle_) ::ogmrSpellAddRef(handle_);
    }
    Spell& operator=(const Spell& other) noexcept {
        if (this != &other) {
            if (other.handle_) ::ogmrSpellAddRef(other.handle_);
            if (handle_) ::ogmrSpellRelease(handle_);
            handle_ = other.handle_;
        }
        return *this;
    }

    constexpr Spell(Spell&& other) noexcept : handle_(std::exchange(other.handle_, nullptr)) {}
    Spell& operator=(Spell&& other) noexcept {
        if (this != &other) {
            reset();
            handle_ = std::exchange(other.handle_, nullptr);
        }
        return *this;
    }

    [[nodiscard]] static constexpr Spell adopt(OgmrSpell raw) noexcept { return Spell(raw); }
    [[nodiscard]] static Spell retain(OgmrSpell raw) noexcept {
        if (raw) ::ogmrSpellAddRef(raw);
        return Spell(raw);
    }

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr bool valid() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrSpell raw() const noexcept { return handle_; }
    [[nodiscard]] constexpr OgmrSpell detach() noexcept { return std::exchange(handle_, nullptr); }

    void reset() noexcept {
        if (handle_) {
            ::ogmrSpellRelease(handle_);
            handle_ = nullptr;
        }
    }

    [[nodiscard]] Hash hash() const noexcept {
        OgmrHash raw{};
        ::ogmrSpellGetHash(handle_, &raw);
        return Hash::fromRaw(raw);
    }

    [[nodiscard]] std::expected<std::string, Status> exportCanonicalJson() const {
        std::string out;
        OgmrStatus st = ::ogmrSpellExportCanonicalJson(handle_, &detail::appendStringWriteThunk, &out);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return out;
    }

    template <class WriteFn>
        requires std::invocable<WriteFn&, BytesView>
    [[nodiscard]] Status exportCanonicalJson(WriteFn&& writer) const {
        using Fn = std::remove_reference_t<WriteFn>;
        return detail::fromRawStatus(
            ::ogmrSpellExportCanonicalJson(
                handle_,
                &detail::streamWriteThunk<Fn>,
                const_cast<void*>(static_cast<const void*>(std::addressof(writer)))
            )
        );
    }

    friend constexpr bool operator==(const Spell&, const Spell&) noexcept = default;
    friend constexpr void swap(Spell& a, Spell& b) noexcept { std::swap(a.handle_, b.handle_); }

private:
    constexpr explicit Spell(OgmrSpell raw) noexcept : handle_(raw) {}
    OgmrSpell handle_ = nullptr;
};

/* ---- 7.3 Magic ---------------------------------------------------------------------------- */

class Magic {
public:
    constexpr Magic() noexcept = default;
    ~Magic() noexcept { reset(); }

    Magic(const Magic& other) noexcept : handle_(other.handle_) {
        if (handle_) ::ogmrMagicAddRef(handle_);
    }
    Magic& operator=(const Magic& other) noexcept {
        if (this != &other) {
            if (other.handle_) ::ogmrMagicAddRef(other.handle_);
            if (handle_) ::ogmrMagicRelease(handle_);
            handle_ = other.handle_;
        }
        return *this;
    }

    constexpr Magic(Magic&& other) noexcept : handle_(std::exchange(other.handle_, nullptr)) {}
    Magic& operator=(Magic&& other) noexcept {
        if (this != &other) {
            reset();
            handle_ = std::exchange(other.handle_, nullptr);
        }
        return *this;
    }

    [[nodiscard]] static constexpr Magic adopt(OgmrMagic raw) noexcept { return Magic(raw); }
    [[nodiscard]] static Magic retain(OgmrMagic raw) noexcept {
        if (raw) ::ogmrMagicAddRef(raw);
        return Magic(raw);
    }

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr bool valid() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrMagic raw() const noexcept { return handle_; }
    [[nodiscard]] constexpr OgmrMagic detach() noexcept { return std::exchange(handle_, nullptr); }

    void reset() noexcept {
        if (handle_) {
            ::ogmrMagicRelease(handle_);
            handle_ = nullptr;
        }
    }

    [[nodiscard]] Hash hash() const noexcept {
        OgmrHash raw{};
        ::ogmrMagicGetHash(handle_, &raw);
        return Hash::fromRaw(raw);
    }

    [[nodiscard]] Status verifyPins(
        const Registry& registry,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept;

    [[nodiscard]] std::expected<std::string, Status> exportCanonicalJson() const {
        std::string out;
        OgmrStatus st = ::ogmrMagicExportCanonicalJson(handle_, &detail::appendStringWriteThunk, &out);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return out;
    }

    template <class WriteFn>
        requires std::invocable<WriteFn&, BytesView>
    [[nodiscard]] Status exportCanonicalJson(WriteFn&& writer) const {
        using Fn = std::remove_reference_t<WriteFn>;
        return detail::fromRawStatus(
            ::ogmrMagicExportCanonicalJson(
                handle_,
                &detail::streamWriteThunk<Fn>,
                const_cast<void*>(static_cast<const void*>(std::addressof(writer)))
            )
        );
    }

    friend constexpr bool operator==(const Magic&, const Magic&) noexcept = default;
    friend constexpr void swap(Magic& a, Magic& b) noexcept { std::swap(a.handle_, b.handle_); }

private:
    constexpr explicit Magic(OgmrMagic raw) noexcept : handle_(raw) {}
    OgmrMagic handle_ = nullptr;
};

/* ---- 7.4 Run (Single-Owner Move-Only Per-Cast Handle) ------------------------------------- */

class Run {
public:
    constexpr Run() noexcept = default;
    ~Run() noexcept { reset(); }

    Run(const Run&) = delete;
    Run& operator=(const Run&) = delete;

    constexpr Run(Run&& other) noexcept : handle_(std::exchange(other.handle_, nullptr)) {}
    Run& operator=(Run&& other) noexcept {
        if (this != &other) {
            reset();
            handle_ = std::exchange(other.handle_, nullptr);
        }
        return *this;
    }

    [[nodiscard]] static constexpr Run adopt(OgmrRun raw) noexcept { return Run(raw); }

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr bool valid() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrRun raw() const noexcept { return handle_; }
    [[nodiscard]] constexpr OgmrRun detach() noexcept { return std::exchange(handle_, nullptr); }

    void reset() noexcept {
        if (handle_) {
            ::ogmrRunRelease(handle_);
            handle_ = nullptr;
        }
    }

    [[nodiscard]] Status tick(double dt, void* execUserdata = nullptr) noexcept {
        return detail::fromRawStatus(::ogmrRunTick(handle_, dt, execUserdata));
    }

    [[nodiscard]] Status cancel(void* execUserdata = nullptr) noexcept {
        return detail::fromRawStatus(::ogmrRunCancel(handle_, execUserdata));
    }

    [[nodiscard]] bool isDone() const noexcept {
        return ::ogmrRunIsDone(handle_) != OGMR_FALSE;
    }

    friend constexpr void swap(Run& a, Run& b) noexcept { std::swap(a.handle_, b.handle_); }

private:
    constexpr explicit Run(OgmrRun raw) noexcept : handle_(raw) {}
    OgmrRun handle_ = nullptr;
};

/* ---- 7.5 Adapter -------------------------------------------------------------------------- */

class Adapter {
public:
    constexpr Adapter() noexcept = default;
    ~Adapter() noexcept { reset(); }

    Adapter(const Adapter& other) noexcept : handle_(other.handle_) {
        if (handle_) ::ogmrAdapterAddRef(handle_);
    }
    Adapter& operator=(const Adapter& other) noexcept {
        if (this != &other) {
            if (other.handle_) ::ogmrAdapterAddRef(other.handle_);
            if (handle_) ::ogmrAdapterRelease(handle_);
            handle_ = other.handle_;
        }
        return *this;
    }

    constexpr Adapter(Adapter&& other) noexcept : handle_(std::exchange(other.handle_, nullptr)) {}
    Adapter& operator=(Adapter&& other) noexcept {
        if (this != &other) {
            reset();
            handle_ = std::exchange(other.handle_, nullptr);
        }
        return *this;
    }

    [[nodiscard]] static constexpr Adapter adopt(OgmrAdapter raw) noexcept { return Adapter(raw); }
    [[nodiscard]] static Adapter retain(OgmrAdapter raw) noexcept {
        if (raw) ::ogmrAdapterAddRef(raw);
        return Adapter(raw);
    }

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr bool valid() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrAdapter raw() const noexcept { return handle_; }
    [[nodiscard]] constexpr OgmrAdapter detach() noexcept { return std::exchange(handle_, nullptr); }

    void reset() noexcept {
        if (handle_) {
            ::ogmrAdapterRelease(handle_);
            handle_ = nullptr;
        }
    }

    /**
     * Synchronously verify pins and execute `t = 0`.
     * Returns an empty `Run` (`!run`) if the cast completed synchronously at `t = 0`.
     */
    [[nodiscard]] std::expected<Run, Status> perform(
        const Magic& magic,
        const PerformDescriptor& descriptor,
        void* execUserdata = nullptr,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        OgmrPerformDescriptor rawDesc{
            detail::toRawBytes(descriptor.locus),
            descriptor.budget,
            descriptor.source,
            descriptor.runId,
        };
        detail::DiagBridge diag(diagnostics);
        OgmrRun rawRun = nullptr;
        OgmrStatus st = ::ogmrPerform(handle_, magic.raw(), &rawDesc, execUserdata, diag.ptr(), &rawRun);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Run::adopt(rawRun);
    }

    friend constexpr bool operator==(const Adapter&, const Adapter&) noexcept = default;
    friend constexpr void swap(Adapter& a, Adapter& b) noexcept { std::swap(a.handle_, b.handle_); }

private:
    constexpr explicit Adapter(OgmrAdapter raw) noexcept : handle_(raw) {}
    OgmrAdapter handle_ = nullptr;
};

/* ---- 7.6 Registry ------------------------------------------------------------------------- */

class Registry {
public:
    constexpr Registry() noexcept = default;
    ~Registry() noexcept { reset(); }

    Registry(const Registry& other) noexcept : handle_(other.handle_) {
        if (handle_) ::ogmrRegistryAddRef(handle_);
    }
    Registry& operator=(const Registry& other) noexcept {
        if (this != &other) {
            if (other.handle_) ::ogmrRegistryAddRef(other.handle_);
            if (handle_) ::ogmrRegistryRelease(handle_);
            handle_ = other.handle_;
        }
        return *this;
    }

    constexpr Registry(Registry&& other) noexcept : handle_(std::exchange(other.handle_, nullptr)) {}
    Registry& operator=(Registry&& other) noexcept {
        if (this != &other) {
            reset();
            handle_ = std::exchange(other.handle_, nullptr);
        }
        return *this;
    }

    [[nodiscard]] static constexpr Registry adopt(OgmrRegistry raw) noexcept { return Registry(raw); }
    [[nodiscard]] static Registry retain(OgmrRegistry raw) noexcept {
        if (raw) ::ogmrRegistryAddRef(raw);
        return Registry(raw);
    }

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr bool valid() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrRegistry raw() const noexcept { return handle_; }
    [[nodiscard]] constexpr OgmrRegistry detach() noexcept { return std::exchange(handle_, nullptr); }

    void reset() noexcept {
        if (handle_) {
            ::ogmrRegistryRelease(handle_);
            handle_ = nullptr;
        }
    }

    [[nodiscard]] std::optional<ConceptId> findConcept(std::string_view conceptRef) const noexcept {
        OgmrConceptId id = ::ogmrRegistryFindConcept(handle_, detail::toRawString(conceptRef));
        if (id == OGMR_CONCEPT_ID_INVALID) return std::nullopt;
        return id;
    }

    [[nodiscard]] std::expected<Hash, Status> lexiconHash(std::string_view lexiconId) const noexcept {
        OgmrHash raw{};
        OgmrStatus st = ::ogmrRegistryGetLexiconHash(handle_, detail::toRawString(lexiconId), &raw);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Hash::fromRaw(raw);
    }

    /* Standalone strict validation */

    [[nodiscard]] Status validateLexiconJson(
        std::string_view json,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        return detail::fromRawStatus(
            ::ogmrRegistryValidateLexiconJson(handle_, detail::toRawString(json), diag.ptr())
        );
    }

    [[nodiscard]] Status validateBridgeJson(
        std::string_view json,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        return detail::fromRawStatus(
            ::ogmrRegistryValidateBridgeJson(handle_, detail::toRawString(json), diag.ptr())
        );
    }

    [[nodiscard]] Status validateSpellJson(
        std::string_view lexiconId,
        std::string_view json,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        return detail::fromRawStatus(
            ::ogmrRegistryValidateSpellJson(
                handle_,
                detail::toRawString(lexiconId),
                detail::toRawString(json),
                diag.ptr()
            )
        );
    }

    [[nodiscard]] Status validateMagicJson(
        std::string_view json,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        return detail::fromRawStatus(
            ::ogmrRegistryValidateMagicJson(handle_, detail::toRawString(json), diag.ptr())
        );
    }

    /* Spell creation */

    [[nodiscard]] std::expected<Spell, Status> createSpell(
        const SpellDescriptor& descriptor,
        const DiagnosticSink* diagnostics = nullptr
    ) const {
        size_t totalChannels = 0;
        size_t totalScopes = 0;
        for (const auto& node : descriptor.nodes) {
            std::visit([&](const auto& n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, EmitNodeDesc>) {
                    totalChannels += n.channels.size() + n.aspects.size();
                    if (n.scope) ++totalScopes;
                } else if constexpr (std::is_same_v<T, ModulateNodeDesc>) {
                    totalChannels += n.channels.size();
                    if (n.scope) ++totalScopes;
                } else if constexpr (std::is_same_v<T, PropagateNodeDesc>) {
                    totalChannels += n.modifiers.size();
                    if (n.scope) ++totalScopes;
                } else if constexpr (std::is_same_v<T, GateNodeDesc>) {
                    totalChannels += n.aspects.size();
                    if (n.scope) ++totalScopes;
                }
            }, node.data);
        }

        std::vector<OgmrChannelDesc> rawChannels;
        rawChannels.reserve(totalChannels);
        std::vector<OgmrScopeUse> rawScopes;
        rawScopes.reserve(totalScopes);

        auto pushChannels = [&](std::span<const ChannelDesc> chs) -> const OgmrChannelDesc* {
            if (chs.empty()) return nullptr;
            const size_t base = rawChannels.size();
            for (const auto& c : chs) {
                rawChannels.push_back(OgmrChannelDesc{c.conceptId, c.weight, c.value});
            }
            return rawChannels.data() + base;
        };
        auto pushScope = [&](const std::optional<ScopeUse>& sc) -> const OgmrScopeUse* {
            if (!sc) return nullptr;
            rawScopes.push_back(detail::toRawScopeUse(*sc));
            return &rawScopes.back();
        };

        std::vector<OgmrFlowNodeDesc> rawNodes;
        rawNodes.reserve(descriptor.nodes.size());
        for (const auto& node : descriptor.nodes) {
            OgmrFlowNodeDesc rn{};
            rn.role  = static_cast<OgmrRole>(node.role());
            rn.onset = node.onset;
            std::visit([&](const auto& n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, EmitNodeDesc>) {
                    rn.data.emit.duration     = n.duration;
                    rn.data.emit.scope        = pushScope(n.scope);
                    rn.data.emit.channels     = pushChannels(n.channels);
                    rn.data.emit.channelCount = n.channels.size();
                    rn.data.emit.aspects      = pushChannels(n.aspects);
                    rn.data.emit.aspectCount  = n.aspects.size();
                } else if constexpr (std::is_same_v<T, ModulateNodeDesc>) {
                    rn.data.modulate.duration     = n.duration;
                    rn.data.modulate.scope        = pushScope(n.scope);
                    rn.data.modulate.channels     = pushChannels(n.channels);
                    rn.data.modulate.channelCount = n.channels.size();
                } else if constexpr (std::is_same_v<T, PropagateNodeDesc>) {
                    rn.data.propagate.duration      = n.duration;
                    rn.data.propagate.count         = n.count;
                    rn.data.propagate.perContact    = n.perContact;
                    rn.data.propagate.scope         = pushScope(n.scope);
                    rn.data.propagate.modifiers     = pushChannels(n.modifiers);
                    rn.data.propagate.modifierCount = n.modifiers.size();
                } else if constexpr (std::is_same_v<T, GateNodeDesc>) {
                    rn.data.gate.duration    = n.duration;
                    rn.data.gate.trigger     = static_cast<OgmrGateTrigger>(n.trigger);
                    rn.data.gate.sensor      = n.sensor;
                    rn.data.gate.polarity    = n.polarity;
                    rn.data.gate.threshold   = n.threshold;
                    rn.data.gate.cooldown    = n.cooldown;
                    rn.data.gate.perFire     = n.perFire;
                    rn.data.gate.scope       = pushScope(n.scope);
                    rn.data.gate.aspects     = pushChannels(n.aspects);
                    rn.data.gate.aspectCount = n.aspects.size();
                } else if constexpr (std::is_same_v<T, PortNodeDesc>) {
                    rn.data.port.port = n.port;
                }
            }, node.data);
            rawNodes.push_back(rn);
        }

        std::vector<OgmrFlowEdgeDesc> rawEdges;
        rawEdges.reserve(descriptor.edges.size());
        for (const auto& e : descriptor.edges) {
            rawEdges.push_back(OgmrFlowEdgeDesc{
                e.from,
                static_cast<OgmrFlowEvent>(e.event),
                e.to,
                e.weight,
            });
        }

        OgmrSpellDescriptor rawDesc = OGMR_SPELL_DESCRIPTOR_INIT;
        rawDesc.lexiconId  = detail::toRawString(descriptor.lexiconId);
        rawDesc.nodes      = rawNodes.empty() ? nullptr : rawNodes.data();
        rawDesc.nodeCount  = rawNodes.size();
        rawDesc.entry      = descriptor.entry.empty() ? nullptr : descriptor.entry.data();
        rawDesc.entryCount = descriptor.entry.size();
        rawDesc.edges      = rawEdges.empty() ? nullptr : rawEdges.data();
        rawDesc.edgeCount  = rawEdges.size();

        detail::DiagBridge diag(diagnostics);
        OgmrSpell rawSpell = nullptr;
        OgmrStatus st = ::ogmrRegistryCreateSpell(handle_, &rawDesc, diag.ptr(), &rawSpell);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Spell::adopt(rawSpell);
    }

    [[nodiscard]] std::expected<Spell, Status> createSpellFromJson(
        std::string_view lexiconId,
        std::string_view json,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        OgmrSpell rawSpell = nullptr;
        OgmrStatus st = ::ogmrRegistryCreateSpellFromJson(
            handle_,
            detail::toRawString(lexiconId),
            detail::toRawString(json),
            diag.ptr(),
            &rawSpell
        );
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Spell::adopt(rawSpell);
    }

    /* Magic creation & composition */

    [[nodiscard]] std::expected<Magic, Status> createMagicFromJson(
        std::string_view json,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        OgmrMagic rawMagic = nullptr;
        OgmrStatus st = ::ogmrRegistryCreateMagicFromJson(
            handle_,
            detail::toRawString(json),
            diag.ptr(),
            &rawMagic
        );
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Magic::adopt(rawMagic);
    }

    [[nodiscard]] std::expected<Magic, Status> composeMagic(
        const MagicComposeDescriptor& descriptor,
        const DiagnosticSink* diagnostics = nullptr
    ) const {
        std::vector<OgmrSpell> rawDefs;
        rawDefs.reserve(descriptor.defs.size());
        for (const auto& sp : descriptor.defs) rawDefs.push_back(sp.raw());

        std::vector<OgmrMagicInstanceDesc> rawInstances;
        rawInstances.reserve(descriptor.instances.size());
        for (const auto& inst : descriptor.instances) {
            rawInstances.push_back(OgmrMagicInstanceDesc{
                inst.defIndex,
                inst.entryWeight,
                static_cast<OgmrJoinMode>(inst.join),
                inst.window,
            });
        }

        std::vector<OgmrMagicLinkDesc> rawLinks;
        rawLinks.reserve(descriptor.links.size());
        for (const auto& l : descriptor.links) {
            rawLinks.push_back(OgmrMagicLinkDesc{
                l.fromInstance,
                l.fromPort,
                l.toInstance,
                l.weight,
            });
        }

        OgmrMagicComposeDescriptor rawDesc = OGMR_MAGIC_COMPOSE_DESCRIPTOR_INIT;
        rawDesc.defs          = rawDefs.empty() ? nullptr : rawDefs.data();
        rawDesc.defCount      = rawDefs.size();
        rawDesc.instances     = rawInstances.empty() ? nullptr : rawInstances.data();
        rawDesc.instanceCount = rawInstances.size();
        rawDesc.links         = rawLinks.empty() ? nullptr : rawLinks.data();
        rawDesc.linkCount     = rawLinks.size();

        detail::DiagBridge diag(diagnostics);
        OgmrMagic rawMagic = nullptr;
        OgmrStatus st = ::ogmrRegistryComposeMagic(handle_, &rawDesc, diag.ptr(), &rawMagic);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Magic::adopt(rawMagic);
    }

    /* Adapter creation (compile-time typed WorldT + raw C interop) */

    template <AdapterWorld WorldT>
    [[nodiscard]] std::expected<Adapter, Status> createAdapter(
        const AdapterDescriptor<WorldT>& descriptor,
        const DiagnosticSink* diagnostics = nullptr
    ) const {
        std::vector<OgmrGroundingDesc> rawGroundings;
        rawGroundings.reserve(descriptor.capabilities.groundings.size());
        for (const auto& g : descriptor.capabilities.groundings) {
            rawGroundings.push_back(OgmrGroundingDesc{
                g.conceptId,
                static_cast<OgmrFidelity>(g.fidelity),
            });
        }

        OgmrAdapterDescriptor rawDesc = OGMR_ADAPTER_DESCRIPTOR_INIT;
        rawDesc.capabilities.groundings     = rawGroundings.empty() ? nullptr : rawGroundings.data();
        rawDesc.capabilities.groundingCount = rawGroundings.size();
        rawDesc.capabilities.senses         = descriptor.capabilities.senses.empty()
            ? nullptr : descriptor.capabilities.senses.data();
        rawDesc.capabilities.senseCount     = descriptor.capabilities.senses.size();
        rawDesc.capabilities.scopes         = descriptor.capabilities.scopes.empty()
            ? nullptr : descriptor.capabilities.scopes.data();
        rawDesc.capabilities.scopeCount     = descriptor.capabilities.scopes.size();
        rawDesc.capabilities.aspects        = descriptor.capabilities.aspects.empty()
            ? nullptr : descriptor.capabilities.aspects.data();
        rawDesc.capabilities.aspectCount    = descriptor.capabilities.aspects.size();

        rawDesc.limits.maxBudget             = descriptor.limits.maxBudget.value_or(OGMR_LIMIT_F64_DEFAULT);
        rawDesc.limits.maxCarriers           = descriptor.limits.maxCarriers.value_or(OGMR_LIMIT_U32_DEFAULT);
        rawDesc.limits.maxActivationsPerTick = descriptor.limits.maxActivationsPerTick.value_or(OGMR_LIMIT_U32_DEFAULT);
        rawDesc.limits.maxDeliveriesPerTick  = descriptor.limits.maxDeliveriesPerTick.value_or(OGMR_LIMIT_U32_DEFAULT);
        rawDesc.limits.maxProcesses          = descriptor.limits.maxProcesses.value_or(OGMR_LIMIT_U32_DEFAULT);
        rawDesc.limits.maxDuration           = descriptor.limits.maxDuration.value_or(OGMR_LIMIT_F64_DEFAULT);
        rawDesc.limits.maxTickDt             = descriptor.limits.maxTickDt.value_or(OGMR_LIMIT_F64_DEFAULT);

        rawDesc.vtable          = detail::WorldTrampolines<WorldT>::buildVTable();
        rawDesc.defaultUserdata = static_cast<void*>(descriptor.defaultWorld);

        return createAdapterRaw(rawDesc, diagnostics);
    }

    template <AdapterWorld WorldT>
    [[nodiscard]] std::expected<Adapter, Status> createAdapter(
        const WorldCapabilities& capabilities,
        const SafetyLimits& limits = {},
        WorldT* defaultWorld = nullptr,
        const DiagnosticSink* diagnostics = nullptr
    ) const {
        return createAdapter(AdapterDescriptor<WorldT>{capabilities, limits, defaultWorld}, diagnostics);
    }

    [[nodiscard]] std::expected<Adapter, Status> createAdapterRaw(
        const OgmrAdapterDescriptor& rawDescriptor,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        OgmrAdapter rawAdapter = nullptr;
        OgmrStatus st = ::ogmrRegistryCreateAdapter(handle_, &rawDescriptor, diag.ptr(), &rawAdapter);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Adapter::adopt(rawAdapter);
    }

    friend constexpr bool operator==(const Registry&, const Registry&) noexcept = default;
    friend constexpr void swap(Registry& a, Registry& b) noexcept { std::swap(a.handle_, b.handle_); }

private:
    constexpr explicit Registry(OgmrRegistry raw) noexcept : handle_(raw) {}
    OgmrRegistry handle_ = nullptr;
};

inline Status Magic::verifyPins(
    const Registry& registry,
    const DiagnosticSink* diagnostics
) const noexcept {
    detail::DiagBridge diag(diagnostics);
    return detail::fromRawStatus(::ogmrMagicVerifyPins(handle_, registry.raw(), diag.ptr()));
}

/* ---- 7.7 Context -------------------------------------------------------------------------- */

class Context {
public:
    constexpr Context() noexcept = default;
    ~Context() noexcept { reset(); }

    Context(const Context& other) noexcept : handle_(other.handle_) {
        if (handle_) ::ogmrContextAddRef(handle_);
    }
    Context& operator=(const Context& other) noexcept {
        if (this != &other) {
            if (other.handle_) ::ogmrContextAddRef(other.handle_);
            if (handle_) ::ogmrContextRelease(handle_);
            handle_ = other.handle_;
        }
        return *this;
    }

    constexpr Context(Context&& other) noexcept : handle_(std::exchange(other.handle_, nullptr)) {}
    Context& operator=(Context&& other) noexcept {
        if (this != &other) {
            reset();
            handle_ = std::exchange(other.handle_, nullptr);
        }
        return *this;
    }

    [[nodiscard]] static std::expected<Context, Status> create(
        const ContextDescriptor& descriptor = {}
    ) noexcept {
        OgmrAllocator rawAlc = OGMR_ALLOCATOR_INIT;
        OgmrContextDescriptor rawDesc = OGMR_CONTEXT_DESCRIPTOR_INIT;
        if (descriptor.allocator) {
            rawAlc.alloc    = descriptor.allocator->alloc;
            rawAlc.realloc  = descriptor.allocator->realloc;
            rawAlc.free     = descriptor.allocator->free;
            rawAlc.userdata = descriptor.allocator->userdata;
            rawDesc.allocator = &rawAlc;
        }
        OgmrContext rawCtx = nullptr;
        OgmrStatus st = ::ogmrCreateContext(&rawDesc, &rawCtx);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Context(rawCtx);
    }

    [[nodiscard]] static constexpr Context adopt(OgmrContext raw) noexcept { return Context(raw); }
    [[nodiscard]] static Context retain(OgmrContext raw) noexcept {
        if (raw) ::ogmrContextAddRef(raw);
        return Context(raw);
    }

    [[nodiscard]] constexpr explicit operator bool() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr bool valid() const noexcept { return handle_ != nullptr; }
    [[nodiscard]] constexpr OgmrContext raw() const noexcept { return handle_; }
    [[nodiscard]] constexpr OgmrContext detach() noexcept { return std::exchange(handle_, nullptr); }

    void reset() noexcept {
        if (handle_) {
            ::ogmrContextRelease(handle_);
            handle_ = nullptr;
        }
    }

    [[nodiscard]] Status validateLexiconJson(
        std::string_view json,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        return detail::fromRawStatus(
            ::ogmrContextValidateLexiconJson(handle_, detail::toRawString(json), diag.ptr())
        );
    }

    [[nodiscard]] std::expected<Lexicon, Status> createLexicon(
        const LexiconDescriptor& descriptor,
        const DiagnosticSink* diagnostics = nullptr
    ) const {
        size_t totalDegrades = 0;
        size_t totalParams = 0;
        for (const auto& c : descriptor.concepts) {
            std::visit([&](const auto& d) {
                using T = std::decay_t<decltype(d)>;
                if constexpr (std::is_same_v<T, SignalConceptDesc> || std::is_same_v<T, ModulationConceptDesc>) {
                    totalDegrades += d.degrades.size();
                } else if constexpr (std::is_same_v<T, ScopeConceptDesc>) {
                    totalParams += d.params.size();
                }
            }, c.data);
        }

        std::vector<OgmrStringView> rawExtends;
        rawExtends.reserve(descriptor.extendsIds.size());
        for (std::string_view id : descriptor.extendsIds) {
            rawExtends.push_back(detail::toRawString(id));
        }

        std::vector<OgmrDegradeDesc> rawDegrades;
        rawDegrades.reserve(totalDegrades);
        std::vector<OgmrScopeParamDesc> rawParams;
        rawParams.reserve(totalParams);

        auto pushDegrades = [&](std::span<const DegradeDesc> degs) -> const OgmrDegradeDesc* {
            if (degs.empty()) return nullptr;
            const size_t base = rawDegrades.size();
            for (const auto& d : degs) {
                rawDegrades.push_back(OgmrDegradeDesc{detail::toRawString(d.to), d.weight, d.sign});
            }
            return rawDegrades.data() + base;
        };

        std::vector<OgmrConceptDesc> rawConcepts;
        rawConcepts.reserve(descriptor.concepts.size());
        for (const auto& c : descriptor.concepts) {
            OgmrConceptDesc rc{};
            rc.name = detail::toRawString(c.name);
            rc.kind = static_cast<OgmrConceptKind>(c.kind());
            std::visit([&](const auto& d) {
                using T = std::decay_t<decltype(d)>;
                if constexpr (std::is_same_v<T, SignalConceptDesc>) {
                    rc.data.signal.cost         = d.cost;
                    rc.data.signal.isSigned     = d.isSigned ? OGMR_TRUE : OGMR_FALSE;
                    rc.data.signal.senseRange   = detail::toRawRange(d.senseRange);
                    rc.data.signal.refines      = detail::toRawRefines(d.refines);
                    rc.data.signal.degrades     = pushDegrades(d.degrades);
                    rc.data.signal.degradeCount = d.degrades.size();
                } else if constexpr (std::is_same_v<T, ModulationConceptDesc>) {
                    rc.data.modulation.algebra      = static_cast<OgmrModulationAlgebra>(d.algebra);
                    rc.data.modulation.neutral      = d.neutral;
                    rc.data.modulation.bounds[0]    = d.bounds[0];
                    rc.data.modulation.bounds[1]    = d.bounds[1];
                    rc.data.modulation.cost         = d.cost;
                    rc.data.modulation.refines      = detail::toRawRefines(d.refines);
                    rc.data.modulation.degrades     = pushDegrades(d.degrades);
                    rc.data.modulation.degradeCount = d.degrades.size();
                } else if constexpr (std::is_same_v<T, ScopeConceptDesc>) {
                    rc.data.scope.refines = detail::toRawRefines(d.refines);
                    if (!d.params.empty()) {
                        const size_t base = rawParams.size();
                        for (const auto& p : d.params) {
                            rawParams.push_back(OgmrScopeParamDesc{
                                detail::toRawString(p.name),
                                detail::toRawRangeRequired(p.range),
                            });
                        }
                        rc.data.scope.params     = rawParams.data() + base;
                        rc.data.scope.paramCount = d.params.size();
                    }
                }
            }, c.data);
            rawConcepts.push_back(rc);
        }

        OgmrLexiconDescriptor rawDesc = OGMR_LEXICON_DESCRIPTOR_INIT;
        rawDesc.id               = detail::toRawString(descriptor.id);
        rawDesc.version          = detail::toRawString(descriptor.version);
        rawDesc.extendsIds       = rawExtends.empty() ? nullptr : rawExtends.data();
        rawDesc.extendsCount     = rawExtends.size();
        rawDesc.ranges.onset     = detail::toRawRange(descriptor.ranges.onset);
        rawDesc.ranges.duration  = detail::toRawRange(descriptor.ranges.duration);
        rawDesc.ranges.cooldown  = detail::toRawRange(descriptor.ranges.cooldown);
        rawDesc.ranges.window    = detail::toRawRange(descriptor.ranges.window);
        rawDesc.ranges.count     = detail::toRawRange(descriptor.ranges.count);
        rawDesc.ranges.threshold = detail::toRawRange(descriptor.ranges.threshold);
        rawDesc.concepts         = rawConcepts.empty() ? nullptr : rawConcepts.data();
        rawDesc.conceptCount     = rawConcepts.size();

        detail::DiagBridge diag(diagnostics);
        OgmrLexicon rawLex = nullptr;
        OgmrStatus st = ::ogmrContextCreateLexicon(handle_, &rawDesc, diag.ptr(), &rawLex);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Lexicon::adopt(rawLex);
    }

    [[nodiscard]] std::expected<Lexicon, Status> createLexiconFromJson(
        std::string_view json,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        OgmrLexicon rawLex = nullptr;
        OgmrStatus st = ::ogmrContextCreateLexiconFromJson(
            handle_,
            detail::toRawString(json),
            diag.ptr(),
            &rawLex
        );
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Lexicon::adopt(rawLex);
    }

    [[nodiscard]] std::expected<Bridge, Status> createBridge(
        const BridgeDescriptor& descriptor,
        const DiagnosticSink* diagnostics = nullptr
    ) const {
        size_t totalTargets = 0;
        for (const auto& m : descriptor.mappings) totalTargets += m.targets.size();

        std::vector<OgmrDegradeDesc> rawTargets;
        rawTargets.reserve(totalTargets);

        std::vector<OgmrBridgeMappingDesc> rawMappings;
        rawMappings.reserve(descriptor.mappings.size());
        for (const auto& m : descriptor.mappings) {
            const OgmrDegradeDesc* ptr = nullptr;
            if (!m.targets.empty()) {
                const size_t base = rawTargets.size();
                for (const auto& t : m.targets) {
                    rawTargets.push_back(OgmrDegradeDesc{detail::toRawString(t.to), t.weight, t.sign});
                }
                ptr = rawTargets.data() + base;
            }
            rawMappings.push_back(OgmrBridgeMappingDesc{
                detail::toRawString(m.fromConcept),
                ptr,
                m.targets.size(),
            });
        }

        OgmrBridgeDescriptor rawDesc = OGMR_BRIDGE_DESCRIPTOR_INIT;
        rawDesc.id           = detail::toRawString(descriptor.id);
        rawDesc.fromLexicon  = detail::toRawString(descriptor.fromLexicon);
        rawDesc.toLexicon    = detail::toRawString(descriptor.toLexicon);
        rawDesc.mappings     = rawMappings.empty() ? nullptr : rawMappings.data();
        rawDesc.mappingCount = rawMappings.size();

        detail::DiagBridge diag(diagnostics);
        OgmrBridge rawBridge = nullptr;
        OgmrStatus st = ::ogmrContextCreateBridge(handle_, &rawDesc, diag.ptr(), &rawBridge);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Bridge::adopt(rawBridge);
    }

    [[nodiscard]] std::expected<Bridge, Status> createBridgeFromJson(
        std::string_view json,
        const DiagnosticSink* diagnostics = nullptr
    ) const noexcept {
        detail::DiagBridge diag(diagnostics);
        OgmrBridge rawBridge = nullptr;
        OgmrStatus st = ::ogmrContextCreateBridgeFromJson(
            handle_,
            detail::toRawString(json),
            diag.ptr(),
            &rawBridge
        );
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Bridge::adopt(rawBridge);
    }

    [[nodiscard]] std::expected<Registry, Status> createRegistry(
        const RegistryDescriptor& descriptor,
        const DiagnosticSink* diagnostics = nullptr
    ) const {
        std::vector<OgmrLexicon> rawLexicons;
        rawLexicons.reserve(descriptor.lexicons.size());
        for (const auto& l : descriptor.lexicons) rawLexicons.push_back(l.raw());

        std::vector<OgmrBridge> rawBridges;
        rawBridges.reserve(descriptor.bridges.size());
        for (const auto& b : descriptor.bridges) rawBridges.push_back(b.raw());

        OgmrRegistryDescriptor rawDesc = OGMR_REGISTRY_DESCRIPTOR_INIT;
        rawDesc.lexicons     = rawLexicons.empty() ? nullptr : rawLexicons.data();
        rawDesc.lexiconCount = rawLexicons.size();
        rawDesc.bridges      = rawBridges.empty() ? nullptr : rawBridges.data();
        rawDesc.bridgeCount  = rawBridges.size();

        detail::DiagBridge diag(diagnostics);
        OgmrRegistry rawReg = nullptr;
        OgmrStatus st = ::ogmrContextCreateRegistry(handle_, &rawDesc, diag.ptr(), &rawReg);
        if (st != OGMR_STATUS_OK) return std::unexpected(detail::fromRawStatus(st));
        return Registry::adopt(rawReg);
    }

    friend constexpr bool operator==(const Context&, const Context&) noexcept = default;
    friend constexpr void swap(Context& a, Context& b) noexcept { std::swap(a.handle_, b.handle_); }

private:
    constexpr explicit Context(OgmrContext raw) noexcept : handle_(raw) {}
    OgmrContext handle_ = nullptr;
};

/* ============================================================================================
 * 8. Compile-Time Layout & ABI Parity Assertions
 * ============================================================================================ */

static_assert(sizeof(Context)  == sizeof(OgmrContext)  && std::is_standard_layout_v<Context>);
static_assert(sizeof(Lexicon)  == sizeof(OgmrLexicon)  && std::is_standard_layout_v<Lexicon>);
static_assert(sizeof(Bridge)   == sizeof(OgmrBridge)   && std::is_standard_layout_v<Bridge>);
static_assert(sizeof(Registry) == sizeof(OgmrRegistry) && std::is_standard_layout_v<Registry>);
static_assert(sizeof(Spell)    == sizeof(OgmrSpell)    && std::is_standard_layout_v<Spell>);
static_assert(sizeof(Magic)    == sizeof(OgmrMagic)    && std::is_standard_layout_v<Magic>);
static_assert(sizeof(Adapter)  == sizeof(OgmrAdapter)  && std::is_standard_layout_v<Adapter>);
static_assert(sizeof(Run)      == sizeof(OgmrRun)      && std::is_standard_layout_v<Run>);

static_assert(std::variant_size_v<ConceptVariant> == 3);
static_assert(std::variant_size_v<FlowNodeVariant> == 6);

} // namespace ogmr

#endif /* OGMR_HPP_ */
