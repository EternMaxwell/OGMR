#pragma once

#include "json_canon.hpp"
#include "ogmr/ogmr.h"
#include "spec_constants.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace ogmr::detail {

// Pull single-source protocol & semantic constants into `ogmr::detail`.
using namespace ogmr::detail::spec;

// ---- Math helpers ---------------------------------------------------------------------------

inline double clampVal(double x, double lo, double hi) noexcept {
    if (std::isnan(x)) return lo;
    return x < lo ? lo : (x > hi ? hi : x);
}

inline double finiteOr(double x, double d) noexcept {
    return std::isfinite(x) ? x : d;
}

inline double finiteOrJson(const JsonValue* v, double d) noexcept {
    return (v && v->isNumber() && std::isfinite(v->asNumber())) ? v->asNumber() : d;
}

inline double smoothstep(double e0, double e1, double x) noexcept {
    if (e1 == e0) return x >= e1 ? 1.0 : 0.0;
    double t = clampVal((x - e0) / (e1 - e0), 0.0, 1.0);
    return t * t * (3.0 - 2.0 * t);
}

inline double joinFactor(double age, double window) noexcept {
    const double fade = kJoinFade * std::max(window, kJoinFadeMin);
    return 1.0 - smoothstep(0.0, 1.0, (age - window) / fade);
}

inline double senseStrength(double value, double threshold, int polarity) noexcept {
    const double v = finiteOr(value, 0.0);
    const double thr = finiteOr(threshold, 0.0);
    const double th = std::max(std::abs(thr), kZeroEps);
    const double t = polarity > 0
        ? (v - thr) / (th * kSenseBand)
        : (thr - v) / (th - th / (1.0 + kSenseBand));
    return smoothstep(0.0, 1.0, t);
}

inline double computeModifierValue(OgmrModulationAlgebra algebra, double neutral, double lo, double hi, double s) noexcept {
    if (algebra == OGMR_ALGEBRA_MULTIPLICATIVE) {
        return s >= 0.0 ? neutral * std::pow(hi / neutral, s) : neutral * std::pow(lo / neutral, -s);
    }
    return neutral + (s >= 0.0 ? s * (hi - neutral) : -s * (neutral - lo));
}

// ---- Ranges ---------------------------------------------------------------------------------

struct Range {
    double min = 0.0;
    double max = 1.0;
    double def = 0.0;
    bool log = false;
    std::string doc;
};

inline double clampRange(const Range& r, double v) noexcept {
    return clampVal(finiteOr(v, r.def), r.min, r.max);
}

inline double clampRangeJson(const Range& r, const JsonValue* v) noexcept {
    return clampVal(finiteOrJson(v, r.def), r.min, r.max);
}

enum class RangeKey : int {
    Onset = 0,
    Duration = 1,
    Cooldown = 2,
    Window = 3,
    Count = 4,
    Threshold = 5,
    MaxCount = 6,
};

inline constexpr std::array<std::string_view, 6> kLexiconRangeNames = {
    "onset", "duration", "cooldown", "window", "count", "threshold",
};

inline const Range& defaultRange(RangeKey k) noexcept {
    static const std::array<Range, 6> kDefaults = {{
        {0.0, 10.0, 0.0, false, {}},
        {0.0, 60.0, 0.0, false, {}},
        {0.05, 30.0, 1.0, true, {}},
        {0.0, 10.0, 1.0, false, {}},
        {1.0, 64.0, 1.0, true, {}},
        {1e-2, 1e6, 1.0, true, {}},
    }};
    return kDefaults[static_cast<size_t>(k)];
}

inline const Range& ratioPerContact() noexcept {
    static const Range r{0.01, 1.0, 1.0, true, {}};
    return r;
}

inline const Range& ratioPerFire() noexcept {
    static const Range r{0.01, 1.0, 1.0, true, {}};
    return r;
}

inline const Range& ratioStrength() noexcept {
    static const Range r{-1.0, 1.0, 0.0, false, {}};
    return r;
}

using RangeTable = std::array<Range, 6>;

inline RangeTable defaultRangeTable() {
    RangeTable t;
    for (int i = 0; i < 6; ++i) t[i] = defaultRange(static_cast<RangeKey>(i));
    return t;
}

// ---- Concept, Lexicon, Bridge AST -----------------------------------------------------------

struct Degrade {
    std::string to;
    double weight = 0.0;
    int sign = 1;
};

struct Refines {
    std::string parent;
    int sign = 1;
};

struct ConceptDecl {
    OgmrConceptKind kind = OGMR_CONCEPT_KIND_SIGNAL;
    std::string name;
    std::string doc;
    std::optional<JsonValue> meta; // preserved verbatim for exact canonical lexicon hashing

    // Signal / Modulation
    double cost = 0.0;
    bool isSigned = false;
    std::optional<Range> senseRange;
    OgmrModulationAlgebra algebra = OGMR_ALGEBRA_MULTIPLICATIVE;
    double neutral = 1.0;
    std::array<double, 2> bounds{1.0, 1.0};

    // Scope params (declaration order preserved)
    std::vector<std::pair<std::string, Range>> params;

    std::optional<Refines> refines;
    std::vector<Degrade> degrade;
};

struct MacroParamDecl {
    bool isConcept = false;
    double min = 0.0;
    double max = 0.0;
    double numDefault = 0.0;
    std::vector<OgmrConceptKind> kinds;
    std::string conceptDefault;
    std::string doc;
};

struct MacroDecl {
    std::string name;
    std::string doc;
    std::vector<std::pair<std::string, MacroParamDecl>> params; // insertion order
    JsonValue body;
};

struct LexiconData {
    std::string id;
    std::string version;
    std::vector<std::string> extends;
    std::string doc;
    std::array<std::optional<Range>, 6> ranges;
    std::vector<ConceptDecl> concepts;
    std::vector<MacroDecl> macros;
    // Raw unvalidated JsonValue kept when loaded from JSON for strict validation.
    std::optional<JsonValue> rawJson;
};

struct BridgeMapEntry {
    std::string from;
    std::vector<Degrade> to;
};

struct BridgeData {
    std::string id;
    std::string from;
    std::string to;
    std::vector<BridgeMapEntry> map;
    std::optional<JsonValue> rawJson;
};

// ---- Spell & Magic AST ----------------------------------------------------------------------

struct ScopeUseData {
    std::string conceptRef;
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_INVALID;
    // Ordered parameter entries matching ScopeDecl's canonical param order (name + value)
    std::vector<std::pair<std::string, double>> args;
};

struct ChannelData {
    std::string conceptRef;
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_INVALID;
    double weight = 0.0;
    double value = 1.0;
};

struct FlowNodeData {
    OgmrRole role = OGMR_ROLE_NULL;
    double onset = 0.0;
    double duration = 0.0;
    std::optional<ScopeUseData> scope;
    std::vector<ChannelData> channels;   // emit, modulate
    std::vector<ChannelData> aspects;    // emit, gate
    std::vector<ChannelData> modifiers;  // propagate
    double count = 1.0;                  // propagate
    double perContact = 1.0;             // propagate
    OgmrGateTrigger trigger = OGMR_GATE_TRIGGER_PERIODIC; // gate
    std::string sensorRef;               // gate (empty if null)
    OgmrConceptId sensorId = OGMR_CONCEPT_ID_INVALID;
    int polarity = 1;                    // gate
    double threshold = 1.0;              // gate
    double cooldown = 1.0;               // gate
    double perFire = 1.0;                // gate
    int port = -1;                       // port
};

struct FlowEdgeData {
    int from = 0;
    OgmrFlowEvent event = OGMR_FLOW_EVENT_START;
    int to = 0;
    double weight = 0.0;
};

struct SpellData {
    std::vector<FlowNodeData> nodes;
    std::vector<double> entry;
    std::vector<FlowEdgeData> edges;
};

struct SpellDefData {
    std::string lexicon; // empty if same as MagicData::lexicon
    SpellData spell;
};

struct MagicInstanceData {
    int spell = 0;
    OgmrJoinMode join = OGMR_JOIN_EACH;
    double window = 1.0;
};

struct LinkData {
    int fromInstance = 0;
    int fromPort = 0;
    int to = 0;
    double weight = 0.0;
};

struct MagicData {
    std::string format{kFormat};
    std::string lexicon;
    std::map<std::string, std::string> pins; // lexiconId -> 64-char sha256 hex
    std::vector<SpellDefData> defs;
    std::vector<MagicInstanceData> instances;
    std::vector<double> entry;
    std::vector<LinkData> links;
};

// ---- Helpers for names & enums --------------------------------------------------------------

inline std::string_view kindName(OgmrConceptKind k) noexcept {
    switch (k) {
        case OGMR_CONCEPT_KIND_SIGNAL: return "signal";
        case OGMR_CONCEPT_KIND_MODULATION: return "modulation";
        case OGMR_CONCEPT_KIND_SCOPE: return "scope";
        default: return "";
    }
}

inline std::optional<OgmrConceptKind> parseKind(std::string_view s) noexcept {
    if (s == "signal") return OGMR_CONCEPT_KIND_SIGNAL;
    if (s == "modulation") return OGMR_CONCEPT_KIND_MODULATION;
    if (s == "scope") return OGMR_CONCEPT_KIND_SCOPE;
    return std::nullopt;
}

inline std::string_view roleName(OgmrRole r) noexcept {
    switch (r) {
        case OGMR_ROLE_NULL: return "null";
        case OGMR_ROLE_EMIT: return "emit";
        case OGMR_ROLE_MODULATE: return "modulate";
        case OGMR_ROLE_PROPAGATE: return "propagate";
        case OGMR_ROLE_GATE: return "gate";
        case OGMR_ROLE_PORT: return "port";
        default: return "null";
    }
}

inline std::optional<OgmrRole> parseRole(std::string_view s) noexcept {
    if (s == "emit") return OGMR_ROLE_EMIT;
    if (s == "modulate") return OGMR_ROLE_MODULATE;
    if (s == "propagate") return OGMR_ROLE_PROPAGATE;
    if (s == "gate") return OGMR_ROLE_GATE;
    if (s == "port") return OGMR_ROLE_PORT;
    return std::nullopt;
}

inline bool isDriverRole(OgmrRole r) noexcept {
    return r == OGMR_ROLE_PROPAGATE || r == OGMR_ROLE_GATE;
}

inline bool isLeafRole(OgmrRole r) noexcept {
    return r == OGMR_ROLE_EMIT || r == OGMR_ROLE_MODULATE || r == OGMR_ROLE_PORT;
}

inline std::string_view eventName(OgmrFlowEvent ev) noexcept {
    switch (ev) {
        case OGMR_FLOW_EVENT_START: return "start";
        case OGMR_FLOW_EVENT_END: return "end";
        case OGMR_FLOW_EVENT_CONTACT: return "contact";
        case OGMR_FLOW_EVENT_EXPIRE: return "expire";
        default: return "start";
    }
}

inline std::optional<OgmrFlowEvent> parseFlowEvent(std::string_view s) noexcept {
    if (s == "start") return OGMR_FLOW_EVENT_START;
    if (s == "end") return OGMR_FLOW_EVENT_END;
    if (s == "contact") return OGMR_FLOW_EVENT_CONTACT;
    if (s == "expire") return OGMR_FLOW_EVENT_EXPIRE;
    return std::nullopt;
}

inline std::string qualifyRef(std::string_view lexId, std::string_view ref) {
    if (ref.find(':') != std::string_view::npos) return std::string(ref);
    std::string out;
    out.reserve(lexId.size() + 1 + ref.size());
    out.append(lexId);
    out.push_back(':');
    out.append(ref);
    return out;
}

inline bool isExactInt(double x) noexcept {
    return std::isfinite(x) && std::floor(x) == x;
}

inline bool matchIdRe(std::string_view s) noexcept {
    if (s.empty() || s[0] < 'a' || s[0] > 'z') return false;
    for (size_t i = 1; i < s.size(); ++i) {
        char c = s[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '.' || c == '-';
        if (!ok) return false;
    }
    return true;
}

inline bool matchNameRe(std::string_view s) noexcept {
    if (s.empty() || s[0] < 'a' || s[0] > 'z') return false;
    for (size_t i = 1; i < s.size(); ++i) {
        char c = s[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '-';
        if (!ok) return false;
    }
    return true;
}

inline bool matchParamRe(std::string_view s) noexcept {
    if (s.empty() || s[0] < 'a' || s[0] > 'z') return false;
    for (size_t i = 1; i < s.size(); ++i) {
        char c = s[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '-';
        if (!ok) return false;
    }
    return true;
}

} // namespace ogmr::detail
