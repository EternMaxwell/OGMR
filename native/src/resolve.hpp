#pragma once

#include "lexicon.hpp"

#include <optional>
#include <string>
#include <vector>

namespace ogmr::detail {

enum class RouteStep { Native, Descendant, Degrade, Bridge, Refines };

inline std::string_view routeStepName(RouteStep s) noexcept {
    switch (s) {
        case RouteStep::Native: return "native";
        case RouteStep::Descendant: return "descendant";
        case RouteStep::Degrade: return "degrade";
        case RouteStep::Bridge: return "bridge";
        case RouteStep::Refines: return "refines";
    }
    return "";
}

struct Route {
    std::string target;
    OgmrConceptId targetId = OGMR_CONCEPT_ID_INVALID;
    double weight = 0.0;
    int sign = 1;
    std::vector<RouteStep> steps;
};

struct Resolution {
    std::string conceptRef;
    std::vector<Route> routes;
    double efficiency = 0.0;
};

struct SenseTerm {
    std::string target;
    OgmrConceptId targetId = OGMR_CONCEPT_ID_INVALID;
    double factor = 0.0;
};

struct SenseRoute {
    std::vector<SenseTerm> terms;
};

enum class ScopeMode { Native, Descendant, Refines, Bridge, Default };

inline std::string_view scopeModeName(ScopeMode m) noexcept {
    switch (m) {
        case ScopeMode::Native: return "native";
        case ScopeMode::Descendant: return "descendant";
        case ScopeMode::Refines: return "refines";
        case ScopeMode::Bridge: return "bridge";
        case ScopeMode::Default: return "default";
    }
    return "default";
}

struct ScopeResolution {
    std::string conceptRef;
    std::optional<std::string> target;
    OgmrConceptId targetId = OGMR_CONCEPT_ID_INVALID;
    ScopeMode mode = ScopeMode::Default;
};

Resolution resolveDelivery(
    const LexiconRegistryCore& reg,
    const std::string& ref,
    const std::vector<std::string>& grounded
);

std::optional<SenseRoute> resolveSensing(
    const LexiconRegistryCore& reg,
    const std::string& ref,
    const std::vector<std::string>& sensed
);

ScopeResolution resolveScope(
    const LexiconRegistryCore& reg,
    const std::string& ref,
    const std::vector<std::string>& supported
);

ScopeUseData adaptScope(
    const LexiconRegistryCore& reg,
    const ScopeUseData& use,
    const std::string& target
);

} // namespace ogmr::detail
