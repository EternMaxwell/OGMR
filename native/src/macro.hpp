#pragma once

#include "types.hpp"

#include <functional>
#include <unordered_map>
#include <unordered_set>

namespace ogmr::detail {

class LexiconRegistryCore;

struct MacroInfo {
    std::string ref;
    std::string lexicon;
    MacroDecl decl;
    int nodes = 0;
};

struct MacroCallEnv {
    const LexiconRegistryCore* reg = nullptr;
    const std::unordered_set<std::string>* concepts = nullptr;
    const std::unordered_set<std::string>* macros = nullptr;
};

struct ExpandedFragment {
    std::vector<JsonValue> nodes;
    std::vector<double> entry;
    std::vector<JsonValue> edges;
};

bool isBinding(const JsonValue& x);
bool isMacroCall(const JsonValue& x);
bool isFlowFragment(const JsonValue& x);

int templateNodes(
    const JsonValue& t,
    const std::function<std::optional<int>(const std::string&)>& nodesOf,
    std::string_view lexId
);

JsonValue qualifyTemplate(std::string_view lexId, const JsonValue& t, std::string_view key = {});

struct MacroValidationScope {
    std::string lexId;
    std::function<std::optional<OgmrConceptKind>(const std::string&)> kindOf;
    std::function<const MacroInfo*(const std::string&)> callable;
};

std::vector<std::string> validateMacroJson(const JsonValue& m, const MacroValidationScope& scope);

std::optional<MacroDecl> parseMacroDecl(const JsonValue& m);

std::optional<ExpandedFragment> expandMacroCall(
    const JsonValue& call,
    const MacroCallEnv& env,
    std::vector<std::string>* errors,
    const std::string& at
);

} // namespace ogmr::detail
