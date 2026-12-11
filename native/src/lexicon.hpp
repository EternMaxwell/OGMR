#pragma once

#include "macro.hpp"
#include "types.hpp"

#include <unordered_map>
#include <unordered_set>

namespace ogmr::detail {

struct ResolvedConcept {
    OgmrConceptId id = OGMR_CONCEPT_ID_INVALID;
    std::string ref;
    std::string lexicon;
    ConceptDecl decl;
};

struct RefinesAncestor {
    std::string ref;
    int sign = 1;
};

// Forward declared from magic.hpp (used for macro default validation).
std::vector<std::string> checkMacroDefaults(const LexiconRegistryCore& reg, const std::string& lexId);

class LexiconRegistryCore {
public:
    bool addJson(const JsonValue& input, std::vector<std::string>& errors);
    bool addBridgeJson(const JsonValue& input, std::vector<std::string>& errors);

    void registerNormalized(LexiconData lex, const JsonValue& normalizedJson);
    LexiconRegistryCore scratchWith(const std::vector<std::string>& exts, const LexiconData& lex, const JsonValue& normJson) const;

    bool has(const std::string& id) const noexcept { return lexicons_.contains(id); }
    const LexiconData* get(const std::string& id) const noexcept;
    const std::string* hashHex(const std::string& id) const noexcept;
    const OgmrHash* hashBytes(const std::string& id) const noexcept;
    const std::vector<BridgeData>& bridges() const noexcept { return bridgeList_; }

    const ResolvedConcept* conceptByRef(const std::string& ref) const noexcept;
    const ResolvedConcept* conceptById(OgmrConceptId id) const noexcept;
    OgmrConceptId findConceptId(std::string_view ref) const noexcept;
    uint32_t conceptCount() const noexcept { return static_cast<uint32_t>(conceptsById_.size()); }
    const std::vector<ResolvedConcept>& allConcepts() const noexcept { return conceptsById_; }

    const ConceptDecl* flux(const std::string& ref) const noexcept;
    std::optional<OgmrConceptKind> kindOf(const std::string& ref) const noexcept;
    double costOf(const std::string& ref) const noexcept;
    const std::vector<std::vector<Degrade>>& bridgeTargets(const std::string& ref) const noexcept;

    const MacroInfo* macro(const std::string& ref) const noexcept;
    std::vector<std::string> visibleMacros(const std::string& id) const;

    RangeTable rangesOf(const std::string& id) const;
    Range thresholdRange(const std::string& lexicon, const std::string& sensor) const;
    std::vector<std::pair<std::string, Range>> scopeParams(const std::string& ref) const;
    std::vector<std::string> lineage(const std::string& id) const;
    std::vector<std::string> visible(const std::string& id) const;
    std::vector<RefinesAncestor> refinesChain(const std::string& ref) const;

private:
    std::unordered_map<std::string, LexiconData> lexicons_;
    std::unordered_map<std::string, std::string> hashHex_;
    std::unordered_map<std::string, OgmrHash> hashBytes_;
    std::vector<ResolvedConcept> conceptsById_;
    std::unordered_map<std::string, OgmrConceptId> refToId_;
    std::unordered_map<std::string, std::vector<std::vector<Degrade>>> bridgeMaps_;
    std::vector<BridgeData> bridgeList_;
    std::unordered_map<std::string, MacroInfo> macroMap_;
};

// Strict validation matching src/format/lexicon.ts
std::vector<std::string> validateLexiconJson(const JsonValue& lex, const LexiconRegistryCore& reg);
std::vector<std::string> validateBridgeJson(const JsonValue& b, const LexiconRegistryCore& reg);

// Normalize validated lexicon JSON into LexiconData + canonical JsonValue (for exact SHA-256 hash).
std::pair<LexiconData, JsonValue> normalizeLexiconJson(const JsonValue& lex);

// Convert C ABI descriptors into JsonValue so both JSON and C-struct paths share one canonical pipeline.
JsonValue lexiconDescriptorToJson(const OgmrLexiconDescriptor& desc);
JsonValue bridgeDescriptorToJson(const OgmrBridgeDescriptor& desc);

} // namespace ogmr::detail
