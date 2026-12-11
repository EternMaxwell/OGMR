#pragma once

#include "lexicon.hpp"
#include "types.hpp"

#include <string>
#include <vector>

namespace ogmr::detail {

std::vector<double> capWeights(const std::vector<double>& ws);
std::vector<ChannelData> softCap(const std::vector<ChannelData>& channels, size_t k);
std::vector<FlowEdgeData> mergeFlowEdges(const std::vector<FlowEdgeData>& edges);
std::vector<LinkData> mergeLinks(const std::vector<LinkData>& links);

SpellData projectSpellJson(const JsonValue& input, const LexiconRegistryCore* reg, const std::string& lexicon);
MagicData projectMagicJson(const JsonValue& input, const LexiconRegistryCore* reg);

// JSON serialization matching exact OGMR schema (used by canonicalJson, contentHash, ExportCanonicalJson).
JsonValue flowNodeToJson(const FlowNodeData& n);
JsonValue spellToJson(const SpellData& s);
JsonValue spellDefToJson(const SpellDefData& d, const std::string& magicLexicon);
JsonValue magicToJson(const MagicData& m);

// Convert C ABI OgmrSpellDescriptor (using dense OgmrConceptId) into JsonValue for projection.
JsonValue spellDescriptorToJson(const OgmrSpellDescriptor& desc, const LexiconRegistryCore& reg);

// Helpers
std::string defLexicon(const MagicData& m, size_t defIdx);
std::vector<std::string> usedLexicons(const MagicData& m, const LexiconRegistryCore& reg);
std::vector<int> portsOf(const SpellData& s);

// Strict authoring validators
std::vector<std::string> validateSpellJson(const JsonValue& s, const LexiconRegistryCore& reg, const std::string& lexicon);
std::vector<std::string> validateMagicJson(const JsonValue& m, const LexiconRegistryCore& reg);
std::vector<std::string> checkMacroDefaults(const LexiconRegistryCore& reg, const std::string& lexId);

// Populate conceptId / sensorId fields from Registry for fast runtime execution.
void bindSpellConceptIds(SpellData& s, const LexiconRegistryCore& reg);
void bindMagicConceptIds(MagicData& m, const LexiconRegistryCore& reg);

} // namespace ogmr::detail
