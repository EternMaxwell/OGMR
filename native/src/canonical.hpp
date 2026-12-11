#pragma once

#include "magic.hpp"

#include <map>
#include <vector>

namespace ogmr::detail {

SpellData canonicalizeSpell(const JsonValue& input, const LexiconRegistryCore* reg, const std::string& lexicon);
SpellData canonicalizeProjectedSpell(const SpellData& projected);
MagicData canonicalizeMagic(const JsonValue& input, const LexiconRegistryCore* reg);
MagicData canonicalizeProjectedMagic(const MagicData& projected, const LexiconRegistryCore* reg);

OgmrHash spellHash(const SpellData& s);
OgmrHash magicHash(const MagicData& m);

} // namespace ogmr::detail
