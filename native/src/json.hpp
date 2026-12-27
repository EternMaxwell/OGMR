#pragma once

#include "graph.hpp"
#include "lexicon.hpp"

namespace ogmr::detail {

OgmrStatus lexiconBuilderLoadJson(OgmrLexiconBuilderImpl& builder,
                                  uint32_t importCount,
                                  const OgmrLexicon* imports,
                                  OgmrStringView json,
                                  OgmrJsonError* outError);

OgmrStatus lexiconDumpJson(const OgmrLexiconImpl& lexicon,
                           OgmrStringSinkFn sink,
                           void* userdata);

OgmrStatus patternBuilderLoadJson(OgmrPatternBuilderImpl& builder,
                                  OgmrStringView json,
                                  OgmrJsonError* outError);

OgmrStatus patternDumpJson(const OgmrPatternImpl& pattern,
                           OgmrStringSinkFn sink,
                           void* userdata);

OgmrStatus graphBuilderLoadJson(OgmrGraphBuilderImpl& builder,
                                uint32_t patternCount,
                                const OgmrNamedPattern* patterns,
                                OgmrStringView json,
                                OgmrJsonError* outError);

} // namespace ogmr::detail
