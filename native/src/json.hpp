#pragma once

#include "graph.hpp"
#include "lexicon.hpp"

#include <cstdint>

namespace ogmr::detail {

OgmrStatus lexiconBuilderLoadJson(OgmrLexiconBuilderImpl& builder,
                                  uint32_t importCount,
                                  const OgmrLexicon* imports,
                                  OgmrStringView json,
                                  OgmrJsonError* outError);

OgmrStatus lexiconDumpJson(const OgmrLexiconImpl& lexicon,
                           OgmrStringSinkFn sink,
                           void* userdata);

OgmrStatus graphBuilderLoadJson(OgmrGraphBuilderImpl& builder,
                                uint32_t graphCount,
                                const OgmrNamedGraph* graphs,
                                OgmrStringView json,
                                OgmrJsonError* outError);

OgmrStatus graphDumpJson(const OgmrGraphImpl& graph,
                         OgmrStringSinkFn sink,
                         void* userdata);

} // namespace ogmr::detail
