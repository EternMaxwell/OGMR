#pragma once

#include <cstdint>
#include <string_view>

namespace ogmr::detail::spec {

// ---- Format Identifiers (ogmr/0.8, Edition 11) ----------------------------------------------

inline constexpr std::string_view kFormat        = "ogmr/0.8";
inline constexpr std::string_view kLexiconFormat = "ogmr-lexicon/0.7";
inline constexpr std::string_view kBridgeFormat  = "ogmr-bridge/0.1";

// ---- Structural Caps (Single Source of Truth) -----------------------------------------------

inline constexpr uint32_t kSpellDrivers    = 1u;
inline constexpr uint32_t kSpellLeaves     = 4u;
inline constexpr uint32_t kSpellNodes      = kSpellDrivers + kSpellLeaves;
inline constexpr uint32_t kChannels        = 3u;
inline constexpr uint32_t kAspects         = 6u;
inline constexpr uint32_t kScopeParams     = 6u;
inline constexpr uint32_t kMaxMacroParams  = 8u;
inline constexpr uint32_t kMaxMacroNesting = 8u;

// ---- Performer & Canonicalisation Semantic Constants (Appendix A) ---------------------------

inline constexpr double kPropagateOverhead = 0.02;
inline constexpr double kQuantum           = 1e-6;
inline constexpr double kPruneEps          = 1e-6;
inline constexpr double kInstant           = 1e-3;
inline constexpr double kJoinFade          = 2.0;
inline constexpr double kJoinFadeMin       = 0.25;
inline constexpr double kSenseBand         = 0.25;

// ---- Default SafetyLimits (overridable in either direction by native hosts) -----------------

inline constexpr double   kDefaultMaxBudget          = 1e7;
inline constexpr uint32_t kDefaultMaxCarriers        = 256u;
inline constexpr uint32_t kDefaultMaxActivationsTick = 2048u;
inline constexpr uint32_t kDefaultMaxDeliveriesTick  = 4096u;
inline constexpr uint32_t kDefaultMaxProcesses       = 1024u;
inline constexpr double   kDefaultMaxDuration        = 120.0;
inline constexpr double   kDefaultMaxTickDt          = 1.0;

// ---- Internal Guard & Numerical Tolerance Constants -----------------------------------------

inline constexpr int    kResolveMaxDepth = 16;
inline constexpr double kTimeEps         = 1e-9;
inline constexpr double kWeightEps       = 1e-9;
inline constexpr double kZeroEps         = 1e-12;
inline constexpr double kDrainRatioEps   = 1e-6;

} // namespace ogmr::detail::spec
