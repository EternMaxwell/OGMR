#pragma once

#include "alloc.hpp"
#include "exact_math.hpp"
#include "ogmr/ogmr.h"

#include <atomic>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <optional>
#include <string_view>
#include <utility>

namespace ogmr::detail {

static constexpr uint32_t kDefaultMaxActivationsPerStep = 65536u;
static constexpr double   kDefaultQuantumEpsilon        = 1e-9;

/* ========================================================================= */
/* Shared Tier 0 / Tier 1 / Tier 2 Scalar & Span Validation Predicates       */
/* ========================================================================= */

inline bool isValidBytesView(OgmrBytesView v) noexcept {
    return v.size == 0 || v.data != nullptr;
}

inline bool isValidUtf8(std::string_view s) noexcept {
    size_t i = 0;
    const size_t n = s.size();
    while (i < n) {
        const uint8_t b0 = static_cast<uint8_t>(s[i]);
        if (b0 <= 0x7Fu) {
            ++i;
            continue;
        }
        if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            if ((b1 & 0xC0u) != 0x80u) return false;
            i += 2u;
            continue;
        }
        if (b0 == 0xE0u) {
            if (i + 2u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            if (b1 < 0xA0u || b1 > 0xBFu || (b2 & 0xC0u) != 0x80u) return false;
            i += 3u;
            continue;
        }
        if ((b0 >= 0xE1u && b0 <= 0xECu) || (b0 >= 0xEEu && b0 <= 0xEFu)) {
            if (i + 2u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) return false;
            i += 3u;
            continue;
        }
        if (b0 == 0xEDu) {
            if (i + 2u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            if (b1 < 0x80u || b1 > 0x9Fu || (b2 & 0xC0u) != 0x80u) return false;
            i += 3u;
            continue;
        }
        if (b0 == 0xF0u) {
            if (i + 3u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            const uint8_t b3 = static_cast<uint8_t>(s[i + 3u]);
            if (b1 < 0x90u || b1 > 0xBFu || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return false;
            i += 4u;
            continue;
        }
        if (b0 >= 0xF1u && b0 <= 0xF3u) {
            if (i + 3u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            const uint8_t b3 = static_cast<uint8_t>(s[i + 3u]);
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return false;
            i += 4u;
            continue;
        }
        if (b0 == 0xF4u) {
            if (i + 3u >= n) return false;
            const uint8_t b1 = static_cast<uint8_t>(s[i + 1u]);
            const uint8_t b2 = static_cast<uint8_t>(s[i + 2u]);
            const uint8_t b3 = static_cast<uint8_t>(s[i + 3u]);
            if (b1 < 0x80u || b1 > 0x8Fu || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return false;
            i += 4u;
            continue;
        }
        return false;
    }
    return true;
}

inline bool resolveNonEmptyStringView(OgmrStringView v, std::string_view& out) noexcept {
    if (v.length == OGMR_STRLEN) {
        if (!v.data) return false;
        const size_t n = std::strlen(v.data);
        if (n == 0) return false;
        const std::string_view sv{v.data, n};
        if (!isValidUtf8(sv)) return false;
        out = sv;
        return true;
    }
    if (v.length == 0 || !v.data) return false;
    const std::string_view sv{v.data, v.length};
    if (!isValidUtf8(sv)) return false;
    out = sv;
    return true;
}

inline bool isValidRange(OgmrRange r) noexcept {
    if (std::isnan(r.min) || std::isnan(r.max)) return false;
    if (std::isinf(r.min) && r.min > 0.0) return false; // min == +inf
    if (std::isinf(r.max) && r.max < 0.0) return false; // max == -inf
    return r.min <= r.max;
}

inline double clampToRange(OgmrRange r, double v) noexcept {
    if (v < r.min) return r.min;
    if (v > r.max) return r.max;
    return v;
}

inline bool isValidConvEdgeParams(double rate, double loss) noexcept {
    return std::isfinite(rate) && rate > 0.0 &&
           std::isfinite(loss) && loss >= 0.0 && loss < 1.0;
}

inline bool isValidNodeBasic(double threshold, double leak) noexcept {
    return std::isfinite(threshold) && threshold >= 0.0 &&
           std::isfinite(leak) && leak >= 0.0;
}

inline bool isValidChannelWeight(double w) noexcept {
    return std::isfinite(w) && w >= 0.0 && w <= 1.0;
}

inline bool isValidInternalBandwidth(double b) noexcept {
    if (std::isnan(b)) return false;
    if (std::isinf(b)) return b > 0.0; // +INFINITY only
    return b > 0.0;
}

// UB-free raw 32-bit load for C ABI enums (avoids C++ -fsanitize=enum on out-of-range C values).
template <typename EnumT>
inline uint32_t loadRawEnumU32(const EnumT* ptr) noexcept {
    static_assert(sizeof(EnumT) == sizeof(uint32_t));
    uint32_t raw = 0;
    std::memcpy(&raw, ptr, sizeof(uint32_t));
    return raw;
}

inline bool isValidChannelExitRaw(OgmrConceptId fromConcept, uint32_t rawExitKind) noexcept {
    if (fromConcept == OGMR_CONCEPT_ID_NONE) {
        return rawExitKind == static_cast<uint32_t>(OGMR_EXIT_KIND_NONE);
    }
    return rawExitKind == static_cast<uint32_t>(OGMR_EXIT_KIND_FLOW) ||
           rawExitKind == static_cast<uint32_t>(OGMR_EXIT_KIND_MATCH) ||
           rawExitKind == static_cast<uint32_t>(OGMR_EXIT_KIND_REST);
}

inline bool isValidChannelExit(OgmrConceptId fromConcept, OgmrExitKind exitKind) noexcept {
    return isValidChannelExitRaw(fromConcept, loadRawEnumU32(&exitKind));
}

inline bool isValidStepModeRaw(uint32_t rawMode) noexcept {
    return rawMode == static_cast<uint32_t>(OGMR_STEP_MODE_FIXED) ||
           rawMode == static_cast<uint32_t>(OGMR_STEP_MODE_EXACT_SUBSTEP);
}

inline bool isValidStepMode(OgmrStepMode m) noexcept {
    return isValidStepModeRaw(loadRawEnumU32(&m));
}

inline double clampNonneg(double x) noexcept {
    return (x > 0.0) ? x : 0.0;
}

inline double clampFinite(double x, double lo, double hi) noexcept {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

inline double sliceQty(double q, double dt, double bw) noexcept {
    if (q <= 0.0) return 0.0;
    if (std::isinf(bw) && bw > 0.0) return q;
    if (bw <= 0.0 || dt <= 0.0) return 0.0;
    const double cap = bw * dt;
    return (q < cap) ? q : cap;
}

inline double bwMin(double a, double b) noexcept {
    if (std::isinf(a) && a > 0.0) return b;
    if (std::isinf(b) && b > 0.0) return a;
    return (a < b) ? a : b;
}

inline double bwAdd(double a, double b) noexcept {
    if ((std::isinf(a) && a > 0.0) || (std::isinf(b) && b > 0.0)) {
        return std::numeric_limits<double>::infinity();
    }
    return a + b;
}

inline double bwScalePos(double k, double b) noexcept {
    if (std::isinf(b) && b > 0.0) return std::numeric_limits<double>::infinity();
    return k * b;
}

inline double bwDivPos(double w, double b) noexcept {
    if (std::isinf(b) && b > 0.0) return std::numeric_limits<double>::infinity();
    return b / w;
}

/* ========================================================================= */
/* Shared Algebraic Keys (Mirroring Lean `StreamKey` and `UnhandledKey`)     */
/* ========================================================================= */

enum class StreamKeyKind : uint8_t {
    InCh      = 0,
    IntEdge   = 1,
    LifPulse  = 2,
    OutFlow   = 3,
    MatchSlot = 4
};

struct StreamKey {
    StreamKeyKind kind = StreamKeyKind::InCh;
    uint32_t id = 0;       // channelId / edgeId / nodeIdx / originChId
    uint32_t slotIdx = 0;  // matchSlot index
    uint32_t parentIdx = 0; // interned parent index in Run's streamKeyTable (0 = none)

    bool operator==(const StreamKey& o) const noexcept {
        return kind == o.kind && id == o.id && slotIdx == o.slotIdx && parentIdx == o.parentIdx;
    }
};

enum class UnhandledKeyKind : uint8_t {
    NodeLeak    = 0,
    ConvLoss    = 1,
    RouterSpill = 2,
    MatchSpill  = 3,
    RestSpill   = 4
};

struct UnhandledKey {
    UnhandledKeyKind kind = UnhandledKeyKind::NodeLeak;
    uint32_t a = 0; // nodeIdx
    uint32_t b = 0; // fromM or slotIdx
    uint32_t c = 0; // toM
    uint32_t skIdx = 0; // interned StreamKey index

    bool operator==(const UnhandledKey& o) const noexcept {
        return kind == o.kind && a == o.a && b == o.b && c == o.c && skIdx == o.skIdx;
    }
};

/* ========================================================================= */
/* Lexicon Data Structures                                                   */
/* ========================================================================= */

struct MeasureDef {
    OgmrMeasureId id = 0;
    CoreString name;

    explicit MeasureDef(AllocState a) : name(CoreAllocator<char>{a}) {}
};

struct ConceptDef {
    OgmrConceptId id = 0;
    CoreString name;
    OgmrMeasureId boundMeasure = OGMR_MEASURE_ID_NONE;
    CoreVec<OgmrRange> paramRanges;

    explicit ConceptDef(AllocState a)
        : name(CoreAllocator<char>{a}), paramRanges(CoreAllocator<OgmrRange>{a}) {}
};

struct RawConvEdge {
    OgmrMeasureId fromId = 0;
    OgmrMeasureId toId = 0;
    double rate = 0.0;
    double loss = 0.0;
};

struct CompiledConvEdge {
    uint32_t u = 0; // dense measure index 0..nM-1
    uint32_t v = 0;
    double rate = 0.0;
    double loss = 0.0;
};

struct CompiledConvRoute {
    bool exists = false;
    bool rateProdLtOne = false;
    bool contractive = false;
    double rateProd = 1.0;
    double retentionProd = 1.0;
    ExactPosRat exactRateProd;
    ExactPosRat exactRetentionProd;
    uint32_t hops = 0;
    CoreVec<CompiledConvEdge> edges;

    explicit CompiledConvRoute(AllocState a)
        : exactRateProd(ExactPosRat::one(a)),
          exactRetentionProd(ExactPosRat::one(a)),
          edges(CoreAllocator<CompiledConvEdge>{a}) {}
};

/* ========================================================================= */
/* Surface FlowGraph & Lowered Core IR Data Structures                       */
/* ========================================================================= */

struct SurfaceNode {
    OgmrMeasureId measureId = 0; // resolved non-zero Context measure ID
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_NONE;
    double threshold = 0.0;
    double leak = 0.0;
    CoreVec<double> params; // raw finite params (clamped on lowering)

    explicit SurfaceNode(AllocState a) : params(CoreAllocator<double>{a}) {}
};

struct SurfaceEdge {
    uint32_t fromNode = 0; // 0-based index
    uint32_t toNode = 0;   // 0-based index
    OgmrExitKind exitKind = OGMR_EXIT_KIND_NONE;
    double weight = 0.0;
    double bandwidth = 0.0;
};

enum class CoreNodeKind : uint8_t {
    Router   = 0,
    Lif      = 1,
    WorldOut = 2
};

struct CoreNode {
    CoreNodeKind kind = CoreNodeKind::Router;
    uint32_t measureIdx = 0;  // dense measure index 0..nM-1
    OgmrMeasureId measureId = 0;
    OgmrConceptId conceptId = OGMR_CONCEPT_ID_NONE;
    double threshold = 0.0;
    double leak = 0.0;
    double topoB = std::numeric_limits<double>::infinity();
    CoreVec<double> clampedParams;

    explicit CoreNode(AllocState a) : clampedParams(CoreAllocator<double>{a}) {}
};

struct CoreEdge {
    uint32_t edgeId = 0;
    uint32_t fromNode = 0;
    uint32_t toNode = 0;
    OgmrExitKind exitKind = OGMR_EXIT_KIND_NONE;
    ExactScalar weight;
    double bandwidth = std::numeric_limits<double>::infinity();
};

struct InEntryDef {
    uint32_t targetNode = 0;
    uint32_t measureIdx = 0;
    OgmrMeasureId measureId = 0;
    double topoB = std::numeric_limits<double>::infinity();
};

/* ========================================================================= */
/* Opaque Handle Role Kinds for Scoped Callbacks & Channel Arena             */
/* ========================================================================= */

enum class ChannelRole : uint8_t {
    In         = 0,
    OutConcept = 1,
    OutNone    = 2
};

} // namespace ogmr::detail

/* ========================================================================= */
/* Top-Level Opaque C ABI Struct Definitions                                 */
/* ========================================================================= */

struct OgmrContextImpl : public ogmr::detail::RefCounted<OgmrContextImpl> {
    uint32_t maxActivationsPerStep = ogmr::detail::kDefaultMaxActivationsPerStep;
    double quantumEpsilon = ogmr::detail::kDefaultQuantumEpsilon;
    std::atomic<uint64_t> nextMeasureId{1ull};
    std::atomic<uint64_t> nextConceptId{1ull};

    OgmrContextImpl(ogmr::detail::AllocState a, uint32_t maxAct, double qEps) noexcept
        : RefCounted(a), maxActivationsPerStep(maxAct), quantumEpsilon(qEps) {}

    static bool tryAllocateSymbolId(std::atomic<uint64_t>& counter, uint32_t& outId) noexcept {
        uint64_t cur = counter.load(std::memory_order_relaxed);
        while (cur <= static_cast<uint64_t>(UINT32_MAX)) {
            if (counter.compare_exchange_weak(cur, cur + 1ull, std::memory_order_relaxed)) {
                outId = static_cast<uint32_t>(cur);
                return true;
            }
        }
        return false;
    }
};
