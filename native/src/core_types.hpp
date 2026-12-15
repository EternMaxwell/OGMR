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

inline bool resolveNonEmptyStringView(OgmrStringView v, std::string_view& out) noexcept {
    if (v.length == OGMR_STRLEN) {
        if (!v.data) return false;
        const size_t n = std::strlen(v.data);
        if (n == 0) return false;
        out = std::string_view{v.data, n};
        return true;
    }
    if (v.length == 0 || !v.data) return false;
    out = std::string_view{v.data, v.length};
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
    double weight = 0.0;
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
    std::atomic<uint32_t> nextMeasureId{1};
    std::atomic<uint32_t> nextConceptId{1};

    OgmrContextImpl(ogmr::detail::AllocState a, uint32_t maxAct, double qEps) noexcept
        : RefCounted(a), maxActivationsPerStep(maxAct), quantumEpsilon(qEps) {}
};
