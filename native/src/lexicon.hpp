#pragma once

#include "core_types.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <utility>

namespace ogmr::detail {
struct LexiconExactData;
} // namespace ogmr::detail

struct OgmrLexiconImpl : public ogmr::detail::RefCounted<OgmrLexiconImpl> {
    ogmr::detail::IntrusivePtr<OgmrContextImpl> context;
    ogmr::detail::CoreVec<ogmr::detail::MeasureDef> measures; // sorted strictly ascending by MeasureDef::id
    ogmr::detail::CoreVec<ogmr::detail::ConceptDef> concepts; // sorted strictly ascending by ConceptDef::id
    // Stable borrowed parameter descriptor views built once in build() after concepts is finalized.
    ogmr::detail::CoreVec<ogmr::detail::CoreVec<OgmrParamDesc>> conceptParamViews;
    ogmr::detail::CoreVec<ogmr::detail::RawConvEdge> rawConversions; // preserved for Import & DumpJson
    ogmr::detail::CoreVec<ogmr::detail::CompiledConvRoute> routes;   // flat nM * nM matrix
    // Cold-path exact potentials & route rates (allocated via RefCounted::alloc, used ONLY by graph.cpp).
    ogmr::detail::LexiconExactData* exactData = nullptr;

    OgmrLexiconImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrContextImpl> ctx) noexcept
        : RefCounted(a),
          context(std::move(ctx)),
          measures(a),
          concepts(a),
          conceptParamViews(a),
          rawConversions(a),
          routes(a) {}

    ~OgmrLexiconImpl() noexcept;

    std::optional<uint32_t> findMeasureIdx(OgmrMeasureId id) const noexcept;
    std::optional<uint32_t> findConceptIdx(OgmrConceptId id) const noexcept;
    const ogmr::detail::CompiledConvRoute* getRoute(uint32_t fromIdx, uint32_t toIdx) const noexcept {
        const uint32_t nM = static_cast<uint32_t>(measures.size());
        if (fromIdx >= nM || toIdx >= nM) return nullptr;
        const auto& r = routes[static_cast<size_t>(fromIdx) * nM + toIdx];
        return r.exists ? &r : nullptr;
    }

    uint32_t getMeasureCount() const noexcept { return static_cast<uint32_t>(measures.size()); }
    uint32_t getConceptCount() const noexcept { return static_cast<uint32_t>(concepts.size()); }
    uint32_t getConversionCount() const noexcept { return static_cast<uint32_t>(rawConversions.size()); }

    OgmrStatus findMeasure(std::string_view name, OgmrMeasureId& outId) const noexcept;
    OgmrStatus findConcept(std::string_view name, OgmrConceptId& outId) const noexcept;
    OgmrStatus getMeasureAt(uint32_t index, OgmrMeasureInfo& outInfo) const noexcept;
    OgmrStatus getMeasureInfo(OgmrMeasureId id, OgmrMeasureInfo& outInfo) const noexcept;
    OgmrStatus getConceptAt(uint32_t index, OgmrConceptInfo& outInfo) const noexcept;
    OgmrStatus getConceptInfo(OgmrConceptId id, OgmrConceptInfo& outInfo) const noexcept;
    OgmrStatus getConversionAt(uint32_t index, OgmrConversionInfo& outInfo) const noexcept;
    OgmrStatus getConversionRoute(OgmrMeasureId fromId, OgmrMeasureId toId, OgmrConversionRoute& outRoute) const noexcept;
};

struct OgmrLexiconBuilderImpl : public ogmr::detail::RefCounted<OgmrLexiconBuilderImpl> {
    uint32_t activeOpDepth = 0;
    ogmr::detail::IntrusivePtr<OgmrContextImpl> context;
    ogmr::detail::CoreVec<ogmr::detail::MeasureDef> measures;
    ogmr::detail::CoreVec<ogmr::detail::ConceptDef> concepts;
    ogmr::detail::CoreVec<ogmr::detail::RawConvEdge> conversions;
    mutable OgmrValidationError lastError{};

    OgmrLexiconBuilderImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrContextImpl> ctx) noexcept
        : RefCounted(a),
          context(std::move(ctx)),
          measures(a),
          concepts(a),
          conversions(a) {}

    bool hasMeasureId(OgmrMeasureId id) const noexcept;
    bool hasMeasureName(std::string_view name) const noexcept;
    bool hasConceptName(std::string_view name) const noexcept;

    void clear() noexcept {
        measures.clear();
        concepts.clear();
        conversions.clear();
        lastError = OgmrValidationError{};
    }

    void swapStaging(ogmr::detail::CoreVec<ogmr::detail::MeasureDef>& m,
                     ogmr::detail::CoreVec<ogmr::detail::ConceptDef>& c,
                     ogmr::detail::CoreVec<ogmr::detail::RawConvEdge>& e) noexcept {
        measures.swap(m);
        concepts.swap(c);
        conversions.swap(e);
    }

    OgmrStatus importFrom(const OgmrLexiconImpl& src);
    OgmrStatus addMeasure(std::string_view name, OgmrMeasureId& outId);
    OgmrStatus addConversion(OgmrMeasureId fromId, OgmrMeasureId toId, double rate, double loss);
    OgmrStatus addConcept(const OgmrConceptDesc& desc, OgmrConceptId& outId);
    OgmrStatus build(ogmr::detail::IntrusivePtr<OgmrLexiconImpl>& outLexicon) const;
};
