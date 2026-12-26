#pragma once

#include "core_types.hpp"

#include <optional>
#include <string_view>

namespace ogmr::detail {
struct LexiconExactData;
} // namespace ogmr::detail

struct OgmrLexiconImpl : public ogmr::detail::RefCounted<OgmrLexiconImpl> {
    ogmr::detail::IntrusivePtr<OgmrContextImpl> context;
    ogmr::detail::CoreVec<ogmr::detail::MeasureDef> measures; // sorted strictly ascending by MeasureDef::id
    ogmr::detail::CoreVec<ogmr::detail::ConceptDef> concepts; // sorted strictly ascending by ConceptDef::id
    ogmr::detail::CoreVec<ogmr::detail::RawConvEdge> rawConversions; // preserved for Import
    ogmr::detail::CoreVec<ogmr::detail::CompiledConvRoute> routes;   // flat nM * nM matrix
    // Cold-path exact potentials & route rates (allocated via RefCounted::alloc, used ONLY by graph.cpp).
    ogmr::detail::LexiconExactData* exactData = nullptr;

    OgmrLexiconImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrContextImpl> ctx) noexcept
        : RefCounted(a),
          context(std::move(ctx)),
          measures(a),
          concepts(a),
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
};

struct OgmrLexiconBuilderImpl : public ogmr::detail::RefCounted<OgmrLexiconBuilderImpl> {
    uint32_t activeOpDepth = 0;
    ogmr::detail::IntrusivePtr<OgmrContextImpl> context;
    ogmr::detail::CoreVec<ogmr::detail::MeasureDef> measures;
    ogmr::detail::CoreVec<ogmr::detail::ConceptDef> concepts;
    ogmr::detail::CoreVec<ogmr::detail::RawConvEdge> conversions;

    OgmrLexiconBuilderImpl(ogmr::detail::AllocState a, ogmr::detail::IntrusivePtr<OgmrContextImpl> ctx) noexcept
        : RefCounted(a),
          context(std::move(ctx)),
          measures(a),
          concepts(a),
          conversions(a) {}

    bool hasMeasureId(OgmrMeasureId id) const noexcept;
    bool hasMeasureName(std::string_view name) const noexcept;
    bool hasConceptName(std::string_view name) const noexcept;

    OgmrStatus importFrom(const OgmrLexiconImpl& src);
    OgmrStatus addMeasure(std::string_view name, OgmrMeasureId& outId);
    OgmrStatus addConversion(OgmrMeasureId fromId, OgmrMeasureId toId, double rate, double loss);
    OgmrStatus addConcept(const OgmrConceptDesc& desc, OgmrConceptId& outId);
    OgmrStatus build(ogmr::detail::IntrusivePtr<OgmrLexiconImpl>& outLexicon) const;
};
