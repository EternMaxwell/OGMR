#pragma once

#include "alloc.hpp"
#include "core_types.hpp"

#include <algorithm>
#include <compare>
#include <cstdint>
#include <utility>

struct OgmrGraphImpl;

namespace ogmr::detail {

// Keeping tag last makes all specializations for a given measure and concept
// contiguous. One lower_bound answers both exact and existential tag queries.
struct HandlerKey {
    OgmrMeasureId measure;
    OgmrConceptId conceptId;
    uint32_t tag;

    auto operator<=>(const HandlerKey&) const = default;
};

template<class Handler>
class HandlerTable {
    struct Entry {
        HandlerKey key;
        Handler handler;
    };
    CoreVec<Entry> entries;

    static auto lower(auto& table, HandlerKey key) noexcept {
        if (table.empty()) return table.end();
        return std::lower_bound(table.begin(), table.end(), key,
            [](const Entry& e, HandlerKey k) { return e.key < k; });
    }

public:
    explicit HandlerTable(AllocState a) noexcept : entries(a) {}

    bool empty() const noexcept { return entries.empty(); }

    void set(HandlerKey key, const Handler* value) {
        auto* it = lower(entries, key);
        if (it != entries.end() && it->key == key) {
            if (value) it->handler = *value;
            else entries.erase(it);
        } else if (value) {
            entries.insert(it, Entry{key, *value});
        }
    }

    const Handler* find(HandlerKey key) const noexcept {
        const auto* it = lower(entries, key);
        return it != entries.end() && it->key == key ? &it->handler : nullptr;
    }

    bool hasTagged(OgmrMeasureId m, OgmrConceptId c) const noexcept {
        const auto* it = lower(entries, {m, c, 1u});
        return it != entries.end() && it->key.measure == m && it->key.conceptId == c;
    }
};

struct AdapterDispatch {
    OgmrInHandler globalIn{};
    OgmrOutHandler globalOut{};
    OgmrMergeLociFn mergeLoci = nullptr;
    OgmrDiagnosticFn onDiagnostic = nullptr;
    OgmrCancelResidualFn cancelResidual = nullptr;
    OgmrClassifyLocusFn classifyLocus = nullptr;
    uint32_t strictFlags = OGMR_ADAPTER_STRICT_NONE;
    OgmrUnhandledLocusPolicy policy = OGMR_UNHANDLED_LOCUS_POLICY_REST;
    HandlerTable<OgmrInHandler> in;
    HandlerTable<OgmrOutHandler> out;
    HandlerTable<OgmrMergeLociFn> merges;

    explicit AdapterDispatch(AllocState a) noexcept : in(a), out(a), merges(a) {}

    const OgmrInHandler* resolveIn(uint32_t tag, OgmrMeasureId m) const noexcept;
    const OgmrOutHandler* resolveOutConcept(uint32_t tag, OgmrMeasureId m, OgmrConceptId c) const noexcept;
    const OgmrOutHandler* resolveOutNone(uint32_t tag, OgmrMeasureId m) const noexcept;
    bool canBypassRest(OgmrMeasureId m, OgmrConceptId c) const noexcept {
        return policy == OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE && !resolveOutConcept(0, m, c);
    }
    OgmrStatus validate(const OgmrGraphImpl& graph, OgmrValidationError* error) const noexcept;
};

} // namespace ogmr::detail

struct OgmrAdapterImpl : public ogmr::detail::RefCounted<OgmrAdapterImpl> {
    ogmr::detail::IntrusivePtr<OgmrContextImpl> context;
    const ogmr::detail::AdapterDispatch dispatch;

    OgmrAdapterImpl(ogmr::detail::AllocState a,
                    ogmr::detail::IntrusivePtr<OgmrContextImpl> ctx,
                    const ogmr::detail::AdapterDispatch& source)
        : RefCounted(a), context(std::move(ctx)), dispatch(source) {}
};

struct OgmrAdapterBuilderImpl : public ogmr::detail::RefCounted<OgmrAdapterBuilderImpl> {
    uint32_t activeOpDepth = 0;
    ogmr::detail::IntrusivePtr<OgmrContextImpl> context;
    ogmr::detail::AdapterDispatch dispatch;

    OgmrAdapterBuilderImpl(ogmr::detail::AllocState a,
                           ogmr::detail::IntrusivePtr<OgmrContextImpl> ctx) noexcept
        : RefCounted(a), context(std::move(ctx)), dispatch(a) {}

    void clear() noexcept { dispatch = ogmr::detail::AdapterDispatch(alloc); }
    OgmrStatus build(ogmr::detail::IntrusivePtr<OgmrAdapterImpl>& outAdapter) const;
};
