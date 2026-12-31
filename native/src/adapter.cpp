#include "adapter.hpp"
#include "graph.hpp"

#include <cstdint>

using namespace ogmr::detail;

OgmrStatus OgmrAdapterBuilderImpl::build(IntrusivePtr<OgmrAdapterImpl>& outAdapter) const {
    const auto& in = dispatch.globalIn;
    const auto& out = dispatch.globalOut;
    if (!in.step && (in.open || in.close || dispatch.in.empty())) {
        return OGMR_STATUS_VALIDATION_FAILED;
    }
    if ((out.open || out.pulse || out.stream || out.close) &&
        !(out.open && out.pulse && out.stream && out.close)) {
        return OGMR_STATUS_VALIDATION_FAILED;
    }
    outAdapter.reset(alloc.create<OgmrAdapterImpl>(alloc, context, dispatch), /*addRef=*/false);
    return OGMR_STATUS_OK;
}

const OgmrInHandler* AdapterDispatch::resolveIn(uint32_t tag, OgmrMeasureId m) const noexcept {
    if (tag) {
        if (auto* h = in.find({m, 0, tag})) return h;
    }
    if (auto* h = in.find({m, 0, 0})) return h;
    return !(strictFlags & OGMR_ADAPTER_STRICT_IN) && globalIn.step ? &globalIn : nullptr;
}

const OgmrOutHandler* AdapterDispatch::resolveOutConcept(
    uint32_t tag, OgmrMeasureId m, OgmrConceptId c) const noexcept {
    const bool allowWildcard = !(strictFlags & OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT);
    const auto atTag = [&](uint32_t t) {
        if (auto* h = out.find({m, c, t})) return h;
        return allowWildcard ? out.find({0, c, t}) : nullptr;
    };
    if (tag) {
        if (auto* h = atTag(tag)) return h;
    }
    if (auto* h = atTag(0)) return h;
    return allowWildcard && !(strictFlags & OGMR_ADAPTER_STRICT_OUT_CONCEPT) && globalOut.open
        ? &globalOut : nullptr;
}

const OgmrOutHandler* AdapterDispatch::resolveOutNone(uint32_t tag, OgmrMeasureId m) const noexcept {
    if (tag) {
        if (auto* h = out.find({m, 0, tag})) return h;
    }
    if (auto* h = out.find({m, 0, 0})) return h;
    if (strictFlags & OGMR_ADAPTER_STRICT_OUT_NONE) return nullptr;
    if (auto* h = out.find({0, 0, 0})) return h;
    return globalOut.pulse ? &globalOut : nullptr;
}

OgmrStatus AdapterDispatch::validate(const OgmrGraphImpl& graph, OgmrValidationError* error) const noexcept {
    const auto fail = [&](OgmrValidationErrorCode code, OgmrMeasureId m = 0,
                          OgmrNodeId node = 0, OgmrConceptId c = 0, OgmrInstanceId instance = 0) {
        if (error) {
            error->code = code;
            error->measureId = m;
            error->nodeId = node;
            error->conceptId = c;
            error->instanceId = instance;
        }
        return OGMR_STATUS_VALIDATION_FAILED;
    };
    if (!graph.isExecutable()) return fail(OGMR_VALIDATION_ERROR_EMPTY_GRAPH);

    const bool allowTagged = classifyLocus && !(strictFlags & OGMR_ADAPTER_STRICT_LOCUS_TOTAL);
    for (const auto& entry : graph.inEntries) {
        const auto m = entry.measureId;
        if (!resolveIn(0, m) && !(allowTagged && in.hasTagged(m, 0))) {
            return fail(OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE, m);
        }
    }
    const auto count = graph.getNodeCount();
    const bool allowWildcard = !(strictFlags & OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT);
    for (uint32_t v = 0; v < count; ++v) {
        const auto& node = graph.authoredNodes[v];
        const auto m = node.measureId;
        const auto c = node.conceptId;
        if (!c || resolveOutConcept(0, m, c)) continue;
        if (allowTagged && (out.hasTagged(m, c) || (allowWildcard && out.hasTagged(0, c)))) continue;
        return fail(OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT, m, v + 1u, c,
                    graph.authoredNodeOrigins[v].instanceId);
    }
    const auto staticCoversOutNone = [&](OgmrMeasureId m) noexcept {
        return resolveOutNone(0, m) || (allowTagged && out.hasTagged(m, 0));
    };
    // Merge policy-dependent bypasses into the compiled order, ahead of any
    // intermediate hop measures belonging to the same authored node.
    const auto& requirements = graph.outNoneRequirements;
    auto req = requirements.begin();
    for (uint32_t v = 0; v < count; ++v) {
        const auto& node = graph.authoredNodes[v];
        if (node.conceptId && canBypassRest(node.measureId, node.conceptId) &&
            !staticCoversOutNone(node.measureId)) {
            return fail(OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE, node.measureId, v + 1u, 0,
                        graph.authoredNodeOrigins[v].instanceId);
        }
        while (req != requirements.end() && req->authoredNodeIdx == v) {
            if (!staticCoversOutNone(req->measureId)) {
                return fail(OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE, req->measureId, req->nodeId,
                            0, req->instanceId);
            }
            ++req;
        }
    }
    return OGMR_STATUS_OK;
}
