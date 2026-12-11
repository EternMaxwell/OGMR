#include "ogmr/ogmr.h"
#include "runtime.hpp"

#include <cstring>
#include <functional>
#include <new>
#include <queue>
#include <utility>

using namespace ogmr::detail;

namespace {

OgmrStatus writeStringOut(const std::string& text, OgmrWriteCallback write, void* userdata) noexcept {
    if (!write) return OGMR_STATUS_INVALID_ARGUMENT;
    if (text.empty()) return OGMR_STATUS_OK;
    return write(reinterpret_cast<const uint8_t*>(text.data()), text.size(), userdata)
        ? OGMR_STATUS_OK
        : OGMR_STATUS_WRITE_ABORTED;
}

void emitErrors(const OgmrDiagnosticSink* diag, OgmrStatus status, const std::vector<std::string>& errs) noexcept {
    for (const auto& e : errs) {
        emitDiag(diag, OGMR_DIAGNOSTIC_ERROR, status, {}, e);
    }
}

bool validIndexSpan(OgmrIndexSpan sp, size_t poolCount) noexcept {
    if (sp.count == 0) return true;
    return static_cast<size_t>(sp.first) <= poolCount &&
           static_cast<size_t>(sp.count) <= poolCount - static_cast<size_t>(sp.first);
}

} // namespace

extern "C" {

/* ---- 7.1 ABI Version & Library Info ------------------------------------------------------- */

uint32_t OGMR_CALL ogmrGetAbiVersion(void) {
    return OGMR_ABI_VERSION;
}

void OGMR_CALL ogmrGetSpecInfo(OgmrSpecInfo* outInfo) {
    if (!outInfo) return;
    outInfo->abiVersion      = OGMR_ABI_VERSION;
    outInfo->format          = fromSv(kFormat);
    outInfo->lexiconFormat   = fromSv(kLexiconFormat);
    outInfo->bridgeFormat    = fromSv(kBridgeFormat);
    outInfo->spellDrivers    = kSpellDrivers;
    outInfo->spellLeaves     = kSpellLeaves;
    outInfo->spellNodes      = kSpellNodes;
    outInfo->channels        = kChannels;
    outInfo->aspects         = kAspects;
    outInfo->scopeParams     = kScopeParams;
    outInfo->maxMacroParams  = kMaxMacroParams;
    outInfo->maxMacroNesting = kMaxMacroNesting;
}

void OGMR_CALL ogmrGetDefaultSafetyLimits(OgmrSafetyLimits* outLimits) {
    if (!outLimits) return;
    outLimits->maxBudget             = kDefaultMaxBudget;
    outLimits->maxCarriers           = kDefaultMaxCarriers;
    outLimits->maxActivationsPerTick = kDefaultMaxActivationsTick;
    outLimits->maxDeliveriesPerTick  = kDefaultMaxDeliveriesTick;
    outLimits->maxProcesses          = kDefaultMaxProcesses;
    outLimits->maxDuration           = kDefaultMaxDuration;
    outLimits->maxTickDt             = kDefaultMaxTickDt;
}

/* ---- 7.2 Context -------------------------------------------------------------------------- */

OgmrStatus OGMR_CALL ogmrCreateContext(const OgmrContextDescriptor* descriptor, OgmrContext* outContext) {
    if (!outContext) return OGMR_STATUS_INVALID_ARGUMENT;
    *outContext = nullptr;
    const OgmrAllocator* alcPtr = descriptor ? descriptor->allocator : nullptr;
    if (alcPtr && (!alcPtr->alloc || !alcPtr->free)) return OGMR_STATUS_INVALID_ARGUMENT;
    try {
        AllocState alc(alcPtr);
        auto* ctx = alc.create<OgmrContextImpl>(alc);
        if (!ctx) return OGMR_STATUS_OUT_OF_MEMORY;
        alc.armDestroy();
        *outContext = ctx;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

void OGMR_CALL ogmrContextAddRef(OgmrContext context) {
    if (context) context->addRef();
}

void OGMR_CALL ogmrContextRelease(OgmrContext context) {
    if (context) context->release();
}

/* ---- 7.3 Lexicon & Bridge ----------------------------------------------------------------- */

OgmrStatus OGMR_CALL ogmrContextCreateLexicon(
    OgmrContext context,
    const OgmrLexiconDescriptor* descriptor,
    const OgmrDiagnosticSink* diagnostics,
    OgmrLexicon* outLexicon
) {
    if (outLexicon) *outLexicon = nullptr;
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outLexicon) return OGMR_STATUS_INVALID_ARGUMENT;
    if ((descriptor->extendsCount > 0 && !descriptor->extendsIds) ||
        (descriptor->conceptCount > 0 && !descriptor->concepts) ||
        (descriptor->degradeCount > 0 && !descriptor->degrades) ||
        (descriptor->scopeParamCount > 0 && !descriptor->scopeParams)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    for (size_t i = 0; i < descriptor->conceptCount; ++i) {
        const auto& c = descriptor->concepts[i];
        if (c.kind == OGMR_CONCEPT_KIND_SIGNAL) {
            if (!validIndexSpan(c.data.signal.degrades, descriptor->degradeCount)) return OGMR_STATUS_INVALID_ARGUMENT;
        } else if (c.kind == OGMR_CONCEPT_KIND_MODULATION) {
            if (!validIndexSpan(c.data.modulation.degrades, descriptor->degradeCount)) return OGMR_STATUS_INVALID_ARGUMENT;
        } else if (c.kind == OGMR_CONCEPT_KIND_SCOPE) {
            if (!validIndexSpan(c.data.scope.params, descriptor->scopeParamCount)) return OGMR_STATUS_INVALID_ARGUMENT;
        }
    }
    try {
        JsonValue j = lexiconDescriptorToJson(*descriptor);
        auto* lex = context->alloc.create<OgmrLexiconImpl>(context->alloc, context, std::move(j));
        if (!lex) return OGMR_STATUS_OUT_OF_MEMORY;
        *outLexicon = lex;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (const std::exception& e) {
        emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_INTERNAL_ERROR, {}, e.what());
        return OGMR_STATUS_INTERNAL_ERROR;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrContextCreateLexiconFromJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics,
    OgmrLexicon* outLexicon
) {
    if (outLexicon) *outLexicon = nullptr;
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!outLexicon) return OGMR_STATUS_INVALID_ARGUMENT;
    try {
        std::string err;
        auto parsed = parseJson(toSv(json), context->alloc, &err);
        if (!parsed) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PARSE_ERROR, {}, err);
            return OGMR_STATUS_PARSE_ERROR;
        }
        auto* lex = context->alloc.create<OgmrLexiconImpl>(context->alloc, context, std::move(*parsed));
        if (!lex) return OGMR_STATUS_OUT_OF_MEMORY;
        *outLexicon = lex;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

void OGMR_CALL ogmrLexiconAddRef(OgmrLexicon lexicon) {
    if (lexicon) lexicon->addRef();
}

void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon) {
    if (lexicon) lexicon->release();
}

OgmrStatus OGMR_CALL ogmrContextCreateBridge(
    OgmrContext context,
    const OgmrBridgeDescriptor* descriptor,
    const OgmrDiagnosticSink* diagnostics,
    OgmrBridge* outBridge
) {
    if (outBridge) *outBridge = nullptr;
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outBridge) return OGMR_STATUS_INVALID_ARGUMENT;
    if ((descriptor->mappingCount > 0 && !descriptor->mappings) ||
        (descriptor->targetCount > 0 && !descriptor->targets)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    for (size_t i = 0; i < descriptor->mappingCount; ++i) {
        const auto& m = descriptor->mappings[i];
        if (!validIndexSpan(m.targets, descriptor->targetCount)) return OGMR_STATUS_INVALID_ARGUMENT;
    }
    try {
        JsonValue j = bridgeDescriptorToJson(*descriptor);
        auto* br = context->alloc.create<OgmrBridgeImpl>(context->alloc, context, std::move(j));
        if (!br) return OGMR_STATUS_OUT_OF_MEMORY;
        *outBridge = br;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (const std::exception& e) {
        emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_INTERNAL_ERROR, {}, e.what());
        return OGMR_STATUS_INTERNAL_ERROR;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrContextCreateBridgeFromJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics,
    OgmrBridge* outBridge
) {
    if (outBridge) *outBridge = nullptr;
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!outBridge) return OGMR_STATUS_INVALID_ARGUMENT;
    try {
        std::string err;
        auto parsed = parseJson(toSv(json), context->alloc, &err);
        if (!parsed) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PARSE_ERROR, {}, err);
            return OGMR_STATUS_PARSE_ERROR;
        }
        auto* br = context->alloc.create<OgmrBridgeImpl>(context->alloc, context, std::move(*parsed));
        if (!br) return OGMR_STATUS_OUT_OF_MEMORY;
        *outBridge = br;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

void OGMR_CALL ogmrBridgeAddRef(OgmrBridge bridge) {
    if (bridge) bridge->addRef();
}

void OGMR_CALL ogmrBridgeRelease(OgmrBridge bridge) {
    if (bridge) bridge->release();
}

/* ---- 7.4 Registry ------------------------------------------------------------------------- */

OgmrStatus OGMR_CALL ogmrContextCreateRegistry(
    OgmrContext context,
    const OgmrRegistryDescriptor* descriptor,
    const OgmrDiagnosticSink* diagnostics,
    OgmrRegistry* outRegistry
) {
    if (outRegistry) *outRegistry = nullptr;
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outRegistry) return OGMR_STATUS_INVALID_ARGUMENT;
    if ((descriptor->lexiconCount > 0 && !descriptor->lexicons) ||
        (descriptor->bridgeCount > 0 && !descriptor->bridges)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    try {
        const size_t lexCount = descriptor->lexiconCount;
        for (size_t i = 0; i < lexCount; ++i) {
            if (!descriptor->lexicons[i]) return OGMR_STATUS_INVALID_HANDLE;
        }
        // Deterministically topologically sort lexicons by `id` / `extends` so child-before-parent order works.
        std::vector<size_t> order;
        order.reserve(lexCount);
        if (lexCount <= 1) {
            if (lexCount == 1) order.push_back(0);
        } else {
            StringMap<size_t> idToIdx;
            idToIdx.reserve(lexCount);
            for (size_t i = 0; i < lexCount; ++i) {
                const auto& j = descriptor->lexicons[i]->rawJson;
                if (j.isObject()) {
                    if (const auto* idv = j.find("id"); idv && idv->isString() && !idv->asString().empty()) {
                        idToIdx.try_emplace(idv->asString(), i);
                    }
                }
            }
            std::vector<std::vector<size_t>> children(lexCount);
            std::vector<size_t> inDeg(lexCount, 0);
            for (size_t i = 0; i < lexCount; ++i) {
                const auto& j = descriptor->lexicons[i]->rawJson;
                if (!j.isObject()) continue;
                const auto* exts = j.find("extends");
                if (!exts || !exts->isArray()) continue;
                for (const auto& ev : exts->asArray()) {
                    if (!ev.isString()) continue;
                    auto it = idToIdx.find(ev.asString());
                    if (it != idToIdx.end() && it->second != i) {
                        children[it->second].push_back(i);
                        inDeg[i]++;
                    }
                }
            }
            std::priority_queue<size_t, std::vector<size_t>, std::greater<size_t>> ready;
            for (size_t i = 0; i < lexCount; ++i) {
                if (inDeg[i] == 0) ready.push(i);
            }
            std::vector<uint8_t> emitted(lexCount, 0);
            while (!ready.empty()) {
                const size_t u = ready.top();
                ready.pop();
                emitted[u] = 1;
                order.push_back(u);
                for (size_t v : children[u]) {
                    if (--inDeg[v] == 0) ready.push(v);
                }
            }
            // Any remaining nodes participate in a cycle; append in original order so addJson diagnoses them.
            for (size_t i = 0; i < lexCount; ++i) {
                if (!emitted[i]) order.push_back(i);
            }
        }

        LexiconRegistryCore core;
        for (size_t idx : order) {
            std::vector<std::string> errs;
            if (!core.addJson(descriptor->lexicons[idx]->rawJson, errs)) {
                emitErrors(diagnostics, OGMR_STATUS_LEXICON_ERROR, errs);
                return OGMR_STATUS_LEXICON_ERROR;
            }
        }
        for (size_t i = 0; i < descriptor->bridgeCount; ++i) {
            if (!descriptor->bridges[i]) return OGMR_STATUS_INVALID_HANDLE;
            std::vector<std::string> errs;
            if (!core.addBridgeJson(descriptor->bridges[i]->rawJson, errs)) {
                emitErrors(diagnostics, OGMR_STATUS_BRIDGE_ERROR, errs);
                return OGMR_STATUS_BRIDGE_ERROR;
            }
        }
        auto* reg = context->alloc.create<OgmrRegistryImpl>(context->alloc, context, std::move(core));
        if (!reg) return OGMR_STATUS_OUT_OF_MEMORY;
        *outRegistry = reg;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

void OGMR_CALL ogmrRegistryAddRef(OgmrRegistry registry) {
    if (registry) registry->addRef();
}

void OGMR_CALL ogmrRegistryRelease(OgmrRegistry registry) {
    if (registry) registry->release();
}

OgmrConceptId OGMR_CALL ogmrRegistryFindConcept(OgmrRegistry registry, OgmrStringView conceptRef) {
    if (!registry) return OGMR_CONCEPT_ID_INVALID;
    return registry->core.findConceptId(toSv(conceptRef));
}

OgmrStatus OGMR_CALL ogmrRegistryGetLexiconHash(OgmrRegistry registry, OgmrStringView lexiconId, OgmrHash* outHash) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!outHash) return OGMR_STATUS_INVALID_ARGUMENT;
    try {
        const auto* h = registry->core.hashBytes(toSv(lexiconId));
        if (!h) return OGMR_STATUS_NOT_FOUND;
        *outHash = *h;
        return OGMR_STATUS_OK;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

/* ---- 7.5 Standalone Schema Validation ----------------------------------------------------- */

OgmrStatus OGMR_CALL ogmrContextValidateLexiconJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics
) {
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    try {
        std::string err;
        auto parsed = parseJson(toSv(json), context->alloc, &err);
        if (!parsed) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PARSE_ERROR, {}, err);
            return OGMR_STATUS_PARSE_ERROR;
        }
        LexiconRegistryCore empty;
        auto errs = validateLexiconJson(*parsed, empty);
        if (!errs.empty()) {
            emitErrors(diagnostics, OGMR_STATUS_SCHEMA_ERROR, errs);
            return OGMR_STATUS_SCHEMA_ERROR;
        }
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrRegistryValidateLexiconJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics
) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    try {
        std::string err;
        auto parsed = parseJson(toSv(json), registry->alloc, &err);
        if (!parsed) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PARSE_ERROR, {}, err);
            return OGMR_STATUS_PARSE_ERROR;
        }
        auto errs = validateLexiconJson(*parsed, registry->core);
        if (!errs.empty()) {
            emitErrors(diagnostics, OGMR_STATUS_SCHEMA_ERROR, errs);
            return OGMR_STATUS_SCHEMA_ERROR;
        }
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrRegistryValidateBridgeJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics
) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    try {
        std::string err;
        auto parsed = parseJson(toSv(json), registry->alloc, &err);
        if (!parsed) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PARSE_ERROR, {}, err);
            return OGMR_STATUS_PARSE_ERROR;
        }
        auto errs = validateBridgeJson(*parsed, registry->core);
        if (!errs.empty()) {
            emitErrors(diagnostics, OGMR_STATUS_SCHEMA_ERROR, errs);
            return OGMR_STATUS_SCHEMA_ERROR;
        }
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrRegistryValidateSpellJson(
    OgmrRegistry registry,
    OgmrStringView lexiconId,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics
) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    try {
        std::string err;
        auto parsed = parseJson(toSv(json), registry->alloc, &err);
        if (!parsed) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PARSE_ERROR, {}, err);
            return OGMR_STATUS_PARSE_ERROR;
        }
        auto errs = validateSpellJson(*parsed, registry->core, std::string(toSv(lexiconId)));
        if (!errs.empty()) {
            emitErrors(diagnostics, OGMR_STATUS_SCHEMA_ERROR, errs);
            return OGMR_STATUS_SCHEMA_ERROR;
        }
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrRegistryValidateMagicJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics
) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    try {
        std::string err;
        auto parsed = parseJson(toSv(json), registry->alloc, &err);
        if (!parsed) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PARSE_ERROR, {}, err);
            return OGMR_STATUS_PARSE_ERROR;
        }
        auto errs = validateMagicJson(*parsed, registry->core);
        if (!errs.empty()) {
            emitErrors(diagnostics, OGMR_STATUS_SCHEMA_ERROR, errs);
            return OGMR_STATUS_SCHEMA_ERROR;
        }
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

/* ---- 7.6 Spell ---------------------------------------------------------------------------- */

OgmrStatus OGMR_CALL ogmrRegistryCreateSpell(
    OgmrRegistry registry,
    const OgmrSpellDescriptor* descriptor,
    const OgmrDiagnosticSink* /*diagnostics*/,
    OgmrSpell* outSpell
) {
    if (outSpell) *outSpell = nullptr;
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outSpell) return OGMR_STATUS_INVALID_ARGUMENT;
    if ((descriptor->nodeCount > 0 && !descriptor->nodes) ||
        (descriptor->entryCount > 0 && !descriptor->entry) ||
        (descriptor->edgeCount > 0 && !descriptor->edges) ||
        (descriptor->channelCount > 0 && !descriptor->channels) ||
        (descriptor->scopeArgCount > 0 && !descriptor->scopeArgs)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    for (size_t i = 0; i < descriptor->nodeCount; ++i) {
        const auto& n = descriptor->nodes[i];
        const bool badScope =
            n.scopeConceptId != OGMR_CONCEPT_ID_INVALID && !validIndexSpan(n.scopeArgs, descriptor->scopeArgCount);
        switch (n.role) {
            case OGMR_ROLE_EMIT:
                if (badScope ||
                    !validIndexSpan(n.data.emit.channels, descriptor->channelCount) ||
                    !validIndexSpan(n.data.emit.aspects, descriptor->channelCount)) {
                    return OGMR_STATUS_INVALID_ARGUMENT;
                }
                break;
            case OGMR_ROLE_MODULATE:
                if (badScope ||
                    !validIndexSpan(n.data.modulate.channels, descriptor->channelCount)) {
                    return OGMR_STATUS_INVALID_ARGUMENT;
                }
                break;
            case OGMR_ROLE_PROPAGATE:
                if (badScope ||
                    !validIndexSpan(n.data.propagate.modifiers, descriptor->channelCount)) {
                    return OGMR_STATUS_INVALID_ARGUMENT;
                }
                break;
            case OGMR_ROLE_GATE:
                if (badScope ||
                    !validIndexSpan(n.data.gate.aspects, descriptor->channelCount)) {
                    return OGMR_STATUS_INVALID_ARGUMENT;
                }
                break;
            default:
                break;
        }
    }
    try {
        std::string lexId(toSv(descriptor->lexiconId));
        JsonValue raw = spellDescriptorToJson(*descriptor, registry->core);
        SpellData sp = canonicalizeSpell(raw, &registry->core, lexId);
        bindSpellConceptIds(sp, registry->core);
        OgmrHash h = spellHash(sp);
        auto* impl = registry->alloc.create<OgmrSpellImpl>(registry->alloc, registry, std::move(lexId), std::move(sp), h);
        if (!impl) return OGMR_STATUS_OUT_OF_MEMORY;
        *outSpell = impl;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrRegistryCreateSpellFromJson(
    OgmrRegistry registry,
    OgmrStringView lexiconId,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics,
    OgmrSpell* outSpell
) {
    if (outSpell) *outSpell = nullptr;
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!outSpell) return OGMR_STATUS_INVALID_ARGUMENT;
    try {
        std::string err;
        auto parsed = parseJson(toSv(json), registry->alloc, &err);
        if (!parsed) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PARSE_ERROR, {}, err);
            return OGMR_STATUS_PARSE_ERROR;
        }
        std::string lexId(toSv(lexiconId));
        SpellData sp = canonicalizeSpell(*parsed, &registry->core, lexId);
        bindSpellConceptIds(sp, registry->core);
        OgmrHash h = spellHash(sp);
        auto* impl = registry->alloc.create<OgmrSpellImpl>(registry->alloc, registry, std::move(lexId), std::move(sp), h);
        if (!impl) return OGMR_STATUS_OUT_OF_MEMORY;
        *outSpell = impl;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

void OGMR_CALL ogmrSpellAddRef(OgmrSpell spell) {
    if (spell) spell->addRef();
}

void OGMR_CALL ogmrSpellRelease(OgmrSpell spell) {
    if (spell) spell->release();
}

void OGMR_CALL ogmrSpellGetHash(OgmrSpell spell, OgmrHash* outHash) {
    if (!outHash) return;
    if (spell) *outHash = spell->hash;
    else std::memset(outHash->bytes, 0, sizeof(outHash->bytes));
}

OgmrStatus OGMR_CALL ogmrSpellExportCanonicalJson(OgmrSpell spell, OgmrWriteCallback write, void* userdata) {
    if (!spell) return OGMR_STATUS_INVALID_HANDLE;
    if (!write) return OGMR_STATUS_INVALID_ARGUMENT;
    try {
        return writeStringOut(canonicalJson(spellToJson(spell->spell)), write, userdata);
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

/* ---- 7.7 Magic ---------------------------------------------------------------------------- */

OgmrStatus OGMR_CALL ogmrRegistryCreateMagicFromJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics,
    OgmrMagic* outMagic
) {
    if (outMagic) *outMagic = nullptr;
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!outMagic) return OGMR_STATUS_INVALID_ARGUMENT;
    try {
        std::string err;
        auto parsed = parseJson(toSv(json), registry->alloc, &err);
        if (!parsed) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PARSE_ERROR, {}, err);
            return OGMR_STATUS_PARSE_ERROR;
        }
        MagicData m = canonicalizeMagic(*parsed, &registry->core);
        OgmrHash h = magicHash(m);
        auto* impl = registry->alloc.create<OgmrMagicImpl>(registry->alloc, registry, std::move(m), h);
        if (!impl) return OGMR_STATUS_OUT_OF_MEMORY;
        *outMagic = impl;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrRegistryComposeMagic(
    OgmrRegistry registry,
    const OgmrMagicComposeDescriptor* descriptor,
    const OgmrDiagnosticSink* /*diagnostics*/,
    OgmrMagic* outMagic
) {
    if (outMagic) *outMagic = nullptr;
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outMagic) return OGMR_STATUS_INVALID_ARGUMENT;
    if ((descriptor->defCount > 0 && !descriptor->defs) ||
        (descriptor->instanceCount > 0 && !descriptor->instances) ||
        (descriptor->linkCount > 0 && !descriptor->links)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    try {
        JsonValue raw = JsonValue::makeObject();
        raw.set("format", JsonValue(std::string(kFormat)));
        std::string defaultLex;
        if (descriptor->defCount > 0) {
            if (!descriptor->defs[0]) return OGMR_STATUS_INVALID_HANDLE;
            defaultLex = descriptor->defs[0]->lexicon;
        }
        raw.set("lexicon", JsonValue(defaultLex));

        JsonValue::Array defsArr;
        defsArr.reserve(descriptor->defCount);
        for (size_t i = 0; i < descriptor->defCount; ++i) {
            if (!descriptor->defs[i]) return OGMR_STATUS_INVALID_HANDLE;
            JsonValue dj = spellToJson(descriptor->defs[i]->spell);
            if (!descriptor->defs[i]->lexicon.empty() && descriptor->defs[i]->lexicon != defaultLex) {
                dj.set("lexicon", JsonValue(descriptor->defs[i]->lexicon));
            }
            defsArr.push_back(std::move(dj));
        }
        raw.set("defs", JsonValue(std::move(defsArr)));

        JsonValue::Array instArr;
        instArr.reserve(descriptor->instanceCount);
        JsonValue::Array entryArr;
        entryArr.reserve(descriptor->instanceCount);
        for (size_t i = 0; i < descriptor->instanceCount; ++i) {
            const auto& inst = descriptor->instances[i];
            JsonValue io = JsonValue::makeObject();
            io.set("spell", JsonValue(static_cast<double>(inst.defIndex)));
            io.set("join", JsonValue(inst.join == OGMR_JOIN_ALL ? "all" : "each"));
            io.set("window", JsonValue(inst.window));
            instArr.push_back(std::move(io));
            entryArr.emplace_back(inst.entryWeight);
        }
        raw.set("instances", JsonValue(std::move(instArr)));
        raw.set("entry", JsonValue(std::move(entryArr)));

        JsonValue::Array linksArr;
        linksArr.reserve(descriptor->linkCount);
        for (size_t i = 0; i < descriptor->linkCount; ++i) {
            const auto& l = descriptor->links[i];
            JsonValue lo = JsonValue::makeObject();
            JsonValue fr = JsonValue::makeObject();
            fr.set("instance", JsonValue(static_cast<double>(l.fromInstance)));
            fr.set("port", JsonValue(static_cast<double>(l.fromPort)));
            lo.set("from", std::move(fr));
            lo.set("to", JsonValue(static_cast<double>(l.toInstance)));
            lo.set("weight", JsonValue(l.weight));
            linksArr.push_back(std::move(lo));
        }
        raw.set("links", JsonValue(std::move(linksArr)));

        MagicData m = canonicalizeMagic(raw, &registry->core);
        OgmrHash h = magicHash(m);
        auto* impl = registry->alloc.create<OgmrMagicImpl>(registry->alloc, registry, std::move(m), h);
        if (!impl) return OGMR_STATUS_OUT_OF_MEMORY;
        *outMagic = impl;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

void OGMR_CALL ogmrMagicAddRef(OgmrMagic magic) {
    if (magic) magic->addRef();
}

void OGMR_CALL ogmrMagicRelease(OgmrMagic magic) {
    if (magic) magic->release();
}

void OGMR_CALL ogmrMagicGetHash(OgmrMagic magic, OgmrHash* outHash) {
    if (!outHash) return;
    if (magic) *outHash = magic->hash;
    else std::memset(outHash->bytes, 0, sizeof(outHash->bytes));
}

OgmrStatus OGMR_CALL ogmrMagicVerifyPins(
    OgmrMagic magic,
    OgmrRegistry registry,
    const OgmrDiagnosticSink* diagnostics
) {
    if (!magic || !registry) return OGMR_STATUS_INVALID_HANDLE;
    try {
        for (const auto& [id, h] : magic->magic.pins) {
            const auto* regH = registry->core.hashHex(id);
            if (!regH || *regH != h) {
                emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PIN_MISMATCH, "pins." + id,
                         "lexicon pin mismatch for '" + id + "'");
                return OGMR_STATUS_PIN_MISMATCH;
            }
        }
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrMagicExportCanonicalJson(OgmrMagic magic, OgmrWriteCallback write, void* userdata) {
    if (!magic) return OGMR_STATUS_INVALID_HANDLE;
    if (!write) return OGMR_STATUS_INVALID_ARGUMENT;
    try {
        return writeStringOut(canonicalJson(magicToJson(magic->magic)), write, userdata);
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

/* ---- 7.8 Adapter & Callback Sinks --------------------------------------------------------- */

OgmrStatus OGMR_CALL ogmrRegistryCreateAdapter(
    OgmrRegistry registry,
    const OgmrAdapterDescriptor* descriptor,
    const OgmrDiagnosticSink* diagnostics,
    OgmrAdapter* outAdapter
) {
    if (outAdapter) *outAdapter = nullptr;
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outAdapter) return OGMR_STATUS_INVALID_ARGUMENT;
    OgmrAdapterImpl* ad = nullptr;
    try {
        ad = registry->alloc.create<OgmrAdapterImpl>(registry->alloc, registry);
        if (!ad) return OGMR_STATUS_OUT_OF_MEMORY;
        OgmrStatus st = buildAdapterTables(*ad, *descriptor, diagnostics);
        if (st != OGMR_STATUS_OK) {
            ad->release();
            return st;
        }
        *outAdapter = ad;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        if (ad) ad->release();
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        if (ad) ad->release();
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

void OGMR_CALL ogmrAdapterAddRef(OgmrAdapter adapter) {
    if (adapter) adapter->addRef();
}

void OGMR_CALL ogmrAdapterRelease(OgmrAdapter adapter) {
    if (adapter) adapter->release();
}

void OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus) {
    if (!sink || !sink->target) return;
    try {
        sink->target->assign(locus.data, locus.size);
        sink->written = true;
    } catch (...) {
        sink->oom = true;
    }
}

void OGMR_CALL ogmrCarrierSinkSetLocus(OgmrCarrierSink sink, OgmrBytesView locus) {
    if (!sink) return;
    try {
        sink->locus.assign(locus.data, locus.size);
        sink->hasLocus = true;
    } catch (...) {
        sink->oom = true;
    }
}

void OGMR_CALL ogmrCarrierSinkAddContact(OgmrCarrierSink sink, OgmrBytesView contactLocus, OgmrStringView detail) {
    if (!sink) return;
    try {
        OgmrCarrierContactBuf buf(sink->alloc);
        buf.locus.assign(contactLocus.data, contactLocus.size);
        buf.detail = std::string(toSv(detail));
        sink->contacts.push_back(std::move(buf));
    } catch (...) {
        sink->oom = true;
    }
}

void OGMR_CALL ogmrCarrierSinkSetStopped(OgmrCarrierSink sink, OgmrBool stopped) {
    if (sink) sink->stopped = (stopped != OGMR_FALSE);
}

/* ---- 7.9 Perform & Run -------------------------------------------------------------------- */

OgmrStatus OGMR_CALL ogmrPerform(
    OgmrAdapter adapter,
    OgmrMagic magic,
    const OgmrPerformDescriptor* descriptor,
    const OgmrDiagnosticSink* diagnostics,
    OgmrRun* outRun
) {
    if (outRun) *outRun = nullptr;
    if (!adapter || !magic) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outRun) return OGMR_STATUS_INVALID_ARGUMENT;
    if (descriptor->locus.size > 0 && !descriptor->locus.data) return OGMR_STATUS_INVALID_ARGUMENT;
    OgmrRunImpl* run = nullptr;
    try {
        OgmrStatus pinSt = ogmrMagicVerifyPins(magic, adapter->reg, diagnostics);
        if (pinSt != OGMR_STATUS_OK) return pinSt;

        const double budget = clampVal(finiteOr(descriptor->budget, 0.0), 0.0, adapter->limits.maxBudget);
        run = adapter->alloc.create<OgmrRunImpl>(
            adapter->alloc,
            adapter,
            magic,
            budget,
            descriptor->source,
            descriptor->runId,
            /*trackLedger=*/false
        );
        if (!run) return OGMR_STATUS_OUT_OF_MEMORY;

        run->start(descriptor->locus);
        if (run->done) {
            AllocState a = std::move(run->alloc);
            a.destroy(run);
            *outRun = nullptr;
            return OGMR_STATUS_OK;
        }
        *outRun = run;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        if (run) {
            AllocState a = std::move(run->alloc);
            a.destroy(run);
        }
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        if (run) {
            AllocState a = std::move(run->alloc);
            a.destroy(run);
        }
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrRunTick(OgmrRun run, double dt) {
    if (!run) return OGMR_STATUS_INVALID_HANDLE;
    try {
        return run->step(dt);
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus OGMR_CALL ogmrRunCancel(OgmrRun run) {
    if (!run) return OGMR_STATUS_INVALID_HANDLE;
    try {
        return run->cancel();
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrBool OGMR_CALL ogmrRunIsDone(OgmrRun run) {
    return (!run || run->done) ? OGMR_TRUE : OGMR_FALSE;
}

void OGMR_CALL ogmrRunRelease(OgmrRun run) {
    if (!run) return;
    AllocState a = std::move(run->alloc);
    a.destroy(run);
}

} // extern "C"
