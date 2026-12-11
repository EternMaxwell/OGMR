#include "ogmr/ogmr.h"
#include "runtime.hpp"

#include <cstring>
#include <new>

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

} // namespace

extern "C" {

/* ---- 7.1 ABI Version & Library Info ------------------------------------------------------- */

uint32_t ogmrGetAbiVersion(void) {
    return OGMR_ABI_VERSION;
}

void ogmrGetSpecInfo(OgmrSpecInfo* outInfo) {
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

void ogmrGetDefaultSafetyLimits(OgmrSafetyLimits* outLimits) {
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

OgmrStatus ogmrCreateContext(const OgmrContextDescriptor* descriptor, OgmrContext* outContext) {
    if (!outContext) return OGMR_STATUS_INVALID_ARGUMENT;
    *outContext = nullptr;
    const OgmrAllocator* alcPtr = descriptor ? descriptor->allocator : nullptr;
    if (alcPtr && (!alcPtr->alloc || !alcPtr->free)) return OGMR_STATUS_INVALID_ARGUMENT;
    AllocState alc(alcPtr);
    try {
        auto* ctx = alc.create<OgmrContextImpl>(alc);
        if (!ctx) return OGMR_STATUS_OUT_OF_MEMORY;
        *outContext = ctx;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

void ogmrContextAddRef(OgmrContext context) {
    if (context) context->addRef();
}

void ogmrContextRelease(OgmrContext context) {
    if (context) context->release();
}

/* ---- 7.3 Lexicon & Bridge ----------------------------------------------------------------- */

OgmrStatus ogmrContextCreateLexicon(
    OgmrContext context,
    const OgmrLexiconDescriptor* descriptor,
    const OgmrDiagnosticSink* diagnostics,
    OgmrLexicon* outLexicon
) {
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outLexicon) return OGMR_STATUS_INVALID_ARGUMENT;
    if ((descriptor->extendsCount > 0 && !descriptor->extendsIds) ||
        (descriptor->conceptCount > 0 && !descriptor->concepts)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    *outLexicon = nullptr;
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
    }
}

OgmrStatus ogmrContextCreateLexiconFromJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics,
    OgmrLexicon* outLexicon
) {
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!outLexicon) return OGMR_STATUS_INVALID_ARGUMENT;
    *outLexicon = nullptr;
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

void ogmrLexiconAddRef(OgmrLexicon lexicon) {
    if (lexicon) lexicon->addRef();
}

void ogmrLexiconRelease(OgmrLexicon lexicon) {
    if (lexicon) lexicon->release();
}

OgmrStatus ogmrContextCreateBridge(
    OgmrContext context,
    const OgmrBridgeDescriptor* descriptor,
    const OgmrDiagnosticSink* diagnostics,
    OgmrBridge* outBridge
) {
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outBridge) return OGMR_STATUS_INVALID_ARGUMENT;
    if (descriptor->mappingCount > 0 && !descriptor->mappings) return OGMR_STATUS_INVALID_ARGUMENT;
    *outBridge = nullptr;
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
    }
}

OgmrStatus ogmrContextCreateBridgeFromJson(
    OgmrContext context,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics,
    OgmrBridge* outBridge
) {
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!outBridge) return OGMR_STATUS_INVALID_ARGUMENT;
    *outBridge = nullptr;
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

void ogmrBridgeAddRef(OgmrBridge bridge) {
    if (bridge) bridge->addRef();
}

void ogmrBridgeRelease(OgmrBridge bridge) {
    if (bridge) bridge->release();
}

/* ---- 7.4 Registry ------------------------------------------------------------------------- */

OgmrStatus ogmrContextCreateRegistry(
    OgmrContext context,
    const OgmrRegistryDescriptor* descriptor,
    const OgmrDiagnosticSink* diagnostics,
    OgmrRegistry* outRegistry
) {
    if (!context) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outRegistry) return OGMR_STATUS_INVALID_ARGUMENT;
    if ((descriptor->lexiconCount > 0 && !descriptor->lexicons) ||
        (descriptor->bridgeCount > 0 && !descriptor->bridges)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    *outRegistry = nullptr;
    try {
        LexiconRegistryCore core;
        for (size_t i = 0; i < descriptor->lexiconCount; ++i) {
            if (!descriptor->lexicons[i]) return OGMR_STATUS_INVALID_HANDLE;
            std::vector<std::string> errs;
            if (!core.addJson(descriptor->lexicons[i]->rawJson, errs)) {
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

void ogmrRegistryAddRef(OgmrRegistry registry) {
    if (registry) registry->addRef();
}

void ogmrRegistryRelease(OgmrRegistry registry) {
    if (registry) registry->release();
}

OgmrConceptId ogmrRegistryFindConcept(OgmrRegistry registry, OgmrStringView conceptRef) {
    if (!registry) return OGMR_CONCEPT_ID_INVALID;
    return registry->core.findConceptId(toSv(conceptRef));
}

OgmrStatus ogmrRegistryGetLexiconHash(OgmrRegistry registry, OgmrStringView lexiconId, OgmrHash* outHash) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!outHash) return OGMR_STATUS_INVALID_ARGUMENT;
    const auto* h = registry->core.hashBytes(std::string(toSv(lexiconId)));
    if (!h) return OGMR_STATUS_NOT_FOUND;
    *outHash = *h;
    return OGMR_STATUS_OK;
}

/* ---- 7.5 Standalone Schema Validation ----------------------------------------------------- */

OgmrStatus ogmrContextValidateLexiconJson(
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

OgmrStatus ogmrRegistryValidateLexiconJson(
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

OgmrStatus ogmrRegistryValidateBridgeJson(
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

OgmrStatus ogmrRegistryValidateSpellJson(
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

OgmrStatus ogmrRegistryValidateMagicJson(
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

OgmrStatus ogmrRegistryCreateSpell(
    OgmrRegistry registry,
    const OgmrSpellDescriptor* descriptor,
    const OgmrDiagnosticSink* /*diagnostics*/,
    OgmrSpell* outSpell
) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outSpell) return OGMR_STATUS_INVALID_ARGUMENT;
    if ((descriptor->nodeCount > 0 && !descriptor->nodes) ||
        (descriptor->entryCount > 0 && !descriptor->entry) ||
        (descriptor->edgeCount > 0 && !descriptor->edges)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    *outSpell = nullptr;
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

OgmrStatus ogmrRegistryCreateSpellFromJson(
    OgmrRegistry registry,
    OgmrStringView lexiconId,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics,
    OgmrSpell* outSpell
) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!outSpell) return OGMR_STATUS_INVALID_ARGUMENT;
    *outSpell = nullptr;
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

void ogmrSpellAddRef(OgmrSpell spell) {
    if (spell) spell->addRef();
}

void ogmrSpellRelease(OgmrSpell spell) {
    if (spell) spell->release();
}

void ogmrSpellGetHash(OgmrSpell spell, OgmrHash* outHash) {
    if (!outHash) return;
    if (spell) *outHash = spell->hash;
    else std::memset(outHash->bytes, 0, sizeof(outHash->bytes));
}

OgmrStatus ogmrSpellExportCanonicalJson(OgmrSpell spell, OgmrWriteCallback write, void* userdata) {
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

OgmrStatus ogmrRegistryCreateMagicFromJson(
    OgmrRegistry registry,
    OgmrStringView json,
    const OgmrDiagnosticSink* diagnostics,
    OgmrMagic* outMagic
) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!outMagic) return OGMR_STATUS_INVALID_ARGUMENT;
    *outMagic = nullptr;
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

OgmrStatus ogmrRegistryComposeMagic(
    OgmrRegistry registry,
    const OgmrMagicComposeDescriptor* descriptor,
    const OgmrDiagnosticSink* /*diagnostics*/,
    OgmrMagic* outMagic
) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outMagic) return OGMR_STATUS_INVALID_ARGUMENT;
    if ((descriptor->defCount > 0 && !descriptor->defs) ||
        (descriptor->instanceCount > 0 && !descriptor->instances) ||
        (descriptor->linkCount > 0 && !descriptor->links)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    *outMagic = nullptr;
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
        JsonValue::Array entryArr;
        for (size_t i = 0; i < descriptor->instanceCount; ++i) {
            const auto& inst = descriptor->instances[i];
            JsonValue io = JsonValue::makeObject();
            io.set("spell", JsonValue(static_cast<int>(inst.defIndex)));
            io.set("join", JsonValue(inst.join == OGMR_JOIN_ALL ? "all" : "each"));
            io.set("window", JsonValue(inst.window));
            instArr.push_back(std::move(io));
            entryArr.emplace_back(inst.entryWeight);
        }
        raw.set("instances", JsonValue(std::move(instArr)));
        raw.set("entry", JsonValue(std::move(entryArr)));

        JsonValue::Array linksArr;
        for (size_t i = 0; i < descriptor->linkCount; ++i) {
            const auto& l = descriptor->links[i];
            JsonValue lo = JsonValue::makeObject();
            JsonValue fr = JsonValue::makeObject();
            fr.set("instance", JsonValue(static_cast<int>(l.fromInstance)));
            fr.set("port", JsonValue(static_cast<int>(l.fromPort)));
            lo.set("from", std::move(fr));
            lo.set("to", JsonValue(static_cast<int>(l.toInstance)));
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

void ogmrMagicAddRef(OgmrMagic magic) {
    if (magic) magic->addRef();
}

void ogmrMagicRelease(OgmrMagic magic) {
    if (magic) magic->release();
}

void ogmrMagicGetHash(OgmrMagic magic, OgmrHash* outHash) {
    if (!outHash) return;
    if (magic) *outHash = magic->hash;
    else std::memset(outHash->bytes, 0, sizeof(outHash->bytes));
}

OgmrStatus ogmrMagicVerifyPins(
    OgmrMagic magic,
    OgmrRegistry registry,
    const OgmrDiagnosticSink* diagnostics
) {
    if (!magic || !registry) return OGMR_STATUS_INVALID_HANDLE;
    for (const auto& [id, h] : magic->magic.pins) {
        const auto* regH = registry->core.hashHex(id);
        if (!regH || *regH != h) {
            emitDiag(diagnostics, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_PIN_MISMATCH, "pins." + id,
                     "lexicon pin mismatch for '" + id + "'");
            return OGMR_STATUS_PIN_MISMATCH;
        }
    }
    return OGMR_STATUS_OK;
}

OgmrStatus ogmrMagicExportCanonicalJson(OgmrMagic magic, OgmrWriteCallback write, void* userdata) {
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

OgmrStatus ogmrRegistryCreateAdapter(
    OgmrRegistry registry,
    const OgmrAdapterDescriptor* descriptor,
    const OgmrDiagnosticSink* diagnostics,
    OgmrAdapter* outAdapter
) {
    if (!registry) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outAdapter) return OGMR_STATUS_INVALID_ARGUMENT;
    *outAdapter = nullptr;
    try {
        auto* ad = registry->alloc.create<OgmrAdapterImpl>(registry->alloc, registry);
        if (!ad) return OGMR_STATUS_OUT_OF_MEMORY;
        OgmrStatus st = buildAdapterTables(*ad, *descriptor, diagnostics);
        if (st != OGMR_STATUS_OK) {
            ad->release();
            return st;
        }
        *outAdapter = ad;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

void ogmrAdapterAddRef(OgmrAdapter adapter) {
    if (adapter) adapter->addRef();
}

void ogmrAdapterRelease(OgmrAdapter adapter) {
    if (adapter) adapter->release();
}

void ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus) {
    if (!sink || !sink->target) return;
    sink->target->assign(locus.data, locus.size);
    sink->written = true;
}

void ogmrCarrierSinkSetLocus(OgmrCarrierSink sink, OgmrBytesView locus) {
    if (!sink) return;
    sink->locus.assign(locus.data, locus.size);
    sink->hasLocus = true;
}

void ogmrCarrierSinkAddContact(OgmrCarrierSink sink, OgmrBytesView contactLocus, OgmrStringView detail) {
    if (!sink) return;
    OgmrCarrierContactBuf buf(sink->alloc);
    buf.locus.assign(contactLocus.data, contactLocus.size);
    buf.detail = std::string(toSv(detail));
    sink->contacts.push_back(std::move(buf));
}

void ogmrCarrierSinkSetStopped(OgmrCarrierSink sink, OgmrBool stopped) {
    if (sink) sink->stopped = (stopped != OGMR_FALSE);
}

/* ---- 7.9 Perform & Run -------------------------------------------------------------------- */

OgmrStatus ogmrPerform(
    OgmrAdapter adapter,
    OgmrMagic magic,
    const OgmrPerformDescriptor* descriptor,
    void* execUserdata,
    const OgmrDiagnosticSink* diagnostics,
    OgmrRun* outRun
) {
    if (!adapter || !magic) return OGMR_STATUS_INVALID_HANDLE;
    if (!descriptor || !outRun) return OGMR_STATUS_INVALID_ARGUMENT;
    if (descriptor->locus.size > 0 && !descriptor->locus.data) return OGMR_STATUS_INVALID_ARGUMENT;
    *outRun = nullptr;
    try {
        OgmrStatus pinSt = ogmrMagicVerifyPins(magic, adapter->reg, diagnostics);
        if (pinSt != OGMR_STATUS_OK) return pinSt;

        const double budget = clampVal(finiteOr(descriptor->budget, 0.0), 0.0, adapter->limits.maxBudget);
        auto* run = adapter->alloc.create<OgmrRunImpl>(
            adapter->alloc,
            adapter,
            magic,
            budget,
            descriptor->source,
            descriptor->runId
        );
        if (!run) return OGMR_STATUS_OUT_OF_MEMORY;

        run->start(descriptor->locus, execUserdata);
        if (run->done) {
            AllocState a = run->alloc;
            a.destroy(run);
            *outRun = nullptr;
            return OGMR_STATUS_OK;
        }
        *outRun = run;
        return OGMR_STATUS_OK;
    } catch (const std::bad_alloc&) {
        return OGMR_STATUS_OUT_OF_MEMORY;
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus ogmrRunTick(OgmrRun run, double dt, void* execUserdata) {
    if (!run) return OGMR_STATUS_INVALID_HANDLE;
    try {
        return run->step(dt, execUserdata);
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrStatus ogmrRunCancel(OgmrRun run, void* execUserdata) {
    if (!run) return OGMR_STATUS_INVALID_HANDLE;
    try {
        return run->cancel(execUserdata);
    } catch (...) {
        return OGMR_STATUS_INTERNAL_ERROR;
    }
}

OgmrBool ogmrRunIsDone(OgmrRun run) {
    return (!run || run->done) ? OGMR_TRUE : OGMR_FALSE;
}

void ogmrRunRelease(OgmrRun run) {
    if (!run) return;
    AllocState a = run->alloc;
    a.destroy(run);
}

} // extern "C"
