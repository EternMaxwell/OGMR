#include "ogmr/ogmr.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

/* ---- Custom Allocator Accounting ---------------------------------------------------------- */

typedef struct CountingAlloc {
    size_t allocCalls;
    size_t freeCalls;
    size_t liveBytes;
} CountingAlloc;

static void* OGMR_CALL ca_alloc(void* ud, size_t size, size_t align) {
    CountingAlloc* ca = (CountingAlloc*)ud;
    (void)align;
    ca->allocCalls++;
    ca->liveBytes += size;
    return malloc(size);
}

static void* OGMR_CALL ca_realloc(void* ud, void* ptr, size_t oldSize, size_t newSize, size_t align) {
    CountingAlloc* ca = (CountingAlloc*)ud;
    (void)align;
    ca->liveBytes = ca->liveBytes - oldSize + newSize;
    return realloc(ptr, newSize);
}

static void OGMR_CALL ca_free(void* ud, void* ptr, size_t size, size_t align) {
    CountingAlloc* ca = (CountingAlloc*)ud;
    (void)align;
    ca->freeCalls++;
    ca->liveBytes -= size;
    free(ptr);
}

/* ---- Shared Pure-C World Fixtures --------------------------------------------------------- */

typedef struct CLocus2D {
    double x;
    double y;
} CLocus2D;

typedef struct CWorldState {
    OgmrConceptId heatId;
    OgmrConceptId hasteId;
    OgmrConceptId sphereId;
    double heatDelivered;
    double lastScopeArg;
    int scopeInvariantFailed;
    int carriersLaunched;
    int carriersReleased;
    int modifiersApplied;
    int modifiersRevoked;
    int mergeCalls;
    int ticks;
    double carrierX;
    int reentrantAttempted;
    OgmrStatus reentrantStatus;
    OgmrRun activeRun;
} CWorldState;

static OgmrReceipt OGMR_CALL cw_deliver(void* ud, const OgmrDelivery* d) {
    CWorldState* w = (CWorldState*)ud;
    if (d->conceptId == w->heatId) {
        w->heatDelivered += d->amount;
    }
    if (d->scope.conceptId == OGMR_CONCEPT_ID_INVALID) {
        if (d->scope.argCount != 0 || d->scope.args != NULL) w->scopeInvariantFailed = 1;
    } else {
        if (w->sphereId != OGMR_CONCEPT_ID_INVALID && d->scope.conceptId != w->sphereId) {
            w->scopeInvariantFailed = 1;
        }
        if (d->scope.argCount > 0) {
            if (!d->scope.args) w->scopeInvariantFailed = 1;
            else w->lastScopeArg = d->scope.args[0];
        }
    }
    if (w->activeRun && !w->reentrantAttempted) {
        w->reentrantAttempted = 1;
        w->reentrantStatus = ogmrRunTick(w->activeRun, 0.1);
    }
    OgmrReceipt rc = { fabs(d->amount) };
    return rc;
}

static double OGMR_CALL cw_sense(void* ud, const OgmrSenseQuery* q) {
    (void)ud;
    (void)q;
    return 0.0;
}

static OgmrModifierResult OGMR_CALL cw_apply_mod(void* ud, const OgmrModifierApplication* app) {
    CWorldState* w = (CWorldState*)ud;
    if (app->scope.conceptId == OGMR_CONCEPT_ID_INVALID &&
        (app->scope.argCount != 0 || app->scope.args != NULL)) {
        w->scopeInvariantFailed = 1;
    }
    if (app->conceptId != w->hasteId) return OGMR_MODIFIER_REJECTED;
    w->modifiersApplied++;
    OgmrModifierResult res = { OGMR_TRUE, 11u, 1.0 };
    return res;
}

static void OGMR_CALL cw_move_mod(void* ud, OgmrModifierHandle h, OgmrBytesView locus) {
    (void)ud;
    (void)h;
    (void)locus;
}

static void OGMR_CALL cw_revoke_mod(void* ud, OgmrModifierHandle h) {
    CWorldState* w = (CWorldState*)ud;
    if (h == 11u) w->modifiersRevoked++;
}

static OgmrCarrierLaunchResult OGMR_CALL cw_launch(void* ud, const OgmrCarrierLaunch* l) {
    CWorldState* w = (CWorldState*)ud;
    if (l->scope.conceptId == OGMR_CONCEPT_ID_INVALID &&
        (l->scope.argCount != 0 || l->scope.args != NULL)) {
        w->scopeInvariantFailed = 1;
    }
    CLocus2D loc = { 0.0, 0.0 };
    if (l->locus.data && l->locus.size == sizeof(CLocus2D)) memcpy(&loc, l->locus.data, sizeof(CLocus2D));
    w->carrierX = loc.x;
    w->carriersLaunched++;
    OgmrCarrierLaunchResult res = { OGMR_TRUE, 42u };
    return res;
}

static OgmrBool OGMR_CALL cw_track(void* ud, OgmrCarrierHandle h, OgmrCarrierSink sink) {
    CWorldState* w = (CWorldState*)ud;
    if (h != 42u) return OGMR_FALSE;
    w->ticks++;
    w->carrierX += 2.0;
    CLocus2D cur = { w->carrierX, 0.0 };
    ogmrCarrierSinkSetLocus(sink, OGMR_INIT(OgmrBytesView){ &cur, sizeof(cur) });
    if (w->ticks >= 3) {
        ogmrCarrierSinkAddContact(sink, OGMR_INIT(OgmrBytesView){ &cur, sizeof(cur) }, OGMR_CSTR("wall"));
        ogmrCarrierSinkSetStopped(sink, OGMR_TRUE);
    } else {
        ogmrCarrierSinkSetStopped(sink, OGMR_FALSE);
    }
    return OGMR_TRUE;
}

static void OGMR_CALL cw_release(void* ud, OgmrCarrierHandle h) {
    CWorldState* w = (CWorldState*)ud;
    if (h == 42u) w->carriersReleased++;
}

static OgmrBool OGMR_CALL cw_merge(void* ud, const OgmrLocusMergeEntry* entries, size_t n, OgmrLocusSink out) {
    CWorldState* w = (CWorldState*)ud;
    w->mergeCalls++;
    double wx = 0.0, wy = 0.0, total = 0.0;
    for (size_t i = 0; i < n; ++i) {
        if (entries[i].locus.data && entries[i].locus.size == sizeof(CLocus2D)) {
            CLocus2D pt;
            memcpy(&pt, entries[i].locus.data, sizeof(pt));
            wx += pt.x * entries[i].weight;
            wy += pt.y * entries[i].weight;
            total += entries[i].weight;
        }
    }
    if (total <= 0.0) return OGMR_FALSE;
    CLocus2D avg = { wx / total, wy / total };
    ogmrLocusSinkWrite(out, OGMR_INIT(OgmrBytesView){ &avg, sizeof(avg) });
    return OGMR_TRUE;
}

static OgmrBool OGMR_CALL write_count_cb(const uint8_t* data, size_t size, void* ud) {
    (void)data;
    *(size_t*)ud += size;
    return OGMR_TRUE;
}

static OgmrBool OGMR_CALL write_abort_cb(const uint8_t* data, size_t size, void* ud) {
    (void)data;
    (void)size;
    (void)ud;
    return OGMR_FALSE;
}

static void OGMR_CALL diag_counter_cb(
    OgmrDiagnosticSeverity sev,
    OgmrStatus st,
    OgmrStringView path,
    OgmrStringView msg,
    void* ud
) {
    (void)sev;
    (void)st;
    (void)path;
    (void)msg;
    (*(int*)ud)++;
}

/* ---- Exported Pure-C11 Test Scenarios (invoked by test_c_api_gtest.cpp) ------------------- */

int c_test_abi_info_and_defaults(void) {
    if (ogmrGetAbiVersion() != OGMR_ABI_VERSION) return 1;

    /* NULL queries must be safe no-ops */
    ogmrGetSpecInfo(NULL);
    ogmrGetDefaultSafetyLimits(NULL);

    OgmrSpecInfo info;
    memset(&info, 0, sizeof(info));
    ogmrGetSpecInfo(&info);
    if (info.abiVersion != OGMR_ABI_VERSION) return 2;
    if (!info.format.data || strcmp(info.format.data, "ogmr/0.8") != 0) return 3;
    if (!info.lexiconFormat.data || strcmp(info.lexiconFormat.data, "ogmr-lexicon/0.7") != 0) return 4;
    if (!info.bridgeFormat.data || strcmp(info.bridgeFormat.data, "ogmr-bridge/0.1") != 0) return 5;
    if (info.spellNodes != info.spellDrivers + info.spellLeaves) return 6;
    if (info.channels == 0 || info.aspects == 0 || info.scopeParams == 0) return 7;
    if (info.maxMacroParams == 0 || info.maxMacroNesting == 0) return 8;

    OgmrSafetyLimits lim;
    memset(&lim, 0, sizeof(lim));
    ogmrGetDefaultSafetyLimits(&lim);
    if (!(lim.maxBudget > 0.0) || lim.maxCarriers == 0 || lim.maxActivationsPerTick == 0 ||
        lim.maxDeliveriesPerTick == 0 || lim.maxProcesses == 0 ||
        !(lim.maxDuration > 0.0) || !(lim.maxTickDt > 0.0)) {
        return 9;
    }
    if (sizeof(void*) == 8) {
        if (sizeof(OgmrIndexSpan) != 8) return 10;
        if (sizeof(OgmrScopeUse) != 16) return 11;
        if (sizeof(OgmrBridgeMappingDesc) != 24) return 12;
        if (sizeof(OgmrBridgeDescriptor) != 80) return 13;
        if (sizeof(OgmrConceptDesc) != 104) return 14;
        if (sizeof(OgmrLexiconDescriptor) != 288) return 15;
        if (sizeof(OgmrFlowNodeDesc) != 80) return 16;
        if (sizeof(OgmrSpellDescriptor) != 96) return 17;
        if (sizeof(OgmrMagicInstanceDesc) != 24) return 18;
        if (sizeof(OgmrDelivery) != 88) return 19;
        if (sizeof(OgmrSenseQuery) != 72) return 20;
        if (sizeof(OgmrModifierApplication) != 64) return 21;
        if (sizeof(OgmrCarrierLaunch) != 72) return 22;
        if (sizeof(OgmrEvent) != 88) return 23;
    }
    return 0;
}

int c_test_error_codes_and_validation(void) {
    /* Invalid allocator (missing free) -- stale outContext must be cleared to NULL */
    OgmrAllocator badAlc = { ca_alloc, NULL, NULL, NULL, NULL };
    OgmrContextDescriptor badCtxDesc = { &badAlc };
    OgmrContext ctx = (OgmrContext)(uintptr_t)0x1;
    if (ogmrCreateContext(&badCtxDesc, &ctx) != OGMR_STATUS_INVALID_ARGUMENT || ctx != NULL) return 1;
    if (ogmrCreateContext(NULL, NULL) != OGMR_STATUS_INVALID_ARGUMENT) return 2;

    /* Invalid handles across API */
    if (ogmrRunTick(NULL, 0.1) != OGMR_STATUS_INVALID_HANDLE) return 3;
    if (ogmrRunCancel(NULL) != OGMR_STATUS_INVALID_HANDLE) return 4;
    if (ogmrRunIsDone(NULL) != OGMR_TRUE) return 5;
    if (ogmrContextValidateLexiconJson(NULL, OGMR_CSTR("{}"), NULL) != OGMR_STATUS_INVALID_HANDLE) return 6;
    if (ogmrRegistryValidateSpellJson(NULL, OGMR_CSTR("a"), OGMR_CSTR("{}"), NULL) != OGMR_STATUS_INVALID_HANDLE) return 7;
    if (ogmrRegistryValidateMagicJson(NULL, OGMR_CSTR("{}"), NULL) != OGMR_STATUS_INVALID_HANDLE) return 8;
    if (ogmrSpellExportCanonicalJson(NULL, write_count_cb, NULL) != OGMR_STATUS_INVALID_HANDLE) return 9;
    if (ogmrMagicExportCanonicalJson(NULL, write_count_cb, NULL) != OGMR_STATUS_INVALID_HANDLE) return 10;
    if (ogmrMagicVerifyPins(NULL, NULL, NULL) != OGMR_STATUS_INVALID_HANDLE) return 11;

    /* Output handle pointers must be cleared to NULL unconditionally on entry */
    {
        OgmrLexicon staleLex = (OgmrLexicon)(uintptr_t)0x1;
        if (ogmrContextCreateLexicon(NULL, NULL, NULL, &staleLex) != OGMR_STATUS_INVALID_HANDLE || staleLex != NULL) {
            return 28;
        }
        OgmrRun staleRun = (OgmrRun)(uintptr_t)0x1;
        if (ogmrPerform(NULL, NULL, NULL, NULL, &staleRun) != OGMR_STATUS_INVALID_HANDLE || staleRun != NULL) {
            return 29;
        }
    }

    if (ogmrCreateContext(NULL, &ctx) != OGMR_STATUS_OK || !ctx) return 12;

    /* Parse error + diagnostic callback */
    int diagCount = 0;
    OgmrDiagnosticSink diag = { diag_counter_cb, &diagCount };
    OgmrLexicon badLex = NULL;
    if (ogmrContextCreateLexiconFromJson(ctx, OGMR_CSTR("{bad"), &diag, &badLex) != OGMR_STATUS_PARSE_ERROR) {
        ogmrContextRelease(ctx);
        return 13;
    }
    if (diagCount == 0) {
        ogmrContextRelease(ctx);
        return 14;
    }

    /* Schema error vs valid lexicon + child lexicon validation */
    const char* parentJson =
        "{\"format\":\"ogmr-lexicon/0.7\",\"id\":\"c.err\",\"version\":\"1.0\","
        "\"concepts\":[{\"kind\":\"signal\",\"name\":\"heat\",\"cost\":1}]}";
    const char* childJson =
        "{\"format\":\"ogmr-lexicon/0.7\",\"id\":\"c.err.sub\",\"version\":\"1.0\","
        "\"extends\":[\"c.err\"],"
        "\"concepts\":[{\"kind\":\"signal\",\"name\":\"ember\",\"cost\":1,"
        "\"refines\":{\"parent\":\"c.err:heat\",\"sign\":1}}]}";

    if (ogmrContextValidateLexiconJson(ctx, OGMR_CSTR(parentJson), NULL) != OGMR_STATUS_OK) {
        ogmrContextRelease(ctx);
        return 15;
    }
    if (ogmrContextValidateLexiconJson(ctx, OGMR_CSTR(childJson), NULL) != OGMR_STATUS_SCHEMA_ERROR) {
        ogmrContextRelease(ctx);
        return 16;
    }

    OgmrLexicon parentLex = NULL;
    if (ogmrContextCreateLexiconFromJson(ctx, OGMR_CSTR(parentJson), NULL, &parentLex) != OGMR_STATUS_OK) {
        ogmrContextRelease(ctx);
        return 17;
    }

    /* Lexicon error in registry (unknown parent) */
    OgmrLexicon orphanChild = NULL;
    if (ogmrContextCreateLexiconFromJson(ctx, OGMR_CSTR(childJson), NULL, &orphanChild) != OGMR_STATUS_OK) {
        ogmrLexiconRelease(parentLex);
        ogmrContextRelease(ctx);
        return 18;
    }
    OgmrRegistryDescriptor badRegDesc = OGMR_REGISTRY_DESCRIPTOR_INIT;
    badRegDesc.lexicons = &orphanChild;
    badRegDesc.lexiconCount = 1;
    OgmrRegistry badReg = NULL;
    if (ogmrContextCreateRegistry(ctx, &badRegDesc, NULL, &badReg) != OGMR_STATUS_LEXICON_ERROR) {
        ogmrLexiconRelease(orphanChild);
        ogmrLexiconRelease(parentLex);
        ogmrContextRelease(ctx);
        return 19;
    }
    ogmrLexiconRelease(orphanChild);

    /* Valid registry -> child validation succeeds, NOT_FOUND on missing lexicon hash, ADAPTER_ERROR on partial vtable */
    OgmrRegistryDescriptor regDesc = OGMR_REGISTRY_DESCRIPTOR_INIT;
    regDesc.lexicons = &parentLex;
    regDesc.lexiconCount = 1;
    OgmrRegistry reg = NULL;
    if (ogmrContextCreateRegistry(ctx, &regDesc, NULL, &reg) != OGMR_STATUS_OK) {
        ogmrLexiconRelease(parentLex);
        ogmrContextRelease(ctx);
        return 20;
    }
    ogmrLexiconRelease(parentLex);

    if (ogmrRegistryValidateLexiconJson(reg, OGMR_CSTR(childJson), NULL) != OGMR_STATUS_OK) {
        ogmrRegistryRelease(reg);
        ogmrContextRelease(ctx);
        return 21;
    }

    OgmrHash h;
    if (ogmrRegistryGetLexiconHash(reg, OGMR_CSTR("missing"), &h) != OGMR_STATUS_NOT_FOUND) {
        ogmrRegistryRelease(reg);
        ogmrContextRelease(ctx);
        return 22;
    }
    if (ogmrRegistryGetLexiconHash(reg, OGMR_CSTR("c.err"), &h) != OGMR_STATUS_OK) {
        ogmrRegistryRelease(reg);
        ogmrContextRelease(ctx);
        return 23;
    }

    /* Adapter vtable validation: moveModifier without apply/revoke -> ADAPTER_ERROR */
    OgmrAdapterDescriptor badAdDesc = OGMR_ADAPTER_DESCRIPTOR_INIT;
    badAdDesc.vtable.deliver = cw_deliver;
    badAdDesc.vtable.sense = cw_sense;
    badAdDesc.vtable.moveModifier = cw_move_mod;
    OgmrAdapter badAd = NULL;
    if (ogmrRegistryCreateAdapter(reg, &badAdDesc, NULL, &badAd) != OGMR_STATUS_ADAPTER_ERROR) {
        ogmrRegistryRelease(reg);
        ogmrContextRelease(ctx);
        return 24;
    }

    /* Bridge error in registry */
    OgmrBridge badBridge = NULL;
    const char* badBridgeJson =
        "{\"format\":\"ogmr-bridge/0.1\",\"id\":\"bad-br\",\"from\":\"c.err\",\"to\":\"no.such\",\"map\":{}}";
    if (ogmrContextCreateBridgeFromJson(ctx, OGMR_CSTR(badBridgeJson), NULL, &badBridge) != OGMR_STATUS_OK) {
        ogmrRegistryRelease(reg);
        ogmrContextRelease(ctx);
        return 25;
    }
    OgmrRegistryDescriptor badBrRegDesc = OGMR_REGISTRY_DESCRIPTOR_INIT;
    badBrRegDesc.bridges = &badBridge;
    badBrRegDesc.bridgeCount = 1;
    if (ogmrContextCreateRegistry(ctx, &badBrRegDesc, NULL, &badReg) != OGMR_STATUS_BRIDGE_ERROR) {
        ogmrBridgeRelease(badBridge);
        ogmrRegistryRelease(reg);
        ogmrContextRelease(ctx);
        return 26;
    }
    if (ogmrRegistryValidateBridgeJson(reg, OGMR_CSTR(badBridgeJson), NULL) != OGMR_STATUS_SCHEMA_ERROR) {
        ogmrBridgeRelease(badBridge);
        ogmrRegistryRelease(reg);
        ogmrContextRelease(ctx);
        return 27;
    }
    ogmrBridgeRelease(badBridge);

    /* Out-of-bounds / uint32 overflow OgmrIndexSpan validation across Lexicon, Bridge, Spell */
    {
        OgmrConceptDesc badConcept;
        memset(&badConcept, 0, sizeof(badConcept));
        badConcept.name = OGMR_CSTR("heat");
        badConcept.kind = OGMR_CONCEPT_KIND_SIGNAL;
        badConcept.data.signal.cost = 1.0;
        badConcept.data.signal.degrades = OGMR_INIT(OgmrIndexSpan){ UINT32_MAX, 1 };
        OgmrLexiconDescriptor badLexDesc = OGMR_LEXICON_DESCRIPTOR_INIT;
        badLexDesc.id = OGMR_CSTR("bad.span");
        badLexDesc.version = OGMR_CSTR("1.0");
        badLexDesc.concepts = &badConcept;
        badLexDesc.conceptCount = 1;
        OgmrLexicon outLex = (OgmrLexicon)(uintptr_t)0x1;
        if (ogmrContextCreateLexicon(ctx, &badLexDesc, NULL, &outLex) != OGMR_STATUS_INVALID_ARGUMENT || outLex != NULL) {
            ogmrRegistryRelease(reg);
            ogmrContextRelease(ctx);
            return 30;
        }

        OgmrBridgeMappingDesc badMap = { OGMR_CSTR("c.err:heat"), OGMR_INIT(OgmrIndexSpan){ 0, 2 } };
        OgmrDegradeDesc oneTarget = { OGMR_CSTR("c.err:heat"), 1.0, 1 };
        OgmrBridgeDescriptor badBrDesc = OGMR_BRIDGE_DESCRIPTOR_INIT;
        badBrDesc.id = OGMR_CSTR("bad.br.span");
        badBrDesc.fromLexicon = OGMR_CSTR("c.err");
        badBrDesc.toLexicon = OGMR_CSTR("c.err");
        badBrDesc.mappings = &badMap;
        badBrDesc.mappingCount = 1;
        badBrDesc.targets = &oneTarget;
        badBrDesc.targetCount = 1;
        OgmrBridge outBr = (OgmrBridge)(uintptr_t)0x1;
        if (ogmrContextCreateBridge(ctx, &badBrDesc, NULL, &outBr) != OGMR_STATUS_INVALID_ARGUMENT || outBr != NULL) {
            ogmrRegistryRelease(reg);
            ogmrContextRelease(ctx);
            return 31;
        }

        OgmrFlowNodeDesc badNode = OGMR_FLOW_NODE_DESC_INIT;
        badNode.role = OGMR_ROLE_EMIT;
        badNode.data.emit.channels = OGMR_INIT(OgmrIndexSpan){ UINT32_MAX, 1 };
        double oneEntry = 1.0;
        OgmrSpellDescriptor badSpDesc = OGMR_SPELL_DESCRIPTOR_INIT;
        badSpDesc.lexiconId = OGMR_CSTR("c.err");
        badSpDesc.nodes = &badNode;
        badSpDesc.nodeCount = 1;
        badSpDesc.entry = &oneEntry;
        badSpDesc.entryCount = 1;
        OgmrSpell outSp = (OgmrSpell)(uintptr_t)0x1;
        if (ogmrRegistryCreateSpell(reg, &badSpDesc, NULL, &outSp) != OGMR_STATUS_INVALID_ARGUMENT || outSp != NULL) {
            ogmrRegistryRelease(reg);
            ogmrContextRelease(ctx);
            return 32;
        }

        /* Scope params OOB */
        OgmrConceptDesc badScopeConcept;
        memset(&badScopeConcept, 0, sizeof(badScopeConcept));
        badScopeConcept.name = OGMR_CSTR("area");
        badScopeConcept.kind = OGMR_CONCEPT_KIND_SCOPE;
        badScopeConcept.data.scope.params = OGMR_INIT(OgmrIndexSpan){ 1, 1 };
        OgmrScopeParamDesc oneParam = { OGMR_CSTR("r"), OGMR_RANGE(0.1, 10.0, 1.0, OGMR_FALSE) };
        OgmrLexiconDescriptor badScopeLex = OGMR_LEXICON_DESCRIPTOR_INIT;
        badScopeLex.id = OGMR_CSTR("bad.scope.span");
        badScopeLex.version = OGMR_CSTR("1.0");
        badScopeLex.concepts = &badScopeConcept;
        badScopeLex.conceptCount = 1;
        badScopeLex.scopeParams = &oneParam;
        badScopeLex.scopeParamCount = 1;
        outLex = (OgmrLexicon)(uintptr_t)0x1;
        if (ogmrContextCreateLexicon(ctx, &badScopeLex, NULL, &outLex) != OGMR_STATUS_INVALID_ARGUMENT || outLex != NULL) {
            ogmrRegistryRelease(reg);
            ogmrContextRelease(ctx);
            return 33;
        }

        /* Spell scopeArgs OOB rejected when scopeConceptId != INVALID, ignored when INVALID */
        OgmrFlowNodeDesc badScopeArgsNode = OGMR_FLOW_NODE_DESC_INIT;
        badScopeArgsNode.role = OGMR_ROLE_EMIT;
        badScopeArgsNode.scopeConceptId = 0;
        badScopeArgsNode.scopeArgs = OGMR_INIT(OgmrIndexSpan){ UINT32_MAX, 1 };
        badSpDesc.nodes = &badScopeArgsNode;
        outSp = (OgmrSpell)(uintptr_t)0x1;
        if (ogmrRegistryCreateSpell(reg, &badSpDesc, NULL, &outSp) != OGMR_STATUS_INVALID_ARGUMENT || outSp != NULL) {
            ogmrRegistryRelease(reg);
            ogmrContextRelease(ctx);
            return 34;
        }
        badScopeArgsNode.scopeConceptId = OGMR_CONCEPT_ID_INVALID;
        if (ogmrRegistryCreateSpell(reg, &badSpDesc, NULL, &outSp) != OGMR_STATUS_OK || !outSp) {
            ogmrRegistryRelease(reg);
            ogmrContextRelease(ctx);
            return 35;
        }
        ogmrSpellRelease(outSp);
    }

    ogmrRegistryRelease(reg);
    ogmrContextRelease(ctx);
    return 0;
}

int c_test_full_descriptor_compose_and_run(size_t* outAllocCalls) {
    CountingAlloc ca = { 0, 0, 0 };
    OgmrAllocator alc = { ca_alloc, ca_realloc, ca_free, &ca, NULL };
    OgmrContextDescriptor ctxDesc = { &alc };
    OgmrContext ctx = NULL;
    if (ogmrCreateContext(&ctxDesc, &ctx) != OGMR_STATUS_OK || !ctx) return 1;

    /* Structured C Lexicon descriptor (zero JSON, flat degrades & scopeParams pools incl. first > 0) */
    OgmrDegradeDesc lexDegrades[1] = {
        { OGMR_CSTR("heat"), 0.5, 1 },
    };
    OgmrScopeParamDesc scopeParams[2] = {
        { OGMR_CSTR("dummy"),  OGMR_RANGE(0.0, 1.0, 0.5, OGMR_FALSE) },
        { OGMR_CSTR("radius"), OGMR_RANGE(0.1, 20.0, 1.0, OGMR_FALSE) },
    };
    OgmrConceptDesc concepts[4];
    memset(concepts, 0, sizeof(concepts));

    concepts[0].name = OGMR_CSTR("heat");
    concepts[0].kind = OGMR_CONCEPT_KIND_SIGNAL;
    concepts[0].data.signal.cost = 1.0;
    concepts[0].data.signal.isSigned = OGMR_TRUE;
    concepts[0].data.signal.senseRange = OGMR_RANGE(0.0, 100.0, 0.0, OGMR_FALSE);
    concepts[0].data.signal.refines = OGMR_REFINES_DESC_INIT;

    concepts[1].name = OGMR_CSTR("ember");
    concepts[1].kind = OGMR_CONCEPT_KIND_SIGNAL;
    concepts[1].data.signal.cost = 1.0;
    concepts[1].data.signal.refines = OGMR_REFINES_DESC_INIT;
    concepts[1].data.signal.degrades = OGMR_INIT(OgmrIndexSpan){ 0, 1 };

    concepts[2].name = OGMR_CSTR("haste");
    concepts[2].kind = OGMR_CONCEPT_KIND_MODULATION;
    concepts[2].data.modulation.algebra = OGMR_ALGEBRA_MULTIPLICATIVE;
    concepts[2].data.modulation.neutral = 1.0;
    concepts[2].data.modulation.bounds[0] = 0.25;
    concepts[2].data.modulation.bounds[1] = 4.0;
    concepts[2].data.modulation.cost = 1.0;
    concepts[2].data.modulation.refines = OGMR_REFINES_DESC_INIT;

    concepts[3].name = OGMR_CSTR("sphere");
    concepts[3].kind = OGMR_CONCEPT_KIND_SCOPE;
    concepts[3].data.scope.refines = OGMR_REFINES_DESC_INIT;
    concepts[3].data.scope.params = OGMR_INIT(OgmrIndexSpan){ 1, 1 };

    OgmrLexiconDescriptor lexDesc = OGMR_LEXICON_DESCRIPTOR_INIT;
    lexDesc.id = OGMR_CSTR("test.c");
    lexDesc.version = OGMR_CSTR("1.0");
    lexDesc.ranges.duration = OGMR_RANGE(0.0, 60.0, 0.0, OGMR_FALSE);
    lexDesc.concepts = concepts;
    lexDesc.conceptCount = 4;
    lexDesc.degrades = lexDegrades;
    lexDesc.degradeCount = 1;
    lexDesc.scopeParams = scopeParams;
    lexDesc.scopeParamCount = 2;

    OgmrLexicon lex = NULL;
    if (ogmrContextCreateLexicon(ctx, &lexDesc, NULL, &lex) != OGMR_STATUS_OK || !lex) return 2;

    OgmrRegistryDescriptor regDesc = OGMR_REGISTRY_DESCRIPTOR_INIT;
    regDesc.lexicons = &lex;
    regDesc.lexiconCount = 1;
    OgmrRegistry reg = NULL;
    if (ogmrContextCreateRegistry(ctx, &regDesc, NULL, &reg) != OGMR_STATUS_OK || !reg) return 3;
    ogmrLexiconRelease(lex);

    OgmrConceptId heatId = ogmrRegistryFindConcept(reg, OGMR_CSTR("test.c:heat"));
    OgmrConceptId hasteId = ogmrRegistryFindConcept(reg, OGMR_CSTR("test.c:haste"));
    OgmrConceptId sphereId = ogmrRegistryFindConcept(reg, OGMR_CSTR("test.c:sphere"));
    if (heatId == OGMR_CONCEPT_ID_INVALID || hasteId == OGMR_CONCEPT_ID_INVALID || sphereId == OGMR_CONCEPT_ID_INVALID) {
        return 4;
    }

    /* Stage 1: carrier -> port 0 */
    OgmrFlowNodeDesc carrierNodes[2] = { OGMR_FLOW_NODE_DESC_INIT, OGMR_FLOW_NODE_DESC_INIT };
    carrierNodes[0].role = OGMR_ROLE_PROPAGATE;
    carrierNodes[0].duration = 2.0;
    carrierNodes[0].data.propagate = OGMR_PROPAGATE_NODE_DESC_INIT;
    carrierNodes[1].role = OGMR_ROLE_PORT;
    carrierNodes[1].data.port.port = 0;

    double carrierEntry[2] = { 1.0, 0.0 };
    OgmrFlowEdgeDesc carrierEdges[1] = { { 0, OGMR_FLOW_EVENT_CONTACT, 1, 1.0 } };
    OgmrSpellDescriptor spDesc1 = OGMR_SPELL_DESCRIPTOR_INIT;
    spDesc1.lexiconId = OGMR_CSTR("test.c");
    spDesc1.nodes = carrierNodes;
    spDesc1.nodeCount = 2;
    spDesc1.entry = carrierEntry;
    spDesc1.entryCount = 2;
    spDesc1.edges = carrierEdges;
    spDesc1.edgeCount = 1;

    OgmrSpell sp1 = NULL;
    if (ogmrRegistryCreateSpell(reg, &spDesc1, NULL, &sp1) != OGMR_STATUS_OK || !sp1) return 5;

    /* Stage 2: emit heat (sphere radius 3.5) + modulate haste (flat channels & scopeArgs pools) */
    double payloadScopeArgs[1] = { 3.5 };
    OgmrChannelDesc payloadChannels[2] = {
        { heatId,  1.0, 1.0 },
        { hasteId, 1.0, 0.5 },
    };
    OgmrFlowNodeDesc payloadNodes[2] = { OGMR_FLOW_NODE_DESC_INIT, OGMR_FLOW_NODE_DESC_INIT };
    payloadNodes[0].role = OGMR_ROLE_EMIT;
    payloadNodes[0].scopeConceptId = sphereId;
    payloadNodes[0].duration = 0.0;
    payloadNodes[0].scopeArgs = OGMR_INIT(OgmrIndexSpan){ 0, 1 };
    payloadNodes[0].data.emit.channels = OGMR_INIT(OgmrIndexSpan){ 0, 1 };
    payloadNodes[1].role = OGMR_ROLE_MODULATE;
    payloadNodes[1].duration = 0.2;
    payloadNodes[1].data.modulate.channels = OGMR_INIT(OgmrIndexSpan){ 1, 1 };
    double payloadEntry[2] = { 0.5, 0.5 };

    OgmrSpellDescriptor spDesc2 = OGMR_SPELL_DESCRIPTOR_INIT;
    spDesc2.lexiconId = OGMR_CSTR("test.c");
    spDesc2.nodes = payloadNodes;
    spDesc2.nodeCount = 2;
    spDesc2.entry = payloadEntry;
    spDesc2.entryCount = 2;
    spDesc2.channels = payloadChannels;
    spDesc2.channelCount = 2;
    spDesc2.scopeArgs = payloadScopeArgs;
    spDesc2.scopeArgCount = 1;

    OgmrSpell sp2 = NULL;
    if (ogmrRegistryCreateSpell(reg, &spDesc2, NULL, &sp2) != OGMR_STATUS_OK || !sp2) return 6;

    /* Export spell canonical JSON + abort check */
    size_t spBytes = 0;
    if (ogmrSpellExportCanonicalJson(sp1, write_count_cb, &spBytes) != OGMR_STATUS_OK || spBytes < 20) return 7;
    if (ogmrSpellExportCanonicalJson(sp1, write_abort_cb, NULL) != OGMR_STATUS_WRITE_ABORTED) return 8;

    OgmrSpell defs[2] = { sp1, sp2 };
    OgmrMagicInstanceDesc insts[2] = {
        { 0, OGMR_JOIN_EACH, 1.0, 1.0 },
        { 1, OGMR_JOIN_EACH, 0.0, 1.0 },
    };
    OgmrMagicLinkDesc links[1] = { { 0, 0, 1, 1.0 } };
    OgmrMagicComposeDescriptor comp = { defs, 2, insts, 2, links, 1 };
    OgmrMagic magic = NULL;
    if (ogmrRegistryComposeMagic(reg, &comp, NULL, &magic) != OGMR_STATUS_OK || !magic) return 9;
    ogmrSpellRelease(sp1);
    ogmrSpellRelease(sp2);

    /* Pin verification against matching & empty registries */
    OgmrRegistryDescriptor emptyRegDesc = OGMR_REGISTRY_DESCRIPTOR_INIT;
    OgmrRegistry emptyReg = NULL;
    if (ogmrContextCreateRegistry(ctx, &emptyRegDesc, NULL, &emptyReg) != OGMR_STATUS_OK) return 10;
    if (ogmrMagicVerifyPins(magic, reg, NULL) != OGMR_STATUS_OK) return 11;
    if (ogmrMagicVerifyPins(magic, emptyReg, NULL) != OGMR_STATUS_PIN_MISMATCH) return 12;
    ogmrRegistryRelease(emptyReg);

    /* Export magic canonical JSON + abort check */
    size_t exportedBytes = 0;
    if (ogmrMagicExportCanonicalJson(magic, write_count_cb, &exportedBytes) != OGMR_STATUS_OK || exportedBytes < 50) return 13;
    if (ogmrMagicExportCanonicalJson(magic, write_abort_cb, NULL) != OGMR_STATUS_WRITE_ABORTED) return 14;

    /* Create Adapter & release Context/Registry early to verify internal AddRef keep-alive! */
    CWorldState world;
    memset(&world, 0, sizeof(world));
    world.heatId = heatId;
    world.hasteId = hasteId;
    world.sphereId = sphereId;

    OgmrGroundingDesc gnds[2] = {
        { heatId, OGMR_FIDELITY_NATIVE },
        { hasteId, OGMR_FIDELITY_NATIVE },
    };
    OgmrAdapterDescriptor adDesc = OGMR_ADAPTER_DESCRIPTOR_INIT;
    adDesc.capabilities.groundings = gnds;
    adDesc.capabilities.groundingCount = 2;
    adDesc.capabilities.scopes = &sphereId;
    adDesc.capabilities.scopeCount = 1;
    adDesc.vtable.deliver = cw_deliver;
    adDesc.vtable.sense = cw_sense;
    adDesc.vtable.applyModifier = cw_apply_mod;
    adDesc.vtable.moveModifier = cw_move_mod;
    adDesc.vtable.revokeModifier = cw_revoke_mod;
    adDesc.vtable.launchCarrier = cw_launch;
    adDesc.vtable.trackCarrier = cw_track;
    adDesc.vtable.releaseCarrier = cw_release;
    adDesc.vtable.mergeLoci = cw_merge;
    adDesc.userdata = &world;

    OgmrAdapter adapter = NULL;
    if (ogmrRegistryCreateAdapter(reg, &adDesc, NULL, &adapter) != OGMR_STATUS_OK || !adapter) return 15;

    /* Releasing ctx & reg before perform must remain 100% valid via AddRef ownership */
    ogmrRegistryRelease(reg);
    ogmrContextRelease(ctx);

    CLocus2D startLocus = { 1.0, 2.0 };
    OgmrPerformDescriptor perfDesc = OGMR_PERFORM_DESCRIPTOR_INIT;
    perfDesc.locus = OGMR_INIT(OgmrBytesView){ &startLocus, sizeof(startLocus) };
    perfDesc.budget = 100.0;
    perfDesc.source = 7;

    OgmrRun run = NULL;
    if (ogmrPerform(adapter, magic, &perfDesc, NULL, &run) != OGMR_STATUS_OK || !run) return 16;
    world.activeRun = run;

    while (!ogmrRunIsDone(run)) {
        if (ogmrRunTick(run, 0.1) != OGMR_STATUS_OK) return 17;
    }
    ogmrRunRelease(run);
    ogmrAdapterRelease(adapter);
    ogmrMagicRelease(magic);

    /* 98.0 after 2% launch overhead -> 50/50 split -> 49.0 heat + 1 reversible modifier */
    if (fabs(world.heatDelivered - 49.0) > 1e-6) return 18;
    if (fabs(world.lastScopeArg - 3.5) > 1e-9) return 19;
    if (world.scopeInvariantFailed) return 24;
    if (world.carriersLaunched != 1 || world.carriersReleased != 1) return 20;
    if (world.modifiersApplied != 1 || world.modifiersRevoked != 1) return 21;
    if (!world.reentrantAttempted || world.reentrantStatus != OGMR_STATUS_REENTRANT_CALL) return 22;

    if (ca.allocCalls == 0 || ca.liveBytes != 0 || ca.allocCalls != ca.freeCalls) return 23;
    if (outAllocCalls) *outAllocCalls = ca.allocCalls;
    return 0;
}

int c_test_bridge_and_loosened_limits(void) {
    OgmrContext ctx = NULL;
    if (ogmrCreateContext(NULL, &ctx) != OGMR_STATUS_OK) return 1;

    /* Structured C Bridge descriptor connecting lex.src -> lex.dst */
    const char* srcLexJson =
        "{\"format\":\"ogmr-lexicon/0.7\",\"id\":\"lex.src\",\"version\":\"1.0\","
        "\"ranges\":{\"duration\":{\"min\":0,\"max\":300,\"default\":0}},"
        "\"concepts\":[{\"kind\":\"signal\",\"name\":\"flame\",\"cost\":1,\"signed\":true}]}";
    const char* dstLexJson =
        "{\"format\":\"ogmr-lexicon/0.7\",\"id\":\"lex.dst\",\"version\":\"1.0\","
        "\"concepts\":[{\"kind\":\"signal\",\"name\":\"heat\",\"cost\":1,\"signed\":true}]}";

    OgmrLexicon srcLex = NULL, dstLex = NULL;
    if (ogmrContextCreateLexiconFromJson(ctx, OGMR_CSTR(srcLexJson), NULL, &srcLex) != OGMR_STATUS_OK) return 2;
    if (ogmrContextCreateLexiconFromJson(ctx, OGMR_CSTR(dstLexJson), NULL, &dstLex) != OGMR_STATUS_OK) return 3;

    /* Exercise non-zero first offset + ordered fallback mapping groups in flat bridge target pool */
    OgmrDegradeDesc targets[2] = {
        { OGMR_CSTR("lex.dst:heat"), 0.50, 1 },
        { OGMR_CSTR("lex.dst:heat"), 0.75, 1 },
    };
    OgmrBridgeMappingDesc mappings[1] = {
        { OGMR_CSTR("lex.src:flame"), OGMR_INIT(OgmrIndexSpan){ 1, 1 } },
    };
    OgmrBridgeDescriptor brDesc = OGMR_BRIDGE_DESCRIPTOR_INIT;
    brDesc.id = OGMR_CSTR("src-to-dst");
    brDesc.fromLexicon = OGMR_CSTR("lex.src");
    brDesc.toLexicon = OGMR_CSTR("lex.dst");
    brDesc.mappings = mappings;
    brDesc.mappingCount = 1;
    brDesc.targets = targets;
    brDesc.targetCount = 2;

    OgmrBridge br = NULL;
    if (ogmrContextCreateBridge(ctx, &brDesc, NULL, &br) != OGMR_STATUS_OK) return 4;

    OgmrLexicon lexs[2] = { srcLex, dstLex };
    OgmrRegistryDescriptor regDesc = { lexs, 2, &br, 1 };
    OgmrRegistry reg = NULL;
    if (ogmrContextCreateRegistry(ctx, &regDesc, NULL, &reg) != OGMR_STATUS_OK) return 5;
    ogmrLexiconRelease(srcLex);
    ogmrLexiconRelease(dstLex);
    ogmrBridgeRelease(br);

    OgmrConceptId dstHeatId = ogmrRegistryFindConcept(reg, OGMR_CSTR("lex.dst:heat"));
    if (dstHeatId == OGMR_CONCEPT_ID_INVALID) return 6;

    /* 200s bridged flame emitter with loosened maxDuration=300 and maxTickDt=20 */
    const char* magicJson =
        "{\"format\":\"ogmr/0.8\",\"lexicon\":\"lex.src\","
        "\"defs\":[{\"nodes\":[{\"role\":\"emit\",\"onset\":0,\"duration\":200,"
        "\"channels\":[{\"concept\":\"lex.src:flame\",\"weight\":1,\"value\":1}]}],\"entry\":[1],\"edges\":[]}],"
        "\"instances\":[{\"spell\":0,\"join\":\"each\",\"window\":1}],\"entry\":[1],\"links\":[]}";
    OgmrMagic magic = NULL;
    if (ogmrRegistryCreateMagicFromJson(reg, OGMR_CSTR(magicJson), NULL, &magic) != OGMR_STATUS_OK) return 7;

    CWorldState world;
    memset(&world, 0, sizeof(world));
    world.heatId = dstHeatId;
    world.sphereId = OGMR_CONCEPT_ID_INVALID;

    OgmrGroundingDesc gnd = { dstHeatId, OGMR_FIDELITY_NATIVE };
    OgmrAdapterDescriptor adDesc = OGMR_ADAPTER_DESCRIPTOR_INIT;
    adDesc.capabilities.groundings = &gnd;
    adDesc.capabilities.groundingCount = 1;
    adDesc.limits.maxDuration = 300.0;
    adDesc.limits.maxTickDt = 20.0;
    adDesc.vtable.deliver = cw_deliver;
    adDesc.vtable.sense = cw_sense;
    adDesc.userdata = &world;

    OgmrAdapter ad = NULL;
    if (ogmrRegistryCreateAdapter(reg, &adDesc, NULL, &ad) != OGMR_STATUS_OK) return 8;

    OgmrPerformDescriptor pd = OGMR_PERFORM_DESCRIPTOR_INIT;
    pd.budget = 200.0;
    OgmrRun run = NULL;
    if (ogmrPerform(ad, magic, &pd, NULL, &run) != OGMR_STATUS_OK || !run) return 9;

    int ticks = 0;
    while (!ogmrRunIsDone(run) && ticks < 20) {
        if (ogmrRunTick(run, 20.0) != OGMR_STATUS_OK) return 10;
        ticks++;
    }
    ogmrRunRelease(run);
    ogmrAdapterRelease(ad);
    ogmrMagicRelease(magic);
    ogmrRegistryRelease(reg);
    ogmrContextRelease(ctx);

    /* 200 budget * 0.75 bridge weight = 150.0 heat in exactly 10 ticks of 20s */
    if (ticks != 10 || fabs(world.heatDelivered - 150.0) > 1e-6 || world.scopeInvariantFailed) return 11;
    return 0;
}

typedef struct DestroyTracker {
    CWorldState world;
    int* destroyedCount;
} DestroyTracker;

static void OGMR_CALL destroy_tracker_cb(void* ud) {
    DestroyTracker* dt = (DestroyTracker*)ud;
    if (dt && dt->destroyedCount) {
        (*(dt->destroyedCount))++;
    }
    free(dt);
}

int c_test_userdata_destroy_lifecycle(void) {
    OgmrContext ctx = NULL;
    if (ogmrCreateContext(NULL, &ctx) != OGMR_STATUS_OK) return 1;

    const char* lexJson =
        "{\"format\":\"ogmr-lexicon/0.7\",\"id\":\"c.dtor\",\"version\":\"1.0\","
        "\"concepts\":[{\"kind\":\"signal\",\"name\":\"heat\",\"cost\":1,\"signed\":true}]}";
    OgmrLexicon lex = NULL;
    if (ogmrContextCreateLexiconFromJson(ctx, OGMR_CSTR(lexJson), NULL, &lex) != OGMR_STATUS_OK) return 2;

    OgmrRegistryDescriptor regDesc = { &lex, 1, NULL, 0 };
    OgmrRegistry reg = NULL;
    if (ogmrContextCreateRegistry(ctx, &regDesc, NULL, &reg) != OGMR_STATUS_OK) return 3;
    ogmrLexiconRelease(lex);

    OgmrConceptId heatId = ogmrRegistryFindConcept(reg, OGMR_CSTR("c.dtor:heat"));

    /* 1. Creation failure must NOT invoke destroyUserdata */
    int destroyed = 0;
    DestroyTracker* failedTracker = (DestroyTracker*)calloc(1, sizeof(DestroyTracker));
    failedTracker->destroyedCount = &destroyed;
    OgmrAdapterDescriptor badDesc = OGMR_ADAPTER_DESCRIPTOR_INIT;
    badDesc.userdata = failedTracker;
    badDesc.destroyUserdata = destroy_tracker_cb;
    OgmrAdapter badAd = NULL;
    if (ogmrRegistryCreateAdapter(reg, &badDesc, NULL, &badAd) != OGMR_STATUS_ADAPTER_ERROR) {
        free(failedTracker);
        return 4;
    }
    if (destroyed != 0) return 5;
    free(failedTracker);

    /* 2. Successful creation: userdata stays alive while Run holds Adapter ref even after caller releases Adapter */
    DestroyTracker* liveTracker = (DestroyTracker*)calloc(1, sizeof(DestroyTracker));
    liveTracker->world.heatId = heatId;
    liveTracker->destroyedCount = &destroyed;

    OgmrGroundingDesc gnd = { heatId, OGMR_FIDELITY_NATIVE };
    OgmrAdapterDescriptor okDesc = OGMR_ADAPTER_DESCRIPTOR_INIT;
    okDesc.capabilities.groundings = &gnd;
    okDesc.capabilities.groundingCount = 1;
    okDesc.vtable.deliver = cw_deliver;
    okDesc.vtable.sense = cw_sense;
    okDesc.userdata = liveTracker;
    okDesc.destroyUserdata = destroy_tracker_cb;

    OgmrAdapter ad = NULL;
    if (ogmrRegistryCreateAdapter(reg, &okDesc, NULL, &ad) != OGMR_STATUS_OK) return 6;

    const char* contJson =
        "{\"format\":\"ogmr/0.8\",\"lexicon\":\"c.dtor\","
        "\"defs\":[{\"nodes\":[{\"role\":\"emit\",\"onset\":0,\"duration\":1.0,"
        "\"channels\":[{\"concept\":\"c.dtor:heat\",\"weight\":1,\"value\":1}]}],\"entry\":[1],\"edges\":[]}],"
        "\"instances\":[{\"spell\":0,\"join\":\"each\",\"window\":1}],\"entry\":[1],\"links\":[]}";
    OgmrMagic magic = NULL;
    if (ogmrRegistryCreateMagicFromJson(reg, OGMR_CSTR(contJson), NULL, &magic) != OGMR_STATUS_OK) return 7;

    OgmrPerformDescriptor pd = OGMR_PERFORM_DESCRIPTOR_INIT;
    pd.budget = 10.0;
    OgmrRun run = NULL;
    if (ogmrPerform(ad, magic, &pd, NULL, &run) != OGMR_STATUS_OK || !run) return 8;

    /* Release caller's Adapter handle while Run is still live! */
    ogmrAdapterRelease(ad);
    if (destroyed != 0) return 9;

    while (!ogmrRunIsDone(run)) {
        if (ogmrRunTick(run, 0.25) != OGMR_STATUS_OK) return 10;
    }
    if (destroyed != 0) return 11; /* Run still owns its ref to Adapter until ogmrRunRelease */
    if (fabs(liveTracker->world.heatDelivered - 10.0) > 1e-6) return 12;

    ogmrRunRelease(run);
    if (destroyed != 1) return 13; /* Now destroyed exactly once! */

    ogmrMagicRelease(magic);
    ogmrRegistryRelease(reg);
    ogmrContextRelease(ctx);
    return 0;
}

typedef struct AllocDestroyTracker {
    CountingAlloc ca;
    int* destroyedCount;
    size_t* liveAtDestroy;
} AllocDestroyTracker;

static void* OGMR_CALL adt_alloc(void* ud, size_t sz, size_t al) {
    return ca_alloc(&((AllocDestroyTracker*)ud)->ca, sz, al);
}
static void* OGMR_CALL adt_realloc(void* ud, void* ptr, size_t oldSz, size_t newSz, size_t al) {
    return ca_realloc(&((AllocDestroyTracker*)ud)->ca, ptr, oldSz, newSz, al);
}
static void OGMR_CALL adt_free(void* ud, void* ptr, size_t sz, size_t al) {
    ca_free(&((AllocDestroyTracker*)ud)->ca, ptr, sz, al);
}
static void OGMR_CALL adt_destroy(void* ud) {
    AllocDestroyTracker* t = (AllocDestroyTracker*)ud;
    if (t->liveAtDestroy) *t->liveAtDestroy = t->ca.liveBytes;
    if (t->destroyedCount) (*(t->destroyedCount))++;
    free(t);
}

int c_test_allocator_destroy_lifecycle(void) {
    /* 1. Context creation failure (missing free) must NOT invoke destroyUserdata */
    int destroyed = 0;
    size_t liveAtDestroy = (size_t)-1;
    AllocDestroyTracker* badTracker = (AllocDestroyTracker*)calloc(1, sizeof(AllocDestroyTracker));
    badTracker->destroyedCount = &destroyed;
    badTracker->liveAtDestroy = &liveAtDestroy;
    OgmrAllocator badAlc = { adt_alloc, adt_realloc, NULL, badTracker, adt_destroy };
    OgmrContextDescriptor badDesc = { &badAlc };
    OgmrContext ctx = NULL;
    if (ogmrCreateContext(&badDesc, &ctx) != OGMR_STATUS_INVALID_ARGUMENT || destroyed != 0) {
        free(badTracker);
        return 1;
    }
    free(badTracker);

    /* 2. Context released BEFORE Run finishes: allocator MUST survive until ogmrRunRelease frees final bytes! */
    AllocDestroyTracker* tracker = (AllocDestroyTracker*)calloc(1, sizeof(AllocDestroyTracker));
    tracker->destroyedCount = &destroyed;
    tracker->liveAtDestroy = &liveAtDestroy;
    OgmrAllocator alc = { adt_alloc, adt_realloc, adt_free, tracker, adt_destroy };
    OgmrContextDescriptor ctxDesc = { &alc };
    if (ogmrCreateContext(&ctxDesc, &ctx) != OGMR_STATUS_OK || !ctx) return 2;

    const char* lexJson =
        "{\"format\":\"ogmr-lexicon/0.7\",\"id\":\"c.alcd\",\"version\":\"1.0\","
        "\"concepts\":[{\"kind\":\"signal\",\"name\":\"heat\",\"cost\":1,\"signed\":true}]}";
    OgmrLexicon lex = NULL;
    if (ogmrContextCreateLexiconFromJson(ctx, OGMR_CSTR(lexJson), NULL, &lex) != OGMR_STATUS_OK) return 3;

    OgmrRegistryDescriptor regDesc = { &lex, 1, NULL, 0 };
    OgmrRegistry reg = NULL;
    if (ogmrContextCreateRegistry(ctx, &regDesc, NULL, &reg) != OGMR_STATUS_OK) return 4;
    ogmrLexiconRelease(lex);

    OgmrConceptId heatId = ogmrRegistryFindConcept(reg, OGMR_CSTR("c.alcd:heat"));
    const char* contJson =
        "{\"format\":\"ogmr/0.8\",\"lexicon\":\"c.alcd\","
        "\"defs\":[{\"nodes\":[{\"role\":\"emit\",\"onset\":0,\"duration\":1.0,"
        "\"channels\":[{\"concept\":\"c.alcd:heat\",\"weight\":1,\"value\":1}]}],\"entry\":[1],\"edges\":[]}],"
        "\"instances\":[{\"spell\":0,\"join\":\"each\",\"window\":1}],\"entry\":[1],\"links\":[]}";
    OgmrMagic magic = NULL;
    if (ogmrRegistryCreateMagicFromJson(reg, OGMR_CSTR(contJson), NULL, &magic) != OGMR_STATUS_OK) return 5;

    CWorldState world;
    memset(&world, 0, sizeof(world));
    world.heatId = heatId;
    OgmrGroundingDesc gnd = { heatId, OGMR_FIDELITY_NATIVE };
    OgmrAdapterDescriptor adDesc = OGMR_ADAPTER_DESCRIPTOR_INIT;
    adDesc.capabilities.groundings = &gnd;
    adDesc.capabilities.groundingCount = 1;
    adDesc.vtable.deliver = cw_deliver;
    adDesc.vtable.sense = cw_sense;
    adDesc.userdata = &world;

    OgmrAdapter ad = NULL;
    if (ogmrRegistryCreateAdapter(reg, &adDesc, NULL, &ad) != OGMR_STATUS_OK) return 6;

    OgmrPerformDescriptor pd = OGMR_PERFORM_DESCRIPTOR_INIT;
    pd.budget = 10.0;
    OgmrRun run = NULL;
    if (ogmrPerform(ad, magic, &pd, NULL, &run) != OGMR_STATUS_OK || !run) return 7;

    /* Release EVERY parent handle (Context, Registry, Magic, Adapter) while Run is still live! */
    ogmrAdapterRelease(ad);
    ogmrMagicRelease(magic);
    ogmrRegistryRelease(reg);
    ogmrContextRelease(ctx);
    if (destroyed != 0) return 8;

    while (!ogmrRunIsDone(run)) {
        if (ogmrRunTick(run, 0.25) != OGMR_STATUS_OK) return 9;
    }
    if (destroyed != 0) return 10;
    if (fabs(world.heatDelivered - 10.0) > 1e-6) return 11;

    /* Releasing the Run frees Run's memory FIRST, THEN destroys the allocator with liveBytes == 0! */
    ogmrRunRelease(run);
    if (destroyed != 1) return 12;
    if (liveAtDestroy != 0) return 13;
    return 0;
}
