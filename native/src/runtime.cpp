#include "runtime.hpp"

#include <algorithm>
#include <climits>
#include <cmath>
#include <cstdio>
#include <new>

using namespace ogmr::detail;

namespace {

struct InStepGuard {
    bool& flag;
    explicit InStepGuard(bool& f) noexcept : flag(f) { flag = true; }
    ~InStepGuard() noexcept { flag = false; }
};

struct ModifierRollback {
    OgmrAdapterImpl* ad;
    void* ud;
    OgmrModifierHandle handle;
    bool armed = true;
    ~ModifierRollback() noexcept {
        if (armed && ad && ad->vtable.revokeModifier) {
            ad->vtable.revokeModifier(ud, handle);
        }
    }
};

struct CarrierRollback {
    OgmrAdapterImpl* ad;
    void* ud;
    OgmrCarrierHandle handle;
    bool armed = true;
    ~CarrierRollback() noexcept {
        if (armed && ad && ad->vtable.releaseCarrier) {
            ad->vtable.releaseCarrier(ud, handle);
        }
    }
};

} // namespace

// ---- OgmrAdapterImpl ------------------------------------------------------------------------

const Resolution& OgmrAdapterImpl::deliveryRoute(OgmrConceptId id) const noexcept {
    static const Resolution kEmpty{};
    return id < deliveryTable.size() ? deliveryTable[id] : kEmpty;
}

const Resolution& OgmrAdapterImpl::aspectRoute(OgmrConceptId id) const noexcept {
    static const Resolution kEmpty{};
    return id < aspectTable.size() ? aspectTable[id] : kEmpty;
}

const std::optional<SenseRoute>& OgmrAdapterImpl::senseRoute(OgmrConceptId id) const noexcept {
    static const std::optional<SenseRoute> kNone;
    return id < senseTable.size() ? senseTable[id] : kNone;
}

std::optional<ResolvedScopeRuntime> OgmrAdapterImpl::resolveScope(const std::optional<ScopeUseData>& sc) const noexcept {
    if (!sc || sc->conceptId >= scopeTable.size()) return std::nullopt;
    const auto& ps = scopeTable[sc->conceptId];
    if (ps.targetId == OGMR_CONCEPT_ID_INVALID) return std::nullopt;
    ResolvedScopeRuntime out;
    out.conceptId = ps.targetId;
    if (ps.identity) {
        for (const auto& [_, v] : sc->args) {
            if (out.argCount >= kScopeParams) break;
            out.args[out.argCount++] = v;
        }
    } else {
        for (const auto& [k, r] : ps.targetParams) {
            if (out.argCount >= kScopeParams) break;
            double val = r.def;
            for (const auto& [uk, uv] : sc->args) {
                if (uk == k) { val = uv; break; }
            }
            out.args[out.argCount++] = clampRange(r, val);
        }
    }
    return out;
}

namespace ogmr::detail {

OgmrStatus buildAdapterTables(
    OgmrAdapterImpl& ad,
    const OgmrAdapterDescriptor& desc,
    const OgmrDiagnosticSink* diag
) {
    if (!desc.vtable.deliver || !desc.vtable.sense) {
        emitDiag(diag, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_ADAPTER_ERROR, "vtable", "deliver and sense callbacks are required");
        return OGMR_STATUS_ADAPTER_ERROR;
    }
    const int modFns = (desc.vtable.applyModifier ? 1 : 0) + (desc.vtable.revokeModifier ? 1 : 0);
    if (modFns != 0 && modFns != 2) {
        emitDiag(diag, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_ADAPTER_ERROR, "vtable",
                 "applyModifier and revokeModifier must both be provided or both NULL");
        return OGMR_STATUS_ADAPTER_ERROR;
    }
    if (desc.vtable.moveModifier && modFns == 0) {
        emitDiag(diag, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_ADAPTER_ERROR, "vtable",
                 "moveModifier requires applyModifier and revokeModifier");
        return OGMR_STATUS_ADAPTER_ERROR;
    }
    if ((desc.capabilities.groundingCount > 0 && !desc.capabilities.groundings) ||
        (desc.capabilities.senseCount > 0 && !desc.capabilities.senses) ||
        (desc.capabilities.scopeCount > 0 && !desc.capabilities.scopes) ||
        (desc.capabilities.aspectCount > 0 && !desc.capabilities.aspects)) {
        return OGMR_STATUS_INVALID_ARGUMENT;
    }
    const int carrierFns = (desc.vtable.launchCarrier ? 1 : 0) +
                           (desc.vtable.trackCarrier ? 1 : 0) +
                           (desc.vtable.releaseCarrier ? 1 : 0);
    if (carrierFns != 0 && carrierFns != 3) {
        emitDiag(diag, OGMR_DIAGNOSTIC_ERROR, OGMR_STATUS_ADAPTER_ERROR, "vtable",
                 "launchCarrier, trackCarrier, and releaseCarrier must all be provided or all NULL");
        return OGMR_STATUS_ADAPTER_ERROR;
    }

    ad.vtable = desc.vtable;
    ad.hasCarriers = (carrierFns == 3);

    auto resolveU32 = [](uint32_t v, uint32_t def) -> uint32_t {
        return v == OGMR_LIMIT_U32_DEFAULT ? def : v;
    };
    auto resolveF64 = [](double v, double def) -> double {
        return (!std::isfinite(v) || v < 0.0) ? def : v;
    };
    ad.limits.maxBudget             = resolveF64(desc.limits.maxBudget,             kDefaultMaxBudget);
    ad.limits.maxCarriers           = resolveU32(desc.limits.maxCarriers,           kDefaultMaxCarriers);
    ad.limits.maxActivationsPerTick = resolveU32(desc.limits.maxActivationsPerTick, kDefaultMaxActivationsTick);
    ad.limits.maxDeliveriesPerTick  = resolveU32(desc.limits.maxDeliveriesPerTick,  kDefaultMaxDeliveriesTick);
    ad.limits.maxProcesses          = resolveU32(desc.limits.maxProcesses,          kDefaultMaxProcesses);
    ad.limits.maxDuration           = resolveF64(desc.limits.maxDuration,           kDefaultMaxDuration);
    ad.limits.maxTickDt             = (!std::isfinite(desc.limits.maxTickDt) || desc.limits.maxTickDt <= 0.0)
                                        ? kDefaultMaxTickDt
                                        : desc.limits.maxTickDt;

    const auto& reg = ad.reg->core;
    std::vector<std::string> grounded, sensed, supportedScopes, aspectGrounded;

    if (desc.capabilities.groundings) {
        for (size_t i = 0; i < desc.capabilities.groundingCount; ++i) {
            const auto* rc = reg.conceptById(desc.capabilities.groundings[i].conceptId);
            if (!rc) {
                emitDiag(diag, OGMR_DIAGNOSTIC_WARNING, OGMR_STATUS_OK, "capabilities.groundings",
                         "unknown concept id ignored in groundings");
                continue;
            }
            if (rc->decl.kind == OGMR_CONCEPT_KIND_SCOPE) {
                emitDiag(diag, OGMR_DIAGNOSTIC_WARNING, OGMR_STATUS_OK, "capabilities.groundings",
                         "scope concept ignored in groundings: " + rc->ref);
                continue;
            }
            if (rc->decl.kind == OGMR_CONCEPT_KIND_MODULATION && !desc.vtable.applyModifier) {
                emitDiag(diag, OGMR_DIAGNOSTIC_WARNING, OGMR_STATUS_OK, "capabilities.groundings",
                         "modulation concept grounded without applyModifier/revokeModifier: " + rc->ref);
            }
            grounded.push_back(rc->ref);
        }
    }
    if (desc.capabilities.senses) {
        for (size_t i = 0; i < desc.capabilities.senseCount; ++i) {
            const auto* rc = reg.conceptById(desc.capabilities.senses[i]);
            if (!rc) {
                emitDiag(diag, OGMR_DIAGNOSTIC_WARNING, OGMR_STATUS_OK, "capabilities.senses",
                         "unknown concept id ignored in senses");
                continue;
            }
            if (rc->decl.kind != OGMR_CONCEPT_KIND_SIGNAL) {
                emitDiag(diag, OGMR_DIAGNOSTIC_WARNING, OGMR_STATUS_OK, "capabilities.senses",
                         "non-signal concept ignored in senses: " + rc->ref);
                continue;
            }
            sensed.push_back(rc->ref);
        }
    }
    if (desc.capabilities.scopes) {
        for (size_t i = 0; i < desc.capabilities.scopeCount; ++i) {
            const auto* rc = reg.conceptById(desc.capabilities.scopes[i]);
            if (!rc) {
                emitDiag(diag, OGMR_DIAGNOSTIC_WARNING, OGMR_STATUS_OK, "capabilities.scopes",
                         "unknown concept id ignored in scopes");
                continue;
            }
            if (rc->decl.kind != OGMR_CONCEPT_KIND_SCOPE) {
                emitDiag(diag, OGMR_DIAGNOSTIC_WARNING, OGMR_STATUS_OK, "capabilities.scopes",
                         "non-scope concept ignored in scopes: " + rc->ref);
                continue;
            }
            supportedScopes.push_back(rc->ref);
        }
    }
    if (desc.capabilities.aspects) {
        for (size_t i = 0; i < desc.capabilities.aspectCount; ++i) {
            const auto* rc = reg.conceptById(desc.capabilities.aspects[i]);
            if (!rc) {
                emitDiag(diag, OGMR_DIAGNOSTIC_WARNING, OGMR_STATUS_OK, "capabilities.aspects",
                         "unknown concept id ignored in aspects");
                continue;
            }
            if (rc->decl.kind != OGMR_CONCEPT_KIND_MODULATION) {
                emitDiag(diag, OGMR_DIAGNOSTIC_WARNING, OGMR_STATUS_OK, "capabilities.aspects",
                         "non-modulation concept ignored in aspects: " + rc->ref);
                continue;
            }
            aspectGrounded.push_back(rc->ref);
        }
    }

    const uint32_t n = reg.conceptCount();
    ad.deliveryTable.resize(n);
    ad.aspectTable.resize(n);
    ad.senseTable.resize(n);
    ad.scopeTable.resize(n);

    for (uint32_t id = 0; id < n; ++id) {
        const auto& rc = *reg.conceptById(id);
        if (rc.decl.kind == OGMR_CONCEPT_KIND_SCOPE) {
            ScopeResolution sr = resolveScope(reg, rc.ref, supportedScopes);
            PrecomputedScope ps;
            if (sr.target) {
                ps.targetId = sr.targetId;
                ps.identity = (*sr.target == rc.ref);
                if (!ps.identity) ps.targetParams = reg.scopeParams(*sr.target);
            }
            ad.scopeTable[id] = std::move(ps);
        } else {
            ad.deliveryTable[id] = resolveDelivery(reg, rc.ref, grounded);
            if (rc.decl.kind == OGMR_CONCEPT_KIND_MODULATION) {
                ad.aspectTable[id] = resolveDelivery(reg, rc.ref, aspectGrounded);
            } else {
                ad.senseTable[id] = resolveSensing(reg, rc.ref, sensed);
            }
        }
    }
    ad.userdata = desc.userdata;
    ad.destroyUserdata = desc.destroyUserdata;
    return OGMR_STATUS_OK;
}

} // namespace ogmr::detail

// ---- OgmrRunImpl ----------------------------------------------------------------------------

OgmrRunImpl::OgmrRunImpl(
    AllocState a,
    OgmrAdapterImpl* ad,
    OgmrMagicImpl* mg,
    double budget,
    uint64_t src,
    uint64_t rid,
    bool trackLedger
)
    : alloc(std::move(a)), runId(rid), source(src) {
    if (mg->reg != ad->reg) {
        reboundMagic = mg->magic;
        bindMagicConceptIds(*reboundMagic, ad->reg->core);
        activeMagic = &*reboundMagic;
    } else {
        activeMagic = &mg->magic;
    }

    ledger.enabled = trackLedger;
    ledger.budget = budget;
    eps = std::max(budget * kQuantum, kZeroEps);

    const auto& m = *activeMagic;
    defOut.resize(m.defs.size());
    for (size_t di = 0; di < m.defs.size(); ++di) {
        defOut[di].resize(m.defs[di].spell.nodes.size());
        for (const auto& e : m.defs[di].spell.edges) {
            defOut[di][static_cast<size_t>(e.from)].push_back(e);
        }
    }
    for (const auto& l : m.links) {
        outLinks[{l.fromInstance, l.fromPort}].emplace_back(l.to, l.weight);
        incoming[l.to].insert(std::to_string(l.fromInstance) + ":" + std::to_string(l.fromPort));
    }
    for (size_t i = 0; i < m.instances.size(); ++i) {
        const double ew = i < m.entry.size() ? m.entry[i] : 0.0;
        if (m.instances[i].join == OGMR_JOIN_ALL && ew > 0.0) {
            auto it = incoming.find(static_cast<int>(i));
            if (it != incoming.end() && !it->second.empty()) {
                it->second.insert("entry");
            }
        }
    }

    // Acquire handle references last so a throwing allocation above never leaks refcounts.
    adapter = ad;
    magic = mg;
    if (adapter) adapter->addRef();
    if (magic) magic->addRef();
}

OgmrRunImpl::~OgmrRunImpl() {
    if (!done) {
        try {
            cancel();
        } catch (...) {
            void* ud = adapterUserdata();
            for (auto& m : modifiers) {
                if (m.active) {
                    m.active = false;
                    if (adapter && adapter->vtable.revokeModifier) {
                        adapter->vtable.revokeModifier(ud, m.handle);
                    }
                }
            }
            modifiers.clear();
            for (size_t idx : activeCarriers) {
                releaseCarrierHandle(ud, carrierPool[idx]);
            }
            activeCarriers.clear();
            aliveCarriers = 0;
            done = true;
        }
    }
    if (magic) magic->release();
    if (adapter) adapter->release();
}

const OgmrRunImpl::LocusBlob& OgmrRunImpl::locusOf(const LocusSrc& s) const noexcept {
    if (!s.isCarrier) return s.locus;
    const auto& c = carrierPool[s.carrierIdx];
    return (!c.alive && c.hasEndLocus) ? c.endLocus : c.locus;
}

bool OgmrRunImpl::hostDead(const LocusSrc& s) const noexcept {
    return s.isCarrier && !carrierPool[s.carrierIdx].alive;
}

const SpellDefData& OgmrRunImpl::defOf(int instance) const noexcept {
    return activeMagic->defs[static_cast<size_t>(activeMagic->instances[static_cast<size_t>(instance)].spell)];
}

const std::vector<FlowEdgeData>& OgmrRunImpl::edgesOf(int instance, int nodeIdx) const noexcept {
    const int defIdx = activeMagic->instances[static_cast<size_t>(instance)].spell;
    return defOut[static_cast<size_t>(defIdx)][static_cast<size_t>(nodeIdx)];
}

void OgmrRunImpl::emitEvent(void* ud, const OgmrEvent& ev) noexcept {
    if (adapter->vtable.onEvent) {
        adapter->vtable.onEvent(ud, &ev);
    }
}

bool OgmrRunImpl::isIdle() const noexcept {
    return queue.empty() && emitters.empty() && modifiers.empty() &&
           gates.empty() && joins.empty() && aliveCarriers == 0;
}

double OgmrRunImpl::held() const noexcept {
    double h = queued;
    for (size_t idx : activeCarriers) {
        const auto& c = carrierPool[idx];
        if (!c.alive) continue;
        for (const auto& e : c.endEdges) h += e.flux;
        for (const auto& e : c.expireEdges) h += e.flux;
        for (const auto& e : c.contactEdges) h += e.flux;
        for (const auto& b : c.burns) h += b.flux;
    }
    for (const auto& em : emitters) {
        h += em.remaining;
        for (const auto& b : em.burns) h += b.flux;
    }
    for (const auto& m : modifiers) h += m.flux;
    for (const auto& g : gates) {
        h += g.remaining;
        for (const auto& b : g.burns) h += b.flux;
    }
    for (const auto& [_, j] : joins) h += j.raw * j.scale;
    return h;
}

void OgmrRunImpl::finishTick(void* ud) {
    if (ledger.enabled) {
        const double imb = ledger.imbalance(held());
        if (imb > maxImbalance) maxImbalance = imb;
    }
    if (!done && isIdle()) {
        done = true;
        OgmrEvent ev{};
        ev.runId = runId;
        ev.time = t;
        ev.type = OGMR_EVENT_DONE;
        ev.instanceIndex = -1;
        ev.nodeIndex = -1;
        ev.fromInstance = -1;
        ev.fromPort = -1;
        emitEvent(ud, ev);
    }
}

void OgmrRunImpl::start(OgmrBytesView initialLocus) {
    void* ud = adapterUserdata();
    InStepGuard stepGuard(inStep);
    const auto& m = *activeMagic;
    const double budget = ledger.budget;
    double used = 0.0;
    for (size_t i = 0; i < m.instances.size(); ++i) {
        const double w = i < m.entry.size() ? m.entry[i] : 0.0;
        used += w;
        if (w > 0.0) {
            auto it = incoming.find(static_cast<int>(i));
            if (m.instances[i].join == OGMR_JOIN_ALL && it != incoming.end() && it->second.contains("entry")) {
                arrive(ud, static_cast<int>(i), "entry", -1, -1, LocusSrc::fromBytes(&alloc, initialLocus), budget * w);
            } else {
                enterInstance(ud, static_cast<int>(i), LocusSrc::fromBytes(&alloc, initialLocus), budget * w);
            }
        }
    }
    ledger.dissipate("entry-sink", budget * (1.0 - used));
    drain(ud);
    finishTick(ud);
}

OgmrStatus OgmrRunImpl::step(double dtIn) {
    if (inStep) return OGMR_STATUS_REENTRANT_CALL;
    if (done) return OGMR_STATUS_OK;
    void* ud = adapterUserdata();
    InStepGuard stepGuard(inStep);

    const double dt = clampVal(finiteOr(dtIn, 0.0), 0.0, adapter->limits.maxTickDt);
    t += dt;
    tickActivations = 0;
    tickDeliveries = 0;

    drain(ud);
    updateCarriers(ud, dt);
    drain(ud);
    updateEmitters(ud, dt);
    updateModifiers(ud, dt);
    updateGates(ud, dt);
    drain(ud);
    joinTimeouts(ud);

    if (t >= adapter->limits.maxDuration && !isIdle()) {
        abortRun(ud, "max-duration");
    } else {
        finishTick(ud);
    }

    return OGMR_STATUS_OK;
}

OgmrStatus OgmrRunImpl::cancel() {
    if (inStep) return OGMR_STATUS_REENTRANT_CALL;
    if (done) return OGMR_STATUS_OK;
    void* ud = adapterUserdata();
    InStepGuard stepGuard(inStep);
    abortRun(ud, "cancelled");
    return OGMR_STATUS_OK;
}

void OgmrRunImpl::enterInstance(void* /*ud*/, int instance, const LocusSrc& src, double flux) {
    if (!(flux > 0.0)) return;
    const auto& def = defOf(instance).spell;
    if (def.nodes.empty()) {
        ledger.dissipate("empty-spell", flux);
        return;
    }
    double used = 0.0;
    for (size_t ni = 0; ni < def.nodes.size(); ++ni) {
        const double w = ni < def.entry.size() ? def.entry[ni] : 0.0;
        used += w;
        if (w > 0.0) schedule(instance, static_cast<int>(ni), def.nodes[ni], src, flux * w);
    }
    ledger.dissipate("spell-entry-sink", flux * (1.0 - used));
}

void OgmrRunImpl::schedule(int instance, int nodeIdx, const FlowNodeData& node, LocusSrc src, double flux) {
    if (!(flux > 0.0)) return;
    queue.emplace_back(t + node.onset, nextSeq++, instance, nodeIdx, std::move(src), flux);
    std::push_heap(queue.begin(), queue.end(), PendingGreater{});
    queued += flux;
}

void OgmrRunImpl::scheduleTarget(int instance, int to, LocusSrc src, double flux) {
    const auto& nodes = defOf(instance).spell.nodes;
    if (to >= 0 && static_cast<size_t>(to) < nodes.size()) {
        schedule(instance, to, nodes[static_cast<size_t>(to)], std::move(src), flux);
    } else {
        ledger.dissipate("sink", flux);
    }
}

void OgmrRunImpl::drain(void* ud) {
    while (!queue.empty() && queue.front().at <= t + kTimeEps) {
        std::pop_heap(queue.begin(), queue.end(), PendingGreater{});
        Pending p = std::move(queue.back());
        queue.pop_back();
        queued = queue.empty() ? 0.0 : (queued - p.flux);
        if (++tickActivations > adapter->limits.maxActivationsPerTick) {
            stats.limitHits++;
            ledger.dissipate("limit:activations", p.flux);
            continue;
        }
        activate(ud, p);
    }
}

void OgmrRunImpl::activate(void* ud, const Pending& p) {
    if (p.flux < eps) {
        ledger.dissipate("quantum", p.flux);
        return;
    }
    if (hostDead(p.src)) {
        ledger.dissipate("host-ended", p.flux);
        return;
    }
    stats.activations++;
    const auto& node = defOf(p.instance).spell.nodes[static_cast<size_t>(p.nodeIdx)];
    const LocusBlob& locus = locusOf(p.src);

    OgmrEvent ev{};
    ev.runId = runId;
    ev.time = t;
    ev.type = OGMR_EVENT_ACTIVATE;
    ev.instanceIndex = p.instance;
    ev.nodeIndex = p.nodeIdx;
    ev.role = node.role;
    ev.locus = bytesOf(locus);
    ev.flux = p.flux;
    ev.fromInstance = -1;
    ev.fromPort = -1;
    emitEvent(ud, ev);

    switch (node.role) {
        case OGMR_ROLE_EMIT:      startEmit(ud, p, node, locus); break;
        case OGMR_ROLE_MODULATE:  startModulate(ud, p, node, locus); break;
        case OGMR_ROLE_PROPAGATE: startPropagate(ud, p, node, locus); break;
        case OGMR_ROLE_GATE:      startGate(ud, p, node); break;
        case OGMR_ROLE_PORT:      relayPort(ud, p, node); break;
        default: break;
    }
}

// ---- P3 budget-scaled aspects ---------------------------------------------------------------

OgmrRunImpl::P3Result OgmrRunImpl::resolveAspectsP3(
    const std::vector<ChannelData>& channels,
    double eMods,
    double life
) {
    P3Result out;
    if (channels.empty() || !(eMods > 0.0)) {
        out.unused = eMods;
        return out;
    }
    double wsum = 0.0;
    for (const auto& c : channels) wsum += c.weight;
    if (!(wsum > 0.0)) {
        out.unused = eMods;
        return out;
    }
    const auto& reg = adapter->reg->core;
    for (const auto& ch : channels) {
        const double em = (eMods * ch.weight) / wsum;
        const auto& res = adapter->aspectRoute(ch.conceptId);
        out.unsupported += em * (1.0 - res.efficiency);
        for (const auto& r : res.routes) {
            const double routeAlloc = em * r.weight;
            const auto* rc = reg.conceptById(r.targetId);
            if (!rc || rc->decl.kind != OGMR_CONCEPT_KIND_MODULATION) {
                out.unsupported += routeAlloc;
                continue;
            }
            const auto& decl = rc->decl;
            const double rawStr = clampVal(ch.value * static_cast<double>(r.sign), -1.0, 1.0);
            const double needed = decl.cost * std::abs(rawStr) * life;
            double effStr = rawStr;
            double used = 0.0;
            if (needed <= 1e-15) {
                out.unused += routeAlloc;
            } else if (routeAlloc >= needed) {
                used = needed;
                out.unused += routeAlloc - needed;
            } else {
                effStr = rawStr * (routeAlloc / needed);
                used = routeAlloc;
            }
            out.resolved.push_back(OgmrResolvedAspect{
                r.targetId,
                computeModifierValue(decl.algebra, decl.neutral, decl.bounds[0], decl.bounds[1], effStr),
                effStr,
            });
            if (used > 0.0) {
                out.burns.push_back(Burn{r.targetId, r.target, used, used / life, effStr});
            }
        }
    }
    return out;
}

std::pair<double, OgmrRunImpl::P3Result> OgmrRunImpl::splitAspectsP3(
    const std::vector<ChannelData>& channels,
    double flux,
    double life
) {
    double share = 0.0;
    for (const auto& c : channels) share += c.weight;
    auto asp = resolveAspectsP3(channels, flux * share, life);
    ledger.dissipate("unsupported", asp.unsupported);
    ledger.dissipate("unused", asp.unused);
    return {flux * (1.0 - share), std::move(asp)};
}

void OgmrRunImpl::stepBurns(std::vector<Burn>& burns, double dt) {
    for (auto& b : burns) {
        if (!(b.flux > 0.0)) continue;
        const double spend = std::min(b.flux, b.rate * dt);
        b.flux -= spend;
        ledger.deliver(b.targetRef, spend, t, b.sign);
    }
}

void OgmrRunImpl::flushBurns(std::vector<Burn>& burns) {
    for (auto& b : burns) {
        if (b.flux > 0.0) {
            ledger.deliver(b.targetRef, b.flux, t, b.sign);
            b.flux = 0.0;
        }
    }
}

void OgmrRunImpl::dissipateBurns(std::vector<Burn>& burns, std::string_view reason) {
    for (auto& b : burns) {
        if (b.flux > 0.0) {
            ledger.dissipate(reason, b.flux);
            b.flux = 0.0;
        }
    }
}

// ---- emit -----------------------------------------------------------------------------------

void OgmrRunImpl::startEmit(void* ud, const Pending& p, const FlowNodeData& node, const LocusBlob& locus) {
    const bool isCont = node.duration > kInstant;
    if (isCont && processCount() >= adapter->limits.maxProcesses) {
        stats.limitHits++;
        ledger.dissipate("limit:processes", p.flux);
        return;
    }
    const double life = std::max(node.duration, kInstant);
    auto [eBody, asp] = splitAspectsP3(node.aspects, p.flux, life);

    const auto& reg = adapter->reg->core;
    std::vector<Part> parts;
    double wsum = 0.0;
    double routed = 0.0;
    for (const auto& ch : node.channels) {
        wsum += ch.weight;
        const auto& res = adapter->deliveryRoute(ch.conceptId);
        double routedCh = 0.0;
        for (const auto& r : res.routes) {
            const auto* rc = reg.conceptById(r.targetId);
            if (!rc || !(rc->decl.cost > 0.0)) continue;
            parts.push_back(Part{r.targetId, r.target, ch.weight * r.weight, ch.value * static_cast<double>(r.sign), rc->decl.cost});
            routedCh += r.weight;
        }
        routed += ch.weight * routedCh;
        ledger.dissipate("unsupported", eBody * ch.weight * (1.0 - routedCh));
    }
    ledger.dissipate("channel-sink", eBody * (1.0 - wsum));
    if (!(routed > 0.0)) {
        dissipateBurns(asp.burns, "unused");
        return;
    }

    const double live = eBody * routed;
    auto scope = adapter->resolveScope(node.scope);
    for (auto& part : parts) part.frac /= routed;

    if (!isCont) {
        flushBurns(asp.burns);
        deliverParts(ud, scope, asp.resolved, parts, live, locus, 0.0, 0.0);
        return;
    }

    EmitterInst em(&alloc);
    em.id = nextInstance++;
    em.instance = p.instance;
    em.node = p.nodeIdx;
    em.scope = std::move(scope);
    em.aspects = std::move(asp.resolved);
    em.src = p.src;
    em.parts = std::move(parts);
    em.burns = std::move(asp.burns);
    em.remaining = live;
    em.rate = live / node.duration;
    em.born = t;
    em.duration = node.duration;
    emitters.push_back(std::move(em));
}

void OgmrRunImpl::deliverParts(
    void* ud,
    const std::optional<ResolvedScopeRuntime>& scope,
    const std::vector<OgmrResolvedAspect>& aspects,
    const std::vector<Part>& parts,
    double flux,
    const LocusBlob& locus,
    double progress,
    double elapsed
) {
    OgmrScopeUse scView = scope ? scope->toView() : OGMR_SCOPE_USE_INIT;
    for (const auto& part : parts) {
        const double e = flux * part.frac;
        if (!(e > 0.0)) continue;
        if (++tickDeliveries > adapter->limits.maxDeliveriesPerTick) {
            stats.limitHits++;
            ledger.dissipate("limit:deliveries", e);
            continue;
        }
        const double cost = part.cost;
        const double amount = (part.sign * e) / cost;
        OgmrDelivery d{};
        d.conceptId = part.targetId;
        d.amount = amount;
        d.locus = bytesOf(locus);
        d.scope = scView;
        d.aspects = aspects.empty() ? nullptr : aspects.data();
        d.aspectCount = aspects.size();
        d.progress = progress;
        d.elapsed = elapsed;
        d.source = source;

        OgmrReceipt rc = adapter->vtable.deliver(ud, &d);
        const double absorbed = clampVal(finiteOr(rc.absorbed, 0.0), 0.0, std::abs(amount));
        stats.deliveries++;
        const double ea = std::min(e, absorbed * cost);
        ledger.deliver(part.targetRef, ea, t, part.sign);
        ledger.dissipate("unabsorbed", e - ea);
    }
}

void OgmrRunImpl::updateEmitters(void* ud, double dt) {
    size_t w = 0;
    for (size_t i = 0; i < emitters.size(); ++i) {
        auto& em = emitters[i];
        if (hostDead(em.src)) {
            ledger.dissipate("host-ended", em.remaining);
            dissipateBurns(em.burns, "host-ended");
            continue;
        }
        const LocusBlob& locus = locusOf(em.src);
        const double chunk = std::min(em.remaining, em.rate * dt);
        em.remaining -= chunk;
        const double elapsed = t - em.born;
        const double progress = clampVal(elapsed / em.duration, 0.0, 1.0);
        deliverParts(ud, em.scope, em.aspects, em.parts, chunk, locus, progress, elapsed);
        stepBurns(em.burns, dt);
        if (em.remaining > eps * kDrainRatioEps) {
            if (w != i) emitters[w] = std::move(em);
            ++w;
        } else {
            ledger.dissipate("quantum", em.remaining);
            flushBurns(em.burns);
        }
    }
    emitters.erase(emitters.begin() + static_cast<ptrdiff_t>(w), emitters.end());
}

// ---- modulate (M2 billing) ------------------------------------------------------------------

void OgmrRunImpl::startModulate(void* ud, const Pending& p, const FlowNodeData& node, const LocusBlob& locus) {
    auto scope = adapter->resolveScope(node.scope);
    OgmrScopeUse scView = scope ? scope->toView() : OGMR_SCOPE_USE_INIT;
    const auto& reg = adapter->reg->core;
    double wsum = 0.0;
    for (const auto& ch : node.channels) {
        wsum += ch.weight;
        const double eCh = p.flux * ch.weight;
        const auto& res = adapter->deliveryRoute(ch.conceptId);
        ledger.dissipate("unsupported", eCh * (1.0 - res.efficiency));
        for (const auto& r : res.routes) {
            const double e = eCh * r.weight;
            const auto* rc = reg.conceptById(r.targetId);
            if (!rc || rc->decl.kind != OGMR_CONCEPT_KIND_MODULATION || !adapter->vtable.applyModifier) {
                ledger.dissipate("unsupported", e);
                continue;
            }
            const auto& decl = rc->decl;
            const double strength = clampVal(ch.value * static_cast<double>(r.sign), -1.0, 1.0);
            const double baseRate = decl.cost * std::abs(strength);
            if (!(baseRate > 0.0) || node.duration <= kZeroEps) {
                ledger.dissipate("unused", e);
                continue;
            }
            if (processCount() >= adapter->limits.maxProcesses) {
                stats.limitHits++;
                ledger.dissipate("limit:processes", e);
                continue;
            }
            OgmrModifierApplication app{};
            app.conceptId = r.targetId;
            app.value = computeModifierValue(decl.algebra, decl.neutral, decl.bounds[0], decl.bounds[1], strength);
            app.strength = strength;
            app.locus = bytesOf(locus);
            app.scope = scView;
            app.source = source;

            OgmrModifierResult applied = adapter->vtable.applyModifier(ud, &app);
            if (!applied.accepted) {
                ledger.dissipate("unabsorbed", e);
                continue;
            }
            ModifierRollback rollback{adapter, ud, applied.handle};
            const double costScale = (std::isfinite(applied.costScale) && applied.costScale > 0.0) ? applied.costScale : 1.0;
            const double rate = baseRate * costScale;
            const double dur = (!std::isfinite(rate) || rate <= 0.0) ? 0.0 : std::min(node.duration, e / rate);
            const double used = (dur <= kZeroEps) ? 0.0 : std::min(e, rate * dur);
            ledger.dissipate("unused", e - used);
            if (dur <= kZeroEps || used <= 0.0) {
                ledger.dissipate("unused", used);
                continue;
            }
            const uint64_t id = nextInstance++;
            ModifierInst m(&alloc);
            m.id = id;
            m.instance = p.instance;
            m.node = p.nodeIdx;
            m.handle = applied.handle;
            m.targetId = r.targetId;
            m.targetRef = r.target;
            m.strength = strength;
            m.flux = used;
            m.rate = rate;
            m.endAt = t + dur;
            m.src = p.src;
            m.locus = locus;
            modifiers.push_back(std::move(m));
            rollback.armed = false;
            stats.modifiersApplied++;

            OgmrEvent ev{};
            ev.runId = runId;
            ev.time = t;
            ev.type = OGMR_EVENT_MODIFIER_APPLY;
            ev.instanceIndex = p.instance;
            ev.nodeIndex = p.nodeIdx;
            ev.processId = id;
            ev.locus = bytesOf(locus);
            ev.flux = used;
            ev.fromInstance = -1;
            ev.fromPort = -1;
            ev.detail = fromSv(r.target);
            emitEvent(ud, ev);
        }
    }
    ledger.dissipate("channel-sink", p.flux * (1.0 - wsum));
}

void OgmrRunImpl::revokeModifier(void* ud, ModifierInst& m) {
    m.active = false;
    if (adapter->vtable.revokeModifier) {
        adapter->vtable.revokeModifier(ud, m.handle);
    }
    stats.modifiersRevoked++;
    OgmrEvent ev{};
    ev.runId = runId;
    ev.time = t;
    ev.type = OGMR_EVENT_MODIFIER_REVOKE;
    ev.instanceIndex = m.instance;
    ev.nodeIndex = m.node;
    ev.processId = m.id;
    ev.locus = bytesOf(m.locus);
    ev.fromInstance = -1;
    ev.fromPort = -1;
    ev.detail = fromSv(m.targetRef);
    emitEvent(ud, ev);
}

void OgmrRunImpl::updateModifiers(void* ud, double dt) {
    size_t w = 0;
    for (size_t i = 0; i < modifiers.size(); ++i) {
        auto& m = modifiers[i];
        if (hostDead(m.src)) {
            ledger.dissipate("host-ended", m.flux);
            m.flux = 0.0;
            revokeModifier(ud, m);
            continue;
        }
        if (m.src.isCarrier) {
            m.locus = locusOf(m.src);
            if (adapter->vtable.moveModifier) {
                adapter->vtable.moveModifier(ud, m.handle, bytesOf(m.locus));
            }
        }
        const double spend = std::min(m.flux, m.rate * dt);
        m.flux -= spend;
        ledger.deliver(m.targetRef, spend, t, m.strength);
        if (t >= m.endAt - kTimeEps || m.flux <= eps * kDrainRatioEps) {
            ledger.deliver(m.targetRef, m.flux, t, m.strength);
            m.flux = 0.0;
            revokeModifier(ud, m);
        } else {
            if (w != i) modifiers[w] = std::move(m);
            ++w;
        }
    }
    modifiers.erase(modifiers.begin() + static_cast<ptrdiff_t>(w), modifiers.end());
}

// ---- propagate ------------------------------------------------------------------------------

void OgmrRunImpl::startPropagate(void* ud, const Pending& p, const FlowNodeData& node, const LocusBlob& locus) {
    if (!adapter->hasCarriers) {
        ledger.dissipate("unsupported", p.flux);
        return;
    }
    const double overhead = p.flux * kPropagateOverhead;
    ledger.dissipate("launch", overhead);
    const double payload = p.flux - overhead;

    if (!(node.count > 0.0) || !std::isfinite(node.count)) {
        ledger.dissipate("unused", payload);
        return;
    }
    const double clampedCount = std::min(node.count, static_cast<double>(INT_MAX - 1));
    const int full = static_cast<int>(std::floor(clampedCount + kTimeEps));
    const double frac = std::max(0.0, clampedCount - static_cast<double>(full));
    const bool hasFrac = frac > kDrainRatioEps;
    const int total = full + (hasFrac ? 1 : 0);
    const double wsum = static_cast<double>(full) + (hasFrac ? frac : 0.0);
    if (total <= 0 || !(wsum > 0.0)) {
        ledger.dissipate("unused", payload);
        return;
    }

    const auto& outEdges = edgesOf(p.instance, p.nodeIdx);
    double edgeSum = 0.0;
    for (const auto& ed : outEdges) edgeSum += ed.weight;
    double modShare = 0.0;
    for (const auto& ch : node.modifiers) modShare += ch.weight;

    auto scope = adapter->resolveScope(node.scope);
    OgmrScopeUse scView = scope ? scope->toView() : OGMR_SCOPE_USE_INIT;
    const double life = std::max(node.duration, kInstant);

    std::optional<P3Result> fullP3;
    if (full > 0) fullP3 = resolveAspectsP3(node.modifiers, (payload / wsum) * modShare, life);

    for (int i = 0; i < total; ++i) {
        if (aliveCarriers >= adapter->limits.maxCarriers) {
            const int remCount = total - i;
            const int remFull = std::max(0, full - i);
            const double remW = static_cast<double>(remFull) + (hasFrac ? frac : 0.0);
            stats.limitHits += static_cast<uint64_t>(remCount);
            ledger.dissipate("limit:carriers", (payload * remW) / wsum);
            break;
        }
        const double w = i < full ? 1.0 : frac;
        const double e = (payload * w) / wsum;
        P3Result p3 = (i < full && fullP3) ? *fullP3 : resolveAspectsP3(node.modifiers, e * modShare, life);

        OgmrCarrierLaunch launch{};
        launch.locus = bytesOf(locus);
        launch.index = static_cast<uint32_t>(i);
        launch.count = node.count;
        launch.scope = scView;
        launch.modifiers = p3.resolved.empty() ? nullptr : p3.resolved.data();
        launch.modifierCount = p3.resolved.size();
        launch.source = source;

        OgmrCarrierLaunchResult res = adapter->vtable.launchCarrier(ud, &launch);
        if (!res.accepted) {
            ledger.dissipate("unabsorbed", e);
            continue;
        }
        CarrierRollback rollback{adapter, ud, res.handle};

        const size_t cIdx = carrierPool.size();
        carrierPool.emplace_back(&alloc);
        auto& c = carrierPool.back();
        c.id = nextInstance++;
        c.instance = p.instance;
        c.node = p.nodeIdx;
        c.locus = locus;
        c.endAt = t + node.duration;
        c.alive = false;
        c.burns = std::move(p3.burns);
        c.hasHandle = false;
        c.handle = res.handle;

        const double kids = e * (1.0 - modShare);
        for (const auto& ed : outEdges) {
            const double ec = kids * ed.weight;
            if (ed.event == OGMR_FLOW_EVENT_END) {
                c.endEdges.push_back(HeldEdge{ed.to, ec, ec});
            } else if (ed.event == OGMR_FLOW_EVENT_EXPIRE) {
                c.expireEdges.push_back(HeldEdge{ed.to, ec, ec});
            } else if (ed.event == OGMR_FLOW_EVENT_CONTACT) {
                c.contactEdges.push_back(HeldEdge{ed.to, ec, ec * node.perContact});
            }
        }

        activeCarriers.push_back(cIdx);
        c.alive = true;
        c.hasHandle = true;
        rollback.armed = false;
        aliveCarriers++;
        stats.carriersSpawned++;

        for (const auto& ed : outEdges) {
            if (ed.event == OGMR_FLOW_EVENT_START) {
                scheduleTarget(p.instance, ed.to, LocusSrc::fromCarrier(&alloc, cIdx), kids * ed.weight);
            }
        }

        ledger.dissipate("unsupported", p3.unsupported);
        ledger.dissipate("unused", p3.unused);
        ledger.dissipate("sink", kids * (1.0 - edgeSum));

        OgmrEvent ev{};
        ev.runId = runId;
        ev.time = t;
        ev.type = OGMR_EVENT_CARRIER_SPAWN;
        ev.instanceIndex = p.instance;
        ev.nodeIndex = p.nodeIdx;
        ev.processId = c.id;
        ev.locus = bytesOf(c.locus);
        ev.flux = e;
        ev.fromInstance = -1;
        ev.fromPort = -1;
        emitEvent(ud, ev);
    }
    if (aliveCarriers > stats.maxCarriersAlive) stats.maxCarriersAlive = aliveCarriers;
}

void OgmrRunImpl::fireContact(size_t carrierIdx, const LocusBlob& contactLocus) {
    auto& c = carrierPool[carrierIdx];
    for (auto& h : c.contactEdges) {
        const double e = std::min(h.flux, h.per);
        h.flux -= e;
        scheduleTarget(c.instance, h.to, LocusSrc::fromBlob(contactLocus), e);
    }
}

void OgmrRunImpl::releaseCarrierHandle(void* ud, CarrierInst& c) {
    if (!c.hasHandle) return;
    if (adapter->vtable.releaseCarrier) adapter->vtable.releaseCarrier(ud, c.handle);
    c.hasHandle = false;
}

void OgmrRunImpl::endCarrier(void* ud, size_t carrierIdx, const char* why, const LocusBlob& finalLocus) {
    auto& c = carrierPool[carrierIdx];
    c.alive = false;
    aliveCarriers--;
    c.endLocus = finalLocus;
    c.hasEndLocus = true;
    const bool isExpire = (std::string_view(why) == "expire");
    for (const auto& h : c.endEdges) scheduleTarget(c.instance, h.to, LocusSrc::fromBlob(finalLocus), h.flux);
    for (const auto& h : c.expireEdges) {
        if (isExpire) scheduleTarget(c.instance, h.to, LocusSrc::fromBlob(finalLocus), h.flux);
        else ledger.dissipate("expire-missed", h.flux);
    }
    for (const auto& h : c.contactEdges) ledger.dissipate("contact-unused", h.flux);
    dissipateBurns(c.burns, "unused");
    c.endEdges.clear();
    c.expireEdges.clear();
    c.contactEdges.clear();
    c.burns.clear();
    releaseCarrierHandle(ud, c);

    OgmrEvent ev{};
    ev.runId = runId;
    ev.time = t;
    ev.type = OGMR_EVENT_CARRIER_END;
    ev.instanceIndex = c.instance;
    ev.nodeIndex = c.node;
    ev.processId = c.id;
    ev.locus = bytesOf(finalLocus);
    ev.fromInstance = -1;
    ev.fromPort = -1;
    ev.detail = fromSv(why);
    emitEvent(ud, ev);
}

void OgmrRunImpl::updateCarriers(void* ud, double dt) {
    const size_t n = activeCarriers.size();
    for (size_t i = 0; i < n; ++i) {
        const size_t cIdx = activeCarriers[i];
        if (!carrierPool[cIdx].alive) continue;
        trackCarrierInst(ud, cIdx);
        if (carrierPool[cIdx].alive) stepBurns(carrierPool[cIdx].burns, dt);
    }
    size_t w = 0;
    for (size_t i = 0; i < activeCarriers.size(); ++i) {
        if (carrierPool[activeCarriers[i]].alive) activeCarriers[w++] = activeCarriers[i];
    }
    activeCarriers.resize(w);
}

void OgmrRunImpl::trackCarrierInst(void* ud, size_t carrierIdx) {
    auto& c = carrierPool[carrierIdx];
    carrierSink_.reset();
    const OgmrBool ok = adapter->vtable.trackCarrier(ud, c.handle, &carrierSink_);
    if (carrierSink_.oom) throw std::bad_alloc();
    if (!ok) {
        endCarrier(ud, carrierIdx, "contact", c.locus);
        return;
    }
    if (carrierSink_.hasLocus) c.locus = carrierSink_.locus;

    const bool hasContacts = !carrierSink_.contacts.empty();
    const bool stopped = carrierSink_.stopped;
    for (const auto& hit : carrierSink_.contacts) {
        fireContact(carrierIdx, hit.locus);
        if (adapter->vtable.onEvent) {
            OgmrEvent ev{};
            ev.runId = runId;
            ev.time = t;
            ev.type = OGMR_EVENT_CARRIER_CONTACT;
            ev.instanceIndex = c.instance;
            ev.nodeIndex = c.node;
            ev.processId = c.id;
            ev.locus = bytesOf(hit.locus);
            ev.fromInstance = -1;
            ev.fromPort = -1;
            std::string_view det = hit.detail.empty() ? std::string_view("contact") : std::string_view(hit.detail);
            ev.detail = fromSv(det);
            emitEvent(ud, ev);
        }
    }

    if (stopped) {
        if (hasContacts) {
            LocusBlob lastContactLocus = carrierSink_.contacts.back().locus;
            drain(ud);
            carrierPool[carrierIdx].locus = lastContactLocus;
            endCarrier(ud, carrierIdx, "contact", lastContactLocus);
        } else {
            endCarrier(ud, carrierIdx, "contact", carrierPool[carrierIdx].locus);
        }
        return;
    }
    if (t >= carrierPool[carrierIdx].endAt - kTimeEps) {
        endCarrier(ud, carrierIdx, "expire", carrierPool[carrierIdx].locus);
    }
}

// ---- gate -----------------------------------------------------------------------------------

void OgmrRunImpl::startGate(void* ud, const Pending& p, const FlowNodeData& node) {
    const bool isCont = node.duration > kInstant;
    if (isCont && processCount() >= adapter->limits.maxProcesses) {
        stats.limitHits++;
        ledger.dissipate("limit:processes", p.flux);
        return;
    }
    const double life = std::max(node.duration, kInstant);
    auto [eBody, asp] = splitAspectsP3(node.aspects, p.flux, life);

    const SenseRoute* sense = nullptr;
    if (node.trigger == OGMR_GATE_TRIGGER_SENSE && node.sensorId != OGMR_CONCEPT_ID_INVALID) {
        const auto& opt = adapter->senseRoute(node.sensorId);
        if (opt) sense = &*opt;
    }
    auto scope = adapter->resolveScope(node.scope);

    GateInst g(&alloc);
    g.id = nextInstance++;
    g.instance = p.instance;
    g.nodeIdx = p.nodeIdx;
    g.node = &node;
    g.scope = std::move(scope);
    g.aspects = std::move(asp.resolved);
    g.burns = std::move(asp.burns);
    g.src = p.src;
    g.e0 = eBody;
    g.remaining = eBody;
    g.born = t;
    g.endAt = t + node.duration;
    g.ready = 1.0;
    g.lastT = t;
    g.sense = sense;

    if (!isCont) {
        const LocusBlob& locus = locusOf(g.src);
        const double s = triggerStrength(ud, g, locus);
        const double spent = std::min(1.0, std::max(0.0, s));
        if (s * spent > kTimeEps) fireGate(ud, g, locus, s * spent);
        ledger.dissipate("react-expired", g.remaining);
        flushBurns(g.burns);
        return;
    }
    gates.push_back(std::move(g));
}

double OgmrRunImpl::triggerStrength(void* ud, const GateInst& g, const LocusBlob& locus) {
    if (g.node->trigger == OGMR_GATE_TRIGGER_PERIODIC) return 1.0;
    if (!g.sense) return 0.0;
    double raw = 0.0;
    const double elapsed = t - g.born;
    OgmrScopeUse scView = g.scope ? g.scope->toView() : OGMR_SCOPE_USE_INIT;
    for (const auto& term : g.sense->terms) {
        OgmrSenseQuery q{};
        q.conceptId = term.targetId;
        q.locus = bytesOf(locus);
        q.scope = scView;
        q.aspects = g.aspects.empty() ? nullptr : g.aspects.data();
        q.aspectCount = g.aspects.size();
        q.elapsed = elapsed;
        q.source = source;
        double v = adapter->vtable.sense(ud, &q);
        raw += finiteOr(v, 0.0) * term.factor;
    }
    return senseStrength(raw, g.node->threshold, g.node->polarity);
}

void OgmrRunImpl::updateGates(void* ud, double dt) {
    size_t w = 0;
    for (size_t i = 0; i < gates.size(); ++i) {
        auto& g = gates[i];
        const bool dead = hostDead(g.src);
        if (dead || g.remaining < eps) {
            const char* why = dead ? "host-ended" : "react-expired";
            ledger.dissipate(why, g.remaining);
            dissipateBurns(g.burns, why);
            continue;
        }
        stepBurns(g.burns, dt);
        const double now = std::min(t, g.endAt);
        const double avail = g.ready + std::max(0.0, now - g.lastT) / std::max(g.node->cooldown, kZeroEps);
        g.lastT = now;
        g.ready = std::min(1.0, avail);
        const bool finalTick = t >= g.endAt - kTimeEps;
        if (avail >= 1.0 - kTimeEps || finalTick) {
            const LocusBlob& locus = locusOf(g.src);
            const double s = triggerStrength(ud, g, locus);
            const double spent = std::min(1.0, std::max(0.0, avail - (1.0 - s)));
            if (s * spent > kTimeEps) {
                g.ready = clampVal(avail - spent, 0.0, 1.0);
                fireGate(ud, g, locus, s * spent);
            }
        }
        if (finalTick) {
            ledger.dissipate("react-expired", g.remaining);
            flushBurns(g.burns);
        } else {
            if (w != i) gates[w] = std::move(g);
            ++w;
        }
    }
    gates.erase(gates.begin() + static_cast<ptrdiff_t>(w), gates.end());
}

void OgmrRunImpl::fireGate(void* ud, GateInst& g, const LocusBlob& locus, double amount) {
    const double e = std::min(g.remaining, amount * g.node->perFire * g.e0);
    g.remaining -= e;
    stats.fires++;

    LocusBlob evolved(&alloc);
    bool hasEvolved = false;
    if (!g.aspects.empty() && adapter->vtable.evolveLocus) {
        OgmrLocusSinkImpl sink{&evolved, false, false};
        OgmrLocusEvolveQuery q{};
        q.locus = bytesOf(locus);
        q.aspects = g.aspects.data();
        q.aspectCount = g.aspects.size();
        q.elapsed = std::max(0.0, t - g.born);
        const OgmrBool ok = adapter->vtable.evolveLocus(ud, &q, &sink);
        if (sink.oom) throw std::bad_alloc();
        hasEvolved = (ok && sink.written);
    }
    const LocusBlob& firedLocus = hasEvolved ? evolved : locus;

    const auto& edges = edgesOf(g.instance, g.nodeIdx);
    double shares = 0.0;
    for (const auto& ed : edges) {
        shares += ed.weight;
        scheduleTarget(g.instance, ed.to, LocusSrc::fromBlob(firedLocus), e * ed.weight);
    }
    ledger.dissipate("sink", e * (1.0 - shares));

    if (adapter->vtable.onEvent) {
        char detailBuf[32];
        OgmrStringView detailView = OGMR_STRING_VIEW_INIT;
        if (amount < 1.0 - kTimeEps) {
            double rounded = std::round(amount * 10000.0) / 10000.0;
            int n = std::snprintf(detailBuf, sizeof(detailBuf), "partial %.4g", rounded);
            if (n > 0) detailView = OgmrStringView{detailBuf, static_cast<size_t>(n)};
        }

        OgmrEvent ev{};
        ev.runId = runId;
        ev.time = t;
        ev.type = OGMR_EVENT_FIRE;
        ev.instanceIndex = g.instance;
        ev.nodeIndex = g.nodeIdx;
        ev.processId = g.id;
        ev.locus = bytesOf(firedLocus);
        ev.flux = e;
        ev.fromInstance = -1;
        ev.fromPort = -1;
        ev.detail = detailView;
        emitEvent(ud, ev);
    }
}

// ---- port & Magic joins ---------------------------------------------------------------------

void OgmrRunImpl::relayPort(void* ud, const Pending& p, const FlowNodeData& node) {
    const std::string key = std::to_string(p.instance) + ":" + std::to_string(node.port);
    double used = 0.0;
    auto it = outLinks.find({p.instance, node.port});
    if (it != outLinks.end()) {
        for (const auto& [to, weight] : it->second) {
            used += weight;
            arrive(ud, to, key, p.instance, node.port, p.src, p.flux * weight);
        }
    }
    ledger.dissipate("relay-sink", p.flux * (1.0 - used));
}

void OgmrRunImpl::arrive(void* ud, int j, const std::string& key, int fromInst, int fromPort, const LocusSrc& src, double flux) {
    const auto& m = *activeMagic;
    if (j < 0 || static_cast<size_t>(j) >= m.instances.size() || defOf(j).spell.nodes.empty()) {
        ledger.dissipate("empty-spell", flux);
        return;
    }
    const LocusBlob& locus = locusOf(src);
    OgmrEvent ev{};
    ev.runId = runId;
    ev.time = t;
    ev.type = OGMR_EVENT_ARRIVE;
    ev.instanceIndex = j;
    ev.nodeIndex = -1;
    ev.locus = bytesOf(locus);
    ev.flux = flux;
    ev.fromInstance = fromInst;
    ev.fromPort = fromPort;
    emitEvent(ud, ev);

    if (m.instances[static_cast<size_t>(j)].join == OGMR_JOIN_EACH) {
        enterInstance(ud, j, src, flux);
        return;
    }

    auto jit = joins.find(j);
    if (jit != joins.end() && !fadeJoin(ud, j, jit->second)) {
        jit = joins.end();
    }
    if (jit == joins.end()) {
        JoinState js(&alloc);
        js.firstAt = t;
        js.lastLocus = locus;
        jit = joins.emplace(j, std::move(js)).first;
    }
    auto& js = jit->second;
    js.arrivals.insert(key);
    JoinEntry je(&alloc);
    je.locus = locus;
    je.weight = flux;
    js.entries.push_back(std::move(je));
    js.lastLocus = locus;
    js.raw += flux;
    ledger.dissipate("join-late", flux * (1.0 - js.scale));

    auto incIt = incoming.find(j);
    const size_t required = (incIt != incoming.end()) ? incIt->second.size() : 0;
    if (js.arrivals.size() >= required) {
        const double E = js.raw * js.scale;
        LocusBlob mergedBuf(&alloc);
        bool hasMerged = false;
        if (adapter->vtable.mergeLoci) {
            std::vector<OgmrLocusMergeEntry> viewEntries;
            viewEntries.reserve(js.entries.size());
            for (const auto& entry : js.entries) {
                viewEntries.push_back(OgmrLocusMergeEntry{bytesOf(entry.locus), entry.weight});
            }
            OgmrLocusSinkImpl sink{&mergedBuf, false, false};
            const OgmrBool ok = adapter->vtable.mergeLoci(ud, viewEntries.data(), viewEntries.size(), &sink);
            if (sink.oom) throw std::bad_alloc();
            hasMerged = (ok && sink.written);
        }
        const LocusBlob& merged = hasMerged ? mergedBuf : locus;
        joins.erase(j);

        OgmrEvent jev{};
        jev.runId = runId;
        jev.time = t;
        jev.type = OGMR_EVENT_JOIN;
        jev.instanceIndex = j;
        jev.nodeIndex = -1;
        jev.locus = bytesOf(merged);
        jev.flux = E;
        jev.fromInstance = -1;
        jev.fromPort = -1;
        emitEvent(ud, jev);

        enterInstance(ud, j, LocusSrc::fromBlob(merged), E);
    }
}

bool OgmrRunImpl::fadeJoin(void* ud, int j, JoinState& js) {
    const double win = (j >= 0 && static_cast<size_t>(j) < activeMagic->instances.size())
        ? activeMagic->instances[static_cast<size_t>(j)].window
        : 0.0;
    const double s = joinFactor(t - js.firstAt, win);
    if (s < js.scale) {
        ledger.dissipate("join-late", js.raw * (js.scale - s));
        js.scale = s;
    }
    if (js.scale > kZeroEps) return true;
    ledger.dissipate("join-timeout", js.raw * js.scale);
    js.scale = 0.0;
    LocusBlob last = std::move(js.lastLocus);
    double raw = js.raw;
    joins.erase(j);

    OgmrEvent ev{};
    ev.runId = runId;
    ev.time = t;
    ev.type = OGMR_EVENT_JOIN_TIMEOUT;
    ev.instanceIndex = j;
    ev.nodeIndex = -1;
    ev.locus = bytesOf(last);
    ev.flux = raw;
    ev.fromInstance = -1;
    ev.fromPort = -1;
    emitEvent(ud, ev);
    return false;
}

void OgmrRunImpl::joinTimeouts(void* ud) {
    std::vector<int> keys;
    keys.reserve(joins.size());
    for (const auto& [j, _] : joins) keys.push_back(j);
    for (int j : keys) {
        auto it = joins.find(j);
        if (it != joins.end()) fadeJoin(ud, j, it->second);
    }
}

// ---- abort / cancel -------------------------------------------------------------------------

void OgmrRunImpl::abortRun(void* ud, const char* reason) {
    // 1. Revoke/release all host handles first (noexcept) so OOM in ledger accounting cannot leak handles.
    for (auto& m : modifiers) {
        if (m.active) revokeModifier(ud, m);
    }
    for (size_t idx : activeCarriers) {
        releaseCarrierHandle(ud, carrierPool[idx]);
    }
    // 2. Account held flux in ledger when enabled.
    if (ledger.enabled) {
        for (const auto& m : modifiers) ledger.dissipate(reason, m.flux);
        for (auto& em : emitters) {
            ledger.dissipate(reason, em.remaining);
            dissipateBurns(em.burns, reason);
        }
        for (auto& g : gates) {
            ledger.dissipate(reason, g.remaining);
            dissipateBurns(g.burns, reason);
        }
        for (const auto& p : queue) ledger.dissipate(reason, p.flux);
        for (const auto& [_, j] : joins) ledger.dissipate(reason, j.raw * j.scale);
        for (size_t idx : activeCarriers) {
            auto& c = carrierPool[idx];
            if (c.alive) {
                for (const auto& e : c.endEdges) ledger.dissipate(reason, e.flux);
                for (const auto& e : c.expireEdges) ledger.dissipate(reason, e.flux);
                for (const auto& e : c.contactEdges) ledger.dissipate(reason, e.flux);
                dissipateBurns(c.burns, reason);
            }
        }
    }
    for (size_t idx : activeCarriers) {
        auto& c = carrierPool[idx];
        c.alive = false;
        c.endEdges.clear();
        c.expireEdges.clear();
        c.contactEdges.clear();
        c.burns.clear();
    }
    queue.clear();
    queued = 0.0;
    modifiers.clear();
    emitters.clear();
    gates.clear();
    joins.clear();
    activeCarriers.clear();
    aliveCarriers = 0;
    cancelled = true;

    OgmrEvent ev{};
    ev.runId = runId;
    ev.time = t;
    ev.type = OGMR_EVENT_CANCEL;
    ev.instanceIndex = -1;
    ev.nodeIndex = -1;
    ev.fromInstance = -1;
    ev.fromPort = -1;
    ev.detail = fromSv(reason);
    emitEvent(ud, ev);

    finishTick(ud);
}
