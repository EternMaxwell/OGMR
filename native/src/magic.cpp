#include "magic.hpp"
#include "macro.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace ogmr::detail {

namespace {

struct ProjCtx {
    const LexiconRegistryCore* reg = nullptr;
    std::string lexicon;
    RangeTable ranges = defaultRangeTable();
    bool hasVisibleSet = false;
    std::unordered_set<std::string> visible;
    bool hasMacroSet = false;
    std::unordered_set<std::string> macros;
};

ProjCtx ctxFor(const LexiconRegistryCore* reg, const std::string& lexicon) {
    ProjCtx c;
    c.reg = reg;
    c.lexicon = lexicon;
    const bool known = reg && reg->has(lexicon);
    if (known) {
        c.ranges = reg->rangesOf(lexicon);
        c.hasVisibleSet = true;
        auto vis = reg->visible(lexicon);
        c.visible.insert(vis.begin(), vis.end());
        c.hasMacroSet = true;
        auto macs = reg->visibleMacros(lexicon);
        c.macros.insert(macs.begin(), macs.end());
    } else if (reg) {
        c.hasVisibleSet = true;
    }
    return c;
}

bool conceptOk(const ProjCtx& ctx, const JsonValue* v, OgmrConceptKind requiredKind) {
    if (!v || !v->isString()) return false;
    const std::string& ref = v->asString();
    if (ref.find(':') == std::string::npos) return false;
    if (!ctx.reg) return true;
    if (ctx.hasVisibleSet && !ctx.visible.contains(ref)) return false;
    auto k = ctx.reg->kindOf(ref);
    return k.has_value() && *k == requiredKind;
}

std::vector<ChannelData> projectChannels(
    const ProjCtx& ctx,
    const JsonValue* input,
    OgmrConceptKind kind,
    size_t cap
) {
    std::vector<ChannelData> out;
    if (!input || !input->isArray()) return out;
    for (const auto& c : input->asArray()) {
        if (!c.isObject() || !conceptOk(ctx, c.find("concept"), kind)) continue;
        const std::string& conceptRef = c.find("concept")->asString();
        const double weight = std::max(0.0, finiteOrJson(c.find("weight"), 0.0));
        double value = 1.0;
        if (kind == OGMR_CONCEPT_KIND_SIGNAL) {
            const auto* decl = ctx.reg ? ctx.reg->flux(conceptRef) : nullptr;
            const bool isSigned = !ctx.reg || (decl && decl->kind == OGMR_CONCEPT_KIND_SIGNAL && decl->isSigned);
            value = (finiteOrJson(c.find("value"), 1.0) < 0.0 && isSigned) ? -1.0 : 1.0;
        } else {
            value = clampRangeJson(ratioStrength(), c.find("value"));
        }
        auto it = std::find_if(out.begin(), out.end(), [&](const ChannelData& x) {
            return x.conceptRef == conceptRef && (kind == OGMR_CONCEPT_KIND_MODULATION || x.value == value);
        });
        if (it != out.end()) {
            const double total = it->weight + weight;
            if (kind == OGMR_CONCEPT_KIND_MODULATION) {
                it->value = total > 0.0
                    ? (it->value * it->weight + value * weight) / total
                    : (it->value + value) / 2.0;
            }
            it->weight = total;
        } else {
            OgmrConceptId cid = ctx.reg ? ctx.reg->findConceptId(conceptRef) : OGMR_CONCEPT_ID_INVALID;
            out.push_back(ChannelData{conceptRef, cid, weight, value});
        }
    }
    return softCap(out, cap);
}

std::optional<ScopeUseData> projectScope(const ProjCtx& ctx, const JsonValue* x) {
    if (!x || !x->isObject() || !conceptOk(ctx, x->find("concept"), OGMR_CONCEPT_KIND_SCOPE)) {
        return std::nullopt;
    }
    ScopeUseData out;
    out.conceptRef = x->find("concept")->asString();
    out.conceptId = ctx.reg ? ctx.reg->findConceptId(out.conceptRef) : OGMR_CONCEPT_ID_INVALID;
    const auto* given = x->find("args");
    if (ctx.reg) {
        for (const auto& [k, r] : ctx.reg->scopeParams(out.conceptRef)) {
            const JsonValue* gv = (given && given->isObject()) ? given->find(k) : nullptr;
            out.args.emplace_back(k, clampRangeJson(r, gv));
        }
    } else if (given && given->isObject()) {
        for (const auto& [k, v] : given->asObject()) {
            if (v.isNumber() && std::isfinite(v.asNumber())) out.args.emplace_back(k, v.asNumber());
        }
    }
    return out;
}

std::optional<FlowNodeData> projectSingleNode(const ProjCtx& ctx, const JsonValue& x) {
    if (!x.isObject()) return std::nullopt;
    const auto* roleVal = x.find("role");
    if (!roleVal || !roleVal->isString()) return std::nullopt;
    auto roleOpt = parseRole(roleVal->asString());
    if (!roleOpt) return std::nullopt;

    FlowNodeData n;
    n.role = *roleOpt;
    n.onset = clampRangeJson(ctx.ranges[static_cast<size_t>(RangeKey::Onset)], x.find("onset"));
    n.scope = projectScope(ctx, x.find("scope"));

    switch (n.role) {
        case OGMR_ROLE_EMIT:
            n.duration = clampRangeJson(ctx.ranges[static_cast<size_t>(RangeKey::Duration)], x.find("duration"));
            n.channels = projectChannels(ctx, x.find("channels"), OGMR_CONCEPT_KIND_SIGNAL, kChannels);
            n.aspects = projectChannels(ctx, x.find("aspects"), OGMR_CONCEPT_KIND_MODULATION, kAspects);
            return n;
        case OGMR_ROLE_MODULATE:
            n.duration = clampRangeJson(ctx.ranges[static_cast<size_t>(RangeKey::Duration)], x.find("duration"));
            n.channels = projectChannels(ctx, x.find("channels"), OGMR_CONCEPT_KIND_MODULATION, kChannels);
            return n;
        case OGMR_ROLE_PROPAGATE:
            n.duration = clampRangeJson(ctx.ranges[static_cast<size_t>(RangeKey::Duration)], x.find("duration"));
            n.count = clampRangeJson(ctx.ranges[static_cast<size_t>(RangeKey::Count)], x.find("count"));
            n.perContact = clampRangeJson(ratioPerContact(), x.find("perContact"));
            n.modifiers = projectChannels(ctx, x.find("modifiers"), OGMR_CONCEPT_KIND_MODULATION, kAspects);
            return n;
        case OGMR_ROLE_GATE: {
            const auto* trig = x.find("trigger");
            n.trigger = (trig && trig->isString() && trig->asString() == "sense")
                ? OGMR_GATE_TRIGGER_SENSE
                : OGMR_GATE_TRIGGER_PERIODIC;
            if (n.trigger == OGMR_GATE_TRIGGER_SENSE && conceptOk(ctx, x.find("sensor"), OGMR_CONCEPT_KIND_SIGNAL)) {
                n.sensorRef = x.find("sensor")->asString();
                n.sensorId = ctx.reg ? ctx.reg->findConceptId(n.sensorRef) : OGMR_CONCEPT_ID_INVALID;
            }
            const Range thRange = ctx.reg
                ? ctx.reg->thresholdRange(ctx.lexicon, n.sensorRef)
                : ctx.ranges[static_cast<size_t>(RangeKey::Threshold)];
            n.duration = clampRangeJson(ctx.ranges[static_cast<size_t>(RangeKey::Duration)], x.find("duration"));
            n.polarity = finiteOrJson(x.find("polarity"), 1.0) < 0.0 ? -1 : 1;
            n.threshold = clampRangeJson(thRange, x.find("threshold"));
            n.cooldown = clampRangeJson(ctx.ranges[static_cast<size_t>(RangeKey::Cooldown)], x.find("cooldown"));
            n.perFire = clampRangeJson(ratioPerFire(), x.find("perFire"));
            n.aspects = projectChannels(ctx, x.find("aspects"), OGMR_CONCEPT_KIND_MODULATION, kAspects);
            return n;
        }
        case OGMR_ROLE_PORT: {
            n.scope.reset();
            const double pv = finiteOrJson(x.find("port"), -1.0);
            n.port = (isExactInt(pv) && pv >= 0.0 && pv <= static_cast<double>(INT_MAX))
                ? static_cast<int>(pv) : -1;
            return n;
        }
        default:
            return std::nullopt;
    }
}

struct ExpandedSpellRaw {
    std::vector<JsonValue> nodes;
    std::vector<double> entry;
    std::vector<FlowEdgeData> edges;
};

ExpandedSpellRaw expandSpellMacros(
    const ProjCtx& ctx,
    const std::vector<JsonValue>& rawNodes,
    const std::vector<JsonValue>& rawEntry,
    const std::vector<JsonValue>& rawEdges,
    std::vector<std::string>* errors = nullptr,
    const std::string& pathPrefix = {}
) {
    std::vector<JsonValue> nodes = rawNodes;
    std::vector<double> entry(rawNodes.size(), 0.0);
    for (size_t i = 0; i < rawNodes.size(); ++i) {
        entry[i] = i < rawEntry.size() ? std::max(0.0, finiteOrJson(&rawEntry[i], 0.0)) : 0.0;
    }
    std::vector<FlowEdgeData> edges;
    for (const auto& e : rawEdges) {
        if (!e.isObject()) continue;
        const double f = finiteOrJson(e.find("from"), -1.0);
        const double t = finiteOrJson(e.find("to"), -1.0);
        OgmrFlowEvent ev = OGMR_FLOW_EVENT_START;
        if (const auto* evVal = e.find("event"); evVal && evVal->isString()) {
            if (auto parsed = parseFlowEvent(evVal->asString())) ev = *parsed;
        }
        const double w = std::max(0.0, finiteOrJson(e.find("weight"), 0.0));
        if (isExactInt(f) && isExactInt(t) && f >= 0.0 && t < static_cast<double>(nodes.size()) && f < t) {
            edges.push_back(FlowEdgeData{static_cast<int>(f), ev, static_cast<int>(t), w});
        }
    }

    for (uint32_t pass = 0; pass < kMaxMacroNesting; ++pass) {
        bool anyMacro = false;
        for (const auto& n : nodes) if (isMacroCall(n)) { anyMacro = true; break; }
        if (!anyMacro) break;

        struct Span { size_t start = 0; size_t len = 0; std::vector<double> entry; bool valid = false; };
        std::vector<JsonValue> newNodes;
        std::vector<double> newEntry;
        std::vector<Span> spans(nodes.size());
        std::vector<FlowEdgeData> addedEdges;

        for (size_t idx = 0; idx < nodes.size(); ++idx) {
            const auto& node = nodes[idx];
            if (!isMacroCall(node)) {
                size_t start = newNodes.size();
                newNodes.push_back(node);
                newEntry.push_back(entry[idx]);
                spans[idx] = Span{start, 1, {1.0}, true};
                continue;
            }
            std::string at = pathPrefix.empty()
                ? ("nodes[" + std::to_string(idx) + "]")
                : (pathPrefix + ".nodes[" + std::to_string(idx) + "]");
            std::optional<ExpandedFragment> expanded;
            if (ctx.reg && ctx.hasMacroSet) {
                MacroCallEnv env{ctx.reg, &ctx.visible, &ctx.macros};
                expanded = expandMacroCall(node, env, errors, at);
            }
            if (!expanded || expanded->nodes.empty()) {
                spans[idx] = Span{};
                continue;
            }
            size_t start = newNodes.size();
            size_t subLen = expanded->nodes.size();
            std::vector<double> rawSubEntry(subLen, 0.0);
            for (size_t k = 0; k < subLen; ++k) rawSubEntry[k] = std::max(0.0, finiteOr(expanded->entry[k], 0.0));
            auto subEntry = capWeights(rawSubEntry);
            const double oldEntry = entry[idx];
            for (size_t k = 0; k < subLen; ++k) {
                newNodes.push_back(std::move(expanded->nodes[k]));
                newEntry.push_back(oldEntry * subEntry[k]);
            }
            spans[idx] = Span{start, subLen, std::move(subEntry), true};
            for (const auto& se : expanded->edges) {
                if (!se.isObject()) continue;
                double sf = finiteOrJson(se.find("from"), -1.0);
                double st = finiteOrJson(se.find("to"), -1.0);
                OgmrFlowEvent sev = OGMR_FLOW_EVENT_START;
                if (const auto* sevVal = se.find("event"); sevVal && sevVal->isString()) {
                    if (auto parsed = parseFlowEvent(sevVal->asString())) sev = *parsed;
                }
                double sw = std::max(0.0, finiteOrJson(se.find("weight"), 0.0));
                if (isExactInt(sf) && isExactInt(st) && sf >= 0.0 && st < static_cast<double>(subLen) && sf < st && sw > 0.0) {
                    addedEdges.push_back(FlowEdgeData{
                        static_cast<int>(start + static_cast<size_t>(sf)),
                        sev,
                        static_cast<int>(start + static_cast<size_t>(st)),
                        sw,
                    });
                }
            }
        }

        std::vector<FlowEdgeData> remappedEdges;
        for (const auto& e : edges) {
            const auto& fs = spans[static_cast<size_t>(e.from)];
            const auto& ts = spans[static_cast<size_t>(e.to)];
            if (!fs.valid || !ts.valid) continue;
            int srcIdx = -1;
            if (!isMacroCall(nodes[static_cast<size_t>(e.from)])) {
                srcIdx = static_cast<int>(fs.start);
            } else if (fs.len == 1) {
                const auto& exSrc = newNodes[fs.start];
                if (exSrc.isObject()) {
                    const auto* r = exSrc.find("role");
                    bool ok = isMacroCall(exSrc) ||
                              (r && r->isString() && (r->asString() == "propagate" || r->asString() == "gate"));
                    if (ok) srcIdx = static_cast<int>(fs.start);
                }
            }
            if (srcIdx < 0) continue;
            if (!isMacroCall(nodes[static_cast<size_t>(e.to)])) {
                remappedEdges.push_back(FlowEdgeData{srcIdx, e.event, static_cast<int>(ts.start), e.weight});
            } else {
                for (size_t k = 0; k < ts.entry.size(); ++k) {
                    if (ts.entry[k] > 0.0) {
                        remappedEdges.push_back(FlowEdgeData{
                            srcIdx, e.event, static_cast<int>(ts.start + k), e.weight * ts.entry[k]
                        });
                    }
                }
            }
        }
        nodes = std::move(newNodes);
        entry = std::move(newEntry);
        edges = std::move(remappedEdges);
        edges.insert(edges.end(), addedEdges.begin(), addedEdges.end());
    }

    return ExpandedSpellRaw{std::move(nodes), std::move(entry), std::move(edges)};
}

std::optional<std::string> firstDifference(const JsonValue& a, const JsonValue& b, const std::string& path = "$") {
    if (a.isNumber() && b.isNumber()) {
        if (r12(a.asNumber()) == r12(b.asNumber())) return std::nullopt;
        return path + " (" + canonicalJson(a) + " would become " + canonicalJson(b) + ")";
    }
    if (a.isBool() && b.isBool()) {
        if (a.asBool() == b.asBool()) return std::nullopt;
        return path + " (" + canonicalJson(a) + " would become " + canonicalJson(b) + ")";
    }
    if (a.isNull() && b.isNull()) return std::nullopt;
    if (a.isString() && b.isString()) {
        if (a.asString() == b.asString()) return std::nullopt;
        return path + " (" + canonicalJson(a) + " would become " + canonicalJson(b) + ")";
    }
    if (a.isArray() && b.isArray()) {
        const auto& aa = a.asArray();
        const auto& ba = b.asArray();
        if (aa.size() != ba.size()) return path + " (" + canonicalJson(a) + " would become " + canonicalJson(b) + ")";
        for (size_t i = 0; i < aa.size(); ++i) {
            if (auto d = firstDifference(aa[i], ba[i], path + "[" + std::to_string(i) + "]")) return d;
        }
        return std::nullopt;
    }
    if (a.isObject() && b.isObject()) {
        std::vector<std::string> keys;
        std::unordered_set<std::string> seen;
        for (const auto& [k, _] : a.asObject()) if (seen.insert(k).second) keys.push_back(k);
        for (const auto& [k, _] : b.asObject()) if (seen.insert(k).second) keys.push_back(k);
        std::sort(keys.begin(), keys.end(), utf16Less);
        for (const auto& k : keys) {
            const auto* va = a.find(k);
            const auto* vb = b.find(k);
            if (!va && !vb) continue;
            if (!va || !vb) {
                return path + "." + k + " (" + (va ? canonicalJson(*va) : "missing") +
                       " would become " + (vb ? canonicalJson(*vb) : "missing") + ")";
            }
            if (auto d = firstDifference(*va, *vb, path + "." + k)) return d;
        }
        return std::nullopt;
    }
    return path + " (" + canonicalJson(a) + " would become " + canonicalJson(b) + ")";
}

JsonValue channelsToJson(const std::vector<ChannelData>& cs) {
    JsonValue::Array a;
    a.reserve(cs.size());
    for (const auto& c : cs) {
        JsonValue o = JsonValue::makeObject();
        o.set("concept", JsonValue(c.conceptRef));
        o.set("weight", JsonValue(c.weight));
        o.set("value", JsonValue(c.value));
        a.push_back(std::move(o));
    }
    return JsonValue(std::move(a));
}

JsonValue scopeToJson(const ScopeUseData& sc) {
    JsonValue o = JsonValue::makeObject();
    o.set("concept", JsonValue(sc.conceptRef));
    JsonValue args = JsonValue::makeObject();
    for (const auto& [k, v] : sc.args) args.set(k, JsonValue(v));
    o.set("args", std::move(args));
    return o;
}

} // namespace

std::vector<double> capWeights(const std::vector<double>& ws) {
    double s = 0.0;
    for (double w : ws) s += w;
    if (s > 1.0 + kWeightEps) {
        std::vector<double> out(ws.size());
        for (size_t i = 0; i < ws.size(); ++i) out[i] = ws[i] / s;
        return out;
    }
    return ws;
}

std::vector<ChannelData> softCap(const std::vector<ChannelData>& channels, size_t k) {
    std::vector<ChannelData> kept;
    if (channels.size() > k) {
        std::vector<double> ws;
        ws.reserve(channels.size());
        for (const auto& c : channels) ws.push_back(c.weight);
        std::sort(ws.begin(), ws.end(), std::greater<double>());
        const double cut = ws[k];
        for (const auto& c : channels) {
            if (c.weight - cut > 0.0) {
                ChannelData nc = c;
                nc.weight = c.weight - cut;
                kept.push_back(std::move(nc));
            }
        }
    } else {
        kept = channels;
    }
    std::vector<double> ws;
    ws.reserve(kept.size());
    for (const auto& c : kept) ws.push_back(c.weight);
    ws = capWeights(ws);
    for (size_t i = 0; i < kept.size(); ++i) kept[i].weight = ws[i];
    return kept;
}

std::vector<FlowEdgeData> mergeFlowEdges(const std::vector<FlowEdgeData>& edges) {
    std::map<int, std::map<std::pair<int, int>, double>> byFrom;
    for (const auto& e : edges) {
        if (e.weight <= 0.0 || e.from < 0 || e.to <= e.from) continue;
        byFrom[e.from][{static_cast<int>(e.event), e.to}] += e.weight;
    }
    std::vector<FlowEdgeData> out;
    for (const auto& [from, mp] : byFrom) {
        std::vector<double> ws;
        ws.reserve(mp.size());
        for (const auto& [_, w] : mp) ws.push_back(w);
        ws = capWeights(ws);
        size_t i = 0;
        for (const auto& [key, _] : mp) {
            out.push_back(FlowEdgeData{from, static_cast<OgmrFlowEvent>(key.first), key.second, ws[i++]});
        }
    }
    return out;
}

std::vector<LinkData> mergeLinks(const std::vector<LinkData>& links) {
    std::map<std::pair<int, int>, std::map<int, double>> byPort;
    for (const auto& l : links) {
        if (l.weight <= 0.0) continue;
        byPort[{l.fromInstance, l.fromPort}][l.to] += l.weight;
    }
    std::vector<LinkData> out;
    for (const auto& [fp, mp] : byPort) {
        std::vector<double> ws;
        ws.reserve(mp.size());
        for (const auto& [_, w] : mp) ws.push_back(w);
        ws = capWeights(ws);
        size_t i = 0;
        for (const auto& [to, _] : mp) {
            out.push_back(LinkData{fp.first, fp.second, to, ws[i++]});
        }
    }
    return out;
}

SpellData projectSpellJson(const JsonValue& input, const LexiconRegistryCore* reg, const std::string& lexicon) {
    ProjCtx ctx = ctxFor(reg, lexicon);
    std::vector<JsonValue> rawNodes, rawEntry, rawEdges;
    if (input.isObject()) {
        if (const auto* n = input.find("nodes"); n && n->isArray()) rawNodes = n->asArray();
        if (const auto* e = input.find("entry"); e && e->isArray()) rawEntry = e->asArray();
        if (const auto* ed = input.find("edges"); ed && ed->isArray()) rawEdges = ed->asArray();
    }
    auto expanded = expandSpellMacros(ctx, rawNodes, rawEntry, rawEdges);

    std::vector<FlowNodeData> keptNodes;
    std::vector<double> keptEntry;
    std::unordered_map<int, int> idxMap;
    uint32_t driverCount = 0;
    uint32_t leafCount = 0;

    for (size_t i = 0; i < expanded.nodes.size() && keptNodes.size() < kSpellNodes; ++i) {
        auto n = projectSingleNode(ctx, expanded.nodes[i]);
        if (!n) continue;
        if (isDriverRole(n->role)) {
            if (driverCount >= kSpellDrivers) continue;
            driverCount++;
        } else {
            if (leafCount >= kSpellLeaves) continue;
            leafCount++;
        }
        idxMap[static_cast<int>(i)] = static_cast<int>(keptNodes.size());
        keptNodes.push_back(std::move(*n));
        keptEntry.push_back(i < expanded.entry.size() ? expanded.entry[i] : 0.0);
    }

    // Assign distinct port numbers >= 0 in node order.
    std::unordered_set<int> usedPorts;
    std::vector<size_t> freshPorts;
    for (size_t i = 0; i < keptNodes.size(); ++i) {
        if (keptNodes[i].role != OGMR_ROLE_PORT) continue;
        if (keptNodes[i].port >= 0 && !usedPorts.contains(keptNodes[i].port)) {
            usedPorts.insert(keptNodes[i].port);
        } else {
            freshPorts.push_back(i);
        }
    }
    int nextPort = 0;
    for (size_t idx : freshPorts) {
        while (usedPorts.contains(nextPort)) nextPort++;
        keptNodes[idx].port = nextPort;
        usedPorts.insert(nextPort);
    }

    // Remap edges: single-stage invariant (driver -> leaf, from < to)
    std::vector<FlowEdgeData> remapped;
    for (const auto& e : expanded.edges) {
        auto itf = idxMap.find(e.from);
        auto itt = idxMap.find(e.to);
        if (itf == idxMap.end() || itt == idxMap.end() || itf->second >= itt->second) continue;
        const auto& src = keptNodes[static_cast<size_t>(itf->second)];
        const auto& dst = keptNodes[static_cast<size_t>(itt->second)];
        if (!isLeafRole(dst.role)) continue;
        if (src.role == OGMR_ROLE_PROPAGATE) {
            remapped.push_back(FlowEdgeData{itf->second, e.event, itt->second, e.weight});
        } else if (src.role == OGMR_ROLE_GATE) {
            remapped.push_back(FlowEdgeData{itf->second, OGMR_FLOW_EVENT_START, itt->second, e.weight});
        }
    }

    return SpellData{std::move(keptNodes), capWeights(keptEntry), mergeFlowEdges(remapped)};
}

std::vector<int> portsOf(const SpellData& s) {
    std::vector<int> out;
    for (const auto& n : s.nodes) {
        if (n.role == OGMR_ROLE_PORT) out.push_back(n.port);
    }
    return out;
}

std::string defLexicon(const MagicData& m, size_t defIdx) {
    if (defIdx < m.defs.size() && !m.defs[defIdx].lexicon.empty()) return m.defs[defIdx].lexicon;
    return m.lexicon;
}

std::vector<std::string> usedLexicons(const MagicData& m, const LexiconRegistryCore& reg) {
    std::set<std::string> ids;
    ids.insert(m.lexicon);
    for (size_t i = 0; i < m.defs.size(); ++i) ids.insert(defLexicon(m, i));
    std::set<std::string> out;
    for (const auto& id : ids) {
        auto line = reg.lineage(id);
        if (line.empty()) out.insert(id);
        else out.insert(line.begin(), line.end());
    }
    std::vector<std::string> res(out.begin(), out.end());
    std::sort(res.begin(), res.end(), utf16Less);
    return res;
}

MagicData projectMagicJson(const JsonValue& input, const LexiconRegistryCore* reg) {
    MagicData out;
    out.format = std::string(kFormat);
    if (!input.isObject()) return out;

    if (const auto* l = input.find("lexicon"); l && l->isString()) out.lexicon = l->asString();

    if (const auto* ds = input.find("defs"); ds && ds->isArray()) {
        for (const auto& d : ds->asArray()) {
            std::string lex = out.lexicon;
            if (d.isObject()) {
                if (const auto* dl = d.find("lexicon"); dl && dl->isString()) lex = dl->asString();
            }
            SpellData sp = projectSpellJson(d, reg, lex);
            out.defs.push_back(SpellDefData{lex != out.lexicon ? lex : std::string{}, std::move(sp)});
        }
    }

    const size_t defCount = out.defs.size();
    std::vector<RangeTable> defRanges(defCount);
    std::vector<std::unordered_set<int>> defPorts(defCount);
    for (size_t i = 0; i < defCount; ++i) {
        std::string l = defLexicon(out, i);
        defRanges[i] = (reg && reg->has(l)) ? reg->rangesOf(l) : defaultRangeTable();
        for (int p : portsOf(out.defs[i].spell)) defPorts[i].insert(p);
    }

    std::unordered_map<int, int> instMap;
    std::vector<double> entryRaw;
    const auto* rawEntry = input.find("entry");
    if (const auto* rawInst = input.find("instances"); rawInst && rawInst->isArray()) {
        const auto& arr = rawInst->asArray();
        for (size_t i = 0; i < arr.size(); ++i) {
            const auto& item = arr[i];
            if (!item.isObject()) continue;
            double spIdxD = finiteOrJson(item.find("spell"), -1.0);
            if (!isExactInt(spIdxD) || spIdxD < 0.0 || spIdxD >= static_cast<double>(defCount)) continue;
            int spIdx = static_cast<int>(spIdxD);
            instMap[static_cast<int>(i)] = static_cast<int>(out.instances.size());
            const auto* jv = item.find("join");
            OgmrJoinMode jm = (jv && jv->isString() && jv->asString() == "all") ? OGMR_JOIN_ALL : OGMR_JOIN_EACH;
            double win = clampRangeJson(defRanges[static_cast<size_t>(spIdx)][static_cast<size_t>(RangeKey::Window)], item.find("window"));
            out.instances.push_back(MagicInstanceData{spIdx, jm, win});
            double ew = (rawEntry && rawEntry->isArray() && i < rawEntry->asArray().size())
                ? std::max(0.0, finiteOrJson(&rawEntry->asArray()[i], 0.0))
                : 0.0;
            entryRaw.push_back(ew);
        }
    }

    const int instCount = static_cast<int>(out.instances.size());
    std::vector<LinkData> rawLinks;
    if (const auto* ls = input.find("links"); ls && ls->isArray()) {
        for (const auto& l : ls->asArray()) {
            if (!l.isObject()) continue;
            const auto* fr = l.find("from");
            if (!fr || !fr->isObject()) continue;
            double fiD = finiteOrJson(fr->find("instance"), -1.0);
            double tiD = finiteOrJson(l.find("to"), -1.0);
            double pkD = finiteOrJson(fr->find("port"), -1.0);
            auto inIntRange = [](double v) noexcept {
                return isExactInt(v) && v >= 0.0 && v <= static_cast<double>(INT_MAX);
            };
            if (!inIntRange(fiD) || !inIntRange(tiD) || !inIntRange(pkD)) continue;
            auto itf = instMap.find(static_cast<int>(fiD));
            auto itt = instMap.find(static_cast<int>(tiD));
            if (itf == instMap.end() || itt == instMap.end()) continue;
            int fi = itf->second;
            int ti = itt->second;
            int pk = static_cast<int>(pkD);
            if (ti <= fi || ti >= instCount) continue;
            if (!defPorts[static_cast<size_t>(out.instances[static_cast<size_t>(fi)].spell)].contains(pk)) continue;
            rawLinks.push_back(LinkData{fi, pk, ti, std::max(0.0, finiteOrJson(l.find("weight"), 0.0))});
        }
    }

    if (const auto* ps = input.find("pins"); ps && ps->isObject()) {
        for (const auto& [k, v] : ps->asObject()) {
            if (v.isString()) out.pins[k] = v.asString();
        }
    }
    out.entry = capWeights(entryRaw);
    out.links = mergeLinks(rawLinks);
    return out;
}

JsonValue flowNodeToJson(const FlowNodeData& n) {
    JsonValue o = JsonValue::makeObject();
    o.set("role", JsonValue(std::string(roleName(n.role))));
    o.set("onset", JsonValue(n.onset));
    switch (n.role) {
        case OGMR_ROLE_EMIT:
            o.set("duration", JsonValue(n.duration));
            if (n.scope) o.set("scope", scopeToJson(*n.scope));
            o.set("channels", channelsToJson(n.channels));
            o.set("aspects", channelsToJson(n.aspects));
            break;
        case OGMR_ROLE_MODULATE:
            o.set("duration", JsonValue(n.duration));
            if (n.scope) o.set("scope", scopeToJson(*n.scope));
            o.set("channels", channelsToJson(n.channels));
            break;
        case OGMR_ROLE_PROPAGATE:
            o.set("duration", JsonValue(n.duration));
            o.set("count", JsonValue(n.count));
            o.set("perContact", JsonValue(n.perContact));
            if (n.scope) o.set("scope", scopeToJson(*n.scope));
            o.set("modifiers", channelsToJson(n.modifiers));
            break;
        case OGMR_ROLE_GATE:
            o.set("duration", JsonValue(n.duration));
            o.set("trigger", JsonValue(n.trigger == OGMR_GATE_TRIGGER_SENSE ? "sense" : "periodic"));
            if (n.sensorRef.empty()) o.set("sensor", JsonValue(nullptr));
            else o.set("sensor", JsonValue(n.sensorRef));
            o.set("polarity", JsonValue(n.polarity));
            o.set("threshold", JsonValue(n.threshold));
            o.set("cooldown", JsonValue(n.cooldown));
            o.set("perFire", JsonValue(n.perFire));
            if (n.scope) o.set("scope", scopeToJson(*n.scope));
            o.set("aspects", channelsToJson(n.aspects));
            break;
        case OGMR_ROLE_PORT:
            o.set("port", JsonValue(n.port));
            break;
        default:
            break;
    }
    return o;
}

JsonValue spellToJson(const SpellData& s) {
    JsonValue o = JsonValue::makeObject();
    JsonValue::Array ns;
    ns.reserve(s.nodes.size());
    for (const auto& n : s.nodes) ns.push_back(flowNodeToJson(n));
    o.set("nodes", JsonValue(std::move(ns)));

    JsonValue::Array ent;
    ent.reserve(s.entry.size());
    for (double w : s.entry) ent.emplace_back(w);
    o.set("entry", JsonValue(std::move(ent)));

    JsonValue::Array eds;
    eds.reserve(s.edges.size());
    for (const auto& e : s.edges) {
        JsonValue eo = JsonValue::makeObject();
        eo.set("from", JsonValue(e.from));
        eo.set("event", JsonValue(std::string(eventName(e.event))));
        eo.set("to", JsonValue(e.to));
        eo.set("weight", JsonValue(e.weight));
        eds.push_back(std::move(eo));
    }
    o.set("edges", JsonValue(std::move(eds)));
    return o;
}

JsonValue spellDefToJson(const SpellDefData& d, const std::string& magicLexicon) {
    JsonValue o = spellToJson(d.spell);
    if (!d.lexicon.empty() && d.lexicon != magicLexicon) {
        o.set("lexicon", JsonValue(d.lexicon));
    }
    return o;
}

JsonValue magicToJson(const MagicData& m) {
    JsonValue o = JsonValue::makeObject();
    o.set("format", JsonValue(m.format));
    o.set("lexicon", JsonValue(m.lexicon));
    if (!m.pins.empty()) {
        JsonValue jp = JsonValue::makeObject();
        for (const auto& [k, v] : m.pins) jp.set(k, JsonValue(v));
        o.set("pins", std::move(jp));
    }
    JsonValue::Array ds;
    ds.reserve(m.defs.size());
    for (const auto& d : m.defs) ds.push_back(spellDefToJson(d, m.lexicon));
    o.set("defs", JsonValue(std::move(ds)));

    JsonValue::Array insts;
    insts.reserve(m.instances.size());
    for (const auto& inst : m.instances) {
        JsonValue io = JsonValue::makeObject();
        io.set("spell", JsonValue(inst.spell));
        io.set("join", JsonValue(inst.join == OGMR_JOIN_ALL ? "all" : "each"));
        io.set("window", JsonValue(inst.window));
        insts.push_back(std::move(io));
    }
    o.set("instances", JsonValue(std::move(insts)));

    JsonValue::Array ent;
    ent.reserve(m.entry.size());
    for (double w : m.entry) ent.emplace_back(w);
    o.set("entry", JsonValue(std::move(ent)));

    JsonValue::Array ls;
    ls.reserve(m.links.size());
    for (const auto& l : m.links) {
        JsonValue lo = JsonValue::makeObject();
        JsonValue fr = JsonValue::makeObject();
        fr.set("instance", JsonValue(l.fromInstance));
        fr.set("port", JsonValue(l.fromPort));
        lo.set("from", std::move(fr));
        lo.set("to", JsonValue(l.to));
        lo.set("weight", JsonValue(l.weight));
        ls.push_back(std::move(lo));
    }
    o.set("links", JsonValue(std::move(ls)));
    return o;
}

JsonValue spellDescriptorToJson(const OgmrSpellDescriptor& desc, const LexiconRegistryCore& reg) {
    auto idToRef = [&](OgmrConceptId id) -> std::string {
        const auto* rc = reg.conceptById(id);
        return rc ? rc->ref : std::string{};
    };
    auto chansToJson = [&](OgmrIndexSpan sp) -> JsonValue {
        JsonValue::Array a;
        const size_t first = sp.first;
        const size_t cnt = sp.count;
        if (!desc.channels || cnt == 0 || first > desc.channelCount || cnt > desc.channelCount - first) {
            return JsonValue(std::move(a));
        }
        a.reserve(cnt);
        for (size_t i = 0; i < cnt; ++i) {
            const auto& ch = desc.channels[first + i];
            std::string ref = idToRef(ch.conceptId);
            if (ref.empty()) continue;
            JsonValue o = JsonValue::makeObject();
            o.asObject().reserve(3);
            o.asObject().emplace_back("concept", JsonValue(std::move(ref)));
            o.asObject().emplace_back("weight", JsonValue(ch.weight));
            o.asObject().emplace_back("value", JsonValue(ch.value));
            a.push_back(std::move(o));
        }
        return JsonValue(std::move(a));
    };
    auto scopeUseToJson = [&](OgmrConceptId conceptId, OgmrIndexSpan sp) -> std::optional<JsonValue> {
        if (conceptId == OGMR_CONCEPT_ID_INVALID) return std::nullopt;
        std::string ref = idToRef(conceptId);
        if (ref.empty()) return std::nullopt;
        auto params = reg.scopeParams(ref);
        JsonValue o = JsonValue::makeObject();
        o.asObject().reserve(2);
        o.asObject().emplace_back("concept", JsonValue(std::move(ref)));
        JsonValue args = JsonValue::makeObject();
        args.asObject().reserve(params.size());
        const size_t first = sp.first;
        const size_t cnt = (desc.scopeArgs && sp.count > 0 && first <= desc.scopeArgCount &&
                            sp.count <= desc.scopeArgCount - first)
            ? static_cast<size_t>(sp.count)
            : 0u;
        for (size_t i = 0; i < params.size(); ++i) {
            double v = (i < cnt) ? desc.scopeArgs[first + i] : params[i].second.def;
            args.set(std::move(params[i].first), JsonValue(v));
        }
        o.asObject().emplace_back("args", std::move(args));
        return o;
    };

    JsonValue j = JsonValue::makeObject();
    j.asObject().reserve(3);
    JsonValue::Array ns;
    if (desc.nodes) {
        ns.reserve(desc.nodeCount);
        for (size_t i = 0; i < desc.nodeCount; ++i) {
            const auto& n = desc.nodes[i];
            JsonValue o = JsonValue::makeObject();
            o.asObject().reserve(11);
            o.asObject().emplace_back("role", JsonValue(std::string(roleName(n.role))));
            o.asObject().emplace_back("onset", JsonValue(n.onset));
            switch (n.role) {
                case OGMR_ROLE_EMIT:
                    o.asObject().emplace_back("duration", JsonValue(n.duration));
                    if (auto sc = scopeUseToJson(n.scopeConceptId, n.scopeArgs)) {
                        o.asObject().emplace_back("scope", std::move(*sc));
                    }
                    o.asObject().emplace_back("channels", chansToJson(n.data.emit.channels));
                    o.asObject().emplace_back("aspects", chansToJson(n.data.emit.aspects));
                    break;
                case OGMR_ROLE_MODULATE:
                    o.asObject().emplace_back("duration", JsonValue(n.duration));
                    if (auto sc = scopeUseToJson(n.scopeConceptId, n.scopeArgs)) {
                        o.asObject().emplace_back("scope", std::move(*sc));
                    }
                    o.asObject().emplace_back("channels", chansToJson(n.data.modulate.channels));
                    break;
                case OGMR_ROLE_PROPAGATE:
                    o.asObject().emplace_back("duration", JsonValue(n.duration));
                    o.asObject().emplace_back("count", JsonValue(n.data.propagate.count));
                    o.asObject().emplace_back("perContact", JsonValue(n.data.propagate.perContact));
                    if (auto sc = scopeUseToJson(n.scopeConceptId, n.scopeArgs)) {
                        o.asObject().emplace_back("scope", std::move(*sc));
                    }
                    o.asObject().emplace_back("modifiers", chansToJson(n.data.propagate.modifiers));
                    break;
                case OGMR_ROLE_GATE: {
                    const auto& g = n.data.gate;
                    o.asObject().emplace_back("duration", JsonValue(n.duration));
                    o.asObject().emplace_back("trigger", JsonValue(g.trigger == OGMR_GATE_TRIGGER_SENSE ? "sense" : "periodic"));
                    std::string sref = idToRef(g.sensor);
                    if (sref.empty()) o.asObject().emplace_back("sensor", JsonValue(nullptr));
                    else o.asObject().emplace_back("sensor", JsonValue(std::move(sref)));
                    o.asObject().emplace_back("polarity", JsonValue(g.polarity < 0 ? -1 : 1));
                    o.asObject().emplace_back("threshold", JsonValue(g.threshold));
                    o.asObject().emplace_back("cooldown", JsonValue(g.cooldown));
                    o.asObject().emplace_back("perFire", JsonValue(g.perFire));
                    if (auto sc = scopeUseToJson(n.scopeConceptId, n.scopeArgs)) {
                        o.asObject().emplace_back("scope", std::move(*sc));
                    }
                    o.asObject().emplace_back("aspects", chansToJson(g.aspects));
                    break;
                }
                case OGMR_ROLE_PORT:
                    o.asObject().emplace_back("port", JsonValue(static_cast<double>(n.data.port.port)));
                    break;
                default:
                    break;
            }
            ns.push_back(std::move(o));
        }
    }
    j.asObject().emplace_back("nodes", JsonValue(std::move(ns)));

    JsonValue::Array ent;
    if (desc.entry) {
        ent.reserve(desc.entryCount);
        for (size_t i = 0; i < desc.entryCount; ++i) ent.emplace_back(desc.entry[i]);
    }
    j.asObject().emplace_back("entry", JsonValue(std::move(ent)));

    JsonValue::Array eds;
    if (desc.edges) {
        eds.reserve(desc.edgeCount);
        for (size_t i = 0; i < desc.edgeCount; ++i) {
            JsonValue e = JsonValue::makeObject();
            e.asObject().reserve(4);
            e.asObject().emplace_back("from", JsonValue(static_cast<double>(desc.edges[i].from)));
            e.asObject().emplace_back("event", JsonValue(std::string(eventName(desc.edges[i].event))));
            e.asObject().emplace_back("to", JsonValue(static_cast<double>(desc.edges[i].to)));
            e.asObject().emplace_back("weight", JsonValue(desc.edges[i].weight));
            eds.push_back(std::move(e));
        }
    }
    j.asObject().emplace_back("edges", JsonValue(std::move(eds)));
    return j;
}

std::vector<std::string> checkMacroDefaults(const LexiconRegistryCore& reg, const std::string& lexId) {
    std::vector<std::string> errs;
    const auto* lex = reg.get(lexId);
    if (!lex) return errs;
    ProjCtx ctx = ctxFor(&reg, lexId);
    for (const auto& m : lex->macros) {
        const std::string at = "macro '" + m.name + "'";
        JsonValue call = JsonValue::makeObject();
        call.set("role", JsonValue("macro"));
        call.set("macro", JsonValue(lexId + ":" + m.name));
        auto ex = expandSpellMacros(ctx, {call}, {JsonValue(1.0)}, {}, &errs, at);
        bool stillMacro = false;
        for (const auto& n : ex.nodes) if (isMacroCall(n)) { stillMacro = true; break; }
        if (stillMacro) errs.push_back(at + ": exceeds maximum macro nesting depth " + std::to_string(kMaxMacroNesting));
        if (ex.nodes.size() > kSpellNodes) {
            errs.push_back(at + ": expands to " + std::to_string(ex.nodes.size()) + " nodes (max " + std::to_string(kSpellNodes) + ")");
        }
        uint32_t drivers = 0, leaves = 0;
        for (const auto& n : ex.nodes) {
            if (!n.isObject()) continue;
            if (const auto* r = n.find("role"); r && r->isString()) {
                if (auto pr = parseRole(r->asString())) {
                    if (isDriverRole(*pr)) drivers++;
                    else if (isLeafRole(*pr)) leaves++;
                }
            }
        }
        if (drivers > kSpellDrivers) errs.push_back(at + ": expands to " + std::to_string(drivers) + " drivers (max " + std::to_string(kSpellDrivers) + ")");
        if (leaves > kSpellLeaves) errs.push_back(at + ": expands to " + std::to_string(leaves) + " leaves (max " + std::to_string(kSpellLeaves) + ")");
        for (size_t ei = 0; ei < ex.edges.size(); ++ei) {
            const auto& e = ex.edges[ei];
            const auto& src = ex.nodes[static_cast<size_t>(e.from)];
            const auto& dst = ex.nodes[static_cast<size_t>(e.to)];
            if (src.isObject() && dst.isObject()) {
                auto sr = src.find("role");
                auto dr = dst.find("role");
                auto spr = (sr && sr->isString()) ? parseRole(sr->asString()) : std::nullopt;
                auto dpr = (dr && dr->isString()) ? parseRole(dr->asString()) : std::nullopt;
                if (!spr || !dpr || !isDriverRole(*spr) || !isLeafRole(*dpr)) {
                    errs.push_back(at + ".edges[" + std::to_string(ei) + "]: single-stage Spell edges must go from a driver to a leaf");
                }
            }
        }
        JsonValue rawSpell = JsonValue::makeObject();
        rawSpell.set("nodes", JsonValue(ex.nodes));
        JsonValue::Array rawEnt;
        for (double w : ex.entry) rawEnt.emplace_back(w);
        rawSpell.set("entry", JsonValue(std::move(rawEnt)));
        JsonValue::Array rawEdg;
        for (const auto& e : ex.edges) {
            JsonValue eo = JsonValue::makeObject();
            eo.set("from", JsonValue(e.from));
            eo.set("event", JsonValue(std::string(eventName(e.event))));
            eo.set("to", JsonValue(e.to));
            eo.set("weight", JsonValue(e.weight));
            rawEdg.push_back(std::move(eo));
        }
        rawSpell.set("edges", JsonValue(std::move(rawEdg)));
        JsonValue proj = spellToJson(projectSpellJson(rawSpell, &reg, lexId));
        if (auto diff = firstDifference(rawSpell, proj)) {
            errs.push_back(at + ": with default arguments the body is not in projected form at " + *diff);
        }
    }
    return errs;
}

static JsonValue validateOneSpellDef(
    const JsonValue& d,
    const LexiconRegistryCore& reg,
    const std::string& lex,
    const std::string& magicLex,
    const std::string& prefix,
    std::vector<std::string>& errs
) {
    ProjCtx ctx = ctxFor(&reg, lex);
    std::vector<JsonValue> rawNodes, rawEntry, rawEdges;
    if (const auto* n = d.find("nodes"); n && n->isArray()) rawNodes = n->asArray();
    if (const auto* e = d.find("entry"); e && e->isArray()) rawEntry = e->asArray();
    if (const auto* ed = d.find("edges"); ed && ed->isArray()) rawEdges = ed->asArray();

    bool hadMacros = false;
    for (const auto& n : rawNodes) if (isMacroCall(n)) { hadMacros = true; break; }
    if (hadMacros) {
        const auto* eVal = d.find("entry");
        if (!eVal || !eVal->isArray() || rawEntry.size() != rawNodes.size()) {
            errs.push_back(prefix + ".entry: must have one weight per node");
        }
        const auto* edVal = d.find("edges");
        if (!edVal || !edVal->isArray()) {
            errs.push_back(prefix + ".edges: must be an array");
        } else {
            for (size_t ei = 0; ei < rawEdges.size(); ++ei) {
                const auto& e = rawEdges[ei];
                const std::string w = prefix + ".edges[" + std::to_string(ei) + "]";
                if (!e.isObject()) { errs.push_back(w + ": must be {from, event, to, weight}"); continue; }
                double ef = finiteOrJson(e.find("from"), -1.0);
                double et = finiteOrJson(e.find("to"), -1.0);
                if (!isExactInt(ef) || !isExactInt(et) || ef < 0.0 || et >= static_cast<double>(rawNodes.size()) || ef >= et) {
                    errs.push_back(w + ": edges must satisfy 0 <= from < to < " + std::to_string(rawNodes.size()));
                }
                const auto* ev = e.find("event");
                if (!ev || !ev->isString() || !parseFlowEvent(ev->asString())) {
                    errs.push_back(w + ".event: must be one of start, end, contact, expire");
                }
                if (!(finiteOrJson(e.find("weight"), -1.0) > 0.0)) {
                    errs.push_back(w + ".weight: must be > 0");
                }
            }
        }
    }

    auto ex = expandSpellMacros(ctx, rawNodes, rawEntry, rawEdges, &errs, prefix);
    for (const auto& n : ex.nodes) {
        if (isMacroCall(n)) { errs.push_back(prefix + ": exceeds maximum macro nesting depth " + std::to_string(kMaxMacroNesting)); break; }
    }
    if (ex.nodes.size() > kSpellNodes) {
        errs.push_back(prefix + ": " + std::to_string(ex.nodes.size()) + " nodes exceed limit " + std::to_string(kSpellNodes));
    }
    uint32_t drivers = 0, leaves = 0;
    for (const auto& n : ex.nodes) {
        if (!n.isObject()) continue;
        if (const auto* r = n.find("role"); r && r->isString()) {
            if (auto pr = parseRole(r->asString())) {
                if (isDriverRole(*pr)) drivers++;
                else if (isLeafRole(*pr)) leaves++;
            }
        }
    }
    if (drivers > kSpellDrivers) {
        errs.push_back(prefix + ": " + std::to_string(drivers) + " control driver nodes exceed limit " + std::to_string(kSpellDrivers));
    }
    if (leaves > kSpellLeaves) {
        errs.push_back(prefix + ": " + std::to_string(leaves) + " leaf nodes exceed limit " + std::to_string(kSpellLeaves));
    }
    for (size_t ei = 0; ei < ex.edges.size(); ++ei) {
        const auto& e = ex.edges[ei];
        const auto& src = ex.nodes[static_cast<size_t>(e.from)];
        const auto& dst = ex.nodes[static_cast<size_t>(e.to)];
        if (src.isObject() && dst.isObject()) {
            auto sr = src.find("role");
            auto dr = dst.find("role");
            auto spr = (sr && sr->isString()) ? parseRole(sr->asString()) : std::nullopt;
            auto dpr = (dr && dr->isString()) ? parseRole(dr->asString()) : std::nullopt;
            if (!spr || !dpr || !isDriverRole(*spr) || !isLeafRole(*dpr)) {
                errs.push_back(prefix + ".edges[" + std::to_string(ei) + "]: single-stage Spell edges must go from a driver to a leaf");
            }
        }
    }

    for (size_t ni = 0; ni < ex.nodes.size(); ++ni) {
        const auto& n = ex.nodes[ni];
        const std::string where = prefix + ".nodes[" + std::to_string(ni) + "]";
        if (!n.isObject()) { errs.push_back(where + ": must be an object"); continue; }
        if (const auto* sc = n.find("scope"); sc && sc->isObject()) {
            if (const auto* scc = sc->find("concept"); scc && scc->isString() && !ctx.visible.contains(scc->asString())) {
                errs.push_back(where + ": scope '" + scc->asString() + "' is not visible from '" + lex + "'");
            }
        }
        auto checkList = [&](const char* key) {
            if (const auto* lst = n.find(key); lst && lst->isArray()) {
                for (const auto& c : lst->asArray()) {
                    if (c.isObject()) {
                        if (const auto* cc = c.find("concept"); cc && cc->isString() && !ctx.visible.contains(cc->asString())) {
                            errs.push_back(where + ": concept '" + cc->asString() + "' is not visible from '" + lex + "'");
                        }
                    }
                }
            }
        };
        checkList("channels");
        checkList("aspects");
        checkList("modifiers");
        if (const auto* r = n.find("role"); r && r->isString() && r->asString() == "gate") {
            if (const auto* sen = n.find("sensor"); sen && !sen->isNull()) {
                if (!sen->isString() || !ctx.visible.contains(sen->asString())) {
                    errs.push_back(where + ": sensor is not visible from '" + lex + "'");
                }
            }
        }
    }

    if (!hadMacros) return d;
    auto sortedEdges = ex.edges;
    std::sort(sortedEdges.begin(), sortedEdges.end(), [](const FlowEdgeData& a, const FlowEdgeData& b) {
        if (a.from != b.from) return a.from < b.from;
        if (a.event != b.event) return static_cast<int>(a.event) < static_cast<int>(b.event);
        return a.to < b.to;
    });
    JsonValue out = JsonValue::makeObject();
    if (!magicLex.empty() && lex != magicLex) out.set("lexicon", JsonValue(lex));
    out.set("nodes", JsonValue(std::move(ex.nodes)));
    JsonValue::Array ent;
    for (double w : ex.entry) ent.emplace_back(w);
    out.set("entry", JsonValue(std::move(ent)));
    JsonValue::Array edgs;
    for (const auto& e : sortedEdges) {
        JsonValue eo = JsonValue::makeObject();
        eo.set("from", JsonValue(e.from));
        eo.set("event", JsonValue(std::string(eventName(e.event))));
        eo.set("to", JsonValue(e.to));
        eo.set("weight", JsonValue(e.weight));
        edgs.push_back(std::move(eo));
    }
    out.set("edges", JsonValue(std::move(edgs)));
    return out;
}

std::vector<std::string> validateSpellJson(const JsonValue& s, const LexiconRegistryCore& reg, const std::string& lexicon) {
    std::vector<std::string> errs;
    if (!s.isObject()) return {"spell must be an object"};
    if (!reg.has(lexicon)) errs.push_back("lexicon '" + lexicon + "' is not registered");
    if (!s.find("nodes") || !s.find("nodes")->isArray()) errs.push_back("nodes must be an array");
    if (!s.find("entry") || !s.find("entry")->isArray()) errs.push_back("entry must be an array");
    if (!s.find("edges") || !s.find("edges")->isArray()) errs.push_back("edges must be an array");
    if (!errs.empty()) return errs;

    JsonValue expanded = validateOneSpellDef(s, reg, lexicon, {}, "spell", errs);
    if (errs.empty()) {
        JsonValue proj = spellToJson(projectSpellJson(expanded, &reg, lexicon));
        if (auto diff = firstDifference(expanded, proj)) {
            errs.push_back("spell is not in projected form at " + *diff);
        }
    }
    return errs;
}

std::vector<std::string> validateMagicJson(const JsonValue& m, const LexiconRegistryCore& reg) {
    std::vector<std::string> errs;
    if (!m.isObject()) return {"magic must be an object"};
    const auto* fmt = m.find("format");
    if (!fmt || !fmt->isString() || fmt->asString() != kFormat) {
        errs.push_back("format must be '" + std::string(kFormat) + "'");
    }
    const auto* lexVal = m.find("lexicon");
    std::string magicLex;
    if (!lexVal || !lexVal->isString() || !reg.has(lexVal->asString())) {
        errs.push_back("lexicon is not registered");
    } else {
        magicLex = lexVal->asString();
    }

    const auto* pinsVal = m.find("pins");
    if (pinsVal && !pinsVal->isObject()) errs.push_back("pins must be an object");
    std::unordered_map<std::string, std::string> pinned;
    if (pinsVal && pinsVal->isObject()) {
        for (const auto& [id, hv] : pinsVal->asObject()) {
            const auto* regH = reg.hashHex(id);
            if (!hv.isString() || !regH || *regH != hv.asString()) {
                errs.push_back("pin mismatch for lexicon '" + id + "'");
            }
            if (hv.isString()) pinned[id] = hv.asString();
            else pinned[id] = {};
        }
    }

    const auto* defsVal = m.find("defs");
    const auto* instVal = m.find("instances");
    const auto* linksVal = m.find("links");
    if (!defsVal || !defsVal->isArray()) errs.push_back("defs must be an array");
    if (!instVal || !instVal->isArray()) errs.push_back("instances must be an array");
    if (!linksVal || !linksVal->isArray()) errs.push_back("links must be an array");

    if (defsVal && defsVal->isArray()) {
        MagicData tmp;
        tmp.lexicon = magicLex;
        for (const auto& d : defsVal->asArray()) {
            SpellDefData sd;
            if (d.isObject()) {
                if (const auto* dl = d.find("lexicon"); dl && dl->isString()) sd.lexicon = dl->asString();
            }
            tmp.defs.push_back(std::move(sd));
        }
        auto used = usedLexicons(tmp, reg);
        for (const auto& id : used) {
            if (reg.has(id) && !pinned.contains(id)) errs.push_back("lexicon '" + id + "' is used but not pinned");
        }
        for (const auto& [id, _] : pinned) {
            if (std::find(used.begin(), used.end(), id) == used.end()) {
                errs.push_back("pin for lexicon '" + id + "', which the magic does not use");
            }
        }
    }

    const auto* entryVal = m.find("entry");
    const size_t instCount = (instVal && instVal->isArray()) ? instVal->asArray().size() : 0;
    const size_t entryCount = (entryVal && entryVal->isArray()) ? entryVal->asArray().size() : 0;
    if (entryCount != instCount) errs.push_back("entry must have one weight per instance");

    if (linksVal && linksVal->isArray()) {
        const auto& la = linksVal->asArray();
        for (size_t k = 0; k < la.size(); ++k) {
            const auto& l = la[k];
            const auto* fr = l.isObject() ? l.find("from") : nullptr;
            if (!l.isObject() || !fr || !fr->isObject()) {
                errs.push_back("links[" + std::to_string(k) + "]: must be {from: {instance, port}, to, weight}");
                continue;
            }
            double toD = finiteOrJson(l.find("to"), -1.0);
            double frD = finiteOrJson(fr->find("instance"), std::numeric_limits<double>::infinity());
            if (!(toD > frD)) errs.push_back("links[" + std::to_string(k) + "]: must point to a later instance");
        }
    }

    JsonValue::Array expandedDefs;
    if (defsVal && defsVal->isArray()) {
        const auto& da = defsVal->asArray();
        for (size_t i = 0; i < da.size(); ++i) {
            const auto& d = da[i];
            if (!d.isObject()) {
                errs.push_back("defs[" + std::to_string(i) + "]: must be an object");
                expandedDefs.push_back(d);
                continue;
            }
            std::string lex = magicLex;
            if (const auto* dl = d.find("lexicon")) {
                if (!dl->isString() || !reg.has(dl->asString())) {
                    errs.push_back("defs[" + std::to_string(i) + "]: lexicon is not registered");
                } else {
                    lex = dl->asString();
                }
            }
            expandedDefs.push_back(validateOneSpellDef(d, reg, lex, magicLex, "defs[" + std::to_string(i) + "]", errs));
        }
    }

    if (errs.empty()) {
        JsonValue x = m;
        x.set("defs", JsonValue(std::move(expandedDefs)));
        JsonValue proj = magicToJson(projectMagicJson(x, &reg));
        if (auto diff = firstDifference(x, proj)) {
            errs.push_back("magic is not in projected form at " + *diff);
        }
    }
    return errs;
}

void bindSpellConceptIds(SpellData& s, const LexiconRegistryCore& reg) {
    for (auto& n : s.nodes) {
        if (n.scope) n.scope->conceptId = reg.findConceptId(n.scope->conceptRef);
        for (auto& c : n.channels) c.conceptId = reg.findConceptId(c.conceptRef);
        for (auto& c : n.aspects) c.conceptId = reg.findConceptId(c.conceptRef);
        for (auto& c : n.modifiers) c.conceptId = reg.findConceptId(c.conceptRef);
        if (!n.sensorRef.empty()) n.sensorId = reg.findConceptId(n.sensorRef);
    }
}

void bindMagicConceptIds(MagicData& m, const LexiconRegistryCore& reg) {
    for (auto& d : m.defs) bindSpellConceptIds(d.spell, reg);
}

} // namespace ogmr::detail
