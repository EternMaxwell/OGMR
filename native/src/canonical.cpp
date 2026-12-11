#include "canonical.hpp"

#include <algorithm>
#include <functional>
#include <map>
#include <queue>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace ogmr::detail {

namespace {

using NumSeq = std::vector<double>;

std::vector<ChannelData> sortChannelsByConcept(std::vector<ChannelData> cs) {
    std::sort(cs.begin(), cs.end(), [](const ChannelData& a, const ChannelData& b) {
        if (a.conceptRef != b.conceptRef) return utf16Less(a.conceptRef, b.conceptRef);
        return a.value < b.value;
    });
    return cs;
}

JsonValue stripPorts(const JsonValue& v) {
    if (v.isArray()) {
        JsonValue::Array a;
        a.reserve(v.asArray().size());
        for (const auto& x : v.asArray()) a.push_back(stripPorts(x));
        return JsonValue(std::move(a));
    }
    if (v.isObject()) {
        JsonValue::Object o;
        o.reserve(v.asObject().size());
        for (const auto& [k, x] : v.asObject()) {
            if (k != "port") o.emplace_back(k, stripPorts(x));
        }
        return JsonValue(std::move(o));
    }
    return v;
}

std::string portlessJson(const JsonValue& v) {
    return canonicalJson(stripPorts(v));
}

int cmpSeq(const NumSeq& a, const NumSeq& b) {
    const size_t n = std::min(a.size(), b.size());
    for (size_t i = 0; i < n; ++i) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
    }
    if (a.size() < b.size()) return -1;
    if (a.size() > b.size()) return 1;
    return 0;
}

template <typename K, typename Cmp>
std::vector<int> denseRanks(const std::vector<K>& keys, Cmp cmp) {
    const size_t n = keys.size();
    std::vector<size_t> idx(n);
    for (size_t i = 0; i < n; ++i) idx[i] = i;
    std::stable_sort(idx.begin(), idx.end(), [&](size_t a, size_t b) { return cmp(keys[a], keys[b]) < 0; });
    std::vector<int> rank(n, 0);
    int r = -1;
    for (size_t k = 0; k < n; ++k) {
        if (k == 0 || cmp(keys[idx[k - 1]], keys[idx[k]]) != 0) r++;
        rank[idx[k]] = r;
    }
    return rank;
}

int classCount(const std::vector<int>& rank) {
    int m = -1;
    for (int r : rank) if (r > m) m = r;
    return m + 1;
}

NumSeq edgeSeq(std::vector<NumSeq> tuples) {
    std::sort(tuples.begin(), tuples.end(), [](const NumSeq& a, const NumSeq& b) { return cmpSeq(a, b) < 0; });
    NumSeq out;
    out.push_back(static_cast<double>(tuples.size()));
    for (const auto& t : tuples) {
        out.push_back(static_cast<double>(t.size()));
        for (double x : t) out.push_back(x);
    }
    return out;
}

std::vector<int> layeredRanks(
    const std::vector<int>& level,
    const std::function<NumSeq(int, const std::vector<int>&)>& sig
) {
    const size_t n = level.size();
    std::vector<int> rank(n, -1);
    std::map<int, std::vector<int>> byLevel;
    for (size_t i = 0; i < n; ++i) byLevel[level[i]].push_back(static_cast<int>(i));
    int base = 0;
    for (const auto& [_, ids] : byLevel) {
        std::vector<NumSeq> sigs;
        sigs.reserve(ids.size());
        for (int i : ids) sigs.push_back(sig(i, rank));
        auto r = denseRanks(sigs, cmpSeq);
        for (size_t k = 0; k < ids.size(); ++k) rank[static_cast<size_t>(ids[k])] = base + r[k];
        base += classCount(r);
    }
    return rank;
}

void roundSpellInPlace(SpellData& s) {
    auto roundChans = [](std::vector<ChannelData>& cs) {
        for (auto& c : cs) {
            c.weight = r12(c.weight);
            c.value = r12(c.value);
        }
    };
    for (auto& n : s.nodes) {
        n.onset = r12(n.onset);
        n.duration = r12(n.duration);
        n.count = r12(n.count);
        n.perContact = r12(n.perContact);
        n.threshold = r12(n.threshold);
        n.cooldown = r12(n.cooldown);
        n.perFire = r12(n.perFire);
        if (n.scope) {
            for (auto& [_, v] : n.scope->args) v = r12(v);
        }
        roundChans(n.channels);
        roundChans(n.aspects);
        roundChans(n.modifiers);
    }
    for (double& w : s.entry) w = r12(w);
    for (auto& e : s.edges) e.weight = r12(e.weight);
}

void roundMagicInPlace(MagicData& m) {
    for (auto& d : m.defs) roundSpellInPlace(d.spell);
    for (auto& inst : m.instances) inst.window = r12(inst.window);
    for (double& w : m.entry) w = r12(w);
    for (auto& l : m.links) l.weight = r12(l.weight);
}

std::optional<FlowNodeData> cleanNode(
    const FlowNodeData& n,
    bool hasOut,
    const std::function<bool(int)>& livePort
) {
    FlowNodeData out = n;
    switch (n.role) {
        case OGMR_ROLE_EMIT: {
            std::vector<ChannelData> chs, asps;
            for (const auto& c : n.channels) if (c.weight >= kPruneEps) chs.push_back(c);
            for (const auto& c : n.aspects) if (c.weight >= kPruneEps && std::abs(c.value) >= kPruneEps) asps.push_back(c);
            if (chs.empty()) return std::nullopt;
            out.channels = sortChannelsByConcept(std::move(chs));
            out.aspects = sortChannelsByConcept(std::move(asps));
            return out;
        }
        case OGMR_ROLE_MODULATE: {
            std::vector<ChannelData> chs;
            for (const auto& c : n.channels) if (c.weight >= kPruneEps && std::abs(c.value) >= kPruneEps) chs.push_back(c);
            if (chs.empty() || n.duration < kInstant) return std::nullopt;
            out.channels = sortChannelsByConcept(std::move(chs));
            return out;
        }
        case OGMR_ROLE_PROPAGATE: {
            if (!hasOut) return std::nullopt;
            std::vector<ChannelData> mods;
            for (const auto& c : n.modifiers) if (c.weight >= kPruneEps && std::abs(c.value) >= kPruneEps) mods.push_back(c);
            out.modifiers = sortChannelsByConcept(std::move(mods));
            return out;
        }
        case OGMR_ROLE_GATE: {
            if (!hasOut) return std::nullopt;
            if (n.trigger == OGMR_GATE_TRIGGER_SENSE && n.sensorRef.empty()) return std::nullopt;
            std::vector<ChannelData> asps;
            for (const auto& c : n.aspects) if (c.weight >= kPruneEps && std::abs(c.value) >= kPruneEps) asps.push_back(c);
            out.aspects = sortChannelsByConcept(std::move(asps));
            return out;
        }
        case OGMR_ROLE_PORT:
            return livePort(n.port) ? std::optional<FlowNodeData>(out) : std::nullopt;
        default:
            return std::nullopt;
    }
}

struct SpellCanonResult {
    SpellData spell;
    std::unordered_map<int, int> portMap;
    std::unordered_map<int, int> portPlace;
};

SpellCanonResult canonicalizeSpellCore(
    const SpellData& s,
    const std::function<bool(int)>& livePort,
    const std::function<NumSeq(int)>& externalPortSig = nullptr
) {
    const size_t n0 = s.nodes.size();
    std::vector<std::vector<FlowEdgeData>> out0(n0);
    for (const auto& e : s.edges) {
        if (e.weight >= kPruneEps && e.from >= 0 && e.from < e.to && static_cast<size_t>(e.to) < n0) {
            out0[static_cast<size_t>(e.from)].push_back(e);
        }
    }

    // Backward pass
    std::vector<std::optional<FlowNodeData>> pruned(n0);
    for (size_t ri = n0; ri > 0; --ri) {
        const size_t i = ri - 1;
        bool hasOut = false;
        for (const auto& e : out0[i]) {
            if (pruned[static_cast<size_t>(e.to)].has_value()) { hasOut = true; break; }
        }
        pruned[i] = cleanNode(s.nodes[i], hasOut, livePort);
    }

    // Forward pass
    std::vector<bool> kept(n0, false);
    std::vector<bool> fed(n0, false);
    std::vector<FlowEdgeData> liveEdges0;
    for (size_t i = 0; i < n0; ++i) {
        const double ew = i < s.entry.size() ? s.entry[i] : 0.0;
        kept[i] = pruned[i].has_value() && (ew >= kPruneEps || fed[i]);
        if (!kept[i]) continue;
        for (const auto& e : out0[i]) {
            if (pruned[static_cast<size_t>(e.to)].has_value()) {
                fed[static_cast<size_t>(e.to)] = true;
                liveEdges0.push_back(e);
            }
        }
    }

    std::vector<size_t> keepIdx;
    for (size_t i = 0; i < n0; ++i) if (kept[i]) keepIdx.push_back(i);
    const size_t n = keepIdx.size();
    if (n == 0) return SpellCanonResult{};

    std::unordered_map<int, int> remap0;
    for (size_t k = 0; k < n; ++k) remap0[static_cast<int>(keepIdx[k])] = static_cast<int>(k);

    std::vector<FlowNodeData> nodes;
    nodes.reserve(n);
    std::vector<double> entry(n, 0.0);
    for (size_t k = 0; k < n; ++k) {
        nodes.push_back(std::move(*pruned[keepIdx[k]]));
        double w = keepIdx[k] < s.entry.size() ? s.entry[keepIdx[k]] : 0.0;
        entry[k] = w >= kPruneEps ? r12(w) : 0.0;
    }

    std::vector<FlowEdgeData> edges;
    edges.reserve(liveEdges0.size());
    for (const auto& e : liveEdges0) {
        edges.push_back(FlowEdgeData{remap0.at(e.from), e.event, remap0.at(e.to), r12(e.weight)});
    }

    std::vector<std::vector<FlowEdgeData>> outE(n), inE(n);
    for (const auto& e : edges) {
        outE[static_cast<size_t>(e.from)].push_back(e);
        inE[static_cast<size_t>(e.to)].push_back(e);
    }

    std::vector<int> depth(n, 0);
    for (size_t i = 0; i < n; ++i) {
        for (const auto& e : inE[i]) depth[i] = std::max(depth[i], depth[static_cast<size_t>(e.from)] + 1);
    }
    std::vector<int> height(n, 0);
    for (size_t ri = n; ri > 0; --ri) {
        const size_t i = ri - 1;
        for (const auto& e : outE[i]) height[i] = std::max(height[i], height[static_cast<size_t>(e.to)] + 1);
    }

    auto refine = [&](std::vector<int> init) -> std::vector<int> {
        std::vector<int> cur = std::move(init);
        int classes = classCount(cur);
        for (;;) {
            std::vector<NumSeq> sigs(n);
            for (size_t i = 0; i < n; ++i) {
                NumSeq sig;
                sig.push_back(static_cast<double>(cur[i]));
                std::vector<NumSeq> ot, it;
                for (const auto& e : outE[i]) ot.push_back({static_cast<double>(e.event), e.weight, static_cast<double>(cur[static_cast<size_t>(e.to)])});
                for (const auto& e : inE[i]) it.push_back({static_cast<double>(cur[static_cast<size_t>(e.from)]), static_cast<double>(e.event), e.weight});
                auto os = edgeSeq(std::move(ot));
                auto is = edgeSeq(std::move(it));
                sig.insert(sig.end(), os.begin(), os.end());
                sig.insert(sig.end(), is.begin(), is.end());
                sigs[i] = std::move(sig);
            }
            cur = denseRanks(sigs, cmpSeq);
            int k = classCount(cur);
            if (k == classes) return cur;
            classes = k;
        }
    };

    struct BaseKey { int role; std::string json; double entry; };
    std::vector<BaseKey> baseKeys(n);
    for (size_t i = 0; i < n; ++i) {
        baseKeys[i] = BaseKey{static_cast<int>(nodes[i].role), portlessJson(flowNodeToJson(nodes[i])), entry[i]};
    }
    auto c0 = denseRanks(baseKeys, [](const BaseKey& a, const BaseKey& b) {
        if (a.role != b.role) return a.role < b.role ? -1 : 1;
        if (a.json != b.json) return utf16Less(a.json, b.json) ? -1 : 1;
        if (a.entry < b.entry) return -1;
        if (a.entry > b.entry) return 1;
        return 0;
    });

    auto down = layeredRanks(height, [&](int i, const std::vector<int>& r) {
        NumSeq sig{static_cast<double>(c0[static_cast<size_t>(i)])};
        std::vector<NumSeq> ot;
        for (const auto& e : outE[static_cast<size_t>(i)]) {
            ot.push_back({static_cast<double>(e.event), e.weight, static_cast<double>(r[static_cast<size_t>(e.to)])});
        }
        auto os = edgeSeq(std::move(ot));
        sig.insert(sig.end(), os.begin(), os.end());
        return sig;
    });

    auto up = layeredRanks(depth, [&](int i, const std::vector<int>& r) {
        NumSeq sig{static_cast<double>(c0[static_cast<size_t>(i)])};
        std::vector<NumSeq> it;
        for (const auto& e : inE[static_cast<size_t>(i)]) {
            it.push_back({static_cast<double>(r[static_cast<size_t>(e.from)]), static_cast<double>(e.event), e.weight});
        }
        auto is = edgeSeq(std::move(it));
        sig.insert(sig.end(), is.begin(), is.end());
        return sig;
    });

    std::vector<NumSeq> initKeys(n);
    for (size_t i = 0; i < n; ++i) initKeys[i] = {static_cast<double>(depth[i]), static_cast<double>(down[i]), static_cast<double>(up[i])};
    auto colour = refine(denseRanks(initKeys, cmpSeq));

    std::unordered_map<int, int> portPlace;
    for (size_t i = 0; i < n; ++i) {
        if (nodes[i].role == OGMR_ROLE_PORT) portPlace[nodes[i].port] = colour[i];
    }

    if (externalPortSig) {
        std::vector<NumSeq> extKeys(n);
        for (size_t i = 0; i < n; ++i) {
            NumSeq k{static_cast<double>(colour[i])};
            if (nodes[i].role == OGMR_ROLE_PORT) {
                auto es = externalPortSig(nodes[i].port);
                k.insert(k.end(), es.begin(), es.end());
            }
            extKeys[i] = std::move(k);
        }
        colour = refine(denseRanks(extKeys, cmpSeq));
    }

    // Kahn topological sort with min-heap: driver pinned to index 0, then (depth, colour, originalIdx).
    std::vector<int> indeg(n, 0);
    for (const auto& e : edges) indeg[static_cast<size_t>(e.to)]++;

    auto cmpGreater = [&](int a, int b) {
        int da = isDriverRole(nodes[static_cast<size_t>(a)].role) ? 0 : 1;
        int db = isDriverRole(nodes[static_cast<size_t>(b)].role) ? 0 : 1;
        if (da != db) return da > db;
        if (depth[static_cast<size_t>(a)] != depth[static_cast<size_t>(b)]) return depth[static_cast<size_t>(a)] > depth[static_cast<size_t>(b)];
        if (colour[static_cast<size_t>(a)] != colour[static_cast<size_t>(b)]) return colour[static_cast<size_t>(a)] > colour[static_cast<size_t>(b)];
        return a > b;
    };
    std::priority_queue<int, std::vector<int>, decltype(cmpGreater)> ready(cmpGreater);
    for (size_t i = 0; i < n; ++i) if (indeg[i] == 0) ready.push(static_cast<int>(i));

    std::vector<int> order;
    order.reserve(n);
    while (!ready.empty()) {
        int i = ready.top();
        ready.pop();
        order.push_back(i);
        for (const auto& e : outE[static_cast<size_t>(i)]) {
            if (--indeg[static_cast<size_t>(e.to)] == 0) ready.push(e.to);
        }
    }

    std::vector<int> pos(n, 0);
    for (size_t neu = 0; neu < order.size(); ++neu) pos[static_cast<size_t>(order[neu])] = static_cast<int>(neu);

    std::unordered_map<int, int> portMap;
    int nextPort = 0;
    std::vector<FlowNodeData> finalNodes;
    finalNodes.reserve(n);
    std::vector<double> finalEntryRaw;
    finalEntryRaw.reserve(n);
    for (int old : order) {
        FlowNodeData nd = nodes[static_cast<size_t>(old)];
        if (nd.role == OGMR_ROLE_PORT) {
            int p = nextPort++;
            portMap[nd.port] = p;
            nd.port = p;
        }
        finalNodes.push_back(std::move(nd));
        finalEntryRaw.push_back(entry[static_cast<size_t>(old)]);
    }

    std::vector<FlowEdgeData> remappedEdges;
    remappedEdges.reserve(edges.size());
    for (const auto& e : edges) {
        remappedEdges.push_back(FlowEdgeData{pos[static_cast<size_t>(e.from)], e.event, pos[static_cast<size_t>(e.to)], e.weight});
    }

    SpellData finalSpell{std::move(finalNodes), capWeights(finalEntryRaw), mergeFlowEdges(remappedEdges)};
    roundSpellInPlace(finalSpell);
    return SpellCanonResult{std::move(finalSpell), std::move(portMap), std::move(portPlace)};
}

struct WiredPort {
    int instance = 0;
    int place = 0;
    std::vector<std::pair<double, int>> out; // (weight, to)
};

std::vector<int> instanceColours(
    const std::vector<std::string>& keys,
    const std::vector<double>& entry,
    const std::vector<WiredPort>& ports,
    const std::vector<std::vector<int>>& instPorts,
    const std::vector<std::vector<std::pair<int, double>>>& inn
) {
    const size_t n = keys.size();
    struct K0 { std::string k; double e; };
    std::vector<K0> k0(n);
    for (size_t i = 0; i < n; ++i) k0[i] = K0{keys[i], entry[i]};
    auto c0 = denseRanks(k0, [](const K0& a, const K0& b) {
        if (a.k != b.k) return utf16Less(a.k, b.k) ? -1 : 1;
        if (a.e < b.e) return -1;
        if (a.e > b.e) return 1;
        return 0;
    });

    std::vector<int> height(n, 0);
    for (size_t ri = n; ri > 0; --ri) {
        const size_t i = ri - 1;
        for (int p : instPorts[i]) {
            for (const auto& [_, to] : ports[static_cast<size_t>(p)].out) {
                height[i] = std::max(height[i], height[static_cast<size_t>(to)] + 1);
            }
        }
    }
    std::vector<int> depth(n, 0);
    for (size_t i = 0; i < n; ++i) {
        for (const auto& [p, _] : inn[i]) {
            depth[i] = std::max(depth[i], depth[static_cast<size_t>(ports[static_cast<size_t>(p)].instance)] + 1);
        }
    }

    auto down = layeredRanks(height, [&](int i, const std::vector<int>& r) {
        NumSeq sig{static_cast<double>(c0[static_cast<size_t>(i)])};
        std::vector<NumSeq> pTups;
        for (int p : instPorts[static_cast<size_t>(i)]) {
            const auto& wp = ports[static_cast<size_t>(p)];
            NumSeq pt{static_cast<double>(wp.place)};
            std::vector<NumSeq> ot;
            for (const auto& [w, to] : wp.out) ot.push_back({w, static_cast<double>(r[static_cast<size_t>(to)])});
            auto os = edgeSeq(std::move(ot));
            pt.insert(pt.end(), os.begin(), os.end());
            pTups.push_back(std::move(pt));
        }
        auto ps = edgeSeq(std::move(pTups));
        sig.insert(sig.end(), ps.begin(), ps.end());
        return sig;
    });

    auto up = layeredRanks(depth, [&](int i, const std::vector<int>& r) {
        NumSeq sig{static_cast<double>(c0[static_cast<size_t>(i)])};
        std::vector<NumSeq> it;
        for (const auto& [p, w] : inn[static_cast<size_t>(i)]) {
            const auto& wp = ports[static_cast<size_t>(p)];
            it.push_back({static_cast<double>(r[static_cast<size_t>(wp.instance)]), static_cast<double>(wp.place), w});
        }
        auto is = edgeSeq(std::move(it));
        sig.insert(sig.end(), is.begin(), is.end());
        return sig;
    });

    std::vector<NumSeq> du(n);
    for (size_t i = 0; i < n; ++i) du[i] = {static_cast<double>(down[i]), static_cast<double>(up[i])};
    auto colour = denseRanks(du, cmpSeq);
    int classes = classCount(colour);
    int portClasses = -1;

    for (;;) {
        std::vector<NumSeq> pKeys(ports.size());
        for (size_t pi = 0; pi < ports.size(); ++pi) {
            const auto& p = ports[pi];
            NumSeq pk{static_cast<double>(colour[static_cast<size_t>(p.instance)]), static_cast<double>(p.place)};
            std::vector<NumSeq> ot;
            for (const auto& [w, to] : p.out) ot.push_back({w, static_cast<double>(colour[static_cast<size_t>(to)])});
            auto os = edgeSeq(std::move(ot));
            pk.insert(pk.end(), os.begin(), os.end());
            pKeys[pi] = std::move(pk);
        }
        auto pc = denseRanks(pKeys, cmpSeq);

        std::vector<NumSeq> sigs(n);
        for (size_t i = 0; i < n; ++i) {
            NumSeq s{static_cast<double>(colour[i])};
            std::vector<NumSeq> op, ip;
            for (int p : instPorts[i]) op.push_back({static_cast<double>(pc[static_cast<size_t>(p)])});
            for (const auto& [p, w] : inn[i]) ip.push_back({static_cast<double>(pc[static_cast<size_t>(p)]), w});
            auto os = edgeSeq(std::move(op));
            auto is = edgeSeq(std::move(ip));
            s.insert(s.end(), os.begin(), os.end());
            s.insert(s.end(), is.begin(), is.end());
            sigs[i] = std::move(s);
        }
        colour = denseRanks(sigs, cmpSeq);
        int k = classCount(colour);
        int kp = classCount(pc);
        if (k == classes && kp == portClasses) break;
        classes = k;
        portClasses = kp;
    }
    return colour;
}

std::map<std::string, std::string> computePins(
    const LexiconRegistryCore* reg,
    const std::map<std::string, std::string>& existing,
    const MagicData& m
) {
    if (!reg) return existing;
    std::map<std::string, std::string> out;
    for (const auto& id : usedLexicons(m, *reg)) {
        auto it = existing.find(id);
        if (it != existing.end()) {
            out[id] = it->second;
        } else if (const auto* h = reg->hashHex(id)) {
            out[id] = *h;
        }
    }
    return out;
}

} // namespace

SpellData canonicalizeProjectedSpell(const SpellData& projected) {
    return canonicalizeSpellCore(projected, [](int) { return true; }).spell;
}

SpellData canonicalizeSpell(const JsonValue& input, const LexiconRegistryCore* reg, const std::string& lexicon) {
    return canonicalizeProjectedSpell(projectSpellJson(input, reg, lexicon));
}

MagicData canonicalizeProjectedMagic(const MagicData& p, const LexiconRegistryCore* reg) {
    const size_t n0 = p.instances.size();
    std::vector<std::vector<LinkData>> outOf(n0);
    for (const auto& l : p.links) {
        if (l.weight >= kPruneEps && l.fromInstance >= 0 && static_cast<size_t>(l.fromInstance) < n0) {
            outOf[static_cast<size_t>(l.fromInstance)].push_back(l);
        }
    }

    // Backward pass across instances (memoised by (defIdx, sorted live ports))
    std::vector<std::optional<SpellCanonResult>> prunedSpells(n0);
    std::unordered_map<std::string, SpellCanonResult> spellMemo;
    for (size_t ri = n0; ri > 0; --ri) {
        const size_t i = ri - 1;
        const int defIdx = p.instances[i].spell;
        const auto& def = p.defs[static_cast<size_t>(defIdx)].spell;
        if (def.nodes.empty()) continue;
        std::set<int> live;
        for (const auto& l : outOf[i]) {
            if (prunedSpells[static_cast<size_t>(l.to)].has_value()) live.insert(l.fromPort);
        }
        std::string memoKey = std::to_string(defIdx) + ":";
        for (int lp : live) { memoKey += std::to_string(lp); memoKey.push_back(','); }
        auto it = spellMemo.find(memoKey);
        if (it == spellMemo.end()) {
            auto res = canonicalizeSpellCore(def, [&](int port) { return live.contains(port); });
            it = spellMemo.emplace(std::move(memoKey), std::move(res)).first;
        }
        if (!it->second.spell.nodes.empty()) prunedSpells[i] = it->second;
    }

    // Forward pass across instances
    std::vector<bool> kept(n0, false);
    std::vector<bool> fed(n0, false);
    std::vector<std::vector<LinkData>> liveOut(n0);
    for (size_t i = 0; i < n0; ++i) {
        const double ew = i < p.entry.size() ? p.entry[i] : 0.0;
        kept[i] = prunedSpells[i].has_value() && (ew >= kPruneEps || fed[i]);
        if (!kept[i]) continue;
        const auto& livePorts = prunedSpells[i]->portMap;
        for (const auto& l : outOf[i]) {
            if (livePorts.contains(l.fromPort) && prunedSpells[static_cast<size_t>(l.to)].has_value()) {
                fed[static_cast<size_t>(l.to)] = true;
                liveOut[i].push_back(l);
            }
        }
    }

    std::vector<size_t> keep;
    for (size_t i = 0; i < n0; ++i) if (kept[i]) keep.push_back(i);
    const size_t n = keep.size();
    if (n == 0) {
        MagicData empty;
        empty.format = p.format;
        empty.lexicon = p.lexicon;
        empty.pins = computePins(reg, p.pins, empty);
        return empty;
    }

    std::unordered_map<int, int> idx;
    for (size_t neu = 0; neu < n; ++neu) idx[static_cast<int>(keep[neu])] = static_cast<int>(neu);

    std::vector<std::string> instLex(n);
    std::vector<MagicInstanceData> instMeta(n);
    std::vector<SpellCanonResult> instRes(n);
    std::vector<double> entry(n, 0.0);
    std::vector<LinkData> links;
    for (size_t k = 0; k < n; ++k) {
        size_t i = keep[k];
        instLex[k] = defLexicon(p, static_cast<size_t>(p.instances[i].spell));
        instMeta[k] = MagicInstanceData{p.instances[i].spell, p.instances[i].join, r12(p.instances[i].window)};
        instRes[k] = *prunedSpells[i];
        double w = i < p.entry.size() ? p.entry[i] : 0.0;
        entry[k] = w >= kPruneEps ? r12(w) : 0.0;
        for (const auto& l : liveOut[i]) {
            links.push_back(LinkData{idx.at(static_cast<int>(i)), l.fromPort, idx.at(l.to), r12(l.weight)});
        }
    }

    // Wired ports + WL colour refinement
    std::vector<WiredPort> wiredPorts;
    std::map<std::pair<int, int>, int> portIndex;
    std::vector<std::vector<int>> instPorts(n);
    std::vector<std::vector<std::pair<int, double>>> inn(n);
    std::vector<std::vector<int>> succ(n);
    for (const auto& l : links) {
        std::pair<int, int> key{l.fromInstance, l.fromPort};
        auto it = portIndex.find(key);
        int k = 0;
        if (it == portIndex.end()) {
            k = static_cast<int>(wiredPorts.size());
            int place = instRes[static_cast<size_t>(l.fromInstance)].portPlace.at(l.fromPort);
            wiredPorts.push_back(WiredPort{l.fromInstance, place, {}});
            portIndex[key] = k;
            instPorts[static_cast<size_t>(l.fromInstance)].push_back(k);
        } else {
            k = it->second;
        }
        wiredPorts[static_cast<size_t>(k)].out.emplace_back(l.weight, l.to);
        inn[static_cast<size_t>(l.to)].emplace_back(k, l.weight);
        succ[static_cast<size_t>(l.fromInstance)].push_back(l.to);
    }

    std::vector<std::string> keys(n);
    for (size_t i = 0; i < n; ++i) {
        JsonValue ko = JsonValue::makeObject();
        ko.set("lexicon", JsonValue(instLex[i]));
        JsonValue mo = JsonValue::makeObject();
        mo.set("join", JsonValue(instMeta[i].join == OGMR_JOIN_ALL ? "all" : "each"));
        mo.set("window", JsonValue(instMeta[i].window));
        ko.set("meta", std::move(mo));
        ko.set("spell", spellToJson(instRes[i].spell));
        keys[i] = portlessJson(ko);
    }

    auto colour = instanceColours(keys, entry, wiredPorts, instPorts, inn);

    std::vector<int> indeg(n, 0);
    for (const auto& l : links) indeg[static_cast<size_t>(l.to)]++;
    auto cmpGreater = [&](int a, int b) {
        if (colour[static_cast<size_t>(a)] != colour[static_cast<size_t>(b)]) {
            return colour[static_cast<size_t>(a)] > colour[static_cast<size_t>(b)];
        }
        return a > b;
    };
    std::priority_queue<int, std::vector<int>, decltype(cmpGreater)> ready(cmpGreater);
    for (size_t i = 0; i < n; ++i) if (indeg[i] == 0) ready.push(static_cast<int>(i));

    std::vector<int> order;
    order.reserve(n);
    while (!ready.empty()) {
        int i = ready.top();
        ready.pop();
        order.push_back(i);
        for (int j : succ[static_cast<size_t>(i)]) {
            if (--indeg[static_cast<size_t>(j)] == 0) ready.push(j);
        }
    }

    std::vector<int> pos(n, 0);
    for (size_t neu = 0; neu < order.size(); ++neu) pos[static_cast<size_t>(order[neu])] = static_cast<int>(neu);

    // Refine interchangeable ports by external wiring
    std::vector<std::map<int, std::vector<NumSeq>>> byPort(n);
    for (const auto& l : links) {
        byPort[static_cast<size_t>(l.fromInstance)][l.fromPort].push_back({l.weight, static_cast<double>(pos[static_cast<size_t>(l.to)])});
    }

    std::vector<SpellData> finalSpellPerInst(n);
    std::vector<std::unordered_map<int, int>> finalPortMaps(n);
    for (size_t i = 0; i < n; ++i) {
        if (byPort[i].size() <= 1) {
            finalSpellPerInst[i] = instRes[i].spell;
            finalPortMaps[i] = instRes[i].portMap;
            continue;
        }
        const size_t origIdx = keep[i];
        const auto& origDef = p.defs[static_cast<size_t>(p.instances[origIdx].spell)].spell;
        std::unordered_map<int, NumSeq> sigs;
        for (auto& [port, ts] : byPort[i]) sigs[port] = edgeSeq(ts);
        auto refined = canonicalizeSpellCore(
            origDef,
            [&](int port) { return byPort[i].contains(port); },
            [&](int port) -> NumSeq {
                auto it = sigs.find(port);
                return it != sigs.end() ? it->second : NumSeq{0.0};
            }
        );
        finalSpellPerInst[i] = std::move(refined.spell);
        finalPortMaps[i] = std::move(refined.portMap);
    }

    // Deduplicate canonical SpellDefs in canonical instance appearance order
    std::string lexicon = instLex[0];
    for (size_t i = 1; i < n; ++i) if (utf16Less(instLex[i], lexicon)) lexicon = instLex[i];

    std::unordered_map<std::string, int> defKeyToIdx;
    MagicData out;
    out.format = p.format;
    out.lexicon = lexicon;

    for (int old : order) {
        const std::string& lex = instLex[static_cast<size_t>(old)];
        const auto& sp = finalSpellPerInst[static_cast<size_t>(old)];
        JsonValue dj = spellToJson(sp);
        dj.set("lexicon", JsonValue(lex));
        std::string k = canonicalJson(dj);
        auto it = defKeyToIdx.find(k);
        int defIdx = 0;
        if (it == defKeyToIdx.end()) {
            defIdx = static_cast<int>(out.defs.size());
            defKeyToIdx[std::move(k)] = defIdx;
            out.defs.push_back(SpellDefData{lex != lexicon ? lex : std::string{}, sp});
        } else {
            defIdx = it->second;
        }
        out.instances.push_back(MagicInstanceData{defIdx, instMeta[static_cast<size_t>(old)].join, instMeta[static_cast<size_t>(old)].window});
    }

    out.pins = computePins(reg, p.pins, out);

    std::vector<double> entryRaw;
    entryRaw.reserve(n);
    for (int old : order) entryRaw.push_back(entry[static_cast<size_t>(old)]);
    out.entry = capWeights(entryRaw);

    std::vector<LinkData> remappedLinks;
    remappedLinks.reserve(links.size());
    for (const auto& l : links) {
        remappedLinks.push_back(LinkData{
            pos[static_cast<size_t>(l.fromInstance)],
            finalPortMaps[static_cast<size_t>(l.fromInstance)].at(l.fromPort),
            pos[static_cast<size_t>(l.to)],
            l.weight,
        });
    }
    out.links = mergeLinks(remappedLinks);
    roundMagicInPlace(out);
    if (reg) bindMagicConceptIds(out, *reg);
    return out;
}

MagicData canonicalizeMagic(const JsonValue& input, const LexiconRegistryCore* reg) {
    return canonicalizeProjectedMagic(projectMagicJson(input, reg), reg);
}

OgmrHash spellHash(const SpellData& s) {
    return contentHash(spellToJson(s));
}

OgmrHash magicHash(const MagicData& m) {
    return contentHash(magicToJson(m));
}

} // namespace ogmr::detail
