#include "resolve.hpp"

#include <algorithm>
#include <cmath>
#include <deque>
#include <unordered_map>
#include <unordered_set>

namespace ogmr::detail {

namespace {

std::vector<std::string> familyRoots(const LexiconRegistryCore& reg, const std::string& ref) {
    auto pos = ref.find(':');
    if (pos == std::string::npos) return {};
    std::string lexId = ref.substr(0, pos);
    auto lin = reg.lineage(lexId);
    std::vector<std::string> roots;
    for (const auto& id : lin) {
        const auto* lex = reg.get(id);
        if (!lex || lex->extends.empty()) roots.push_back(id);
    }
    if (roots.empty()) roots.push_back(std::move(lexId));
    return roots;
}

bool sharesAny(const std::vector<std::string>& a, const std::unordered_set<std::string>& set) {
    for (const auto& x : a) {
        if (set.contains(x)) return true;
    }
    return false;
}

std::vector<Route> resolveImpl(
    const LexiconRegistryCore& reg,
    const std::string& ref,
    const std::unordered_set<std::string>& set,
    const std::vector<std::string>& order,
    const std::unordered_set<std::string>& visited,
    const std::unordered_set<std::string>& leftFamilies,
    int depth,
    int desiredSign
) {
    if (depth > kResolveMaxDepth || visited.contains(ref)) return {};
    const auto* decl = reg.flux(ref);
    if (!decl) return {};

    // 1. native
    if (set.contains(ref)) {
        return {Route{ref, reg.findConceptId(ref), 1.0, 1, {RouteStep::Native}}};
    }

    // 2. grounded descendant (prefer desiredSign)
    std::optional<Route> oppositeHit;
    for (const auto& g : order) {
        if (reg.kindOf(g) != decl->kind) continue;
        for (const auto& anc : reg.refinesChain(g)) {
            if (anc.ref == ref) {
                if (anc.sign == desiredSign) {
                    return {Route{g, reg.findConceptId(g), 1.0, anc.sign, {RouteStep::Descendant}}};
                }
                if (!oppositeHit) {
                    oppositeHit = Route{g, reg.findConceptId(g), 1.0, anc.sign, {RouteStep::Descendant}};
                }
                break;
            }
        }
    }
    if (oppositeHit) return {*oppositeHit};

    auto seen = visited;
    seen.insert(ref);
    auto curFamilies = familyRoots(reg, ref);

    auto through = [&](const std::vector<Degrade>& list, RouteStep step, const std::unordered_set<std::string>& nextLeft) {
        std::vector<Route> out;
        for (const auto& d : list) {
            if (step == RouteStep::Bridge && sharesAny(familyRoots(reg, d.to), nextLeft)) continue;
            const int stepSign = d.sign < 0 ? -1 : 1;
            auto sub = resolveImpl(reg, d.to, set, order, seen, nextLeft, depth + 1, desiredSign * stepSign);
            for (auto& r : sub) {
                std::vector<RouteStep> steps;
                steps.reserve(1 + r.steps.size());
                steps.push_back(step);
                steps.insert(steps.end(), r.steps.begin(), r.steps.end());
                out.push_back(Route{r.target, r.targetId, d.weight * r.weight, stepSign * r.sign, std::move(steps)});
            }
        }
        return out;
    };

    // 3. explicit degrade
    std::vector<Route> degradeViaBridge;
    if (!decl->degrade.empty()) {
        auto out = through(decl->degrade, RouteStep::Degrade, leftFamilies);
        if (!out.empty()) {
            bool anyBridge = false;
            for (const auto& r : out) {
                if (std::find(r.steps.begin(), r.steps.end(), RouteStep::Bridge) != r.steps.end()) {
                    anyBridge = true;
                    break;
                }
            }
            if (!anyBridge) return out;
            degradeViaBridge = std::move(out);
        }
    }

    // 4. bridges
    auto afterBridge = leftFamilies;
    for (const auto& f : curFamilies) afterBridge.insert(f);
    for (const auto& mp : reg.bridgeTargets(ref)) {
        auto out = through(mp, RouteStep::Bridge, afterBridge);
        if (!out.empty()) return out;
    }
    if (!degradeViaBridge.empty()) return degradeViaBridge;

    // 5. refines parent
    if (decl->refines.has_value()) {
        std::vector<Degrade> single = {Degrade{decl->refines->parent, 1.0, decl->refines->sign}};
        auto out = through(single, RouteStep::Refines, leftFamilies);
        if (!out.empty()) return out;
    }

    // 6. dissipate
    return {};
}

std::vector<Route> mergeRoutes(const LexiconRegistryCore& reg, const std::vector<Route>& routes) {
    struct Acc {
        std::string target;
        double net = 0.0;
        std::optional<std::vector<RouteStep>> posSteps;
        std::optional<std::vector<RouteStep>> negSteps;
    };
    std::vector<Acc> accs;
    std::unordered_map<std::string, size_t> index;
    for (const auto& r : routes) {
        auto it = index.find(r.target);
        size_t idx = 0;
        if (it == index.end()) {
            idx = accs.size();
            index[r.target] = idx;
            accs.push_back(Acc{r.target, 0.0, std::nullopt, std::nullopt});
        } else {
            idx = it->second;
        }
        auto& a = accs[idx];
        a.net += static_cast<double>(r.sign) * r.weight;
        if (r.sign > 0 && !a.posSteps) a.posSteps = r.steps;
        if (r.sign < 0 && !a.negSteps) a.negSteps = r.steps;
    }
    std::vector<Route> out;
    for (auto& a : accs) {
        if (std::abs(a.net) <= kZeroEps) continue;
        int sign = a.net >= 0.0 ? 1 : -1;
        auto steps = sign > 0 ? a.posSteps.value_or(std::vector<RouteStep>{}) : a.negSteps.value_or(std::vector<RouteStep>{});
        out.push_back(Route{a.target, reg.findConceptId(a.target), std::abs(a.net), sign, std::move(steps)});
    }
    return out;
}

std::optional<SenseRoute> combineSense(const LexiconRegistryCore& reg, const std::vector<std::pair<double, SenseRoute>>& parts) {
    std::vector<SenseTerm> terms;
    for (const auto& [k, r] : parts) {
        for (const auto& t : r.terms) {
            auto it = std::find_if(terms.begin(), terms.end(), [&](const SenseTerm& x) { return x.target == t.target; });
            if (it != terms.end()) it->factor += k * t.factor;
            else terms.push_back(SenseTerm{t.target, reg.findConceptId(t.target), k * t.factor});
        }
    }
    std::vector<SenseTerm> live;
    for (auto& t : terms) {
        if (std::abs(t.factor) > kZeroEps) live.push_back(std::move(t));
    }
    if (live.empty()) return std::nullopt;
    return SenseRoute{std::move(live)};
}

std::optional<SenseRoute> senseVia(
    const LexiconRegistryCore& reg,
    const std::string& ref,
    const std::unordered_set<std::string>& sensedSet,
    const std::vector<std::string>& sensed,
    const std::unordered_set<std::string>& visited,
    const std::unordered_set<std::string>& leftFamilies,
    int depth
) {
    const double cost = reg.costOf(ref);
    if (!(cost > 0.0) || depth > kResolveMaxDepth || visited.contains(ref)) return std::nullopt;
    auto one = [&](const std::string& t, double f) -> SenseRoute {
        return SenseRoute{{SenseTerm{t, reg.findConceptId(t), f}}};
    };
    if (sensedSet.contains(ref)) return one(ref, 1.0);
    for (const auto& g : sensed) {
        for (const auto& anc : reg.refinesChain(g)) {
            if (anc.ref == ref) {
                double gc = reg.costOf(g);
                if (gc > 0.0) return one(g, (static_cast<double>(anc.sign) * gc) / cost);
                break;
            }
        }
    }
    for (const auto& anc : reg.refinesChain(ref)) {
        if (sensedSet.contains(anc.ref)) {
            double ac = reg.costOf(anc.ref);
            if (ac > 0.0) return one(anc.ref, (static_cast<double>(anc.sign) * ac) / cost);
        }
    }
    auto seen = visited;
    seen.insert(ref);
    auto afterBridge = leftFamilies;
    for (const auto& f : familyRoots(reg, ref)) afterBridge.insert(f);

    for (const auto& mp : reg.bridgeTargets(ref)) {
        std::vector<size_t> order(mp.size());
        for (size_t i = 0; i < mp.size(); ++i) order[i] = i;
        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            if (mp[a].weight != mp[b].weight) return mp[a].weight > mp[b].weight;
            return a < b;
        });
        struct Part { double w; double k; SenseRoute r; };
        std::vector<Part> parts;
        double total = 0.0;
        for (size_t idx : order) {
            const auto& d = mp[idx];
            if (!(d.weight > 0.0) || sharesAny(familyRoots(reg, d.to), afterBridge)) continue;
            double tc = reg.costOf(d.to);
            if (!(tc > 0.0)) continue;
            auto r = senseVia(reg, d.to, sensedSet, sensed, seen, afterBridge, depth + 1);
            if (r) {
                parts.push_back(Part{d.weight, (static_cast<double>(d.sign) * tc) / cost, std::move(*r)});
                total += d.weight;
            }
        }
        if (!parts.empty() && total > 0.0) {
            std::vector<std::pair<double, SenseRoute>> scaled;
            for (auto& p : parts) scaled.emplace_back((p.w / total) * p.k, std::move(p.r));
            auto merged = combineSense(reg, scaled);
            if (merged) return merged;
        }
    }

    const auto* decl = reg.flux(ref);
    if (decl && decl->refines.has_value()) {
        const std::string& p = decl->refines->parent;
        double pc = reg.costOf(p);
        if (pc > 0.0) {
            auto r = senseVia(reg, p, sensedSet, sensed, seen, leftFamilies, depth + 1);
            if (r) {
                return combineSense(reg, {{(static_cast<double>(decl->refines->sign) * pc) / cost, std::move(*r)}});
            }
        }
    }
    return std::nullopt;
}

std::optional<ScopeResolution> resolveScopeLocal(
    const LexiconRegistryCore& reg,
    const std::string& ref,
    const std::unordered_set<std::string>& set,
    const std::vector<std::string>& supported
) {
    if (reg.kindOf(ref) != OGMR_CONCEPT_KIND_SCOPE) return std::nullopt;
    if (set.contains(ref)) return ScopeResolution{ref, ref, reg.findConceptId(ref), ScopeMode::Native};
    for (const auto& s : supported) {
        if (reg.kindOf(s) == OGMR_CONCEPT_KIND_SCOPE) {
            for (const auto& anc : reg.refinesChain(s)) {
                if (anc.ref == ref) return ScopeResolution{ref, s, reg.findConceptId(s), ScopeMode::Descendant};
            }
        }
    }
    for (const auto& anc : reg.refinesChain(ref)) {
        if (set.contains(anc.ref)) {
            return ScopeResolution{ref, anc.ref, reg.findConceptId(anc.ref), ScopeMode::Refines};
        }
    }
    return std::nullopt;
}

} // namespace

Resolution resolveDelivery(
    const LexiconRegistryCore& reg,
    const std::string& ref,
    const std::vector<std::string>& grounded
) {
    std::unordered_set<std::string> gSet(grounded.begin(), grounded.end());
    std::unordered_set<std::string> empty;
    auto raw = resolveImpl(reg, ref, gSet, grounded, empty, empty, 0, 1);
    auto routes = mergeRoutes(reg, raw);
    double eff = 0.0;
    for (const auto& r : routes) eff += r.weight;
    return Resolution{ref, std::move(routes), eff};
}

std::optional<SenseRoute> resolveSensing(
    const LexiconRegistryCore& reg,
    const std::string& ref,
    const std::vector<std::string>& sensed
) {
    std::unordered_set<std::string> sSet(sensed.begin(), sensed.end());
    std::unordered_set<std::string> empty;
    return senseVia(reg, ref, sSet, sensed, empty, empty, 0);
}

ScopeResolution resolveScope(
    const LexiconRegistryCore& reg,
    const std::string& ref,
    const std::vector<std::string>& supported
) {
    if (reg.kindOf(ref) != OGMR_CONCEPT_KIND_SCOPE) {
        return ScopeResolution{ref, std::nullopt, OGMR_CONCEPT_ID_INVALID, ScopeMode::Default};
    }
    std::unordered_set<std::string> set(supported.begin(), supported.end());
    if (auto direct = resolveScopeLocal(reg, ref, set, supported)) return *direct;

    struct Node { std::string cur; int depth; std::unordered_set<std::string> left; };
    std::unordered_set<std::string> visited{ref};
    std::deque<Node> frontier;
    frontier.push_back(Node{ref, 0, {}});

    auto enqueueAnc = [&](const std::string& c, int depth, const std::unordered_set<std::string>& left) {
        for (const auto& a : reg.refinesChain(c)) {
            if (!visited.contains(a.ref)) {
                visited.insert(a.ref);
                frontier.push_back(Node{a.ref, depth, left});
            }
        }
    };
    enqueueAnc(ref, 0, {});

    while (!frontier.empty()) {
        Node cur = std::move(frontier.front());
        frontier.pop_front();
        if (cur.depth >= 4) continue;
        auto nextLeft = cur.left;
        for (const auto& f : familyRoots(reg, cur.cur)) nextLeft.insert(f);
        for (const auto& alts : reg.bridgeTargets(cur.cur)) {
            auto sorted = alts;
            std::stable_sort(sorted.begin(), sorted.end(), [](const Degrade& a, const Degrade& b) {
                return a.weight > b.weight;
            });
            for (const auto& d : sorted) {
                if (!(d.weight > 0.0) || sharesAny(familyRoots(reg, d.to), nextLeft)) continue;
                if (visited.contains(d.to)) continue;
                visited.insert(d.to);
                if (auto hit = resolveScopeLocal(reg, d.to, set, supported); hit && hit->target) {
                    return ScopeResolution{ref, hit->target, hit->targetId, ScopeMode::Bridge};
                }
                frontier.push_back(Node{d.to, cur.depth + 1, nextLeft});
                enqueueAnc(d.to, cur.depth + 1, nextLeft);
            }
        }
    }
    return ScopeResolution{ref, std::nullopt, OGMR_CONCEPT_ID_INVALID, ScopeMode::Default};
}

ScopeUseData adaptScope(
    const LexiconRegistryCore& reg,
    const ScopeUseData& use,
    const std::string& target
) {
    if (use.conceptRef == target) return use;
    ScopeUseData out;
    out.conceptRef = target;
    out.conceptId = reg.findConceptId(target);
    for (const auto& [k, r] : reg.scopeParams(target)) {
        double val = r.def;
        for (const auto& [uk, uv] : use.args) {
            if (uk == k) { val = uv; break; }
        }
        out.args.emplace_back(k, clampRange(r, val));
    }
    return out;
}

} // namespace ogmr::detail
