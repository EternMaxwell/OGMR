#include "macro.hpp"
#include "lexicon.hpp"

#include <algorithm>
#include <variant>

namespace ogmr::detail {

namespace {

using ArgVal = std::variant<double, std::string>;
using ArgMap = std::unordered_map<std::string, ArgVal>;

bool isKnownNodeRole(std::string_view s) {
    return s == "emit" || s == "modulate" || s == "propagate" || s == "gate";
}

bool isNonNumericField(std::string_view s) {
    return s == "role" || s == "channels" || s == "aspects" || s == "modifiers" ||
           s == "sensor" || s == "scope" || s == "trigger";
}

std::string joinKinds(const std::vector<OgmrConceptKind>& ks) {
    std::string out;
    for (size_t i = 0; i < ks.size(); ++i) {
        if (i > 0) out.push_back('|');
        out.append(kindName(ks[i]));
    }
    return out;
}

ArgMap bindArgs(
    const MacroDecl& decl,
    const JsonValue* input,
    const MacroCallEnv& env,
    std::vector<std::string>* errors,
    const std::string& at
) {
    ArgMap args;
    const JsonValue empty = JsonValue::makeObject();
    const JsonValue& given = (input && input->isObject()) ? *input : empty;

    auto findParam = [&](std::string_view k) -> const MacroParamDecl* {
        for (const auto& [name, p] : decl.params) {
            if (name == k) return &p;
        }
        return nullptr;
    };

    for (const auto& [k, _] : given.asObject()) {
        if (!findParam(k) && errors) {
            errors->push_back(at + ": unknown argument '" + k + "' for macro '" + decl.name + "'");
        }
    }

    for (const auto& [name, p] : decl.params) {
        const JsonValue* v = given.find(name);
        if (!p.isConcept) {
            if (v && v->isNumber() && std::isfinite(v->asNumber())) {
                double num = v->asNumber();
                if ((num < p.min || num > p.max) && errors) {
                    errors->push_back(at + ": argument '" + name + "' = " + std::to_string(num) +
                                      " is outside [" + std::to_string(p.min) + ", " + std::to_string(p.max) + "]");
                }
                args[name] = clampVal(num, p.min, p.max);
            } else {
                if (v != nullptr && errors) {
                    errors->push_back(at + ": argument '" + name + "' must be a finite number");
                }
                args[name] = p.numDefault;
            }
        } else {
            std::optional<OgmrConceptKind> kind;
            if (v && v->isString() && env.concepts && env.concepts->contains(v->asString()) && env.reg) {
                kind = env.reg->kindOf(v->asString());
            }
            bool ok = kind.has_value() &&
                      std::find(p.kinds.begin(), p.kinds.end(), *kind) != p.kinds.end();
            if (v != nullptr && !ok && errors) {
                errors->push_back(at + ": argument '" + name + "' must be a visible " + joinKinds(p.kinds) + " concept");
            }
            args[name] = ok ? v->asString() : p.conceptDefault;
        }
    }
    return args;
}

JsonValue instantiateTemplate(const JsonValue& t, const ArgMap& args) {
    if (isBinding(t)) {
        const auto* paramVal = t.find("param");
        auto it = args.find(paramVal->asString());
        if (it == args.end()) return JsonValue(nullptr);
        if (std::holds_alternative<double>(it->second)) {
            double v = std::get<double>(it->second);
            double scale = finiteOrJson(t.find("scale"), 1.0);
            double offset = finiteOrJson(t.find("offset"), 0.0);
            return JsonValue(scale * v + offset);
        }
        return JsonValue(std::get<std::string>(it->second));
    }
    if (t.isArray()) {
        JsonValue::Array arr;
        arr.reserve(t.asArray().size());
        for (const auto& elem : t.asArray()) arr.push_back(instantiateTemplate(elem, args));
        return JsonValue(std::move(arr));
    }
    if (t.isObject()) {
        JsonValue::Object obj;
        obj.reserve(t.asObject().size());
        for (const auto& [k, v] : t.asObject()) {
            obj.emplace_back(k, instantiateTemplate(v, args));
        }
        return JsonValue(std::move(obj));
    }
    return t;
}

} // namespace

bool isBinding(const JsonValue& x) {
    if (!x.isObject()) return false;
    const auto* p = x.find("param");
    if (!p || !p->isString()) return false;
    for (const auto& [k, _] : x.asObject()) {
        if (k != "param" && k != "scale" && k != "offset") return false;
    }
    return true;
}

bool isMacroCall(const JsonValue& x) {
    if (!x.isObject()) return false;
    const auto* r = x.find("role");
    return r && r->isString() && r->asString() == "macro";
}

bool isFlowFragment(const JsonValue& x) {
    if (!x.isObject()) return false;
    const auto* n = x.find("nodes");
    return n && n->isArray();
}

int templateNodes(
    const JsonValue& t,
    const std::function<std::optional<int>(const std::string&)>& nodesOf,
    std::string_view lexId
) {
    if (!t.isObject()) return 0;
    if (isFlowFragment(t)) {
        int sum = 0;
        for (const auto& n : t.find("nodes")->asArray()) {
            sum += templateNodes(n, nodesOf, lexId);
        }
        return sum;
    }
    const auto* role = t.find("role");
    if (role && role->isString() && role->asString() == "macro") {
        const auto* m = t.find("macro");
        if (!m || !m->isString()) return 0;
        auto cnt = nodesOf(qualifyRef(lexId, m->asString()));
        return cnt.value_or(0);
    }
    return 1;
}

JsonValue qualifyTemplate(std::string_view lexId, const JsonValue& t, std::string_view key) {
    if (t.isString()) {
        if (key == "macro" || key == "concept" || key == "sensor" || key == "arg") {
            return JsonValue(qualifyRef(lexId, t.asString()));
        }
        return t;
    }
    if (t.isArray()) {
        JsonValue::Array arr;
        arr.reserve(t.asArray().size());
        for (const auto& x : t.asArray()) arr.push_back(qualifyTemplate(lexId, x, {}));
        return JsonValue(std::move(arr));
    }
    if (t.isObject()) {
        JsonValue::Object obj;
        obj.reserve(t.asObject().size());
        for (const auto& [k, v] : t.asObject()) {
            if (k == "args" && v.isObject()) {
                JsonValue::Object a;
                a.reserve(v.asObject().size());
                for (const auto& [ak, av] : v.asObject()) {
                    a.emplace_back(ak, qualifyTemplate(lexId, av, "arg"));
                }
                obj.emplace_back(k, JsonValue(std::move(a)));
            } else {
                obj.emplace_back(k, qualifyTemplate(lexId, v, k));
            }
        }
        return JsonValue(std::move(obj));
    }
    return t;
}

std::optional<MacroDecl> parseMacroDecl(const JsonValue& m) {
    if (!m.isObject()) return std::nullopt;
    const auto* name = m.find("name");
    const auto* params = m.find("params");
    const auto* body = m.find("body");
    if (!name || !name->isString() || !params || !params->isObject() || !body) return std::nullopt;

    MacroDecl decl;
    decl.name = name->asString();
    if (const auto* d = m.find("doc"); d && d->isString()) decl.doc = d->asString();
    for (const auto& [pk, pv] : params->asObject()) {
        if (!pv.isObject()) continue;
        MacroParamDecl pd;
        if (const auto* d = pv.find("doc"); d && d->isString()) pd.doc = d->asString();
        const auto* ty = pv.find("type");
        if (ty && ty->isString() && ty->asString() == "concept") {
            pd.isConcept = true;
            if (const auto* ks = pv.find("kinds"); ks && ks->isArray()) {
                for (const auto& kv : ks->asArray()) {
                    if (kv.isString()) {
                        if (auto k = parseKind(kv.asString())) pd.kinds.push_back(*k);
                    }
                }
            }
            if (const auto* def = pv.find("default"); def && def->isString()) pd.conceptDefault = def->asString();
        } else {
            pd.isConcept = false;
            pd.min = finiteOrJson(pv.find("min"), 0.0);
            pd.max = finiteOrJson(pv.find("max"), 0.0);
            pd.numDefault = finiteOrJson(pv.find("default"), 0.0);
        }
        decl.params.emplace_back(pk, std::move(pd));
    }
    decl.body = *body;
    return decl;
}

std::vector<std::string> validateMacroJson(const JsonValue& m, const MacroValidationScope& scope) {
    std::vector<std::string> errs;
    if (!m.isObject()) return {"macro name must match /^[a-z][a-z0-9_-]*$/"};
    const auto* nameVal = m.find("name");
    if (!nameVal || !nameVal->isString() || !matchNameRe(nameVal->asString())) {
        return {"macro name must match /^[a-z][a-z0-9_-]*$/"};
    }
    const std::string at = "macro '" + nameVal->asString() + "'";
    if (const auto* doc = m.find("doc"); doc && !doc->isString()) {
        errs.push_back(at + ": doc must be a string");
    }
    const auto* params = m.find("params");
    if (!params || !params->isObject()) {
        errs.push_back(at + ": params must be an object");
        return errs;
    }
    if (params->asObject().size() > static_cast<size_t>(kMaxMacroParams)) {
        errs.push_back(at + ": at most " + std::to_string(kMaxMacroParams) + " parameters");
    }

    std::unordered_map<std::string, MacroParamDecl> P;
    for (const auto& [pname, p] : params->asObject()) {
        const std::string pa = at + ": parameter '" + pname + "'";
        if (!matchParamRe(pname)) errs.push_back(pa + ": name must match /^[a-z][a-zA-Z0-9_-]*$/");
        if (!p.isObject()) {
            errs.push_back(pa + ": must be an object");
            continue;
        }
        if (const auto* d = p.find("doc"); d && !d->isString()) {
            errs.push_back(pa + ": doc must be a string");
        }
        const auto* ty = p.find("type");
        if (ty && ty->isString() && ty->asString() == "number") {
            for (const auto& [k, _] : p.asObject()) {
                if (k != "type" && k != "min" && k != "max" && k != "default" && k != "doc") {
                    errs.push_back(pa + ": unknown field '" + k + "'");
                }
            }
            const auto* mn = p.find("min");
            const auto* mx = p.find("max");
            const auto* df = p.find("default");
            bool mnOk = mn && mn->isNumber() && std::isfinite(mn->asNumber());
            bool mxOk = mx && mx->isNumber() && std::isfinite(mx->asNumber());
            bool dfOk = df && df->isNumber() && std::isfinite(df->asNumber());
            if (!(mnOk && mxOk && mn->asNumber() <= mx->asNumber())) {
                errs.push_back(pa + ": needs finite min <= max");
            } else if (!(dfOk && df->asNumber() >= mn->asNumber() && df->asNumber() <= mx->asNumber())) {
                errs.push_back(pa + ": default must lie in [min, max]");
            } else {
                MacroParamDecl pd;
                pd.isConcept = false;
                pd.min = mn->asNumber();
                pd.max = mx->asNumber();
                pd.numDefault = df->asNumber();
                P[pname] = std::move(pd);
            }
        } else if (ty && ty->isString() && ty->asString() == "concept") {
            for (const auto& [k, _] : p.asObject()) {
                if (k != "type" && k != "kinds" && k != "default" && k != "doc") {
                    errs.push_back(pa + ": unknown field '" + k + "'");
                }
            }
            const auto* ks = p.find("kinds");
            std::vector<OgmrConceptKind> kinds;
            bool badKind = false;
            if (ks && ks->isArray()) {
                for (const auto& kv : ks->asArray()) {
                    if (!kv.isString()) { badKind = true; continue; }
                    auto pk = parseKind(kv.asString());
                    if (!pk) badKind = true;
                    else kinds.push_back(*pk);
                }
            }
            if (kinds.empty() || badKind) {
                errs.push_back(pa + ": kinds must be a non-empty subset of signal, modulation, scope");
            }
            const auto* df = p.find("default");
            std::optional<OgmrConceptKind> dk;
            if (df && df->isString()) {
                dk = scope.kindOf(qualifyRef(scope.lexId, df->asString()));
            }
            if (!dk || std::find(kinds.begin(), kinds.end(), *dk) == kinds.end()) {
                errs.push_back(pa + ": default must be a visible concept of one of its kinds");
            } else {
                MacroParamDecl pd;
                pd.isConcept = true;
                pd.kinds = std::move(kinds);
                pd.conceptDefault = qualifyRef(scope.lexId, df->asString());
                P[pname] = std::move(pd);
            }
        } else {
            errs.push_back(pa + ": type must be 'number' or 'concept'");
        }
    }
    if (!errs.empty()) return errs;

    auto checkNumeric = [&](const JsonValue& v, const std::string& where) {
        if (v.isNumber() && std::isfinite(v.asNumber())) return;
        if (isBinding(v)) {
            const std::string& pName = v.find("param")->asString();
            auto it = P.find(pName);
            if (it == P.end()) {
                errs.push_back(where + ": binds unknown parameter '" + pName + "'");
            } else if (it->second.isConcept) {
                errs.push_back(where + ": binds concept parameter '" + pName + "' where a number is expected");
            } else {
                const auto* sc = v.find("scale");
                const auto* off = v.find("offset");
                if ((sc && !(sc->isNumber() && std::isfinite(sc->asNumber()))) ||
                    (off && !(off->isNumber() && std::isfinite(off->asNumber())))) {
                    errs.push_back(where + ": scale and offset must be finite");
                }
            }
            return;
        }
        errs.push_back(where + ": must be a number or a number binding");
    };

    auto checkConcept = [&](const JsonValue& v, const std::vector<OgmrConceptKind>& kinds, const std::string& where) {
        if (v.isString()) {
            auto k = scope.kindOf(qualifyRef(scope.lexId, v.asString()));
            if (!k || std::find(kinds.begin(), kinds.end(), *k) == kinds.end()) {
                errs.push_back(where + ": '" + v.asString() + "' must be a visible " + joinKinds(kinds) + " concept");
            }
            return;
        }
        if (isBinding(v)) {
            const std::string& pName = v.find("param")->asString();
            auto it = P.find(pName);
            if (it == P.end()) {
                errs.push_back(where + ": binds unknown parameter '" + pName + "'");
            } else if (!it->second.isConcept) {
                errs.push_back(where + ": binds number parameter '" + pName + "' where a concept is expected");
            } else if (v.has("scale") || v.has("offset")) {
                errs.push_back(where + ": concept bindings take no scale or offset");
            } else {
                for (auto pk : it->second.kinds) {
                    if (std::find(kinds.begin(), kinds.end(), pk) == kinds.end()) {
                        errs.push_back(where + ": parameter '" + pName + "' allows " + joinKinds(it->second.kinds) +
                                       " but field takes " + joinKinds(kinds));
                        break;
                    }
                }
            }
            return;
        }
        errs.push_back(where + ": must be a concept or a concept binding");
    };

    auto checkCall = [&](const JsonValue& n, const std::string& where) {
        const auto* mRef = n.find("macro");
        std::string ref = (mRef && mRef->isString()) ? qualifyRef(scope.lexId, mRef->asString()) : std::string{};
        const MacroInfo* callee = ref.empty() ? nullptr : scope.callable(ref);
        if (!callee) {
            errs.push_back(where + ": macro '" + (mRef && mRef->isString() ? mRef->asString() : "") + "' is not callable here");
            return;
        }
        if (const auto* args = n.find("args"); args && args->isObject()) {
            for (const auto& [k, v] : args->asObject()) {
                const MacroParamDecl* cp = nullptr;
                for (const auto& [pn, pd] : callee->decl.params) {
                    if (pn == k) { cp = &pd; break; }
                }
                if (!cp) errs.push_back(where + ": unknown argument '" + k + "' for '" + ref + "'");
                else if (!cp->isConcept) checkNumeric(v, where + ".args." + k);
                else checkConcept(v, cp->kinds, where + ".args." + k);
            }
        }
        if (const auto* onset = n.find("onset")) checkNumeric(*onset, where + ".onset");
    };

    auto checkNode = [&](const JsonValue& n, const std::string& where) {
        if (!n.isObject()) {
            errs.push_back(where + ": must be a node object");
            return;
        }
        const auto* r = n.find("role");
        if (r && r->isString() && r->asString() == "macro") {
            checkCall(n, where);
            return;
        }
        if (r && r->isString() && r->asString() == "port") {
            errs.push_back(where + ": macros cannot contain ports (wiring between spells belongs to Magic)");
            return;
        }
        if (!r || !r->isString() || !isKnownNodeRole(r->asString())) {
            errs.push_back(where + ": role must be emit, modulate, propagate, gate or macro");
            return;
        }
        const std::string& role = r->asString();
        for (const auto& [k, v] : n.asObject()) {
            if (!isNonNumericField(k)) checkNumeric(v, where + "." + k);
        }
        auto checkChans = [&](const JsonValue* list, const std::vector<OgmrConceptKind>& kinds, const std::string& key) {
            if (!list || !list->isArray()) return;
            for (size_t i = 0; i < list->asArray().size(); ++i) {
                const auto& c = list->asArray()[i];
                const std::string w = where + "." + key + "[" + std::to_string(i) + "]";
                if (!c.isObject()) { errs.push_back(w + ": must be an object"); continue; }
                const JsonValue nullV(nullptr);
                checkConcept(c.find("concept") ? *c.find("concept") : nullV, kinds, w + ".concept");
                checkNumeric(c.find("weight") ? *c.find("weight") : nullV, w + ".weight");
                checkNumeric(c.find("value") ? *c.find("value") : nullV, w + ".value");
            }
        };
        if (role == "emit") {
            checkChans(n.find("channels"), {OGMR_CONCEPT_KIND_SIGNAL}, "channels");
            checkChans(n.find("aspects"), {OGMR_CONCEPT_KIND_MODULATION}, "aspects");
        } else if (role == "modulate") {
            checkChans(n.find("channels"), {OGMR_CONCEPT_KIND_MODULATION}, "channels");
        } else if (role == "propagate") {
            checkChans(n.find("modifiers"), {OGMR_CONCEPT_KIND_MODULATION}, "modifiers");
        } else if (role == "gate") {
            if (const auto* trig = n.find("trigger")) {
                if (!trig->isString() || (trig->asString() != "periodic" && trig->asString() != "sense")) {
                    errs.push_back(where + ".trigger: must be 'periodic' or 'sense'");
                }
            }
            if (const auto* sen = n.find("sensor"); sen && !sen->isNull()) {
                checkConcept(*sen, {OGMR_CONCEPT_KIND_SIGNAL}, where + ".sensor");
            }
            checkChans(n.find("aspects"), {OGMR_CONCEPT_KIND_MODULATION}, "aspects");
        }
        if (const auto* sc = n.find("scope")) {
            if (!sc->isObject()) {
                errs.push_back(where + ".scope: must be {concept, args}");
            } else {
                const JsonValue nullV(nullptr);
                checkConcept(sc->find("concept") ? *sc->find("concept") : nullV, {OGMR_CONCEPT_KIND_SCOPE}, where + ".scope.concept");
                if (const auto* sargs = sc->find("args"); sargs && sargs->isObject()) {
                    for (const auto& [ak, av] : sargs->asObject()) {
                        checkNumeric(av, where + ".scope.args." + ak);
                    }
                }
            }
        }
    };

    const auto* body = m.find("body");
    if (!body) {
        errs.push_back(at + " body: must be a node object");
        return errs;
    }

    if (isFlowFragment(*body)) {
        for (const auto& [k, _] : body->asObject()) {
            if (k != "nodes" && k != "entry" && k != "edges") {
                errs.push_back(at + " body: unknown field '" + k + "'");
            }
        }
        const auto& bNodes = body->find("nodes")->asArray();
        const size_t count = bNodes.size();
        if (count < 1) errs.push_back(at + " body: fragment must have at least 1 node");
        for (size_t i = 0; i < count; ++i) {
            checkNode(bNodes[i], at + " body.nodes[" + std::to_string(i) + "]");
        }
        if (const auto* ent = body->find("entry")) {
            if (!ent->isArray() || ent->asArray().size() != count) {
                errs.push_back(at + " body.entry: must have one weight per node");
            } else {
                for (size_t i = 0; i < count; ++i) {
                    checkNumeric(ent->asArray()[i], at + " body.entry[" + std::to_string(i) + "]");
                }
            }
        }
        if (const auto* edgs = body->find("edges")) {
            if (!edgs->isArray()) {
                errs.push_back(at + " body.edges: must be an array");
            } else {
                for (size_t i = 0; i < edgs->asArray().size(); ++i) {
                    const auto& e = edgs->asArray()[i];
                    const std::string w = at + " body.edges[" + std::to_string(i) + "]";
                    if (!e.isObject()) { errs.push_back(w + ": must be {from, event, to, weight}"); continue; }
                    const auto* ef = e.find("from");
                    const auto* et = e.find("to");
                    bool fromOk = ef && ef->isNumber() && isExactInt(ef->asNumber());
                    bool toOk = et && et->isNumber() && isExactInt(et->asNumber());
                    if (!fromOk || !toOk || ef->asNumber() < 0 || et->asNumber() >= static_cast<double>(count) ||
                        ef->asNumber() >= et->asNumber()) {
                        errs.push_back(w + ": edges must satisfy 0 <= from < to < " + std::to_string(count));
                    }
                    const auto* ev = e.find("event");
                    if (!ev || !ev->isString() || !parseFlowEvent(ev->asString())) {
                        errs.push_back(w + ".event: must be one of start, end, contact, expire");
                    }
                    const JsonValue nullV(nullptr);
                    checkNumeric(e.find("weight") ? *e.find("weight") : nullV, w + ".weight");
                }
            }
        }
    } else {
        checkNode(*body, at + " body");
    }

    if (errs.empty()) {
        int total = templateNodes(
            *body,
            [&](const std::string& ref) -> std::optional<int> {
                if (const auto* mi = scope.callable(ref)) return mi->nodes;
                return std::nullopt;
            },
            scope.lexId
        );
        if (total > static_cast<int>(kSpellNodes)) {
            errs.push_back(at + ": expands to " + std::to_string(total) +
                           " nodes; a spell has at most " + std::to_string(kSpellNodes));
        }
    }
    return errs;
}

std::optional<ExpandedFragment> expandMacroCall(
    const JsonValue& call,
    const MacroCallEnv& env,
    std::vector<std::string>* errors,
    const std::string& at
) {
    const auto* refVal = call.find("macro");
    const MacroInfo* m = nullptr;
    if (refVal && refVal->isString() && env.macros && env.macros->contains(refVal->asString()) && env.reg) {
        m = env.reg->macro(refVal->asString());
    }
    if (!m) {
        if (errors) {
            errors->push_back(at + ": macro '" + (refVal && refVal->isString() ? refVal->asString() : "") +
                              "' is not visible from this spell's lexicon");
        }
        return std::nullopt;
    }
    ArgMap bound = bindArgs(m->decl, call.find("args"), env, errors, at);
    JsonValue body = instantiateTemplate(m->decl.body, bound);
    const double extraOnset = finiteOrJson(call.find("onset"), 0.0);

    if (isFlowFragment(body)) {
        ExpandedFragment out;
        const auto& bNodes = body.find("nodes")->asArray();
        const auto* bEntry = body.find("entry");
        for (size_t i = 0; i < bNodes.size(); ++i) {
            double e = (bEntry && bEntry->isArray() && i < bEntry->asArray().size())
                ? finiteOrJson(&bEntry->asArray()[i], 0.0)
                : (i == 0 ? 1.0 : 0.0);
            JsonValue n = bNodes[i];
            if (extraOnset > 0.0 && e > 0.0 && n.isObject()) {
                double oldOnset = finiteOrJson(n.find("onset"), 0.0);
                n.set("onset", JsonValue(oldOnset + extraOnset));
            }
            out.nodes.push_back(std::move(n));
            out.entry.push_back(e);
        }
        if (const auto* bEdges = body.find("edges"); bEdges && bEdges->isArray()) {
            out.edges = bEdges->asArray();
        }
        return out;
    }
    if (body.isObject()) {
        ExpandedFragment out;
        JsonValue n = std::move(body);
        if (extraOnset > 0.0) {
            double oldOnset = finiteOrJson(n.find("onset"), 0.0);
            n.set("onset", JsonValue(oldOnset + extraOnset));
        }
        out.nodes.push_back(std::move(n));
        out.entry.push_back(1.0);
        return out;
    }
    return std::nullopt;
}

} // namespace ogmr::detail
