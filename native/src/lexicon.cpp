#include "lexicon.hpp"
#include "sha256.hpp"

#include <algorithm>
#include <limits>
#include <unordered_set>

namespace ogmr::detail {

namespace {

bool isValidLexiconKey(std::string_view k) {
    return k == "format" || k == "id" || k == "version" || k == "extends" ||
           k == "doc" || k == "ranges" || k == "concepts" || k == "macros";
}

bool isValidConceptKey(OgmrConceptKind kind, std::string_view k) {
    if (k == "kind" || k == "name" || k == "doc" || k == "meta") return true;
    if (kind == OGMR_CONCEPT_KIND_SIGNAL) {
        return k == "cost" || k == "signed" || k == "senseRange" || k == "refines" || k == "degrade";
    }
    if (kind == OGMR_CONCEPT_KIND_MODULATION) {
        return k == "cost" || k == "algebra" || k == "neutral" || k == "bounds" || k == "refines" || k == "degrade";
    }
    return k == "params" || k == "refines";
}

bool isValidRangeKey(std::string_view k) {
    return k == "min" || k == "max" || k == "default" || k == "log" || k == "doc";
}

std::optional<RangeKey> parseLexiconRangeKey(std::string_view k) {
    for (int i = 0; i < 6; ++i) {
        if (k == kLexiconRangeNames[i]) return static_cast<RangeKey>(i);
    }
    return std::nullopt;
}

void validateRangeJson(const JsonValue& r, const std::string& at, std::vector<std::string>& errs) {
    if (!r.isObject()) {
        errs.push_back(at + ": must be {min, max, default, log?, doc?}");
        return;
    }
    for (const auto& [k, _] : r.asObject()) {
        if (!isValidRangeKey(k)) errs.push_back(at + ": unknown field '" + k + "'");
    }
    const auto* mn = r.find("min");
    const auto* mx = r.find("max");
    const auto* df = r.find("default");
    const bool mnOk = mn && mn->isNumber() && std::isfinite(mn->asNumber());
    const bool mxOk = mx && mx->isNumber() && std::isfinite(mx->asNumber());
    const bool dfOk = df && df->isNumber() && std::isfinite(df->asNumber());
    if (!(mnOk && mxOk && mn->asNumber() < mx->asNumber())) {
        errs.push_back(at + ": needs finite min < max");
    } else if (!(dfOk && df->asNumber() >= mn->asNumber() && df->asNumber() <= mx->asNumber())) {
        errs.push_back(at + ": default must lie in [min, max]");
    }
    if (const auto* lg = r.find("log")) {
        if (!lg->isBool()) errs.push_back(at + ": log must be boolean");
        else if (lg->asBool() && mnOk && !(mn->asNumber() > 0.0)) errs.push_back(at + ": log range requires min > 0");
    }
    if (const auto* dc = r.find("doc"); dc && !dc->isString()) {
        errs.push_back(at + ": doc must be a string");
    }
}

void validateDegradeTargets(
    const JsonValue::Array& list,
    const std::string& at,
    OgmrConceptKind srcKind,
    const std::string& targetLexId,
    const std::function<std::optional<OgmrConceptKind>(const std::string&)>& resolveKind,
    std::vector<std::string>& errs,
    const std::string& label,
    const std::string& sumNote
) {
    double sum = 0.0;
    for (const auto& d : list) {
        const auto* to = d.find("to");
        const auto* wt = d.find("weight");
        if (!d.isObject() || !to || !to->isString() || !wt || !wt->isNumber() || !std::isfinite(wt->asNumber())) {
            errs.push_back(at + ": " + label + " must be {to, weight, sign?}");
            continue;
        }
        for (const auto& [k, _] : d.asObject()) {
            if (k != "to" && k != "weight" && k != "sign") {
                errs.push_back(at + ": unknown " + label + " field '" + k + "'");
            }
        }
        const double w = wt->asNumber();
        if (w < 0.0 || w > 1.0) errs.push_back(at + ": weight " + std::to_string(w) + " outside [0,1]");
        if (const auto* sg = d.find("sign")) {
            if (!sg->isNumber() || (sg->asNumber() != 1.0 && sg->asNumber() != -1.0)) {
                errs.push_back(at + ": sign must be 1 or -1");
            }
        }
        sum += w;
        const std::string dst = qualifyRef(targetLexId, to->asString());
        auto dk = resolveKind(dst);
        if (!dk) {
            errs.push_back(at + ": target '" + dst + "' is not visible from '" + targetLexId + "'");
        } else if (*dk != srcKind) {
            errs.push_back(at + ": target '" + dst + "' (" + std::string(kindName(*dk)) +
                           ") incompatible with " + std::string(kindName(srcKind)));
        }
    }
    if (sum > 1.0 + kWeightEps) {
        errs.push_back(at + ": weights sum to " + std::to_string(sum) + " > 1 (" + sumNote + ")");
    }
}

Range parseRange(const JsonValue& r) {
    Range out;
    out.min = finiteOrJson(r.find("min"), 0.0);
    out.max = finiteOrJson(r.find("max"), 1.0);
    out.def = finiteOrJson(r.find("default"), out.min);
    if (const auto* lg = r.find("log"); lg && lg->isBool() && lg->asBool()) out.log = true;
    if (const auto* dc = r.find("doc"); dc && dc->isString() && !dc->asString().empty()) out.doc = dc->asString();
    return out;
}

JsonValue rangeToJson(const Range& r) {
    JsonValue o = JsonValue::makeObject();
    o.set("min", JsonValue(r.min));
    o.set("max", JsonValue(r.max));
    o.set("default", JsonValue(r.def));
    if (r.log) o.set("log", JsonValue(true));
    if (!r.doc.empty()) o.set("doc", JsonValue(r.doc));
    return o;
}

} // namespace

const LexiconData* LexiconRegistryCore::get(std::string_view id) const noexcept {
    auto it = lexicons_.find(id);
    return it == lexicons_.end() ? nullptr : &it->second;
}

const std::string* LexiconRegistryCore::hashHex(std::string_view id) const noexcept {
    auto it = hashHex_.find(id);
    return it == hashHex_.end() ? nullptr : &it->second;
}

const OgmrHash* LexiconRegistryCore::hashBytes(std::string_view id) const noexcept {
    auto it = hashBytes_.find(id);
    return it == hashBytes_.end() ? nullptr : &it->second;
}

const ResolvedConcept* LexiconRegistryCore::conceptByRef(std::string_view ref) const noexcept {
    auto it = refToId_.find(ref);
    if (it == refToId_.end()) return nullptr;
    return &conceptsById_[it->second];
}

const ResolvedConcept* LexiconRegistryCore::conceptById(OgmrConceptId id) const noexcept {
    if (id >= conceptsById_.size()) return nullptr;
    return &conceptsById_[id];
}

OgmrConceptId LexiconRegistryCore::findConceptId(std::string_view ref) const noexcept {
    auto it = refToId_.find(ref);
    return it == refToId_.end() ? OGMR_CONCEPT_ID_INVALID : it->second;
}

const ConceptDecl* LexiconRegistryCore::flux(const std::string& ref) const noexcept {
    const auto* rc = conceptByRef(ref);
    if (!rc || rc->decl.kind == OGMR_CONCEPT_KIND_SCOPE) return nullptr;
    return &rc->decl;
}

std::optional<OgmrConceptKind> LexiconRegistryCore::kindOf(const std::string& ref) const noexcept {
    const auto* rc = conceptByRef(ref);
    return rc ? std::optional<OgmrConceptKind>(rc->decl.kind) : std::nullopt;
}

double LexiconRegistryCore::costOf(const std::string& ref) const noexcept {
    const auto* f = flux(ref);
    return f ? f->cost : std::numeric_limits<double>::quiet_NaN();
}

const std::vector<std::vector<Degrade>>& LexiconRegistryCore::bridgeTargets(const std::string& ref) const noexcept {
    static const std::vector<std::vector<Degrade>> kEmpty;
    auto it = bridgeMaps_.find(ref);
    return it == bridgeMaps_.end() ? kEmpty : it->second;
}

const MacroInfo* LexiconRegistryCore::macro(const std::string& ref) const noexcept {
    auto it = macroMap_.find(ref);
    return it == macroMap_.end() ? nullptr : &it->second;
}

std::vector<std::string> LexiconRegistryCore::lineage(const std::string& id) const {
    std::vector<std::string> out;
    std::unordered_set<std::string> seen;
    std::function<void(const std::string&)> walk = [&](const std::string& x) {
        if (seen.contains(x)) return;
        auto it = lexicons_.find(x);
        if (it == lexicons_.end()) return;
        seen.insert(x);
        for (const auto& p : it->second.extends) walk(p);
        out.push_back(x);
    };
    walk(id);
    return out;
}

std::vector<std::string> LexiconRegistryCore::visible(const std::string& id) const {
    std::vector<std::string> out;
    for (const auto& l : lineage(id)) {
        const auto& lex = lexicons_.at(l);
        for (const auto& c : lex.concepts) {
            out.push_back(l + ":" + c.name);
        }
    }
    return out;
}

std::vector<std::string> LexiconRegistryCore::visibleMacros(const std::string& id) const {
    std::vector<std::string> out;
    for (const auto& l : lineage(id)) {
        const auto& lex = lexicons_.at(l);
        for (const auto& m : lex.macros) {
            out.push_back(l + ":" + m.name);
        }
    }
    return out;
}

RangeTable LexiconRegistryCore::rangesOf(const std::string& id) const {
    RangeTable out = defaultRangeTable();
    for (const auto& l : lineage(id)) {
        const auto& lex = lexicons_.at(l);
        for (int i = 0; i < 6; ++i) {
            if (lex.ranges[i].has_value()) out[i] = *lex.ranges[i];
        }
    }
    return out;
}

Range LexiconRegistryCore::thresholdRange(const std::string& lexicon, const std::string& sensor) const {
    if (!sensor.empty()) {
        if (const auto* rc = conceptByRef(sensor)) {
            if (rc->decl.kind == OGMR_CONCEPT_KIND_SIGNAL && rc->decl.senseRange.has_value()) {
                return *rc->decl.senseRange;
            }
        }
        for (const auto& anc : refinesChain(sensor)) {
            if (const auto* rc = conceptByRef(anc.ref)) {
                if (rc->decl.kind == OGMR_CONCEPT_KIND_SIGNAL && rc->decl.senseRange.has_value()) {
                    return *rc->decl.senseRange;
                }
            }
        }
    }
    return rangesOf(lexicon)[static_cast<size_t>(RangeKey::Threshold)];
}

std::vector<std::pair<std::string, Range>> LexiconRegistryCore::scopeParams(const std::string& ref) const {
    const auto* rc = conceptByRef(ref);
    if (!rc || rc->decl.kind != OGMR_CONCEPT_KIND_SCOPE) return {};
    std::vector<const ConceptDecl*> chain;
    std::unordered_set<std::string> seen;
    std::string cur = ref;
    while (!cur.empty() && !seen.contains(cur)) {
        seen.insert(cur);
        const auto* c = conceptByRef(cur);
        if (!c || c->decl.kind != OGMR_CONCEPT_KIND_SCOPE) break;
        chain.push_back(&c->decl);
        cur = c->decl.refines ? c->decl.refines->parent : std::string{};
    }
    std::reverse(chain.begin(), chain.end());
    std::vector<std::pair<std::string, Range>> out;
    for (const auto* sc : chain) {
        for (const auto& kv : sc->params) out.push_back(kv);
    }
    return out;
}

std::vector<RefinesAncestor> LexiconRegistryCore::refinesChain(const std::string& ref) const {
    std::vector<RefinesAncestor> out;
    std::unordered_set<std::string> seen;
    seen.insert(ref);
    const auto* cur = conceptByRef(ref);
    int sign = 1;
    while (cur && cur->decl.refines.has_value()) {
        const std::string& next = cur->decl.refines->parent;
        const int stepSign = (cur->decl.kind != OGMR_CONCEPT_KIND_SCOPE && cur->decl.refines->sign == -1) ? -1 : 1;
        sign *= stepSign;
        if (seen.contains(next)) break;
        seen.insert(next);
        out.push_back({next, sign});
        cur = conceptByRef(next);
    }
    return out;
}

void LexiconRegistryCore::registerNormalized(LexiconData lex, const JsonValue& normalizedJson) {
    const std::string id = lex.id;
    const OgmrHash h = contentHash(normalizedJson);
    hashBytes_[id] = h;
    hashHex_[id] = hashToHex(h);

    for (const auto& c : lex.concepts) {
        const std::string ref = id + ":" + c.name;
        auto it = refToId_.find(ref);
        if (it != refToId_.end()) {
            conceptsById_[it->second].decl = c;
        } else {
            OgmrConceptId cid = static_cast<OgmrConceptId>(conceptsById_.size());
            refToId_[ref] = cid;
            conceptsById_.push_back(ResolvedConcept{cid, ref, id, c});
        }
    }
    for (const auto& m : lex.macros) {
        const std::string ref = id + ":" + m.name;
        int ncnt = templateNodes(
            m.body,
            [&](const std::string& r) -> std::optional<int> {
                auto it = macroMap_.find(r);
                return it == macroMap_.end() ? std::nullopt : std::optional<int>(it->second.nodes);
            },
            id
        );
        macroMap_[ref] = MacroInfo{ref, id, m, ncnt};
    }
    lexicons_[id] = std::move(lex);
}

LexiconRegistryCore LexiconRegistryCore::scratchWith(
    const std::vector<std::string>& exts,
    const LexiconData& lex,
    const JsonValue& normJson
) const {
    LexiconRegistryCore tmp;
    std::unordered_set<std::string> added;
    for (const auto& p : exts) {
        for (const auto& id : lineage(p)) {
            if (added.contains(id)) continue;
            added.insert(id);
            auto it = lexicons_.find(id);
            if (it != lexicons_.end()) {
                JsonValue nj = it->second.rawJson ? *it->second.rawJson : JsonValue::makeObject();
                tmp.registerNormalized(it->second, nj);
            }
        }
    }
    tmp.registerNormalized(lex, normJson);
    return tmp;
}

bool LexiconRegistryCore::addJson(const JsonValue& input, std::vector<std::string>& errors) {
    auto errs = validateLexiconJson(input, *this);
    if (!errs.empty()) {
        errors.insert(errors.end(), errs.begin(), errs.end());
        return false;
    }
    auto [normLex, normJson] = normalizeLexiconJson(input);
    normLex.rawJson = normJson;
    registerNormalized(std::move(normLex), normJson);
    return true;
}

bool LexiconRegistryCore::addBridgeJson(const JsonValue& input, std::vector<std::string>& errors) {
    auto errs = validateBridgeJson(input, *this);
    if (!errs.empty()) {
        errors.insert(errors.end(), errs.begin(), errs.end());
        return false;
    }
    BridgeData b;
    b.id = input.find("id")->asString();
    b.from = input.find("from")->asString();
    b.to = input.find("to")->asString();
    for (const auto& m : input.find("map")->asArray()) {
        BridgeMapEntry e;
        e.from = qualifyRef(b.from, m.find("from")->asString());
        for (const auto& d : m.find("to")->asArray()) {
            int s = 1;
            if (const auto* sg = d.find("sign"); sg && sg->isNumber() && sg->asNumber() < 0) s = -1;
            e.to.push_back(Degrade{qualifyRef(b.to, d.find("to")->asString()), d.find("weight")->asNumber(), s});
        }
        bridgeMaps_[e.from].push_back(e.to);
        b.map.push_back(std::move(e));
    }
    bridgeList_.push_back(std::move(b));
    return true;
}

std::pair<LexiconData, JsonValue> normalizeLexiconJson(const JsonValue& lex) {
    LexiconData out;
    out.id = lex.find("id")->asString();
    out.version = lex.find("version")->asString();
    if (const auto* exts = lex.find("extends"); exts && exts->isArray()) {
        for (const auto& e : exts->asArray()) {
            if (e.isString()) out.extends.push_back(e.asString());
        }
    }
    if (const auto* doc = lex.find("doc"); doc && doc->isString() && !doc->asString().empty()) {
        out.doc = doc->asString();
    }
    if (const auto* rs = lex.find("ranges"); rs && rs->isObject()) {
        for (const auto& [k, v] : rs->asObject()) {
            if (auto rk = parseLexiconRangeKey(k)) {
                out.ranges[static_cast<size_t>(*rk)] = parseRange(v);
            }
        }
    }

    JsonValue jLex = JsonValue::makeObject();
    jLex.set("format", JsonValue(std::string(kLexiconFormat)));
    jLex.set("id", JsonValue(out.id));
    jLex.set("version", JsonValue(out.version));
    if (!out.extends.empty()) {
        JsonValue::Array a;
        for (const auto& e : out.extends) a.emplace_back(e);
        jLex.set("extends", JsonValue(std::move(a)));
    }
    if (!out.doc.empty()) jLex.set("doc", JsonValue(out.doc));

    JsonValue jRanges = JsonValue::makeObject();
    for (int i = 0; i < 6; ++i) {
        if (out.ranges[i].has_value()) {
            jRanges.set(std::string(kLexiconRangeNames[i]), rangeToJson(*out.ranges[i]));
        }
    }
    if (!jRanges.asObject().empty()) jLex.set("ranges", std::move(jRanges));

    JsonValue::Array jConcepts;
    for (const auto& c : lex.find("concepts")->asArray()) {
        ConceptDecl cd;
        cd.kind = *parseKind(c.find("kind")->asString());
        cd.name = c.find("name")->asString();
        if (const auto* d = c.find("doc"); d && d->isString() && !d->asString().empty()) cd.doc = d->asString();
        if (const auto* mt = c.find("meta"); mt && mt->isObject() && !mt->asObject().empty()) cd.meta = *mt;

        JsonValue jc = JsonValue::makeObject();
        jc.set("kind", JsonValue(std::string(kindName(cd.kind))));
        jc.set("name", JsonValue(cd.name));
        if (!cd.doc.empty()) jc.set("doc", JsonValue(cd.doc));
        if (cd.meta.has_value()) jc.set("meta", *cd.meta);

        if (cd.kind == OGMR_CONCEPT_KIND_SCOPE) {
            if (const auto* ps = c.find("params"); ps && ps->isObject() && !ps->asObject().empty()) {
                JsonValue jp = JsonValue::makeObject();
                for (const auto& [pk, pv] : ps->asObject()) {
                    Range r = parseRange(pv);
                    cd.params.emplace_back(pk, r);
                    jp.set(pk, rangeToJson(r));
                }
                jc.set("params", std::move(jp));
            }
            if (const auto* rf = c.find("refines"); rf && rf->isObject()) {
                std::string parent = qualifyRef(out.id, rf->find("parent")->asString());
                cd.refines = Refines{parent, 1};
                JsonValue jr = JsonValue::makeObject();
                jr.set("parent", JsonValue(parent));
                jc.set("refines", std::move(jr));
            }
        } else {
            cd.cost = c.find("cost")->asNumber();
            jc.set("cost", JsonValue(cd.cost));
            if (cd.kind == OGMR_CONCEPT_KIND_SIGNAL) {
                if (const auto* sg = c.find("signed"); sg && sg->isBool() && sg->asBool()) {
                    cd.isSigned = true;
                    jc.set("signed", JsonValue(true));
                }
                if (const auto* sr = c.find("senseRange"); sr && sr->isObject()) {
                    cd.senseRange = parseRange(*sr);
                    jc.set("senseRange", rangeToJson(*cd.senseRange));
                }
            } else {
                cd.algebra = c.find("algebra")->asString() == "offset"
                    ? OGMR_ALGEBRA_OFFSET
                    : OGMR_ALGEBRA_MULTIPLICATIVE;
                cd.neutral = c.find("neutral")->asNumber();
                const auto& b = c.find("bounds")->asArray();
                cd.bounds = {b[0].asNumber(), b[1].asNumber()};
                jc.set("algebra", JsonValue(cd.algebra == OGMR_ALGEBRA_OFFSET ? "offset" : "multiplicative"));
                jc.set("neutral", JsonValue(cd.neutral));
                JsonValue::Array jb;
                jb.emplace_back(cd.bounds[0]);
                jb.emplace_back(cd.bounds[1]);
                jc.set("bounds", JsonValue(std::move(jb)));
            }
            if (const auto* rf = c.find("refines"); rf && rf->isObject()) {
                std::string parent = qualifyRef(out.id, rf->find("parent")->asString());
                int s = 1;
                if (const auto* sg = rf->find("sign"); sg && sg->isNumber() && sg->asNumber() < 0) s = -1;
                cd.refines = Refines{parent, s};
                JsonValue jr = JsonValue::makeObject();
                jr.set("parent", JsonValue(parent));
                jr.set("sign", JsonValue(s));
                jc.set("refines", std::move(jr));
            }
            if (const auto* dg = c.find("degrade"); dg && dg->isArray() && !dg->asArray().empty()) {
                JsonValue::Array jdg;
                for (const auto& d : dg->asArray()) {
                    std::string to = qualifyRef(out.id, d.find("to")->asString());
                    double w = d.find("weight")->asNumber();
                    int s = 1;
                    if (const auto* sg = d.find("sign"); sg && sg->isNumber() && sg->asNumber() < 0) s = -1;
                    cd.degrade.push_back(Degrade{to, w, s});
                    JsonValue je = JsonValue::makeObject();
                    je.set("to", JsonValue(to));
                    je.set("weight", JsonValue(w));
                    je.set("sign", JsonValue(s));
                    jdg.push_back(std::move(je));
                }
                jc.set("degrade", JsonValue(std::move(jdg)));
            }
        }
        out.concepts.push_back(std::move(cd));
        jConcepts.push_back(std::move(jc));
    }
    jLex.set("concepts", JsonValue(std::move(jConcepts)));

    if (const auto* ms = lex.find("macros"); ms && ms->isArray() && !ms->asArray().empty()) {
        JsonValue::Array jMacros;
        for (const auto& m : ms->asArray()) {
            auto parsed = parseMacroDecl(m);
            if (!parsed) continue;
            // Qualify concept param defaults and template body
            JsonValue jm = m;
            JsonValue jParams = JsonValue::makeObject();
            for (auto& [pk, pd] : parsed->params) {
                const JsonValue* origP = m.find("params")->find(pk);
                JsonValue jp = origP ? *origP : JsonValue::makeObject();
                if (pd.isConcept) {
                    pd.conceptDefault = qualifyRef(out.id, pd.conceptDefault);
                    jp.set("default", JsonValue(pd.conceptDefault));
                }
                jParams.set(pk, std::move(jp));
            }
            parsed->body = qualifyTemplate(out.id, parsed->body);
            jm.set("params", std::move(jParams));
            jm.set("body", parsed->body);
            out.macros.push_back(std::move(*parsed));
            jMacros.push_back(std::move(jm));
        }
        if (!jMacros.empty()) jLex.set("macros", JsonValue(std::move(jMacros)));
    }

    return {std::move(out), std::move(jLex)};
}

std::vector<std::string> validateLexiconJson(const JsonValue& lex, const LexiconRegistryCore& reg) {
    std::vector<std::string> errs;
    if (!lex.isObject()) return {"lexicon must be an object"};
    for (const auto& [k, _] : lex.asObject()) {
        if (!isValidLexiconKey(k)) errs.push_back("lexicon: unknown field '" + k + "'");
    }
    const auto* fmt = lex.find("format");
    if (!fmt || !fmt->isString() || fmt->asString() != kLexiconFormat) {
        errs.push_back("format must be '" + std::string(kLexiconFormat) + "'");
    }
    const auto* idVal = lex.find("id");
    std::string lexId;
    if (!idVal || !idVal->isString() || !matchIdRe(idVal->asString())) {
        errs.push_back("id must match /^[a-z][a-z0-9_.-]*$/");
    } else {
        lexId = idVal->asString();
        if (reg.has(lexId)) errs.push_back("lexicon '" + lexId + "' is already registered");
    }
    const auto* ver = lex.find("version");
    if (!ver || !ver->isString() || ver->asString().empty()) {
        errs.push_back("version must be a non-empty string");
    }
    if (const auto* doc = lex.find("doc"); doc && !doc->isString()) {
        errs.push_back("doc must be a string");
    }

    std::vector<std::string> exts;
    if (const auto* extVal = lex.find("extends")) {
        if (!extVal->isArray()) {
            errs.push_back("extends must be an array of lexicon ids");
        } else {
            std::unordered_set<std::string> seenExts;
            for (const auto& p : extVal->asArray()) {
                if (!p.isString() || !reg.has(p.asString())) {
                    errs.push_back("extended lexicon '" + (p.isString() ? p.asString() : "") + "' is not registered (R9)");
                } else if (seenExts.contains(p.asString())) {
                    errs.push_back("duplicate extended lexicon '" + p.asString() + "'");
                } else {
                    seenExts.insert(p.asString());
                    exts.push_back(p.asString());
                }
                if (p.isString() && p.asString() == lexId) {
                    errs.push_back("lexicon cannot extend itself (R9)");
                }
            }
        }
    }

    if (const auto* rs = lex.find("ranges")) {
        if (!rs->isObject()) {
            errs.push_back("ranges must be an object");
        } else {
            for (const auto& [k, v] : rs->asObject()) {
                if (!parseLexiconRangeKey(k)) {
                    errs.push_back("ranges." + k + ": unknown range key");
                } else {
                    validateRangeJson(v, "ranges." + k, errs);
                }
            }
        }
    }

    const auto* concepts = lex.find("concepts");
    if (!concepts || !concepts->isArray()) {
        errs.push_back("concepts must be an array");
        return errs;
    }
    if (const auto* ms = lex.find("macros"); ms && !ms->isArray()) {
        errs.push_back("macros must be an array");
    }
    if (!errs.empty()) return errs;

    std::unordered_map<std::string, OgmrConceptKind> visible;
    for (const auto& p : exts) {
        for (const auto& r : reg.visible(p)) {
            if (auto k = reg.kindOf(r)) visible[r] = *k;
        }
    }

    std::unordered_map<std::string, const JsonValue*> own;
    std::vector<std::string> ownOrder;
    const auto& cArr = concepts->asArray();
    for (size_t i = 0; i < cArr.size(); ++i) {
        const auto& c = cArr[i];
        const std::string at = "concepts[" + std::to_string(i) + "]";
        if (!c.isObject()) {
            errs.push_back(at + " must be an object");
            continue;
        }
        const auto* nm = c.find("name");
        const std::string cname = (nm && nm->isString()) ? nm->asString() : std::string{};
        if (!nm || !nm->isString() || !matchNameRe(cname)) {
            errs.push_back(at + ": name '" + cname + "' invalid");
        }
        const auto* kv = c.find("kind");
        auto kind = (kv && kv->isString()) ? parseKind(kv->asString()) : std::nullopt;
        if (!kind) {
            errs.push_back(at + ": unknown kind (R1)");
            continue;
        }
        for (const auto& [k, _] : c.asObject()) {
            if (!isValidConceptKey(*kind, k)) {
                errs.push_back(at + " (" + cname + "): unknown field '" + k + "'");
            }
        }
        if (const auto* d = c.find("doc"); d && !d->isString()) errs.push_back(at + " (" + cname + "): doc must be a string");
        if (const auto* m = c.find("meta"); m && !m->isObject()) errs.push_back(at + " (" + cname + "): meta must be an object");
        const std::string ref = lexId + ":" + cname;
        if (own.contains(ref)) errs.push_back(at + ": duplicate concept name '" + cname + "'");
        own[ref] = &c;
        ownOrder.push_back(ref);
        visible[ref] = *kind;
    }

    for (const auto& ref : ownOrder) {
        const auto& c = *own.at(ref);
        const std::string at = "concept '" + ref + "'";
        auto kind = *parseKind(c.find("kind")->asString());
        if (kind == OGMR_CONCEPT_KIND_SCOPE) {
            if (const auto* ps = c.find("params")) {
                if (!ps->isObject()) {
                    errs.push_back(at + ": params must be an object");
                } else {
                    for (const auto& [k, p] : ps->asObject()) {
                        if (!matchParamRe(k)) errs.push_back(at + ".params." + k + ": invalid parameter name");
                        validateRangeJson(p, at + ".params." + k, errs);
                    }
                }
            }
            if (const auto* rf = c.find("refines")) {
                const auto* par = rf->find("parent");
                if (!rf->isObject() || !par || !par->isString()) {
                    errs.push_back(at + ": refines must be {parent}");
                } else {
                    for (const auto& [k, _] : rf->asObject()) {
                        if (k != "parent") errs.push_back(at + ".refines: unknown field '" + k + "'");
                    }
                    const std::string target = qualifyRef(lexId, par->asString());
                    auto it = visible.find(target);
                    if (it == visible.end()) errs.push_back(at + ": refines target '" + target + "' is not visible");
                    else if (it->second != OGMR_CONCEPT_KIND_SCOPE) errs.push_back(at + ": scope refines target '" + target + "' must be a scope");
                }
            }
            continue;
        }

        const auto* cost = c.find("cost");
        if (!cost || !cost->isNumber() || !std::isfinite(cost->asNumber()) || cost->asNumber() <= 0.0) {
            errs.push_back(at + ": cost must be finite and > 0 (R5)");
        }
        if (kind == OGMR_CONCEPT_KIND_SIGNAL) {
            if (const auto* sg = c.find("signed"); sg && !sg->isBool()) errs.push_back(at + ": signed must be boolean");
            if (const auto* sr = c.find("senseRange")) validateRangeJson(*sr, at + ".senseRange", errs);
        } else {
            const auto* alg = c.find("algebra");
            bool isMul = alg && alg->isString() && alg->asString() == "multiplicative";
            bool isOff = alg && alg->isString() && alg->asString() == "offset";
            if (!isMul && !isOff) errs.push_back(at + ": modulation algebra must be multiplicative|offset (R3)");
            const auto* b = c.find("bounds");
            const auto* neu = c.find("neutral");
            bool boundsOk = b && b->isArray() && b->asArray().size() == 2 &&
                            b->asArray()[0].isNumber() && std::isfinite(b->asArray()[0].asNumber()) &&
                            b->asArray()[1].isNumber() && std::isfinite(b->asArray()[1].asNumber()) &&
                            neu && neu->isNumber() && std::isfinite(neu->asNumber()) &&
                            b->asArray()[0].asNumber() <= neu->asNumber() &&
                            neu->asNumber() <= b->asArray()[1].asNumber();
            if (!boundsOk) {
                errs.push_back(at + ": modulation needs bounds [lo, hi] with lo <= neutral <= hi (R3)");
            } else if (isMul && (b->asArray()[0].asNumber() <= 0.0 || neu->asNumber() <= 0.0)) {
                errs.push_back(at + ": multiplicative modulation needs positive bounds and neutral");
            }
        }

        if (const auto* rf = c.find("refines")) {
            const auto* par = rf->find("parent");
            if (!rf->isObject() || !par || !par->isString()) {
                errs.push_back(at + ": refines must be {parent, sign?}");
            } else {
                for (const auto& [k, _] : rf->asObject()) {
                    if (k != "parent" && k != "sign") errs.push_back(at + ".refines: unknown field '" + k + "'");
                }
                const std::string target = qualifyRef(lexId, par->asString());
                auto it = visible.find(target);
                if (it == visible.end()) errs.push_back(at + ": refines target '" + target + "' is not visible");
                else if (it->second != kind) errs.push_back(at + ": refines target '" + target + "' must be the same kind");
                if (const auto* sg = rf->find("sign")) {
                    if (!sg->isNumber() || (sg->asNumber() != 1.0 && sg->asNumber() != -1.0)) {
                        errs.push_back(at + ": refines sign must be 1 or -1");
                    }
                }
            }
        }
        if (const auto* dg = c.find("degrade")) {
            if (!dg->isArray()) {
                errs.push_back(at + ": degrade must be an array");
            } else {
                validateDegradeTargets(
                    dg->asArray(),
                    at,
                    kind,
                    lexId,
                    [&](const std::string& r) -> std::optional<OgmrConceptKind> {
                        auto it = visible.find(r);
                        return it == visible.end() ? std::nullopt : std::optional<OgmrConceptKind>(it->second);
                    },
                    errs,
                    "degrade entry",
                    "R6"
                );
            }
        }
    }

    // R6: acyclicity of refines/degrade among own concepts
    std::unordered_map<std::string, int> state;
    std::function<bool(const std::string&)> dfs = [&](const std::string& u) -> bool {
        state[u] = 1;
        auto it = own.find(u);
        if (it != own.end()) {
            const auto& c = *it->second;
            auto checkEdge = [&](const std::string& v) -> bool {
                if (!own.contains(v)) return false;
                auto st = state.find(v);
                if (st != state.end() && st->second == 1) return true;
                if (st == state.end() && dfs(v)) return true;
                return false;
            };
            if (const auto* rf = c.find("refines"); rf && rf->isObject()) {
                if (const auto* par = rf->find("parent"); par && par->isString()) {
                    if (checkEdge(qualifyRef(lexId, par->asString()))) return true;
                }
            }
            if (const auto* dg = c.find("degrade"); dg && dg->isArray()) {
                for (const auto& d : dg->asArray()) {
                    if (d.isObject()) {
                        if (const auto* to = d.find("to"); to && to->isString()) {
                            if (checkEdge(qualifyRef(lexId, to->asString()))) return true;
                        }
                    }
                }
            }
        }
        state[u] = 2;
        return false;
    };
    for (const auto& r : ownOrder) {
        if (!state.contains(r) && dfs(r)) {
            errs.push_back("lexicon '" + lexId + "': cycle in refines/degrade relations (R6)");
        }
    }

    // Scope inherited parameter counts & name collisions
    if (errs.empty()) {
        std::function<std::vector<std::string>(const std::string&)> collectScopeParams =
            [&](const std::string& ref) -> std::vector<std::string> {
                auto it = own.find(ref);
                if (it == own.end()) {
                    std::vector<std::string> ps;
                    for (const auto& [k, _] : reg.scopeParams(ref)) ps.push_back(k);
                    return ps;
                }
                const auto& c = *it->second;
                std::vector<std::string> parent;
                if (const auto* rf = c.find("refines"); rf && rf->isObject()) {
                    if (const auto* p = rf->find("parent"); p && p->isString()) {
                        parent = collectScopeParams(qualifyRef(lexId, p->asString()));
                    }
                }
                std::vector<std::string> out = parent;
                if (const auto* ps = c.find("params"); ps && ps->isObject()) {
                    for (const auto& [k, _] : ps->asObject()) {
                        if (std::find(parent.begin(), parent.end(), k) != parent.end()) {
                            errs.push_back("concept '" + ref + "': parameter '" + k + "' already declared by ancestor scope");
                        }
                        out.push_back(k);
                    }
                }
                return out;
            };
        for (const auto& ref : ownOrder) {
            const auto& c = *own.at(ref);
            if (*parseKind(c.find("kind")->asString()) != OGMR_CONCEPT_KIND_SCOPE) continue;
            auto all = collectScopeParams(ref);
            if (all.size() > static_cast<size_t>(kScopeParams)) {
                errs.push_back("concept '" + ref + "': " + std::to_string(all.size()) +
                               " total parameters (including inherited) exceed limit " + std::to_string(kScopeParams));
            }
        }
    }

    // R8: macros
    if (const auto* ms = lex.find("macros"); ms && ms->isArray() && !ms->asArray().empty() && errs.empty()) {
        std::unordered_map<std::string, MacroInfo> callable;
        for (const auto& p : exts) {
            for (const auto& r : reg.visibleMacros(p)) {
                if (const auto* mi = reg.macro(r)) callable[r] = *mi;
            }
        }
        std::unordered_set<std::string> seenMacros;
        for (const auto& m : ms->asArray()) {
            if (m.isObject()) {
                for (const auto& [k, _] : m.asObject()) {
                    if (k != "name" && k != "doc" && k != "params" && k != "body") {
                        errs.push_back("macro: unknown field '" + k + "'");
                    }
                }
                if (const auto* mn = m.find("name"); mn && mn->isString()) {
                    if (own.contains(lexId + ":" + mn->asString())) {
                        errs.push_back("macro '" + mn->asString() + "': name collides with a concept in '" + lexId + "'");
                    }
                    if (seenMacros.contains(mn->asString())) {
                        errs.push_back("duplicate macro name '" + mn->asString() + "'");
                    }
                    seenMacros.insert(mn->asString());
                }
            }
            MacroValidationScope sc;
            sc.lexId = lexId;
            sc.kindOf = [&](const std::string& r) -> std::optional<OgmrConceptKind> {
                auto it = visible.find(r);
                return it == visible.end() ? std::nullopt : std::optional<OgmrConceptKind>(it->second);
            };
            sc.callable = [&](const std::string& r) -> const MacroInfo* {
                auto it = callable.find(r);
                return it == callable.end() ? nullptr : &it->second;
            };
            auto me = validateMacroJson(m, sc);
            errs.insert(errs.end(), me.begin(), me.end());
            if (me.empty() && m.isObject()) {
                if (auto decl = parseMacroDecl(m)) {
                    const std::string ref = lexId + ":" + decl->name;
                    int ncnt = templateNodes(
                        decl->body,
                        [&](const std::string& r) -> std::optional<int> {
                            auto it = callable.find(r);
                            return it == callable.end() ? std::nullopt : std::optional<int>(it->second.nodes);
                        },
                        lexId
                    );
                    callable[ref] = MacroInfo{ref, lexId, std::move(*decl), ncnt};
                }
            }
        }
        if (errs.empty()) {
            auto [normLex, normJson] = normalizeLexiconJson(lex);
            normLex.rawJson = normJson;
            LexiconRegistryCore tmp = reg.scratchWith(exts, normLex, normJson);
            auto de = checkMacroDefaults(tmp, lexId);
            errs.insert(errs.end(), de.begin(), de.end());
        }
    }

    return errs;
}

std::vector<std::string> validateBridgeJson(const JsonValue& b, const LexiconRegistryCore& reg) {
    std::vector<std::string> errs;
    if (!b.isObject()) return {"bridge must be an object"};
    for (const auto& [k, _] : b.asObject()) {
        if (k != "format" && k != "id" && k != "from" && k != "to" && k != "map") {
            errs.push_back("bridge: unknown field '" + k + "'");
        }
    }
    const auto* fmt = b.find("format");
    if (!fmt || !fmt->isString() || fmt->asString() != kBridgeFormat) {
        errs.push_back("format must be '" + std::string(kBridgeFormat) + "'");
    }
    const auto* idVal = b.find("id");
    if (!idVal || !idVal->isString() || !matchIdRe(idVal->asString())) {
        errs.push_back("invalid bridge id");
    } else {
        for (const auto& ex : reg.bridges()) {
            if (ex.id == idVal->asString()) errs.push_back("bridge '" + idVal->asString() + "' is already registered");
        }
    }
    const auto* fromVal = b.find("from");
    if (!fromVal || !fromVal->isString() || !reg.has(fromVal->asString())) {
        errs.push_back("source lexicon not registered");
    }
    const auto* toVal = b.find("to");
    if (!toVal || !toVal->isString() || !reg.has(toVal->asString())) {
        errs.push_back("target lexicon not registered");
    }
    const auto* mapVal = b.find("map");
    if (!mapVal || !mapVal->isArray()) errs.push_back("map must be an array");
    if (!errs.empty()) return errs;

    const std::string fromId = fromVal->asString();
    const std::string toId = toVal->asString();
    auto fv = reg.visible(fromId);
    auto tv = reg.visible(toId);
    std::unordered_set<std::string> fromVis(fv.begin(), fv.end());
    std::unordered_set<std::string> toVis(tv.begin(), tv.end());

    const auto& arr = mapVal->asArray();
    for (size_t i = 0; i < arr.size(); ++i) {
        const auto& entry = arr[i];
        const std::string at = "map[" + std::to_string(i) + "]";
        const auto* ef = entry.find("from");
        const auto* et = entry.find("to");
        if (!entry.isObject() || !ef || !ef->isString() || !et || !et->isArray()) {
            errs.push_back(at + " must be {from, to: [...]}");
            continue;
        }
        for (const auto& [k, _] : entry.asObject()) {
            if (k != "from" && k != "to") errs.push_back(at + ": unknown field '" + k + "'");
        }
        const std::string src = qualifyRef(fromId, ef->asString());
        auto sk = fromVis.contains(src) ? reg.kindOf(src) : std::nullopt;
        if (!sk) {
            errs.push_back(at + ": source '" + src + "' is not visible from '" + fromId + "'");
            continue;
        }
        validateDegradeTargets(
            et->asArray(),
            at,
            *sk,
            toId,
            [&](const std::string& r) -> std::optional<OgmrConceptKind> {
                return toVis.contains(r) ? reg.kindOf(r) : std::nullopt;
            },
            errs,
            "target",
            "bridges cannot create flux"
        );
    }
    return errs;
}

JsonValue lexiconDescriptorToJson(const OgmrLexiconDescriptor& desc) {
    auto isRangeSet = [](const OgmrRange& r) noexcept {
        return r.min != 0.0 || r.max != 0.0 || r.defaultValue != 0.0 || r.isLog != OGMR_FALSE;
    };
    auto rangeDescToJson = [](const OgmrRange& r) -> JsonValue {
        JsonValue o = JsonValue::makeObject();
        o.asObject().reserve(r.isLog ? 4 : 3);
        o.asObject().emplace_back("min", JsonValue(r.min));
        o.asObject().emplace_back("max", JsonValue(r.max));
        o.asObject().emplace_back("default", JsonValue(r.defaultValue));
        if (r.isLog) o.asObject().emplace_back("log", JsonValue(true));
        return o;
    };

    JsonValue j = JsonValue::makeObject();
    j.asObject().reserve(6);
    j.asObject().emplace_back("format", JsonValue(std::string(kLexiconFormat)));
    j.asObject().emplace_back("id", JsonValue(std::string(toSv(desc.id))));
    j.asObject().emplace_back("version", JsonValue(std::string(toSv(desc.version))));
    if (desc.extendsIds && desc.extendsCount > 0) {
        JsonValue::Array a;
        a.reserve(desc.extendsCount);
        for (size_t i = 0; i < desc.extendsCount; ++i) a.emplace_back(std::string(toSv(desc.extendsIds[i])));
        j.asObject().emplace_back("extends", JsonValue(std::move(a)));
    }
    JsonValue jr = JsonValue::makeObject();
    const OgmrRange* rangePtrs[6] = {
        &desc.ranges.onset, &desc.ranges.duration, &desc.ranges.cooldown,
        &desc.ranges.window, &desc.ranges.count, &desc.ranges.threshold,
    };
    for (int i = 0; i < 6; ++i) {
        if (isRangeSet(*rangePtrs[i])) jr.asObject().emplace_back(std::string(kLexiconRangeNames[i]), rangeDescToJson(*rangePtrs[i]));
    }
    if (!jr.asObject().empty()) j.asObject().emplace_back("ranges", std::move(jr));

    JsonValue::Array jc;
    jc.reserve(desc.conceptCount);
    for (size_t i = 0; i < desc.conceptCount; ++i) {
        const auto& c = desc.concepts[i];
        JsonValue o = JsonValue::makeObject();
        o.asObject().reserve(8);
        o.asObject().emplace_back("name", JsonValue(std::string(toSv(c.name))));
        o.asObject().emplace_back("kind", JsonValue(std::string(kindName(c.kind))));

        auto addDegrades = [&](OgmrIndexSpan sp) {
            if (!desc.degrades || sp.count == 0) return;
            const size_t first = sp.first;
            const size_t cnt = sp.count;
            if (first > desc.degradeCount || cnt > desc.degradeCount - first) return;
            JsonValue::Array a;
            a.reserve(cnt);
            for (size_t k = 0; k < cnt; ++k) {
                const auto& dg = desc.degrades[first + k];
                JsonValue e = JsonValue::makeObject();
                e.asObject().reserve(3);
                e.asObject().emplace_back("to", JsonValue(std::string(toSv(dg.to))));
                e.asObject().emplace_back("weight", JsonValue(dg.weight));
                e.asObject().emplace_back("sign", JsonValue(dg.sign < 0 ? -1 : 1));
                a.push_back(std::move(e));
            }
            o.asObject().emplace_back("degrade", JsonValue(std::move(a)));
        };

        if (c.kind == OGMR_CONCEPT_KIND_SIGNAL) {
            const auto& s = c.data.signal;
            o.asObject().emplace_back("cost", JsonValue(s.cost));
            if (s.isSigned) o.asObject().emplace_back("signed", JsonValue(true));
            if (isRangeSet(s.senseRange)) o.asObject().emplace_back("senseRange", rangeDescToJson(s.senseRange));
            if (s.refines.parent.data) {
                JsonValue rf = JsonValue::makeObject();
                rf.asObject().reserve(2);
                rf.asObject().emplace_back("parent", JsonValue(std::string(toSv(s.refines.parent))));
                rf.asObject().emplace_back("sign", JsonValue(s.refines.sign < 0 ? -1 : 1));
                o.asObject().emplace_back("refines", std::move(rf));
            }
            addDegrades(s.degrades);
        } else if (c.kind == OGMR_CONCEPT_KIND_MODULATION) {
            const auto& m = c.data.modulation;
            o.asObject().emplace_back("cost", JsonValue(m.cost));
            o.asObject().emplace_back("algebra", JsonValue(m.algebra == OGMR_ALGEBRA_OFFSET ? "offset" : "multiplicative"));
            o.asObject().emplace_back("neutral", JsonValue(m.neutral));
            JsonValue::Array b;
            b.reserve(2);
            b.emplace_back(m.bounds[0]);
            b.emplace_back(m.bounds[1]);
            o.asObject().emplace_back("bounds", JsonValue(std::move(b)));
            if (m.refines.parent.data) {
                JsonValue rf = JsonValue::makeObject();
                rf.asObject().reserve(2);
                rf.asObject().emplace_back("parent", JsonValue(std::string(toSv(m.refines.parent))));
                rf.asObject().emplace_back("sign", JsonValue(m.refines.sign < 0 ? -1 : 1));
                o.asObject().emplace_back("refines", std::move(rf));
            }
            addDegrades(m.degrades);
        } else if (c.kind == OGMR_CONCEPT_KIND_SCOPE) {
            const auto& sc = c.data.scope;
            const size_t first = sc.params.first;
            const size_t cnt = sc.params.count;
            if (desc.scopeParams && cnt > 0 && first <= desc.scopeParamCount && cnt <= desc.scopeParamCount - first) {
                JsonValue ps = JsonValue::makeObject();
                ps.asObject().reserve(cnt);
                for (size_t k = 0; k < cnt; ++k) {
                    const auto& p = desc.scopeParams[first + k];
                    ps.set(std::string(toSv(p.name)), rangeDescToJson(p.range));
                }
                o.asObject().emplace_back("params", std::move(ps));
            }
            if (sc.refines.parent.data) {
                JsonValue rf = JsonValue::makeObject();
                rf.asObject().reserve(1);
                rf.asObject().emplace_back("parent", JsonValue(std::string(toSv(sc.refines.parent))));
                o.asObject().emplace_back("refines", std::move(rf));
            }
        }
        jc.push_back(std::move(o));
    }
    j.asObject().emplace_back("concepts", JsonValue(std::move(jc)));
    return j;
}

JsonValue bridgeDescriptorToJson(const OgmrBridgeDescriptor& desc) {
    JsonValue j = JsonValue::makeObject();
    j.asObject().reserve(5);
    j.asObject().emplace_back("format", JsonValue(std::string(kBridgeFormat)));
    j.asObject().emplace_back("id", JsonValue(std::string(toSv(desc.id))));
    j.asObject().emplace_back("from", JsonValue(std::string(toSv(desc.fromLexicon))));
    j.asObject().emplace_back("to", JsonValue(std::string(toSv(desc.toLexicon))));
    JsonValue::Array mp;
    mp.reserve(desc.mappingCount);
    for (size_t i = 0; i < desc.mappingCount; ++i) {
        const auto& m = desc.mappings[i];
        JsonValue e = JsonValue::makeObject();
        e.asObject().reserve(2);
        e.asObject().emplace_back("from", JsonValue(std::string(toSv(m.fromConcept))));
        JsonValue::Array ts;
        const size_t first = m.targets.first;
        const size_t cnt = m.targets.count;
        if (desc.targets && cnt > 0 && first <= desc.targetCount && cnt <= desc.targetCount - first) {
            ts.reserve(cnt);
            for (size_t k = 0; k < cnt; ++k) {
                const auto& tgt = desc.targets[first + k];
                JsonValue t = JsonValue::makeObject();
                t.asObject().reserve(3);
                t.asObject().emplace_back("to", JsonValue(std::string(toSv(tgt.to))));
                t.asObject().emplace_back("weight", JsonValue(tgt.weight));
                t.asObject().emplace_back("sign", JsonValue(tgt.sign < 0 ? -1 : 1));
                ts.push_back(std::move(t));
            }
        }
        e.asObject().emplace_back("to", JsonValue(std::move(ts)));
        mp.push_back(std::move(e));
    }
    j.asObject().emplace_back("map", JsonValue(std::move(mp)));
    return j;
}

} // namespace ogmr::detail
