#include "canonical.hpp"
#include "json_canon.hpp"
#include "lexicon.hpp"
#include "magic.hpp"
#include "resolve.hpp"
#include "runtime.hpp"
#include "sha256.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <map>
#include <numbers>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using namespace ogmr::detail;

namespace {

std::string readFile(const std::string& relPath) {
    std::string full = std::string(OGMR_REPO_ROOT) + "/" + relPath;
    std::ifstream ifs(full, std::ios::binary);
    if (!ifs) throw std::runtime_error("Cannot open " + full);
    std::ostringstream ss;
    ss << ifs.rdbuf();
    return ss.str();
}

JsonValue loadVector(const std::string& name) {
    AllocState alc;
    std::string err;
    auto parsed = parseJson(readFile("spec/vectors/" + name), alc, &err);
    if (!parsed) throw std::runtime_error("Failed to parse " + name + ": " + err);
    return std::move(*parsed);
}

bool approxEq(double want, double got) {
    return std::abs(want - got) <= 1e-9 * std::max(std::abs(want), std::abs(got)) + 1e-12;
}

std::optional<std::string> mismatchJson(const JsonValue& want, const JsonValue& got, const std::string& path = "$") {
    if (want.isNumber() && got.isNumber()) {
        if (approxEq(want.asNumber(), got.asNumber())) return std::nullopt;
        return path + ": " + std::to_string(want.asNumber()) + " vs " + std::to_string(got.asNumber());
    }
    if (want.isArray() || got.isArray()) {
        if (!want.isArray() || !got.isArray() || want.asArray().size() != got.asArray().size()) {
            return path + ": array length mismatch";
        }
        for (size_t i = 0; i < want.asArray().size(); ++i) {
            if (auto m = mismatchJson(want.asArray()[i], got.asArray()[i], path + "[" + std::to_string(i) + "]")) return m;
        }
        return std::nullopt;
    }
    if (want.isObject() && got.isObject()) {
        std::vector<std::string> wk, gk;
        for (const auto& [k, _] : want.asObject()) wk.push_back(k);
        for (const auto& [k, _] : got.asObject()) gk.push_back(k);
        std::sort(wk.begin(), wk.end());
        std::sort(gk.begin(), gk.end());
        if (wk != gk) return path + ": key set mismatch (" + canonicalJson(want) + " vs " + canonicalJson(got) + ")";
        for (const auto& k : wk) {
            if (auto m = mismatchJson(*want.find(k), *got.find(k), path + "." + k)) return m;
        }
        return std::nullopt;
    }
    if (want.isBool() && got.isBool() && want.asBool() == got.asBool()) return std::nullopt;
    if (want.isNull() && got.isNull()) return std::nullopt;
    if (want.isString() && got.isString() && want.asString() == got.asString()) return std::nullopt;
    return path + ": " + canonicalJson(want) + " vs " + canonicalJson(got);
}

// ---- Minimal C++ ReferenceAdapter matching kits/reference.ts & spec Appendix B --------------

struct Vec3 {
    double x = 0, y = 0, z = 0;
};

Vec3 operator+(Vec3 a, Vec3 b) { return {a.x + b.x, a.y + b.y, a.z + b.z}; }
Vec3 operator-(Vec3 a, Vec3 b) { return {a.x - b.x, a.y - b.y, a.z - b.z}; }
Vec3 operator*(Vec3 a, double s) { return {a.x * s, a.y * s, a.z * s}; }
double dot3(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
Vec3 cross3(Vec3 a, Vec3 b) { return {a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x}; }
double len3(Vec3 a) { return std::sqrt(dot3(a, a)); }
Vec3 norm3(Vec3 a, Vec3 fb = {1, 0, 0}) {
    double l = len3(a);
    return l > 1e-12 ? Vec3{a.x / l, a.y / l, a.z / l} : fb;
}
Vec3 rejectFrom(Vec3 v, Vec3 n) { return v - n * dot3(v, n); }
Vec3 perp3(Vec3 v) {
    Vec3 a = std::abs(v.x) < 0.9 ? Vec3{1, 0, 0} : Vec3{0, 1, 0};
    return norm3(cross3(v, a), {0, 0, 1});
}
Vec3 rotate3(Vec3 v, Vec3 axis, double angle) {
    Vec3 k = norm3(axis, {0, 0, 1});
    double c = std::cos(angle), s = std::sin(angle);
    return v * c + cross3(k, v) * s + k * (dot3(k, v) * (1.0 - c));
}

struct SpatialLocusPod {
    Vec3 pos;
    Vec3 vel;
    Vec3 forward;
    Vec3 normal;
    Vec3 home;
    int32_t subject; // -1 if none
};

struct RefBody {
    int32_t id = 0;
    Vec3 center;
    double radius = 0.0;
};

struct RefCarrier {
    Vec3 pos, vel, lastForward, normal, home;
    double radius = 0.1;
    int32_t ignoreId = -1;
    struct Contact { SpatialLocusPod locus; std::string detail; };
    std::vector<Contact> contacts;
    bool stopped = false;
};

struct RefWorld {
    const LexiconRegistryCore* reg = nullptr;
    double wallX = 10.0;
    double sensed = 0.0;
    std::unordered_map<std::string, double> absorb;
    std::vector<RefBody> bodies;
    std::unordered_map<int32_t, double> subjectSensed;
    bool carriersEnabled = true;

    OgmrConceptId cidHeat = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidKinetic = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidCohesion = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidGravity = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidLiquid = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidSphere = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidCone = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidBallistic = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidGrowth = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidSweep = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidDirRadial = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidDirForward = OGMR_CONCEPT_ID_INVALID;
    OgmrConceptId cidDirVortex = OGMR_CONCEPT_ID_INVALID;

    uint64_t nextMod = 1;
    uint64_t nextCarrier = 1;
    std::map<uint64_t, RefCarrier> liveCarriers;
    std::vector<std::string> eventTypes;

    void bindIds(const LexiconRegistryCore& r) {
        reg = &r;
        cidHeat = r.findConceptId("ogmr.physical:heat");
        cidKinetic = r.findConceptId("ogmr.physical:kinetic");
        cidCohesion = r.findConceptId("ogmr.physical:cohesion");
        cidGravity = r.findConceptId("ogmr.physical:gravity");
        cidLiquid = r.findConceptId("ogmr.physical:liquid");
        cidSphere = r.findConceptId("ogmr.physical:sphere");
        cidCone = r.findConceptId("ogmr.physical:cone");
        cidBallistic = r.findConceptId("ogmr.physical:ballistic");
        cidGrowth = r.findConceptId("ogmr.physical:growth");
        cidSweep = r.findConceptId("ogmr.physical:sweep");
        cidDirRadial = r.findConceptId("ogmr.physical:dir-radial");
        cidDirForward = r.findConceptId("ogmr.physical:dir-forward");
        cidDirVortex = r.findConceptId("ogmr.physical:dir-vortex");
    }

    static SpatialLocusPod unpack(OgmrBytesView bv) {
        SpatialLocusPod out{};
        if (bv.data && bv.size == sizeof(SpatialLocusPod)) std::memcpy(&out, bv.data, sizeof(SpatialLocusPod));
        return out;
    }

    void resolveRegion(
        const SpatialLocusPod& loc,
        OgmrScopeUse sc,
        const OgmrResolvedAspect* aspects,
        size_t aspectCount,
        double progress,
        double& outRadius,
        double& outConeCos
    ) const {
        outRadius = 1.0;
        outConeCos = -1.0;
        if (sc.conceptId != OGMR_CONCEPT_ID_INVALID) {
            if (sc.argCount >= 1) outRadius = sc.args[0];
            if (sc.conceptId == cidCone && sc.argCount >= 3) outConeCos = sc.args[2];
        }
        double growth = 1.0;
        for (size_t i = 0; i < aspectCount; ++i) {
            if (aspects[i].conceptId == cidGrowth && std::isfinite(aspects[i].value)) growth *= aspects[i].value;
        }
        if (growth != 1.0 && progress > 0.0) {
            outRadius = outRadius * std::pow(growth, clampVal(progress, 0.0, 1.0));
        }
        (void)loc;
    }

    void step(double dt) {
        if (!(dt > 0.0)) return;
        const Vec3 g{0.0, 0.0, -9.81};
        for (auto& [_, c] : liveCarriers) {
            if (c.stopped) continue;
            Vec3 v1 = c.vel + g * dt;
            Vec3 p1 = c.pos + v1 * dt;
            struct Hit { Vec3 pt; double t; std::string kind; int32_t id = -1; bool hit = false; };
            Hit best{};
            if (len3(p1 - c.pos) > 1e-12) {
                auto along = [&](double t) { return c.pos + (p1 - c.pos) * t; };
                double wall = wallX - c.radius;
                if (c.pos.x < wall && p1.x >= wall) {
                    double t = (wall - c.pos.x) / (p1.x - c.pos.x);
                    Vec3 cp = along(t);
                    best = {{cp.x + c.radius, cp.y, cp.z}, t, "surface", -1, true};
                }
                if (c.pos.z - c.radius >= 0.0 && p1.z - c.radius < 0.0) {
                    double t = (c.pos.z - c.radius) / (c.pos.z - p1.z);
                    Vec3 cp = along(t);
                    if (!best.hit || t < best.t) {
                        best = {{cp.x, cp.y, cp.z - c.radius}, t, "surface", -1, true};
                    }
                }
                Vec3 d = p1 - c.pos;
                for (const auto& b : bodies) {
                    if (b.id == c.ignoreId) continue;
                    Vec3 f = c.pos - b.center;
                    double R = b.radius + c.radius;
                    double A = dot3(d, d);
                    double B = 2.0 * dot3(f, d);
                    double C = dot3(f, f) - R * R;
                    double disc = B * B - 4.0 * A * C;
                    if (A < 1e-12 || disc < 0.0 || C <= 0.0) continue;
                    double t = (-B - std::sqrt(disc)) / (2.0 * A);
                    if (t < 0.0 || t > 1.0 || (best.hit && best.t <= t)) continue;
                    Vec3 cp = along(t);
                    Vec3 n = (cp - b.center) * (1.0 / R);
                    best = {cp - n * c.radius, t, "body", b.id, true};
                }
            }
            c.vel = v1;
            if (len3(v1) > 1e-9) c.lastForward = norm3(v1);
            if (best.hit) {
                c.pos = best.pt;
                SpatialLocusPod hl{best.pt, c.vel, norm3(c.vel, c.lastForward), c.normal, c.home, best.id};
                c.contacts.push_back({hl, best.kind});
                c.stopped = true;
            } else {
                c.pos = p1;
            }
        }
    }

    static OgmrReceipt OGMR_CALL cbDeliver(void* ud, const OgmrDelivery* d) {
        auto* w = static_cast<RefWorld*>(ud);
        const auto* rc = w->reg->conceptById(d->conceptId);
        double rate = 1.0;
        if (rc) {
            auto it = w->absorb.find(rc->ref);
            if (it != w->absorb.end()) rate = it->second;
        }
        return OgmrReceipt{std::abs(d->amount) * rate};
    }

    static double OGMR_CALL cbSense(void* ud, const OgmrSenseQuery* q) {
        auto* w = static_cast<RefWorld*>(ud);
        SpatialLocusPod loc = unpack(q->locus);
        if (loc.subject >= 0) {
            auto it = w->subjectSensed.find(loc.subject);
            if (it != w->subjectSensed.end()) return it->second;
        }
        return w->sensed;
    }

    static OgmrModifierResult OGMR_CALL cbApplyMod(void* ud, const OgmrModifierApplication* app) {
        auto* w = static_cast<RefWorld*>(ud);
        double r = 1.0, coneCos = -1.0;
        w->resolveRegion(unpack(app->locus), app->scope, nullptr, 0, 0.0, r, coneCos);
        double frac3d = (1.0 - coneCos) / 2.0;
        double cs = ((4.0 / 3.0) * std::numbers::pi * r * r * r) * std::max(frac3d, 1e-3);
        return OgmrModifierResult{OGMR_TRUE, w->nextMod++, cs};
    }

    static void OGMR_CALL cbRevokeMod(void* /*ud*/, OgmrModifierHandle /*h*/) {}

    static OgmrCarrierLaunchResult OGMR_CALL cbLaunch(void* ud, const OgmrCarrierLaunch* l) {
        auto* w = static_cast<RefWorld*>(ud);
        SpatialLocusPod loc = unpack(l->locus);
        double speed = 0.0, yaw = 0.0, pitch = 0.0, spread = 0.0, fan = 0.0, bodyRadius = 0.1;
        if (w->cidBallistic != OGMR_CONCEPT_ID_INVALID && l->scope.conceptId == w->cidBallistic) {
            // Canonical order from physical.ts: speed, yaw, pitch, spread, fan, bodyRadius
            if (l->scope.argCount > 0) speed = l->scope.args[0];
            if (l->scope.argCount > 1) yaw = l->scope.args[1];
            if (l->scope.argCount > 2) pitch = l->scope.args[2];
            if (l->scope.argCount > 3) spread = l->scope.args[3];
            if (l->scope.argCount > 4) fan = l->scope.args[4];
            if (l->scope.argCount > 5) bodyRadius = l->scope.args[5];
        }
        Vec3 n = norm3(loc.normal, {0, 0, 1});
        Vec3 f = rotate3(norm3(loc.forward), n, yaw);
        if (pitch != 0.0) {
            Vec3 upAxis = norm3(rejectFrom(n, f), perp3(f));
            f = norm3(f * std::cos(pitch) + upAxis * std::sin(pitch));
        }
        f = norm3(f, loc.forward);
        Vec3 dir = f;
        if (spread >= 1e-9) {
            double c = std::max(l->count, 1.0);
            double t = spread / std::numbers::pi;
            Vec3 u = norm3(rejectFrom(n, f), perp3(f));
            Vec3 v = cross3(f, u);
            double z = 1.0 - ((static_cast<double>(l->index) + 0.5) / c) * (1.0 - std::cos(spread));
            double r = std::sqrt(std::max(0.0, 1.0 - z * z));
            double phi = static_cast<double>(l->index) * std::numbers::pi * (3.0 - std::sqrt(5.0));
            Vec3 cone = norm3(f * z + (u * (r * std::cos(phi)) + v * (r * std::sin(phi))));
            if (fan > 0.0) {
                double ang = (1.0 - t) * spread * ((2.0 * l->index + 1.0) / c - 1.0) +
                             t * ((2.0 * std::numbers::pi * l->index) / c);
                Vec3 flat = rotate3(f, n, ang);
                dir = norm3(cone * (1.0 - fan) + flat * fan, flat);
            } else {
                dir = cone;
            }
        }
        dir = norm3(dir, f);
        uint64_t h = w->nextCarrier++;
        RefCarrier rc;
        rc.pos = loc.pos;
        rc.vel = dir * speed;
        rc.lastForward = dir;
        rc.normal = n;
        rc.home = loc.home;
        rc.radius = bodyRadius;
        rc.ignoreId = loc.subject;
        w->liveCarriers[h] = std::move(rc);
        return OgmrCarrierLaunchResult{OGMR_TRUE, h};
    }

    static OgmrBool OGMR_CALL cbTrack(void* ud, OgmrCarrierHandle h, OgmrCarrierSink sink) {
        auto* w = static_cast<RefWorld*>(ud);
        auto it = w->liveCarriers.find(h);
        if (it == w->liveCarriers.end()) return OGMR_FALSE;
        auto& c = it->second;
        SpatialLocusPod cur{c.pos, c.vel, norm3(c.vel, c.lastForward), c.normal, c.home, -1};
        ogmrCarrierSinkSetLocus(sink, OgmrBytesView{&cur, sizeof(cur)});
        for (const auto& hit : c.contacts) {
            ogmrCarrierSinkAddContact(sink, OgmrBytesView{&hit.locus, sizeof(hit.locus)}, fromSv(hit.detail));
        }
        c.contacts.clear();
        ogmrCarrierSinkSetStopped(sink, c.stopped ? OGMR_TRUE : OGMR_FALSE);
        return OGMR_TRUE;
    }

    static void OGMR_CALL cbRelease(void* ud, OgmrCarrierHandle h) {
        auto* w = static_cast<RefWorld*>(ud);
        w->liveCarriers.erase(h);
    }

    static OgmrBool OGMR_CALL cbMerge(void* /*ud*/, const OgmrLocusMergeEntry* entries, size_t count, OgmrLocusSink out) {
        if (count == 0) return OGMR_FALSE;
        SpatialLocusPod first = unpack(entries[0].locus);
        SpatialLocusPod last = unpack(entries[count - 1].locus);
        double total = 0.0;
        Vec3 pos{}, vel{}, fwd{};
        for (size_t i = 0; i < count; ++i) {
            if (!(entries[i].weight > 0.0)) continue;
            SpatialLocusPod l = unpack(entries[i].locus);
            total += entries[i].weight;
            pos = pos + l.pos * entries[i].weight;
            vel = vel + l.vel * entries[i].weight;
            fwd = fwd + l.forward * entries[i].weight;
        }
        SpatialLocusPod merged = last;
        if (total > 0.0) {
            merged = SpatialLocusPod{pos * (1.0 / total), vel * (1.0 / total), norm3(fwd, last.forward), first.normal, first.home, -1};
        }
        ogmrLocusSinkWrite(out, OgmrBytesView{&merged, sizeof(merged)});
        return OGMR_TRUE;
    }

    static OgmrBool OGMR_CALL cbEvolve(void* ud, const OgmrLocusEvolveQuery* q, OgmrLocusSink out) {
        auto* w = static_cast<RefWorld*>(ud);
        SpatialLocusPod loc = unpack(q->locus);
        double sweep = 0.0;
        for (size_t i = 0; i < q->aspectCount; ++i) {
            if (q->aspects[i].conceptId == w->cidSweep && std::isfinite(q->aspects[i].value)) sweep += q->aspects[i].value;
        }
        if (sweep != 0.0 && q->elapsed != 0.0) {
            loc.forward = norm3(rotate3(norm3(loc.forward), loc.normal, sweep * q->elapsed), norm3(loc.forward));
        }
        ogmrLocusSinkWrite(out, OgmrBytesView{&loc, sizeof(loc)});
        return OGMR_TRUE;
    }

    static void OGMR_CALL cbEvent(void* ud, const OgmrEvent* ev) {
        auto* w = static_cast<RefWorld*>(ud);
        static constexpr const char* kNames[] = {
            "activate", "fire", "carrier-spawn", "carrier-contact", "carrier-end",
            "modifier-apply", "modifier-revoke", "arrive", "join", "join-timeout", "done", "cancel",
        };
        w->eventTypes.push_back(kNames[static_cast<int>(ev->type)]);
    }
};

const LexiconRegistryCore& sharedVectorRegistry() {
    static const LexiconRegistryCore kReg = [] {
        LexiconRegistryCore reg;
        auto vec = loadVector("lexicons.json");
        for (const auto& item : vec.find("valid")->asArray()) {
            std::vector<std::string> errs;
            if (!reg.addJson(*item.find("input"), errs)) {
                throw std::runtime_error("lexicon load failed: " + (errs.empty() ? "?" : errs[0]));
            }
        }
        for (const auto& b : vec.find("bridges")->asArray()) {
            std::vector<std::string> errs;
            if (!reg.addBridgeJson(b, errs)) {
                throw std::runtime_error("bridge load failed: " + (errs.empty() ? "?" : errs[0]));
            }
        }
        return reg;
    }();
    return kReg;
}

} // namespace

TEST(SpecVectors, CanonicalJson) {
    auto vec = loadVector("canonical-json.json");
    const auto& cases = vec.find("cases")->asArray();
    ASSERT_GT(cases.size(), 0u);
    for (size_t i = 0; i < cases.size(); ++i) {
        SCOPED_TRACE("canonical-json case #" + std::to_string(i));
        const auto& c = cases[i];
        const std::string gotText = canonicalJson(*c.find("value"));
        const std::string gotHash = hashToHex(sha256Bytes(gotText));
        EXPECT_EQ(gotText, c.find("text")->asString());
        EXPECT_EQ(gotHash, c.find("sha256")->asString());
    }
}

TEST(SpecVectors, LexiconsAndBridges) {
    LexiconRegistryCore reg;
    auto vec = loadVector("lexicons.json");

    for (const auto& item : vec.find("valid")->asArray()) {
        std::vector<std::string> errs;
        ASSERT_TRUE(reg.addJson(*item.find("input"), errs)) << (errs.empty() ? "?" : errs[0]);
        const std::string id = item.find("input")->find("id")->asString();
        SCOPED_TRACE("lexicon " + id);
        const std::string* gotHash = reg.hashHex(id);
        ASSERT_NE(gotHash, nullptr);
        EXPECT_EQ(*gotHash, item.find("hash")->asString());
    }
    for (const auto& b : vec.find("bridges")->asArray()) {
        std::vector<std::string> errs;
        EXPECT_TRUE(reg.addBridgeJson(b, errs)) << (errs.empty() ? "?" : errs[0]);
    }
    for (const auto& bad : vec.find("invalid")->asArray()) {
        SCOPED_TRACE("invalid lexicon " + bad.find("name")->asString());
        auto errs = validateLexiconJson(*bad.find("input"), reg);
        EXPECT_FALSE(errs.empty());
    }
}

TEST(SpecVectors, ResolutionDeliverySensingScope) {
    const auto& reg = sharedVectorRegistry();
    auto vec = loadVector("resolution.json");

    for (const auto& w : vec.find("delivery")->asArray()) {
        std::vector<std::string> grounded;
        for (const auto& g : w.find("grounded")->asArray()) grounded.push_back(g.asString());
        for (const auto& [conceptRef, want] : w.find("routes")->asObject()) {
            auto res = resolveDelivery(reg, conceptRef, grounded);
            JsonValue got = JsonValue::makeObject();
            got.set("concept", JsonValue(res.conceptRef));
            JsonValue::Array ra;
            for (const auto& r : res.routes) {
                JsonValue ro = JsonValue::makeObject();
                ro.set("target", JsonValue(r.target));
                ro.set("weight", JsonValue(r12(r.weight)));
                ro.set("sign", JsonValue(r.sign));
                JsonValue::Array st;
                for (auto s : r.steps) st.emplace_back(std::string(routeStepName(s)));
                ro.set("steps", JsonValue(std::move(st)));
                ra.push_back(std::move(ro));
            }
            got.set("routes", JsonValue(std::move(ra)));
            got.set("efficiency", JsonValue(r12(res.efficiency)));
            auto m = mismatchJson(want, got, w.find("world")->asString() + ":" + conceptRef);
            EXPECT_FALSE(m.has_value()) << m.value_or("");
        }
    }

    for (const auto& sc : vec.find("sensing")->asArray()) {
        std::vector<std::string> sensed;
        for (const auto& s : sc.find("sensed")->asArray()) sensed.push_back(s.asString());
        for (const auto& [conceptRef, want] : sc.find("routes")->asObject()) {
            auto res = resolveSensing(reg, conceptRef, sensed);
            JsonValue got(nullptr);
            if (res) {
                got = JsonValue::makeObject();
                JsonValue::Array ts;
                for (const auto& t : res->terms) {
                    JsonValue to = JsonValue::makeObject();
                    to.set("target", JsonValue(t.target));
                    to.set("factor", JsonValue(r12(t.factor)));
                    ts.push_back(std::move(to));
                }
                got.set("terms", JsonValue(std::move(ts)));
            }
            auto m = mismatchJson(want, got, "sense:" + conceptRef);
            EXPECT_FALSE(m.has_value()) << m.value_or("");
        }
    }

    for (const auto& sw : vec.find("scopes")->asArray()) {
        std::vector<std::string> supported;
        for (const auto& s : sw.find("scopes")->asArray()) supported.push_back(s.asString());
        for (const auto& [conceptRef, want] : sw.find("resolved")->asObject()) {
            auto res = resolveScope(reg, conceptRef, supported);
            JsonValue got = JsonValue::makeObject();
            got.set("concept", JsonValue(res.conceptRef));
            got.set("target", res.target ? JsonValue(*res.target) : JsonValue(nullptr));
            got.set("mode", JsonValue(std::string(scopeModeName(res.mode))));
            auto m = mismatchJson(want, got, "scope:" + conceptRef);
            EXPECT_FALSE(m.has_value()) << m.value_or("");
        }
    }
}

TEST(SpecVectors, Projection) {
    const auto& reg = sharedVectorRegistry();
    auto vec = loadVector("projection.json");
    for (const auto& c : vec.find("cases")->asArray()) {
        const std::string& name = c.find("name")->asString();
        SCOPED_TRACE(name);
        auto proj = projectMagicJson(*c.find("input"), &reg);
        auto m = mismatchJson(*c.find("projected"), magicToJson(proj), name);
        EXPECT_FALSE(m.has_value()) << m.value_or("");
    }
}

TEST(SpecVectors, CanonicalAndBitExactHashes) {
    const auto& reg = sharedVectorRegistry();
    auto vec = loadVector("canonical.json");
    for (const auto& c : vec.find("cases")->asArray()) {
        const std::string& name = c.find("name")->asString();
        SCOPED_TRACE(name);
        auto canon = canonicalizeMagic(*c.find("input"), &reg);
        const std::string gotHash = hashToHex(magicHash(canon));
        const std::string& wantHash = c.find("hash")->asString();
        if (gotHash != wantHash) {
            auto m = mismatchJson(*c.find("canonical"), magicToJson(canon), name);
            ADD_FAILURE() << "hash mismatch: got " << gotHash << " vs want " << wantHash
                          << " diff: " << m.value_or("(none)");
        }
        if (!canon.instances.empty()) {
            auto errs = validateMagicJson(magicToJson(canon), reg);
            EXPECT_TRUE(errs.empty()) << (errs.empty() ? "" : errs[0]);
        }
    }
}

TEST(SpecVectors, PerformerScenarios) {
    const auto& reg = sharedVectorRegistry();
    AllocState alc;
    auto* ctx = alc.create<OgmrContextImpl>(alc);
    auto* regImpl = alc.create<OgmrRegistryImpl>(alc, ctx, reg);

    auto vec = loadVector("performer.json");
    for (const auto& sc : vec.find("scenarios")->asArray()) {
        const std::string& name = sc.find("name")->asString();
        SCOPED_TRACE("scenario: " + name);
        RefWorld world;
        world.bindIds(regImpl->core);
        const auto& adCfg = *sc.find("adapter");
        world.wallX = adCfg.find("wallX")->asNumber();
        world.sensed = adCfg.find("sensed")->asNumber();
        world.carriersEnabled = adCfg.find("carriers")->asBool();
        for (const auto& [k, v] : adCfg.find("absorb")->asObject()) world.absorb[k] = v.asNumber();
        for (const auto& b : adCfg.find("bodies")->asArray()) {
            const auto& c = b.find("center")->asArray();
            world.bodies.push_back(RefBody{
                static_cast<int32_t>(b.find("id")->asNumber()),
                {c[0].asNumber(), c[1].asNumber(), c[2].asNumber()},
                b.find("radius")->asNumber(),
            });
        }
        for (const auto& [k, v] : adCfg.find("subjectSensed")->asObject()) {
            world.subjectSensed[std::stoi(k)] = v.asNumber();
        }

        OgmrGroundingDesc groundings[4] = {
            {world.cidHeat, OGMR_FIDELITY_NATIVE},
            {world.cidKinetic, OGMR_FIDELITY_NATIVE},
            {world.cidCohesion, OGMR_FIDELITY_NATIVE},
            {world.cidGravity, OGMR_FIDELITY_NATIVE},
        };
        OgmrConceptId senses[2] = {world.cidKinetic, world.cidLiquid};
        OgmrConceptId scopes[3] = {world.cidSphere, world.cidCone, world.cidBallistic};
        OgmrConceptId aspects[5] = {
            world.cidGrowth, world.cidSweep, world.cidDirRadial, world.cidDirForward, world.cidDirVortex,
        };

        OgmrAdapterDescriptor adDesc = OGMR_ADAPTER_DESCRIPTOR_INIT;
        adDesc.capabilities.groundings = groundings;
        adDesc.capabilities.groundingCount = 4;
        adDesc.capabilities.senses = senses;
        adDesc.capabilities.senseCount = 2;
        adDesc.capabilities.scopes = scopes;
        adDesc.capabilities.scopeCount = 3;
        adDesc.capabilities.aspects = aspects;
        adDesc.capabilities.aspectCount = 5;
        adDesc.vtable.deliver = &RefWorld::cbDeliver;
        adDesc.vtable.sense = &RefWorld::cbSense;
        adDesc.vtable.applyModifier = &RefWorld::cbApplyMod;
        adDesc.vtable.revokeModifier = &RefWorld::cbRevokeMod;
        if (world.carriersEnabled) {
            adDesc.vtable.launchCarrier = &RefWorld::cbLaunch;
            adDesc.vtable.trackCarrier = &RefWorld::cbTrack;
            adDesc.vtable.releaseCarrier = &RefWorld::cbRelease;
        }
        adDesc.vtable.mergeLoci = &RefWorld::cbMerge;
        adDesc.vtable.evolveLocus = &RefWorld::cbEvolve;
        adDesc.vtable.onEvent = &RefWorld::cbEvent;
        adDesc.userdata = &world;

        auto* adImpl = alc.create<OgmrAdapterImpl>(alc, regImpl);
        ASSERT_EQ(buildAdapterTables(*adImpl, adDesc, nullptr), OGMR_STATUS_OK);

        MagicData mData = canonicalizeMagic(*sc.find("magic"), &regImpl->core);
        auto* mImpl = alc.create<OgmrMagicImpl>(alc, regImpl, std::move(mData), magicHash(mData));
        double budget = sc.find("cast")->find("budget")->asNumber();
        double dt = sc.find("dt")->asNumber();
        if (std::abs(dt - (1.0 / 30.0)) < 1e-11) dt = 1.0 / 30.0;

        SpatialLocusPod initLocus{{0, 0, 1}, {0, 0, 0}, {1, 0, 0}, {0, 0, 1}, {0, 0, 1}, -1};
        auto* run = alc.create<OgmrRunImpl>(alc, adImpl, mImpl, budget, 0, 1);
        run->start(OgmrBytesView{&initLocus, sizeof(initLocus)});

        int ticks = 0;
        while (!run->done && ticks < 30 * 25) {
            world.step(dt);
            ASSERT_EQ(run->step(dt), OGMR_STATUS_OK);
            ticks++;
        }

        const auto& exp = *sc.find("expected");
        EXPECT_EQ(run->done, exp.find("done")->asBool());
        EXPECT_TRUE(approxEq(exp.find("t")->asNumber(), run->t)) << "t=" << run->t;
        EXPECT_LT(run->maxImbalance, 1e-9);

        JsonValue gotDel = JsonValue::makeObject();
        for (const auto& [k, v] : run->ledger.delivered) gotDel.set(k, JsonValue(r12(v)));
        if (auto m = mismatchJson(*exp.find("delivered"), gotDel, name + ".delivered")) {
            ADD_FAILURE() << *m;
        }
        JsonValue gotDis = JsonValue::makeObject();
        for (const auto& [k, v] : run->ledger.dissipated) gotDis.set(k, JsonValue(r12(v)));
        if (auto m = mismatchJson(*exp.find("dissipated"), gotDis, name + ".dissipated")) {
            ADD_FAILURE() << *m;
        }

        const auto& wantStats = *exp.find("stats");
        auto checkStat = [&](const char* k, uint64_t got) {
            EXPECT_EQ(got, static_cast<uint64_t>(wantStats.find(k)->asNumber())) << "stat " << k;
        };
        checkStat("activations", run->stats.activations);
        checkStat("deliveries", run->stats.deliveries);
        checkStat("fires", run->stats.fires);
        checkStat("carriersSpawned", run->stats.carriersSpawned);
        checkStat("maxCarriersAlive", run->stats.maxCarriersAlive);
        checkStat("modifiersApplied", run->stats.modifiersApplied);
        checkStat("modifiersRevoked", run->stats.modifiersRevoked);
        checkStat("limitHits", run->stats.limitHits);

        const auto& wantEvs = exp.find("events")->asArray();
        ASSERT_EQ(world.eventTypes.size(), wantEvs.size());
        for (size_t i = 0; i < wantEvs.size(); ++i) {
            EXPECT_EQ(world.eventTypes[i], wantEvs[i].find("type")->asString()) << "event[" << i << "]";
        }

        alc.destroy(run);
        mImpl->release();
        adImpl->release();
    }
    regImpl->release();
    ctx->release();
}
