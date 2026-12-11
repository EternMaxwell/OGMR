#pragma once

#include "alloc.hpp"
#include "ogmr/ogmr.h"

#include <cmath>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace ogmr::detail {

// Round to 12 significant digits matching JS `Number(x.toPrecision(12))` (0 for non-finite/-0).
double r12(double x) noexcept;

// Format a finite double matching ECMAScript Number::toString (after r12 if canonical).
void appendEcmaNumber(std::string& out, double x);

// Write a JSON-escaped UTF-8 string matching ECMAScript JSON.stringify.
void appendJsonString(std::string& out, std::string_view s);

// Lexicographical compare matching ECMAScript UTF-16 code unit order.
bool utf16Less(std::string_view a, std::string_view b) noexcept;

// Resolve OgmrStringView (supporting OGMR_STRLEN sentinel).
inline std::string_view toSv(OgmrStringView sv) noexcept {
    if (!sv.data) return {};
    if (sv.length == OGMR_STRLEN) return std::string_view(sv.data);
    return std::string_view(sv.data, sv.length);
}

inline OgmrStringView fromSv(std::string_view sv) noexcept {
    return OgmrStringView{sv.data(), sv.size()};
}

// General dynamic JSON value preserving object key insertion order (needed for scope param order).
struct JsonValue {
    using Array = std::vector<JsonValue>;
    using Object = std::vector<std::pair<std::string, JsonValue>>;
    using Storage = std::variant<std::nullptr_t, bool, double, std::string, Array, Object>;

    Storage data = nullptr;

    JsonValue() = default;
    JsonValue(std::nullptr_t) : data(nullptr) {}
    JsonValue(bool b) : data(b) {}
    JsonValue(double d) : data(d) {}
    JsonValue(int i) : data(static_cast<double>(i)) {}
    JsonValue(size_t i) : data(static_cast<double>(i)) {}
    JsonValue(std::string s) : data(std::move(s)) {}
    JsonValue(std::string_view s) : data(std::string(s)) {}
    JsonValue(const char* s) : data(std::string(s)) {}
    JsonValue(Array a) : data(std::move(a)) {}
    JsonValue(Object o) : data(std::move(o)) {}

    bool isNull() const noexcept { return std::holds_alternative<std::nullptr_t>(data); }
    bool isBool() const noexcept { return std::holds_alternative<bool>(data); }
    bool isNumber() const noexcept { return std::holds_alternative<double>(data); }
    bool isString() const noexcept { return std::holds_alternative<std::string>(data); }
    bool isArray() const noexcept { return std::holds_alternative<Array>(data); }
    bool isObject() const noexcept { return std::holds_alternative<Object>(data); }

    bool asBool() const noexcept { return std::get<bool>(data); }
    double asNumber() const noexcept { return std::get<double>(data); }
    const std::string& asString() const noexcept { return std::get<std::string>(data); }
    const Array& asArray() const noexcept { return std::get<Array>(data); }
    Array& asArray() noexcept { return std::get<Array>(data); }
    const Object& asObject() const noexcept { return std::get<Object>(data); }
    Object& asObject() noexcept { return std::get<Object>(data); }

    const JsonValue* find(std::string_view key) const noexcept {
        if (!isObject()) return nullptr;
        for (const auto& [k, v] : asObject()) {
            if (k == key) return &v;
        }
        return nullptr;
    }

    bool has(std::string_view key) const noexcept { return find(key) != nullptr; }

    void set(std::string key, JsonValue val) {
        auto& obj = asObject();
        for (auto& [k, v] : obj) {
            if (k == key) {
                v = std::move(val);
                return;
            }
        }
        obj.emplace_back(std::move(key), std::move(val));
    }

    static JsonValue makeObject() { return JsonValue(Object{}); }
    static JsonValue makeArray() { return JsonValue(Array{}); }
};

// Parse JSON via yyjson using AllocState. Returns std::nullopt and writes errMsg on error.
std::optional<JsonValue> parseJson(std::string_view text, const AllocState& alloc, std::string* errMsg = nullptr);

// Canonical JSON string (sorted keys in UTF-16 order, numbers rounded with r12).
void writeCanonicalJson(std::string& out, const JsonValue& v);
std::string canonicalJson(const JsonValue& v);
OgmrHash contentHash(const JsonValue& v);

// Emit a diagnostic if sink is non-null.
inline void emitDiag(
    const OgmrDiagnosticSink* sink,
    OgmrDiagnosticSeverity sev,
    OgmrStatus status,
    std::string_view path,
    std::string_view msg
) noexcept {
    if (sink && sink->callback) {
        sink->callback(sev, status, fromSv(path), fromSv(msg), sink->userdata);
    }
}

} // namespace ogmr::detail
