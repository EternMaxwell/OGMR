#include "json_canon.hpp"
#include "sha256.hpp"

#include <algorithm>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <memory>

namespace ogmr::detail {

double r12(double x) noexcept {
    if (x == 0.0 || !std::isfinite(x)) return 0.0;
    char buf[64];
    auto res = std::to_chars(buf, buf + sizeof(buf), x, std::chars_format::scientific, 11);
    if (res.ec != std::errc{}) return x;
    double out = 0.0;
    auto parsed = std::from_chars(buf, res.ptr, out);
    if (parsed.ec != std::errc{}) return x;
    return out == 0.0 ? 0.0 : out;
}

void appendEcmaNumber(std::string& out, double x) {
    if (!std::isfinite(x) || x == 0.0) {
        out.push_back('0');
        return;
    }
    if (x < 0.0) {
        out.push_back('-');
        x = -x;
    }
    // Shortest round-trip decimal in scientific notation: d(.ddd)?e(+|-)dd+
    char buf[64];
    auto res = std::to_chars(buf, buf + sizeof(buf), x, std::chars_format::scientific);
    const char* p = buf;
    const char* end = res.ptr;

    // Extract significant digits without '.' and exponent
    char digits[32];
    int k = 0;
    const char* ePos = nullptr;
    for (const char* q = p; q < end; ++q) {
        if (*q == 'e' || *q == 'E') {
            ePos = q;
            break;
        }
        if (*q != '.') digits[k++] = *q;
    }
    while (k > 1 && digits[k - 1] == '0') --k;

    int exp10 = 0;
    if (ePos) {
        const char* ep = ePos + 1;
        if (ep < end && *ep == '+') ++ep;
        std::from_chars(ep, end, exp10);
    }
    const int n = exp10 + 1; // 10^(n-1) <= x < 10^n

    // ECMAScript 6.1.6.1.20 Number::toString
    if (k <= n && n <= 21) {
        out.append(digits, static_cast<size_t>(k));
        out.append(static_cast<size_t>(n - k), '0');
    } else if (0 < n && n <= 21) {
        out.append(digits, static_cast<size_t>(n));
        out.push_back('.');
        out.append(digits + n, static_cast<size_t>(k - n));
    } else if (-6 < n && n <= 0) {
        out.append("0.");
        out.append(static_cast<size_t>(-n), '0');
        out.append(digits, static_cast<size_t>(k));
    } else {
        out.push_back(digits[0]);
        if (k > 1) {
            out.push_back('.');
            out.append(digits + 1, static_cast<size_t>(k - 1));
        }
        out.push_back('e');
        if (exp10 >= 0) {
            out.push_back('+');
            char eb[16];
            auto er = std::to_chars(eb, eb + sizeof(eb), exp10);
            out.append(eb, static_cast<size_t>(er.ptr - eb));
        } else {
            out.push_back('-');
            char eb[16];
            auto er = std::to_chars(eb, eb + sizeof(eb), -exp10);
            out.append(eb, static_cast<size_t>(er.ptr - eb));
        }
    }
}

void appendJsonString(std::string& out, std::string_view s) {
    static constexpr char HEX[] = "0123456789abcdef";
    out.push_back('"');
    for (unsigned char c : s) {
        switch (c) {
            case '"':  out.append("\\\""); break;
            case '\\': out.append("\\\\"); break;
            case '\b': out.append("\\b"); break;
            case '\f': out.append("\\f"); break;
            case '\n': out.append("\\n"); break;
            case '\r': out.append("\\r"); break;
            case '\t': out.append("\\t"); break;
            default:
                if (c < 0x20u) {
                    out.append("\\u00");
                    out.push_back(HEX[(c >> 4) & 0x0f]);
                    out.push_back(HEX[c & 0x0f]);
                } else {
                    out.push_back(static_cast<char>(c));
                }
                break;
        }
    }
    out.push_back('"');
}

namespace {

// Decode one UTF-8 codepoint and advance index.
uint32_t nextCodePoint(std::string_view s, size_t& i) noexcept {
    unsigned char c0 = static_cast<unsigned char>(s[i++]);
    if (c0 < 0x80u) return c0;
    if ((c0 & 0xE0u) == 0xC0u && i < s.size()) {
        uint32_t cp = (c0 & 0x1Fu) << 6;
        cp |= static_cast<unsigned char>(s[i++]) & 0x3Fu;
        return cp;
    }
    if ((c0 & 0xF0u) == 0xE0u && i + 1 < s.size()) {
        uint32_t cp = (c0 & 0x0Fu) << 12;
        cp |= (static_cast<unsigned char>(s[i++]) & 0x3Fu) << 6;
        cp |= static_cast<unsigned char>(s[i++]) & 0x3Fu;
        return cp;
    }
    if ((c0 & 0xF8u) == 0xF0u && i + 2 < s.size()) {
        uint32_t cp = (c0 & 0x07u) << 18;
        cp |= (static_cast<unsigned char>(s[i++]) & 0x3Fu) << 12;
        cp |= (static_cast<unsigned char>(s[i++]) & 0x3Fu) << 6;
        cp |= static_cast<unsigned char>(s[i++]) & 0x3Fu;
        return cp;
    }
    return c0;
}

struct Utf16Cursor {
    std::string_view s;
    size_t idx = 0;
    uint16_t pendingLow = 0;

    bool next(uint16_t& unit) noexcept {
        if (pendingLow != 0) {
            unit = pendingLow;
            pendingLow = 0;
            return true;
        }
        if (idx >= s.size()) return false;
        uint32_t cp = nextCodePoint(s, idx);
        if (cp <= 0xFFFFu) {
            unit = static_cast<uint16_t>(cp);
        } else {
            cp -= 0x10000u;
            unit = static_cast<uint16_t>(0xD800u + (cp >> 10));
            pendingLow = static_cast<uint16_t>(0xDC00u + (cp & 0x3FFu));
        }
        return true;
    }
};

JsonValue convertYyVal(yyjson_val* v) {
    if (!v) return JsonValue(nullptr);
    switch (yyjson_get_type(v)) {
        case YYJSON_TYPE_NULL:
            return JsonValue(nullptr);
        case YYJSON_TYPE_BOOL:
            return JsonValue(yyjson_get_bool(v));
        case YYJSON_TYPE_NUM:
            return JsonValue(yyjson_get_num(v));
        case YYJSON_TYPE_STR:
            return JsonValue(std::string(yyjson_get_str(v), yyjson_get_len(v)));
        case YYJSON_TYPE_ARR: {
            JsonValue::Array arr;
            arr.reserve(yyjson_arr_size(v));
            size_t idx = 0, max = 0;
            yyjson_val* elem = nullptr;
            yyjson_arr_foreach(v, idx, max, elem) {
                arr.push_back(convertYyVal(elem));
            }
            return JsonValue(std::move(arr));
        }
        case YYJSON_TYPE_OBJ: {
            JsonValue::Object obj;
            obj.reserve(yyjson_obj_size(v));
            size_t idx = 0, max = 0;
            yyjson_val* k = nullptr;
            yyjson_val* val = nullptr;
            yyjson_obj_foreach(v, idx, max, k, val) {
                std::string key(yyjson_get_str(k), yyjson_get_len(k));
                // Match JSON.parse semantics: duplicate keys keep the last occurrence in order.
                bool replaced = false;
                for (auto& [ek, ev] : obj) {
                    if (ek == key) {
                        ev = convertYyVal(val);
                        replaced = true;
                        break;
                    }
                }
                if (!replaced) {
                    obj.emplace_back(std::move(key), convertYyVal(val));
                }
            }
            return JsonValue(std::move(obj));
        }
        default:
            return JsonValue(nullptr);
    }
}

} // namespace

bool utf16Less(std::string_view a, std::string_view b) noexcept {
    Utf16Cursor ca{a}, cb{b};
    uint16_t ua = 0, ub = 0;
    for (;;) {
        const bool ha = ca.next(ua);
        const bool hb = cb.next(ub);
        if (!ha || !hb) return !ha && hb;
        if (ua != ub) return ua < ub;
    }
}

std::optional<JsonValue> parseJson(std::string_view text, const AllocState& alloc, std::string* errMsg) {
    yyjson_alc alc = alloc.makeYyjsonAlc();
    yyjson_read_err err{};
    yyjson_doc* doc = yyjson_read_opts(
        const_cast<char*>(text.data()),
        text.size(),
        YYJSON_READ_NOFLAG,
        &alc,
        &err
    );
    if (!doc) {
        if (errMsg) {
            *errMsg = std::string("JSON parse error at byte ") + std::to_string(err.pos) +
                      ": " + (err.msg ? err.msg : "invalid JSON");
        }
        return std::nullopt;
    }
    std::unique_ptr<yyjson_doc, decltype(&yyjson_doc_free)> docGuard(doc, &yyjson_doc_free);
    return convertYyVal(yyjson_doc_get_root(docGuard.get()));
}

void writeCanonicalJson(std::string& out, const JsonValue& v) {
    if (v.isNull()) {
        out.append("null");
    } else if (v.isBool()) {
        out.append(v.asBool() ? "true" : "false");
    } else if (v.isNumber()) {
        appendEcmaNumber(out, r12(v.asNumber()));
    } else if (v.isString()) {
        appendJsonString(out, v.asString());
    } else if (v.isArray()) {
        out.push_back('[');
        const auto& arr = v.asArray();
        for (size_t i = 0; i < arr.size(); ++i) {
            if (i > 0) out.push_back(',');
            writeCanonicalJson(out, arr[i]);
        }
        out.push_back(']');
    } else if (v.isObject()) {
        const auto& obj = v.asObject();
        std::vector<size_t> order(obj.size());
        for (size_t i = 0; i < obj.size(); ++i) order[i] = i;
        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            return utf16Less(obj[a].first, obj[b].first);
        });
        out.push_back('{');
        for (size_t i = 0; i < order.size(); ++i) {
            if (i > 0) out.push_back(',');
            const auto& [k, val] = obj[order[i]];
            appendJsonString(out, k);
            out.push_back(':');
            writeCanonicalJson(out, val);
        }
        out.push_back('}');
    }
}

std::string canonicalJson(const JsonValue& v) {
    std::string out;
    out.reserve(256);
    writeCanonicalJson(out, v);
    return out;
}

OgmrHash contentHash(const JsonValue& v) {
    return sha256Bytes(canonicalJson(v));
}

} // namespace ogmr::detail
