#pragma once

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <system_error>

namespace ogmr_test {

enum class OracleMode {
    Off,
    Auto,
    Required
};

namespace detail {

inline std::string trimAscii(std::string_view sv) {
    size_t b = 0u;
    while (b < sv.size() &&
           (sv[b] == ' ' || sv[b] == '\t' || sv[b] == '\r' || sv[b] == '\n')) {
        ++b;
    }
    size_t e = sv.size();
    while (e > b &&
           (sv[e - 1u] == ' ' || sv[e - 1u] == '\t' || sv[e - 1u] == '\r' || sv[e - 1u] == '\n')) {
        --e;
    }
    return std::string(sv.substr(b, e - b));
}

inline std::string toUpperAscii(std::string_view sv) {
    std::string out;
    out.reserve(sv.size());
    for (char ch : sv) {
        out.push_back(static_cast<char>(std::toupper(static_cast<unsigned char>(ch))));
    }
    return out;
}

inline std::filesystem::path pathFromUtf8(std::string_view utf8) {
    std::u8string u8(reinterpret_cast<const char8_t*>(utf8.data()), utf8.size());
    return std::filesystem::path(u8);
}

inline std::optional<std::string> getEnvAscii(const char* name) {
#ifdef _WIN32
    char* raw = nullptr;
    size_t len = 0u;
    if (_dupenv_s(&raw, &len, name) != 0 || raw == nullptr) {
        if (raw != nullptr) std::free(raw);
        return std::nullopt;
    }
    std::string s = trimAscii(raw);
    std::free(raw);
    if (s.empty()) return std::nullopt;
    return s;
#else
    const char* raw = std::getenv(name);
    if (raw == nullptr) return std::nullopt;
    std::string s = trimAscii(raw);
    if (s.empty()) return std::nullopt;
    return s;
#endif
}

inline std::optional<std::filesystem::path> getEnvPath(const char* name, const wchar_t* wname) {
#ifdef _WIN32
    (void)name;
    wchar_t* raw = nullptr;
    size_t len = 0u;
    if (_wdupenv_s(&raw, &len, wname) != 0 || raw == nullptr) {
        if (raw != nullptr) std::free(raw);
        return std::nullopt;
    }
    std::wstring_view wv(raw);
    size_t b = 0u;
    while (b < wv.size() &&
           (wv[b] == L' ' || wv[b] == L'\t' || wv[b] == L'\r' || wv[b] == L'\n')) {
        ++b;
    }
    size_t e = wv.size();
    while (e > b &&
           (wv[e - 1u] == L' ' || wv[e - 1u] == L'\t' || wv[e - 1u] == L'\r' || wv[e - 1u] == L'\n')) {
        --e;
    }
    std::wstring trimmed(wv.substr(b, e - b));
    std::free(raw);
    if (trimmed.empty()) return std::nullopt;
    return std::filesystem::path(trimmed);
#else
    (void)wname;
    const auto val = getEnvAscii(name);
    if (!val) return std::nullopt;
    return pathFromUtf8(*val);
#endif
}

inline bool isRegularFileNoThrow(const std::filesystem::path& p) noexcept {
    std::error_code ec;
    return std::filesystem::is_regular_file(p, ec) && !ec;
}

inline std::optional<std::filesystem::path> readFirstPathLine(const std::filesystem::path& filePath) {
    std::ifstream in(filePath, std::ios::binary);
    if (!in.good()) return std::nullopt;
    std::string line;
    bool firstLine = true;
    while (std::getline(in, line)) {
        if (firstLine) {
            firstLine = false;
            if (line.size() >= 3u &&
                static_cast<unsigned char>(line[0]) == 0xEFu &&
                static_cast<unsigned char>(line[1]) == 0xBBu &&
                static_cast<unsigned char>(line[2]) == 0xBFu) {
                line.erase(0u, 3u);
            }
        }
        const std::string trimmed = trimAscii(line);
        if (!trimmed.empty()) return pathFromUtf8(trimmed);
    }
    return std::nullopt;
}

inline std::optional<OracleMode> parseOracleModeString(std::string_view raw) {
    const std::string upper = toUpperAscii(trimAscii(raw));
    if (upper == "OFF") return OracleMode::Off;
    if (upper == "AUTO") return OracleMode::Auto;
    if (upper == "REQUIRED") return OracleMode::Required;
    return std::nullopt;
}

inline OracleMode compiledDefaultOracleMode() {
#if defined(OGMR_ORACLE_MODE_DEFAULT)
    if (const auto parsed = parseOracleModeString(OGMR_ORACLE_MODE_DEFAULT)) {
        return *parsed;
    }
#endif
    return OracleMode::Auto;
}

} // namespace detail

inline std::string pathToUtf8String(const std::filesystem::path& p) {
    const std::u8string u8 = p.u8string();
    return std::string(reinterpret_cast<const char*>(u8.data()), u8.size());
}

inline std::optional<std::filesystem::path> resolveVectorsDir() {
    if (auto p = detail::getEnvPath("OGMR_VECTORS_DIR", L"OGMR_VECTORS_DIR")) {
        return p;
    }
    if (auto specDir = detail::getEnvPath("OGMR_SPEC_DIR", L"OGMR_SPEC_DIR")) {
        return *specDir / "vectors";
    }
#if defined(OGMR_VECTORS_DIR_DEFAULT)
    if (const std::string defVal = detail::trimAscii(OGMR_VECTORS_DIR_DEFAULT); !defVal.empty()) {
        return detail::pathFromUtf8(defVal);
    }
#endif
    return std::nullopt;
}

inline bool isVectorsRequired() {
    if (const auto raw = detail::getEnvAscii("OGMR_REQUIRE_VECTORS")) {
        const std::string upper = detail::toUpperAscii(*raw);
        return upper == "1" || upper == "TRUE" || upper == "YES" || upper == "ON";
    }
    return false;
}

// Resolution precedence for the differential oracle mode:
//   1. Runtime env OGMR_ORACLE_MODE (OFF / AUTO / REQUIRED, case-insensitive)
//   2. Legacy runtime env OGMR_REQUIRE_ORACLE (1/true/yes/on -> Required;
//      0/false/no/off -> Off if OGMR_ORACLE_MODE_DEFAULT is OFF, else Auto)
//   3. Compile-time OGMR_ORACLE_MODE_DEFAULT (OFF / AUTO / REQUIRED)
//   4. Fallback: OracleMode::Auto
inline OracleMode resolveOracleMode() {
    const OracleMode compiledDefault = detail::compiledDefaultOracleMode();
    if (const auto rawMode = detail::getEnvAscii("OGMR_ORACLE_MODE")) {
        if (const auto parsed = detail::parseOracleModeString(*rawMode)) {
            return *parsed;
        }
    }
    if (const auto rawReq = detail::getEnvAscii("OGMR_REQUIRE_ORACLE")) {
        const std::string upper = detail::toUpperAscii(*rawReq);
        if (upper == "1" || upper == "TRUE" || upper == "YES" || upper == "ON") {
            return OracleMode::Required;
        }
        if (upper == "0" || upper == "FALSE" || upper == "NO" || upper == "OFF") {
            return (compiledDefault == OracleMode::Off) ? OracleMode::Off : OracleMode::Auto;
        }
    }
    return compiledDefault;
}

// Resolution precedence for the differential oracle executable:
//   1. Runtime env OGMR_VERIFY_EXE (explicit override; does not fall back if missing)
//   2. Compile-time OGMR_VERIFY_EXE_DEFAULT (emitted for PREBUILT provider)
//   3. First non-empty line of file at OGMR_ORACLE_PATH_FILE (emitted for LAKE provider)
//   4. Legacy compile-time OGMR_VERIFY_EXE_PATH (if defined)
// Each compile-time macro is optional and independent; only one provider macro is expected.
inline std::optional<std::filesystem::path> resolveOracleExe() {
    if (auto envExe = detail::getEnvPath("OGMR_VERIFY_EXE", L"OGMR_VERIFY_EXE")) {
        if (detail::isRegularFileNoThrow(*envExe)) return envExe;
        return std::nullopt;
    }
#if defined(OGMR_VERIFY_EXE_DEFAULT)
    if (const std::string defVal = detail::trimAscii(OGMR_VERIFY_EXE_DEFAULT); !defVal.empty()) {
        const std::filesystem::path p = detail::pathFromUtf8(defVal);
        if (detail::isRegularFileNoThrow(p)) return p;
    }
#endif
#if defined(OGMR_ORACLE_PATH_FILE)
    if (const std::string pfVal = detail::trimAscii(OGMR_ORACLE_PATH_FILE); !pfVal.empty()) {
        if (auto fromFile = detail::readFirstPathLine(detail::pathFromUtf8(pfVal))) {
            if (detail::isRegularFileNoThrow(*fromFile)) return fromFile;
        }
    }
#endif
#if defined(OGMR_VERIFY_EXE_PATH)
    if (const std::string legVal = detail::trimAscii(OGMR_VERIFY_EXE_PATH); !legVal.empty()) {
        const std::filesystem::path p = detail::pathFromUtf8(legVal);
        if (detail::isRegularFileNoThrow(p)) return p;
    }
#endif
    return std::nullopt;
}

inline std::string describeOracleSearch() {
    std::ostringstream oss;
    if (const auto envExe = detail::getEnvPath("OGMR_VERIFY_EXE", L"OGMR_VERIFY_EXE")) {
        oss << "OGMR_VERIFY_EXE='" << pathToUtf8String(*envExe) << "'";
        return oss.str();
    }
    bool any = false;
    [[maybe_unused]] auto addField = [&](const char* label, const std::string& val) {
        if (any) oss << ", ";
        oss << label << "='" << val << "'";
        any = true;
    };
#if defined(OGMR_VERIFY_EXE_DEFAULT)
    if (const std::string s = detail::trimAscii(OGMR_VERIFY_EXE_DEFAULT); !s.empty()) {
        addField("OGMR_VERIFY_EXE_DEFAULT", s);
    }
#endif
#if defined(OGMR_ORACLE_PATH_FILE)
    if (const std::string s = detail::trimAscii(OGMR_ORACLE_PATH_FILE); !s.empty()) {
        addField("OGMR_ORACLE_PATH_FILE", s);
        if (auto fromFile = detail::readFirstPathLine(detail::pathFromUtf8(s))) {
            addField("oracle_path_file_entry", pathToUtf8String(*fromFile));
        }
    }
#endif
#if defined(OGMR_VERIFY_EXE_PATH)
    if (const std::string s = detail::trimAscii(OGMR_VERIFY_EXE_PATH); !s.empty()) {
        addField("OGMR_VERIFY_EXE_PATH", s);
    }
#endif
    if (!any) {
        oss << "no OGMR_VERIFY_EXE env or compile-time oracle path configured";
    }
    return oss.str();
}

} // namespace ogmr_test
