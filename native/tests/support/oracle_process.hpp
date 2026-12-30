#pragma once

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <string>

namespace ogmr_test {

struct OracleRunResult {
    bool ok = false;
    int exitCode = -1;
    std::string stdoutText;
    std::string stderrText;
    std::string error;
};

OracleRunResult runOracleEval(const std::filesystem::path& exePath,
                              const std::string& stdinPayload,
                              uint32_t timeoutMs = 60000u,
                              size_t maxOutputBytes = 32u * 1024u * 1024u);

} // namespace ogmr_test
