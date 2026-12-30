#pragma once

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <string>

#if !defined(_WIN32)
#include <signal.h>
#endif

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

#if !defined(_WIN32)
void consumePendingSigPipe(const sigset_t& pipeSet) noexcept;

struct ThreadSigPipeGuard {
    sigset_t oldMask{};
    sigset_t pipeSet{};
    bool active = false;
    bool wasPendingBefore = false;
    bool sawEpipe = false;

    ThreadSigPipeGuard() = default;
    ~ThreadSigPipeGuard() noexcept;
    ThreadSigPipeGuard(const ThreadSigPipeGuard&) = delete;
    ThreadSigPipeGuard& operator=(const ThreadSigPipeGuard&) = delete;

    bool init() noexcept;
};
#endif

} // namespace ogmr_test
